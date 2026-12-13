import Target

def circularGap (p : ℝ) (xs : List ℝ) : ℝ :=
  ((xs.zip xs.tail).map (fun pair => pair.2 - pair.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

def periodicMem (p : ℝ) (xs : List ℝ) (x : ℝ) : Prop :=
  ∃ r ∈ xs, ∃ z : ℤ, x = r + (z : ℝ) * p

private theorem foldMax_ge_initial (xs : List ℝ) (initial : ℝ) :
    initial ≤ xs.foldl max initial := by
  induction xs generalizing initial with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (le_max_left initial x).trans (ih (max initial x))

private theorem foldMax_ge_mem (xs : List ℝ) (initial x : ℝ) (hx : x ∈ xs) :
    x ≤ xs.foldl max initial := by
  induction xs generalizing initial with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact (le_max_right initial y).trans (foldMax_ge_initial ys (max initial y))
    · exact ih (max initial y) h

private theorem foldMax_eq_initial_or_mem (xs : List ℝ) (initial : ℝ) :
    xs.foldl max initial = initial ∨ xs.foldl max initial ∈ xs := by
  induction xs generalizing initial with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change xs.foldl max (max initial x) = initial ∨
      xs.foldl max (max initial x) ∈ x :: xs
    rcases ih (max initial x) with h | h
    · rcases le_total initial x with hl | hr
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (max_eq_right hl))))
      · exact Or.inl (h.trans (max_eq_left hr))
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))

private theorem adjacent_le_circularGap (p : ℝ) (xs : List ℝ) (i : ℕ)
    (hi : i + 1 < xs.length) :
    xs[i+1] - xs[i]'(by omega) ≤ circularGap p xs := by
  unfold circularGap
  apply foldMax_ge_mem
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(xs[i]'(by omega), xs[i+1]), ?_, rfl⟩
  have hz : i < (xs.zip xs.tail).length := by
    simp only [List.length_zip, List.length_tail, Nat.lt_min]
    omega
  exact List.mem_iff_getElem.mpr ⟨i, hz, by simp [List.getElem_zip, List.getElem_tail]⟩

private theorem wrap_le_circularGap (p : ℝ) (xs : List ℝ) :
    p + xs.headD 0 - xs.getLastD 0 ≤ circularGap p xs := by
  unfold circularGap
  apply foldMax_ge_mem
  simp

private theorem periodicMem_shift (p : ℝ) (xs : List ℝ) (x : ℝ) (z : ℤ) :
    periodicMem p xs (x + (z : ℝ) * p) ↔ periodicMem p xs x := by
  constructor
  · rintro ⟨r, hr, j, hj⟩
    refine ⟨r, hr, j - z, ?_⟩
    rw [Int.cast_sub]
    linarith
  · rintro ⟨r, hr, j, hj⟩
    refine ⟨r, hr, j + z, ?_⟩
    rw [Int.cast_add]
    linarith

private theorem headD_eq_index (xs : List ℝ) (h : 0 < xs.length) :
    xs.headD 0 = xs[0] := by
  cases xs with
  | nil => simp at h
  | cons => rfl

private theorem lastD_eq_index (xs : List ℝ) (h : 0 < xs.length) :
    xs.getLastD 0 = xs[xs.length - 1]'(by omega) := by
  have hn : xs ≠ [] := by intro he; simp [he] at h
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
  exact List.getLast_eq_getElem hn

private theorem index_le_index {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[i] ≤ xs[j] := by
  rcases hij.eq_or_lt with h | h
  · subst j
    rfl
  · exact List.pairwise_iff_getElem.mp hs i j hi hj h

private theorem emptyArc_length_le_normalized (p : ℝ) (xs : List ℝ)
    (hlen : 0 < xs.length) (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p)
    (a b : ℝ) (ha : a ∈ Set.Ico 0 p)
    (hgap : ∀ x, periodicMem p xs x → x ∉ Set.Ioo a b) :
    b - a ≤ circularGap p xs := by
  classical
  let isAfter : ℕ → Prop := fun j => ∃ hj : j < xs.length, a < xs[j]
  by_cases hex : ∃ j, isAfter j
  · obtain ⟨hj, haj⟩ := Nat.find_spec hex
    have hb : b ≤ xs[Nat.find hex]'hj := by
      by_contra hb
      exact hgap _ ⟨xs[Nat.find hex], List.getElem_mem hj, 0, by simp⟩ ⟨haj, lt_of_not_ge hb⟩
    by_cases hj0 : Nat.find hex = 0
    · have hb0 : b ≤ xs.headD 0 := by simpa only [hj0, headD_eq_index xs hlen] using hb
      have hw := wrap_le_circularGap p xs
      have hlast : xs.getLastD 0 < p := by
        rw [lastD_eq_index xs hlen]
        exact (hrange _ (List.getElem_mem _)).2
      linarith [ha.1]
    · let i := Nat.find hex - 1
      have hsucc : i + 1 = Nat.find hex := by omega
      have hilen : i + 1 < xs.length := by omega
      have hilt : i < Nat.find hex := by omega
      have hi : i < xs.length := by omega
      have hprev : xs[i] ≤ a := by
        by_contra h
        exact (Nat.find_min hex hilt) ⟨hi, lt_of_not_ge h⟩
      have hn : b ≤ xs[i+1] := by simpa only [hsucc] using hb
      linarith [adjacent_le_circularGap p xs i hilen]
  · have hlast : xs.getLastD 0 ≤ a := by
      rw [lastD_eq_index xs hlen]
      by_contra hn
      exact hex ⟨xs.length - 1, by omega, lt_of_not_ge hn⟩
    have hnext : b ≤ xs.headD 0 + p := by
      by_contra hh
      have hhead : xs.headD 0 ∈ xs := by
        rw [headD_eq_index xs hlen]
        exact List.getElem_mem _
      have hafter : a < xs.headD 0 + p := by
        linarith [ha.2, (hrange _ hhead).1]
      exact hgap _ ⟨_, hhead, 1, by simp⟩ ⟨hafter, lt_of_not_ge hh⟩
    linarith [wrap_le_circularGap p xs]

theorem emptyArc_length_le (p : ℝ) (hp : 0 < p) (xs : List ℝ)
    (hlen : 0 < xs.length) (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p)
    (a b : ℝ) (hgap : ∀ x, periodicMem p xs x → x ∉ Set.Ioo a b) :
    b - a ≤ circularGap p xs := by
  let z := ⌊a / p⌋
  have hlo : (z : ℝ) * p ≤ a := by
    dsimp [z]
    exact (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhi : a < ((z : ℝ) + 1) * p := by
    dsimp [z]
    exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hnorm : a - (z : ℝ) * p ∈ Set.Ico 0 p :=
    ⟨sub_nonneg.mpr hlo, by linarith⟩
  have hshift : ∀ x, periodicMem p xs x →
      x ∉ Set.Ioo (a - (z : ℝ) * p) (b - (z : ℝ) * p) := by
    intro x hx h
    apply hgap (x + (z : ℝ) * p) ((periodicMem_shift p xs x z).mpr hx)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hb := emptyArc_length_le_normalized p xs hlen hrange _ _ hnorm hshift
  linarith

private theorem adjacent_emptyArc (p : ℝ) (hp : 0 < p) (xs : List ℝ)
    (hs : xs.Pairwise (· ≤ ·)) (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p)
    (i : ℕ) (hi : i + 1 < xs.length) :
    ∀ x, periodicMem p xs x →
      x ∉ Set.Ioo (xs[i]'(by omega)) (xs[i+1]) := by
  rintro x ⟨r, hr, z, rfl⟩ hx
  have hrangeR := hrange r hr
  have hlo := (hrange _ (List.getElem_mem (by omega : i < xs.length))).1
  have hhi := (hrange _ (List.getElem_mem hi)).2
  have hz : z = 0 := by
    by_contra hz
    rcases lt_or_gt_of_ne hz with hn | hpz
    · have hle : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
      have hmul := mul_le_mul_of_nonneg_right hle hp.le
      linarith [hx.1, hrangeR.2]
    · have hle : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
      have hmul := mul_le_mul_of_nonneg_right hle hp.le
      linarith [hx.2, hrangeR.1]
  subst z
  simp only [Int.cast_zero, zero_mul, add_zero] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  by_cases hj' : j ≤ i
  · exact (not_lt_of_ge (index_le_index hs hj (by omega) hj')) hx.1
  · exact (not_lt_of_ge (index_le_index hs hi hj (by omega))) hx.2

private theorem wrap_emptyArc (p : ℝ) (hp : 0 < p) (xs : List ℝ)
    (hlen : 0 < xs.length) (hs : xs.Pairwise (· ≤ ·))
    (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p) :
    ∀ x, periodicMem p xs x → x ∉ Set.Ioo (xs.getLastD 0) (p + xs.headD 0) := by
  rintro x ⟨r, hr, z, rfl⟩ hx
  have hrangeR := hrange r hr
  have hlo : 0 ≤ xs.getLastD 0 := by
    rw [lastD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).1
  have hhi : xs.headD 0 < p := by
    rw [headD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).2
  have hz : z = 0 ∨ z = 1 := by
    by_contra hn
    rcases (by omega : z ≤ -1 ∨ 2 ≤ z) with hz | hz
    · have hle : (z : ℝ) ≤ -1 := by exact_mod_cast hz
      have hmul := mul_le_mul_of_nonneg_right hle hp.le
      linarith [hx.1, hrangeR.2]
    · have hle : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hmul := mul_le_mul_of_nonneg_right hle hp.le
      linarith [hx.2, hrangeR.1]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  rcases hz with rfl | rfl
  · have hlast : xs[j] ≤ xs.getLastD 0 := by
      rw [lastD_eq_index xs hlen]
      exact index_le_index hs hj (by omega) (by omega)
    simpa using (not_lt_of_ge hlast) (by simpa using hx.1)
  · have hhead : xs.headD 0 ≤ xs[j] := by
      rw [headD_eq_index xs hlen]
      exact index_le_index hs hlen hj (by omega)
    have hxhi := hx.2
    norm_num only [Int.cast_one, one_mul] at hxhi
    linarith

theorem circularGap_realized_points (p : ℝ) (hp : 0 < p) (xs : List ℝ)
    (hlen : 0 < xs.length) (hs : xs.Pairwise (· ≤ ·))
    (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p) :
    ∃ a b : ℝ, b - a = circularGap p xs ∧ a ∈ xs ∧
      (b ∈ xs ∨ ∃ r ∈ xs, b = r + p) ∧
      ∀ x, periodicMem p xs x → x ∉ Set.Ioo a b := by
  have hhead : 0 ≤ xs.headD 0 := by
    rw [headD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).1
  have hlast : xs.getLastD 0 < p := by
    rw [lastD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).2
  have hpos : 0 < circularGap p xs := by linarith [wrap_le_circularGap p xs]
  unfold circularGap
  rcases foldMax_eq_initial_or_mem ((xs.zip xs.tail).map (fun pair => pair.2 - pair.1) ++
    [p + xs.headD 0 - xs.getLastD 0]) 0 with heq | hmem
  · exact False.elim ((ne_of_gt hpos) heq)
  · rcases List.mem_append.mp hmem with hadj | hwrap
    · obtain ⟨pair, hpairs, heq⟩ := List.mem_map.mp hadj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpairs
      have hsucc : i + 1 < xs.length := by
        simp only [List.length_zip, List.length_tail, Nat.lt_min] at hi
        omega
      refine ⟨xs[i]'(by omega), xs[i+1], ?_, List.getElem_mem (by omega : i < xs.length),
        Or.inl (List.getElem_mem hsucc), adjacent_emptyArc p hp xs hs hrange i hsucc⟩
      simpa [List.getElem_zip, List.getElem_tail] using heq
    · refine ⟨xs.getLastD 0, p + xs.headD 0, ?_, ?_, Or.inr ⟨xs.headD 0, ?_, by ring⟩,
        wrap_emptyArc p hp xs hlen hs hrange⟩
      · exact (List.mem_singleton.mp hwrap).symm
      · rw [lastD_eq_index xs hlen]
        exact List.getElem_mem _
      · rw [headD_eq_index xs hlen]
        exact List.getElem_mem _

theorem circularGap_realized (p : ℝ) (hp : 0 < p) (xs : List ℝ)
    (hlen : 0 < xs.length) (hs : xs.Pairwise (· ≤ ·))
    (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p) :
    ∃ a b : ℝ, b - a = circularGap p xs ∧
      ∀ x, periodicMem p xs x → x ∉ Set.Ioo a b := by
  obtain ⟨a, b, h, _, _, hempty⟩ := circularGap_realized_points p hp xs hlen hs hrange
  exact ⟨a,b,h,hempty⟩

theorem circularGap_pos (p : ℝ) (xs : List ℝ) (hlen : 0 < xs.length)
    (hrange : ∀ r ∈ xs, r ∈ Set.Ico 0 p) : 0 < circularGap p xs := by
  have hlo : 0 ≤ xs.headD 0 := by
    rw [headD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).1
  have hhi : xs.getLastD 0 < p := by
    rw [lastD_eq_index xs hlen]
    exact (hrange _ (List.getElem_mem _)).2
  linarith [wrap_le_circularGap p xs]
