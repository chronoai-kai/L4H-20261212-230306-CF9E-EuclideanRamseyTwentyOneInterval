import Target
import CircularGap

noncomputable def ramseyPoints (p : ℝ) (m : ℕ) (u b : ℝ) : List ℝ := by
  classical
  exact ((Finset.range m).image fun k =>
    ramseyResidue p (-u * (k : ℝ)^2 - b*k)).sort (· ≤ ·)

theorem ramseyPoints_ordered (p : ℝ) (m : ℕ) (u b : ℝ) :
    (ramseyPoints p m u b).Pairwise (· ≤ ·) := by
  classical
  unfold ramseyPoints
  apply Finset.pairwise_sort

theorem ramseyPoints_mem (p : ℝ) (m : ℕ) (u b r : ℝ) :
    r ∈ ramseyPoints p m u b ↔
      ∃ k : ℕ, k < m ∧ r = ramseyResidue p (-u * (k : ℝ)^2 - b*k) := by
  classical
  unfold ramseyPoints
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ (Finset.range m).sup (fun k => ({(k : ℝ)} : Finset ℝ)) at hx
    rw [Finset.sup_eq_biUnion] at hx
    obtain ⟨k, hk, hkx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨k, Finset.mem_range.mp hk, by rw [Finset.mem_singleton.mp hkx]⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(k : ℝ), ?_, rfl⟩
    change (k : ℝ) ∈ (Finset.range m).sup (fun k => ({(k : ℝ)} : Finset ℝ))
    rw [Finset.sup_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, by simp⟩

theorem ramseyResidue_in_range {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ramseyResidue p x ∈ Set.Ico 0 p := by
  have hlow := (le_div_iff₀ hp).mp (Int.floor_le (x/p))
  have hhigh := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/p))
  exact ⟨by unfold ramseyResidue; linarith,
    by unfold ramseyResidue; linarith⟩

theorem ramseyPoints_in_range {p : ℝ} (hp : 0 < p) (m : ℕ) (u b : ℝ) :
    ∀ r ∈ ramseyPoints p m u b, r ∈ Set.Ico 0 p := by
  intro r hr
  obtain ⟨k, _, rfl⟩ := (ramseyPoints_mem p m u b r).mp hr
  exact ramseyResidue_in_range hp _

theorem ramseyPoints_length_pos (p : ℝ) {m : ℕ} (hm : 0 < m) (u b : ℝ) :
    0 < (ramseyPoints p m u b).length := by
  have hmem : ramseyResidue p (-u * (0 : ℝ)^2 - b*0) ∈ ramseyPoints p m u b :=
    (ramseyPoints_mem p m u b _).mpr ⟨0, hm, by simp⟩
  obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp hmem
  omega

theorem ramseyPoints_periodic_mem (p : ℝ) (m : ℕ) (u b x : ℝ) :
    periodicMem p (ramseyPoints p m u b) x ↔
      ∃ k : ℕ, k < m ∧ ∃ z : ℤ, x = -u * (k : ℝ)^2 - b*k + (z : ℝ)*p := by
  constructor
  · rintro ⟨r, hr, z, hx⟩
    obtain ⟨k, hk, rfl⟩ := (ramseyPoints_mem p m u b r).mp hr
    refine ⟨k, hk, z - ⌊(-u * (k : ℝ)^2 - b*k)/p⌋, ?_⟩
    rw [hx, ramseyResidue, Int.cast_sub]
    ring
  · rintro ⟨k, hk, z, rfl⟩
    refine ⟨ramseyResidue p (-u * (k : ℝ)^2 - b*k),
      (ramseyPoints_mem p m u b _).mpr ⟨k, hk, rfl⟩,
      z + ⌊(-u * (k : ℝ)^2 - b*k)/p⌋, ?_⟩
    rw [ramseyResidue, Int.cast_add]
    ring

theorem ramseyCircleGap_eq_circularGap (p : ℝ) (m : ℕ) (u b : ℝ) :
    ramseyCircleGap p m u b = circularGap p (ramseyPoints p m u b) :=
  rfl

private theorem ramseyCircleGap_le_add_beta {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u b c : ℝ) :
    ramseyCircleGap p m u b ≤ ramseyCircleGap p m u c + 2 * (m : ℝ) * |b-c| := by
  let radius := (m : ℝ) * |b-c|
  obtain ⟨x, y, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  have hgap' : ∀ t, periodicMem p (ramseyPoints p m u c) t →
      t ∉ Set.Ioo (x+radius) (y-radius) := by
    intro t ht htgap
    obtain ⟨k, hk, z, htval⟩ := (ramseyPoints_periodic_mem p m u c t).mp ht
    let old := -u * (k : ℝ)^2 - b*k + (z : ℝ)*p
    have hold := (ramseyPoints_periodic_mem p m u b old).mpr ⟨k, hk, z, rfl⟩
    have hdelta : |t - old| ≤ radius := by
      have heq : t - old = (b-c)*(k : ℝ) := by
        rw [htval]
        dsimp [old]
        ring
      have hkabs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      rw [heq, abs_mul, hkabs]
      dsimp [radius]
      rw [mul_comm |b-c| (k : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (abs_nonneg _)
    have hd := abs_le.mp hdelta
    exact hgap _ hold ⟨by linarith [htgap.1, hd.2], by linarith [htgap.2, hd.1]⟩
  have h := emptyArc_length_le p hp (ramseyPoints p m u c)
    (ramseyPoints_length_pos p hm u c) (ramseyPoints_in_range hp m u c) _ _ hgap'
  rw [ramseyCircleGap_eq_circularGap p m u b, ramseyCircleGap_eq_circularGap p m u c]
  dsimp [radius] at h
  linarith

private theorem ramseyCircleGap_continuous {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u : ℝ) : Continuous (ramseyCircleGap p m u) := by
  have hl : LipschitzWith (2 * (m : NNReal)) (ramseyCircleGap p m u) := by
    apply LipschitzWith.of_dist_le_mul
    intro b c
    simp only [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := ramseyCircleGap_le_add_beta hp hm u c b
      rw [abs_sub_comm c b] at h
      linarith
    · linarith [ramseyCircleGap_le_add_beta hp hm u b c]
  exact hl.continuous

private theorem ramseyPoints_same_periodicMem (p : ℝ) (m : ℕ) (u b x : ℝ) :
    periodicMem p (ramseyPoints p m u (b+p)) x ↔
      periodicMem p (ramseyPoints p m u b) x := by
  rw [ramseyPoints_periodic_mem, ramseyPoints_periodic_mem]
  constructor
  · rintro ⟨k, hk, z, hx⟩
    refine ⟨k, hk, z - (k : ℤ), ?_⟩
    rw [hx, Int.cast_sub, Int.cast_natCast]
    ring
  · rintro ⟨k, hk, z, hx⟩
    refine ⟨k, hk, z + (k : ℤ), ?_⟩
    rw [hx, Int.cast_add, Int.cast_natCast]
    ring

theorem ramseyCircleGap_periodic {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u : ℝ) : Function.Periodic (ramseyCircleGap p m u) p := by
  intro b
  rw [ramseyCircleGap_eq_circularGap p m u (b+p), ramseyCircleGap_eq_circularGap p m u b]
  have hcompare (β γ : ℝ)
      (hmem : ∀ x, periodicMem p (ramseyPoints p m u γ) x →
        periodicMem p (ramseyPoints p m u β) x) :
      circularGap p (ramseyPoints p m u β) ≤ circularGap p (ramseyPoints p m u γ) := by
    obtain ⟨x, y, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u β)
      (ramseyPoints_length_pos p hm u β) (ramseyPoints_ordered p m u β)
      (ramseyPoints_in_range hp m u β)
    rw [← hlen]
    exact emptyArc_length_le p hp (ramseyPoints p m u γ)
      (ramseyPoints_length_pos p hm u γ) (ramseyPoints_in_range hp m u γ) x y
      (fun t ht => hgap t (hmem t ht))
  exact le_antisymm
    (hcompare (b+p) b (fun x => (ramseyPoints_same_periodicMem p m u b x).mpr))
    (hcompare b (b+p) (fun x => (ramseyPoints_same_periodicMem p m u b x).mp))

theorem ramseyCircleGap_attained {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u : ℝ) : ∃ β : ℝ, ramseyMaxGap p m u = ramseyCircleGap p m u β := by
  have hc := ramseyCircleGap_continuous hp hm u
  have hper := ramseyCircleGap_periodic hp hm u
  obtain ⟨β, _, hβmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hp.le) hc.continuousOn
  have hmax (x : ℝ) : ramseyCircleGap p m u x ≤ ramseyCircleGap p m u β := by
    have hr := ramseyResidue_in_range hp x
    have heq : ramseyCircleGap p m u (ramseyResidue p x) = ramseyCircleGap p m u x :=
      hper.sub_int_mul_eq ⌊x/p⌋
    rw [← heq]
    exact hβmax ⟨hr.1, hr.2.le⟩
  refine ⟨β, le_antisymm ?_ ?_⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hmax x)
  · exact le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hmax x⟩ (Set.mem_range_self β)

theorem ramseyCircleGap_le_period {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u b : ℝ) : ramseyCircleGap p m u b ≤ p := by
  rw [ramseyCircleGap_eq_circularGap]
  obtain ⟨x, y, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  let z : ℤ := ⌊x/p⌋ + 1
  have hzlow : x < (z : ℝ)*p := by
    unfold z
    rw [Int.cast_add, Int.cast_one]
    exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hzhigh : (z : ℝ)*p ≤ x+p := by
    unfold z
    rw [Int.cast_add, Int.cast_one]
    have h := (le_div_iff₀ hp).mp (Int.floor_le (x/p))
    linarith
  by_contra h
  have hpoint : periodicMem p (ramseyPoints p m u b) ((z : ℝ)*p) :=
    (ramseyPoints_periodic_mem p m u b _).mpr ⟨0, hm, z, by simp⟩
  exact hgap _ hpoint ⟨hzlow, by linarith⟩
