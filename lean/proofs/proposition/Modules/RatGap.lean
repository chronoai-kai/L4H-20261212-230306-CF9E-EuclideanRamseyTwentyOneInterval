import Target
import Attainment
import CircularGap

import RatCompute

private theorem ratResidue_cast (p x : ℚ) :
    (ratResidue p x : ℝ) = ramseyResidue (p : ℝ) (x : ℝ) := by
  unfold ratResidue ramseyResidue
  push_cast
  rw [← Rat.cast_div, Rat.floor_cast]

private theorem ratFold_max_cast (xs : List ℚ) (a : ℚ) :
    ((xs.foldl max a : ℚ) : ℝ) = (xs.map (fun x : ℚ => (x : ℝ))).foldl max (a : ℝ) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Rat.cast_max]

private theorem ratGapOfPoints_cast (p : ℚ) (xs : List ℚ) :
    (ratGapOfPoints p xs : ℝ) =
      circularGap (p : ℝ) (xs.map (fun x : ℚ => (x : ℝ))) := by
  unfold ratGapOfPoints circularGap
  rw [ratFold_max_cast]
  simp only [Rat.cast_zero]
  simp only [List.map_append, List.map_cons, List.map_nil, Rat.cast_sub, Rat.cast_add]
  let lift := fun x : ℚ => (x : ℝ)
  have hAdj :
      ((xs.zip xs.tail).map (fun pair => pair.2-pair.1)).map lift =
        ((xs.map lift).zip (xs.map lift).tail).map (fun pair => pair.2-pair.1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [List.getElem_zip, List.getElem_tail, Rat.cast_sub, lift]
  have hhead : lift (xs.headD 0) = (xs.map lift).headD 0 := by
    cases xs <;> simp [lift]
  have hlast : lift (xs.getLastD 0) = (xs.map lift).getLastD 0 := by
    simpa [lift] using (List.getLastD_map (f := lift) (l := xs) (a := (0 : ℚ))).symm
  change (_ ++ [lift p + lift (xs.headD 0) - lift (xs.getLastD 0)]).foldl max 0 =
    (_ ++ [lift p + (xs.map lift).headD 0 - (xs.map lift).getLastD 0]).foldl max 0
  rw [hAdj, hhead, hlast]


private theorem compare_circularGap (p : ℝ) (hp : 0 < p) (xs ys : List ℝ)
    (hx : 0 < xs.length) (hy : 0 < ys.length) (hord : xs.Pairwise (· ≤ ·))
    (hxs : ∀ r ∈ xs, r ∈ Set.Ico 0 p) (hys : ∀ r ∈ ys, r ∈ Set.Ico 0 p)
    (hmem : ∀ r ∈ ys, r ∈ xs) :
    circularGap p xs ≤ circularGap p ys := by
  obtain ⟨a,b,hlen,hempty⟩ := circularGap_realized p hp xs hx hord hxs
  rw [← hlen]
  apply emptyArc_length_le p hp ys hy hys
  rintro x ⟨r,hr,z,heq⟩
  exact hempty x ⟨r,hmem r hr,z,heq⟩

theorem ratGap_cast (p : ℚ) (hp : 0 < p) (m : ℕ) (hm : 0 < m) (u b : ℚ) :
    (ratGap p m u b : ℝ) = ramseyCircleGap p m u b := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let xs := (ratSortedPoints p m u b).map (fun q : ℚ => (q : ℝ))
  let ys := ramseyPoints (p : ℝ) m (u : ℝ) (b : ℝ)
  have hmem (x : ℝ) : x ∈ xs ↔ x ∈ ys := by
    dsimp [xs,ys]
    rw [List.mem_map, ramseyPoints_mem]
    constructor
    · rintro ⟨r,hr,rfl⟩
      unfold ratSortedPoints at hr
      have hr' := (List.perm_insertionSort _ _).mem_iff.mp hr
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr'
      refine ⟨k,List.mem_range.mp hk,?_⟩
      rw [ratResidue_cast]
      push_cast
      rw [pow_two]
    · rintro ⟨k,hk,rfl⟩
      refine ⟨ratResidue p (-u * (k*k : ℕ) - b*k),?_ ,?_⟩
      · unfold ratSortedPoints
        apply (List.perm_insertionSort _ _).mem_iff.mpr
        exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
      · rw [ratResidue_cast]
        push_cast
        rw [pow_two]
  have hxsord : xs.Pairwise (· ≤ ·) := by
    dsimp [xs,ratSortedPoints]
    rw [List.pairwise_map]
    apply (List.pairwise_insertionSort _ _).imp
    intro a c h
    exact_mod_cast h
  have hysord : ys.Pairwise (· ≤ ·) := ramseyPoints_ordered _ _ _ _
  have hyslen : 0 < ys.length := ramseyPoints_length_pos _ hm _ _
  have hysrange : ∀ r ∈ ys, r ∈ Set.Ico 0 (p : ℝ) := ramseyPoints_in_range hp' m u b
  have hxsrange : ∀ r ∈ xs, r ∈ Set.Ico 0 (p : ℝ) :=
    fun r hr => hysrange r ((hmem r).mp hr)
  have hxslen : 0 < xs.length := by
    rw [← List.ne_nil_iff_length_pos]
    intro h
    have hz : ramseyResidue (p : ℝ) (-(u : ℝ)*((0 : ℕ) : ℝ)^2-(b : ℝ)*((0 : ℕ) : ℝ)) ∈ ys :=
      (ramseyPoints_mem _ _ _ _ _).mpr ⟨0,hm,rfl⟩
    have := (hmem _).mpr hz
    simp [h] at this
  rw [ratGap, ratGapOfPoints_cast, ramseyCircleGap_eq_circularGap]
  exact le_antisymm
    (compare_circularGap p hp' xs ys hxslen hyslen hxsord hxsrange hysrange
      (fun r => (hmem r).mpr))
    (compare_circularGap p hp' ys xs hyslen hxslen hysord hysrange hxsrange
      (fun r => (hmem r).mp))
