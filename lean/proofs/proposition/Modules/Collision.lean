import Target
import Attainment
import CircularGap

open Filter
open scoped Topology

noncomputable def ramseyBasePoint (p : ℝ) {m : ℕ} (u b : ℝ) (k : Fin m) : ℝ :=
  ramseyResidue p (-u * (k.val : ℝ)^2 - b*k.val)

noncomputable def ramseyLift (p : ℝ) {m : ℕ} (u b : ℝ) (k : Fin m) (z : ℤ)
    (t : ℝ) : ℝ :=
  ramseyBasePoint p u b k + (z : ℝ)*p - (t-b)*k.val

private theorem continuous_ramseyLift (p u b : ℝ) {m : ℕ} (k : Fin m) (z : ℤ) :
    Continuous (ramseyLift p u b k z) := by
  unfold ramseyLift
  fun_prop

private theorem ramseyLift_base (p u b : ℝ) {m : ℕ} (k : Fin m) (z : ℤ) :
    ramseyLift p u b k z b = ramseyBasePoint p u b k + (z : ℝ)*p := by
  simp [ramseyLift]

private theorem ramseyLift_mem (p u b t : ℝ) (m : ℕ) (x : ℝ) :
    periodicMem p (ramseyPoints p m u t) x ↔
      ∃ (k : Fin m) (z : ℤ), x = ramseyLift p u b k z t := by
  rw [ramseyPoints_periodic_mem]
  constructor
  · rintro ⟨k, hk, z, hx⟩
    refine ⟨⟨k,hk⟩, z + ⌊(-u * (k : ℝ)^2 - b*k)/p⌋, ?_⟩
    rw [hx, ramseyLift, ramseyBasePoint, ramseyResidue, Int.cast_add]
    dsimp
    ring
  · rintro ⟨k, z, hx⟩
    refine ⟨k.val, k.isLt, z - ⌊(-u * (k.val : ℝ)^2 - b*k.val)/p⌋, ?_⟩
    rw [hx, ramseyLift, ramseyBasePoint, ramseyResidue, Int.cast_sub]
    ring

private theorem ramseyLift_base_unique {p u b : ℝ} (hp : 0 < p) {m : ℕ}
    (hinj : Function.Injective (ramseyBasePoint (m:=m) p u b))
    {k l : Fin m} {z w : ℤ} (heq : ramseyLift p u b k z b = ramseyLift p u b l w b) :
    k = l ∧ z = w := by
  rw [ramseyLift_base, ramseyLift_base] at heq
  have hrk : ramseyBasePoint p u b k ∈ Set.Ico 0 p := ramseyResidue_in_range hp _
  have hrl : ramseyBasePoint p u b l ∈ Set.Ico 0 p := ramseyResidue_in_range hp _
  have hz : z = w := by
    rcases lt_trichotomy z w with h | h | h
    · have hcast : (z : ℝ)+1 ≤ (w : ℝ) := by
        exact_mod_cast (show z+1 ≤ w by omega)
      linarith [mul_le_mul_of_nonneg_right hcast hp.le, hrk.2, hrl.1]
    · exact h
    · have hcast : (w : ℝ)+1 ≤ (z : ℝ) := by
        exact_mod_cast (show w+1 ≤ z by omega)
      linarith [mul_le_mul_of_nonneg_right hcast hp.le, hrk.1, hrl.2]
  subst w
  exact ⟨hinj (by linarith), rfl⟩

private theorem ramseyLift_near_base_in_range {p u b : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (hinj : Function.Injective (ramseyBasePoint (m:=m) p u b)) :
    ∀ᶠ t : ℝ in 𝓝 b, ∀ k : Fin m, ramseyLift p u b k 0 t ∈ Set.Ico 0 p := by
  rw [Filter.eventually_all]
  intro k
  by_cases hk : k.val = 0
  · have hzero (t : ℝ) : ramseyLift p u b k 0 t = 0 := by
      simp [ramseyLift, ramseyBasePoint, ramseyResidue, hk]
    filter_upwards with t
    rw [hzero]
    exact ⟨le_rfl,hp⟩
  · have hzero : ramseyBasePoint p u b (⟨0,hm⟩ : Fin m) = 0 := by
      simp [ramseyBasePoint, ramseyResidue]
    have hpos : 0 < ramseyBasePoint p u b k := by
      have hnonneg := (ramseyResidue_in_range hp (-u * (k.val : ℝ)^2 - b*k.val)).1
      by_contra h
      have heq : ramseyBasePoint p u b k = ramseyBasePoint p u b (⟨0,hm⟩ : Fin m) := by
        rw [hzero]
        exact le_antisymm (le_of_not_gt h) hnonneg
      exact hk (congrArg Fin.val (hinj heq))
    have hlt : ramseyBasePoint p u b k < p := (ramseyResidue_in_range hp _).2
    have hcont := (continuous_ramseyLift p u b k 0).continuousAt (x:=b)
    have hb : ramseyLift p u b k 0 b = ramseyBasePoint p u b k := by
      rw [ramseyLift_base]
      simp
    have hlow : ∀ᶠ t in 𝓝 b, 0 < ramseyLift p u b k 0 t :=
      continuousAt_const.eventually_lt hcont (by rwa [hb])
    have hhigh : ∀ᶠ t in 𝓝 b, ramseyLift p u b k 0 t < p :=
      hcont.eventually_lt continuousAt_const (by rwa [hb])
    filter_upwards [hlow,hhigh] with t ht1 ht2
    exact ⟨ht1.le,ht2⟩

private theorem ramseyLift_preserves_outside {p u b : ℝ} (hp : 0 < p) {m : ℕ}
    (hinj : Function.Injective (ramseyBasePoint (m:=m) p u b))
    (i j k : Fin m) (endPeriod z : ℤ)
    (hout : ramseyLift p u b k z b ∉
      Set.Ioo (ramseyLift p u b i 0 b) (ramseyLift p u b j endPeriod b)) :
    ∀ᶠ t in 𝓝 b, ramseyLift p u b k z t ∉
      Set.Ioo (ramseyLift p u b i 0 t) (ramseyLift p u b j endPeriod t) := by
  have hcI := (continuous_ramseyLift p u b i 0).continuousAt (x:=b)
  have hcJ := (continuous_ramseyLift p u b j endPeriod).continuousAt (x:=b)
  have hcK := (continuous_ramseyLift p u b k z).continuousAt (x:=b)
  by_cases hl : ramseyLift p u b k z b ≤ ramseyLift p u b i 0 b
  · rcases hl.eq_or_lt with h | h
    · obtain ⟨rfl,rfl⟩ := ramseyLift_base_unique hp hinj h
      exact Filter.Eventually.of_forall (fun t ht => lt_irrefl _ ht.1)
    · exact (hcK.eventually_lt hcI h).mono (fun t ht h => (not_lt_of_ge ht.le) h.1)
  · have hr : ramseyLift p u b j endPeriod b ≤ ramseyLift p u b k z b := by
      by_contra hr
      exact hout ⟨lt_of_not_ge hl,lt_of_not_ge hr⟩
    rcases hr.eq_or_lt with h | h
    · obtain ⟨rfl,rfl⟩ := ramseyLift_base_unique hp hinj h.symm
      exact Filter.Eventually.of_forall (fun t ht => lt_irrefl _ ht.2)
    · exact (hcJ.eventually_lt hcK h).mono (fun t ht h => (not_lt_of_ge ht.le) h.2)

private theorem ramseyLift_restrict_period {p u b t : ℝ} (hp : 0 < p) {m : ℕ}
    (hrange : ∀ k : Fin m, ramseyLift p u b k 0 t ∈ Set.Ico 0 p)
    (k : Fin m) (z : ℤ)
    (hx : ramseyLift p u b k z t ∈ Set.Ioo 0 (2*p)) :
    z = 0 ∨ z = 1 := by
  have he : ramseyLift p u b k z t = ramseyLift p u b k 0 t + (z : ℝ)*p := by
    unfold ramseyLift
    push_cast
    ring
  by_contra hz
  rcases (by omega : z ≤ -1 ∨ 2 ≤ z) with h | h
  · have hc : (z : ℝ) ≤ -1 := by exact_mod_cast h
    linarith [hx.1, (hrange k).2, mul_le_mul_of_nonneg_right hc hp.le]
  · have hc : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    linarith [hx.2, (hrange k).1, mul_le_mul_of_nonneg_right hc hp.le]

private theorem ramseyLift_gap_near_base {p u b : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (hinj : Function.Injective (ramseyBasePoint (m:=m) p u b))
    (i j : Fin m) (periodEnd : ℤ) (hEnd : periodEnd = 0 ∨ periodEnd = 1)
    (hgap : ∀ x, periodicMem p (ramseyPoints p m u b) x →
      x ∉ Set.Ioo (ramseyLift p u b i 0 b) (ramseyLift p u b j periodEnd b)) :
    ∀ᶠ t in 𝓝 b,
      ∀ x, periodicMem p (ramseyPoints p m u t) x →
        x ∉ Set.Ioo (ramseyLift p u b i 0 t) (ramseyLift p u b j periodEnd t) := by
  have hrange := ramseyLift_near_base_in_range hp hm hinj
  have hf0 : ∀ᶠ t in 𝓝 b, ∀ k : Fin m, ramseyLift p u b k 0 t ∉
      Set.Ioo (ramseyLift p u b i 0 t) (ramseyLift p u b j periodEnd t) := by
    rw [Filter.eventually_all]
    intro k
    apply ramseyLift_preserves_outside hp hinj
    exact hgap _ ((ramseyLift_mem p u b b m _).mpr ⟨k,0,rfl⟩)
  have hf1 : ∀ᶠ t in 𝓝 b, ∀ k : Fin m, ramseyLift p u b k 1 t ∉
      Set.Ioo (ramseyLift p u b i 0 t) (ramseyLift p u b j periodEnd t) := by
    rw [Filter.eventually_all]
    intro k
    apply ramseyLift_preserves_outside hp hinj
    exact hgap _ ((ramseyLift_mem p u b b m _).mpr ⟨k,1,rfl⟩)
  filter_upwards [hrange, hf0, hf1] with t ht h0 h1
  intro x hx hg
  obtain ⟨k,z,rfl⟩ := (ramseyLift_mem p u b t m x).mp hx
  have hhi : ramseyLift p u b j periodEnd t < 2*p := by
    rcases hEnd with rfl | rfl
    · linarith [(ht j).2]
    · have heq : ramseyLift p u b j 1 t = ramseyLift p u b j 0 t + p := by
        simp [ramseyLift]
        ring
      linarith [(ht j).2]
  have hbounds : ramseyLift p u b k z t ∈ Set.Ioo 0 (2*p) :=
    ⟨lt_of_le_of_lt (ht i).1 hg.1, hg.2.trans hhi⟩
  rcases ramseyLift_restrict_period hp ht k z hbounds with rfl | rfl
  · exact h0 k hg
  · exact h1 k hg

theorem ramseyGap_attained_endpoints {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u b : ℝ) :
    ∃ (i j : Fin m) (periodEnd : ℤ), (periodEnd = 0 ∨ periodEnd = 1) ∧
      ramseyLift p u b j periodEnd b - ramseyLift p u b i 0 b = ramseyCircleGap p m u b ∧
      ∀ x, periodicMem p (ramseyPoints p m u b) x →
        x ∉ Set.Ioo (ramseyLift p u b i 0 b) (ramseyLift p u b j periodEnd b) := by
  obtain ⟨x,y,hxy,hx,hy,hgap⟩ := circularGap_realized_points p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  obtain ⟨i, hi, hxi⟩ := (ramseyPoints_mem p m u b x).mp hx
  have hleft : ramseyLift p u b ⟨i,hi⟩ 0 b = x := by
    rw [hxi, ramseyLift_base]
    simp [ramseyBasePoint]
  have hRight (r : ℝ) (hr : r ∈ ramseyPoints p m u b) :
      ∃ j : Fin m, ramseyBasePoint p u b j = r := by
    obtain ⟨j,hj,hrj⟩ := (ramseyPoints_mem p m u b r).mp hr
    exact ⟨⟨j,hj⟩,hrj.symm⟩
  rcases hy with hy | ⟨r,hr,hy⟩
  · obtain ⟨j,hj⟩ := hRight y hy
    have hrw : ramseyLift p u b j 0 b = y := by rw [ramseyLift_base, hj]; simp
    refine ⟨⟨i,hi⟩,j,0,Or.inl rfl,?_⟩
    rw [hleft,hrw,ramseyCircleGap_eq_circularGap]
    exact ⟨hxy,hgap⟩
  · obtain ⟨j,hj⟩ := hRight r hr
    have hrw : ramseyLift p u b j 1 b = y := by rw [ramseyLift_base, hj, hy]; simp
    refine ⟨⟨i,hi⟩,j,1,Or.inr rfl,?_⟩
    rw [hleft,hrw,ramseyCircleGap_eq_circularGap]
    exact ⟨hxy,hgap⟩

theorem ramseyGap_max_has_collision {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 2 ≤ m) (u b : ℝ)
    (hmax : ramseyMaxGap p m u = ramseyCircleGap p m u b) :
    ¬ Function.Injective (ramseyBasePoint (m:=m) p u b) := by
  intro hinj
  have hmpos : 0 < m := by omega
  obtain ⟨i,j,z,hz,hlen,hgap⟩ := ramseyGap_attained_endpoints hp hmpos u b
  have hneq : i ≠ j := by
    intro heq
    subst j
    rcases hz with rfl | rfl
    · have hpos := circularGap_pos p (ramseyPoints p m u b)
        (ramseyPoints_length_pos p hmpos u b) (ramseyPoints_in_range hp m u b)
      rw [ramseyCircleGap_eq_circularGap] at hlen
      linarith
    · obtain ⟨k,hk⟩ : ∃ k : Fin m, k ≠ i := by
        by_cases h0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun he => by
            have h := congrArg Fin.val he
            simp [h0] at h⟩
        · exact ⟨⟨0, hmpos⟩, fun he => h0 (congrArg Fin.val he).symm⟩
      have hneq' : ramseyBasePoint p u b k ≠ ramseyBasePoint p u b i :=
        fun he => hk (hinj he)
      have hki : ramseyBasePoint p u b k ∈ Set.Ico 0 p := ramseyResidue_in_range hp _
      have hii : ramseyBasePoint p u b i ∈ Set.Ico 0 p := ramseyResidue_in_range hp _
      rcases lt_or_gt_of_ne hneq' with h | h
      · have hmem := (ramseyLift_mem p u b b m _).mpr
          ⟨k,1,rfl⟩
        apply hgap _ hmem
        rw [ramseyLift_base, ramseyLift_base, ramseyLift_base]
        norm_num only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero]
        exact ⟨by linarith [hki.1,hii.2], by linarith⟩
      · have hmem := (ramseyLift_mem p u b b m _).mpr
          ⟨k,0,rfl⟩
        apply hgap _ hmem
        rw [ramseyLift_base, ramseyLift_base, ramseyLift_base]
        norm_num only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero]
        exact ⟨h, by linarith [hki.2,hii.1]⟩
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhds_iff.mp
    (ramseyLift_gap_near_base hp hmpos hinj i j z hz hgap)
  obtain ⟨δ,habs,hdir⟩ : ∃ δ : ℝ, |δ| < ε ∧
      0 < δ * ((i.val : ℝ) - (j.val : ℝ)) := by
    have hs : (i.val : ℝ) ≠ (j.val : ℝ) := by
      exact_mod_cast (fun he : i.val = j.val => hneq (Fin.ext he))
    rcases lt_or_gt_of_ne hs with h | h
    · refine ⟨-(ε/2), ?_, mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr h)⟩
      rw [abs_neg,abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    · refine ⟨ε/2, ?_, mul_pos (by linarith) (sub_pos.mpr h)⟩
      rw [abs_of_pos (by linarith : 0 < ε/2)]
      linarith
  let t := b+δ
  have ht : t ∈ Metric.ball b ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [t]
    rw [add_sub_cancel_left]
    exact habs
  have hnew := emptyArc_length_le p hp (ramseyPoints p m u t)
    (ramseyPoints_length_pos p hmpos u t) (ramseyPoints_in_range hp m u t)
    _ _ (hnear ht)
  rw [← ramseyCircleGap_eq_circularGap] at hnew
  have hinc : ramseyLift p u b j z t - ramseyLift p u b i 0 t =
      ramseyCircleGap p m u b + δ * ((i.val : ℝ) - (j.val : ℝ)) := by
    rw [← hlen]
    unfold ramseyLift
    dsimp [t]
    ring
  have hbdd : BddAbove (Set.range (ramseyCircleGap p m u)) :=
    ⟨p, by rintro _ ⟨β,rfl⟩; exact ramseyCircleGap_le_period hp hmpos u β⟩
  have hglobal : ramseyCircleGap p m u t ≤ ramseyCircleGap p m u b := by
    rw [← hmax]
    exact le_csSup hbdd (Set.mem_range_self _)
  linarith
