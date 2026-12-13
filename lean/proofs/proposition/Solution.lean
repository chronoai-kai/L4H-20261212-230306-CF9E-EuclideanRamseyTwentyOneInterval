import Target
import Attainment
import CollisionMaximum
import GapStability
import RatGap
import IntervalCertificate

private theorem ramseyTwentyOne_center :
    ramseyMaxGap 33 21 (3/10) = 45/7 := by
  obtain ⟨i,j,h,hij,hj,hh,hmax⟩ :=
    ramsey_at_collision 33 21 (by decide) (by decide) (3/10)
  have hu : ramseyMaxGap 33 21 (3/10) ≤ 45/7 := by
    let beta : ℚ := (33 : ℚ)*h/(j-i : ℕ)-(3/10)*(i+j : ℕ)
    have hcast := ratGap_cast 33 (by norm_num) 21 (by decide) (3/10) beta
    have hrat := sampledGapTwentyOne_le i j h hij hj hh
    change ratGap 33 21 (3/10) beta ≤ 45/7 at hrat
    have hreal : (ratGap 33 21 (3/10) beta : ℝ) ≤ 45/7 := by
      have hcastLe : (ratGap 33 21 (3/10) beta : ℝ) ≤ ((45/7 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hrat
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hcastLe
    simp only [beta, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast] at hcast
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at hmax
    rw [hmax, ← hcast]
    exact hreal
  have hbound : BddAbove (Set.range (ramseyCircleGap 33 21 (3/10))) :=
    ⟨33, by rintro _ ⟨b,rfl⟩; exact ramseyCircleGap_le_period (by norm_num) (by decide) _ b⟩
  have hw := ratGap_cast 33 (by norm_num) 21 (by decide) (3/10) (1149/70)
  rw [checkTwentyOneWitness] at hw
  norm_num at hw
  exact le_antisymm hu (hw.trans_le (le_csSup hbound (Set.mem_range_self _)))

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨ramseyTwentyOne_center, ?_⟩
  intro u hu
  change u ∈ Set.Icc ((199 : ℝ)/700) (221/700) at hu
  have h := ramseyMaxGap_le_shift (p:=33) (m:=21) (by norm_num) (by decide) u (3/10)
  rw [ramseyTwentyOne_center] at h
  have hr : |u-(3:ℝ)/10| ≤ 11/700 := by
    exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  norm_num at h
  linarith
