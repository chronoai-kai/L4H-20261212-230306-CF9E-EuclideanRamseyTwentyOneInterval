import Target
import Attainment
import Collision

private theorem collision_parameter {p : ℝ} {m : ℕ}
    (u b : ℝ) (i j : Fin m) (hij : i < j)
    (hcol : ramseyBasePoint p u b i = ramseyBasePoint p u b j) :
    ∃ h : ℕ, h < j.val-i.val ∧
      ∃ z : ℤ, b = p*h/(j.val-i.val : ℕ) - u*(i.val+j.val : ℕ) + (z : ℝ)*p := by
  let d := j.val - i.val
  have hle : i.val ≤ j.val := hij.le
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  let q (k : Fin m) := -u*(k.val : ℝ)^2 - b*k.val
  let diff : ℤ := ⌊q i/p⌋ - ⌊q j/p⌋
  have hformula : (d : ℝ) * (b + u*(i.val+j.val : ℕ)) = (diff : ℝ)*p := by
    have h0 : q i - (⌊q i/p⌋ : ℝ)*p = q j - (⌊q j/p⌋ : ℝ)*p := hcol
    have hq : (d : ℝ) * (b + u*(i.val+j.val : ℕ)) = q i - q j := by
      dsimp [d,q]
      rw [Nat.cast_sub hle, Nat.cast_add]
      ring
    rw [hq]
    dsimp [diff]
    push_cast
    linarith
  let h := (diff % (d : ℤ)).toNat
  have hhZ : (h : ℤ) = diff % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne')
  have hhd : h < d := by
    exact_mod_cast (show (h : ℤ) < (d : ℤ) from hhZ ▸ Int.emod_lt_of_pos diff hdZ)
  let z := diff / (d : ℤ)
  have hsplit : (h : ℤ) + z * (d : ℤ) = diff := by
    rw [hhZ]
    exact Int.emod_add_ediv_mul diff (d : ℤ)
  have hsplitR : (h : ℝ) + (z : ℝ) * d = (diff : ℝ) := by exact_mod_cast hsplit
  refine ⟨h,hhd,z,?_⟩
  change b = p*h/(d : ℝ) - u*(i.val+j.val : ℕ) + (z : ℝ)*p
  field_simp
  rw [← hsplitR] at hformula
  linarith

theorem ramsey_at_collision (p m : ℕ) (hp : 0 < p) (hm : 2 ≤ m)
    (u : ℚ) :
    ∃ i j h : ℕ, i < j ∧ j < m ∧ h < j-i ∧
      ramseyMaxGap p m u = ramseyCircleGap p m u
        ((p : ℝ)*h/(j-i : ℕ) - (u : ℝ)*(i+j : ℕ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm' : 0 < m := by omega
  obtain ⟨b,hmax⟩ := ramseyCircleGap_attained hp' hm' (u : ℝ)
  have hn := ramseyGap_max_has_collision hp' hm (u : ℝ) b hmax
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  have finish (i j : Fin m) (hlt : i < j)
      (heq : ramseyBasePoint (p : ℝ) (u : ℝ) b i = ramseyBasePoint (p : ℝ) (u : ℝ) b j) :
      ∃ i j h : ℕ, i < j ∧ j < m ∧ h < j-i ∧
        ramseyMaxGap p m u = ramseyCircleGap p m u
          ((p : ℝ)*h/(j-i : ℕ) - (u : ℝ)*(i+j : ℕ)) := by
    obtain ⟨h,hh,z,hb⟩ := collision_parameter (u : ℝ) b i j hlt heq
    refine ⟨i.val,j.val,h,hlt,j.isLt,hh,?_⟩
    rw [hmax,hb]
    exact (ramseyCircleGap_periodic hp' hm' (u : ℝ)).int_mul z _
  rcases lt_or_gt_of_ne hne with h | h
  · exact finish i j h hij
  · exact finish j i h hij.symm
