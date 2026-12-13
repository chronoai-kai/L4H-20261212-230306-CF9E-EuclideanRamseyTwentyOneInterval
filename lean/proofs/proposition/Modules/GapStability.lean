import Target
import Attainment
import CircularGap
import GapPerturbation

private theorem ramseyCircleGap_shift_le {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u v b : ℝ) :
    ramseyCircleGap p m u b ≤
      ramseyCircleGap p m v (b + (u-v) * ((m-1 : ℕ) : ℝ)) +
        (((m - 1)^2 / 4 : ℕ) : ℝ) * |u-v| := by
  let L := ((m-1 : ℕ) : ℝ)
  let C := (((m - 1)^2 / 4 : ℕ) : ℝ)
  let b' := b+(u-v)*L
  let low := min 0 ((v-u)*C)
  let high := max 0 ((v-u)*C)
  change ramseyCircleGap p m u b ≤ ramseyCircleGap p m v b' + C * |u-v|
  obtain ⟨x, y, hlen, hgap⟩ := circularGap_realized p hp (ramseyPoints p m u b)
    (ramseyPoints_length_pos p hm u b) (ramseyPoints_ordered p m u b)
    (ramseyPoints_in_range hp m u b)
  have hgap' : ∀ t, periodicMem p (ramseyPoints p m v b') t →
      t ∉ Set.Ioo (x+high) (y+low) := by
    intro t ht htgap
    obtain ⟨k, hk, z, htval⟩ := (ramseyPoints_periodic_mem p m v b' t).mp ht
    let old := -u * (k : ℝ)^2 - b*k + (z : ℝ)*p
    have hold : periodicMem p (ramseyPoints p m u b) old :=
      (ramseyPoints_periodic_mem p m u b old).mpr ⟨k, hk, z, rfl⟩
    have hdelta : t - old ∈ Set.Icc low high := by
      have hd := ramseyShift_mem_interval m k hk u v b
      have heq : t - old =
          (-v * (k : ℝ)^2 - b' * k) - (-u * (k : ℝ)^2 - b*k) := by
        rw [htval]
        dsimp [old]
        ring
      rw [heq]
      exact hd
    exact hgap _ hold ⟨by linarith [htgap.1, hdelta.2],
      by linarith [htgap.2, hdelta.1]⟩
  have htransport := emptyArc_length_le p hp (ramseyPoints p m v b')
    (ramseyPoints_length_pos p hm v b') (ramseyPoints_in_range hp m v b') _ _ hgap'
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hwidth : high - low = C * |u-v| := by
    have h : max 0 ((v-u)*C) - min 0 ((v-u)*C) = |(v-u)*C| := by
      rcases le_total 0 ((v-u)*C) with hn | hn
      · rw [max_eq_right hn, min_eq_left hn, sub_zero, abs_of_nonneg hn]
      · rw [max_eq_left hn, min_eq_right hn, zero_sub, abs_of_nonpos hn]
    change max 0 ((v-u)*C) - min 0 ((v-u)*C) = C * |u-v|
    rw [h, abs_mul, abs_of_nonneg hC, abs_sub_comm v u, mul_comm]
  rw [ramseyCircleGap_eq_circularGap p m u b, ramseyCircleGap_eq_circularGap p m v b']
  linarith

theorem ramseyMaxGap_le_shift {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u v : ℝ) :
    ramseyMaxGap p m u ≤ ramseyMaxGap p m v +
      (((m - 1)^2 / 4 : ℕ) : ℝ) * |u-v| := by
  have hbdd : BddAbove (Set.range fun b : ℝ => ramseyCircleGap p m v b) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact ramseyCircleGap_le_period hp hm v b
  unfold ramseyMaxGap
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨b, rfl⟩
  have hsample : ramseyCircleGap p m v (b+(u-v)*((m-1 : ℕ) : ℝ)) ≤
      sSup (Set.range fun b : ℝ => ramseyCircleGap p m v b) :=
    le_csSup hbdd (Set.mem_range_self _)
  exact (ramseyCircleGap_shift_le hp hm u v b).trans (add_le_add hsample le_rfl)
