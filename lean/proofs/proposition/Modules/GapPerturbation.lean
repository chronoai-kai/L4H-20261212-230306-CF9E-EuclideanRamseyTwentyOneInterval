import Target

private theorem quadratic_shift_span (m k : ℕ) (hk : k < m) :
    0 ≤ (k : ℝ) * ((m - 1 : ℕ) - (k : ℝ)) ∧
    (k : ℝ) * ((m - 1 : ℕ) - (k : ℝ)) ≤ (((m - 1)^2 / 4 : ℕ) : ℝ) := by
  have hkn : k ≤ m - 1 := by omega
  have hsub : (↑(m - 1 - k) : ℝ) = ((m - 1 : ℕ) : ℝ) - (k : ℝ) :=
    Nat.cast_sub hkn
  have hbound : k * (m - 1 - k) ≤ (m - 1)^2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    have hsum : k + (m - 1 - k) = m - 1 := Nat.add_sub_of_le hkn
    calc
      _ ≤ (k + (m - 1 - k)) ^ 2 := by
        have h : (k : ℤ) * ((m - 1 - k : ℕ) : ℤ) * 4 ≤
            ((k : ℤ) + ((m - 1 - k : ℕ) : ℤ)) ^ 2 := by
          nlinarith only [sq_nonneg ((k : ℤ) - ((m - 1 - k : ℕ) : ℤ))]
        exact_mod_cast h
      _ = _ := by rw [hsum]
  constructor
  · rw [← hsub]
    positivity
  · rw [← hsub]
    exact_mod_cast hbound

theorem ramseyShift_mem_interval (m k : ℕ) (hk : k < m) (u v b : ℝ) :
    let L := ((m - 1 : ℕ) : ℝ)
    let C := (((m - 1)^2 / 4 : ℕ) : ℝ)
    let difference := (-v * (k : ℝ)^2 - (b + (u - v) * L) * k) -
      (-u * (k : ℝ)^2 - b * k)
    difference ∈ Set.Icc (min 0 ((v - u) * C)) (max 0 ((v - u) * C)) := by
  dsimp
  obtain ⟨hpos, hbound⟩ := quadratic_shift_span m k hk
  have h :=
    show (-v * (k : ℝ)^2 - (b + (u - v) * ((m - 1 : ℕ) : ℝ)) * k) -
        (-u * (k : ℝ)^2 - b * k) =
      (v - u) * ((k : ℝ) * (((m - 1 : ℕ) : ℝ) - (k : ℝ))) by ring
  rw [h]
  rcases le_or_gt 0 (v - u) with hdir | hdir
  · exact ⟨(min_le_left _ _).trans (mul_nonneg hdir hpos),
      (mul_le_mul_of_nonneg_left hbound hdir).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hbound hdir.le),
      (mul_nonpos_of_nonpos_of_nonneg hdir.le hpos).trans (le_max_left _ _)⟩
