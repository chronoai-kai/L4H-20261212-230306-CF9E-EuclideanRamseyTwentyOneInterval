import RatCompute

def sampledGapTwentyOne (i j h : ℕ) : ℚ :=
  ratGap 33 21 (3/10) ((33 : ℚ)*h/(j-i : ℕ)-(3/10)*(i+j : ℕ))

def checkedGapRow (i : ℕ) : Bool :=
  (List.range 21).all fun j =>
    (List.range (j-i)).all fun h => decide (sampledGapTwentyOne i j h ≤ 45/7)
