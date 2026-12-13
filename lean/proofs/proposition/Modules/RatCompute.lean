import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Sort

def ratResidue (p x : ℚ) : ℚ := x - (⌊x/p⌋ : ℚ)*p

def ratSortedPoints (p : ℚ) (m : ℕ) (u b : ℚ) : List ℚ :=
  List.insertionSort (· ≤ ·) ((List.range m).map fun k : ℕ =>
    ratResidue p (-u * (k*k : ℕ) - b*k))

def ratGapOfPoints (p : ℚ) (xs : List ℚ) : ℚ :=
  ((xs.zip xs.tail).map (fun pair => pair.2-pair.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

def ratGap (p : ℚ) (m : ℕ) (u b : ℚ) : ℚ :=
  ratGapOfPoints p (ratSortedPoints p m u b)
