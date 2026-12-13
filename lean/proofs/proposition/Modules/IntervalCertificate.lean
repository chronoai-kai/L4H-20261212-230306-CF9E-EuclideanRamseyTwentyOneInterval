import Mathlib
import GapRow00
import GapRow01
import GapRow02
import GapRow03
import GapRow04
import GapRow05
import GapRow06
import GapRow07
import GapRow08
import GapRow09
import GapRow10
import GapRow11
import GapRow12
import GapRow13
import GapRow14
import GapRow15
import GapRow16
import GapRow17
import GapRow18
import GapRow19
import GapRow20

private theorem checkedGapRows (i : Fin 21) : checkedGapRow i.val = true := by
  fin_cases i
  · exact checkTwentyOneRow00
  · exact checkTwentyOneRow01
  · exact checkTwentyOneRow02
  · exact checkTwentyOneRow03
  · exact checkTwentyOneRow04
  · exact checkTwentyOneRow05
  · exact checkTwentyOneRow06
  · exact checkTwentyOneRow07
  · exact checkTwentyOneRow08
  · exact checkTwentyOneRow09
  · exact checkTwentyOneRow10
  · exact checkTwentyOneRow11
  · exact checkTwentyOneRow12
  · exact checkTwentyOneRow13
  · exact checkTwentyOneRow14
  · exact checkTwentyOneRow15
  · exact checkTwentyOneRow16
  · exact checkTwentyOneRow17
  · exact checkTwentyOneRow18
  · exact checkTwentyOneRow19
  · exact checkTwentyOneRow20

theorem sampledGapTwentyOne_le (i j h : ℕ) (hij : i < j) (hj : j < 21)
    (hh : h < j - i) : sampledGapTwentyOne i j h ≤ 45/7 := by
  have hrow := checkedGapRows ⟨i, hij.trans hj⟩
  unfold checkedGapRow at hrow
  have hblock := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hblock h (List.mem_range.mpr hh))
