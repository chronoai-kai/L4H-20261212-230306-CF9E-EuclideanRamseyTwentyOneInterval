import GapRows

theorem checkTwentyOneRow20 : checkedGapRow 20 = true := by decide +kernel

theorem checkTwentyOneWitness :
    ratGap 33 21 (3/10) (1149/70) = 45/7 := by decide +kernel
