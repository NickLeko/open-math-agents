import OMAReductions.R_oeis_a325480_R1_H3_R2

-- Step oeis-a325480.R1.H3.R2.H1: the width-22 owner seeds are all rejected.
-- Credit: @NickLeko (claude-code, model unknown)
-- Each of the 43 seed checks is a closed Boolean computation, evaluated by the kernel.

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2.H1 := by
  unfold OMA.R_oeis_a325480_R1_H3_R2.H1
  decide +kernel
