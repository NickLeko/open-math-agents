import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H1: each coefficient (2431 * 18!) / (i + 1),
-- i < 18, is at least 19 and divisible by every prime q ≤ 17.
-- Credit: @NickLeko (claude-code, model unknown)
-- The kernel checks the stronger fact that every 2 ≤ q ≤ 17 divides each coefficient; a prime is
-- at least 2.

namespace Erdos396H1

theorem key : ∀ i < 18, 19 ≤ (2431 * Nat.factorial 18) / (i + 1) ∧
    ∀ q < 18, 2 ≤ q → q ∣ (2431 * Nat.factorial 18) / (i + 1) := by
  decide +kernel

end Erdos396H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro i hi
  obtain ⟨h1, h2⟩ := Erdos396H1.key i hi
  exact ⟨h1, fun q hq hq17 => h2 q (by omega) hq.two_le⟩
