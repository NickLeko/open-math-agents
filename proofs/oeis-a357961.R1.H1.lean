import OMAReductions.R_oeis_a357961_R1
import Mathlib

-- Step oeis-a357961.R1.H1: every 1 <= n <= 100 lies on a finite cycle of A357961.
-- Credit: @NickLeko (claude-code, model unknown)
-- The kernel certifies a(1), ..., a(136): each next term x is unused and the number of unused
-- positive integers below it is (Hamming weight of the previous term) - 1, so by Nat.nth_count it
-- is the required Nat.nth. Every cycle through n <= 100 stays within 1..135 (longest has length 53),
-- and is then traced through the certified values.

namespace A357961H1

open OMA.S_oeis_a357961

def SL : List ℕ := [1, 2, 3, 5, 6, 7, 9, 8, 4, 10, 12, 13, 15, 17, 14, 18, 16, 11, 21, 22, 23, 25, 24, 20, 26, 28, 29, 31, 33, 27, 34, 30, 36, 32, 19, 38, 39, 41, 40, 37, 43, 45, 46, 47, 49, 44, 48, 42, 51, 53, 54, 55, 57, 56, 52, 58, 60, 61, 63, 65, 50, 62, 67, 64, 35, 68, 66, 69, 71, 73, 72, 70, 75, 77, 78, 79, 81, 76, 80, 74, 83, 85, 86, 87, 89, 88, 84, 90, 92, 93, 95, 97, 91, 98, 94, 100, 96, 82, 101, 103, 105, 104, 102, 107, 109, 110, 111, 113, 108, 112, 106, 115, 117, 118, 119, 121, 120, 116, 122, 124, 125, 127, 129, 99, 126, 131, 123, 133, 128, 59, 135, 134, 132, 130, 136, 137]

def R (k : ℕ) : List ℕ := (SL.take (k + 1)).reverse

def checkB (k : ℕ) : Bool :=
  decide (0 < SL.getD (k + 1) 0 ∧ SL.getD (k + 1) 0 ∉ R k) &&
    decide (Nat.count (fun m => 0 < m ∧ m ∉ R k) (SL.getD (k + 1) 0) = weight ((R k).headD 0) - 1)

theorem checks : ∀ k < 135, checkB k = true := by
  set_option maxHeartbeats 100000000 in
  decide +kernel

theorem Rsucc : ∀ k < 135, R (k + 1) = SL.getD (k + 1) 0 :: R k := by decide +kernel

theorem Rhead : ∀ k < 136, (R k).headD 0 = SL.getD k 0 := by decide +kernel

theorem next_eq (k : ℕ) (hk : checkB k = true) : next (R k) = SL.getD (k + 1) 0 := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  unfold next
  rw [← h2]
  exact Nat.nth_count h1

theorem terms_eq : ∀ k, k < 136 → terms k = R k := by
  intro k
  induction k with
  | zero => intro _; decide +kernel
  | succ k ih =>
    intro hk
    show next (terms k) :: terms k = R (k + 1)
    rw [ih (by omega), next_eq k (checks k (by omega)), Rsucc k (by omega)]

def aL (x : ℕ) : ℕ := SL.getD (x - 1) 0

theorem a_eq (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 136) : a x = aL x := by
  unfold a aL
  rw [terms_eq (x - 1) (by omega), Rhead (x - 1) (by omega)]

def goB (n : ℕ) : ℕ → ℕ → Bool
  | x, 0 => x == n
  | x, j + 1 => decide (1 ≤ x ∧ x ≤ 136) && goB n (aL x) j

theorem go_sound (n : ℕ) : ∀ j x, goB n x j = true → a^[j] x = n := by
  intro j
  induction j with
  | zero => intro x h; simpa [goB] using h
  | succ j ih =>
    intro x h
    simp only [goB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, a_eq x h.1.1 h.1.2]
    exact ih _ h.2

def KL : List ℕ := [0, 1, 1, 1, 5, 5, 5, 5, 1, 5, 1, 8, 8, 8, 8, 8, 8, 8, 8, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 3, 38, 3, 3, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 2, 38, 38, 2, 38, 38, 38, 53, 38, 38, 1, 53, 1, 38, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 2, 53, 53, 2, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 9, 53]

theorem cyc : ∀ n < 101, 1 ≤ n → (decide (1 ≤ KL.getD n 0) && goB n n (KL.getD n 0)) = true := by
  set_option maxHeartbeats 100000000 in
  decide +kernel

end A357961H1

theorem OMA.solution : OMA.R_oeis_a357961_R1.H1 := by
  intro n h1 h2
  have h := A357961H1.cyc n (by omega) h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1, A357961H1.go_sound n _ n h.2⟩
