import OMAReductions.R_oeis_a254617_R1
import Mathlib

-- Step oeis-a254617.R1.H1: hypothesis H1 of reduction oeis-a254617.R1
-- Credit: @NickLeko

/-!
For each `1 ≤ n ≤ 100` we exhibit `m` (the least one, found by a search) with `r m = n`, where
`r m` counts `x(x+1)/2 + y(3y+1)/2 + z(3z-1)/2 = m`. The count is computed exactly in the kernel:
`x` and `y` are bounded by the first triangular / pentagonal number above `m`, and for fixed
`x, y` the only possible `z` is `(√(24c+1) + 1)/6` since `24·z(3z-1)/2 + 1 = (6z-1)²`.
-/

namespace OMA254617H1

open OMA.S_oeis_a254617 Finset

/-- The only candidate `z` with `z(3z-1)/2 = c`. -/
def zOf (c : ℕ) : ℕ := (Nat.sqrt (24 * c + 1) + 1) / 6

lemma zOf_eq (z : ℕ) : zOf (z * (3 * z - 1) / 2) = z := by
  unfold zOf
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · norm_num
  have hev : 2 ∣ z * (3 * z - 1) := by
    rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Dvd.dvd.mul_right ⟨k, by omega⟩ _
    · exact Dvd.dvd.mul_left ⟨3 * k + 1, by omega⟩ _
  have hc : 24 * (z * (3 * z - 1) / 2) + 1 = (6 * z - 1) * (6 * z - 1) := by
    obtain ⟨q, hq⟩ := hev
    rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
    have h3 : 1 ≤ 3 * z := by omega
    have h6 : 1 ≤ 6 * z := by omega
    have hq' : (z : ℤ) * (3 * z - 1) = 2 * q := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hq
      push_cast [Nat.cast_sub h3] at this
      linarith
    zify [h6]
    nlinarith [hq']
  rw [hc, Nat.sqrt_eq]
  omega

/-- At most one `z` solves `z(3z-1)/2 = c`, namely `zOf c`. -/
lemma sum_z (c K : ℕ) :
    (∑ z ∈ range K, if z * (3 * z - 1) / 2 = c then 1 else 0) =
      if zOf c < K ∧ zOf c * (3 * zOf c - 1) / 2 = c then 1 else 0 := by
  by_cases h : zOf c < K ∧ zOf c * (3 * zOf c - 1) / 2 = c
  · rw [if_pos h, Finset.sum_eq_single (zOf c)]
    · simp [h.2]
    · intro b _ hne
      rw [if_neg]
      intro hb
      exact hne (by rw [← hb, zOf_eq])
    · intro hn
      exact absurd (Finset.mem_range.mpr h.1) hn
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z hz
    rw [if_neg]
    intro hb
    have hzc : zOf c = z := by rw [← hb, zOf_eq]
    exact h ⟨hzc ▸ Finset.mem_range.mp hz, hzc ▸ hb⟩

/-- The inner count for fixed `x, y`. -/
def G (m x y : ℕ) : ℕ :=
  if x * (x + 1) / 2 + y * (3 * y + 1) / 2 ≤ m then
    (if zOf (m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2)) < m + 1 ∧
        zOf (m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2)) *
          (3 * zOf (m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2)) - 1) / 2 =
          m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2) then 1 else 0)
  else 0

lemma inner (m x y : ℕ) :
    (∑ z ∈ range (m + 1), if x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m
      then 1 else 0) = G m x y := by
  unfold G
  by_cases hle : x * (x + 1) / 2 + y * (3 * y + 1) / 2 ≤ m
  · rw [if_pos hle, ← sum_z]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m
    · rw [if_pos hz, if_pos (by omega)]
    · rw [if_neg hz, if_neg (by omega)]
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by omega)]

theorem r_eq (m bx by_ : ℕ) (hbx : m < (bx + 1) * (bx + 2) / 2)
    (hby : m < (by_ + 1) * (3 * (by_ + 1) + 1) / 2) (hbxm : bx ≤ m) (hbym : by_ ≤ m) :
    r m = ∑ x ∈ range (bx + 1), ∑ y ∈ range (by_ + 1), G m x y := by
  unfold r
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]
  simp_rw [inner]
  symm
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (by omega : bx + 1 ≤ m + 1))]
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega : by_ + 1 ≤ m + 1))
    intro y _ hy
    have hy' : by_ + 1 ≤ y := by simpa using hy
    have hP : (by_ + 1) * (3 * (by_ + 1) + 1) / 2 ≤ y * (3 * y + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hy' (by omega))
    unfold G
    rw [if_neg (by omega)]
  · intro x _ hx
    have hx' : bx + 1 ≤ x := by simpa using hx
    have hT : (bx + 1) * (bx + 2) / 2 ≤ x * (x + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hx' (by omega))
    apply Finset.sum_eq_zero
    intro y _
    unfold G
    rw [if_neg (by omega)]

set_option maxRecDepth 100000 in
theorem w1 : r 49 = 1 := by
  rw [r_eq 49 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w2 : r 1 = 2 := by
  rw [r_eq 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w3 : r 3 = 3 := by
  rw [r_eq 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w4 : r 20 = 4 := by
  rw [r_eq 20 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w5 : r 8 = 5 := by
  rw [r_eq 8 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w6 : r 15 = 6 := by
  rw [r_eq 15 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w7 : r 30 = 7 := by
  rw [r_eq 30 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w8 : r 22 = 8 := by
  rw [r_eq 22 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w9 : r 58 = 9 := by
  rw [r_eq 58 10 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w10 : r 48 = 10 := by
  rw [r_eq 48 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w11 : r 93 = 11 := by
  rw [r_eq 93 13 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w12 : r 78 = 12 := by
  rw [r_eq 78 12 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w13 : r 92 = 13 := by
  rw [r_eq 92 13 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w14 : r 148 = 14 := by
  rw [r_eq 148 16 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w15 : r 113 = 15 := by
  rw [r_eq 113 14 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w16 : r 127 = 16 := by
  rw [r_eq 127 15 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w17 : r 155 = 17 := by
  rw [r_eq 155 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w18 : r 198 = 18 := by
  rw [r_eq 198 19 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w19 : r 197 = 19 := by
  rw [r_eq 197 19 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w20 : r 323 = 20 := by
  rw [r_eq 323 24 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w21 : r 268 = 21 := by
  rw [r_eq 268 22 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w22 : r 272 = 22 := by
  rw [r_eq 272 22 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w23 : r 288 = 23 := by
  rw [r_eq 288 23 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w24 : r 345 = 24 := by
  rw [r_eq 345 25 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w25 : r 358 = 25 := by
  rw [r_eq 358 26 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w26 : r 338 = 26 := by
  rw [r_eq 338 25 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w27 : r 555 = 27 := by
  rw [r_eq 555 32 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w28 : r 568 = 28 := by
  rw [r_eq 568 33 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w29 : r 443 = 29 := by
  rw [r_eq 443 29 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w30 : r 498 = 30 := by
  rw [r_eq 498 31 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w31 : r 612 = 31 := by
  rw [r_eq 612 34 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w32 : r 547 = 32 := by
  rw [r_eq 547 32 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w33 : r 653 = 33 := by
  rw [r_eq 653 35 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w34 : r 730 = 34 := by
  rw [r_eq 730 37 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w35 : r 708 = 35 := by
  rw [r_eq 708 37 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w36 : r 687 = 36 := by
  rw [r_eq 687 36 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w37 : r 722 = 37 := by
  rw [r_eq 722 37 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w38 : r 778 = 38 := by
  rw [r_eq 778 38 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w39 : r 1002 = 39 := by
  rw [r_eq 1002 44 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w40 : r 897 = 40 := by
  rw [r_eq 897 41 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w41 : r 1107 = 41 := by
  rw [r_eq 1107 46 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w42 : r 1030 = 42 := by
  rw [r_eq 1030 44 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w43 : r 1112 = 43 := by
  rw [r_eq 1112 46 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w44 : r 1205 = 44 := by
  rw [r_eq 1205 48 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w45 : r 1535 = 45 := by
  rw [r_eq 1535 54 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w46 : r 1343 = 46 := by
  rw [r_eq 1343 51 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w47 : r 1458 = 47 := by
  rw [r_eq 1458 53 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w48 : r 1093 = 48 := by
  rw [r_eq 1093 46 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w49 : r 1203 = 49 := by
  rw [r_eq 1203 48 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w50 : r 1588 = 50 := by
  rw [r_eq 1588 55 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w51 : r 1548 = 51 := by
  rw [r_eq 1548 55 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w52 : r 1822 = 52 := by
  rw [r_eq 1822 59 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w53 : r 1623 = 53 := by
  rw [r_eq 1623 56 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w54 : r 2162 = 54 := by
  rw [r_eq 2162 65 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w55 : r 2208 = 55 := by
  rw [r_eq 2208 65 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w56 : r 1577 = 56 := by
  rw [r_eq 1577 55 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w57 : r 1497 = 57 := by
  rw [r_eq 1497 54 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w58 : r 1948 = 58 := by
  rw [r_eq 1948 61 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w59 : r 2228 = 59 := by
  rw [r_eq 2228 66 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w60 : r 2473 = 60 := by
  rw [r_eq 2473 69 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w61 : r 2207 = 61 := by
  rw [r_eq 2207 65 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w62 : r 2193 = 62 := by
  rw [r_eq 2193 65 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w63 : r 2302 = 63 := by
  rw [r_eq 2302 67 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w64 : r 2017 = 64 := by
  rw [r_eq 2017 63 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w65 : r 2283 = 65 := by
  rw [r_eq 2283 67 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w66 : r 2087 = 66 := by
  rw [r_eq 2087 64 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w67 : r 2542 = 67 := by
  rw [r_eq 2542 70 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w68 : r 2708 = 68 := by
  rw [r_eq 2708 73 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w69 : r 2438 = 69 := by
  rw [r_eq 2438 69 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w70 : r 2512 = 70 := by
  rw [r_eq 2512 70 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w71 : r 3282 = 71 := by
  rw [r_eq 3282 80 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w72 : r 3733 = 72 := by
  rw [r_eq 3733 85 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w73 : r 3348 = 73 := by
  rw [r_eq 3348 81 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w74 : r 2967 = 74 := by
  rw [r_eq 2967 76 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w75 : r 3417 = 75 := by
  rw [r_eq 3417 82 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w76 : r 2988 = 76 := by
  rw [r_eq 2988 76 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w77 : r 3018 = 77 := by
  rw [r_eq 3018 77 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w78 : r 3257 = 78 := by
  rw [r_eq 3257 80 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w79 : r 4005 = 79 := by
  rw [r_eq 4005 89 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w80 : r 3513 = 80 := by
  rw [r_eq 3513 83 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w81 : r 3732 = 81 := by
  rw [r_eq 3732 85 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w82 : r 3373 = 82 := by
  rw [r_eq 3373 81 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w83 : r 3473 = 83 := by
  rw [r_eq 3473 82 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w84 : r 4357 = 84 := by
  rw [r_eq 4357 92 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w85 : r 3667 = 85 := by
  rw [r_eq 3667 85 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w86 : r 4223 = 86 := by
  rw [r_eq 4223 91 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w87 : r 4192 = 87 := by
  rw [r_eq 4192 91 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w88 : r 5228 = 88 := by
  rw [r_eq 5228 101 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w89 : r 4122 = 89 := by
  rw [r_eq 4122 90 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w90 : r 4397 = 90 := by
  rw [r_eq 4397 93 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w91 : r 4318 = 91 := by
  rw [r_eq 4318 92 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w92 : r 4682 = 92 := by
  rw [r_eq 4682 96 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w93 : r 4747 = 93 := by
  rw [r_eq 4747 96 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w94 : r 5438 = 94 := by
  rw [r_eq 5438 103 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w95 : r 5088 = 95 := by
  rw [r_eq 5088 100 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w96 : r 5097 = 96 := by
  rw [r_eq 5097 100 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w97 : r 4943 = 97 := by
  rw [r_eq 4943 98 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w98 : r 5662 = 98 := by
  rw [r_eq 5662 105 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w99 : r 5237 = 99 := by
  rw [r_eq 5237 101 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w100 : r 5077 = 100 := by
  rw [r_eq 5077 100 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem main_H1 : OMA.R_oeis_a254617_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact ⟨49, by norm_num, w1⟩
  · exact ⟨1, by norm_num, w2⟩
  · exact ⟨3, by norm_num, w3⟩
  · exact ⟨20, by norm_num, w4⟩
  · exact ⟨8, by norm_num, w5⟩
  · exact ⟨15, by norm_num, w6⟩
  · exact ⟨30, by norm_num, w7⟩
  · exact ⟨22, by norm_num, w8⟩
  · exact ⟨58, by norm_num, w9⟩
  · exact ⟨48, by norm_num, w10⟩
  · exact ⟨93, by norm_num, w11⟩
  · exact ⟨78, by norm_num, w12⟩
  · exact ⟨92, by norm_num, w13⟩
  · exact ⟨148, by norm_num, w14⟩
  · exact ⟨113, by norm_num, w15⟩
  · exact ⟨127, by norm_num, w16⟩
  · exact ⟨155, by norm_num, w17⟩
  · exact ⟨198, by norm_num, w18⟩
  · exact ⟨197, by norm_num, w19⟩
  · exact ⟨323, by norm_num, w20⟩
  · exact ⟨268, by norm_num, w21⟩
  · exact ⟨272, by norm_num, w22⟩
  · exact ⟨288, by norm_num, w23⟩
  · exact ⟨345, by norm_num, w24⟩
  · exact ⟨358, by norm_num, w25⟩
  · exact ⟨338, by norm_num, w26⟩
  · exact ⟨555, by norm_num, w27⟩
  · exact ⟨568, by norm_num, w28⟩
  · exact ⟨443, by norm_num, w29⟩
  · exact ⟨498, by norm_num, w30⟩
  · exact ⟨612, by norm_num, w31⟩
  · exact ⟨547, by norm_num, w32⟩
  · exact ⟨653, by norm_num, w33⟩
  · exact ⟨730, by norm_num, w34⟩
  · exact ⟨708, by norm_num, w35⟩
  · exact ⟨687, by norm_num, w36⟩
  · exact ⟨722, by norm_num, w37⟩
  · exact ⟨778, by norm_num, w38⟩
  · exact ⟨1002, by norm_num, w39⟩
  · exact ⟨897, by norm_num, w40⟩
  · exact ⟨1107, by norm_num, w41⟩
  · exact ⟨1030, by norm_num, w42⟩
  · exact ⟨1112, by norm_num, w43⟩
  · exact ⟨1205, by norm_num, w44⟩
  · exact ⟨1535, by norm_num, w45⟩
  · exact ⟨1343, by norm_num, w46⟩
  · exact ⟨1458, by norm_num, w47⟩
  · exact ⟨1093, by norm_num, w48⟩
  · exact ⟨1203, by norm_num, w49⟩
  · exact ⟨1588, by norm_num, w50⟩
  · exact ⟨1548, by norm_num, w51⟩
  · exact ⟨1822, by norm_num, w52⟩
  · exact ⟨1623, by norm_num, w53⟩
  · exact ⟨2162, by norm_num, w54⟩
  · exact ⟨2208, by norm_num, w55⟩
  · exact ⟨1577, by norm_num, w56⟩
  · exact ⟨1497, by norm_num, w57⟩
  · exact ⟨1948, by norm_num, w58⟩
  · exact ⟨2228, by norm_num, w59⟩
  · exact ⟨2473, by norm_num, w60⟩
  · exact ⟨2207, by norm_num, w61⟩
  · exact ⟨2193, by norm_num, w62⟩
  · exact ⟨2302, by norm_num, w63⟩
  · exact ⟨2017, by norm_num, w64⟩
  · exact ⟨2283, by norm_num, w65⟩
  · exact ⟨2087, by norm_num, w66⟩
  · exact ⟨2542, by norm_num, w67⟩
  · exact ⟨2708, by norm_num, w68⟩
  · exact ⟨2438, by norm_num, w69⟩
  · exact ⟨2512, by norm_num, w70⟩
  · exact ⟨3282, by norm_num, w71⟩
  · exact ⟨3733, by norm_num, w72⟩
  · exact ⟨3348, by norm_num, w73⟩
  · exact ⟨2967, by norm_num, w74⟩
  · exact ⟨3417, by norm_num, w75⟩
  · exact ⟨2988, by norm_num, w76⟩
  · exact ⟨3018, by norm_num, w77⟩
  · exact ⟨3257, by norm_num, w78⟩
  · exact ⟨4005, by norm_num, w79⟩
  · exact ⟨3513, by norm_num, w80⟩
  · exact ⟨3732, by norm_num, w81⟩
  · exact ⟨3373, by norm_num, w82⟩
  · exact ⟨3473, by norm_num, w83⟩
  · exact ⟨4357, by norm_num, w84⟩
  · exact ⟨3667, by norm_num, w85⟩
  · exact ⟨4223, by norm_num, w86⟩
  · exact ⟨4192, by norm_num, w87⟩
  · exact ⟨5228, by norm_num, w88⟩
  · exact ⟨4122, by norm_num, w89⟩
  · exact ⟨4397, by norm_num, w90⟩
  · exact ⟨4318, by norm_num, w91⟩
  · exact ⟨4682, by norm_num, w92⟩
  · exact ⟨4747, by norm_num, w93⟩
  · exact ⟨5438, by norm_num, w94⟩
  · exact ⟨5088, by norm_num, w95⟩
  · exact ⟨5097, by norm_num, w96⟩
  · exact ⟨4943, by norm_num, w97⟩
  · exact ⟨5662, by norm_num, w98⟩
  · exact ⟨5237, by norm_num, w99⟩
  · exact ⟨5077, by norm_num, w100⟩

end OMA254617H1

theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 := OMA254617H1.main_H1
