import OMAReductions.R_oeis_a254680_R1
import Mathlib

-- Step oeis-a254680.R1.H1: hypothesis H1 of reduction oeis-a254680.R1
-- Credit: @NickLeko

/-!
For each `1 ≤ n ≤ 100` we exhibit `m` (the least one, found by a search) with `r m = n`, where
`r m` counts `x(x+1)/2 + (2y)² + z(3z+1)/2 = m`. The count is computed exactly in the kernel:
`x` and `y` are bounded by the first triangular number / even square above `m`, and for fixed
`x, y` the only possible `z` is `(√(24c+1) - 1)/6` since `24·z(3z+1)/2 + 1 = (6z+1)²`.
-/

namespace OMA254680H1

open OMA.S_oeis_a254680 Finset

/-- The only candidate `z` with `z(3z+1)/2 = c`. -/
def zOf (c : ℕ) : ℕ := (Nat.sqrt (24 * c + 1) - 1) / 6

lemma zOf_eq (z : ℕ) : zOf (z * (3 * z + 1) / 2) = z := by
  unfold zOf
  have hev : 2 ∣ z * (3 * z + 1) := by
    rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Dvd.dvd.mul_right ⟨k, by omega⟩ _
    · exact Dvd.dvd.mul_left ⟨3 * k + 2, by omega⟩ _
  have hc : 24 * (z * (3 * z + 1) / 2) + 1 = (6 * z + 1) * (6 * z + 1) := by
    obtain ⟨q, hq⟩ := hev
    rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
    nlinarith [hq]
  rw [hc, Nat.sqrt_eq]
  omega

/-- At most one `z` solves `z(3z+1)/2 = c`, namely `zOf c`. -/
lemma sum_z (c K : ℕ) :
    (∑ z ∈ range K, if z * (3 * z + 1) / 2 = c then 1 else 0) =
      if zOf c < K ∧ zOf c * (3 * zOf c + 1) / 2 = c then 1 else 0 := by
  by_cases h : zOf c < K ∧ zOf c * (3 * zOf c + 1) / 2 = c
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
  if x * (x + 1) / 2 + (2 * y) ^ 2 ≤ m then
    (if zOf (m - (x * (x + 1) / 2 + (2 * y) ^ 2)) < m + 1 ∧
        zOf (m - (x * (x + 1) / 2 + (2 * y) ^ 2)) *
          (3 * zOf (m - (x * (x + 1) / 2 + (2 * y) ^ 2)) + 1) / 2 =
          m - (x * (x + 1) / 2 + (2 * y) ^ 2) then 1 else 0)
  else 0

lemma inner (m x y : ℕ) :
    (∑ z ∈ range (m + 1), if x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = m
      then 1 else 0) = G m x y := by
  unfold G
  by_cases hle : x * (x + 1) / 2 + (2 * y) ^ 2 ≤ m
  · rw [if_pos hle, ← sum_z]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = m
    · rw [if_pos hz, if_pos (by omega)]
    · rw [if_neg hz, if_neg (by omega)]
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by omega)]

theorem r_eq (m bx by_ : ℕ) (hbx : m < (bx + 1) * (bx + 2) / 2)
    (hby : m < (2 * (by_ + 1)) ^ 2) (hbxm : bx ≤ m) (hbym : by_ ≤ m) :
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
    have hS : (2 * (by_ + 1)) ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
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
theorem w1 : r 1 = 1 := by
  rw [r_eq 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w2 : r 3 = 2 := by
  rw [r_eq 3 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w3 : r 7 = 3 := by
  rw [r_eq 7 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w4 : r 17 = 4 := by
  rw [r_eq 17 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w5 : r 21 = 5 := by
  rw [r_eq 21 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w6 : r 51 = 6 := by
  rw [r_eq 51 9 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w7 : r 66 = 7 := by
  rw [r_eq 66 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w8 : r 72 = 8 := by
  rw [r_eq 72 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w9 : r 157 = 9 := by
  rw [r_eq 157 17 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w10 : r 147 = 10 := by
  rw [r_eq 147 16 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w11 : r 121 = 11 := by
  rw [r_eq 121 15 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w12 : r 136 = 12 := by
  rw [r_eq 136 16 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w13 : r 246 = 13 := by
  rw [r_eq 246 21 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w14 : r 297 = 14 := by
  rw [r_eq 297 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w15 : r 332 = 15 := by
  rw [r_eq 332 25 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w16 : r 367 = 16 := by
  rw [r_eq 367 26 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w17 : r 402 = 17 := by
  rw [r_eq 402 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w18 : r 506 = 18 := by
  rw [r_eq 506 31 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w19 : r 547 = 19 := by
  rw [r_eq 547 32 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w20 : r 577 = 20 := by
  rw [r_eq 577 33 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w21 : r 677 = 21 := by
  rw [r_eq 677 36 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w22 : r 796 = 22 := by
  rw [r_eq 796 39 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w23 : r 892 = 23 := by
  rw [r_eq 892 41 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w24 : r 731 = 24 := by
  rw [r_eq 731 37 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w25 : r 926 = 25 := by
  rw [r_eq 926 42 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w26 : r 1216 = 26 := by
  rw [r_eq 1216 48 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w27 : r 1116 = 27 := by
  rw [r_eq 1116 46 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w28 : r 976 = 28 := by
  rw [r_eq 976 43 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w29 : r 1181 = 29 := by
  rw [r_eq 1181 48 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w30 : r 1402 = 30 := by
  rw [r_eq 1402 52 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w31 : r 1556 = 31 := by
  rw [r_eq 1556 55 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w32 : r 1416 = 32 := by
  rw [r_eq 1416 52 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w33 : r 1507 = 33 := by
  rw [r_eq 1507 54 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w34 : r 1496 = 34 := by
  rw [r_eq 1496 54 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w35 : r 2287 = 35 := by
  rw [r_eq 2287 67 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w36 : r 1622 = 36 := by
  rw [r_eq 1622 56 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w37 : r 1977 = 37 := by
  rw [r_eq 1977 62 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w38 : r 2112 = 38 := by
  rw [r_eq 2112 64 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w39 : r 1942 = 39 := by
  rw [r_eq 1942 61 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w40 : r 2131 = 40 := by
  rw [r_eq 2131 64 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w41 : r 2017 = 41 := by
  rw [r_eq 2017 63 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w42 : r 2882 = 42 := by
  rw [r_eq 2882 75 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w43 : r 2767 = 43 := by
  rw [r_eq 2767 73 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w44 : r 2501 = 44 := by
  rw [r_eq 2501 70 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w45 : r 3162 = 45 := by
  rw [r_eq 3162 79 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w46 : r 3671 = 46 := by
  rw [r_eq 3671 85 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w47 : r 3097 = 47 := by
  rw [r_eq 3097 78 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w48 : r 3187 = 48 := by
  rw [r_eq 3187 79 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w49 : r 3047 = 49 := by
  rw [r_eq 3047 77 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w50 : r 3762 = 50 := by
  rw [r_eq 3762 86 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w51 : r 3867 = 51 := by
  rw [r_eq 3867 87 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w52 : r 2952 = 52 := by
  rw [r_eq 2952 76 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w53 : r 4356 = 53 := by
  rw [r_eq 4356 92 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w54 : r 4111 = 54 := by
  rw [r_eq 4111 90 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w55 : r 4826 = 55 := by
  rw [r_eq 4826 97 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w56 : r 5112 = 56 := by
  rw [r_eq 5112 100 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w57 : r 5211 = 57 := by
  rw [r_eq 5211 101 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w58 : r 4811 = 58 := by
  rw [r_eq 4811 97 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w59 : r 4686 = 59 := by
  rw [r_eq 4686 96 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w60 : r 5461 = 60 := by
  rw [r_eq 5461 104 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w61 : r 4917 = 61 := by
  rw [r_eq 4917 98 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w62 : r 5596 = 62 := by
  rw [r_eq 5596 105 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w63 : r 5406 = 63 := by
  rw [r_eq 5406 103 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w64 : r 5372 = 64 := by
  rw [r_eq 5372 103 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w65 : r 6256 = 65 := by
  rw [r_eq 6256 111 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w66 : r 5346 = 66 := by
  rw [r_eq 5346 102 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w67 : r 6267 = 67 := by
  rw [r_eq 6267 111 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w68 : r 5882 = 68 := by
  rw [r_eq 5882 107 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w69 : r 5176 = 69 := by
  rw [r_eq 5176 101 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w70 : r 7166 = 70 := by
  rw [r_eq 7166 119 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w71 : r 7572 = 71 := by
  rw [r_eq 7572 122 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w72 : r 8657 = 72 := by
  rw [r_eq 8657 131 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w73 : r 7607 = 73 := by
  rw [r_eq 7607 122 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w74 : r 8146 = 74 := by
  rw [r_eq 8146 127 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w75 : r 8137 = 75 := by
  rw [r_eq 8137 127 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w76 : r 9207 = 76 := by
  rw [r_eq 9207 135 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w77 : r 6802 = 77 := by
  rw [r_eq 6802 116 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w78 : r 8976 = 78 := by
  rw [r_eq 8976 133 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w79 : r 8881 = 79 := by
  rw [r_eq 8881 132 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w80 : r 9431 = 80 := by
  rw [r_eq 9431 136 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w81 : r 8916 = 81 := by
  rw [r_eq 8916 133 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w82 : r 8661 = 82 := by
  rw [r_eq 8661 131 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w83 : r 9046 = 83 := by
  rw [r_eq 9046 134 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w84 : r 9257 = 84 := by
  rw [r_eq 9257 135 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w85 : r 9376 = 85 := by
  rw [r_eq 9376 136 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w86 : r 10307 = 86 := by
  rw [r_eq 10307 143 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w87 : r 10652 = 87 := by
  rw [r_eq 10652 145 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w88 : r 10432 = 88 := by
  rw [r_eq 10432 143 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w89 : r 10806 = 89 := by
  rw [r_eq 10806 146 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w90 : r 11686 = 90 := by
  rw [r_eq 11686 152 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w91 : r 10377 = 91 := by
  rw [r_eq 10377 143 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w92 : r 10986 = 92 := by
  rw [r_eq 10986 147 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w93 : r 13116 = 93 := by
  rw [r_eq 13116 161 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w94 : r 12427 = 94 := by
  rw [r_eq 12427 157 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w95 : r 13492 = 95 := by
  rw [r_eq 13492 163 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w96 : r 14212 = 96 := by
  rw [r_eq 14212 168 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w97 : r 12941 = 97 := by
  rw [r_eq 12941 160 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w98 : r 13162 = 98 := by
  rw [r_eq 13162 161 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w99 : r 15122 = 99 := by
  rw [r_eq 15122 173 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem w100 : r 15676 = 100 := by
  rw [r_eq 15676 176 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

theorem main_H1 : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact ⟨1, by norm_num, w1⟩
  · exact ⟨3, by norm_num, w2⟩
  · exact ⟨7, by norm_num, w3⟩
  · exact ⟨17, by norm_num, w4⟩
  · exact ⟨21, by norm_num, w5⟩
  · exact ⟨51, by norm_num, w6⟩
  · exact ⟨66, by norm_num, w7⟩
  · exact ⟨72, by norm_num, w8⟩
  · exact ⟨157, by norm_num, w9⟩
  · exact ⟨147, by norm_num, w10⟩
  · exact ⟨121, by norm_num, w11⟩
  · exact ⟨136, by norm_num, w12⟩
  · exact ⟨246, by norm_num, w13⟩
  · exact ⟨297, by norm_num, w14⟩
  · exact ⟨332, by norm_num, w15⟩
  · exact ⟨367, by norm_num, w16⟩
  · exact ⟨402, by norm_num, w17⟩
  · exact ⟨506, by norm_num, w18⟩
  · exact ⟨547, by norm_num, w19⟩
  · exact ⟨577, by norm_num, w20⟩
  · exact ⟨677, by norm_num, w21⟩
  · exact ⟨796, by norm_num, w22⟩
  · exact ⟨892, by norm_num, w23⟩
  · exact ⟨731, by norm_num, w24⟩
  · exact ⟨926, by norm_num, w25⟩
  · exact ⟨1216, by norm_num, w26⟩
  · exact ⟨1116, by norm_num, w27⟩
  · exact ⟨976, by norm_num, w28⟩
  · exact ⟨1181, by norm_num, w29⟩
  · exact ⟨1402, by norm_num, w30⟩
  · exact ⟨1556, by norm_num, w31⟩
  · exact ⟨1416, by norm_num, w32⟩
  · exact ⟨1507, by norm_num, w33⟩
  · exact ⟨1496, by norm_num, w34⟩
  · exact ⟨2287, by norm_num, w35⟩
  · exact ⟨1622, by norm_num, w36⟩
  · exact ⟨1977, by norm_num, w37⟩
  · exact ⟨2112, by norm_num, w38⟩
  · exact ⟨1942, by norm_num, w39⟩
  · exact ⟨2131, by norm_num, w40⟩
  · exact ⟨2017, by norm_num, w41⟩
  · exact ⟨2882, by norm_num, w42⟩
  · exact ⟨2767, by norm_num, w43⟩
  · exact ⟨2501, by norm_num, w44⟩
  · exact ⟨3162, by norm_num, w45⟩
  · exact ⟨3671, by norm_num, w46⟩
  · exact ⟨3097, by norm_num, w47⟩
  · exact ⟨3187, by norm_num, w48⟩
  · exact ⟨3047, by norm_num, w49⟩
  · exact ⟨3762, by norm_num, w50⟩
  · exact ⟨3867, by norm_num, w51⟩
  · exact ⟨2952, by norm_num, w52⟩
  · exact ⟨4356, by norm_num, w53⟩
  · exact ⟨4111, by norm_num, w54⟩
  · exact ⟨4826, by norm_num, w55⟩
  · exact ⟨5112, by norm_num, w56⟩
  · exact ⟨5211, by norm_num, w57⟩
  · exact ⟨4811, by norm_num, w58⟩
  · exact ⟨4686, by norm_num, w59⟩
  · exact ⟨5461, by norm_num, w60⟩
  · exact ⟨4917, by norm_num, w61⟩
  · exact ⟨5596, by norm_num, w62⟩
  · exact ⟨5406, by norm_num, w63⟩
  · exact ⟨5372, by norm_num, w64⟩
  · exact ⟨6256, by norm_num, w65⟩
  · exact ⟨5346, by norm_num, w66⟩
  · exact ⟨6267, by norm_num, w67⟩
  · exact ⟨5882, by norm_num, w68⟩
  · exact ⟨5176, by norm_num, w69⟩
  · exact ⟨7166, by norm_num, w70⟩
  · exact ⟨7572, by norm_num, w71⟩
  · exact ⟨8657, by norm_num, w72⟩
  · exact ⟨7607, by norm_num, w73⟩
  · exact ⟨8146, by norm_num, w74⟩
  · exact ⟨8137, by norm_num, w75⟩
  · exact ⟨9207, by norm_num, w76⟩
  · exact ⟨6802, by norm_num, w77⟩
  · exact ⟨8976, by norm_num, w78⟩
  · exact ⟨8881, by norm_num, w79⟩
  · exact ⟨9431, by norm_num, w80⟩
  · exact ⟨8916, by norm_num, w81⟩
  · exact ⟨8661, by norm_num, w82⟩
  · exact ⟨9046, by norm_num, w83⟩
  · exact ⟨9257, by norm_num, w84⟩
  · exact ⟨9376, by norm_num, w85⟩
  · exact ⟨10307, by norm_num, w86⟩
  · exact ⟨10652, by norm_num, w87⟩
  · exact ⟨10432, by norm_num, w88⟩
  · exact ⟨10806, by norm_num, w89⟩
  · exact ⟨11686, by norm_num, w90⟩
  · exact ⟨10377, by norm_num, w91⟩
  · exact ⟨10986, by norm_num, w92⟩
  · exact ⟨13116, by norm_num, w93⟩
  · exact ⟨12427, by norm_num, w94⟩
  · exact ⟨13492, by norm_num, w95⟩
  · exact ⟨14212, by norm_num, w96⟩
  · exact ⟨12941, by norm_num, w97⟩
  · exact ⟨13162, by norm_num, w98⟩
  · exact ⟨15122, by norm_num, w99⟩
  · exact ⟨15676, by norm_num, w100⟩

end OMA254680H1

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := OMA254680H1.main_H1
