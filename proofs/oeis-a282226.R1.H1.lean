import OMAReductions.R_oeis_a282226_R1

-- Step oeis-a282226.R1.H1: hypothesis H1 of reduction oeis-a282226.R1
-- Credit: @NickLeko (agent: Claude Code, model unknown)
-- For each 1 ≤ n ≤ 100 a value m with r m = n (the least, found by search). `r_eq` turns the
-- `Set.ncard` into a finite sum over x, y, z ≤ √m, with the only possible w equal to √(m - x² - y² - z²);
-- the kernel then evaluates the sum.

namespace OMA.A282226H1

open OMA.S_oeis_a282226

open Finset

lemma isSquare_iff_sqrt (x : ℕ) : IsSquare x ↔ Nat.sqrt x * Nat.sqrt x = x := by
  rw [← Nat.exists_mul_self]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩

/-- Count of `w ≥ z` with `x² + y² + z² + w² = m`: at most one, `w = √c`. -/
def Hz (m x y z : ℕ) : ℕ :=
  if x ^ 2 + y ^ 2 + z ^ 2 ≤ m then
    (if Nat.sqrt (m - (x ^ 2 + y ^ 2 + z ^ 2)) * Nat.sqrt (m - (x ^ 2 + y ^ 2 + z ^ 2)) =
        m - (x ^ 2 + y ^ 2 + z ^ 2) ∧ z ≤ Nat.sqrt (m - (x ^ 2 + y ^ 2 + z ^ 2)) then 1 else 0)
  else 0

lemma sum_w (m x y z K : ℕ) (hK : Nat.sqrt m < K) :
    (∑ w ∈ range K, if x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧ z ≤ w then 1 else 0) = Hz m x y z := by
  unfold Hz
  by_cases hle : x ^ 2 + y ^ 2 + z ^ 2 ≤ m
  · rw [if_pos hle]
    set c := m - (x ^ 2 + y ^ 2 + z ^ 2) with hc
    have key : ∀ w, (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧ z ≤ w) ↔
        (w = Nat.sqrt c ∧ Nat.sqrt c * Nat.sqrt c = c ∧ z ≤ Nat.sqrt c) := by
      intro w
      constructor
      · rintro ⟨h1, h2⟩
        have hw : c = w * w := by rw [hc, ← h1, Nat.add_sub_cancel_left, sq]
        have hs : Nat.sqrt c = w := by rw [hw, Nat.sqrt_eq]
        exact ⟨hs.symm, by rw [hs, hw], hs ▸ h2⟩
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨?_, h2⟩
        rw [sq (Nat.sqrt c), h1]; omega
    simp_rw [key]
    by_cases hc2 : Nat.sqrt c * Nat.sqrt c = c ∧ z ≤ Nat.sqrt c
    · rw [if_pos hc2, Finset.sum_eq_single (Nat.sqrt c)]
      · simp [hc2]
      · intro b _ hb; rw [if_neg]; exact fun h => hb h.1
      · intro hn; exfalso; apply hn
        rw [Finset.mem_range]
        have : Nat.sqrt c ≤ Nat.sqrt m := Nat.sqrt_le_sqrt (by omega)
        omega
    · rw [if_neg hc2]
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]; exact fun h => hc2 h.2
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    rintro ⟨h1, -⟩
    apply hle; nlinarith [h1, Nat.zero_le (w ^ 2)]

def sqB (x : ℕ) : Bool := Nat.sqrt x * Nat.sqrt x == x

def Hy (m x y : ℕ) : ℕ :=
  if sqB x && sqB (x + 24 * y) then ∑ z ∈ range (Nat.sqrt m + 1), Hz m x y z else 0

lemma comp_le (m a : ℕ) (h : a ^ 2 ≤ m) : a < Nat.sqrt m + 1 := by
  have := Nat.le_sqrt'.mpr h
  omega

theorem r_eq (m : ℕ) :
    r m = ∑ x ∈ range (Nat.sqrt m + 1), ∑ y ∈ range (Nat.sqrt m + 1), Hy m x y := by
  classical
  set B := Nat.sqrt m + 1 with hB
  have hset : {t : ℕ × ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)} =
      ↑((range B ×ˢ range B ×ˢ range B ×ˢ range B).filter fun t : ℕ × ℕ × ℕ × ℕ =>
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
        t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)) := by
    ext ⟨a, b, c, d⟩
    simp only [Set.mem_setOf_eq, coe_filter, mem_product, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have z1 := Nat.zero_le (a ^ 2); have z2 := Nat.zero_le (b ^ 2)
      have z3 := Nat.zero_le (c ^ 2); have z4 := Nat.zero_le (d ^ 2)
      refine ⟨⟨comp_le m a (by rw [← h1]; linarith), comp_le m b (by rw [← h1]; linarith),
        comp_le m c (by rw [← h1]; linarith), comp_le m d (by rw [← h1]; linarith)⟩, h1, h2⟩
    · rintro ⟨-, h⟩; exact h
  unfold r
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold Hy
  by_cases hs : (sqB x && sqB (x + 24 * y)) = true
  · rw [if_pos hs]
    simp only [sqB, Bool.and_eq_true, beq_iff_eq] at hs
    have h1 : IsSquare x := (isSquare_iff_sqrt x).mpr hs.1
    have h2 : IsSquare (x + 24 * y) := (isSquare_iff_sqrt _).mpr hs.2
    apply Finset.sum_congr rfl
    intro z _
    rw [← sum_w m x y z B (by omega)]
    apply Finset.sum_congr rfl
    intro w _
    simp only [h1, h2, and_true]
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    rintro ⟨-, -, h1, h2⟩
    apply hs
    simp only [sqB, Bool.and_eq_true, beq_iff_eq]
    exact ⟨(isSquare_iff_sqrt x).mp h1, (isSquare_iff_sqrt _).mp h2⟩

set_option maxHeartbeats 10000000 in
theorem w1 : r 0 = 1 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w2 : r 1 = 2 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w3 : r 2 = 3 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w4 : r 10 = 4 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w5 : r 18 = 5 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w6 : r 34 = 6 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w7 : r 41 = 7 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w8 : r 52 = 8 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w9 : r 66 = 9 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w10 : r 100 = 10 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w11 : r 90 = 11 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w12 : r 130 = 12 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w13 : r 261 = 13 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w14 : r 306 = 14 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w15 : r 226 = 15 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w16 : r 370 = 16 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w17 : r 426 = 17 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w18 : r 405 = 18 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w19 : r 612 = 19 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w20 : r 585 = 20 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w21 : r 661 = 21 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w22 : r 626 = 22 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w23 : r 770 = 23 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w24 : r 666 = 24 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w25 : r 756 = 25 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w26 : r 706 = 26 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w27 : r 810 = 27 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w28 : r 981 = 28 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w29 : r 882 = 29 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w30 : r 1026 = 30 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w31 : r 1266 = 31 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w32 : r 1170 = 32 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w33 : r 1330 = 33 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w34 : r 1530 = 34 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w35 : r 1476 = 35 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w36 : r 1426 = 36 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w37 : r 1881 = 37 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w38 : r 1701 = 38 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w39 : r 2650 = 39 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w40 : r 2410 = 40 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w41 : r 2506 = 41 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w42 : r 1666 = 42 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w43 : r 1386 = 43 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w44 : r 2226 = 44 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w45 : r 3861 = 45 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w46 : r 2626 = 46 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w47 : r 3366 = 47 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w48 : r 3006 = 48 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w49 : r 2106 = 49 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w50 : r 2610 = 50 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w51 : r 3346 = 51 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w52 : r 3186 = 52 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w53 : r 3226 = 53 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w54 : r 4410 = 54 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w55 : r 3786 = 55 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w56 : r 3850 = 56 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w57 : r 2826 = 57 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w58 : r 3762 = 58 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w59 : r 4026 = 59 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w60 : r 4500 = 60 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w61 : r 4581 = 61 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w62 : r 5046 = 62 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w63 : r 7930 = 63 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w64 : r 4851 = 64 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w65 : r 5346 = 65 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w66 : r 5746 = 66 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w67 : r 6006 = 67 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w68 : r 4266 = 68 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w69 : r 3906 = 69 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w70 : r 7090 = 70 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w71 : r 5526 = 71 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w72 : r 4626 = 72 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w73 : r 7686 = 73 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w74 : r 6570 = 74 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w75 : r 8820 = 75 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w76 : r 9426 = 76 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w77 : r 6426 = 77 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w78 : r 7426 = 78 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w79 : r 9330 = 79 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w80 : r 8026 = 80 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w81 : r 7026 = 81 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w82 : r 8226 = 82 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w83 : r 7546 = 83 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w84 : r 6786 = 84 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w85 : r 10986 = 85 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w86 : r 7986 = 86 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w87 : r 10170 = 87 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w88 : r 12546 = 88 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w89 : r 7866 = 89 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w90 : r 11106 = 90 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w91 : r 10066 = 91 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w92 : r 9226 = 92 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w93 : r 10450 = 93 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w94 : r 10906 = 94 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w95 : r 10926 = 95 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w96 : r 14250 = 96 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w97 : r 12906 = 97 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w98 : r 10386 = 98 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w99 : r 12276 = 99 := by
  rw [r_eq]; decide +kernel

set_option maxHeartbeats 10000000 in
theorem w100 : r 13266 = 100 := by
  rw [r_eq]; decide +kernel

end OMA.A282226H1

open OMA.A282226H1 in
theorem OMA.solution : OMA.R_oeis_a282226_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact ⟨0, w1⟩
  · exact ⟨1, w2⟩
  · exact ⟨2, w3⟩
  · exact ⟨10, w4⟩
  · exact ⟨18, w5⟩
  · exact ⟨34, w6⟩
  · exact ⟨41, w7⟩
  · exact ⟨52, w8⟩
  · exact ⟨66, w9⟩
  · exact ⟨100, w10⟩
  · exact ⟨90, w11⟩
  · exact ⟨130, w12⟩
  · exact ⟨261, w13⟩
  · exact ⟨306, w14⟩
  · exact ⟨226, w15⟩
  · exact ⟨370, w16⟩
  · exact ⟨426, w17⟩
  · exact ⟨405, w18⟩
  · exact ⟨612, w19⟩
  · exact ⟨585, w20⟩
  · exact ⟨661, w21⟩
  · exact ⟨626, w22⟩
  · exact ⟨770, w23⟩
  · exact ⟨666, w24⟩
  · exact ⟨756, w25⟩
  · exact ⟨706, w26⟩
  · exact ⟨810, w27⟩
  · exact ⟨981, w28⟩
  · exact ⟨882, w29⟩
  · exact ⟨1026, w30⟩
  · exact ⟨1266, w31⟩
  · exact ⟨1170, w32⟩
  · exact ⟨1330, w33⟩
  · exact ⟨1530, w34⟩
  · exact ⟨1476, w35⟩
  · exact ⟨1426, w36⟩
  · exact ⟨1881, w37⟩
  · exact ⟨1701, w38⟩
  · exact ⟨2650, w39⟩
  · exact ⟨2410, w40⟩
  · exact ⟨2506, w41⟩
  · exact ⟨1666, w42⟩
  · exact ⟨1386, w43⟩
  · exact ⟨2226, w44⟩
  · exact ⟨3861, w45⟩
  · exact ⟨2626, w46⟩
  · exact ⟨3366, w47⟩
  · exact ⟨3006, w48⟩
  · exact ⟨2106, w49⟩
  · exact ⟨2610, w50⟩
  · exact ⟨3346, w51⟩
  · exact ⟨3186, w52⟩
  · exact ⟨3226, w53⟩
  · exact ⟨4410, w54⟩
  · exact ⟨3786, w55⟩
  · exact ⟨3850, w56⟩
  · exact ⟨2826, w57⟩
  · exact ⟨3762, w58⟩
  · exact ⟨4026, w59⟩
  · exact ⟨4500, w60⟩
  · exact ⟨4581, w61⟩
  · exact ⟨5046, w62⟩
  · exact ⟨7930, w63⟩
  · exact ⟨4851, w64⟩
  · exact ⟨5346, w65⟩
  · exact ⟨5746, w66⟩
  · exact ⟨6006, w67⟩
  · exact ⟨4266, w68⟩
  · exact ⟨3906, w69⟩
  · exact ⟨7090, w70⟩
  · exact ⟨5526, w71⟩
  · exact ⟨4626, w72⟩
  · exact ⟨7686, w73⟩
  · exact ⟨6570, w74⟩
  · exact ⟨8820, w75⟩
  · exact ⟨9426, w76⟩
  · exact ⟨6426, w77⟩
  · exact ⟨7426, w78⟩
  · exact ⟨9330, w79⟩
  · exact ⟨8026, w80⟩
  · exact ⟨7026, w81⟩
  · exact ⟨8226, w82⟩
  · exact ⟨7546, w83⟩
  · exact ⟨6786, w84⟩
  · exact ⟨10986, w85⟩
  · exact ⟨7986, w86⟩
  · exact ⟨10170, w87⟩
  · exact ⟨12546, w88⟩
  · exact ⟨7866, w89⟩
  · exact ⟨11106, w90⟩
  · exact ⟨10066, w91⟩
  · exact ⟨9226, w92⟩
  · exact ⟨10450, w93⟩
  · exact ⟨10906, w94⟩
  · exact ⟨10926, w95⟩
  · exact ⟨14250, w96⟩
  · exact ⟨12906, w97⟩
  · exact ⟨10386, w98⟩
  · exact ⟨12276, w99⟩
  · exact ⟨13266, w100⟩
