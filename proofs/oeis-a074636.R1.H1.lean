import OMAReductions.R_oeis_a074636_R1

-- Step oeis-a074636.R1.H1: hypothesis H1 of reduction oeis-a074636.R1
-- Credit: @NickLeko (agent: Claude Code, model unknown)
-- A strict iterative evaluator `go` (pattern matching on the integer forces each value) is proved
-- equal to `b`; for each `n ≤ 300` the index where `b` hits `0` is then checked by the kernel.

namespace OMA.A074636H1

open OMA.S_oeis_a074636

def go : ℕ → ℕ → ℤ → ℤ
  | 0, _, v => v
  | j + 1, k, Int.ofNat a => go j (k + 1) (Int.ofNat a - Int.fdiv k (Int.ofNat a))
  | j + 1, k, Int.negSucc a => go j (k + 1) (Int.negSucc a - Int.fdiv k (Int.negSucc a))

lemma go_succ (j k : ℕ) (v : ℤ) : go (j + 1) k v = go j (k + 1) (v - Int.fdiv k v) := by
  cases v <;> rfl

lemma b_succ (n k : ℕ) (hk : 1 ≤ k) : b n (k + 1) = b n k - Int.fdiv k (b n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [b]; push_cast; rfl

lemma go_b (n j : ℕ) : ∀ k, 1 ≤ k → go j k (b n k) = b n (k + j) := by
  induction j with
  | zero => intro k _; rfl
  | succ j ih =>
    intro k hk
    rw [go_succ, ← b_succ n k hk, ih (k + 1) (by omega)]
    congr 1; omega

lemma go_add (a : ℕ) : ∀ (b k : ℕ) (v : ℤ), go (a + b) k v = go b (k + a) (go a k v) := by
  induction a with
  | zero => intro b k v; simp [go]
  | succ a ih =>
    intro b k v
    rw [show a + 1 + b = (a + b) + 1 by omega, go_succ, go_succ, ih]
    congr 1; omega

lemma of_go (n K : ℕ) (h : go K 1 (n : ℤ) = 0) : ∃ k : ℕ, 1 ≤ k ∧ b n k = 0 :=
  ⟨1 + K, by omega, by rw [← go_b n K 1 le_rfl]; exact h⟩
theorem w1 : go 1 1 (1 : ℤ) = 0 := by decide +kernel
theorem w2 : go 4 1 (2 : ℤ) = 0 := by decide +kernel
theorem w3 : go 4 1 (3 : ℤ) = 0 := by decide +kernel
theorem w4 : go 99 1 (4 : ℤ) = 0 := by decide +kernel
theorem w5 : go 16 1 (5 : ℤ) = 0 := by decide +kernel
theorem w6 : go 11 1 (6 : ℤ) = 0 := by decide +kernel
theorem w7 : go 99 1 (7 : ℤ) = 0 := by decide +kernel
theorem w8 : go 203 1 (8 : ℤ) = 0 := by decide +kernel
theorem w9 : go 170 1 (9 : ℤ) = 0 := by decide +kernel
theorem w10 : go 33 1 (10 : ℤ) = 0 := by decide +kernel
theorem w11 : go 45 1 (11 : ℤ) = 0 := by decide +kernel
theorem w12 : go 18 1 (12 : ℤ) = 0 := by decide +kernel
theorem w13 : go 203 1 (13 : ℤ) = 0 := by decide +kernel
theorem w14 : go 175 1 (14 : ℤ) = 0 := by decide +kernel
theorem w15 : go 79 1 (15 : ℤ) = 0 := by decide +kernel
theorem w16 : go 79 1 (16 : ℤ) = 0 := by decide +kernel
theorem w17 : go 285 1 (17 : ℤ) = 0 := by decide +kernel
theorem w18 : go 27 1 (18 : ℤ) = 0 := by decide +kernel
theorem w19 : go 29 1 (19 : ℤ) = 0 := by decide +kernel
theorem w20 : go 285 1 (20 : ℤ) = 0 := by decide +kernel
theorem w21 : go 45 1 (21 : ℤ) = 0 := by decide +kernel
theorem w22 : go 99 1 (22 : ℤ) = 0 := by decide +kernel
theorem w23 : go 203 1 (23 : ℤ) = 0 := by decide +kernel
theorem w24 : go 79 1 (24 : ℤ) = 0 := by decide +kernel
theorem w25 : go 99 1 (25 : ℤ) = 0 := by decide +kernel
theorem w26 : go 79 1 (26 : ℤ) = 0 := by decide +kernel
theorem w27 : go 99 1 (27 : ℤ) = 0 := by decide +kernel
theorem w28 : go 48 1 (28 : ℤ) = 0 := by decide +kernel
theorem w29 : go 322 1 (29 : ℤ) = 0 := by decide +kernel
theorem w30 : go 170 1 (30 : ℤ) = 0 := by decide +kernel
theorem w31 : go 100 1 (31 : ℤ) = 0 := by decide +kernel
theorem w32 : go 285 1 (32 : ℤ) = 0 := by decide +kernel
theorem w33 : go 50 1 (33 : ℤ) = 0 := by decide +kernel
theorem w34 : go 2545 1 (34 : ℤ) = 0 := by decide +kernel
theorem w35 : go 170 1 (35 : ℤ) = 0 := by decide +kernel
theorem w36 : go 99 1 (36 : ℤ) = 0 := by decide +kernel
theorem w37 : go 170 1 (37 : ℤ) = 0 := by decide +kernel
theorem w38 : go 903 1 (38 : ℤ) = 0 := by decide +kernel
theorem w39 : go 175 1 (39 : ℤ) = 0 := by decide +kernel
theorem w40 : go 903 1 (40 : ℤ) = 0 := by decide +kernel
theorem w41 : go 107 1 (41 : ℤ) = 0 := by decide +kernel
theorem w42 : go 203 1 (42 : ℤ) = 0 := by decide +kernel
theorem w43 : go 129 1 (43 : ℤ) = 0 := by decide +kernel
theorem w44 : go 203 1 (44 : ℤ) = 0 := by decide +kernel
theorem w45 : go 322 1 (45 : ℤ) = 0 := by decide +kernel
theorem w46 : go 229 1 (46 : ℤ) = 0 := by decide +kernel
theorem w47 : go 73 1 (47 : ℤ) = 0 := by decide +kernel
theorem c48_0 : go 20000 1 (48 : ℤ) = (-19570 : ℤ) := by decide +kernel
theorem c48_1 : go 20000 20001 (-19570 : ℤ) = (15478 : ℤ) := by decide +kernel
theorem c48_2 : go 20000 40001 (15478 : ℤ) = (3411 : ℤ) := by decide +kernel
theorem c48_3 : go 1304 60001 (3411 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w48 : go 61304 1 (48 : ℤ) = 0 := by
  rw [show (61304 : ℕ) = 20000 + 41304 by norm_num, go_add, c48_0]
  simp only [Nat.reduceAdd]
  rw [show (41304 : ℕ) = 20000 + 21304 by norm_num, go_add, c48_1]
  simp only [Nat.reduceAdd]
  rw [show (21304 : ℕ) = 20000 + 1304 by norm_num, go_add, c48_2]
  simp only [Nat.reduceAdd]
  exact c48_3
theorem w49 : go 159 1 (49 : ℤ) = 0 := by decide +kernel
theorem w50 : go 285 1 (50 : ℤ) = 0 := by decide +kernel
theorem w51 : go 285 1 (51 : ℤ) = 0 := by decide +kernel
theorem w52 : go 131 1 (52 : ℤ) = 0 := by decide +kernel
theorem w53 : go 175 1 (53 : ℤ) = 0 := by decide +kernel
theorem w54 : go 82 1 (54 : ℤ) = 0 := by decide +kernel
theorem w55 : go 98 1 (55 : ℤ) = 0 := by decide +kernel
theorem w56 : go 95 1 (56 : ℤ) = 0 := by decide +kernel
theorem w57 : go 1244 1 (57 : ℤ) = 0 := by decide +kernel
theorem w58 : go 15332 1 (58 : ℤ) = 0 := by decide +kernel
theorem c59_0 : go 20000 1 (59 : ℤ) = (-19570 : ℤ) := by decide +kernel
theorem c59_1 : go 20000 20001 (-19570 : ℤ) = (15478 : ℤ) := by decide +kernel
theorem c59_2 : go 20000 40001 (15478 : ℤ) = (3411 : ℤ) := by decide +kernel
theorem c59_3 : go 1304 60001 (3411 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w59 : go 61304 1 (59 : ℤ) = 0 := by
  rw [show (61304 : ℕ) = 20000 + 41304 by norm_num, go_add, c59_0]
  simp only [Nat.reduceAdd]
  rw [show (41304 : ℕ) = 20000 + 21304 by norm_num, go_add, c59_1]
  simp only [Nat.reduceAdd]
  rw [show (21304 : ℕ) = 20000 + 1304 by norm_num, go_add, c59_2]
  simp only [Nat.reduceAdd]
  exact c59_3
theorem w60 : go 99 1 (60 : ℤ) = 0 := by decide +kernel
theorem w61 : go 15332 1 (61 : ℤ) = 0 := by decide +kernel
theorem w62 : go 903 1 (62 : ℤ) = 0 := by decide +kernel
theorem w63 : go 903 1 (63 : ℤ) = 0 := by decide +kernel
theorem w64 : go 716 1 (64 : ℤ) = 0 := by decide +kernel
theorem w65 : go 100 1 (65 : ℤ) = 0 := by decide +kernel
theorem w66 : go 100 1 (66 : ℤ) = 0 := by decide +kernel
theorem w67 : go 107 1 (67 : ℤ) = 0 := by decide +kernel
theorem w68 : go 400 1 (68 : ℤ) = 0 := by decide +kernel
theorem w69 : go 2545 1 (69 : ℤ) = 0 := by decide +kernel
theorem w70 : go 1757 1 (70 : ℤ) = 0 := by decide +kernel
theorem w71 : go 151 1 (71 : ℤ) = 0 := by decide +kernel
theorem w72 : go 109 1 (72 : ℤ) = 0 := by decide +kernel
theorem w73 : go 170 1 (73 : ℤ) = 0 := by decide +kernel
theorem w74 : go 6620 1 (74 : ℤ) = 0 := by decide +kernel
theorem w75 : go 285 1 (75 : ℤ) = 0 := by decide +kernel
theorem w76 : go 118 1 (76 : ℤ) = 0 := by decide +kernel
theorem w77 : go 285 1 (77 : ℤ) = 0 := by decide +kernel
theorem w78 : go 214 1 (78 : ℤ) = 0 := by decide +kernel
theorem w79 : go 149 1 (79 : ℤ) = 0 := by decide +kernel
theorem w80 : go 1244 1 (80 : ℤ) = 0 := by decide +kernel
theorem w81 : go 128 1 (81 : ℤ) = 0 := by decide +kernel
theorem w82 : go 1768 1 (82 : ℤ) = 0 := by decide +kernel
theorem w83 : go 285 1 (83 : ℤ) = 0 := by decide +kernel
theorem w84 : go 356 1 (84 : ℤ) = 0 := by decide +kernel
theorem w85 : go 129 1 (85 : ℤ) = 0 := by decide +kernel
theorem w86 : go 15332 1 (86 : ℤ) = 0 := by decide +kernel
theorem w87 : go 3637 1 (87 : ℤ) = 0 := by decide +kernel
theorem w88 : go 135 1 (88 : ℤ) = 0 := by decide +kernel
theorem w89 : go 1940 1 (89 : ℤ) = 0 := by decide +kernel
theorem w90 : go 356 1 (90 : ℤ) = 0 := by decide +kernel
theorem w91 : go 145 1 (91 : ℤ) = 0 := by decide +kernel
theorem w92 : go 175 1 (92 : ℤ) = 0 := by decide +kernel
theorem w93 : go 1244 1 (93 : ℤ) = 0 := by decide +kernel
theorem w94 : go 356 1 (94 : ℤ) = 0 := by decide +kernel
theorem w95 : go 160 1 (95 : ℤ) = 0 := by decide +kernel
theorem w96 : go 15332 1 (96 : ℤ) = 0 := by decide +kernel
theorem c97_0 : go 20000 1 (97 : ℤ) = (-6049 : ℤ) := by decide +kernel
theorem c97_1 : go 18122 20001 (-6049 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w97 : go 38122 1 (97 : ℤ) = 0 := by
  rw [show (38122 : ℕ) = 20000 + 18122 by norm_num, go_add, c97_0]
  simp only [Nat.reduceAdd]
  exact c97_1
theorem w98 : go 626 1 (98 : ℤ) = 0 := by decide +kernel
theorem w99 : go 322 1 (99 : ℤ) = 0 := by decide +kernel
theorem w100 : go 227 1 (100 : ℤ) = 0 := by decide +kernel
theorem w101 : go 322 1 (101 : ℤ) = 0 := by decide +kernel
theorem w102 : go 229 1 (102 : ℤ) = 0 := by decide +kernel
theorem w103 : go 717 1 (103 : ℤ) = 0 := by decide +kernel
theorem w104 : go 1304 1 (104 : ℤ) = 0 := by decide +kernel
theorem w105 : go 1244 1 (105 : ℤ) = 0 := by decide +kernel
theorem w106 : go 197 1 (106 : ℤ) = 0 := by decide +kernel
theorem w107 : go 1174 1 (107 : ℤ) = 0 := by decide +kernel
theorem w108 : go 175 1 (108 : ℤ) = 0 := by decide +kernel
theorem w109 : go 2545 1 (109 : ℤ) = 0 := by decide +kernel
theorem w110 : go 2572 1 (110 : ℤ) = 0 := by decide +kernel
theorem w111 : go 1244 1 (111 : ℤ) = 0 := by decide +kernel
theorem w112 : go 170 1 (112 : ℤ) = 0 := by decide +kernel
theorem w113 : go 541 1 (113 : ℤ) = 0 := by decide +kernel
theorem w114 : go 541 1 (114 : ℤ) = 0 := by decide +kernel
theorem w115 : go 511 1 (115 : ℤ) = 0 := by decide +kernel
theorem w116 : go 176 1 (116 : ℤ) = 0 := by decide +kernel
theorem w117 : go 10781 1 (117 : ℤ) = 0 := by decide +kernel
theorem w118 : go 10781 1 (118 : ℤ) = 0 := by decide +kernel
theorem w119 : go 2545 1 (119 : ℤ) = 0 := by decide +kernel
theorem w120 : go 2545 1 (120 : ℤ) = 0 := by decide +kernel
theorem w121 : go 400 1 (121 : ℤ) = 0 := by decide +kernel
theorem w122 : go 285 1 (122 : ℤ) = 0 := by decide +kernel
theorem w123 : go 238 1 (123 : ℤ) = 0 := by decide +kernel
theorem w124 : go 454 1 (124 : ℤ) = 0 := by decide +kernel
theorem w125 : go 322 1 (125 : ℤ) = 0 := by decide +kernel
theorem w126 : go 1244 1 (126 : ℤ) = 0 := by decide +kernel
theorem w127 : go 716 1 (127 : ℤ) = 0 := by decide +kernel
theorem w128 : go 260 1 (128 : ℤ) = 0 := by decide +kernel
theorem w129 : go 203 1 (129 : ℤ) = 0 := by decide +kernel
theorem w130 : go 626 1 (130 : ℤ) = 0 := by decide +kernel
theorem w131 : go 519 1 (131 : ℤ) = 0 := by decide +kernel
theorem w132 : go 14525 1 (132 : ℤ) = 0 := by decide +kernel
theorem w133 : go 3637 1 (133 : ℤ) = 0 := by decide +kernel
theorem w134 : go 208 1 (134 : ℤ) = 0 := by decide +kernel
theorem w135 : go 454 1 (135 : ℤ) = 0 := by decide +kernel
theorem w136 : go 314 1 (136 : ℤ) = 0 := by decide +kernel
theorem w137 : go 903 1 (137 : ℤ) = 0 := by decide +kernel
theorem w138 : go 214 1 (138 : ℤ) = 0 := by decide +kernel
theorem w139 : go 337 1 (139 : ℤ) = 0 := by decide +kernel
theorem w140 : go 1757 1 (140 : ℤ) = 0 := by decide +kernel
theorem w141 : go 3027 1 (141 : ℤ) = 0 := by decide +kernel
theorem w142 : go 222 1 (142 : ℤ) = 0 := by decide +kernel
theorem w143 : go 289 1 (143 : ℤ) = 0 := by decide +kernel
theorem w144 : go 322 1 (144 : ℤ) = 0 := by decide +kernel
theorem w145 : go 365 1 (145 : ℤ) = 0 := by decide +kernel
theorem w146 : go 1077 1 (146 : ℤ) = 0 := by decide +kernel
theorem w147 : go 285 1 (147 : ℤ) = 0 := by decide +kernel
theorem w148 : go 15332 1 (148 : ℤ) = 0 := by decide +kernel
theorem w149 : go 7386 1 (149 : ℤ) = 0 := by decide +kernel
theorem c150_0 : go 20000 1 (150 : ℤ) = (-6049 : ℤ) := by decide +kernel
theorem c150_1 : go 18122 20001 (-6049 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w150 : go 38122 1 (150 : ℤ) = 0 := by
  rw [show (38122 : ℕ) = 20000 + 18122 by norm_num, go_add, c150_0]
  simp only [Nat.reduceAdd]
  exact c150_1
theorem w151 : go 229 1 (151 : ℤ) = 0 := by decide +kernel
theorem w152 : go 693 1 (152 : ℤ) = 0 := by decide +kernel
theorem w153 : go 232 1 (153 : ℤ) = 0 := by decide +kernel
theorem w154 : go 234 1 (154 : ℤ) = 0 := by decide +kernel
theorem c155_0 : go 20000 1 (155 : ℤ) = (4506 : ℤ) := by decide +kernel
theorem c155_1 : go 1429 20001 (4506 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w155 : go 21429 1 (155 : ℤ) = 0 := by
  rw [show (21429 : ℕ) = 20000 + 1429 by norm_num, go_add, c155_0]
  simp only [Nat.reduceAdd]
  exact c155_1
theorem w156 : go 15332 1 (156 : ℤ) = 0 := by decide +kernel
theorem w157 : go 601 1 (157 : ℤ) = 0 := by decide +kernel
theorem w158 : go 15332 1 (158 : ℤ) = 0 := by decide +kernel
theorem w159 : go 626 1 (159 : ℤ) = 0 := by decide +kernel
theorem w160 : go 284 1 (160 : ℤ) = 0 := by decide +kernel
theorem w161 : go 670 1 (161 : ℤ) = 0 := by decide +kernel
theorem w162 : go 322 1 (162 : ℤ) = 0 := by decide +kernel
theorem w163 : go 1174 1 (163 : ℤ) = 0 := by decide +kernel
theorem w164 : go 502 1 (164 : ℤ) = 0 := by decide +kernel
theorem w165 : go 558 1 (165 : ℤ) = 0 := by decide +kernel
theorem w166 : go 1768 1 (166 : ℤ) = 0 := by decide +kernel
theorem c167_0 : go 20000 1 (167 : ℤ) = (16785 : ℤ) := by decide +kernel
theorem c167_1 : go 20000 20001 (16785 : ℤ) = (6334 : ℤ) := by decide +kernel
theorem c167_2 : go 20000 40001 (6334 : ℤ) = (790 : ℤ) := by decide +kernel
theorem c167_3 : go 20000 60001 (790 : ℤ) = (9964 : ℤ) := by decide +kernel
theorem c167_4 : go 20000 80001 (9964 : ℤ) = (-39846 : ℤ) := by decide +kernel
theorem c167_5 : go 20000 100001 (-39846 : ℤ) = (-83219 : ℤ) := by decide +kernel
theorem c167_6 : go 20000 120001 (-83219 : ℤ) = (-26421 : ℤ) := by decide +kernel
theorem c167_7 : go 20000 140001 (-26421 : ℤ) = (-129537 : ℤ) := by decide +kernel
theorem c167_8 : go 20000 160001 (-129537 : ℤ) = (-89352 : ℤ) := by decide +kernel
theorem c167_9 : go 20000 180001 (-89352 : ℤ) = (12484 : ℤ) := by decide +kernel
theorem c167_10 : go 20000 200001 (12484 : ℤ) = (10553 : ℤ) := by decide +kernel
theorem c167_11 : go 3164 220001 (10553 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w167 : go 223164 1 (167 : ℤ) = 0 := by
  rw [show (223164 : ℕ) = 20000 + 203164 by norm_num, go_add, c167_0]
  simp only [Nat.reduceAdd]
  rw [show (203164 : ℕ) = 20000 + 183164 by norm_num, go_add, c167_1]
  simp only [Nat.reduceAdd]
  rw [show (183164 : ℕ) = 20000 + 163164 by norm_num, go_add, c167_2]
  simp only [Nat.reduceAdd]
  rw [show (163164 : ℕ) = 20000 + 143164 by norm_num, go_add, c167_3]
  simp only [Nat.reduceAdd]
  rw [show (143164 : ℕ) = 20000 + 123164 by norm_num, go_add, c167_4]
  simp only [Nat.reduceAdd]
  rw [show (123164 : ℕ) = 20000 + 103164 by norm_num, go_add, c167_5]
  simp only [Nat.reduceAdd]
  rw [show (103164 : ℕ) = 20000 + 83164 by norm_num, go_add, c167_6]
  simp only [Nat.reduceAdd]
  rw [show (83164 : ℕ) = 20000 + 63164 by norm_num, go_add, c167_7]
  simp only [Nat.reduceAdd]
  rw [show (63164 : ℕ) = 20000 + 43164 by norm_num, go_add, c167_8]
  simp only [Nat.reduceAdd]
  rw [show (43164 : ℕ) = 20000 + 23164 by norm_num, go_add, c167_9]
  simp only [Nat.reduceAdd]
  rw [show (23164 : ℕ) = 20000 + 3164 by norm_num, go_add, c167_10]
  simp only [Nat.reduceAdd]
  exact c167_11
theorem w168 : go 2572 1 (168 : ℤ) = 0 := by decide +kernel
theorem w169 : go 1757 1 (169 : ℤ) = 0 := by decide +kernel
theorem w170 : go 1077 1 (170 : ℤ) = 0 := by decide +kernel
theorem w171 : go 1304 1 (171 : ℤ) = 0 := by decide +kernel
theorem w172 : go 261 1 (172 : ℤ) = 0 := by decide +kernel
theorem w173 : go 6620 1 (173 : ℤ) = 0 := by decide +kernel
theorem w174 : go 264 1 (174 : ℤ) = 0 := by decide +kernel
theorem w175 : go 370 1 (175 : ℤ) = 0 := by decide +kernel
theorem w176 : go 15332 1 (176 : ℤ) = 0 := by decide +kernel
theorem w177 : go 433 1 (177 : ℤ) = 0 := by decide +kernel
theorem w178 : go 6620 1 (178 : ℤ) = 0 := by decide +kernel
theorem w179 : go 278 1 (179 : ℤ) = 0 := by decide +kernel
theorem w180 : go 465 1 (180 : ℤ) = 0 := by decide +kernel
theorem w181 : go 286 1 (181 : ℤ) = 0 := by decide +kernel
theorem w182 : go 510 1 (182 : ℤ) = 0 := by decide +kernel
theorem w183 : go 2545 1 (183 : ℤ) = 0 := by decide +kernel
theorem w184 : go 2572 1 (184 : ℤ) = 0 := by decide +kernel
theorem w185 : go 467 1 (185 : ℤ) = 0 := by decide +kernel
theorem w186 : go 1518 1 (186 : ℤ) = 0 := by decide +kernel
theorem w187 : go 322 1 (187 : ℤ) = 0 := by decide +kernel
theorem w188 : go 903 1 (188 : ℤ) = 0 := by decide +kernel
theorem w189 : go 1757 1 (189 : ℤ) = 0 := by decide +kernel
theorem c190_0 : go 20000 1 (190 : ℤ) = (4506 : ℤ) := by decide +kernel
theorem c190_1 : go 1429 20001 (4506 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w190 : go 21429 1 (190 : ℤ) = 0 := by
  rw [show (21429 : ℕ) = 20000 + 1429 by norm_num, go_add, c190_0]
  simp only [Nat.reduceAdd]
  exact c190_1
theorem w191 : go 604 1 (191 : ℤ) = 0 := by decide +kernel
theorem w192 : go 734 1 (192 : ℤ) = 0 := by decide +kernel
theorem w193 : go 332 1 (193 : ℤ) = 0 := by decide +kernel
theorem w194 : go 1710 1 (194 : ℤ) = 0 := by decide +kernel
theorem w195 : go 330 1 (195 : ℤ) = 0 := by decide +kernel
theorem w196 : go 2400 1 (196 : ℤ) = 0 := by decide +kernel
theorem w197 : go 312 1 (197 : ℤ) = 0 := by decide +kernel
theorem w198 : go 356 1 (198 : ℤ) = 0 := by decide +kernel
theorem w199 : go 734 1 (199 : ℤ) = 0 := by decide +kernel
theorem w200 : go 422 1 (200 : ℤ) = 0 := by decide +kernel
theorem w201 : go 679 1 (201 : ℤ) = 0 := by decide +kernel
theorem w202 : go 400 1 (202 : ℤ) = 0 := by decide +kernel
theorem w203 : go 4693 1 (203 : ℤ) = 0 := by decide +kernel
theorem w204 : go 320 1 (204 : ℤ) = 0 := by decide +kernel
theorem w205 : go 511 1 (205 : ℤ) = 0 := by decide +kernel
theorem w206 : go 604 1 (206 : ℤ) = 0 := by decide +kernel
theorem w207 : go 10781 1 (207 : ℤ) = 0 := by decide +kernel
theorem w208 : go 2400 1 (208 : ℤ) = 0 := by decide +kernel
theorem w209 : go 746 1 (209 : ℤ) = 0 := by decide +kernel
theorem w210 : go 386 1 (210 : ℤ) = 0 := by decide +kernel
theorem w211 : go 10781 1 (211 : ℤ) = 0 := by decide +kernel
theorem w212 : go 541 1 (212 : ℤ) = 0 := by decide +kernel
theorem w213 : go 628 1 (213 : ℤ) = 0 := by decide +kernel
theorem w214 : go 5598 1 (214 : ℤ) = 0 := by decide +kernel
theorem w215 : go 1710 1 (215 : ℤ) = 0 := by decide +kernel
theorem w216 : go 1757 1 (216 : ℤ) = 0 := by decide +kernel
theorem w217 : go 465 1 (217 : ℤ) = 0 := by decide +kernel
theorem w218 : go 519 1 (218 : ℤ) = 0 := by decide +kernel
theorem w219 : go 903 1 (219 : ℤ) = 0 := by decide +kernel
theorem w220 : go 337 1 (220 : ℤ) = 0 := by decide +kernel
theorem w221 : go 365 1 (221 : ℤ) = 0 := by decide +kernel
theorem c222_0 : go 20000 1 (222 : ℤ) = (-15709 : ℤ) := by decide +kernel
theorem c222_1 : go 20000 20001 (-15709 : ℤ) = (-23298 : ℤ) := by decide +kernel
theorem c222_2 : go 20000 40001 (-23298 : ℤ) = (40249 : ℤ) := by decide +kernel
theorem c222_3 : go 20000 60001 (40249 : ℤ) = (19871 : ℤ) := by decide +kernel
theorem c222_4 : go 14329 80001 (19871 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w222 : go 94329 1 (222 : ℤ) = 0 := by
  rw [show (94329 : ℕ) = 20000 + 74329 by norm_num, go_add, c222_0]
  simp only [Nat.reduceAdd]
  rw [show (74329 : ℕ) = 20000 + 54329 by norm_num, go_add, c222_1]
  simp only [Nat.reduceAdd]
  rw [show (54329 : ℕ) = 20000 + 34329 by norm_num, go_add, c222_2]
  simp only [Nat.reduceAdd]
  rw [show (34329 : ℕ) = 20000 + 14329 by norm_num, go_add, c222_3]
  simp only [Nat.reduceAdd]
  exact c222_4
theorem w223 : go 831 1 (223 : ℤ) = 0 := by decide +kernel
theorem w224 : go 2043 1 (224 : ℤ) = 0 := by decide +kernel
theorem w225 : go 454 1 (225 : ℤ) = 0 := by decide +kernel
theorem w226 : go 541 1 (226 : ℤ) = 0 := by decide +kernel
theorem w227 : go 7386 1 (227 : ℤ) = 0 := by decide +kernel
theorem w228 : go 366 1 (228 : ℤ) = 0 := by decide +kernel
theorem w229 : go 1110 1 (229 : ℤ) = 0 := by decide +kernel
theorem w230 : go 1232 1 (230 : ℤ) = 0 := by decide +kernel
theorem w231 : go 603 1 (231 : ℤ) = 0 := by decide +kernel
theorem w232 : go 4775 1 (232 : ℤ) = 0 := by decide +kernel
theorem w233 : go 540 1 (233 : ℤ) = 0 := by decide +kernel
theorem w234 : go 14525 1 (234 : ℤ) = 0 := by decide +kernel
theorem c235_0 : go 20000 1 (235 : ℤ) = (579 : ℤ) := by decide +kernel
theorem c235_1 : go 10900 20001 (579 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w235 : go 30900 1 (235 : ℤ) = 0 := by
  rw [show (30900 : ℕ) = 20000 + 10900 by norm_num, go_add, c235_0]
  simp only [Nat.reduceAdd]
  exact c235_1
theorem w236 : go 931 1 (236 : ℤ) = 0 := by decide +kernel
theorem w237 : go 2400 1 (237 : ℤ) = 0 := by decide +kernel
theorem w238 : go 693 1 (238 : ℤ) = 0 := by decide +kernel
theorem w239 : go 488 1 (239 : ℤ) = 0 := by decide +kernel
theorem w240 : go 374 1 (240 : ℤ) = 0 := by decide +kernel
theorem w241 : go 716 1 (241 : ℤ) = 0 := by decide +kernel
theorem w242 : go 7386 1 (242 : ℤ) = 0 := by decide +kernel
theorem w243 : go 1866 1 (243 : ℤ) = 0 := by decide +kernel
theorem w244 : go 2132 1 (244 : ℤ) = 0 := by decide +kernel
theorem w245 : go 3742 1 (245 : ℤ) = 0 := by decide +kernel
theorem w246 : go 422 1 (246 : ℤ) = 0 := by decide +kernel
theorem w247 : go 955 1 (247 : ℤ) = 0 := by decide +kernel
theorem w248 : go 483 1 (248 : ℤ) = 0 := by decide +kernel
theorem w249 : go 1518 1 (249 : ℤ) = 0 := by decide +kernel
theorem w250 : go 1768 1 (250 : ℤ) = 0 := by decide +kernel
theorem w251 : go 5598 1 (251 : ℤ) = 0 := by decide +kernel
theorem w252 : go 903 1 (252 : ℤ) = 0 := by decide +kernel
theorem w253 : go 1768 1 (253 : ℤ) = 0 := by decide +kernel
theorem c254_0 : go 20000 1 (254 : ℤ) = (579 : ℤ) := by decide +kernel
theorem c254_1 : go 10900 20001 (579 : ℤ) = (0 : ℤ) := by decide +kernel
theorem w254 : go 30900 1 (254 : ℤ) = 0 := by
  rw [show (30900 : ℕ) = 20000 + 10900 by norm_num, go_add, c254_0]
  simp only [Nat.reduceAdd]
  exact c254_1
theorem w255 : go 388 1 (255 : ℤ) = 0 := by decide +kernel
theorem w256 : go 558 1 (256 : ℤ) = 0 := by decide +kernel
theorem w257 : go 3787 1 (257 : ℤ) = 0 := by decide +kernel
theorem w258 : go 1710 1 (258 : ℤ) = 0 := by decide +kernel
theorem w259 : go 419 1 (259 : ℤ) = 0 := by decide +kernel
theorem w260 : go 1689 1 (260 : ℤ) = 0 := by decide +kernel
theorem w261 : go 558 1 (261 : ℤ) = 0 := by decide +kernel
theorem w262 : go 7386 1 (262 : ℤ) = 0 := by decide +kernel
theorem w263 : go 601 1 (263 : ℤ) = 0 := by decide +kernel
theorem w264 : go 10781 1 (264 : ℤ) = 0 := by decide +kernel
theorem w265 : go 12088 1 (265 : ℤ) = 0 := by decide +kernel
theorem w266 : go 7726 1 (266 : ℤ) = 0 := by decide +kernel
theorem w267 : go 413 1 (267 : ℤ) = 0 := by decide +kernel
theorem w268 : go 601 1 (268 : ℤ) = 0 := by decide +kernel
theorem w269 : go 12088 1 (269 : ℤ) = 0 := by decide +kernel
theorem w270 : go 987 1 (270 : ℤ) = 0 := by decide +kernel
theorem w271 : go 523 1 (271 : ℤ) = 0 := by decide +kernel
theorem w272 : go 14525 1 (272 : ℤ) = 0 := by decide +kernel
theorem w273 : go 502 1 (273 : ℤ) = 0 := by decide +kernel
theorem w274 : go 2775 1 (274 : ℤ) = 0 := by decide +kernel
theorem w275 : go 523 1 (275 : ℤ) = 0 := by decide +kernel
theorem w276 : go 7386 1 (276 : ℤ) = 0 := by decide +kernel
theorem w277 : go 14525 1 (277 : ℤ) = 0 := by decide +kernel
theorem w278 : go 10336 1 (278 : ℤ) = 0 := by decide +kernel
theorem w279 : go 2029 1 (279 : ℤ) = 0 := by decide +kernel
theorem w280 : go 831 1 (280 : ℤ) = 0 := by decide +kernel
theorem w281 : go 3027 1 (281 : ℤ) = 0 := by decide +kernel
theorem w282 : go 12088 1 (282 : ℤ) = 0 := by decide +kernel
theorem w283 : go 1043 1 (283 : ℤ) = 0 := by decide +kernel
theorem w284 : go 809 1 (284 : ℤ) = 0 := by decide +kernel
theorem w285 : go 465 1 (285 : ℤ) = 0 := by decide +kernel
theorem w286 : go 1077 1 (286 : ℤ) = 0 := by decide +kernel
theorem w287 : go 717 1 (287 : ℤ) = 0 := by decide +kernel
theorem w288 : go 2500 1 (288 : ℤ) = 0 := by decide +kernel
theorem w289 : go 5579 1 (289 : ℤ) = 0 := by decide +kernel
theorem w290 : go 2545 1 (290 : ℤ) = 0 := by decide +kernel
theorem w291 : go 5602 1 (291 : ℤ) = 0 := by decide +kernel
theorem w292 : go 519 1 (292 : ℤ) = 0 := by decide +kernel
theorem w293 : go 444 1 (293 : ℤ) = 0 := by decide +kernel
theorem w294 : go 464 1 (294 : ℤ) = 0 := by decide +kernel
theorem w295 : go 1188 1 (295 : ℤ) = 0 := by decide +kernel
theorem w296 : go 529 1 (296 : ℤ) = 0 := by decide +kernel
theorem w297 : go 510 1 (297 : ℤ) = 0 := by decide +kernel
theorem w298 : go 1077 1 (298 : ℤ) = 0 := by decide +kernel
theorem w299 : go 484 1 (299 : ℤ) = 0 := by decide +kernel
theorem w300 : go 526 1 (300 : ℤ) = 0 := by decide +kernel

end OMA.A074636H1

open OMA.A074636H1 in
theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n hn hn'
  interval_cases n
  · exact of_go 1 _ w1
  · exact of_go 2 _ w2
  · exact of_go 3 _ w3
  · exact of_go 4 _ w4
  · exact of_go 5 _ w5
  · exact of_go 6 _ w6
  · exact of_go 7 _ w7
  · exact of_go 8 _ w8
  · exact of_go 9 _ w9
  · exact of_go 10 _ w10
  · exact of_go 11 _ w11
  · exact of_go 12 _ w12
  · exact of_go 13 _ w13
  · exact of_go 14 _ w14
  · exact of_go 15 _ w15
  · exact of_go 16 _ w16
  · exact of_go 17 _ w17
  · exact of_go 18 _ w18
  · exact of_go 19 _ w19
  · exact of_go 20 _ w20
  · exact of_go 21 _ w21
  · exact of_go 22 _ w22
  · exact of_go 23 _ w23
  · exact of_go 24 _ w24
  · exact of_go 25 _ w25
  · exact of_go 26 _ w26
  · exact of_go 27 _ w27
  · exact of_go 28 _ w28
  · exact of_go 29 _ w29
  · exact of_go 30 _ w30
  · exact of_go 31 _ w31
  · exact of_go 32 _ w32
  · exact of_go 33 _ w33
  · exact of_go 34 _ w34
  · exact of_go 35 _ w35
  · exact of_go 36 _ w36
  · exact of_go 37 _ w37
  · exact of_go 38 _ w38
  · exact of_go 39 _ w39
  · exact of_go 40 _ w40
  · exact of_go 41 _ w41
  · exact of_go 42 _ w42
  · exact of_go 43 _ w43
  · exact of_go 44 _ w44
  · exact of_go 45 _ w45
  · exact of_go 46 _ w46
  · exact of_go 47 _ w47
  · exact of_go 48 _ w48
  · exact of_go 49 _ w49
  · exact of_go 50 _ w50
  · exact of_go 51 _ w51
  · exact of_go 52 _ w52
  · exact of_go 53 _ w53
  · exact of_go 54 _ w54
  · exact of_go 55 _ w55
  · exact of_go 56 _ w56
  · exact of_go 57 _ w57
  · exact of_go 58 _ w58
  · exact of_go 59 _ w59
  · exact of_go 60 _ w60
  · exact of_go 61 _ w61
  · exact of_go 62 _ w62
  · exact of_go 63 _ w63
  · exact of_go 64 _ w64
  · exact of_go 65 _ w65
  · exact of_go 66 _ w66
  · exact of_go 67 _ w67
  · exact of_go 68 _ w68
  · exact of_go 69 _ w69
  · exact of_go 70 _ w70
  · exact of_go 71 _ w71
  · exact of_go 72 _ w72
  · exact of_go 73 _ w73
  · exact of_go 74 _ w74
  · exact of_go 75 _ w75
  · exact of_go 76 _ w76
  · exact of_go 77 _ w77
  · exact of_go 78 _ w78
  · exact of_go 79 _ w79
  · exact of_go 80 _ w80
  · exact of_go 81 _ w81
  · exact of_go 82 _ w82
  · exact of_go 83 _ w83
  · exact of_go 84 _ w84
  · exact of_go 85 _ w85
  · exact of_go 86 _ w86
  · exact of_go 87 _ w87
  · exact of_go 88 _ w88
  · exact of_go 89 _ w89
  · exact of_go 90 _ w90
  · exact of_go 91 _ w91
  · exact of_go 92 _ w92
  · exact of_go 93 _ w93
  · exact of_go 94 _ w94
  · exact of_go 95 _ w95
  · exact of_go 96 _ w96
  · exact of_go 97 _ w97
  · exact of_go 98 _ w98
  · exact of_go 99 _ w99
  · exact of_go 100 _ w100
  · exact of_go 101 _ w101
  · exact of_go 102 _ w102
  · exact of_go 103 _ w103
  · exact of_go 104 _ w104
  · exact of_go 105 _ w105
  · exact of_go 106 _ w106
  · exact of_go 107 _ w107
  · exact of_go 108 _ w108
  · exact of_go 109 _ w109
  · exact of_go 110 _ w110
  · exact of_go 111 _ w111
  · exact of_go 112 _ w112
  · exact of_go 113 _ w113
  · exact of_go 114 _ w114
  · exact of_go 115 _ w115
  · exact of_go 116 _ w116
  · exact of_go 117 _ w117
  · exact of_go 118 _ w118
  · exact of_go 119 _ w119
  · exact of_go 120 _ w120
  · exact of_go 121 _ w121
  · exact of_go 122 _ w122
  · exact of_go 123 _ w123
  · exact of_go 124 _ w124
  · exact of_go 125 _ w125
  · exact of_go 126 _ w126
  · exact of_go 127 _ w127
  · exact of_go 128 _ w128
  · exact of_go 129 _ w129
  · exact of_go 130 _ w130
  · exact of_go 131 _ w131
  · exact of_go 132 _ w132
  · exact of_go 133 _ w133
  · exact of_go 134 _ w134
  · exact of_go 135 _ w135
  · exact of_go 136 _ w136
  · exact of_go 137 _ w137
  · exact of_go 138 _ w138
  · exact of_go 139 _ w139
  · exact of_go 140 _ w140
  · exact of_go 141 _ w141
  · exact of_go 142 _ w142
  · exact of_go 143 _ w143
  · exact of_go 144 _ w144
  · exact of_go 145 _ w145
  · exact of_go 146 _ w146
  · exact of_go 147 _ w147
  · exact of_go 148 _ w148
  · exact of_go 149 _ w149
  · exact of_go 150 _ w150
  · exact of_go 151 _ w151
  · exact of_go 152 _ w152
  · exact of_go 153 _ w153
  · exact of_go 154 _ w154
  · exact of_go 155 _ w155
  · exact of_go 156 _ w156
  · exact of_go 157 _ w157
  · exact of_go 158 _ w158
  · exact of_go 159 _ w159
  · exact of_go 160 _ w160
  · exact of_go 161 _ w161
  · exact of_go 162 _ w162
  · exact of_go 163 _ w163
  · exact of_go 164 _ w164
  · exact of_go 165 _ w165
  · exact of_go 166 _ w166
  · exact of_go 167 _ w167
  · exact of_go 168 _ w168
  · exact of_go 169 _ w169
  · exact of_go 170 _ w170
  · exact of_go 171 _ w171
  · exact of_go 172 _ w172
  · exact of_go 173 _ w173
  · exact of_go 174 _ w174
  · exact of_go 175 _ w175
  · exact of_go 176 _ w176
  · exact of_go 177 _ w177
  · exact of_go 178 _ w178
  · exact of_go 179 _ w179
  · exact of_go 180 _ w180
  · exact of_go 181 _ w181
  · exact of_go 182 _ w182
  · exact of_go 183 _ w183
  · exact of_go 184 _ w184
  · exact of_go 185 _ w185
  · exact of_go 186 _ w186
  · exact of_go 187 _ w187
  · exact of_go 188 _ w188
  · exact of_go 189 _ w189
  · exact of_go 190 _ w190
  · exact of_go 191 _ w191
  · exact of_go 192 _ w192
  · exact of_go 193 _ w193
  · exact of_go 194 _ w194
  · exact of_go 195 _ w195
  · exact of_go 196 _ w196
  · exact of_go 197 _ w197
  · exact of_go 198 _ w198
  · exact of_go 199 _ w199
  · exact of_go 200 _ w200
  · exact of_go 201 _ w201
  · exact of_go 202 _ w202
  · exact of_go 203 _ w203
  · exact of_go 204 _ w204
  · exact of_go 205 _ w205
  · exact of_go 206 _ w206
  · exact of_go 207 _ w207
  · exact of_go 208 _ w208
  · exact of_go 209 _ w209
  · exact of_go 210 _ w210
  · exact of_go 211 _ w211
  · exact of_go 212 _ w212
  · exact of_go 213 _ w213
  · exact of_go 214 _ w214
  · exact of_go 215 _ w215
  · exact of_go 216 _ w216
  · exact of_go 217 _ w217
  · exact of_go 218 _ w218
  · exact of_go 219 _ w219
  · exact of_go 220 _ w220
  · exact of_go 221 _ w221
  · exact of_go 222 _ w222
  · exact of_go 223 _ w223
  · exact of_go 224 _ w224
  · exact of_go 225 _ w225
  · exact of_go 226 _ w226
  · exact of_go 227 _ w227
  · exact of_go 228 _ w228
  · exact of_go 229 _ w229
  · exact of_go 230 _ w230
  · exact of_go 231 _ w231
  · exact of_go 232 _ w232
  · exact of_go 233 _ w233
  · exact of_go 234 _ w234
  · exact of_go 235 _ w235
  · exact of_go 236 _ w236
  · exact of_go 237 _ w237
  · exact of_go 238 _ w238
  · exact of_go 239 _ w239
  · exact of_go 240 _ w240
  · exact of_go 241 _ w241
  · exact of_go 242 _ w242
  · exact of_go 243 _ w243
  · exact of_go 244 _ w244
  · exact of_go 245 _ w245
  · exact of_go 246 _ w246
  · exact of_go 247 _ w247
  · exact of_go 248 _ w248
  · exact of_go 249 _ w249
  · exact of_go 250 _ w250
  · exact of_go 251 _ w251
  · exact of_go 252 _ w252
  · exact of_go 253 _ w253
  · exact of_go 254 _ w254
  · exact of_go 255 _ w255
  · exact of_go 256 _ w256
  · exact of_go 257 _ w257
  · exact of_go 258 _ w258
  · exact of_go 259 _ w259
  · exact of_go 260 _ w260
  · exact of_go 261 _ w261
  · exact of_go 262 _ w262
  · exact of_go 263 _ w263
  · exact of_go 264 _ w264
  · exact of_go 265 _ w265
  · exact of_go 266 _ w266
  · exact of_go 267 _ w267
  · exact of_go 268 _ w268
  · exact of_go 269 _ w269
  · exact of_go 270 _ w270
  · exact of_go 271 _ w271
  · exact of_go 272 _ w272
  · exact of_go 273 _ w273
  · exact of_go 274 _ w274
  · exact of_go 275 _ w275
  · exact of_go 276 _ w276
  · exact of_go 277 _ w277
  · exact of_go 278 _ w278
  · exact of_go 279 _ w279
  · exact of_go 280 _ w280
  · exact of_go 281 _ w281
  · exact of_go 282 _ w282
  · exact of_go 283 _ w283
  · exact of_go 284 _ w284
  · exact of_go 285 _ w285
  · exact of_go 286 _ w286
  · exact of_go 287 _ w287
  · exact of_go 288 _ w288
  · exact of_go 289 _ w289
  · exact of_go 290 _ w290
  · exact of_go 291 _ w291
  · exact of_go 292 _ w292
  · exact of_go 293 _ w293
  · exact of_go 294 _ w294
  · exact of_go 295 _ w295
  · exact of_go 296 _ w296
  · exact of_go 297 _ w297
  · exact of_go 298 _ w298
  · exact of_go 299 _ w299
  · exact of_go 300 _ w300
