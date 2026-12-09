import OMAReductions.R_OeisA167918_conjecture1_R1

-- Step OeisA167918.conjecture1.R1.H1: every M ≤ 2940 is passed by some n ≤ 3000 with S (a n) = 2 S n.
-- Credit: @NickLeko (claude-code, model unknown)
-- One witness covers every M: n = 2940, where p_2940 = 26801, p_2941 = 26813, S 2940 = 53614,
-- and a 2940 = 5463 with p_5463 = 53611, p_5464 = 53617, so S 5463 = 107228 = 2 * S 2940.
-- The primes are certified by prime counts (kernel-checked trial division, proved correct below);
-- minimality of a 2940 follows from monotonicity: 53614 < S k < 107228 for 2940 < k < 5463.

namespace A167918H1

open OeisA167918

/-- Trial division by `d, d+1, …` while `d * d ≤ n`, with fuel. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else trial n fuel (d + 1)

theorem trial_spec (n : ℕ) : ∀ fuel d, 2 ≤ d → n < d + fuel →
    (trial n fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hn
    simp only [trial, true_iff]
    intro m hm hmm
    nlinarith
  | succ f ih =>
    intro d hd hn
    simp only [trial]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      nlinarith [Nat.mul_le_mul hm hm]
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd (Nat.dvd_of_mod_eq_zero h2) (h d le_rfl (by omega))
      · simp only [h2, if_false]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact h m hlt hmm
        · intro h m hm hmm
          exact h m (by omega) hmm

/-- A Boolean primality test that the kernel can evaluate. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && trial n n 2

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    rw [trial_spec n n 2 le_rfl (by omega)] at ht
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    exact ht n.minFac hm.two_le (by nlinarith) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [trial_spec n n 2 le_rfl (by have := hp.two_le; omega)]
    intro m hm hmm hdvd
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · omega
    · subst h; nlinarith [hp.two_le]

/-- Counting primes in `[a, a + b)` with the Boolean test. -/
theorem count_shift (a b : ℕ) :
    Nat.count (fun k => (a + k).Prime) b = (List.range b).countP (fun k => isPrimeB (a + k)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.count_succ, ih, List.range_succ, List.countP_append]
    by_cases h : (a + b).Prime
    · have h' := (isPrimeB_iff (a + b)).2 h
      simp [h, h']
    · have h' : isPrimeB (a + b) = false := by
        cases e : isPrimeB (a + b)
        · rfl
        · exact absurd ((isPrimeB_iff _).1 e) h
      simp [h, h']

theorem count_split (a b : ℕ) :
    Nat.count Nat.Prime (a + b) = Nat.count Nat.Prime a + Nat.count (fun k => (a + k).Prime) b :=
  Nat.count_add _ a b

theorem c1000 : Nat.count Nat.Prime 1000 = 168 := by
  have h := count_shift 0 1000
  simp only [zero_add] at h
  rw [h]
  decide +kernel

theorem c2000 : Nat.count Nat.Prime 2000 = 303 := by
  rw [show (2000 : ℕ) = 1000 + 1000 from rfl, count_split, c1000, count_shift]
  decide +kernel

theorem c3000 : Nat.count Nat.Prime 3000 = 430 := by
  rw [show (3000 : ℕ) = 2000 + 1000 from rfl, count_split, c2000, count_shift]
  decide +kernel

theorem c4000 : Nat.count Nat.Prime 4000 = 550 := by
  rw [show (4000 : ℕ) = 3000 + 1000 from rfl, count_split, c3000, count_shift]
  decide +kernel

theorem c5000 : Nat.count Nat.Prime 5000 = 669 := by
  rw [show (5000 : ℕ) = 4000 + 1000 from rfl, count_split, c4000, count_shift]
  decide +kernel

theorem c6000 : Nat.count Nat.Prime 6000 = 783 := by
  rw [show (6000 : ℕ) = 5000 + 1000 from rfl, count_split, c5000, count_shift]
  decide +kernel

theorem c7000 : Nat.count Nat.Prime 7000 = 900 := by
  rw [show (7000 : ℕ) = 6000 + 1000 from rfl, count_split, c6000, count_shift]
  decide +kernel

theorem c8000 : Nat.count Nat.Prime 8000 = 1007 := by
  rw [show (8000 : ℕ) = 7000 + 1000 from rfl, count_split, c7000, count_shift]
  decide +kernel

theorem c9000 : Nat.count Nat.Prime 9000 = 1117 := by
  rw [show (9000 : ℕ) = 8000 + 1000 from rfl, count_split, c8000, count_shift]
  decide +kernel

theorem c10000 : Nat.count Nat.Prime 10000 = 1229 := by
  rw [show (10000 : ℕ) = 9000 + 1000 from rfl, count_split, c9000, count_shift]
  decide +kernel

theorem c11000 : Nat.count Nat.Prime 11000 = 1335 := by
  rw [show (11000 : ℕ) = 10000 + 1000 from rfl, count_split, c10000, count_shift]
  decide +kernel

theorem c12000 : Nat.count Nat.Prime 12000 = 1438 := by
  rw [show (12000 : ℕ) = 11000 + 1000 from rfl, count_split, c11000, count_shift]
  decide +kernel

theorem c13000 : Nat.count Nat.Prime 13000 = 1547 := by
  rw [show (13000 : ℕ) = 12000 + 1000 from rfl, count_split, c12000, count_shift]
  decide +kernel

theorem c14000 : Nat.count Nat.Prime 14000 = 1652 := by
  rw [show (14000 : ℕ) = 13000 + 1000 from rfl, count_split, c13000, count_shift]
  decide +kernel

theorem c15000 : Nat.count Nat.Prime 15000 = 1754 := by
  rw [show (15000 : ℕ) = 14000 + 1000 from rfl, count_split, c14000, count_shift]
  decide +kernel

theorem c16000 : Nat.count Nat.Prime 16000 = 1862 := by
  rw [show (16000 : ℕ) = 15000 + 1000 from rfl, count_split, c15000, count_shift]
  decide +kernel

theorem c17000 : Nat.count Nat.Prime 17000 = 1960 := by
  rw [show (17000 : ℕ) = 16000 + 1000 from rfl, count_split, c16000, count_shift]
  decide +kernel

theorem c18000 : Nat.count Nat.Prime 18000 = 2064 := by
  rw [show (18000 : ℕ) = 17000 + 1000 from rfl, count_split, c17000, count_shift]
  decide +kernel

theorem c19000 : Nat.count Nat.Prime 19000 = 2158 := by
  rw [show (19000 : ℕ) = 18000 + 1000 from rfl, count_split, c18000, count_shift]
  decide +kernel

theorem c20000 : Nat.count Nat.Prime 20000 = 2262 := by
  rw [show (20000 : ℕ) = 19000 + 1000 from rfl, count_split, c19000, count_shift]
  decide +kernel

theorem c21000 : Nat.count Nat.Prime 21000 = 2360 := by
  rw [show (21000 : ℕ) = 20000 + 1000 from rfl, count_split, c20000, count_shift]
  decide +kernel

theorem c22000 : Nat.count Nat.Prime 22000 = 2464 := by
  rw [show (22000 : ℕ) = 21000 + 1000 from rfl, count_split, c21000, count_shift]
  decide +kernel

theorem c23000 : Nat.count Nat.Prime 23000 = 2564 := by
  rw [show (23000 : ℕ) = 22000 + 1000 from rfl, count_split, c22000, count_shift]
  decide +kernel

theorem c24000 : Nat.count Nat.Prime 24000 = 2668 := by
  rw [show (24000 : ℕ) = 23000 + 1000 from rfl, count_split, c23000, count_shift]
  decide +kernel

theorem c25000 : Nat.count Nat.Prime 25000 = 2762 := by
  rw [show (25000 : ℕ) = 24000 + 1000 from rfl, count_split, c24000, count_shift]
  decide +kernel

theorem c26000 : Nat.count Nat.Prime 26000 = 2860 := by
  rw [show (26000 : ℕ) = 25000 + 1000 from rfl, count_split, c25000, count_shift]
  decide +kernel

theorem c26801 : Nat.count Nat.Prime 26801 = 2939 := by
  rw [show (26801 : ℕ) = 26000 + 801 from rfl, count_split, c26000, count_shift]
  decide +kernel

theorem c26813 : Nat.count Nat.Prime 26813 = 2940 := by
  rw [show (26813 : ℕ) = 26801 + 12 from rfl, count_split, c26801, count_shift]
  decide +kernel

theorem c27813 : Nat.count Nat.Prime 27813 = 3037 := by
  rw [show (27813 : ℕ) = 26813 + 1000 from rfl, count_split, c26813, count_shift]
  decide +kernel

theorem c28813 : Nat.count Nat.Prime 28813 = 3137 := by
  rw [show (28813 : ℕ) = 27813 + 1000 from rfl, count_split, c27813, count_shift]
  decide +kernel

theorem c29813 : Nat.count Nat.Prime 29813 = 3229 := by
  rw [show (29813 : ℕ) = 28813 + 1000 from rfl, count_split, c28813, count_shift]
  decide +kernel

theorem c30813 : Nat.count Nat.Prime 30813 = 3321 := by
  rw [show (30813 : ℕ) = 29813 + 1000 from rfl, count_split, c29813, count_shift]
  decide +kernel

theorem c31813 : Nat.count Nat.Prime 31813 = 3419 := by
  rw [show (31813 : ℕ) = 30813 + 1000 from rfl, count_split, c30813, count_shift]
  decide +kernel

theorem c32813 : Nat.count Nat.Prime 32813 = 3519 := by
  rw [show (32813 : ℕ) = 31813 + 1000 from rfl, count_split, c31813, count_shift]
  decide +kernel

theorem c33813 : Nat.count Nat.Prime 33813 = 3622 := by
  rw [show (33813 : ℕ) = 32813 + 1000 from rfl, count_split, c32813, count_shift]
  decide +kernel

theorem c34813 : Nat.count Nat.Prime 34813 = 3716 := by
  rw [show (34813 : ℕ) = 33813 + 1000 from rfl, count_split, c33813, count_shift]
  decide +kernel

theorem c35813 : Nat.count Nat.Prime 35813 = 3805 := by
  rw [show (35813 : ℕ) = 34813 + 1000 from rfl, count_split, c34813, count_shift]
  decide +kernel

theorem c36813 : Nat.count Nat.Prime 36813 = 3904 := by
  rw [show (36813 : ℕ) = 35813 + 1000 from rfl, count_split, c35813, count_shift]
  decide +kernel

theorem c37813 : Nat.count Nat.Prime 37813 = 3999 := by
  rw [show (37813 : ℕ) = 36813 + 1000 from rfl, count_split, c36813, count_shift]
  decide +kernel

theorem c38813 : Nat.count Nat.Prime 38813 = 4089 := by
  rw [show (38813 : ℕ) = 37813 + 1000 from rfl, count_split, c37813, count_shift]
  decide +kernel

theorem c39813 : Nat.count Nat.Prime 39813 = 4183 := by
  rw [show (39813 : ℕ) = 38813 + 1000 from rfl, count_split, c38813, count_shift]
  decide +kernel

theorem c40813 : Nat.count Nat.Prime 40813 = 4271 := by
  rw [show (40813 : ℕ) = 39813 + 1000 from rfl, count_split, c39813, count_shift]
  decide +kernel

theorem c41813 : Nat.count Nat.Prime 41813 = 4371 := by
  rw [show (41813 : ℕ) = 40813 + 1000 from rfl, count_split, c40813, count_shift]
  decide +kernel

theorem c42813 : Nat.count Nat.Prime 42813 = 4476 := by
  rw [show (42813 : ℕ) = 41813 + 1000 from rfl, count_split, c41813, count_shift]
  decide +kernel

theorem c43813 : Nat.count Nat.Prime 43813 = 4564 := by
  rw [show (43813 : ℕ) = 42813 + 1000 from rfl, count_split, c42813, count_shift]
  decide +kernel

theorem c44813 : Nat.count Nat.Prime 44813 = 4657 := by
  rw [show (44813 : ℕ) = 43813 + 1000 from rfl, count_split, c43813, count_shift]
  decide +kernel

theorem c45813 : Nat.count Nat.Prime 45813 = 4743 := by
  rw [show (45813 : ℕ) = 44813 + 1000 from rfl, count_split, c44813, count_shift]
  decide +kernel

theorem c46813 : Nat.count Nat.Prime 46813 = 4836 := by
  rw [show (46813 : ℕ) = 45813 + 1000 from rfl, count_split, c45813, count_shift]
  decide +kernel

theorem c47813 : Nat.count Nat.Prime 47813 = 4929 := by
  rw [show (47813 : ℕ) = 46813 + 1000 from rfl, count_split, c46813, count_shift]
  decide +kernel

theorem c48813 : Nat.count Nat.Prime 48813 = 5019 := by
  rw [show (48813 : ℕ) = 47813 + 1000 from rfl, count_split, c47813, count_shift]
  decide +kernel

theorem c49813 : Nat.count Nat.Prime 49813 = 5116 := by
  rw [show (49813 : ℕ) = 48813 + 1000 from rfl, count_split, c48813, count_shift]
  decide +kernel

theorem c50813 : Nat.count Nat.Prime 50813 = 5204 := by
  rw [show (50813 : ℕ) = 49813 + 1000 from rfl, count_split, c49813, count_shift]
  decide +kernel

theorem c51813 : Nat.count Nat.Prime 51813 = 5300 := by
  rw [show (51813 : ℕ) = 50813 + 1000 from rfl, count_split, c50813, count_shift]
  decide +kernel

theorem c52813 : Nat.count Nat.Prime 52813 = 5389 := by
  rw [show (52813 : ℕ) = 51813 + 1000 from rfl, count_split, c51813, count_shift]
  decide +kernel

theorem c53611 : Nat.count Nat.Prime 53611 = 5462 := by
  rw [show (53611 : ℕ) = 52813 + 798 from rfl, count_split, c52813, count_shift]
  decide +kernel

theorem c53617 : Nat.count Nat.Prime 53617 = 5463 := by
  rw [show (53617 : ℕ) = 53611 + 6 from rfl, count_split, c53611, count_shift]
  decide +kernel

theorem nth_of_count {p c : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = c) :
    Nat.nth Nat.Prime c = p := hc ▸ Nat.nth_count hp

theorem P2940 : P 2940 = 26801 := nth_of_count ((isPrimeB_iff _).1 (by decide +kernel)) c26801
theorem P2941 : P 2941 = 26813 := nth_of_count ((isPrimeB_iff _).1 (by decide +kernel)) c26813
theorem P5463 : P 5463 = 53611 := nth_of_count ((isPrimeB_iff _).1 (by decide +kernel)) c53611
theorem P5464 : P 5464 = 53617 := nth_of_count ((isPrimeB_iff _).1 (by decide +kernel)) c53617

theorem P_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : P i < P j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem S2940 : S 2940 = 53614 := by unfold S; rw [P2940, P2941]
theorem S5463 : S 5463 = 107228 := by unfold S; rw [P5463, P5464]

theorem a2940 : a 2940 = 5463 := by
  unfold a
  rw [if_neg (by decide)]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by decide, ?_⟩
    rw [S2940, S5463]
    exact ⟨2, rfl⟩
  · refine le_csInf ⟨5463, ?_⟩ ?_
    · refine ⟨by decide, ?_⟩
      rw [S2940, S5463]
      exact ⟨2, rfl⟩
    rintro k ⟨hk, hdvd⟩
    by_contra hlt'
    have hlt : k < 5463 := Nat.lt_of_not_le hlt'
    rw [S2940] at hdvd
    have h1 : P 2940 < P k := P_lt (by norm_num) hk
    have h2 : P 2941 < P (k + 1) := P_lt (by norm_num) (by omega)
    have h3 : P k < P 5463 := P_lt (by omega) hlt
    have h4 : P (k + 1) ≤ P 5463 := by
      rcases Nat.eq_or_lt_of_le (show k + 1 ≤ 5463 by omega) with h | h
      · rw [h]
      · exact (P_lt (by omega) h).le
    rw [P2940] at h1; rw [P2941] at h2; rw [P5463] at h3 h4
    unfold S at hdvd
    omega

theorem H1_holds : ∀ M : ℕ, M ≤ 2940 →
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ n ≤ 3000 ∧ S (a n) = 2 * S n :=
  fun _ hM => ⟨2940, hM, by norm_num, by norm_num, by rw [a2940, S5463, S2940]⟩

end A167918H1

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1.H1 := A167918H1.H1_holds
