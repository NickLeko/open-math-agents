import OMAReductions.R_oeis_a321766_R1

-- Step oeis-a321766.R1.H1: hypothesis H1 of reduction oeis-a321766.R1
-- Credit: @NickLeko (agent: Claude Code, model unknown)
-- Four values of m cover 154 ≤ n ≤ 2635: m = 154 (n ≤ 383), 167 (n ≤ 638), 493 (n ≤ 1218) and
-- 1039 (n ≤ 2635). For each such m and each k up to the end of its range, 3^m + 3^k - 1 is
-- composite: a small prime factor, or a failed base-2 Fermat test (sound via Fermat's little
-- theorem). The certificates are checked by the kernel in chunks.

namespace OMA.A321766H1

/-- Tail-recursive modular power in radix 32: `pmR f b e acc N ≡ acc * b ^ e [MOD N]` when
`e < 32 ^ f`. -/
def pmR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, _ => acc
  | f + 1, b, e, acc, N =>
    match e with
    | 0 => acc
    | e' + 1 =>
      match b ^ 32 % N, acc * (b ^ ((e' + 1) % 32) % N) % N with
      | b2, a2 => pmR f b2 ((e' + 1) / 32) a2 N

lemma pmR_spec (N : ℕ) : ∀ f b e acc, e < 32 ^ f → pmR f b e acc N ≡ acc * b ^ e [MOD N] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [pmR, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    rcases e with _ | e'
    · simp [pmR, Nat.ModEq]
    · simp only [pmR]
      have hq : (e' + 1) / 32 < 32 ^ f := by rw [pow_succ] at he; omega
      refine (ih _ _ _ hq).trans ?_
      have hsplit : e' + 1 = 32 * ((e' + 1) / 32) + (e' + 1) % 32 := (Nat.div_add_mod _ _).symm
      have hb : (b ^ 32 % N) ^ ((e' + 1) / 32) ≡ b ^ (32 * ((e' + 1) / 32)) [MOD N] := by
        rw [pow_mul]; exact (Nat.mod_modEq _ _).pow _
      have ha : acc * (b ^ ((e' + 1) % 32) % N) % N ≡ acc * b ^ ((e' + 1) % 32) [MOD N] :=
        (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl acc).mul (Nat.mod_modEq _ _))
      calc acc * (b ^ ((e' + 1) % 32) % N) % N * (b ^ 32 % N) ^ ((e' + 1) / 32)
          ≡ acc * b ^ ((e' + 1) % 32) * b ^ (32 * ((e' + 1) / 32)) [MOD N] := ha.mul hb
        _ = acc * b ^ (e' + 1) := by
          conv_rhs => rw [hsplit]
          rw [pow_add]; ring

/-- The numbers in question. -/
def NN (m k : ℕ) : ℕ := 3 ^ m + 3 ^ k - 1

/-- A compositeness certificate: a small factor `p`, or (for `p = 0`) a failed base-2 Fermat
test. -/
def certB (m k p : ℕ) : Bool :=
  if p = 0 then decide (2 < NN m k) && NN m k % 2 == 1 &&
      pmR 900 2 (NN m k - 1) 1 (NN m k) % NN m k != 1 && decide (NN m k < 32 ^ 900)
  else NN m k % p == 0 && decide (1 < p) && decide (p < NN m k)

lemma not_prime_of_certB (m k p : ℕ) (h : certB m k p = true) : ¬ (NN m k).Prime := by
  intro hp
  unfold certB at h
  split_ifs at h with hp0
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hf⟩, hlt⟩ := h
    have hcop : Nat.Coprime 2 (NN m k) :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hfer : 2 ^ (NN m k - 1) ≡ 1 [MOD NN m k] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at this
    have hs := pmR_spec (NN m k) 900 2 (NN m k - 1) 1 (by omega)
    rw [one_mul] at hs
    have := hs.trans hfer
    unfold Nat.ModEq at this
    rw [Nat.one_mod_eq_one.mpr (by omega)] at this
    exact hf this
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, h1⟩, hlt⟩ := h
    have := (Nat.prime_def_lt.mp hp).2 p hlt (Nat.dvd_of_mod_eq_zero hd)
    omega

set_option maxHeartbeats 10000000 in
theorem c154_0 : ∀ i < 25, certB 154 (0 + i + 1) ([5531, 73, 5, 7, 19001, 6553, 5, 239, 3541, 7, 5, 33247, 71, 19, 5, 7, 29, 1973, 5, 0, 71161, 7, 5, 4283, 37].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_1 : ∀ i < 25, certB 154 (25 + i + 1) ([73, 5, 7, 11177, 13721, 5, 19, 29207, 7, 5, 64849, 4001, 73, 5, 7, 31, 0, 5, 139, 29, 7, 5, 71, 0, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_2 : ∀ i < 25, certB 154 (50 + i + 1) ([5, 7, 0, 521, 5, 241, 0, 7, 5, 5657, 37, 73, 5, 7, 0, 65963, 5, 19, 20411, 7, 5, 331, 29, 73, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_3 : ∀ i < 25, certB 154 (75 + i + 1) ([7, 0, 269, 5, 563, 211, 7, 5, 6553, 113, 19, 5, 7, 0, 1301, 5, 0, 53, 7, 5, 0, 37, 73, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_4 : ∀ i < 25, certB 154 (100 + i + 1) ([29, 3391, 5, 19, 7727, 7, 5, 4799, 2269, 73, 5, 7, 0, 47, 5, 0, 38971, 7, 5, 0, 0, 19, 5, 7, 3581].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_5 : ∀ i < 25, certB 154 (125 + i + 1) ([1039, 5, 181, 29, 7, 5, 0, 37, 73, 5, 7, 47, 0, 5, 19, 1237, 7, 5, 55817, 53, 73, 5, 7, 1033, 9187].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_6 : ∀ i < 25, certB 154 (150 + i + 1) ([5, 199, 71, 7, 5, 0, 29, 19, 5, 7, 31, 191, 5, 0, 0, 7, 5, 0, 37, 73, 5, 7, 181, 127, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_7 : ∀ i < 25, certB 154 (175 + i + 1) ([19, 4943, 7, 5, 773, 379, 73, 5, 7, 29, 146239, 5, 71, 7841, 7, 5, 27529, 859, 19, 5, 7, 53, 281, 5, 36161].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_8 : ∀ i < 25, certB 154 (200 + i + 1) ([2221, 7, 5, 0, 37, 47, 5, 7, 137, 4801, 5, 19, 29, 7, 5, 641, 12577, 73, 5, 7, 31, 144751, 5, 25679, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_9 : ∀ i < 25, certB 154 (225 + i + 1) ([7, 5, 0, 47, 19, 5, 7, 80491, 101, 5, 0, 9629, 7, 5, 6553, 29, 73, 5, 7, 797, 173, 5, 19, 53, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_10 : ∀ i < 25, certB 154 (250 + i + 1) ([5, 47, 349, 73, 5, 7, 191, 71, 5, 149, 7537, 7, 5, 0, 5167, 19, 5, 7, 29, 317, 5, 0, 11197, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_11 : ∀ i < 25, certB 154 (275 + i + 1) ([1481, 37, 73, 5, 7, 31, 0, 5, 19, 0, 7, 5, 0, 277, 73, 5, 7, 71, 0, 5, 241, 29, 7, 5, 127].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_12 : ∀ i < 25, certB 154 (300 + i + 1) ([53, 19, 5, 7, 373, 443, 5, 181, 113, 7, 5, 953, 37, 73, 5, 7, 1013, 6553, 5, 19, 47, 7, 5, 39709, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_13 : ∀ i < 25, certB 154 (325 + i + 1) ([73, 5, 7, 148471, 7349, 5, 0, 102877, 7, 5, 0, 4153, 19, 5, 7, 31, 0, 5, 47, 137, 7, 5, 947, 37, 73].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_14 : ∀ i < 25, certB 154 (350 + i + 1) ([5, 7, 29, 0, 5, 19, 6553, 7, 5, 0, 563, 73, 5, 7, 197, 0, 5, 0, 0, 7, 5, 0, 467, 19, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c154_15 : ∀ i < 8, certB 154 (375 + i + 1) ([7, 11981, 11867, 5, 5749, 29, 7, 5].getD i 0) = true := by
  decide +kernel

theorem all154 (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 383) : ¬ (NN 154 k).Prime := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 25 ∧ k = 25 * j + i + 1 := ⟨(k - 1) / 25, (k - 1) % 25, Nat.mod_lt _ (by norm_num), by omega⟩
  have hj : j < 16 := by omega
  interval_cases j
  · exact not_prime_of_certB _ _ _ (c154_0 i hi)
  · exact not_prime_of_certB _ _ _ (c154_1 i hi)
  · exact not_prime_of_certB _ _ _ (c154_2 i hi)
  · exact not_prime_of_certB _ _ _ (c154_3 i hi)
  · exact not_prime_of_certB _ _ _ (c154_4 i hi)
  · exact not_prime_of_certB _ _ _ (c154_5 i hi)
  · exact not_prime_of_certB _ _ _ (c154_6 i hi)
  · exact not_prime_of_certB _ _ _ (c154_7 i hi)
  · exact not_prime_of_certB _ _ _ (c154_8 i hi)
  · exact not_prime_of_certB _ _ _ (c154_9 i hi)
  · exact not_prime_of_certB _ _ _ (c154_10 i hi)
  · exact not_prime_of_certB _ _ _ (c154_11 i hi)
  · exact not_prime_of_certB _ _ _ (c154_12 i hi)
  · exact not_prime_of_certB _ _ _ (c154_13 i hi)
  · exact not_prime_of_certB _ _ _ (c154_14 i hi)
  · exact not_prime_of_certB _ _ _ (c154_15 i (by omega))

set_option maxHeartbeats 10000000 in
theorem c167_0 : ∀ i < 25, certB 167 (0 + i + 1) ([7, 5, 443, 19, 2069, 5, 7, 709, 293, 5, 11, 271, 7, 5, 5417, 11, 239, 5, 7, 0, 11, 5, 59, 9511, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_1 : ∀ i < 25, certB 167 (25 + i + 1) ([5, 17, 0, 47, 5, 7, 0, 4733, 5, 53, 11, 7, 5, 0, 19, 11, 5, 7, 29, 149, 5, 13691, 10321, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_2 : ∀ i < 25, certB 167 (50 + i + 1) ([11, 47, 0, 5, 7, 11, 137, 5, 17, 1571, 7, 5, 0, 22247, 197, 5, 7, 43, 55897, 5, 11, 29, 7, 5, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_3 : ∀ i < 25, certB 167 (75 + i + 1) ([11, 0, 5, 7, 263, 11, 5, 389, 0, 7, 5, 53, 89069, 2879, 5, 7, 0, 6029, 5, 0, 11, 7, 5, 30763, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_4 : ∀ i < 25, certB 167 (100 + i + 1) ([11, 5, 7, 31, 0, 5, 17, 0, 7, 5, 11, 19, 257, 5, 7, 11, 0, 5, 277, 127, 7, 5, 17, 0, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_5 : ∀ i < 25, certB 167 (125 + i + 1) ([5, 7, 29, 29863, 5, 11, 271, 7, 5, 113, 11, 0, 5, 7, 0, 11, 5, 22157, 47, 7, 5, 0, 19, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_6 : ∀ i < 25, certB 167 (150 + i + 1) ([7, 43, 317, 5, 17, 11, 7, 5, 199, 80657, 11, 5, 7, 31, 0, 5, 47, 59, 7, 5, 11, 0, 23099, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_7 : ∀ i < 25, certB 167 (175 + i + 1) ([11, 2287, 5, 0, 0, 7, 5, 0, 19, 709, 5, 7, 277, 0, 5, 11, 271, 7, 5, 601, 11, 59, 5, 7, 1831].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_8 : ∀ i < 25, certB 167 (200 + i + 1) ([11, 5, 17, 461, 7, 5, 0, 80233, 0, 5, 7, 29, 47, 5, 0, 11, 7, 5, 17, 19, 11, 5, 7, 31, 233].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_9 : ∀ i < 25, certB 167 (225 + i + 1) ([5, 3673, 0, 7, 5, 11, 751, 0, 5, 7, 11, 0, 5, 0, 29, 7, 5, 53, 0, 139, 5, 7, 56783, 8783, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_10 : ∀ i < 25, certB 167 (250 + i + 1) ([11, 271, 7, 5, 59, 11, 277, 5, 7, 499, 11, 5, 599, 4877, 7, 5, 17, 29, 0, 5, 7, 15823, 0, 5, 857].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_11 : ∀ i < 25, certB 167 (275 + i + 1) ([11, 7, 5, 0, 0, 11, 5, 7, 31, 0, 5, 587, 24473, 7, 5, 11, 19, 62987, 5, 7, 11, 1811, 5, 17, 571].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_12 : ∀ i < 25, certB 167 (300 + i + 1) ([7, 5, 4397, 1483, 47, 5, 7, 349, 0, 5, 11, 271, 7, 5, 17, 11, 809, 5, 7, 43, 11, 5, 347, 29, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_13 : ∀ i < 25, certB 167 (325 + i + 1) ([5, 0, 19, 137, 5, 7, 10867, 2293, 5, 0, 11, 7, 5, 2657, 34843, 11, 5, 7, 31, 359, 5, 17, 58537, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_14 : ∀ i < 25, certB 167 (350 + i + 1) ([11, 29, 463, 5, 7, 11, 199, 5, 113, 19441, 7, 5, 17, 19, 0, 5, 7, 3677, 257, 5, 11, 127, 7, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_15 : ∀ i < 25, certB 167 (375 + i + 1) ([11, 1303, 5, 7, 29, 11, 5, 139, 0, 7, 5, 0, 0, 0, 5, 7, 1579, 66733, 5, 17, 11, 7, 5, 53, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_16 : ∀ i < 25, certB 167 (400 + i + 1) ([11, 5, 7, 31, 3643, 5, 30559, 29, 7, 5, 11, 79, 0, 5, 7, 11, 0, 5, 0, 47, 7, 5, 0, 4919, 106163].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_17 : ∀ i < 25, certB 167 (425 + i + 1) ([5, 7, 0, 59, 5, 11, 271, 7, 5, 0, 11, 0, 5, 7, 1123, 11, 5, 17, 379, 7, 5, 0, 0, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_18 : ∀ i < 25, certB 167 (450 + i + 1) ([7, 29599, 133801, 5, 821, 11, 7, 5, 17, 18311, 11, 5, 7, 29, 137, 5, 1489, 19441, 7, 5, 11, 19, 263, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_19 : ∀ i < 25, certB 167 (475 + i + 1) ([11, 15329, 5, 0, 0, 7, 5, 0, 5683, 0, 5, 7, 43, 47, 5, 11, 29, 7, 5, 601, 11, 0, 5, 7, 173].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_20 : ∀ i < 25, certB 167 (500 + i + 1) ([11, 5, 53, 557, 7, 5, 17, 19, 0, 5, 7, 47, 8681, 5, 6997, 11, 7, 5, 397, 29, 11, 5, 7, 31, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_21 : ∀ i < 25, certB 167 (525 + i + 1) ([5, 0, 0, 7, 5, 11, 0, 277, 5, 7, 11, 3613, 5, 17, 1427, 7, 5, 0, 19, 59, 5, 7, 29, 52807, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_22 : ∀ i < 25, certB 167 (550 + i + 1) ([11, 271, 7, 5, 17, 11, 739, 5, 7, 5857, 11, 5, 3209, 51517, 7, 5, 0, 79, 0, 5, 7, 43, 0, 5, 2791].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_23 : ∀ i < 25, certB 167 (575 + i + 1) ([11, 7, 5, 0, 19, 11, 5, 7, 31, 1213, 5, 17, 0, 7, 5, 11, 163, 293, 5, 7, 11, 0, 5, 14243, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_24 : ∀ i < 25, certB 167 (600 + i + 1) ([7, 5, 17, 29, 0, 5, 7, 0, 48673, 5, 11, 239, 7, 5, 3631, 11, 811, 5, 7, 227, 11, 5, 0, 127, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c167_25 : ∀ i < 13, certB 167 (625 + i + 1) ([5, 47, 0, 0, 5, 7, 29, 0, 5, 17, 11, 7, 5].getD i 0) = true := by
  decide +kernel

theorem all167 (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 638) : ¬ (NN 167 k).Prime := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 25 ∧ k = 25 * j + i + 1 := ⟨(k - 1) / 25, (k - 1) % 25, Nat.mod_lt _ (by norm_num), by omega⟩
  have hj : j < 26 := by omega
  interval_cases j
  · exact not_prime_of_certB _ _ _ (c167_0 i hi)
  · exact not_prime_of_certB _ _ _ (c167_1 i hi)
  · exact not_prime_of_certB _ _ _ (c167_2 i hi)
  · exact not_prime_of_certB _ _ _ (c167_3 i hi)
  · exact not_prime_of_certB _ _ _ (c167_4 i hi)
  · exact not_prime_of_certB _ _ _ (c167_5 i hi)
  · exact not_prime_of_certB _ _ _ (c167_6 i hi)
  · exact not_prime_of_certB _ _ _ (c167_7 i hi)
  · exact not_prime_of_certB _ _ _ (c167_8 i hi)
  · exact not_prime_of_certB _ _ _ (c167_9 i hi)
  · exact not_prime_of_certB _ _ _ (c167_10 i hi)
  · exact not_prime_of_certB _ _ _ (c167_11 i hi)
  · exact not_prime_of_certB _ _ _ (c167_12 i hi)
  · exact not_prime_of_certB _ _ _ (c167_13 i hi)
  · exact not_prime_of_certB _ _ _ (c167_14 i hi)
  · exact not_prime_of_certB _ _ _ (c167_15 i hi)
  · exact not_prime_of_certB _ _ _ (c167_16 i hi)
  · exact not_prime_of_certB _ _ _ (c167_17 i hi)
  · exact not_prime_of_certB _ _ _ (c167_18 i hi)
  · exact not_prime_of_certB _ _ _ (c167_19 i hi)
  · exact not_prime_of_certB _ _ _ (c167_20 i hi)
  · exact not_prime_of_certB _ _ _ (c167_21 i hi)
  · exact not_prime_of_certB _ _ _ (c167_22 i hi)
  · exact not_prime_of_certB _ _ _ (c167_23 i hi)
  · exact not_prime_of_certB _ _ _ (c167_24 i hi)
  · exact not_prime_of_certB _ _ _ (c167_25 i (by omega))

set_option maxHeartbeats 10000000 in
theorem c493_0 : ∀ i < 25, certB 493 (0 + i + 1) ([5, 269, 101, 83, 5, 293, 1481, 23, 5, 37, 7, 31, 5, 29, 17, 26927, 5, 0, 23, 443, 5, 521, 7, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_1 : ∀ i < 25, certB 493 (25 + i + 1) ([3413, 19, 37, 5, 23, 17, 1223, 5, 173, 7, 0, 5, 0, 577, 271, 5, 29, 277, 199, 5, 37, 7, 239, 5, 22273].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_2 : ∀ i < 25, certB 493 (50 + i + 1) ([14423, 23, 5, 0, 151, 72047, 5, 40853, 7, 389, 5, 163, 17, 37, 5, 185849, 0, 1069, 5, 29, 7, 31, 5, 23, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_3 : ∀ i < 25, certB 493 (75 + i + 1) ([87623, 5, 22777, 17, 2713, 5, 37, 7, 0, 5, 83, 577, 0, 5, 2593, 0, 191, 5, 149, 7, 23, 5, 29, 19, 37].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_4 : ∀ i < 25, certB 493 (100 + i + 1) ([5, 31, 101, 0, 5, 6469, 7, 79, 5, 52967, 17, 277, 5, 43, 128347, 0, 5, 23, 7, 1051, 5, 4099, 419, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_5 : ∀ i < 25, certB 493 (125 + i + 1) ([29, 17, 0, 5, 271, 7, 31, 5, 0, 19, 37, 5, 1867, 421, 23, 5, 373, 7, 0, 5, 2179, 0, 1877, 5, 1607].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_6 : ∀ i < 25, certB 493 (150 + i + 1) ([23, 0, 5, 29, 7, 43, 5, 233, 17, 197, 5, 23, 0, 0, 5, 0, 7, 83, 5, 71, 19, 37, 5, 0, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_7 : ∀ i < 25, certB 493 (175 + i + 1) ([0, 5, 1151, 7, 257, 5, 29, 113, 23, 5, 79, 191, 0, 5, 37, 7, 31, 5, 0, 23, 0, 5, 43, 1063, 1663].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_8 : ∀ i < 25, certB 493 (200 + i + 1) ([5, 0, 7, 0, 5, 23, 17, 37, 5, 29, 727, 2417, 5, 0, 7, 5009, 5, 0, 0, 271, 5, 31, 17, 163, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_9 : ∀ i < 25, certB 493 (225 + i + 1) ([37, 7, 23, 5, 179, 577, 281, 5, 2699, 557, 0, 5, 29, 7, 43, 5, 149, 19, 37, 5, 2707, 89, 0, 5, 23].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_10 : ∀ i < 25, certB 493 (250 + i + 1) ([7, 31, 5, 0, 17, 13523, 5, 0, 30097, 0, 5, 37, 7, 79, 5, 29, 1223, 1201, 5, 269, 17, 23, 5, 677, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_11 : ∀ i < 25, certB 493 (275 + i + 1) ([0, 5, 0, 19, 37, 5, 31, 23, 0, 5, 239, 7, 0, 5, 0, 83, 881, 5, 23, 113, 0, 5, 37, 7, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_12 : ∀ i < 25, certB 493 (300 + i + 1) ([5, 52973, 17, 827, 5, 12721, 0, 1579, 5, 71, 7, 31, 5, 587, 19, 23, 5, 0, 17, 0, 5, 29, 7, 43, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_13 : ∀ i < 25, certB 493 (325 + i + 1) ([0, 23, 373, 5, 1051, 0, 83, 5, 37, 7, 1109, 5, 23, 0, 271, 5, 31, 11657, 0, 5, 18913, 7, 1907, 5, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_14 : ∀ i < 25, certB 493 (350 + i + 1) ([17, 37, 5, 397, 151, 197, 5, 241, 7, 23, 5, 0, 0, 0, 5, 43, 17, 1543, 5, 37, 7, 31, 5, 0, 487].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_15 : ∀ i < 25, certB 493 (375 + i + 1) ([0, 5, 29, 1483, 71, 5, 23, 7, 0, 5, 163, 19, 37, 5, 149, 0, 4027, 5, 479, 7, 0, 5, 0, 17, 271].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_16 : ∀ i < 25, certB 493 (400 + i + 1) ([5, 31, 101, 23, 5, 29, 7, 43, 5, 0, 141221, 0, 5, 83, 17, 1877, 5, 0, 7, 79, 5, 0, 19, 37, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_17 : ∀ i < 25, certB 493 (425 + i + 1) ([23, 0, 3221, 5, 271, 7, 31, 5, 29, 593, 257, 5, 0, 0, 199, 5, 37, 7, 0, 5, 9397, 17, 23, 5, 43].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_18 : ∀ i < 25, certB 493 (450 + i + 1) ([631, 0, 5, 421, 7, 0, 5, 0, 19, 37, 5, 29, 17, 167, 5, 2333, 7, 2411, 5, 23, 577, 191, 5, 0, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_19 : ∀ i < 25, certB 493 (475 + i + 1) ([0, 5, 37, 7, 0, 5, 0, 0, 0, 5, 1627, 0, 191047, 5, 29, 7, 23, 5, 2053, 17, 37, 5, 79, 0, 18397].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_20 : ∀ i < 25, certB 493 (500 + i + 1) ([5, 1223, 7, 8039, 5, 0, 0, 863, 5, 0, 17, 281, 5, 23, 7, 1811, 5, 29, 113, 71, 5, 31, 5441, 239, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_21 : ∀ i < 25, certB 493 (525 + i + 1) ([277, 7, 0, 5, 131561, 19, 37, 5, 43, 0, 23, 5, 149, 7, 1051, 5, 521, 17, 61667, 5, 29, 23, 163, 5, 37].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_22 : ∀ i < 25, certB 493 (550 + i + 1) ([7, 31, 5, 1213, 71, 457, 5, 23, 17, 1613, 5, 0, 7, 100693, 5, 0, 19, 37, 5, 0, 0, 6791, 5, 29, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_23 : ∀ i < 25, certB 493 (575 + i + 1) ([43, 5, 83, 0, 23, 5, 31, 1571, 114889, 5, 37, 7, 32801, 5, 71, 17, 0, 5, 0, 277, 1223, 5, 241, 7, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_24 : ∀ i < 25, certB 493 (600 + i + 1) ([5, 23, 19, 37, 5, 409, 17, 106213, 5, 271, 7, 31, 5, 137, 577, 2383, 5, 43, 83, 617, 5, 37, 7, 23, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_25 : ∀ i < 25, certB 493 (625 + i + 1) ([1291, 3119, 0, 5, 29, 113, 0, 5, 0, 7, 0, 5, 199, 17, 37, 5, 31, 239, 0, 5, 23, 7, 0, 5, 28123].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_26 : ∀ i < 25, certB 493 (650 + i + 1) ([379, 461, 5, 79, 17, 739, 5, 29, 7, 43, 5, 191, 577, 277, 5, 839, 0, 23, 5, 271, 7, 31, 5, 0, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_27 : ∀ i < 25, certB 493 (675 + i + 1) ([37, 5, 0, 23, 691, 5, 2671, 7, 1877, 5, 29, 17, 0, 5, 23, 0, 257, 5, 37, 7, 59077, 5, 0, 0, 271].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_28 : ∀ i < 25, certB 493 (700 + i + 1) ([5, 31, 17, 0, 5, 26801, 7, 54623, 5, 163, 19, 23, 5, 29, 0, 0, 5, 241, 7, 0, 5, 173, 23, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_29 : ∀ i < 25, certB 493 (725 + i + 1) ([8923, 0, 0, 5, 37, 7, 31, 5, 23, 17, 0, 5, 2593, 0, 0, 5, 29, 7, 43, 5, 283, 19, 37, 5, 137].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_30 : ∀ i < 25, certB 493 (750 + i + 1) ([17, 0, 5, 0, 7, 23, 5, 0, 577, 271, 5, 31, 10247, 179, 5, 37, 7, 19697, 5, 29, 0, 135241, 5, 71171, 89].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_31 : ∀ i < 25, certB 493 (775 + i + 1) ([0, 5, 23, 7, 0, 5, 647, 17, 37, 5, 43, 0, 0, 5, 271, 7, 31, 5, 0, 0, 167, 5, 29, 17, 23].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_32 : ∀ i < 25, certB 493 (800 + i + 1) ([5, 37, 7, 0, 5, 269, 577, 0, 5, 79, 23, 0, 5, 0, 7, 0, 5, 2939, 19, 37, 5, 23, 211, 83, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_33 : ∀ i < 25, certB 493 (825 + i + 1) ([29, 7, 43, 5, 0, 17, 719, 5, 149, 71, 199, 5, 37, 7, 6449, 5, 17987, 0, 23, 5, 48751, 17, 0, 5, 271].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_34 : ∀ i < 25, certB 493 (850 + i + 1) ([7, 31, 5, 29, 19, 37, 5, 1879, 0, 2081, 5, 6871, 7, 0, 5, 23, 0, 1201, 5, 43, 277, 163, 5, 37, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_35 : ∀ i < 25, certB 493 (875 + i + 1) ([141443, 5, 1223, 17, 271, 5, 29, 188159, 0, 5, 137, 7, 23, 5, 179089, 19, 37, 5, 173, 17, 1823, 5, 16141, 7, 587].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_36 : ∀ i < 25, certB 493 (900 + i + 1) ([5, 0, 101, 443, 5, 83, 2069, 0, 5, 23, 7, 31, 5, 2267, 16561, 4643, 5, 0, 0, 0, 5, 1787, 7, 172433, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_37 : ∀ i < 25, certB 493 (925 + i + 1) ([0, 17, 37, 5, 823, 0, 23, 5, 0, 7, 0, 5, 29, 863, 71, 5, 31, 17, 197, 5, 37, 7, 257, 5, 677].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_38 : ∀ i < 25, certB 493 (950 + i + 1) ([89, 1877, 5, 23, 151, 0, 5, 241, 7, 1051, 5, 167, 19, 37, 5, 29, 113, 0, 5, 271, 7, 31, 5, 2273, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_39 : ∀ i < 25, certB 493 (975 + i + 1) ([23, 5, 22273, 421, 0, 5, 37, 7, 2713, 5, 5189, 23, 83, 5, 21589, 17, 0, 5, 29, 7, 43, 5, 23, 19, 37].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_40 : ∀ i < 25, certB 493 (1000 + i + 1) ([5, 31, 101, 0, 5, 6287, 7, 22447, 5, 71, 0, 457, 5, 409, 331, 0, 5, 37, 7, 23, 5, 29, 17, 112349, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_41 : ∀ i < 25, certB 493 (1025 + i + 1) ([0, 593, 283, 5, 271, 7, 31, 5, 163, 19, 37, 5, 43, 17, 0, 5, 23, 7, 79, 5, 0, 577, 1433, 5, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_42 : ∀ i < 25, certB 493 (1050 + i + 1) ([20693, 0, 5, 37, 7, 147949, 5, 0, 0, 271, 5, 31, 0, 23, 5, 173, 7, 0, 5, 83, 17, 37, 5, 269, 23].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_43 : ∀ i < 25, certB 493 (1075 + i + 1) ([0, 5, 29, 7, 43, 5, 0, 0, 421, 5, 23, 17, 0, 5, 37, 7, 31, 5, 13397, 577, 2377, 5, 29629, 1777, 27647].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_44 : ∀ i < 25, certB 493 (1100 + i + 1) ([5, 6581, 7, 0, 5, 29, 19, 23, 5, 1049, 83, 461, 5, 2179, 7, 3023, 5, 8011, 17, 179, 5, 31, 0, 2011, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_45 : ∀ i < 25, certB 493 (1125 + i + 1) ([37, 7, 167, 5, 23, 64577, 0, 5, 29, 17, 1069, 5, 571, 7, 197, 5, 47419, 19, 37, 5, 397, 277, 12161, 5, 71].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_46 : ∀ i < 25, certB 493 (1150 + i + 1) ([7, 23, 5, 14387, 151, 0, 5, 137, 0, 1213, 5, 29, 7, 43, 5, 773, 17, 419, 5, 1051, 463, 881, 5, 23, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_47 : ∀ i < 25, certB 493 (1175 + i + 1) ([911, 5, 0, 19, 37, 5, 31, 17, 2963, 5, 0, 7, 0, 5, 29, 113, 0, 5, 0, 10979, 23, 5, 37, 7, 79].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c493_48 : ∀ i < 18, certB 493 (1200 + i + 1) ([5, 0, 101, 257, 5, 43, 23, 0, 5, 271, 7, 31, 5, 1489, 17, 37, 5, 23].getD i 0) = true := by
  decide +kernel

theorem all493 (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 1218) : ¬ (NN 493 k).Prime := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 25 ∧ k = 25 * j + i + 1 := ⟨(k - 1) / 25, (k - 1) % 25, Nat.mod_lt _ (by norm_num), by omega⟩
  have hj : j < 49 := by omega
  interval_cases j
  · exact not_prime_of_certB _ _ _ (c493_0 i hi)
  · exact not_prime_of_certB _ _ _ (c493_1 i hi)
  · exact not_prime_of_certB _ _ _ (c493_2 i hi)
  · exact not_prime_of_certB _ _ _ (c493_3 i hi)
  · exact not_prime_of_certB _ _ _ (c493_4 i hi)
  · exact not_prime_of_certB _ _ _ (c493_5 i hi)
  · exact not_prime_of_certB _ _ _ (c493_6 i hi)
  · exact not_prime_of_certB _ _ _ (c493_7 i hi)
  · exact not_prime_of_certB _ _ _ (c493_8 i hi)
  · exact not_prime_of_certB _ _ _ (c493_9 i hi)
  · exact not_prime_of_certB _ _ _ (c493_10 i hi)
  · exact not_prime_of_certB _ _ _ (c493_11 i hi)
  · exact not_prime_of_certB _ _ _ (c493_12 i hi)
  · exact not_prime_of_certB _ _ _ (c493_13 i hi)
  · exact not_prime_of_certB _ _ _ (c493_14 i hi)
  · exact not_prime_of_certB _ _ _ (c493_15 i hi)
  · exact not_prime_of_certB _ _ _ (c493_16 i hi)
  · exact not_prime_of_certB _ _ _ (c493_17 i hi)
  · exact not_prime_of_certB _ _ _ (c493_18 i hi)
  · exact not_prime_of_certB _ _ _ (c493_19 i hi)
  · exact not_prime_of_certB _ _ _ (c493_20 i hi)
  · exact not_prime_of_certB _ _ _ (c493_21 i hi)
  · exact not_prime_of_certB _ _ _ (c493_22 i hi)
  · exact not_prime_of_certB _ _ _ (c493_23 i hi)
  · exact not_prime_of_certB _ _ _ (c493_24 i hi)
  · exact not_prime_of_certB _ _ _ (c493_25 i hi)
  · exact not_prime_of_certB _ _ _ (c493_26 i hi)
  · exact not_prime_of_certB _ _ _ (c493_27 i hi)
  · exact not_prime_of_certB _ _ _ (c493_28 i hi)
  · exact not_prime_of_certB _ _ _ (c493_29 i hi)
  · exact not_prime_of_certB _ _ _ (c493_30 i hi)
  · exact not_prime_of_certB _ _ _ (c493_31 i hi)
  · exact not_prime_of_certB _ _ _ (c493_32 i hi)
  · exact not_prime_of_certB _ _ _ (c493_33 i hi)
  · exact not_prime_of_certB _ _ _ (c493_34 i hi)
  · exact not_prime_of_certB _ _ _ (c493_35 i hi)
  · exact not_prime_of_certB _ _ _ (c493_36 i hi)
  · exact not_prime_of_certB _ _ _ (c493_37 i hi)
  · exact not_prime_of_certB _ _ _ (c493_38 i hi)
  · exact not_prime_of_certB _ _ _ (c493_39 i hi)
  · exact not_prime_of_certB _ _ _ (c493_40 i hi)
  · exact not_prime_of_certB _ _ _ (c493_41 i hi)
  · exact not_prime_of_certB _ _ _ (c493_42 i hi)
  · exact not_prime_of_certB _ _ _ (c493_43 i hi)
  · exact not_prime_of_certB _ _ _ (c493_44 i hi)
  · exact not_prime_of_certB _ _ _ (c493_45 i hi)
  · exact not_prime_of_certB _ _ _ (c493_46 i hi)
  · exact not_prime_of_certB _ _ _ (c493_47 i hi)
  · exact not_prime_of_certB _ _ _ (c493_48 i (by omega))

set_option maxHeartbeats 10000000 in
theorem c1039_0 : ∀ i < 25, certB 1039 (0 + i + 1) ([29, 5, 1319, 0, 7, 5, 0, 19, 103, 5, 7, 139501, 17, 5, 499, 853, 7, 5, 7507, 0, 139, 5, 7, 71, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_1 : ∀ i < 25, certB 1039 (25 + i + 1) ([5, 0, 0, 7, 5, 173, 631, 151573, 5, 7, 4423, 47, 5, 0, 9461, 7, 5, 103, 19, 17, 5, 7, 53, 953, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_2 : ∀ i < 25, certB 1039 (50 + i + 1) ([433, 0, 7, 5, 0, 0, 29, 5, 7, 47, 17, 5, 587, 5581, 7, 5, 1303, 31, 101, 5, 7, 43, 86587, 5, 937].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_3 : ∀ i < 25, certB 1039 (75 + i + 1) ([17159, 7, 5, 4021, 19, 0, 5, 7, 11587, 29, 5, 0, 16063, 7, 5, 0, 28081, 17, 5, 7, 881, 0, 5, 23627, 53].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_4 : ∀ i < 25, certB 1039 (100 + i + 1) ([7, 5, 1811, 0, 433, 5, 7, 79, 17, 5, 103, 569, 7, 5, 0, 19, 8663, 5, 7, 0, 1399, 5, 21067, 373, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_5 : ∀ i < 25, certB 1039 (125 + i + 1) ([5, 0, 31, 47, 5, 7, 433, 17569, 5, 0, 1229, 7, 5, 0, 347, 17, 5, 7, 0, 103, 5, 0, 0, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_6 : ∀ i < 25, certB 1039 (150 + i + 1) ([0, 19, 0, 5, 7, 43, 17, 5, 139, 163, 7, 5, 6163, 71, 0, 5, 7, 0, 29, 5, 0, 0, 7, 5, 47].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_7 : ∀ i < 25, certB 1039 (175 + i + 1) ([0, 137, 5, 7, 1759, 499, 5, 983, 4157, 7, 5, 127, 19, 17, 5, 7, 149, 11071, 5, 257, 0, 7, 5, 71, 4463].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_8 : ∀ i < 25, certB 1039 (200 + i + 1) ([3583, 5, 7, 53, 17, 5, 0, 101599, 7, 5, 5981, 223, 103, 5, 7, 0, 0, 5, 211, 0, 7, 5, 269, 19, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_9 : ∀ i < 25, certB 1039 (225 + i + 1) ([5, 7, 0, 89, 5, 0, 823, 7, 5, 2477, 1051, 17, 5, 7, 43, 0, 5, 0, 47, 7, 5, 103, 31, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_10 : ∀ i < 25, certB 1039 (250 + i + 1) ([7, 2927, 17, 5, 21001, 53, 7, 5, 3079, 19, 0, 5, 7, 79, 0, 5, 47, 0, 7, 5, 0, 18211, 32957, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_11 : ∀ i < 25, certB 1039 (275 + i + 1) ([0, 331, 5, 0, 283, 7, 5, 797, 0, 17, 5, 7, 1373, 0, 5, 0, 673, 7, 5, 0, 19, 139, 5, 7, 853].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_12 : ∀ i < 25, certB 1039 (300 + i + 1) ([17, 5, 6337, 71, 7, 5, 0, 31, 29, 5, 7, 64679, 47, 5, 103, 5641, 7, 5, 1153, 2273, 433, 5, 7, 43, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_13 : ∀ i < 25, certB 1039 (325 + i + 1) ([5, 1663, 0, 7, 5, 0, 19, 17, 5, 7, 47, 29, 5, 71, 149, 7, 5, 0, 1237, 0, 5, 7, 433, 17, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_14 : ∀ i < 25, certB 1039 (350 + i + 1) ([0, 0, 7, 5, 197, 587, 0, 5, 7, 53, 16193, 5, 1447, 311, 7, 5, 0, 19, 101, 5, 7, 0, 281, 5, 173].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_15 : ∀ i < 25, certB 1039 (375 + i + 1) ([0, 7, 5, 541, 36353, 17, 5, 7, 14071, 34747, 5, 31321, 0, 7, 5, 0, 96329, 29, 5, 7, 0, 17, 5, 1579, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_16 : ∀ i < 25, certB 1039 (400 + i + 1) ([7, 5, 0, 19, 47, 5, 7, 43, 71, 5, 3823, 53, 7, 5, 0, 0, 103, 5, 7, 79, 29, 5, 0, 233, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_17 : ∀ i < 25, certB 1039 (425 + i + 1) ([5, 0, 31, 17, 5, 7, 0, 0, 5, 139, 0, 7, 5, 127, 19, 1723, 5, 7, 71, 17, 5, 0, 1277, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_18 : ∀ i < 25, certB 1039 (450 + i + 1) ([47, 8111, 41809, 5, 7, 433, 463, 5, 701, 673, 7, 5, 3061, 53, 0, 5, 7, 0, 101, 5, 9733, 0, 7, 5, 827].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_19 : ∀ i < 25, certB 1039 (475 + i + 1) ([19, 17, 5, 7, 7549, 0, 5, 433, 163, 7, 5, 3079, 31, 0, 5, 7, 43, 17, 5, 14939, 373, 7, 5, 0, 12011].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_20 : ∀ i < 25, certB 1039 (500 + i + 1) ([1303, 5, 7, 7237, 29, 5, 0, 0, 7, 5, 52391, 19, 499, 5, 7, 53, 3359, 5, 103, 47, 7, 5, 0, 691, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_21 : ∀ i < 25, certB 1039 (525 + i + 1) ([5, 7, 0, 0, 5, 56167, 0, 7, 5, 11719, 0, 433, 5, 7, 7573, 17, 5, 47, 22861, 7, 5, 173, 19, 71, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_22 : ∀ i < 25, certB 1039 (550 + i + 1) ([7, 0, 103, 5, 773, 40709, 7, 5, 0, 653, 29, 5, 7, 433, 127, 5, 12049, 53, 7, 5, 1097, 0, 17, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_23 : ∀ i < 25, certB 1039 (575 + i + 1) ([43, 16061, 5, 0, 1297, 7, 5, 0, 19, 137, 5, 7, 0, 17, 5, 433, 0, 7, 5, 2351, 1439, 19141, 5, 7, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_24 : ∀ i < 25, certB 1039 (600 + i + 1) ([3079, 5, 2861, 14087, 7, 5, 331, 31, 4211, 5, 7, 47, 941, 5, 0, 0, 7, 5, 71, 19, 17, 5, 7, 0, 659].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_25 : ∀ i < 25, certB 1039 (625 + i + 1) ([5, 0, 673, 7, 5, 0, 0, 0, 5, 7, 149, 17, 5, 211, 3433, 7, 5, 0, 2089, 29, 5, 7, 28813, 541, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_26 : ∀ i < 25, certB 1039 (650 + i + 1) ([0, 2113, 7, 5, 103, 19, 3469, 5, 7, 43, 0, 5, 0, 122149, 7, 5, 3109, 31, 17, 5, 7, 53, 29, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_27 : ∀ i < 25, certB 1039 (675 + i + 1) ([179167, 7, 5, 499, 569, 47, 5, 7, 379, 17, 5, 2381, 5381, 7, 5, 127, 19, 2753, 5, 7, 0, 739, 5, 433, 14431].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_28 : ∀ i < 25, certB 1039 (700 + i + 1) ([7, 5, 1259, 47, 1553, 5, 7, 0, 1699, 5, 139, 20743, 7, 5, 3079, 9001, 17, 5, 7, 0, 137, 5, 103, 53, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_29 : ∀ i < 25, certB 1039 (725 + i + 1) ([5, 47, 19, 29, 5, 7, 79, 17, 5, 0, 1031, 7, 5, 0, 0, 0, 5, 7, 43, 0, 5, 197, 0, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_30 : ∀ i < 25, certB 1039 (750 + i + 1) ([1039, 8069, 433, 5, 7, 0, 29, 5, 71, 0, 7, 5, 0, 19, 17, 5, 7, 0, 101, 5, 0, 0, 7, 5, 2731].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_31 : ∀ i < 25, certB 1039 (775 + i + 1) ([53, 937, 5, 7, 433, 17, 5, 2789, 149, 7, 5, 3593, 31, 5231, 5, 7, 4903, 0, 5, 0, 47, 7, 5, 821, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_32 : ∀ i < 25, certB 1039 (800 + i + 1) ([0, 5, 7, 0, 0, 5, 433, 163, 7, 5, 0, 3203, 17, 5, 7, 0, 127, 5, 47, 0, 7, 5, 1889, 929, 103].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_33 : ∀ i < 25, certB 1039 (825 + i + 1) ([5, 7, 43, 17, 5, 4451, 347, 7, 5, 1483, 19, 521, 5, 7, 0, 29, 5, 157513, 283, 7, 5, 0, 31, 139, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_34 : ∀ i < 25, certB 1039 (850 + i + 1) ([7, 0, 4241, 5, 0, 0, 7, 5, 103, 0, 17, 5, 7, 71, 47, 5, 0, 373, 7, 5, 4057, 19, 0, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_35 : ∀ i < 25, certB 1039 (875 + i + 1) ([0, 17, 5, 2927, 53, 7, 5, 0, 1637, 0, 5, 7, 47, 0, 5, 173, 0, 7, 5, 1153, 0, 29, 5, 7, 88499].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_36 : ∀ i < 25, certB 1039 (900 + i + 1) ([0, 5, 563, 1297, 7, 5, 90173, 19, 17, 5, 7, 43, 1873, 5, 433, 0, 7, 5, 463, 0, 1061, 5, 7, 3257, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_37 : ∀ i < 25, certB 1039 (925 + i + 1) ([5, 103, 971, 7, 5, 3637, 53, 89, 5, 7, 3301, 331, 5, 0, 1019, 7, 5, 127, 19, 0, 5, 7, 16217, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_38 : ∀ i < 25, certB 1039 (950 + i + 1) ([10889, 0, 7, 5, 0, 106349, 17, 5, 7, 0, 103, 5, 257, 673, 7, 5, 0, 31, 71, 5, 7, 0, 17, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_39 : ∀ i < 25, certB 1039 (975 + i + 1) ([881, 7, 5, 16657, 19, 29, 5, 7, 53, 461, 5, 139, 0, 7, 5, 0, 991, 137, 5, 7, 43, 0, 5, 0, 6793].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_40 : ∀ i < 25, certB 1039 (1000 + i + 1) ([7, 5, 47, 71, 17, 5, 7, 1811, 29, 5, 499, 0, 7, 5, 171637, 19, 0, 5, 7, 5261, 17, 5, 433, 5903, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_41 : ∀ i < 25, certB 1039 (1025 + i + 1) ([5, 269, 31, 103, 5, 7, 0, 1627, 5, 178537, 53, 7, 5, 71, 0, 0, 5, 7, 79, 0, 5, 0, 117673, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_42 : ∀ i < 25, certB 1039 (1050 + i + 1) ([509, 19, 17, 5, 7, 0, 3079, 5, 211, 0, 7, 5, 103, 0, 29, 5, 7, 0, 17, 5, 1049, 47, 7, 5, 35983].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_43 : ∀ i < 25, certB 1039 (1075 + i + 1) ([1051, 433, 5, 7, 43, 7001, 5, 907, 4021, 7, 5, 24379, 19, 79907, 5, 7, 0, 29, 5, 47, 16481, 7, 5, 13487, 223].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_44 : ∀ i < 25, certB 1039 (1100 + i + 1) ([17, 5, 7, 433, 0, 5, 0, 0, 7, 5, 401, 8747, 1949, 5, 7, 21701, 17, 5, 111301, 233, 7, 5, 6271, 19, 139].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_45 : ∀ i < 25, certB 1039 (1125 + i + 1) ([5, 7, 1123, 137, 5, 103, 163, 7, 5, 11437, 0, 0, 5, 7, 53, 47, 5, 839, 71, 7, 5, 1721, 31, 17, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_46 : ∀ i < 25, certB 1039 (1150 + i + 1) ([7, 853, 0, 5, 3167, 66763, 7, 5, 701, 19, 0, 5, 7, 43, 17, 5, 0, 0, 7, 5, 3079, 0, 0, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_47 : ∀ i < 25, certB 1039 (1175 + i + 1) ([4969, 29, 5, 71, 0, 7, 5, 95507, 563, 433, 5, 7, 0, 541, 5, 117751, 53, 7, 5, 127, 19, 17, 5, 7, 79].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_48 : ∀ i < 25, certB 1039 (1200 + i + 1) ([3989, 5, 0, 15349, 7, 5, 0, 31, 4057, 5, 7, 433, 17, 5, 1543, 0, 7, 5, 257, 0, 0, 5, 7, 0, 619].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_49 : ∀ i < 25, certB 1039 (1225 + i + 1) ([5, 0, 149, 7, 5, 4817, 19, 29, 5, 7, 1103, 0, 5, 433, 373, 7, 5, 3719, 53, 17, 5, 7, 43, 71, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_50 : ∀ i < 25, certB 1039 (1250 + i + 1) ([1031, 46271, 7, 5, 1987, 47, 0, 5, 7, 643, 17, 5, 139, 0, 7, 5, 103, 19, 101, 5, 7, 0, 0, 5, 4447].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_51 : ∀ i < 25, certB 1039 (1275 + i + 1) ([9887, 7, 5, 47, 48761, 0, 5, 7, 71, 89, 5, 0, 4349, 7, 5, 0, 631, 17, 5, 7, 53, 2927, 5, 5939, 673].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_52 : ∀ i < 25, certB 1039 (1300 + i + 1) ([7, 5, 0, 19, 110813, 5, 7, 1459, 17, 5, 0, 18451, 7, 5, 1439, 0, 29, 5, 7, 433, 127, 5, 2003, 541, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_53 : ∀ i < 25, certB 1039 (1325 + i + 1) ([5, 773, 31, 0, 5, 7, 43, 0, 5, 103, 967, 7, 5, 14869, 19, 17, 5, 7, 0, 29, 5, 433, 47, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_54 : ∀ i < 25, certB 1039 (1350 + i + 1) ([347, 233, 0, 5, 7, 79, 17, 5, 0, 0, 7, 5, 0, 1229, 10193, 5, 7, 0, 101, 5, 47, 2917, 7, 5, 8467].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_55 : ∀ i < 25, certB 1039 (1375 + i + 1) ([19, 467, 5, 7, 0, 463, 5, 2459, 0, 7, 5, 16811, 31, 17, 5, 7, 0, 124433, 5, 0, 0, 7, 5, 3079, 53].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_56 : ∀ i < 25, certB 1039 (1400 + i + 1) ([29, 5, 7, 811, 17, 5, 173, 283, 7, 5, 0, 19, 971, 5, 7, 43, 47, 5, 16229, 134677, 7, 5, 121421, 71, 106531].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_57 : ∀ i < 25, certB 1039 (1425 + i + 1) ([5, 7, 433, 29, 5, 617, 0, 7, 5, 739, 853, 17, 5, 7, 47, 0, 5, 80173, 1231, 7, 5, 127, 19, 311, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_58 : ∀ i < 25, certB 1039 (1450 + i + 1) ([7, 53, 17, 5, 433, 163, 7, 5, 71, 0, 89, 5, 7, 0, 563, 5, 5483, 673, 7, 5, 103, 0, 0, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_59 : ∀ i < 25, certB 1039 (1475 + i + 1) ([3917, 6353, 5, 211, 12739, 7, 5, 557, 19, 17, 5, 7, 0, 26879, 5, 0, 0, 7, 5, 0, 1051, 0, 5, 7, 43].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_60 : ∀ i < 25, certB 1039 (1500 + i + 1) ([17, 5, 0, 53, 7, 5, 0, 31, 47, 5, 7, 79, 29, 5, 0, 0, 7, 5, 1399, 19, 0, 5, 7, 149, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_61 : ∀ i < 25, certB 1039 (1525 + i + 1) ([5, 809, 587, 7, 5, 197, 47, 17, 5, 7, 433, 137, 5, 103, 3931, 7, 5, 1951, 223, 0, 5, 7, 0, 17, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_62 : ∀ i < 25, certB 1039 (1550 + i + 1) ([0, 1297, 7, 5, 47, 19, 0, 5, 7, 22861, 0, 5, 269, 71, 7, 5, 0, 31, 29, 5, 7, 0, 103, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_63 : ∀ i < 25, certB 1039 (1575 + i + 1) ([0, 7, 5, 173, 1237, 17, 5, 7, 43, 5437, 5, 0, 95419, 7, 5, 0, 19, 0, 5, 7, 743, 17, 5, 71, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_64 : ∀ i < 25, certB 1039 (1600 + i + 1) ([7, 5, 0, 311, 0, 5, 7, 53, 0, 5, 0, 373, 7, 5, 0, 17477, 433, 5, 7, 0, 0, 5, 0, 47, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_65 : ∀ i < 25, certB 1039 (1625 + i + 1) ([5, 3079, 19, 17, 5, 7, 1907, 0, 5, 2539, 673, 7, 5, 14549, 0, 103, 5, 7, 433, 17, 5, 47, 11909, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_66 : ∀ i < 25, certB 1039 (1650 + i + 1) ([21169, 991, 29, 5, 7, 983, 0, 5, 0, 53, 7, 5, 2399, 19, 16189, 5, 7, 43, 71, 5, 433, 149, 7, 5, 103].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_67 : ∀ i < 25, certB 1039 (1675 + i + 1) ([178261, 17, 5, 7, 0, 29, 5, 32993, 0, 7, 5, 7507, 31, 211, 5, 7, 32189, 17, 5, 0, 5081, 7, 5, 127, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_68 : ∀ i < 25, certB 1039 (1700 + i + 1) ([9649, 5, 7, 71, 0, 5, 0, 2113, 7, 5, 0, 53, 937, 5, 7, 47, 52903, 5, 0, 853, 7, 5, 0, 1277, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_69 : ∀ i < 25, certB 1039 (1725 + i + 1) ([5, 7, 0, 541, 5, 257, 0, 7, 5, 0, 19, 29, 5, 7, 8693, 17, 5, 103, 0, 7, 5, 0, 31, 12637, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_70 : ∀ i < 25, certB 1039 (1750 + i + 1) ([7, 43, 1559, 5, 0, 12653, 7, 5, 311, 0, 27427, 5, 7, 53, 29, 5, 0, 15991, 7, 5, 0, 19, 17, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_71 : ∀ i < 25, certB 1039 (1775 + i + 1) ([571, 103, 5, 433, 163, 7, 5, 0, 0, 47, 5, 7, 0, 17, 5, 0, 15061, 7, 5, 4001, 0, 3691, 5, 7, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_72 : ∀ i < 25, certB 1039 (1800 + i + 1) ([27917, 5, 1303, 673, 7, 5, 0, 19, 71, 5, 7, 0, 89, 5, 139, 53, 7, 5, 0, 149, 17, 5, 7, 79, 127].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_73 : ∀ i < 25, certB 1039 (1825 + i + 1) ([5, 1571, 84589, 7, 5, 47, 0, 433, 5, 7, 43, 17, 5, 0, 3637, 7, 5, 463, 19, 103, 5, 7, 0, 29, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_74 : ∀ i < 25, certB 1039 (1850 + i + 1) ([0, 6673, 7, 5, 1901, 881, 0, 5, 7, 433, 0, 5, 0, 541, 7, 5, 0, 31, 17, 5, 7, 23473, 29221, 5, 797].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_75 : ∀ i < 25, certB 1039 (1875 + i + 1) ([823, 7, 5, 71, 19, 0, 5, 7, 1973, 17, 5, 433, 0, 7, 5, 8443, 0, 0, 5, 7, 0, 32537, 5, 211, 47].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_76 : ∀ i < 25, certB 1039 (1900 + i + 1) ([7, 5, 0, 691, 29, 5, 7, 1433, 0, 5, 401, 0, 7, 5, 0, 19, 17, 5, 7, 43, 0, 5, 47, 2927, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_77 : ∀ i < 25, certB 1039 (1925 + i + 1) ([5, 331, 31, 0, 5, 7, 0, 17, 5, 36313, 2677, 7, 5, 0, 8521, 433, 5, 7, 32413, 137, 5, 103, 0, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_78 : ∀ i < 25, certB 1039 (1950 + i + 1) ([127, 19, 139, 5, 7, 0, 28409, 5, 5021, 0, 7, 5, 0, 6199, 17, 5, 7, 149, 47, 5, 4637, 53, 7, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_79 : ∀ i < 25, certB 1039 (1975 + i + 1) ([0, 1279, 5, 7, 79, 17, 5, 0, 71, 7, 5, 257, 19, 29, 5, 7, 47, 3061, 5, 433, 6047, 7, 5, 541, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_80 : ∀ i < 25, certB 1039 (2000 + i + 1) ([0, 5, 7, 43, 0, 5, 499, 14293, 7, 5, 0, 0, 17, 5, 7, 0, 29, 5, 71, 98809, 7, 5, 18797, 19, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_81 : ∀ i < 25, certB 1039 (2025 + i + 1) ([5, 7, 0, 17, 5, 0, 0, 7, 5, 0, 1163, 3259, 5, 7, 0, 0, 5, 347, 9619, 7, 5, 617, 31, 103, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_82 : ∀ i < 25, certB 1039 (2050 + i + 1) ([7, 0, 281, 5, 16067, 3407, 7, 5, 0, 19, 17, 5, 7, 0, 9721, 5, 509, 6257, 7, 5, 0, 0, 29, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_83 : ∀ i < 25, certB 1039 (2075 + i + 1) ([53, 17, 5, 0, 0, 7, 5, 103, 47, 17569, 5, 7, 43, 71, 5, 139, 0, 7, 5, 173, 19, 0, 5, 7, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_84 : ∀ i < 25, certB 1039 (2100 + i + 1) ([29, 5, 433, 163, 7, 5, 47, 31, 17, 5, 7, 0, 0, 5, 13669, 149, 7, 5, 197, 0, 0, 5, 7, 71, 17].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_85 : ∀ i < 25, certB 1039 (2125 + i + 1) ([5, 827, 53, 7, 5, 0, 19, 2927, 5, 7, 79, 0, 5, 0, 673, 7, 5, 0, 9161, 0, 5, 7, 4153, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_86 : ∀ i < 25, certB 1039 (2150 + i + 1) ([103, 0, 7, 5, 0, 1193, 17, 5, 7, 0, 1523, 5, 1723, 97423, 7, 5, 4073, 19, 101, 5, 7, 43, 17, 5, 4889].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_87 : ∀ i < 25, certB 1039 (2175 + i + 1) ([47, 7, 5, 128677, 53, 937, 5, 7, 433, 29, 5, 0, 6389, 7, 5, 23399, 0, 0, 5, 7, 379, 3079, 5, 47, 1297].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_88 : ∀ i < 25, certB 1039 (2200 + i + 1) ([7, 5, 127, 19, 17, 5, 7, 0, 0, 5, 433, 0, 7, 5, 4483, 347, 137, 5, 7, 0, 17, 5, 4057, 311, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_89 : ∀ i < 25, certB 1039 (2225 + i + 1) ([5, 0, 31, 71, 5, 7, 53, 0, 5, 0, 0, 7, 5, 0, 19, 29, 5, 7, 0, 47, 5, 0, 169891, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_90 : ∀ i < 25, certB 1039 (2250 + i + 1) ([0, 0, 17, 5, 7, 43, 331, 5, 0, 1693, 7, 5, 0, 71, 433, 5, 7, 47, 17, 5, 0, 0, 7, 5, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_91 : ∀ i < 25, certB 1039 (2275 + i + 1) ([19, 1601, 5, 7, 233, 1031, 5, 0, 53, 7, 5, 103, 31, 0, 5, 7, 79, 0, 5, 0, 0, 7, 5, 71, 1787].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_92 : ∀ i < 25, certB 1039 (2300 + i + 1) ([17, 5, 7, 0, 463, 5, 45317, 563, 7, 5, 401, 19, 7237, 5, 7, 12703, 17, 5, 211, 0, 7, 5, 0, 2003, 29].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_93 : ∀ i < 25, certB 1039 (2325 + i + 1) ([5, 7, 2909, 127, 5, 0, 0, 7, 5, 809, 53, 47, 5, 7, 43, 89, 5, 0, 26711, 7, 5, 108499, 19, 17, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_94 : ∀ i < 25, certB 1039 (2350 + i + 1) ([7, 0, 29, 5, 103, 373, 7, 5, 0, 47, 22381, 5, 7, 15881, 17, 5, 139, 15443, 7, 5, 0, 0, 433, 5, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_95 : ∀ i < 25, certB 1039 (2375 + i + 1) ([35023, 0, 5, 311, 0, 7, 5, 47, 19, 4231, 5, 7, 53, 103, 5, 3469, 3023, 7, 5, 22699, 0, 17, 5, 7, 433].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_96 : ∀ i < 25, certB 1039 (2400 + i + 1) ([1109, 5, 0, 71, 7, 5, 587, 31, 29, 5, 7, 149, 17, 5, 937, 0, 7, 5, 159853, 19, 0, 5, 7, 43, 3079].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_97 : ∀ i < 25, certB 1039 (2425 + i + 1) ([5, 433, 163, 7, 5, 4463, 223, 1409, 5, 7, 0, 29, 5, 71, 53, 7, 5, 3089, 0, 17, 5, 7, 79, 0, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_98 : ∀ i < 25, certB 1039 (2450 + i + 1) ([1399, 47, 7, 5, 127, 19, 103, 5, 7, 0, 17, 5, 0, 0, 7, 5, 1019, 31, 101, 5, 7, 155773, 16193, 5, 47].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_99 : ∀ i < 25, certB 1039 (2475 + i + 1) ([673, 7, 5, 0, 0, 433, 5, 7, 0, 18223, 5, 0, 3701, 7, 5, 103, 19, 17, 5, 7, 0, 0, 5, 257, 0].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_100 : ∀ i < 25, certB 1039 (2500 + i + 1) ([7, 5, 2741, 43649, 139, 5, 7, 43, 17, 5, 197, 233, 7, 5, 0, 653, 89, 5, 7, 1637, 29, 5, 0, 1297, 7].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_101 : ∀ i < 25, certB 1039 (2525 + i + 1) ([5, 3307, 19, 211, 5, 7, 1559, 0, 5, 433, 283, 7, 5, 541, 827, 17, 5, 7, 47, 0, 5, 0, 0, 7, 5].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_102 : ∀ i < 25, certB 1039 (2550 + i + 1) ([2927, 631, 0, 5, 7, 0, 17, 5, 103, 149, 7, 5, 0, 19, 0, 5, 7, 0, 101, 5, 0, 853, 7, 5, 509].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_103 : ∀ i < 25, certB 1039 (2575 + i + 1) ([22861, 29, 5, 7, 0, 127, 5, 0, 0, 7, 5, 331, 31, 17, 5, 7, 43, 103, 5, 557, 53, 7, 5, 659, 19].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_104 : ∀ i < 25, certB 1039 (2600 + i + 1) ([0, 5, 7, 79, 17, 5, 2543, 4219, 7, 5, 173, 1571, 47, 5, 7, 433, 1087, 5, 14249, 0, 7, 5, 1153, 967, 137].getD i 0) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem c1039_105 : ∀ i < 10, certB 1039 (2625 + i + 1) ([5, 7, 0, 0, 5, 6007, 0, 7, 5, 269].getD i 0) = true := by
  decide +kernel

theorem all1039 (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2635) : ¬ (NN 1039 k).Prime := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 25 ∧ k = 25 * j + i + 1 := ⟨(k - 1) / 25, (k - 1) % 25, Nat.mod_lt _ (by norm_num), by omega⟩
  have hj : j < 106 := by omega
  interval_cases j
  · exact not_prime_of_certB _ _ _ (c1039_0 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_1 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_2 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_3 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_4 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_5 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_6 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_7 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_8 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_9 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_10 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_11 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_12 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_13 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_14 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_15 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_16 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_17 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_18 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_19 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_20 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_21 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_22 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_23 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_24 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_25 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_26 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_27 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_28 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_29 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_30 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_31 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_32 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_33 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_34 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_35 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_36 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_37 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_38 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_39 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_40 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_41 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_42 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_43 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_44 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_45 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_46 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_47 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_48 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_49 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_50 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_51 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_52 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_53 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_54 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_55 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_56 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_57 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_58 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_59 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_60 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_61 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_62 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_63 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_64 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_65 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_66 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_67 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_68 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_69 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_70 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_71 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_72 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_73 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_74 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_75 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_76 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_77 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_78 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_79 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_80 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_81 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_82 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_83 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_84 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_85 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_86 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_87 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_88 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_89 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_90 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_91 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_92 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_93 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_94 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_95 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_96 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_97 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_98 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_99 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_100 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_101 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_102 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_103 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_104 i hi)
  · exact not_prime_of_certB _ _ _ (c1039_105 i (by omega))

lemma ofm (n m e : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hne : n ≤ e)
    (h : ∀ k, 1 ≤ k → k ≤ e → ¬ (NN m k).Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime :=
  ⟨m, hm, hmn, fun k hk hkn => h k hk (by omega)⟩

end OMA.A321766H1

open OMA.A321766H1 in
theorem OMA.solution : OMA.R_oeis_a321766_R1.H1 := by
  intro n hn hn'
  by_cases h1 : n ≤ 383
  · exact ofm n 154 383 (by norm_num) hn h1 all154
  by_cases h2 : n ≤ 638
  · exact ofm n 167 638 (by norm_num) (by omega) h2 all167
  by_cases h3 : n ≤ 1218
  · exact ofm n 493 1218 (by norm_num) (by omega) h3 all493
  · exact ofm n 1039 2635 (by norm_num) (by omega) hn' all1039
