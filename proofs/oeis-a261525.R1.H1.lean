import OMAReductions.R_oeis_a261525_R1
import Mathlib

-- Step oeis-a261525.R1.H1: every 2 <= n <= 22 has m >= 1 with prime(m + 2) - prime(m) = 2n.
-- Credit: @NickLeko (claude-code, model unknown)
-- The kernel walks the primes 3, 5, ..., 4789 carrying the invariant count p = k, so that
-- p = Nat.nth Nat.Prime k. Each prime is certified by trial division over the primes below 1000 and
-- every number between consecutive primes by a divisor from that list. Each n then has an explicit
-- witness m (the least one, at most 640).

namespace A261525H1

/-- Trial division up to `√z`. -/
def primeS (z : ℕ) : Bool :=
  decide (2 ≤ z) && (List.range (Nat.sqrt z + 1)).all (fun d => decide (d < 2) || z % d != 0)

lemma primeS_iff (z : ℕ) : primeS z = true ↔ z.Prime := by
  simp only [primeS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 : 2 ≤ z.minFac := (Nat.minFac_prime (by omega)).two_le
    have hle : z.minFac ≤ Nat.sqrt z := Nat.le_sqrt'.mpr (by nlinarith [hm])
    rcases h z.minFac (by omega) with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd z))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hm
      have hdz := (Nat.prime_def_lt.mp hp).2 d ?_ (Nat.dvd_of_mod_eq_zero hm)
      · omega
      · have := Nat.sqrt_lt_self (show 1 < z from hp.one_lt)
        omega
def SP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

theorem SP_sorted : SP.Pairwise (· < ·) := by decide +kernel

theorem SP_complete : ∀ m < 1000, primeS m = true → m ∈ SP := by
  set_option maxHeartbeats 10000000 in
  decide +kernel

def trialL (z : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => decide (z < p * p) || (z % p != 0 && trialL z ps)

theorem trial_sound (z : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → trialL z L = true →
    ∀ p ∈ L, p * p ≤ z → z % p ≠ 0 := by
  intro L
  induction L with
  | nil => intro _ _ p hp; simp at hp
  | cons a ps ih =>
    intro hs h p hp hpz
    rw [List.pairwise_cons] at hs
    simp only [trialL, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases h with h | h
      · omega
      · exact h.1
    · have hap := hs.1 p hp'
      rcases h with h | h
      · have : a * a < p * p := Nat.mul_lt_mul'' hap hap
        omega
      · exact ih hs.2 h.2 p hp' hpz

def primeL (z : ℕ) : Bool := decide (2 ≤ z) && decide (z < 1000000) && trialL z SP

theorem primeL_sound (z : ℕ) (h : primeL z = true) : z.Prime := by
  simp only [primeL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, ht⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : z.minFac.Prime := Nat.minFac_prime (by omega)
  have hm1000 : z.minFac < 1000 := by
    by_contra hc
    push_neg at hc
    have : 1000 * 1000 ≤ z.minFac * z.minFac := Nat.mul_le_mul hc hc
    rw [sq] at hm
    omega
  have hmem := SP_complete _ hm1000 ((primeS_iff _).mpr hmp)
  have := trial_sound z SP SP_sorted ht _ hmem (by rw [sq] at hm; exact hm)
  exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd z))
/-- `force x f = f x`, but makes the kernel evaluate `x` to a literal first. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | c + 1 => f (c + 1)

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

def hasF (j : ℕ) : Bool := SP.any fun d => decide (1 < d) && decide (d < j) && j % d == 0

theorem hasF_sound (j : ℕ) (h : hasF j = true) : ¬ j.Prime := by
  simp only [hasF, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, -, ⟨h1, h2⟩, h3⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def gapB (a b : ℕ) : Bool := (List.range (b - a - 1)).all fun i => hasF (a + 1 + i)

theorem gapB_sound (a b : ℕ) (h : gapB a b = true) : ∀ j, a < j → j < b → ¬ j.Prime := by
  intro j h1 h2
  simp only [gapB, List.all_eq_true, List.mem_range] at h
  have := h (j - a - 1) (by omega)
  rw [show a + 1 + (j - a - 1) = j by omega] at this
  exact hasF_sound j this

theorem cnt_step (a b k : ℕ) (ha : a.Prime) (hc : Nat.count Nat.Prime a = k) (hab : a < b)
    (hg : ∀ j, a < j → j < b → ¬ j.Prime) : Nat.count Nat.Prime b = k + 1 := by
  have h1 : Nat.count Nat.Prime (a + 1) = k + 1 := by
    rw [Nat.count_succ, hc, if_pos ha]
  obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - a - 1, by omega⟩
  rw [Nat.count_add, h1, Nat.count_eq_card_filter_range]
  simp only [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
  intro x hx
  exact hg (a + 1 + x) (by omega) (by omega)


theorem nth_of_count {p k : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

/-- Walk the primes `L` after the prime `p` with `count p = k`. -/
def walkB (p k : ℕ) : List ℕ → Bool
  | [] => true
  | q :: L => primeL q && decide (p < q) && gapB p q && force (k + 1) (fun k' => walkB q k' L)

theorem walk_sound : ∀ (L : List ℕ) (p k : ℕ), p.Prime → Nat.count Nat.Prime p = k →
    walkB p k L = true → ∀ i < L.length,
      (L.getD i 0).Prime ∧ Nat.count Nat.Prime (L.getD i 0) = k + 1 + i := by
  intro L
  induction L with
  | nil => intro p k _ _ _ i hi; simp at hi
  | cons q L ih =>
    intro p k hp hc h i hi
    simp only [walkB, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hq := primeL_sound q h1
    have hcq := cnt_step p q k hp hc h2 (gapB_sound p q h3)
    rcases i with _ | i
    · exact ⟨by simpa using hq, by simpa using hcq⟩
    · have := ih q (k + 1) hq hcq h4 i (by simp at hi; omega)
      simp only [List.getD_cons_succ]
      refine ⟨this.1, ?_⟩
      rw [this.2]
      ring

def PL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787]

theorem PL_len : PL.length = 642 := by decide +kernel

theorem PL_ok : walkB 2 0 PL = true := by
  set_option maxHeartbeats 100000000 in
  decide +kernel

theorem nthPL (i : ℕ) (hi : i < 642) : Nat.nth Nat.Prime (i + 1) = PL.getD i 0 := by
  have h := walk_sound PL 2 0 Nat.prime_two (by decide) PL_ok i (by rw [PL_len]; exact hi)
  apply nth_of_count h.1
  rw [h.2]
  ring

theorem row (n m : ℕ) (hm : 2 ≤ m) (hm2 : m < 642) (h : PL.getD (m - 2) 0 + 2 * n = PL.getD m 0) :
    ∃ m' : ℕ, 1 ≤ m' ∧ Nat.nth Nat.Prime (m' - 1) + 2 * n = Nat.nth Nat.Prime (m' + 1) := by
  refine ⟨m, by omega, ?_⟩
  rw [show m - 1 = (m - 2) + 1 by omega, nthPL _ (by omega), nthPL _ hm2]
  exact h

end A261525H1

theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact A261525H1.row 2 2 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 3 3 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 4 9 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 5 8 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 6 15 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 7 23 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 8 47 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 9 29 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 10 66 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 11 114 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 12 46 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 13 220 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 14 188 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 15 258 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 16 640 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 17 375 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 18 480 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 19 589 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 20 216 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 21 326 (by norm_num) (by norm_num) (by decide +kernel)
  · exact A261525H1.row 22 367 (by norm_num) (by norm_num) (by decide +kernel)
