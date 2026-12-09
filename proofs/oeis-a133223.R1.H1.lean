import OMAReductions.R_oeis_a133223_R1

-- Step oeis-a133223.R1.H1: for 10 < s ≤ 150 with 3 ∤ s there is a prime with digits in {2, 3}
-- and digit sum s.
-- Credit: @NickLeko (claude-code, model unknown)
-- One explicit prime per s (at most 51 digits). Primality: Lucas' test (Mathlib's
-- `lucas_primality`) with a fully factored p - 1, the modular powers computed by a binary
-- exponentiation `pm` proved equal to `b ^ e % m`; every prime factor is certified the same way,
-- down to factors below 10^5, which are checked by trial division (also proved correct here).
-- Digits are read off with `Nat.digits_ofDigits`.

namespace A133223H1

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

/-- A Boolean primality test that the kernel can evaluate (used below `10 ^ 5`). -/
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

/-- Binary modular exponentiation with fuel. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm m f (b * b % m) (e / 2) * b % m
    else pm m f (b * b % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; simp [pm]
  | succ f ih =>
    intro b e he
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp
    rw [if_neg h0]
    have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    by_cases h1 : e % 2 = 1
    · rw [if_pos h1, ih _ _ hlt, key, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
      congr 2; omega
    · rw [if_neg h1, ih _ _ hlt, key]
      congr 2; omega

/-- Lucas' primality test with a fully factored `p - 1`, using `pm` for the powers. -/
theorem lucas_cert (p a : ℕ) (fs : List ℕ) (hp : 2 ≤ p) (hbits : p < 2 ^ 200)
    (hprime : ∀ q ∈ fs, q.Prime) (hprod : fs.prod = p - 1)
    (h1 : pm p 200 a (p - 1) = 1) (h2 : ∀ q ∈ fs, pm p 200 a ((p - 1) / q) ≠ 1) : p.Prime := by
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 200 := fun k hk => by omega
  apply lucas_primality p (a : ZMod p)
  · have e : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← pm_eq p 200 a (p - 1) (hlt _ le_rfl), h1]
      exact (Nat.one_mod_eq_one.2 (by omega)).symm
    simpa using e
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.1 hq)).1 hdvd
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).1 hqr
    subst hqr'
    apply h2 q hr
    have e : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 (by omega)] at e
    rw [pm_eq p 200 a _ (hlt _ (Nat.div_le_self _ _)), e]

theorem P2 : Nat.Prime 2 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3 : Nat.Prime 3 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5 : Nat.Prime 5 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7 : Nat.Prime 7 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P11 : Nat.Prime 11 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13 : Nat.Prime 13 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P17 : Nat.Prime 17 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P19 : Nat.Prime 19 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23 : Nat.Prime 23 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P29 : Nat.Prime 29 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P31 : Nat.Prime 31 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P37 : Nat.Prime 37 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P41 : Nat.Prime 41 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P43 : Nat.Prime 43 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P47 : Nat.Prime 47 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P53 : Nat.Prime 53 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P59 : Nat.Prime 59 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P61 : Nat.Prime 61 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P67 : Nat.Prime 67 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P71 : Nat.Prime 71 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P73 : Nat.Prime 73 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P79 : Nat.Prime 79 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P83 : Nat.Prime 83 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P89 : Nat.Prime 89 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P97 : Nat.Prime 97 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P101 : Nat.Prime 101 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P103 : Nat.Prime 103 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P107 : Nat.Prime 107 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P109 : Nat.Prime 109 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P113 : Nat.Prime 113 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P127 : Nat.Prime 127 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P131 : Nat.Prime 131 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P137 : Nat.Prime 137 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P139 : Nat.Prime 139 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P149 : Nat.Prime 149 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P151 : Nat.Prime 151 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P157 : Nat.Prime 157 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P163 : Nat.Prime 163 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P167 : Nat.Prime 167 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P173 : Nat.Prime 173 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P179 : Nat.Prime 179 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P181 : Nat.Prime 181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P191 : Nat.Prime 191 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P193 : Nat.Prime 193 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P197 : Nat.Prime 197 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P199 : Nat.Prime 199 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P211 : Nat.Prime 211 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P223 : Nat.Prime 223 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P227 : Nat.Prime 227 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P229 : Nat.Prime 229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P233 : Nat.Prime 233 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P241 : Nat.Prime 241 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P251 : Nat.Prime 251 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P257 : Nat.Prime 257 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P263 : Nat.Prime 263 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P269 : Nat.Prime 269 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P271 : Nat.Prime 271 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P277 : Nat.Prime 277 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P281 : Nat.Prime 281 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P283 : Nat.Prime 283 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P293 : Nat.Prime 293 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P307 : Nat.Prime 307 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P311 : Nat.Prime 311 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P317 : Nat.Prime 317 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P331 : Nat.Prime 331 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P337 : Nat.Prime 337 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P347 : Nat.Prime 347 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P349 : Nat.Prime 349 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P353 : Nat.Prime 353 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P367 : Nat.Prime 367 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P383 : Nat.Prime 383 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P389 : Nat.Prime 389 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P397 : Nat.Prime 397 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P409 : Nat.Prime 409 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P419 : Nat.Prime 419 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P431 : Nat.Prime 431 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P463 : Nat.Prime 463 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P467 : Nat.Prime 467 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P479 : Nat.Prime 479 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P491 : Nat.Prime 491 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P499 : Nat.Prime 499 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P509 : Nat.Prime 509 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P521 : Nat.Prime 521 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P557 : Nat.Prime 557 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P563 : Nat.Prime 563 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P569 : Nat.Prime 569 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P571 : Nat.Prime 571 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P577 : Nat.Prime 577 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P587 : Nat.Prime 587 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P601 : Nat.Prime 601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P617 : Nat.Prime 617 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P653 : Nat.Prime 653 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P683 : Nat.Prime 683 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P691 : Nat.Prime 691 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P701 : Nat.Prime 701 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P709 : Nat.Prime 709 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P727 : Nat.Prime 727 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P751 : Nat.Prime 751 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P761 : Nat.Prime 761 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P769 : Nat.Prime 769 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P787 : Nat.Prime 787 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P809 : Nat.Prime 809 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P811 : Nat.Prime 811 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P821 : Nat.Prime 821 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P827 : Nat.Prime 827 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P829 : Nat.Prime 829 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P859 : Nat.Prime 859 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P883 : Nat.Prime 883 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P919 : Nat.Prime 919 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P967 : Nat.Prime 967 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P977 : Nat.Prime 977 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P991 : Nat.Prime 991 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1009 : Nat.Prime 1009 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1019 : Nat.Prime 1019 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1033 : Nat.Prime 1033 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1049 : Nat.Prime 1049 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1051 : Nat.Prime 1051 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1061 : Nat.Prime 1061 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1087 : Nat.Prime 1087 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1093 : Nat.Prime 1093 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1153 : Nat.Prime 1153 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1181 : Nat.Prime 1181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1193 : Nat.Prime 1193 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1229 : Nat.Prime 1229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1237 : Nat.Prime 1237 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1259 : Nat.Prime 1259 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1283 : Nat.Prime 1283 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1297 : Nat.Prime 1297 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1301 : Nat.Prime 1301 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1303 : Nat.Prime 1303 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1361 : Nat.Prime 1361 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1381 : Nat.Prime 1381 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1423 : Nat.Prime 1423 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1483 : Nat.Prime 1483 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1511 : Nat.Prime 1511 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1571 : Nat.Prime 1571 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1583 : Nat.Prime 1583 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1637 : Nat.Prime 1637 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1667 : Nat.Prime 1667 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1693 : Nat.Prime 1693 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1753 : Nat.Prime 1753 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1777 : Nat.Prime 1777 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1931 : Nat.Prime 1931 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1933 : Nat.Prime 1933 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1949 : Nat.Prime 1949 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1997 : Nat.Prime 1997 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1999 : Nat.Prime 1999 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2017 : Nat.Prime 2017 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2111 : Nat.Prime 2111 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2161 : Nat.Prime 2161 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2203 : Nat.Prime 2203 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2251 : Nat.Prime 2251 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2267 : Nat.Prime 2267 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2269 : Nat.Prime 2269 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2293 : Nat.Prime 2293 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2309 : Nat.Prime 2309 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2383 : Nat.Prime 2383 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2399 : Nat.Prime 2399 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2417 : Nat.Prime 2417 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2473 : Nat.Prime 2473 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2521 : Nat.Prime 2521 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2593 : Nat.Prime 2593 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2621 : Nat.Prime 2621 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2657 : Nat.Prime 2657 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2663 : Nat.Prime 2663 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2689 : Nat.Prime 2689 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2711 : Nat.Prime 2711 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2749 : Nat.Prime 2749 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2767 : Nat.Prime 2767 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2797 : Nat.Prime 2797 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2803 : Nat.Prime 2803 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2861 : Nat.Prime 2861 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2999 : Nat.Prime 2999 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3011 : Nat.Prime 3011 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3049 : Nat.Prime 3049 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3271 : Nat.Prime 3271 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3323 : Nat.Prime 3323 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3331 : Nat.Prime 3331 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3343 : Nat.Prime 3343 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3389 : Nat.Prime 3389 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3433 : Nat.Prime 3433 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3511 : Nat.Prime 3511 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3547 : Nat.Prime 3547 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3583 : Nat.Prime 3583 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3671 : Nat.Prime 3671 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3691 : Nat.Prime 3691 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3739 : Nat.Prime 3739 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3989 : Nat.Prime 3989 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4093 : Nat.Prime 4093 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4129 : Nat.Prime 4129 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4139 : Nat.Prime 4139 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4229 : Nat.Prime 4229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4441 : Nat.Prime 4441 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4481 : Nat.Prime 4481 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4483 : Nat.Prime 4483 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4513 : Nat.Prime 4513 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4649 : Nat.Prime 4649 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4723 : Nat.Prime 4723 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4751 : Nat.Prime 4751 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4799 : Nat.Prime 4799 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4919 : Nat.Prime 4919 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4943 : Nat.Prime 4943 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4973 : Nat.Prime 4973 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4999 : Nat.Prime 4999 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5011 : Nat.Prime 5011 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5147 : Nat.Prime 5147 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5189 : Nat.Prime 5189 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5431 : Nat.Prime 5431 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5623 : Nat.Prime 5623 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5741 : Nat.Prime 5741 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5783 : Nat.Prime 5783 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5843 : Nat.Prime 5843 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5869 : Nat.Prime 5869 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6121 : Nat.Prime 6121 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6163 : Nat.Prime 6163 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6301 : Nat.Prime 6301 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6337 : Nat.Prime 6337 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6469 : Nat.Prime 6469 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6491 : Nat.Prime 6491 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6563 : Nat.Prime 6563 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6803 : Nat.Prime 6803 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6917 : Nat.Prime 6917 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7333 : Nat.Prime 7333 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7351 : Nat.Prime 7351 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7621 : Nat.Prime 7621 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7757 : Nat.Prime 7757 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8209 : Nat.Prime 8209 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8263 : Nat.Prime 8263 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8731 : Nat.Prime 8731 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8821 : Nat.Prime 8821 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8831 : Nat.Prime 8831 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9091 : Nat.Prime 9091 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9161 : Nat.Prime 9161 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9349 : Nat.Prime 9349 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9439 : Nat.Prime 9439 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9497 : Nat.Prime 9497 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9623 : Nat.Prime 9623 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9661 : Nat.Prime 9661 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9901 : Nat.Prime 9901 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9929 : Nat.Prime 9929 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P10223 : Nat.Prime 10223 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P10597 : Nat.Prime 10597 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P10631 : Nat.Prime 10631 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P11119 : Nat.Prime 11119 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P11239 : Nat.Prime 11239 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P11369 : Nat.Prime 11369 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12041 : Nat.Prime 12041 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12157 : Nat.Prime 12157 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12263 : Nat.Prime 12263 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12497 : Nat.Prime 12497 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12763 : Nat.Prime 12763 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12799 : Nat.Prime 12799 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12979 : Nat.Prime 12979 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13127 : Nat.Prime 13127 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13649 : Nat.Prime 13649 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13681 : Nat.Prime 13681 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14411 : Nat.Prime 14411 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14479 : Nat.Prime 14479 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14557 : Nat.Prime 14557 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14813 : Nat.Prime 14813 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15031 : Nat.Prime 15031 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15761 : Nat.Prime 15761 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P16061 : Nat.Prime 16061 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P16529 : Nat.Prime 16529 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P16547 : Nat.Prime 16547 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P16649 : Nat.Prime 16649 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P17519 : Nat.Prime 17519 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P18251 : Nat.Prime 18251 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P18503 : Nat.Prime 18503 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P20323 : Nat.Prime 20323 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P20899 : Nat.Prime 20899 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P20939 : Nat.Prime 20939 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21019 : Nat.Prime 21019 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21023 : Nat.Prime 21023 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21031 : Nat.Prime 21031 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21157 : Nat.Prime 21157 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21611 : Nat.Prime 21611 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21713 : Nat.Prime 21713 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21851 : Nat.Prime 21851 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21929 : Nat.Prime 21929 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P22571 : Nat.Prime 22571 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P22943 : Nat.Prime 22943 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23209 : Nat.Prime 23209 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23251 : Nat.Prime 23251 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23333 : Nat.Prime 23333 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23581 : Nat.Prime 23581 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23869 : Nat.Prime 23869 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23911 : Nat.Prime 23911 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P24527 : Nat.Prime 24527 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P24907 : Nat.Prime 24907 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P25229 : Nat.Prime 25229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P25301 : Nat.Prime 25301 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26111 : Nat.Prime 26111 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26783 : Nat.Prime 26783 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P29671 : Nat.Prime 29671 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P29761 : Nat.Prime 29761 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P30809 : Nat.Prime 30809 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P31181 : Nat.Prime 31181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P32233 : Nat.Prime 32233 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P33479 : Nat.Prime 33479 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P34981 : Nat.Prime 34981 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P35923 : Nat.Prime 35923 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P35969 : Nat.Prime 35969 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P36061 : Nat.Prime 36061 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P36067 : Nat.Prime 36067 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P36767 : Nat.Prime 36767 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P37993 : Nat.Prime 37993 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P40177 : Nat.Prime 40177 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P40609 : Nat.Prime 40609 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P40849 : Nat.Prime 40849 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P43067 : Nat.Prime 43067 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P44959 : Nat.Prime 44959 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P47431 : Nat.Prime 47431 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P47741 : Nat.Prime 47741 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P49877 : Nat.Prime 49877 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P49939 : Nat.Prime 49939 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P51059 : Nat.Prime 51059 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P52631 : Nat.Prime 52631 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P54443 : Nat.Prime 54443 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P55619 : Nat.Prime 55619 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P55721 : Nat.Prime 55721 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P55889 : Nat.Prime 55889 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P56377 : Nat.Prime 56377 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P57593 : Nat.Prime 57593 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P58151 : Nat.Prime 58151 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P59399 : Nat.Prime 59399 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P61381 : Nat.Prime 61381 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P63473 : Nat.Prime 63473 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P66973 : Nat.Prime 66973 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P68087 : Nat.Prime 68087 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P70619 : Nat.Prime 70619 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P72287 : Nat.Prime 72287 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P72907 : Nat.Prime 72907 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P73553 : Nat.Prime 73553 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P77383 : Nat.Prime 77383 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P78163 : Nat.Prime 78163 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P78341 : Nat.Prime 78341 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P80489 : Nat.Prime 80489 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P80833 : Nat.Prime 80833 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P84299 : Nat.Prime 84299 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P87281 : Nat.Prime 87281 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P88811 : Nat.Prime 88811 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P95101 : Nat.Prime 95101 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P97943 : Nat.Prime 97943 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P100517 : Nat.Prime 100517 :=
  lucas_cert 100517 2 [2, 2, 13, 1933] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P1933)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P105263 : Nat.Prime 105263 :=
  lucas_cert 105263 5 [2, 52631] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P52631)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P105673 : Nat.Prime 105673 :=
  lucas_cert 105673 5 [2, 2, 2, 3, 7, 17, 37] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P17 | exact P37)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P108421 : Nat.Prime 108421 :=
  lucas_cert 108421 17 [2, 2, 3, 5, 13, 139] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P139)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P111191 : Nat.Prime 111191 :=
  lucas_cert 111191 17 [2, 5, 11119] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P11119)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P111443 : Nat.Prime 111443 :=
  lucas_cert 111443 2 [2, 55721] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P55721)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P114419 : Nat.Prime 114419 :=
  lucas_cert 114419 2 [2, 19, 3011] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P19 | exact P3011)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P119237 : Nat.Prime 119237 :=
  lucas_cert 119237 2 [2, 2, 13, 2293] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P2293)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P122471 : Nat.Prime 122471 :=
  lucas_cert 122471 13 [2, 5, 37, 331] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P37 | exact P331)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P128939 : Nat.Prime 128939 :=
  lucas_cert 128939 2 [2, 23, 2803] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P23 | exact P2803)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P130279 : Nat.Prime 130279 :=
  lucas_cert 130279 3 [2, 3, 21713] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P21713)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P131743 : Nat.Prime 131743 :=
  lucas_cert 131743 3 [2, 3, 3, 13, 563] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P563)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P132851 : Nat.Prime 132851 :=
  lucas_cert 132851 2 [2, 5, 5, 2657] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P2657)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P133241 : Nat.Prime 133241 :=
  lucas_cert 133241 6 [2, 2, 2, 5, 3331] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P3331)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P137359 : Nat.Prime 137359 :=
  lucas_cert 137359 6 [2, 3, 3, 13, 587] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P587)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P137659 : Nat.Prime 137659 :=
  lucas_cert 137659 2 [2, 3, 22943] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P22943)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P146009 : Nat.Prime 146009 :=
  lucas_cert 146009 3 [2, 2, 2, 18251] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P18251)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P148783 : Nat.Prime 148783 :=
  lucas_cert 148783 3 [2, 3, 137, 181] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P137 | exact P181)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P149531 : Nat.Prime 149531 :=
  lucas_cert 149531 7 [2, 5, 19, 787] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P19 | exact P787)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P151241 : Nat.Prime 151241 :=
  lucas_cert 151241 7 [2, 2, 2, 5, 19, 199] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P19 | exact P199)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P153277 : Nat.Prime 153277 :=
  lucas_cert 153277 2 [2, 2, 3, 53, 241] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P53 | exact P241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P154211 : Nat.Prime 154211 :=
  lucas_cert 154211 2 [2, 5, 7, 2203] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P7 | exact P2203)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P160709 : Nat.Prime 160709 :=
  lucas_cert 160709 2 [2, 2, 40177] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P40177)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P175433 : Nat.Prime 175433 :=
  lucas_cert 175433 3 [2, 2, 2, 21929] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P21929)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P187907 : Nat.Prime 187907 :=
  lucas_cert 187907 2 [2, 47, 1999] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P47 | exact P1999)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P195887 : Nat.Prime 195887 :=
  lucas_cert 195887 5 [2, 97943] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P97943)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P208889 : Nat.Prime 208889 :=
  lucas_cert 208889 3 [2, 2, 2, 26111] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P26111)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P209717 : Nat.Prime 209717 :=
  lucas_cert 209717 2 [2, 2, 13, 37, 109] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P37 | exact P109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P210191 : Nat.Prime 210191 :=
  lucas_cert 210191 7 [2, 5, 21019] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P21019)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P219847 : Nat.Prime 219847 :=
  lucas_cert 219847 3 [2, 3, 11, 3331] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P3331)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P229181 : Nat.Prime 229181 :=
  lucas_cert 229181 2 [2, 2, 5, 7, 1637] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P7 | exact P1637)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P233323 : Nat.Prime 233323 :=
  lucas_cert 233323 2 [2, 3, 37, 1051] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P1051)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P238703 : Nat.Prime 238703 :=
  lucas_cert 238703 5 [2, 41, 41, 71] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P41 | exact P71)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P244943 : Nat.Prime 244943 :=
  lucas_cert 244943 5 [2, 122471] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P122471)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P248981 : Nat.Prime 248981 :=
  lucas_cert 248981 2 [2, 2, 5, 59, 211] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P59 | exact P211)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P257351 : Nat.Prime 257351 :=
  lucas_cert 257351 23 [2, 5, 5, 5147] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P5147)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P265703 : Nat.Prime 265703 :=
  lucas_cert 265703 5 [2, 132851] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P132851)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P266099 : Nat.Prime 266099 :=
  lucas_cert 266099 2 [2, 7, 83, 229] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P83 | exact P229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P266801 : Nat.Prime 266801 :=
  lucas_cert 266801 3 [2, 2, 2, 2, 5, 5, 23, 29] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P23 | exact P29)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P266897 : Nat.Prime 266897 :=
  lucas_cert 266897 3 [2, 2, 2, 2, 7, 2383] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P2383)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P267833 : Nat.Prime 267833 :=
  lucas_cert 267833 3 [2, 2, 2, 33479] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P33479)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P267893 : Nat.Prime 267893 :=
  lucas_cert 267893 2 [2, 2, 66973] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P66973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P280207 : Nat.Prime 280207 :=
  lucas_cert 280207 3 [2, 3, 3, 3, 5189] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5189)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P281923 : Nat.Prime 281923 :=
  lucas_cert 281923 13 [2, 3, 19, 2473] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P2473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P283859 : Nat.Prime 283859 :=
  lucas_cert 283859 2 [2, 71, 1999] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P71 | exact P1999)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P284243 : Nat.Prime 284243 :=
  lucas_cert 284243 2 [2, 7, 79, 257] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P79 | exact P257)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P285629 : Nat.Prime 285629 :=
  lucas_cert 285629 2 [2, 2, 7, 101, 101] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P101)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P294313 : Nat.Prime 294313 :=
  lucas_cert 294313 10 [2, 2, 2, 3, 12263] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P12263)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P299063 : Nat.Prime 299063 :=
  lucas_cert 299063 5 [2, 149531] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P149531)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P303643 : Nat.Prime 303643 :=
  lucas_cert 303643 2 [2, 3, 3, 3, 5623] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5623)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P304979 : Nat.Prime 304979 :=
  lucas_cert 304979 6 [2, 31, 4919] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P4919)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P309877 : Nat.Prime 309877 :=
  lucas_cert 309877 2 [2, 2, 3, 7, 7, 17, 31] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P17 | exact P31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P321397 : Nat.Prime 321397 :=
  lucas_cert 321397 2 [2, 2, 3, 26783] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P26783)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P321467 : Nat.Prime 321467 :=
  lucas_cert 321467 2 [2, 67, 2399] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P67 | exact P2399)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P323333 : Nat.Prime 323333 :=
  lucas_cert 323333 2 [2, 2, 80833] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P80833)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P326881 : Nat.Prime 326881 :=
  lucas_cert 326881 31 [2, 2, 2, 2, 2, 3, 3, 5, 227] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P227)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333667 : Nat.Prime 333667 :=
  lucas_cert 333667 2 [2, 3, 3, 3, 37, 167] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P167)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P369293 : Nat.Prime 369293 :=
  lucas_cert 369293 2 [2, 2, 7, 11, 11, 109] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P11 | exact P109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P370061 : Nat.Prime 370061 :=
  lucas_cert 370061 2 [2, 2, 5, 18503] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P18503)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P429643 : Nat.Prime 429643 :=
  lucas_cert 429643 3 [2, 3, 3, 23869] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P23869)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P433249 : Nat.Prime 433249 :=
  lucas_cert 433249 7 [2, 2, 2, 2, 2, 3, 4513] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P4513)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P433723 : Nat.Prime 433723 :=
  lucas_cert 433723 3 [2, 3, 72287] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P72287)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P440569 : Nat.Prime 440569 :=
  lucas_cert 440569 11 [2, 2, 2, 3, 3, 29, 211] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P211)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P450601 : Nat.Prime 450601 :=
  lucas_cert 450601 13 [2, 2, 2, 3, 5, 5, 751] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P751)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P489887 : Nat.Prime 489887 :=
  lucas_cert 489887 5 [2, 244943] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P244943)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P497963 : Nat.Prime 497963 :=
  lucas_cert 497963 2 [2, 248981] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P248981)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P504353 : Nat.Prime 504353 :=
  lucas_cert 504353 3 [2, 2, 2, 2, 2, 15761] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P15761)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P519643 : Nat.Prime 519643 :=
  lucas_cert 519643 2 [2, 3, 3, 3, 9623] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P9623)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P531877 : Nat.Prime 531877 :=
  lucas_cert 531877 5 [2, 2, 3, 127, 349] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P127 | exact P349)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P543359 : Nat.Prime 543359 :=
  lucas_cert 543359 11 [2, 263, 1033] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P263 | exact P1033)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P549257 : Nat.Prime 549257 :=
  lucas_cert 549257 3 [2, 2, 2, 71, 967] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P71 | exact P967)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P557309 : Nat.Prime 557309 :=
  lucas_cert 557309 2 [2, 2, 19, 7333] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P19 | exact P7333)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P577457 : Nat.Prime 577457 :=
  lucas_cert 577457 3 [2, 2, 2, 2, 11, 17, 193] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P17 | exact P193)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P595741 : Nat.Prime 595741 :=
  lucas_cert 595741 7 [2, 2, 3, 5, 9929] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P9929)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P609673 : Nat.Prime 609673 :=
  lucas_cert 609673 5 [2, 2, 2, 3, 7, 19, 191] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P19 | exact P191)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P614843 : Nat.Prime 614843 :=
  lucas_cert 614843 2 [2, 173, 1777] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P173 | exact P1777)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P710837 : Nat.Prime 710837 :=
  lucas_cert 710837 2 [2, 2, 7, 53, 479] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P53 | exact P479)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P715423 : Nat.Prime 715423 :=
  lucas_cert 715423 3 [2, 3, 119237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P119237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P755413 : Nat.Prime 755413 :=
  lucas_cert 755413 5 [2, 2, 3, 7, 17, 23, 23] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P17 | exact P23)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P818569 : Nat.Prime 818569 :=
  lucas_cert 818569 7 [2, 2, 2, 3, 3, 11369] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11369)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P819523 : Nat.Prime 819523 :=
  lucas_cert 819523 2 [2, 3, 3, 11, 4139] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P4139)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P839131 : Nat.Prime 839131 :=
  lucas_cert 839131 2 [2, 3, 5, 83, 337] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P83 | exact P337)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P875261 : Nat.Prime 875261 :=
  lucas_cert 875261 2 [2, 2, 5, 107, 409] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P107 | exact P409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P883667 : Nat.Prime 883667 :=
  lucas_cert 883667 2 [2, 7, 7, 71, 127] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P71 | exact P127)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P921887 : Nat.Prime 921887 :=
  lucas_cert 921887 7 [2, 7, 7, 23, 409] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P23 | exact P409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P936527 : Nat.Prime 936527 :=
  lucas_cert 936527 5 [2, 29, 67, 241] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P67 | exact P241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P959009 : Nat.Prime 959009 :=
  lucas_cert 959009 3 [2, 2, 2, 2, 2, 23, 1303] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P23 | exact P1303)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P979949 : Nat.Prime 979949 :=
  lucas_cert 979949 2 [2, 2, 17, 14411] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P14411)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1031911 : Nat.Prime 1031911 :=
  lucas_cert 1031911 3 [2, 3, 5, 11, 53, 59] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P53 | exact P59)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1061107 : Nat.Prime 1061107 :=
  lucas_cert 1061107 3 [2, 3, 17, 101, 103] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P101 | exact P103)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1092103 : Nat.Prime 1092103 :=
  lucas_cert 1092103 11 [2, 3, 11, 16547] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P16547)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1144477 : Nat.Prime 1144477 :=
  lucas_cert 1144477 2 [2, 2, 3, 3, 3, 10597] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P10597)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1151021 : Nat.Prime 1151021 :=
  lucas_cert 1151021 3 [2, 2, 5, 13, 19, 233] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P13 | exact P19 | exact P233)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1187981 : Nat.Prime 1187981 :=
  lucas_cert 1187981 3 [2, 2, 5, 59399] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P59399)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1239509 : Nat.Prime 1239509 :=
  lucas_cert 1239509 2 [2, 2, 309877] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P309877)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1258303 : Nat.Prime 1258303 :=
  lucas_cert 1258303 3 [2, 3, 209717] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P209717)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1423327 : Nat.Prime 1423327 :=
  lucas_cert 1423327 5 [2, 3, 151, 1571] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P151 | exact P1571)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1463257 : Nat.Prime 1463257 :=
  lucas_cert 1463257 5 [2, 2, 2, 3, 3, 20323] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P20323)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1577701 : Nat.Prime 1577701 :=
  lucas_cert 1577701 2 [2, 2, 3, 3, 5, 5, 1753] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P1753)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1587077 : Nat.Prime 1587077 :=
  lucas_cert 1587077 2 [2, 2, 31, 12799] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P12799)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1597679 : Nat.Prime 1597679 :=
  lucas_cert 1597679 13 [2, 31, 73, 353] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P73 | exact P353)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1718573 : Nat.Prime 1718573 :=
  lucas_cert 1718573 2 [2, 2, 429643] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P429643)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1805147 : Nat.Prime 1805147 :=
  lucas_cert 1805147 2 [2, 7, 128939] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P128939)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1904597 : Nat.Prime 1904597 :=
  lucas_cert 1904597 2 [2, 2, 197, 2417] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P197 | exact P2417)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1913641 : Nat.Prime 1913641 :=
  lucas_cert 1913641 29 [2, 2, 2, 3, 5, 37, 431] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P37 | exact P431)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2134409 : Nat.Prime 2134409 :=
  lucas_cert 2134409 3 [2, 2, 2, 266801] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P266801)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2153351 : Nat.Prime 2153351 :=
  lucas_cert 2153351 7 [2, 5, 5, 43067] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P43067)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2192887 : Nat.Prime 2192887 :=
  lucas_cert 2192887 3 [2, 3, 3, 3, 40609] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P40609)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2302043 : Nat.Prime 2302043 :=
  lucas_cert 2302043 2 [2, 1151021] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P1151021)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2375963 : Nat.Prime 2375963 :=
  lucas_cert 2375963 2 [2, 1187981] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P1187981)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2438693 : Nat.Prime 2438693 :=
  lucas_cert 2438693 2 [2, 2, 609673] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P609673)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2479019 : Nat.Prime 2479019 :=
  lucas_cert 2479019 2 [2, 1239509] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P1239509)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2663761 : Nat.Prime 2663761 :=
  lucas_cert 2663761 17 [2, 2, 2, 2, 3, 5, 11, 1009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P1009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2839399 : Nat.Prime 2839399 :=
  lucas_cert 2839399 6 [2, 3, 19, 24907] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P24907)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3137263 : Nat.Prime 3137263 :=
  lucas_cert 3137263 6 [2, 3, 31, 101, 167] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P101 | exact P167)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3215213 : Nat.Prime 3215213 :=
  lucas_cert 3215213 2 [2, 2, 7, 11, 11, 13, 73] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P11 | exact P13 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3233323 : Nat.Prime 3233323 :=
  lucas_cert 3233323 2 [2, 3, 3, 263, 683] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P263 | exact P683)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3262153 : Nat.Prime 3262153 :=
  lucas_cert 3262153 5 [2, 2, 2, 3, 29, 43, 109] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P43 | exact P109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333233 : Nat.Prime 3333233 :=
  lucas_cert 3333233 5 [2, 2, 2, 2, 7, 29761] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P29761)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3432571 : Nat.Prime 3432571 :=
  lucas_cert 3432571 2 [2, 3, 5, 114419] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P114419)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3461923 : Nat.Prime 3461923 :=
  lucas_cert 3461923 2 [2, 3, 3, 89, 2161] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P89 | exact P2161)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3941083 : Nat.Prime 3941083 :=
  lucas_cert 3941083 5 [2, 3, 3, 3, 59, 1237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P59 | exact P1237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3982057 : Nat.Prime 3982057 :=
  lucas_cert 3982057 5 [2, 2, 2, 3, 13, 12763] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P12763)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4311101 : Nat.Prime 4311101 :=
  lucas_cert 4311101 2 [2, 2, 5, 5, 19, 2269] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P19 | exact P2269)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4405691 : Nat.Prime 4405691 :=
  lucas_cert 4405691 6 [2, 5, 440569] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P440569)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5357441 : Nat.Prime 5357441 :=
  lucas_cert 5357441 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 761] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P11 | exact P761)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6282337 : Nat.Prime 6282337 :=
  lucas_cert 6282337 5 [2, 2, 2, 2, 2, 3, 31, 2111] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P2111)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6494489 : Nat.Prime 6494489 :=
  lucas_cert 6494489 3 [2, 2, 2, 7, 11, 13, 811] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P11 | exact P13 | exact P811)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7063513 : Nat.Prime 7063513 :=
  lucas_cert 7063513 5 [2, 2, 2, 3, 294313] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P294313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7560989 : Nat.Prime 7560989 :=
  lucas_cert 7560989 2 [2, 2, 17, 111191] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P111191)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7645237 : Nat.Prime 7645237 :=
  lucas_cert 7645237 2 [2, 2, 3, 37, 67, 257] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P67 | exact P257)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7670153 : Nat.Prime 7670153 :=
  lucas_cert 7670153 3 [2, 2, 2, 7, 29, 4723] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P29 | exact P4723)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8310947 : Nat.Prime 8310947 :=
  lucas_cert 8310947 5 [2, 7, 41, 14479] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P41 | exact P14479)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8578711 : Nat.Prime 8578711 :=
  lucas_cert 8578711 6 [2, 3, 3, 3, 3, 5, 7, 17, 89] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P17 | exact P89)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8585077 : Nat.Prime 8585077 :=
  lucas_cert 8585077 2 [2, 2, 3, 715423] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P715423)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9710629 : Nat.Prime 9710629 :=
  lucas_cert 9710629 2 [2, 2, 3, 149, 5431] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P149 | exact P5431)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10087061 : Nat.Prime 10087061 :=
  lucas_cert 10087061 2 [2, 2, 5, 504353] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P504353)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10985141 : Nat.Prime 10985141 :=
  lucas_cert 10985141 10 [2, 2, 5, 549257] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P549257)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11180789 : Nat.Prime 11180789 :=
  lucas_cert 11180789 2 [2, 2, 977, 2861] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P977 | exact P2861)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11770697 : Nat.Prime 11770697 :=
  lucas_cert 11770697 3 [2, 2, 2, 7, 210191] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P210191)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P12254353 : Nat.Prime 12254353 :=
  lucas_cert 12254353 10 [2, 2, 2, 2, 3, 11, 23209] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P23209)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P12489797 : Nat.Prime 12489797 :=
  lucas_cert 12489797 2 [2, 2, 11, 283859] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P283859)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P12906419 : Nat.Prime 12906419 :=
  lucas_cert 12906419 2 [2, 7, 921887] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P921887)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P14150531 : Nat.Prime 14150531 :=
  lucas_cert 14150531 2 [2, 5, 149, 9497] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P149 | exact P9497)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P14852021 : Nat.Prime 14852021 :=
  lucas_cert 14852021 2 [2, 2, 5, 23, 83, 389] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P23 | exact P83 | exact P389)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15128369 : Nat.Prime 15128369 :=
  lucas_cert 15128369 3 [2, 2, 2, 2, 17, 55619] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P55619)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P16775687 : Nat.Prime 16775687 :=
  lucas_cert 16775687 5 [2, 1361, 6163] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1361 | exact P6163)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18053767 : Nat.Prime 18053767 :=
  lucas_cert 18053767 3 [2, 3, 3, 3, 3, 111443] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P111443)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18959099 : Nat.Prime 18959099 :=
  lucas_cert 18959099 2 [2, 29, 326881] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P326881)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P19572919 : Nat.Prime 19572919 :=
  lucas_cert 19572919 3 [2, 3, 3262153] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P3262153)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P25711969 : Nat.Prime 25711969 :=
  lucas_cert 25711969 11 [2, 2, 2, 2, 2, 3, 267833] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P267833)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P26664359 : Nat.Prime 26664359 :=
  lucas_cert 26664359 13 [2, 7, 1904597] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P1904597)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P28128937 : Nat.Prime 28128937 :=
  lucas_cert 28128937 10 [2, 2, 2, 3, 11, 47, 2267] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P47 | exact P2267)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P29198251 : Nat.Prime 29198251 :=
  lucas_cert 29198251 2 [2, 3, 3, 5, 5, 5, 19, 683] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P683)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P32073497 : Nat.Prime 32073497 :=
  lucas_cert 32073497 3 [2, 2, 2, 7, 13, 13, 3389] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P13 | exact P3389)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P32333333 : Nat.Prime 32333333 :=
  lucas_cert 32333333 2 [2, 2, 101, 163, 491] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P101 | exact P163 | exact P491)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33823261 : Nat.Prime 33823261 :=
  lucas_cert 33823261 2 [2, 2, 3, 3, 5, 187907] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P187907)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33924173 : Nat.Prime 33924173 :=
  lucas_cert 33924173 2 [2, 2, 23, 491, 751] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P23 | exact P491 | exact P751)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P34457911 : Nat.Prime 34457911 :=
  lucas_cert 34457911 3 [2, 3, 5, 23, 49939] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P23 | exact P49939)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P36151897 : Nat.Prime 36151897 :=
  lucas_cert 36151897 5 [2, 2, 2, 3, 11, 11, 59, 211] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P59 | exact P211)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P36789223 : Nat.Prime 36789223 :=
  lucas_cert 36789223 3 [2, 3, 61, 100517] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P61 | exact P100517)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P46399513 : Nat.Prime 46399513 :=
  lucas_cert 46399513 5 [2, 2, 2, 3, 263, 7351] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P263 | exact P7351)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P46999009 : Nat.Prime 46999009 :=
  lucas_cert 46999009 11 [2, 2, 2, 2, 2, 3, 3, 3, 7, 19, 409] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P19 | exact P409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P48356657 : Nat.Prime 48356657 :=
  lucas_cert 48356657 3 [2, 2, 2, 2, 251, 12041] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P251 | exact P12041)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P52505329 : Nat.Prime 52505329 :=
  lucas_cert 52505329 11 [2, 2, 2, 2, 3, 107, 10223] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P107 | exact P10223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P54204679 : Nat.Prime 54204679 :=
  lucas_cert 54204679 14 [2, 3, 3, 11, 31, 8831] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P31 | exact P8831)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P56836069 : Nat.Prime 56836069 :=
  lucas_cert 56836069 2 [2, 2, 3, 19, 71, 3511] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P71 | exact P3511)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P59030189 : Nat.Prime 59030189 :=
  lucas_cert 59030189 2 [2, 2, 7, 17, 19, 61, 107] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P17 | exact P19 | exact P61 | exact P107)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P72702599 : Nat.Prime 72702599 :=
  lucas_cert 72702599 7 [2, 73, 497963] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P73 | exact P497963)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P72747083 : Nat.Prime 72747083 :=
  lucas_cert 72747083 2 [2, 1483, 24527] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1483 | exact P24527)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P81674737 : Nat.Prime 81674737 :=
  lucas_cert 81674737 5 [2, 2, 2, 2, 3, 11, 13, 73, 163] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P13 | exact P73 | exact P163)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P82696067 : Nat.Prime 82696067 :=
  lucas_cert 82696067 2 [2, 829, 49877] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P829 | exact P49877)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P87716501 : Nat.Prime 87716501 :=
  lucas_cert 87716501 2 [2, 2, 5, 5, 5, 175433] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P175433)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P91047083 : Nat.Prime 91047083 :=
  lucas_cert 91047083 6 [2, 7, 43, 151241] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P43 | exact P151241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P93795601 : Nat.Prime 93795601 :=
  lucas_cert 93795601 17 [2, 2, 2, 2, 3, 5, 5, 78163] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P78163)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P99990001 : Nat.Prime 99990001 :=
  lucas_cert 99990001 13 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 101] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P101)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P105504787 : Nat.Prime 105504787 :=
  lucas_cert 105504787 2 [2, 3, 3, 83, 70619] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P83 | exact P70619)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P115392241 : Nat.Prime 115392241 :=
  lucas_cert 115392241 7 [2, 2, 2, 2, 3, 3, 5, 139, 1153] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P139 | exact P1153)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P123950951 : Nat.Prime 123950951 :=
  lucas_cert 123950951 13 [2, 5, 5, 2479019] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P2479019)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P131428867 : Nat.Prime 131428867 :=
  lucas_cert 131428867 2 [2, 3, 1949, 11239] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P1949 | exact P11239)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P132884581 : Nat.Prime 132884581 :=
  lucas_cert 132884581 6 [2, 2, 3, 5, 17, 130279] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P17 | exact P130279)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P134294659 : Nat.Prime 134294659 :=
  lucas_cert 134294659 2 [2, 3, 1511, 14813] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P1511 | exact P14813)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P146741071 : Nat.Prime 146741071 :=
  lucas_cert 146741071 3 [2, 3, 5, 7, 233, 2999] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P233 | exact P2999)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P149392357 : Nat.Prime 149392357 :=
  lucas_cert 149392357 2 [2, 2, 3, 41, 303643] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P41 | exact P303643)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P158805371 : Nat.Prime 158805371 :=
  lucas_cert 158805371 2 [2, 5, 89, 109, 1637] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P89 | exact P109 | exact P1637)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P175433003 : Nat.Prime 175433003 :=
  lucas_cert 175433003 2 [2, 87716501] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P87716501)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P215353777 : Nat.Prime 215353777 :=
  lucas_cert 215353777 13 [2, 2, 2, 2, 3, 11, 31, 59, 223] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P31 | exact P59 | exact P223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P224192473 : Nat.Prime 224192473 :=
  lucas_cert 224192473 10 [2, 2, 2, 3, 7, 37, 36067] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P37 | exact P36067)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P232232233 : Nat.Prime 232232233 :=
  lucas_cert 232232233 5 [2, 2, 2, 3, 29, 333667] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P333667)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P241941001 : Nat.Prime 241941001 :=
  lucas_cert 241941001 17 [2, 2, 2, 3, 5, 5, 5, 7, 41, 281] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P41 | exact P281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P249342341 : Nat.Prime 249342341 :=
  lucas_cert 249342341 2 [2, 2, 5, 13, 959009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P13 | exact P959009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P274012649 : Nat.Prime 274012649 :=
  lucas_cert 274012649 6 [2, 2, 2, 7, 13, 29, 12979] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P13 | exact P29 | exact P12979)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P291853633 : Nat.Prime 291853633 :=
  lucas_cert 291853633 5 [2, 2, 2, 2, 2, 2, 3, 7, 37, 5869] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P37 | exact P5869)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P317610743 : Nat.Prime 317610743 :=
  lucas_cert 317610743 5 [2, 158805371] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P158805371)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333233323 : Nat.Prime 333233323 :=
  lucas_cert 333233323 2 [2, 3, 31, 37, 41, 1181] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P37 | exact P41 | exact P1181)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333233333 : Nat.Prime 333233333 :=
  lucas_cert 333233333 2 [2, 2, 3583, 23251] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3583 | exact P23251)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P350866007 : Nat.Prime 350866007 :=
  lucas_cert 350866007 5 [2, 175433003] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P175433003)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P354697471 : Nat.Prime 354697471 :=
  lucas_cert 354697471 3 [2, 3, 3, 5, 3941083] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P3941083)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P389379097 : Nat.Prime 389379097 :=
  lucas_cert 389379097 11 [2, 2, 2, 3, 3, 3, 31, 58151] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P58151)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P389669341 : Nat.Prime 389669341 :=
  lucas_cert 389669341 7 [2, 2, 3, 5, 6494489] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P6494489)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P419334787 : Nat.Prime 419334787 :=
  lucas_cert 419334787 2 [2, 3, 3, 3, 13, 563, 1061] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P563 | exact P1061)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P437201377 : Nat.Prime 437201377 :=
  lucas_cert 437201377 5 [2, 2, 2, 2, 2, 3, 17, 267893] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P267893)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P513706987 : Nat.Prime 513706987 :=
  lucas_cert 513706987 2 [2, 3, 3, 13, 17, 29, 61, 73] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P17 | exact P29 | exact P61 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P569344619 : Nat.Prime 569344619 :=
  lucas_cert 569344619 2 [2, 463, 614843] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P463 | exact P614843)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P614934917 : Nat.Prime 614934917 :=
  lucas_cert 614934917 2 [2, 2, 43, 1093, 3271] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P43 | exact P1093 | exact P3271)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P621480257 : Nat.Prime 621480257 :=
  lucas_cert 621480257 3 [2, 2, 2, 2, 2, 2, 9710629] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P9710629)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P637226357 : Nat.Prime 637226357 :=
  lucas_cert 637226357 2 [2, 2, 13, 12254353] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P12254353)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P692415949 : Nat.Prime 692415949 :=
  lucas_cert 692415949 2 [2, 2, 3, 7, 29, 284243] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P29 | exact P284243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P737857849 : Nat.Prime 737857849 :=
  lucas_cert 737857849 19 [2, 2, 2, 3, 7, 13, 23, 37, 397] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P23 | exact P37 | exact P397)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P766846741 : Nat.Prime 766846741 :=
  lucas_cert 766846741 6 [2, 2, 3, 5, 11, 179, 6491] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P179 | exact P6491)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P879909377 : Nat.Prime 879909377 :=
  lucas_cert 879909377 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 1718573] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1718573)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P896451781 : Nat.Prime 896451781 :=
  lucas_cert 896451781 6 [2, 2, 3, 5, 7, 2134409] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P2134409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P939868073 : Nat.Prime 939868073 :=
  lucas_cert 939868073 3 [2, 2, 2, 11, 13, 127, 6469] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P13 | exact P127 | exact P6469)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1058313049 : Nat.Prime 1058313049 :=
  lucas_cert 1058313049 7 [2, 2, 2, 3, 13, 919, 3691] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P919 | exact P3691)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1234098743 : Nat.Prime 1234098743 :=
  lucas_cert 1234098743 5 [2, 89, 193, 35923] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P89 | exact P193 | exact P35923)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1298990491 : Nat.Prime 1298990491 :=
  lucas_cert 1298990491 7 [2, 3, 5, 7, 7, 883667] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P883667)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1339214887 : Nat.Prime 1339214887 :=
  lucas_cert 1339214887 3 [2, 3, 3, 19, 269, 14557] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P269 | exact P14557)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1640944181 : Nat.Prime 1640944181 :=
  lucas_cert 1640944181 2 [2, 2, 5, 151, 543359] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P151 | exact P543359)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1813176413 : Nat.Prime 1813176413 :=
  lucas_cert 1813176413 2 [2, 2, 17, 26664359] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P26664359)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2044246063 : Nat.Prime 2044246063 :=
  lucas_cert 2044246063 6 [2, 3, 19, 1193, 15031] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P1193 | exact P15031)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2614986887 : Nat.Prime 2614986887 :=
  lucas_cert 2614986887 5 [2, 17, 23, 383, 8731] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P23 | exact P383 | exact P8731)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2679528403 : Nat.Prime 2679528403 :=
  lucas_cert 2679528403 2 [2, 3, 3, 43, 3461923] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P43 | exact P3461923)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2897672929 : Nat.Prime 2897672929 :=
  lucas_cert 2897672929 11 [2, 2, 2, 2, 2, 3, 1193, 25301] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P1193 | exact P25301)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3319214567 : Nat.Prime 3319214567 :=
  lucas_cert 3319214567 5 [2, 59, 28128937] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P59 | exact P28128937)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3332323333 : Nat.Prime 3332323333 :=
  lucas_cert 3332323333 2 [2, 2, 3, 3, 13, 79, 193, 467] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P79 | exact P193 | exact P467)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333323333 : Nat.Prime 3333323333 :=
  lucas_cert 3333323333 2 [2, 2, 109, 7645237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P109 | exact P7645237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3920004887 : Nat.Prime 3920004887 :=
  lucas_cert 3920004887 5 [2, 7, 37, 139, 54443] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P37 | exact P139 | exact P54443)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4046709449 : Nat.Prime 4046709449 :=
  lucas_cert 4046709449 3 [2, 2, 2, 73, 307, 22571] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P73 | exact P307 | exact P22571)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4182985997 : Nat.Prime 4182985997 :=
  lucas_cert 4182985997 2 [2, 2, 7, 149392357] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P149392357)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4473882607 : Nat.Prime 4473882607 :=
  lucas_cert 4473882607 3 [2, 3, 29, 25711969] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P25711969)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4961247701 : Nat.Prime 4961247701 :=
  lucas_cert 4961247701 2 [2, 2, 5, 5, 17, 19, 269, 571] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P17 | exact P19 | exact P269 | exact P571)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7060071923 : Nat.Prime 7060071923 :=
  lucas_cert 7060071923 5 [2, 73, 48356657] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P73 | exact P48356657)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8517481243 : Nat.Prime 8517481243 :=
  lucas_cert 8517481243 13 [2, 3, 317, 479, 9349] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P317 | exact P479 | exact P9349)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9912129793 : Nat.Prime 9912129793 :=
  lucas_cert 9912129793 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 12906419] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P12906419)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11690080231 : Nat.Prime 11690080231 :=
  lucas_cert 11690080231 6 [2, 3, 5, 389669341] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P389669341)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P12889232621 : Nat.Prime 12889232621 :=
  lucas_cert 12889232621 3 [2, 2, 5, 11, 2711, 21611] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P11 | exact P2711 | exact P21611)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P19598022749 : Nat.Prime 19598022749 :=
  lucas_cert 19598022749 2 [2, 2, 83, 59030189] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P83 | exact P59030189)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P21807185563 : Nat.Prime 21807185563 :=
  lucas_cert 21807185563 3 [2, 3, 3, 97, 12489797] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P97 | exact P12489797)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P22677739813 : Nat.Prime 22677739813 :=
  lucas_cert 22677739813 2 [2, 2, 3, 3, 7, 13, 29, 238703] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P29 | exact P238703)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23041429633 : Nat.Prime 23041429633 :=
  lucas_cert 23041429633 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 163, 9439] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P163 | exact P9439)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23333233333 : Nat.Prime 23333233333 :=
  lucas_cert 23333233333 2 [2, 2, 3, 41, 139, 271, 1259] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P41 | exact P139 | exact P271 | exact P1259)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23333333333 : Nat.Prime 23333333333 :=
  lucas_cert 23333333333 2 [2, 2, 31, 617, 304979] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P617 | exact P304979)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P24316843361 : Nat.Prime 24316843361 :=
  lucas_cert 24316843361 3 [2, 2, 2, 2, 2, 5, 29, 827, 6337] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P29 | exact P827 | exact P6337)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P24960789757 : Nat.Prime 24960789757 :=
  lucas_cert 24960789757 2 [2, 2, 3, 3, 7, 79, 557, 2251] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P79 | exact P557 | exact P2251)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P25063066759 : Nat.Prime 25063066759 :=
  lucas_cert 25063066759 3 [2, 3, 1049, 3982057] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P1049 | exact P3982057)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P34596205967 : Nat.Prime 34596205967 :=
  lucas_cert 34596205967 5 [2, 7, 8263, 299063] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P8263 | exact P299063)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P42041965921 : Nat.Prime 42041965921 :=
  lucas_cert 42041965921 13 [2, 2, 2, 2, 2, 3, 5, 53, 53, 31181] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P53 | exact P31181)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P57714812237 : Nat.Prime 57714812237 :=
  lucas_cert 57714812237 2 [2, 2, 67, 215353777] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P67 | exact P215353777)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P70140481387 : Nat.Prime 70140481387 :=
  lucas_cert 70140481387 2 [2, 3, 11690080231] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11690080231)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P72840770083 : Nat.Prime 72840770083 :=
  lucas_cert 72840770083 2 [2, 3, 3, 4046709449] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P4046709449)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P73154723189 : Nat.Prime 73154723189 :=
  lucas_cert 73154723189 2 [2, 2, 53, 97, 271, 13127] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P53 | exact P97 | exact P271 | exact P13127)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P77335395727 : Nat.Prime 77335395727 :=
  lucas_cert 77335395727 6 [2, 3, 12889232621] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P12889232621)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P85910395189 : Nat.Prime 85910395189 :=
  lucas_cert 85910395189 6 [2, 2, 3, 4481, 1597679] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P4481 | exact P1597679)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P89085720149 : Nat.Prime 89085720149 :=
  lucas_cert 89085720149 2 [2, 2, 31, 229, 3137263] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P229 | exact P3137263)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P101685412373 : Nat.Prime 101685412373 :=
  lucas_cert 101685412373 2 [2, 2, 691, 36789223] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P691 | exact P36789223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P131803351997 : Nat.Prime 131803351997 :=
  lucas_cert 131803351997 2 [2, 2, 107, 211, 211, 6917] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P107 | exact P211 | exact P6917)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P135991975237 : Nat.Prime 135991975237 :=
  lucas_cert 135991975237 5 [2, 2, 3, 13, 13, 509, 131743] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P509 | exact P131743)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P138349358473 : Nat.Prime 138349358473 :=
  lucas_cert 138349358473 11 [2, 2, 2, 3, 13, 587, 755413] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P587 | exact P755413)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P144007173227 : Nat.Prime 144007173227 :=
  lucas_cert 144007173227 2 [2, 7, 29, 354697471] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P29 | exact P354697471)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P146093429459 : Nat.Prime 146093429459 :=
  lucas_cert 146093429459 2 [2, 9661, 7560989] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P9661 | exact P7560989)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P146309446379 : Nat.Prime 146309446379 :=
  lucas_cert 146309446379 2 [2, 73154723189] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P73154723189)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P150665965201 : Nat.Prime 150665965201 :=
  lucas_cert 150665965201 7 [2, 2, 2, 2, 3, 3, 5, 5, 569, 73553] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P569 | exact P73553)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P156784181993 : Nat.Prime 156784181993 :=
  lucas_cert 156784181993 3 [2, 2, 2, 19598022749] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P19598022749)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P183561869999 : Nat.Prime 183561869999 :=
  lucas_cert 183561869999 7 [2, 13, 7060071923] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P7060071923)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P211508159879 : Nat.Prime 211508159879 :=
  lucas_cert 211508159879 7 [2, 30809, 3432571] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P30809 | exact P3432571)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P221207522387 : Nat.Prime 221207522387 :=
  lucas_cert 221207522387 2 [2, 61, 1813176413] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P61 | exact P1813176413)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P250315504133 : Nat.Prime 250315504133 :=
  lucas_cert 250315504133 2 [2, 2, 29, 193, 11180789] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P193 | exact P11180789)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333332333333 : Nat.Prime 333332333333 :=
  lucas_cert 333332333333 2 [2, 2, 101, 167, 499, 9901] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P101 | exact P167 | exact P499 | exact P9901)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333233323 : Nat.Prime 333333233323 :=
  lucas_cert 333333233323 2 [2, 3, 37, 109, 2749, 5011] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P109 | exact P2749 | exact P5011)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P350743288283 : Nat.Prime 350743288283 :=
  lucas_cert 350743288283 2 [2, 31, 4943, 1144477] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P4943 | exact P1144477)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P426399839473 : Nat.Prime 426399839473 :=
  lucas_cert 426399839473 5 [2, 2, 2, 2, 3, 12497, 710837] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P12497 | exact P710837)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P772290703813 : Nat.Prime 772290703813 :=
  lucas_cert 772290703813 5 [2, 2, 3, 19, 101, 821, 40849] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19 | exact P101 | exact P821 | exact P40849)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P939793166479 : Nat.Prime 939793166479 :=
  lucas_cert 939793166479 3 [2, 3, 3, 3, 2269, 7670153] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P2269 | exact P7670153)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1039300396063 : Nat.Prime 1039300396063 :=
  lucas_cert 1039300396063 5 [2, 3, 137659, 1258303] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P137659 | exact P1258303)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2104459729699 : Nat.Prime 2104459729699 :=
  lucas_cert 2104459729699 2 [2, 3, 350743288283] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P350743288283)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3200850843299 : Nat.Prime 3200850843299 :=
  lucas_cert 3200850843299 2 [2, 73, 251, 1423, 61381] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P73 | exact P251 | exact P1423 | exact P61381)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3233333333323 : Nat.Prime 3233333333323 :=
  lucas_cert 3233333333323 2 [2, 3, 3, 20939, 8578711] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P20939 | exact P8578711)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3272489882443 : Nat.Prime 3272489882443 :=
  lucas_cert 3272489882443 5 [2, 3, 3, 11, 61, 331, 818569] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P61 | exact P331 | exact P818569)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6118624686973 : Nat.Prime 6118624686973 :=
  lucas_cert 6118624686973 5 [2, 2, 3, 7, 72840770083] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P72840770083)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6944444442361 : Nat.Prime 6944444442361 :=
  lucas_cert 6944444442361 11 [2, 2, 2, 3, 3, 5, 263, 1301, 56377] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P263 | exact P1301 | exact P56377)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15886773813973 : Nat.Prime 15886773813973 :=
  lucas_cert 15886773813973 2 [2, 2, 3, 839131, 1577701] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P839131 | exact P1577701)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P19436111111111 : Nat.Prime 19436111111111 :=
  lucas_cert 19436111111111 7 [2, 5, 139, 173, 1693, 47741] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P139 | exact P173 | exact P1693 | exact P47741)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P21448271148383 : Nat.Prime 21448271148383 :=
  lucas_cert 21448271148383 7 [2, 13, 97, 601, 14150531] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P97 | exact P601 | exact P14150531)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23233333333333 : Nat.Prime 23233333333333 :=
  lucas_cert 23233333333333 2 [2, 2, 3, 113, 29671, 577457] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P113 | exact P29671 | exact P577457)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33233322332333 : Nat.Prime 33233322332333 :=
  lucas_cert 33233322332333 2 [2, 2, 153277, 54204679] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P153277 | exact P54204679)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333233333333 : Nat.Prime 33333233333333 :=
  lucas_cert 33333233333333 2 [2, 2, 97, 85910395189] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P97 | exact P85910395189)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P34119090786047 : Nat.Prime 34119090786047 :=
  lucas_cert 34119090786047 5 [2, 7, 2593, 939868073] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P2593 | exact P939868073)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P44256654917021 : Nat.Prime 44256654917021 :=
  lucas_cert 44256654917021 11 [2, 2, 5, 7, 13, 24316843361] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P7 | exact P13 | exact P24316843361)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P44811911806187 : Nat.Prime 44811911806187 :=
  lucas_cert 44811911806187 2 [2, 7, 3200850843299] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P3200850843299)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P45207138141383 : Nat.Prime 45207138141383 :=
  lucas_cert 45207138141383 5 [2, 7, 577, 21031, 266099] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P577 | exact P21031 | exact P266099)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P59439859411243 : Nat.Prime 59439859411243 :=
  lucas_cert 59439859411243 2 [2, 3, 97, 35969, 2839399] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P97 | exact P35969 | exact P2839399)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P83333333308333 : Nat.Prime 83333333308333 :=
  lucas_cert 83333333308333 2 [2, 2, 3, 6944444442361] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P6944444442361)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P112733674281983 : Nat.Prime 112733674281983 :=
  lucas_cert 112733674281983 5 [2, 13, 173, 25063066759] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P173 | exact P25063066759)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P148224395040467 : Nat.Prime 148224395040467 :=
  lucas_cert 148224395040467 2 [2, 2309, 57593, 557309] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P2309 | exact P57593 | exact P557309)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P148923325379369 : Nat.Prime 148923325379369 :=
  lucas_cert 148923325379369 3 [2, 2, 2, 25229, 737857849] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P25229 | exact P737857849)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P157036002809359 : Nat.Prime 157036002809359 :=
  lucas_cert 157036002809359 3 [2, 3, 97, 5741, 46999009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P97 | exact P5741 | exact P46999009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P179053005628769 : Nat.Prime 179053005628769 :=
  lucas_cert 179053005628769 3 [2, 2, 2, 2, 2, 1931, 2897672929] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1931 | exact P2897672929)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P233233333333333 : Nat.Prime 233233333333333 :=
  lucas_cert 233233333333333 5 [2, 2, 3, 19436111111111] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P19436111111111)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P265220700152207 : Nat.Prime 265220700152207 :=
  lucas_cert 265220700152207 5 [2, 311, 426399839473] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P311 | exact P426399839473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333233333 : Nat.Prime 333333333233333 :=
  lucas_cert 333333333233333 2 [2, 2, 83333333308333] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P83333333308333)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P393279428406077 : Nat.Prime 393279428406077 :=
  lucas_cert 393279428406077 2 [2, 2, 41, 419, 521, 10985141] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P41 | exact P419 | exact P521 | exact P10985141)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P495168737658761 : Nat.Prime 495168737658761 :=
  lucas_cert 495168737658761 3 [2, 2, 2, 5, 11, 41, 53, 3547, 146009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P11 | exact P41 | exact P53 | exact P3547 | exact P146009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P645342564537037 : Nat.Prime 645342564537037 :=
  lucas_cert 645342564537037 2 [2, 2, 3, 3, 17, 269, 3920004887] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P269 | exact P3920004887)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P701459032687991 : Nat.Prime 701459032687991 :=
  lucas_cert 701459032687991 7 [2, 5, 17, 397, 883, 11770697] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P17 | exact P397 | exact P883 | exact P11770697)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P796619788506379 : Nat.Prime 796619788506379 :=
  lucas_cert 796619788506379 2 [2, 3, 3, 44256654917021] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P44256654917021)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1868759129329987 : Nat.Prime 1868759129329987 :=
  lucas_cert 1868759129329987 2 [2, 3, 6803, 105673, 433249] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P6803 | exact P105673 | exact P433249)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2398743299084513 : Nat.Prime 2398743299084513 :=
  lucas_cert 2398743299084513 3 [2, 2, 2, 2, 2, 29, 97, 95101, 280207] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P97 | exact P95101 | exact P280207)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2625863255134891 : Nat.Prime 2625863255134891 :=
  lucas_cert 2625863255134891 2 [2, 3, 5, 137359, 637226357] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P137359 | exact P637226357)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3323333333333333 : Nat.Prime 3323333333333333 :=
  lucas_cert 3323333333333333 2 [2, 2, 11, 11, 47, 146093429459] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P47 | exact P146093429459)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5097044109858901 : Nat.Prime 5097044109858901 :=
  lucas_cert 5097044109858901 2 [2, 2, 3, 5, 5, 83, 208889, 979949] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P83 | exact P208889 | exact P979949)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5279002454416099 : Nat.Prime 5279002454416099 :=
  lucas_cert 5279002454416099 3 [2, 3, 31, 89, 8821, 36151897] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P89 | exact P8821 | exact P36151897)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9922456808995337 : Nat.Prime 9922456808995337 :=
  lucas_cert 9922456808995337 3 [2, 2, 2, 223, 653, 8517481243] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P223 | exact P653 | exact P8517481243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10611743361977249 : Nat.Prime 10611743361977249 :=
  lucas_cert 10611743361977249 3 [2, 2, 2, 2, 2, 107, 23581, 131428867] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P107 | exact P23581 | exact P131428867)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18814617615403949 : Nat.Prime 18814617615403949 :=
  lucas_cert 18814617615403949 2 [2, 2, 13, 41, 383, 23041429633] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P41 | exact P383 | exact P23041429633)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23232332323333333 : Nat.Prime 23232332323333333 :=
  lucas_cert 23232332323333333 2 [2, 2, 3, 3, 645342564537037] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P645342564537037)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33233333333333333 : Nat.Prime 33233333333333333 :=
  lucas_cert 33233333333333333 2 [2, 2, 23, 23, 71, 221207522387] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P23 | exact P71 | exact P221207522387)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333332332333333 : Nat.Prime 33333332332333333 :=
  lucas_cert 33333332332333333 2 [2, 2, 3, 13, 47, 1031911, 4405691] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P47 | exact P1031911 | exact P4405691)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P36485697606538237 : Nat.Prime 36485697606538237 :=
  lucas_cert 36485697606538237 2 [2, 2, 3, 7, 79, 571, 88811, 108421] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P79 | exact P571 | exact P88811 | exact P108421)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P36885428300022103 : Nat.Prime 36885428300022103 :=
  lucas_cert 36885428300022103 3 [2, 3, 3, 489887, 4182985997] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P489887 | exact P4182985997)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P41313363470800621 : Nat.Prime 41313363470800621 :=
  lucas_cert 41313363470800621 2 [2, 2, 3, 5, 13681, 47431, 1061107] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13681 | exact P47431 | exact P1061107)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P50970441098589011 : Nat.Prime 50970441098589011 :=
  lucas_cert 50970441098589011 2 [2, 5, 5097044109858901] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P5097044109858901)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P52790024544160991 : Nat.Prime 52790024544160991 :=
  lucas_cert 52790024544160991 19 [2, 5, 5279002454416099] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P5279002454416099)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P184107673944307171 : Nat.Prime 184107673944307171 :=
  lucas_cert 184107673944307171 2 [2, 3, 3, 5, 41, 4751, 36767, 285629] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P41 | exact P4751 | exact P36767 | exact P285629)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P232333333333333333 : Nat.Prime 232333333333333333 :=
  lucas_cert 232333333333333333 2 [2, 2, 3, 73, 265220700152207] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P73 | exact P265220700152207)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P277537838338245323 : Nat.Prime 277537838338245323 :=
  lucas_cert 277537838338245323 2 [2, 149, 991, 939793166479] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P149 | exact P991 | exact P939793166479)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P319327963403268977 : Nat.Prime 319327963403268977 :=
  lucas_cert 319327963403268977 3 [2, 2, 2, 2, 13, 13, 29, 37, 17519, 6282337] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P29 | exact P37 | exact P17519 | exact P6282337)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333323333333333 : Nat.Prime 333333323333333333 :=
  lucas_cert 333333323333333333 2 [2, 2, 293, 2797, 101685412373] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P293 | exact P2797 | exact P101685412373)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P366830310045446783 : Nat.Prime 366830310045446783 :=
  lucas_cert 366830310045446783 5 [2, 4093, 44811911806187] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P4093 | exact P44811911806187)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P465384398321681081 : Nat.Prime 465384398321681081 :=
  lucas_cert 465384398321681081 3 [2, 2, 2, 5, 11, 31, 34119090786047] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P11 | exact P31 | exact P34119090786047)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P746714456389411589 : Nat.Prime 746714456389411589 :=
  lucas_cert 746714456389411589 2 [2, 2, 13, 29, 495168737658761] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P29 | exact P495168737658761)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P885227161042241911 : Nat.Prime 885227161042241911 :=
  lucas_cert 885227161042241911 3 [2, 3, 3, 5, 433723, 22677739813] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P433723 | exact P22677739813)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1915967780419613863 : Nat.Prime 1915967780419613863 :=
  lucas_cert 1915967780419613863 6 [2, 3, 319327963403268977] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P319327963403268977)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3296220192943905289 : Nat.Prime 3296220192943905289 :=
  lucas_cert 3296220192943905289 7 [2, 2, 2, 3, 103, 1283, 1039300396063] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P103 | exact P1283 | exact P1039300396063)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333323333333233 : Nat.Prime 3333333323333333233 :=
  lucas_cert 3333333323333333233 5 [2, 2, 2, 2, 3, 3, 3, 11, 701459032687991] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P11 | exact P701459032687991)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333332333333 : Nat.Prime 3333333333332333333 :=
  lucas_cert 3333333333332333333 3 [2, 2, 17, 63473, 772290703813] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P63473 | exact P772290703813)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4236617841027365281 : Nat.Prime 4236617841027365281 :=
  lucas_cert 4236617841027365281 14 [2, 2, 2, 2, 2, 3, 5, 41, 1583, 135991975237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P41 | exact P1583 | exact P135991975237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9461947713651457217 : Nat.Prime 9461947713651457217 :=
  lucas_cert 9461947713651457217 3 [2, 2, 2, 2, 2, 2, 61, 113, 21448271148383] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P61 | exact P113 | exact P21448271148383)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10108423166862007937 : Nat.Prime 10108423166862007937 :=
  lucas_cert 10108423166862007937 3 [2, 2, 2, 2, 2, 2, 2, 13, 109, 80489, 692415949] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P109 | exact P80489 | exact P692415949)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10475557675406720173 : Nat.Prime 10475557675406720173 :=
  lucas_cert 10475557675406720173 2 [2, 2, 3, 3, 17, 109, 157036002809359] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P109 | exact P157036002809359)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P14515498370757758791 : Nat.Prime 14515498370757758791 :=
  lucas_cert 14515498370757758791 6 [2, 3, 5, 13, 23, 1805147, 896451781] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P23 | exact P1805147 | exact P896451781)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15542118946941738089 : Nat.Prime 15542118946941738089 :=
  lucas_cert 15542118946941738089 3 [2, 2, 2, 7, 277537838338245323] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P277537838338245323)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P21520014342970555759 : Nat.Prime 21520014342970555759 :=
  lucas_cert 21520014342970555759 6 [2, 3, 23, 113, 23911, 57714812237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P23 | exact P113 | exact P23911 | exact P57714812237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33332333333333333333 : Nat.Prime 33332333333333333333 :=
  lucas_cert 33332333333333333333 2 [2, 2, 11, 9091, 1587077, 52505329] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P9091 | exact P1587077 | exact P52505329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333233333332333 : Nat.Prime 33333333233333332333 :=
  lucas_cert 33333333233333332333 2 [2, 2, 3, 7, 7, 17, 1019, 3272489882443] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P17 | exact P1019 | exact P3272489882443)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P52396618246541638711 : Nat.Prime 52396618246541638711 :=
  lucas_cert 52396618246541638711 3 [2, 3, 5, 4441, 393279428406077] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P4441 | exact P393279428406077)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P77160493804012345679 : Nat.Prime 77160493804012345679 :=
  lucas_cert 77160493804012345679 7 [2, 7, 7, 727, 12157, 89085720149] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P727 | exact P12157 | exact P89085720149)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P89605734766729390681 : Nat.Prime 89605734766729390681 :=
  lucas_cert 89605734766729390681 7 [2, 2, 2, 3, 5, 746714456389411589] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P746714456389411589)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P113327802936516031351 : Nat.Prime 113327802936516031351 :=
  lucas_cert 113327802936516031351 3 [2, 3, 5, 5, 47, 229181, 70140481387] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P47 | exact P229181 | exact P70140481387)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P291486898583685326009 : Nat.Prime 291486898583685326009 :=
  lucas_cert 291486898583685326009 3 [2, 2, 2, 19, 23, 241, 2689, 55889, 2302043] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P19 | exact P23 | exact P241 | exact P2689 | exact P55889 | exact P2302043)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P305094000225968941459 : Nat.Prime 305094000225968941459 :=
  lucas_cert 305094000225968941459 2 [2, 3, 6301, 370061, 21807185563] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P6301 | exact P370061 | exact P21807185563)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333332333333333333323 : Nat.Prime 333332333333333333323 :=
  lucas_cert 333332333333333333323 3 [2, 3, 21157, 2625863255134891] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P21157 | exact P2625863255134891)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333233 : Nat.Prime 333333333333333333233 :=
  lucas_cert 333333333333333333233 3 [2, 2, 2, 2, 571, 36485697606538237] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P571 | exact P36485697606538237)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P582973797167370652019 : Nat.Prime 582973797167370652019 :=
  lucas_cert 582973797167370652019 2 [2, 291486898583685326009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      
      all_goals first | exact P2 | exact P291486898583685326009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1183191078265725793093 : Nat.Prime 1183191078265725793093 :=
  lucas_cert 1183191078265725793093 2 [2, 2, 3, 43, 1997, 7621, 150665965201] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P43 | exact P1997 | exact P7621 | exact P150665965201)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1851191761175687555543 : Nat.Prime 1851191761175687555543 :=
  lucas_cert 1851191761175687555543 7 [2, 83, 4649, 2398743299084513] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P83 | exact P4649 | exact P2398743299084513)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2766341804953744034519 : Nat.Prime 2766341804953744034519 :=
  lucas_cert 2766341804953744034519 13 [2, 29, 107, 134294659, 3319214567] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P107 | exact P134294659 | exact P3319214567)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3031700547100181238473 : Nat.Prime 3031700547100181238473 :=
  lucas_cert 3031700547100181238473 3 [2, 2, 2, 29, 219847, 59439859411243] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P219847 | exact P59439859411243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3332333233333333333333 : Nat.Prime 3332333233333333333333 :=
  lucas_cert 3332333233333333333333 2 [2, 2, 3, 3, 15128369, 6118624686973] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P15128369 | exact P6118624686973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7691360741720985163073 : Nat.Prime 7691360741720985163073 :=
  lucas_cert 7691360741720985163073 3 [2, 2, 2, 2, 2, 2, 7, 181, 46399513, 2044246063] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P181 | exact P46399513 | exact P2044246063)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8333333330833333333333 : Nat.Prime 8333333330833333333333 :=
  lucas_cert 8333333330833333333333 2 [2, 2, 3, 3, 3, 77160493804012345679] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P77160493804012345679)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P14403638516786206562741 : Nat.Prime 14403638516786206562741 :=
  lucas_cert 14403638516786206562741 2 [2, 2, 5, 89, 173, 36061, 531877, 2438693] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P89 | exact P173 | exact P36061 | exact P531877 | exact P2438693)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15274923729307351994503 : Nat.Prime 15274923729307351994503 :=
  lucas_cert 15274923729307351994503 3 [2, 3, 3, 16649, 50970441098589011] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P16649 | exact P50970441098589011)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18305640013558136487541 : Nat.Prime 18305640013558136487541 :=
  lucas_cert 18305640013558136487541 6 [2, 2, 3, 5, 305094000225968941459] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P305094000225968941459)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33233332233333333233333 : Nat.Prime 33233332233333333233333 :=
  lucas_cert 33233332233333333233333 2 [2, 2, 71, 137, 4229, 2153351, 93795601] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P71 | exact P137 | exact P4229 | exact P2153351 | exact P93795601)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333323333333333333 : Nat.Prime 33333333323333333333333 :=
  lucas_cert 33333333323333333333333 2 [2, 2, 8333333330833333333333] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P8333333330833333333333)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333223333333333 : Nat.Prime 33333333333223333333333 :=
  lucas_cert 33333333333223333333333 2 [2, 2, 3, 31, 89605734766729390681] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P89605734766729390681)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P190517903996835040377923 : Nat.Prime 190517903996835040377923 :=
  lucas_cert 190517903996835040377923 2 [2, 17, 123950951, 45207138141383] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P123950951 | exact P45207138141383)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333323333333233333333 : Nat.Prime 333333323333333233333333 :=
  lucas_cert 333333323333333233333333 5 [2, 2, 3, 7, 13, 37, 1667, 4999, 9901, 99990001] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P37 | exact P1667 | exact P4999 | exact P9901 | exact P99990001)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333332333 : Nat.Prime 333333333333333333332333 :=
  lucas_cert 333333333333333333332333 2 [2, 2, 7, 11, 11, 13, 51059, 148224395040467] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P11 | exact P13 | exact P51059 | exact P148224395040467)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P390695486361766683110863 : Nat.Prime 390695486361766683110863 :=
  lucas_cert 390695486361766683110863 3 [2, 3, 29, 233, 1297, 2803, 10631, 249342341] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P233 | exact P1297 | exact P2803 | exact P10631 | exact P249342341)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P582552372523810285145093 : Nat.Prime 582552372523810285145093 :=
  lucas_cert 582552372523810285145093 2 [2, 2, 431, 9161, 36885428300022103] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P431 | exact P9161 | exact P36885428300022103)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1456165370227586544368039 : Nat.Prime 1456165370227586544368039 :=
  lucas_cert 1456165370227586544368039 13 [2, 7, 9929, 10475557675406720173] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P9929 | exact P10475557675406720173)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1552230680115292794098177 : Nat.Prime 1552230680115292794098177 :=
  lucas_cert 1552230680115292794098177 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3031700547100181238473] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3031700547100181238473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2456511522798924702652873 : Nat.Prime 2456511522798924702652873 :=
  lucas_cert 2456511522798924702652873 10 [2, 2, 2, 3, 37, 2766341804953744034519] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P2766341804953744034519)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333233333333333333333333 : Nat.Prime 3333233333333333333333333 :=
  lucas_cert 3333233333333333333333333 2 [2, 2, 7, 491, 701, 4799, 321467, 224192473] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P491 | exact P701 | exact P4799 | exact P321467 | exact P224192473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333323333333333233333 : Nat.Prime 3333333323333333333233333 :=
  lucas_cert 3333333323333333333233333 14 [2, 2, 3, 3, 7, 233, 1640944181, 34596205967] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P233 | exact P1640944181 | exact P34596205967)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7883608835962738126203811 : Nat.Prime 7883608835962738126203811 :=
  lucas_cert 7883608835962738126203811 2 [2, 3, 5, 68087, 389379097, 9912129793] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P68087 | exact P389379097 | exact P9912129793)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11649322961820692354944313 : Nat.Prime 11649322961820692354944313 :=
  lucas_cert 11649322961820692354944313 3 [2, 2, 2, 1456165370227586544368039] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1456165370227586544368039)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P12185480561233989497090591 : Nat.Prime 12185480561233989497090591 :=
  lucas_cert 12185480561233989497090591 7 [2, 5, 13, 6121, 16061, 16775687, 56836069] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P13 | exact P6121 | exact P16061 | exact P16775687 | exact P56836069)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333323333333332333 : Nat.Prime 33333333333323333333332333 :=
  lucas_cert 33333333333323333333332333 5 [2, 2, 3, 127, 193, 113327802936516031351] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P127 | exact P193 | exact P113327802936516031351)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333323333333333333 : Nat.Prime 33333333333323333333333333 :=
  lucas_cert 33333333333323333333333333 2 [2, 2, 11, 311, 859, 1058313049, 2679528403] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P311 | exact P859 | exact P1058313049 | exact P2679528403)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P174082727817343992618796241 : Nat.Prime 174082727817343992618796241 :=
  lucas_cert 174082727817343992618796241 3 [2, 2, 2, 2, 5, 13, 199, 2293, 366830310045446783] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P13 | exact P199 | exact P2293 | exact P366830310045446783)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P231481481481412037037037037 : Nat.Prime 231481481481412037037037037 :=
  lucas_cert 231481481481412037037037037 2 [2, 2, 7, 107, 87281, 885227161042241911] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P107 | exact P87281 | exact P885227161042241911)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P323333333333333333333333333 : Nat.Prime 323333333333333333333333333 :=
  lucas_cert 323333333333333333333333333 2 [2, 2, 7, 7, 265703, 33823261, 183561869999] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P265703 | exact P33823261 | exact P183561869999)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333323333333333333332333 : Nat.Prime 333333323333333333333332333 :=
  lucas_cert 333333323333333333333332333 2 [2, 2, 3, 17, 1381, 1183191078265725793093] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P1381 | exact P1183191078265725793093)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2193386501022118109476306381 : Nat.Prime 2193386501022118109476306381 :=
  lucas_cert 2193386501022118109476306381 2 [2, 2, 3, 3, 5, 12185480561233989497090591] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P12185480561233989497090591)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3093994747693844445393770281 : Nat.Prime 3093994747693844445393770281 :=
  lucas_cert 3093994747693844445393770281 14 [2, 2, 2, 3, 5, 29, 1229, 72907, 9922456808995337] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P29 | exact P1229 | exact P72907 | exact P9922456808995337)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333233333333333333323333 : Nat.Prime 3333333233333333333333323333 :=
  lucas_cert 3333333233333333333333323333 2 [2, 2, 3, 3, 3, 31, 519643, 1915967780419613863] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P31 | exact P519643 | exact P1915967780419613863)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333333333333332333 : Nat.Prime 3333333333333333333333332333 :=
  lucas_cert 3333333333333333333333332333 2 [2, 2, 11, 3671, 1298990491, 15886773813973] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P3671 | exact P1298990491 | exact P15886773813973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7575757575757575757575530303 : Nat.Prime 7575757575757575757575530303 :=
  lucas_cert 7575757575757575757575530303 10 [2, 29, 1463257, 569344619, 156784181993] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P1463257 | exact P569344619 | exact P156784181993)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8333333333330833333333333333 : Nat.Prime 8333333333330833333333333333 :=
  lucas_cert 8333333333330833333333333333 6 [2, 2, 3, 3, 231481481481412037037037037] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P231481481481412037037037037)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P10053035679768195141159051677 : Nat.Prime 10053035679768195141159051677 :=
  lucas_cert 10053035679768195141159051677 2 [2, 2, 4311101, 582973797167370652019] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P4311101 | exact P582973797167370652019)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P25083213150095762150178776623 : Nat.Prime 25083213150095762150178776623 :=
  lucas_cert 25083213150095762150178776623 3 [2, 3, 41, 10087061, 10108423166862007937] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P41 | exact P10087061 | exact P10108423166862007937)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333233333332333333333333333 : Nat.Prime 33333233333332333333333333333 :=
  lucas_cert 33333233333332333333333333333 5 [2, 2, 3, 73, 277, 13649, 72747083, 138349358473] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P73 | exact P277 | exact P13649 | exact P72747083 | exact P138349358473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333323333333333333333 : Nat.Prime 33333333333323333333333333333 :=
  lucas_cert 33333333333323333333333333333 2 [2, 2, 8333333333330833333333333333] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P8333333333330833333333333333)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P53546085097541579854152336673 : Nat.Prime 53546085097541579854152336673 :=
  lucas_cert 53546085097541579854152336673 7 [2, 2, 2, 2, 2, 3, 3, 3, 283, 105263, 419334787, 4961247701] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P283 | exact P105263 | exact P419334787 | exact P4961247701)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P53986352250151161786300423253 : Nat.Prime 53986352250151161786300423253 :=
  lucas_cert 53986352250151161786300423253 2 [2, 2, 3, 101, 241941001, 184107673944307171] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P101 | exact P241941001 | exact P184107673944307171)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P126432316159812270841237226581 : Nat.Prime 126432316159812270841237226581 :=
  lucas_cert 126432316159812270841237226581 14 [2, 2, 3, 5, 19, 229, 347, 2999, 465384398321681081] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P229 | exact P347 | exact P2999 | exact P465384398321681081)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P217178560832272328997248828333 : Nat.Prime 217178560832272328997248828333 :=
  lucas_cert 217178560832272328997248828333 2 [2, 2, 19, 43, 133241, 266897, 1868759129329987] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P19 | exact P43 | exact P133241 | exact P266897 | exact P1868759129329987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333332333333333233333333333333 : Nat.Prime 333332333333333233333333333333 :=
  lucas_cert 333332333333333233333333333333 2 [2, 2, 3, 17, 2663, 14852021, 41313363470800621] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P2663 | exact P14852021 | exact P41313363470800621)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333333323333333 : Nat.Prime 333333333333333333333323333333 :=
  lucas_cert 333333333333333333333323333333 2 [2, 2, 11, 7575757575757575757575530303] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P7575757575757575757575530303)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P776834940662378597118281154121 : Nat.Prime 776834940662378597118281154121 :=
  lucas_cert 776834940662378597118281154121 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 61, 84299, 15542118946941738089] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P61 | exact P84299 | exact P15542118946941738089)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1057057670615704638864681684533 : Nat.Prime 1057057670615704638864681684533 :=
  lucas_cert 1057057670615704638864681684533 2 [2, 2, 7, 13, 17, 18053767, 9461947713651457217] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P13 | exact P17 | exact P18053767 | exact P9461947713651457217)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2631640492354504812356317779851 : Nat.Prime 2631640492354504812356317779851 :=
  lucas_cert 2631640492354504812356317779851 6 [2, 5, 5, 83, 103, 113, 16529, 3296220192943905289] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P83 | exact P103 | exact P113 | exact P16529 | exact P3296220192943905289)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333233333333333333332333333 : Nat.Prime 3333333233333333333333332333333 :=
  lucas_cert 3333333233333333333333332333333 5 [2, 2, 3, 3, 17, 6563, 195887, 4236617841027365281] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P6563 | exact P195887 | exact P4236617841027365281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333233333333333333333333 : Nat.Prime 3333333333233333333333333333333 :=
  lucas_cert 3333333333233333333333333333333 2 [2, 2, 7, 223, 769, 3989, 82696067, 2104459729699] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P223 | exact P769 | exact P3989 | exact P82696067 | exact P2104459729699)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15288293322374784119767923477103 : Nat.Prime 15288293322374784119767923477103 :=
  lucas_cert 15288293322374784119767923477103 6 [2, 3, 3, 7, 17, 41, 174082727817343992618796241] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P17 | exact P41 | exact P174082727817343992618796241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33150796068835860342094852618009 : Nat.Prime 33150796068835860342094852618009 :=
  lucas_cert 33150796068835860342094852618009 7 [2, 2, 2, 3, 307, 431, 8310947, 8585077, 146309446379] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P307 | exact P431 | exact P8310947 | exact P8585077 | exact P146309446379)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333333333333333333323333 : Nat.Prime 33333333333333333333333333323333 :=
  lucas_cert 33333333333333333333333333323333 2 [2, 2, 7, 73, 137, 7757, 257351, 281923, 211508159879] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P73 | exact P137 | exact P7757 | exact P257351 | exact P281923 | exact P211508159879)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P115587967047193671137743377766681 : Nat.Prime 115587967047193671137743377766681 :=
  lucas_cert 115587967047193671137743377766681 7 [2, 2, 2, 3, 3, 5, 181, 4973, 18959099, 18814617615403949] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P181 | exact P4973 | exact P18959099 | exact P18814617615403949)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333323333332333323333333333333223 : Nat.Prime 333323333332333323333333333333223 :=
  lucas_cert 333323333332333323333333333333223 3 [2, 3, 67, 1423327, 582552372523810285145093] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P67 | exact P1423327 | exact P582552372523810285145093)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333332333323333333333 : Nat.Prime 333333333333333332333323333333333 :=
  lucas_cert 333333333333333332333323333333333 2 [2, 2, 3, 7, 317, 819523, 15274923729307351994503] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P317 | exact P819523 | exact P15274923729307351994503)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333333333233333333 : Nat.Prime 333333333333333333333333233333333 :=
  lucas_cert 333333333333333333333333233333333 2 [2, 2, 37993, 2193386501022118109476306381] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P37993 | exact P2193386501022118109476306381)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P472146191249360043240018952795943 : Nat.Prime 472146191249360043240018952795943 :=
  lucas_cert 472146191249360043240018952795943 5 [2, 1087, 217178560832272328997248828333] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P1087 | exact P217178560832272328997248828333)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2294229016492056108142026981986971 : Nat.Prime 2294229016492056108142026981986971 :=
  lucas_cert 2294229016492056108142026981986971 2 [2, 3, 3, 5, 7, 11, 17, 157, 311, 3739, 595741, 179053005628769] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P17 | exact P157 | exact P311 | exact P3739 | exact P595741 | exact P179053005628769)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2784666869782212268735967619912757 : Nat.Prime 2784666869782212268735967619912757 :=
  lucas_cert 2784666869782212268735967619912757 13 [2, 2, 3, 7, 33150796068835860342094852618009] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P33150796068835860342094852618009)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333332333333323333333333333333 : Nat.Prime 3333333332333333323333333333333333 :=
  lucas_cert 3333333332333333323333333333333333 2 [2, 2, 3, 3, 13, 875261, 766846741, 10611743361977249] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P875261 | exact P766846741 | exact P10611743361977249)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333333333333333333333233 : Nat.Prime 3333333333333333333333333333333233 :=
  lucas_cert 3333333333333333333333333333333233 3 [2, 2, 2, 2, 17, 227, 53986352250151161786300423253] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P227 | exact P53986352250151161786300423253)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9542328425277434449604008269739727 : Nat.Prime 9542328425277434449604008269739727 :=
  lucas_cert 9542328425277434449604008269739727 5 [2, 7, 7, 37, 2631640492354504812356317779851] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P37 | exact P2631640492354504812356317779851)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333233233333333333333333333333333 : Nat.Prime 33333233233333333333333333333333333 :=
  lucas_cert 33333233233333333333333333333333333 5 [2, 2, 3, 13, 19, 131, 450601, 190517903996835040377923] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P19 | exact P131 | exact P450601 | exact P190517903996835040377923)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333333333333333333333233333 : Nat.Prime 33333333333333333333333333333233333 :=
  lucas_cert 33333333333333333333333333333233333 2 [2, 2, 7, 23, 43, 173, 131803351997, 52790024544160991] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P23 | exact P43 | exact P173 | exact P131803351997 | exact P52790024544160991)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P97753347503264369661796102712596583 : Nat.Prime 97753347503264369661796102712596583 :=
  lucas_cert 97753347503264369661796102712596583 5 [2, 23, 139, 15288293322374784119767923477103] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P23 | exact P139 | exact P15288293322374784119767923477103)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P119047619044047619047619047619047619 : Nat.Prime 119047619044047619047619047619047619 :=
  lucas_cert 119047619044047619047619047619047619 2 [2, 3, 3, 499, 33924173, 390695486361766683110863] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P499 | exact P33924173 | exact P390695486361766683110863)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P332333333323333333333333333333333333 : Nat.Prime 332333333323333333333333333333333333 :=
  lucas_cert 332333333323333333333333333333333333 6 [2, 2, 3, 17, 277, 3049, 132884581, 14515498370757758791] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P17 | exact P277 | exact P3049 | exact P132884581 | exact P14515498370757758791)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3233333333323333333333323333333323333 : Nat.Prime 3233333333323333333333323333333323333 :=
  lucas_cert 3233333333323333333333323333333323333 2 [2, 2, 31, 2521, 3343, 3093994747693844445393770281] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P31 | exact P2521 | exact P3343 | exact P3093994747693844445393770281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333323233333333333333333333333333333 : Nat.Prime 3333323233333333333333333333333333333 :=
  lucas_cert 3333323233333333333333333333333333333 2 [2, 2, 3, 3, 3, 29, 89, 709, 2192887, 7691360741720985163073] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P29 | exact P89 | exact P709 | exact P2192887 | exact P7691360741720985163073)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333233333333333333333333333333 : Nat.Prime 3333333333233333333333333333333333333 :=
  lucas_cert 3333333333233333333333333333333333333 3 [2, 2, 7, 119047619044047619047619047619047619] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P119047619044047619047619047619047619)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P31867591286064184509745529484306486059 : Nat.Prime 31867591286064184509745529484306486059 :=
  lucas_cert 31867591286064184509745529484306486059 2 [2, 163, 97753347503264369661796102712596583] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P163 | exact P97753347503264369661796102712596583)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33332333233333333333333333333333333333 : Nat.Prime 33332333233333333333333333333333333333 :=
  lucas_cert 33332333233333333333333333333333333333 5 [2, 2, 3, 7, 3433, 115587967047193671137743377766681] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P3433 | exact P115587967047193671137743377766681)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P52509976895610165915773996901911363159 : Nat.Prime 52509976895610165915773996901911363159 :=
  lucas_cert 52509976895610165915773996901911363159 22 [2, 11, 193, 271, 7063513, 91047083, 115392241, 614934917] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P193 | exact P271 | exact P7063513 | exact P91047083 | exact P115392241 | exact P614934917)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333323333333323333323333333333333233 : Nat.Prime 333333323333333323333323333333333333233 :=
  lucas_cert 333333323333333323333323333333333333233 3 [2, 2, 2, 2, 11, 19, 89, 1092103, 19572919, 52396618246541638711] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P19 | exact P89 | exact P1092103 | exact P19572919 | exact P52396618246541638711)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333332333333333233333333333333333333 : Nat.Prime 333333332333333333233333333333333333333 :=
  lucas_cert 333333332333333333233333333333333333333 2 [2, 2, 3, 7, 11, 181, 21023, 274012649, 4473882607, 77335395727] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P11 | exact P181 | exact P21023 | exact P274012649 | exact P4473882607 | exact P77335395727)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333233333333333333333333333333333333333 : Nat.Prime 3333233333333333333333333333333333333333 :=
  lucas_cert 3333233333333333333333333333333333333333 2 [2, 2, 11, 13, 149, 9091, 369293, 11649322961820692354944313] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P13 | exact P149 | exact P9091 | exact P369293 | exact P11649322961820692354944313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333333232333233333333333233333 : Nat.Prime 3333333333333333232333233333333333233333 :=
  lucas_cert 3333333333333333232333233333333333233333 2 [2, 2, 7, 397, 160709, 5357441, 437201377, 796619788506379] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P397 | exact P160709 | exact P5357441 | exact P437201377 | exact P796619788506379)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P23333333332332333333333333333233332333333 : Nat.Prime 23333333332332333333333333333233332333333 :=
  lucas_cert 23333333332332333333333333333233332333333 2 [2, 2, 3, 3, 809, 148783, 1913641, 24960789757, 112733674281983] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P809 | exact P148783 | exact P1913641 | exact P24960789757 | exact P112733674281983)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333323333333333333333333323333333333 : Nat.Prime 33333333323333333333333333333323333333333 :=
  lucas_cert 33333333323333333333333333333323333333333 5 [2, 2, 3, 13, 43, 2767, 20899, 34981, 2456511522798924702652873] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P43 | exact P2767 | exact P20899 | exact P34981 | exact P2456511522798924702652873)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333333333333333333333333323333333 : Nat.Prime 33333333333333333333333333333333323333333 :=
  lucas_cert 33333333333333333333333333333333323333333 2 [2, 2, 29, 317610743, 42041965921, 21520014342970555759] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P29 | exact P317610743 | exact P42041965921 | exact P21520014342970555759)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P56689342403627947845803287981859410430839 : Nat.Prime 56689342403627947845803287981859410430839 :=
  lucas_cert 56689342403627947845803287981859410430839 3 [2, 3, 13, 67, 367, 4483, 5843, 78341, 14403638516786206562741] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P67 | exact P367 | exact P4483 | exact P5843 | exact P78341 | exact P14403638516786206562741)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P101514597799163519714134588053762130994437 : Nat.Prime 101514597799163519714134588053762130994437 :=
  lucas_cert 101514597799163519714134588053762130994437 2 [2, 2, 3, 83, 113, 4129, 77383, 154211, 18305640013558136487541] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P83 | exact P113 | exact P4129 | exact P77383 | exact P154211 | exact P18305640013558136487541)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333233333333333333333333333333333 : Nat.Prime 333333333333233333333333333333333333333333 :=
  lucas_cert 333333333333233333333333333333333333333333 2 [2, 2, 11, 571, 5783, 2294229016492056108142026981986971] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P571 | exact P5783 | exact P2294229016492056108142026981986971)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333233333332333333333333333 : Nat.Prime 333333333333333333233333332333333333333333 :=
  lucas_cert 333333333333333333233333332333333333333333 2 [2, 2, 3, 23, 23, 52509976895610165915773996901911363159] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P23 | exact P52509976895610165915773996901911363159)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1727896582763118769701692823737926193035699 : Nat.Prime 1727896582763118769701692823737926193035699 :=
  lucas_cert 1727896582763118769701692823737926193035699 2 [2, 3, 621480257, 250315504133, 1851191761175687555543] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P621480257 | exact P250315504133 | exact P1851191761175687555543)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333323333333333333333233333333333 : Nat.Prime 3333333333333323333333333333333233333333333 :=
  lucas_cert 3333333333333323333333333333333233333333333 2 [2, 2, 3, 3, 7, 29198251, 291853633, 1552230680115292794098177] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P29198251 | exact P291853633 | exact P1552230680115292794098177)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333332333333333332333333333323323333 : Nat.Prime 33333333333332333333333332333333333323323333 :=
  lucas_cert 33333333333332333333333332333333333323323333 2 [2, 2, 43, 67, 1093, 105504787, 25083213150095762150178776623] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P43 | exact P67 | exact P1093 | exact P105504787 | exact P25083213150095762150178776623)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333333233333332333333333333333333333 : Nat.Prime 33333333333333233333332333333333333333333333 :=
  lucas_cert 33333333333333233333332333333333333333333333 2 [2, 2, 3, 7, 7, 56689342403627947845803287981859410430839] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P7 | exact P56689342403627947845803287981859410430839)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P34021292980291815711496068471219178637602241 : Nat.Prime 34021292980291815711496068471219178637602241 :=
  lucas_cert 34021292980291815711496068471219178637602241 3 [2, 2, 2, 2, 2, 2, 5, 7, 7, 19, 41, 47, 919, 350866007, 1234098743, 148923325379369] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P5 | exact P7 | exact P19 | exact P41 | exact P47 | exact P919 | exact P350866007 | exact P1234098743 | exact P148923325379369)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333323333323333333333332333333332333333333 : Nat.Prime 333333323333323333333333332333333332333333333 :=
  lucas_cert 333333323333323333333333332333333332333333333 2 [2, 2, 13, 13, 41, 61, 271, 936527, 776834940662378597118281154121] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P13 | exact P41 | exact P61 | exact P271 | exact P936527 | exact P776834940662378597118281154121)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333333333333332333333323333333 : Nat.Prime 333333333333333333333333333332333333323333333 :=
  lucas_cert 333333333333333333333333333332333333323333333 2 [2, 2, 3, 67, 73, 2017, 2663761, 1057057670615704638864681684533] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P67 | exact P73 | exact P2017 | exact P2663761 | exact P1057057670615704638864681684533)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333333333333333333233333333333333 : Nat.Prime 333333333333333333333333333333233333333333333 :=
  lucas_cert 333333333333333333333333333333233333333333333 2 [2, 2, 17, 513706987, 9542328425277434449604008269739727] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P17 | exact P513706987 | exact P9542328425277434449604008269739727)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333333333333323333333333333333333333 : Nat.Prime 3333333333333333333333323333333333333333333333 :=
  lucas_cert 3333333333333333333333323333333333333333333333 2 [2, 2, 8209, 101514597799163519714134588053762130994437] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P8209 | exact P101514597799163519714134588053762130994437)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33332322333333323333333333333333333333233333333 : Nat.Prime 33332322333333323333333333333333333333233333333 :=
  lucas_cert 33332322333333323333333333333333333333233333333 2 [2, 2, 3, 3, 2621, 44959, 146741071, 53546085097541579854152336673] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P2621 | exact P44959 | exact P146741071 | exact P53546085097541579854152336673)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33332333333333333333333332333333333333333333333 : Nat.Prime 33332333333333333333333332333333333333333333333 :=
  lucas_cert 33332333333333333333333332333333333333333333333 2 [2, 2, 3, 13, 23, 879909377, 1339214887, 7883608835962738126203811] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P13 | exact P23 | exact P879909377 | exact P1339214887 | exact P7883608835962738126203811)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333323333333333333333333333333333333233333 : Nat.Prime 333333333323333333333333333333333333333333233333 :=
  lucas_cert 333333333323333333333333333333333333333333233333 2 [2, 2, 3, 37, 72702599, 81674737, 126432316159812270841237226581] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P37 | exact P72702599 | exact P81674737 | exact P126432316159812270841237226581)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P333333333333333233333332333233333333333333233333 : Nat.Prime 333333333333333233333332333233333333333333233333 :=
  lucas_cert 333333333333333233333332333233333333333333233333 2 [2, 2, 2614986887, 31867591286064184509745529484306486059] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P2614986887 | exact P31867591286064184509745529484306486059)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333233333333333333333333333333333333333333 : Nat.Prime 3333333333233333333333333333333333333333333333333 :=
  lucas_cert 3333333333233333333333333333333333333333333333333 5 [2, 2, 7, 61, 21851, 32073497, 2784666869782212268735967619912757] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P7 | exact P61 | exact P21851 | exact P32073497 | exact P2784666869782212268735967619912757)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333332333333333333233333333332323333333333 : Nat.Prime 3333333333332333333333333233333333332323333333333 :=
  lucas_cert 3333333333332333333333333233333333332323333333333 2 [2, 2, 11, 23, 193, 1049, 34457911, 472146191249360043240018952795943] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P11 | exact P23 | exact P193 | exact P1049 | exact P34457911 | exact P472146191249360043240018952795943)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3333333333333333323333333333333333333233333333333 : Nat.Prime 3333333333333333323333333333333333333233333333333 :=
  lucas_cert 3333333333333333323333333333333333333233333333333 2 [2, 2, 3, 3, 199, 321397, 144007173227, 10053035679768195141159051677] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P199 | exact P321397 | exact P144007173227 | exact P10053035679768195141159051677)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33333333333333332333333333333333333333333333333323 : Nat.Prime 33333333333333332333333333333333333333333333333323 :=
  lucas_cert 33333333333333332333333333333333333333333333333323 2 [2, 3, 3215213, 1727896582763118769701692823737926193035699] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P3 | exact P3215213 | exact P1727896582763118769701692823737926193035699)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P323333333333332333333333333332333333333333333332333 : Nat.Prime 323333333333332333333333333332333333333333333332333 :=
  lucas_cert 323333333333332333333333333332333333333333333332333 2 [2, 2, 2375963, 34021292980291815711496068471219178637602241] (by norm_num) (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      
      all_goals first | exact P2 | exact P2375963 | exact P34021292980291815711496068471219178637602241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem W11 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 11 := by
  have hd : Nat.digits 10 3323 = [3, 2, 3, 3] := by
    rw [show (3323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3323, P3323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W13 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 13 := by
  have hd : Nat.digits 10 32233 = [3, 3, 2, 2, 3] := by
    rw [show (32233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨32233, P32233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W14 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 14 := by
  have hd : Nat.digits 10 23333 = [3, 3, 3, 3, 2] := by
    rw [show (23333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23333, P23333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W16 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 16 := by
  have hd : Nat.digits 10 233323 = [3, 2, 3, 3, 3, 2] := by
    rw [show (233323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨233323, P233323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W17 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 17 := by
  have hd : Nat.digits 10 323333 = [3, 3, 3, 3, 2, 3] := by
    rw [show (323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨323333, P323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W19 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 19 := by
  have hd : Nat.digits 10 3233323 = [3, 2, 3, 3, 3, 2, 3] := by
    rw [show (3233323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3233323, P3233323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W20 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 20 := by
  have hd : Nat.digits 10 3333233 = [3, 3, 2, 3, 3, 3, 3] := by
    rw [show (3333233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333233, P3333233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W22 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 22 := by
  have hd : Nat.digits 10 232232233 = [3, 3, 2, 2, 3, 2, 2, 3, 2] := by
    rw [show (232232233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 2, 3, 2, 2, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨232232233, P232232233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W23 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 23 := by
  have hd : Nat.digits 10 32333333 = [3, 3, 3, 3, 3, 3, 2, 3] := by
    rw [show (32333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨32333333, P32333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W25 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 25 := by
  have hd : Nat.digits 10 333233323 = [3, 2, 3, 3, 3, 2, 3, 3, 3] := by
    rw [show (333233323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 2, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333233323, P333233323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W26 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 26 := by
  have hd : Nat.digits 10 333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3] := by
    rw [show (333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333233333, P333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W28 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 28 := by
  have hd : Nat.digits 10 3332323333 = [3, 3, 3, 3, 2, 3, 2, 3, 3, 3] := by
    rw [show (3332323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 2, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3332323333, P3332323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W29 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 29 := by
  have hd : Nat.digits 10 3333323333 = [3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (3333323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333323333, P3333323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W31 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 31 := by
  have hd : Nat.digits 10 23333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2] := by
    rw [show (23333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23333233333, P23333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W32 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 32 := by
  have hd : Nat.digits 10 23333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] := by
    rw [show (23333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23333333333, P23333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W34 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 34 := by
  have hd : Nat.digits 10 333333233323 = [3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333233323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333233323, P333333233323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W35 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 35 := by
  have hd : Nat.digits 10 333332333333 = [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (333332333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333332333333, P333332333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W37 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 37 := by
  have hd : Nat.digits 10 3233333333323 = [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] := by
    rw [show (3233333333323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3233333333323, P3233333333323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W38 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 38 := by
  have hd : Nat.digits 10 33233322332333 = [3, 3, 3, 2, 3, 3, 2, 2, 3, 3, 3, 2, 3, 3] := by
    rw [show (33233322332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 2, 2, 3, 3, 3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33233322332333, P33233322332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W40 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 40 := by
  have hd : Nat.digits 10 23233333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2] := by
    rw [show (23233333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23233333333333, P23233333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W41 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 41 := by
  have hd : Nat.digits 10 33333233333333 = [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (33333233333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333233333333, P33333233333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W43 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 43 := by
  have hd : Nat.digits 10 233233333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2] := by
    rw [show (233233333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨233233333333333, P233233333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W44 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 44 := by
  have hd : Nat.digits 10 333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333233333, P333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W46 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 46 := by
  have hd : Nat.digits 10 23232332323333333 = [3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2] := by
    rw [show (23232332323333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23232332323333333, P23232332323333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W47 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 47 := by
  have hd : Nat.digits 10 3323333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] := by
    rw [show (3323333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3323333333333333, P3323333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W49 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 49 := by
  have hd : Nat.digits 10 33333332332333333 = [3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333332332333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333332332333333, P33333332332333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W50 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 50 := by
  have hd : Nat.digits 10 33233333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] := by
    rw [show (33233333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33233333333333333, P33233333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W52 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 52 := by
  have hd : Nat.digits 10 232333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2] := by
    rw [show (232333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨232333333333333333, P232333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W53 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 53 := by
  have hd : Nat.digits 10 333333323333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333323333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333323333333333, P333333323333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W55 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 55 := by
  have hd : Nat.digits 10 3333333323333333233 = [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333323333333233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333323333333233, P3333333323333333233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W56 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 56 := by
  have hd : Nat.digits 10 3333333333332333333 = [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333332333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333332333333, P3333333333332333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W58 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 58 := by
  have hd : Nat.digits 10 33333333233333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333233333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333233333332333, P33333333233333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W59 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 59 := by
  have hd : Nat.digits 10 33332333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (33332333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33332333333333333333, P33332333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W61 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 61 := by
  have hd : Nat.digits 10 333332333333333333323 = [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (333332333333333333323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333332333333333333323, P333332333333333333323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W62 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 62 := by
  have hd : Nat.digits 10 333333333333333333233 = [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333233, P333333333333333333233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W64 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 64 := by
  have hd : Nat.digits 10 3332333233333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3] := by
    rw [show (3332333233333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3332333233333333333333, P3332333233333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W65 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 65 := by
  have hd : Nat.digits 10 33233332233333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 3, 3] := by
    rw [show (33233332233333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33233332233333333233333, P33233332233333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W67 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 67 := by
  have hd : Nat.digits 10 33333333333223333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333223333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333223333333333, P33333333333223333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W68 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 68 := by
  have hd : Nat.digits 10 33333333323333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333323333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333323333333333333, P33333333323333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W70 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 70 := by
  have hd : Nat.digits 10 333333323333333233333333 = [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333323333333233333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333323333333233333333, P333333323333333233333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W71 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 71 := by
  have hd : Nat.digits 10 333333333333333333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333332333, P333333333333333333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W73 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 73 := by
  have hd : Nat.digits 10 3333333323333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333323333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333323333333333233333, P3333333323333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W74 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 74 := by
  have hd : Nat.digits 10 3333233333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (3333233333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333233333333333333333333, P3333233333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W76 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 76 := by
  have hd : Nat.digits 10 33333333333323333333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333323333333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333323333333332333, P33333333333323333333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W77 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 77 := by
  have hd : Nat.digits 10 33333333333323333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333323333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333323333333333333, P33333333333323333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W79 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 79 := by
  have hd : Nat.digits 10 333333323333333333333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333323333333333333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333323333333333333332333, P333333323333333333333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W80 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 80 := by
  have hd : Nat.digits 10 323333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] := by
    rw [show (323333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨323333333333333333333333333, P323333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W82 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 82 := by
  have hd : Nat.digits 10 3333333233333333333333323333 = [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333233333333333333323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333233333333333333323333, P3333333233333333333333323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W83 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 83 := by
  have hd : Nat.digits 10 3333333333333333333333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333333333333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333333333333332333, P3333333333333333333333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W85 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 85 := by
  have hd : Nat.digits 10 33333233333332333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (33333233333332333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333233333332333333333333333, P33333233333332333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W86 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 86 := by
  have hd : Nat.digits 10 33333333333323333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333323333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333323333333333333333, P33333333333323333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W88 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 88 := by
  have hd : Nat.digits 10 333332333333333233333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (333332333333333233333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333332333333333233333333333333, P333332333333333233333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W89 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 89 := by
  have hd : Nat.digits 10 333333333333333333333323333333 = [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333333323333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333333323333333, P333333333333333333333323333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W91 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 91 := by
  have hd : Nat.digits 10 3333333233333333333333332333333 = [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333233333333333333332333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333233333333333333332333333, P3333333233333333333333332333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W92 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 92 := by
  have hd : Nat.digits 10 3333333333233333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333233333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333233333333333333333333, P3333333333233333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W94 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 94 := by
  have hd : Nat.digits 10 333323333332333323333333333333223 = [3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (333323333332333323333333333333223 : ℕ) = Nat.ofDigits 10 [3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333323333332333323333333333333223, P333323333332333323333333333333223, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W95 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 95 := by
  have hd : Nat.digits 10 33333333333333333333333333323333 = [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333333333333333333323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333333333333333333323333, P33333333333333333333333333323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W97 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 97 := by
  have hd : Nat.digits 10 333333333333333332333323333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333332333323333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333332333323333333333, P333333333333333332333323333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W98 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 98 := by
  have hd : Nat.digits 10 333333333333333333333333233333333 = [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333333333233333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333333333233333333, P333333333333333333333333233333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W100 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 100 := by
  have hd : Nat.digits 10 3333333332333333323333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333332333333323333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333332333333323333333333333333, P3333333332333333323333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W101 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 101 := by
  have hd : Nat.digits 10 3333333333333333333333333333333233 = [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333333333333333333333233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333333333333333333333233, P3333333333333333333333333333333233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W103 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 103 := by
  have hd : Nat.digits 10 33333233233333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (33333233233333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333233233333333333333333333333333, P33333233233333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W104 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 104 := by
  have hd : Nat.digits 10 33333333333333333333333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333333333333333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333333333333333333333233333, P33333333333333333333333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W106 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 106 := by
  have hd : Nat.digits 10 332333333323333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] := by
    rw [show (332333333323333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨332333333323333333333333333333333333, P332333333323333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W107 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 107 := by
  have hd : Nat.digits 10 3233333333323333333333323333333323333 = [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] := by
    rw [show (3233333333323333333333323333333323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3233333333323333333333323333333323333, P3233333333323333333333323333333323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W109 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 109 := by
  have hd : Nat.digits 10 3333323233333333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3] := by
    rw [show (3333323233333333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333323233333333333333333333333333333, P3333323233333333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W110 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 110 := by
  have hd : Nat.digits 10 3333333333233333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333233333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333233333333333333333333333333, P3333333333233333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W112 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 112 := by
  have hd : Nat.digits 10 33332333233333333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (33332333233333333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33332333233333333333333333333333333333, P33332333233333333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W113 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 113 := by
  have hd : Nat.digits 10 333333323333333323333323333333333333233 = [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333323333333323333323333333333333233 : ℕ) = Nat.ofDigits 10 [3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333323333333323333323333333333333233, P333333323333333323333323333333333333233, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W115 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 115 := by
  have hd : Nat.digits 10 333333332333333333233333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333332333333333233333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333332333333333233333333333333333333, P333333332333333333233333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W116 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 116 := by
  have hd : Nat.digits 10 3333333333333333232333233333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333333232333233333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333333232333233333333333233333, P3333333333333333232333233333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W118 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 118 := by
  have hd : Nat.digits 10 23333333332332333333333333333233332333333 = [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] := by
    rw [show (23333333332332333333333333333233332333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨23333333332332333333333333333233332333333, P23333333332332333333333333333233332333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W119 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 119 := by
  have hd : Nat.digits 10 3333233333333333333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (3333233333333333333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333233333333333333333333333333333333333, P3333233333333333333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W121 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 121 := by
  have hd : Nat.digits 10 33333333323333333333333333333323333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333323333333333333333333323333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333323333333333333333333323333333333, P33333333323333333333333333333323333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W122 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 122 := by
  have hd : Nat.digits 10 33333333333333333333333333333333323333333 = [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333333333333333333333333323333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333333333333333333333333323333333, P33333333333333333333333333333333323333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W124 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 124 := by
  have hd : Nat.digits 10 333333333333333333233333332333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333233333332333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333233333332333333333333333, P333333333333333333233333332333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W125 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 125 := by
  have hd : Nat.digits 10 333333333333233333333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333233333333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333233333333333333333333333333333, P333333333333233333333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W127 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 127 := by
  have hd : Nat.digits 10 3333333333333323333333333333333233333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333323333333333333333233333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333323333333333333333233333333333, P3333333333333323333333333333333233333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W128 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 128 := by
  have hd : Nat.digits 10 33333333333332333333333332333333333323323333 = [3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333332333333333332333333333323323333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333332333333333332333333333323323333, P33333333333332333333333332333333333323323333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W130 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 130 := by
  have hd : Nat.digits 10 33333333333333233333332333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333333233333332333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333333233333332333333333333333333333, P33333333333333233333332333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W131 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 131 := by
  have hd : Nat.digits 10 333333323333323333333333332333333332333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333323333323333333333332333333332333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333323333323333333333332333333332333333333, P333333323333323333333333332333333332333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W133 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 133 := by
  have hd : Nat.digits 10 333333333333333333333333333332333333323333333 = [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333333333333332333333323333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333333333333332333333323333333, P333333333333333333333333333332333333323333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W134 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 134 := by
  have hd : Nat.digits 10 333333333333333333333333333333233333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333333333333333333233333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333333333333333333233333333333333, P333333333333333333333333333333233333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W136 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 136 := by
  have hd : Nat.digits 10 33332322333333323333333333333333333333233333333 = [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 2, 3, 3, 3, 3] := by
    rw [show (33332322333333323333333333333333333333233333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33332322333333323333333333333333333333233333333, P33332322333333323333333333333333333333233333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W137 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 137 := by
  have hd : Nat.digits 10 3333333333333333333333323333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333333333333323333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333333333333323333333333333333333333, P3333333333333333333333323333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W139 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 139 := by
  have hd : Nat.digits 10 33332333333333333333333332333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
    rw [show (33332333333333333333333332333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33332333333333333333333332333333333333333333333, P33332333333333333333333332333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W140 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 140 := by
  have hd : Nat.digits 10 333333333333333233333332333233333333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333333333233333332333233333333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333333333233333332333233333333333333233333, P333333333333333233333332333233333333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W142 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 142 := by
  have hd : Nat.digits 10 333333333323333333333333333333333333333333233333 = [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (333333333323333333333333333333333333333333233333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨333333333323333333333333333333333333333333233333, P333333333323333333333333333333333333333333233333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W143 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 143 := by
  have hd : Nat.digits 10 3333333333332333333333333233333333332323333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333332333333333333233333333332323333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333332333333333333233333333332323333333333, P3333333333332333333333333233333333332323333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W145 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 145 := by
  have hd : Nat.digits 10 3333333333333333323333333333333333333233333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333333333323333333333333333333233333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333333333323333333333333333333233333333333, P3333333333333333323333333333333333333233333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W146 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 146 := by
  have hd : Nat.digits 10 3333333333233333333333333333333333333333333333333 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (3333333333233333333333333333333333333333333333333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨3333333333233333333333333333333333333333333333333, P3333333333233333333333333333333333333333333333333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W148 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 148 := by
  have hd : Nat.digits 10 33333333333333332333333333333333333333333333333323 = [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by
    rw [show (33333333333333332333333333333333333333333333333323 : ℕ) = Nat.ofDigits 10 [3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨33333333333333332333333333333333333333333333333323, P33333333333333332333333333333333333333333333333323, by rw [hd]; decide, by rw [hd]; decide⟩

theorem W149 : ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧
    (Nat.digits 10 p).sum = 149 := by
  have hd : Nat.digits 10 323333333333332333333333333332333333333333333332333 = [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] := by
    rw [show (323333333333332333333333333332333333333333333332333 : ℕ) = Nat.ofDigits 10 [3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3] by decide +kernel]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (by decide) (by decide)
  exact ⟨323333333333332333333333333332333333333333333332333, P323333333333332333333333333332333333333333333332333, by rw [hd]; decide, by rw [hd]; decide⟩

theorem holds : ∀ s : ℕ, 10 < s → s ≤ 150 → ¬ 3 ∣ s →
    ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧ (Nat.digits 10 p).sum = s := by
  intro s h10 h150 h3
  interval_cases s
  · exact W11
  · exact absurd (by norm_num) h3
  · exact W13
  · exact W14
  · exact absurd (by norm_num) h3
  · exact W16
  · exact W17
  · exact absurd (by norm_num) h3
  · exact W19
  · exact W20
  · exact absurd (by norm_num) h3
  · exact W22
  · exact W23
  · exact absurd (by norm_num) h3
  · exact W25
  · exact W26
  · exact absurd (by norm_num) h3
  · exact W28
  · exact W29
  · exact absurd (by norm_num) h3
  · exact W31
  · exact W32
  · exact absurd (by norm_num) h3
  · exact W34
  · exact W35
  · exact absurd (by norm_num) h3
  · exact W37
  · exact W38
  · exact absurd (by norm_num) h3
  · exact W40
  · exact W41
  · exact absurd (by norm_num) h3
  · exact W43
  · exact W44
  · exact absurd (by norm_num) h3
  · exact W46
  · exact W47
  · exact absurd (by norm_num) h3
  · exact W49
  · exact W50
  · exact absurd (by norm_num) h3
  · exact W52
  · exact W53
  · exact absurd (by norm_num) h3
  · exact W55
  · exact W56
  · exact absurd (by norm_num) h3
  · exact W58
  · exact W59
  · exact absurd (by norm_num) h3
  · exact W61
  · exact W62
  · exact absurd (by norm_num) h3
  · exact W64
  · exact W65
  · exact absurd (by norm_num) h3
  · exact W67
  · exact W68
  · exact absurd (by norm_num) h3
  · exact W70
  · exact W71
  · exact absurd (by norm_num) h3
  · exact W73
  · exact W74
  · exact absurd (by norm_num) h3
  · exact W76
  · exact W77
  · exact absurd (by norm_num) h3
  · exact W79
  · exact W80
  · exact absurd (by norm_num) h3
  · exact W82
  · exact W83
  · exact absurd (by norm_num) h3
  · exact W85
  · exact W86
  · exact absurd (by norm_num) h3
  · exact W88
  · exact W89
  · exact absurd (by norm_num) h3
  · exact W91
  · exact W92
  · exact absurd (by norm_num) h3
  · exact W94
  · exact W95
  · exact absurd (by norm_num) h3
  · exact W97
  · exact W98
  · exact absurd (by norm_num) h3
  · exact W100
  · exact W101
  · exact absurd (by norm_num) h3
  · exact W103
  · exact W104
  · exact absurd (by norm_num) h3
  · exact W106
  · exact W107
  · exact absurd (by norm_num) h3
  · exact W109
  · exact W110
  · exact absurd (by norm_num) h3
  · exact W112
  · exact W113
  · exact absurd (by norm_num) h3
  · exact W115
  · exact W116
  · exact absurd (by norm_num) h3
  · exact W118
  · exact W119
  · exact absurd (by norm_num) h3
  · exact W121
  · exact W122
  · exact absurd (by norm_num) h3
  · exact W124
  · exact W125
  · exact absurd (by norm_num) h3
  · exact W127
  · exact W128
  · exact absurd (by norm_num) h3
  · exact W130
  · exact W131
  · exact absurd (by norm_num) h3
  · exact W133
  · exact W134
  · exact absurd (by norm_num) h3
  · exact W136
  · exact W137
  · exact absurd (by norm_num) h3
  · exact W139
  · exact W140
  · exact absurd (by norm_num) h3
  · exact W142
  · exact W143
  · exact absurd (by norm_num) h3
  · exact W145
  · exact W146
  · exact absurd (by norm_num) h3
  · exact W148
  · exact W149
  · exact absurd (by norm_num) h3

end A133223H1

theorem OMA.solution : OMA.R_oeis_a133223_R1.H1 := A133223H1.holds
