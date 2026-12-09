import OMAReductions.R_OeisA117545_conjecture_R1_H1_R1

-- Step OeisA117545.conjecture.R1.H1.R1.H1: for 0 < n ≤ 100 some Φ_k(n) with 0 < k ≤ 400 is prime (up to sign).
-- Credit: @NickLeko (claude-code, model unknown)
-- One explicit k per n. The value Φ_k(n) is computed by `cycv`, the recursion
-- Φ_k(x) = (x^k - 1) / ∏_{d ∣ k, d < k} Φ_d(x), proved equal to the cyclotomic polynomial's
-- value via `prod_cyclotomic_eq_X_pow_sub_one`, and evaluated by the kernel. Primality: trial
-- division below 10^5, Lucas' test with a fully factored p - 1 above (binary exponentiation `pm`
-- proved equal to `b ^ e % m`), and for n = 64 (a 131-digit value) Pocklington's test with a
-- factored part F of p - 1 such that p < (F + 1)^2, proved here from orders in ZMod.

namespace A117545H1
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
theorem lucas_cert (p a : ℕ) (fs : List ℕ) (hp : 2 ≤ p) (hbits : p < 2 ^ 512)
    (hprime : ∀ q ∈ fs, q.Prime) (hprod : fs.prod = p - 1)
    (h1 : pm p 512 a (p - 1) = 1) (h2 : ∀ q ∈ fs, pm p 512 a ((p - 1) / q) ≠ 1) : p.Prime := by
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 512 := fun k hk => by omega
  apply lucas_primality p (a : ZMod p)
  · have e : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← pm_eq p 512 a (p - 1) (hlt _ le_rfl), h1]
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
    rw [pm_eq p 512 a _ (hlt _ (Nat.div_le_self _ _)), e]


open Polynomial in
/-- `Φ_k(x)` computed from `∏_{d ∣ k} Φ_d(x) = x ^ k - 1`, with fuel. -/
def cycv (x : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, k => (x ^ k - 1) / ∏ d ∈ Nat.properDivisors k, cycv x f d

open Polynomial in
theorem cycv_eq (x : ℤ) (hx : 1 < x) :
    ∀ f k, 0 < k → k ≤ f → cycv x f k = (cyclotomic k ℤ).eval x := by
  intro f
  induction f with
  | zero => intro k hk hkf; omega
  | succ f ih =>
    intro k hk hkf
    have hprod := congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one hk ℤ)
    rw [eval_prod, ← Nat.cons_self_properDivisors hk.ne', Finset.prod_cons] at hprod
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hprod
    have hP : 0 < ∏ d ∈ Nat.properDivisors k, eval x (cyclotomic d ℤ) :=
      Finset.prod_pos fun d _ => cyclotomic_pos' d hx
    have hc : ∏ d ∈ Nat.properDivisors k, cycv x f d =
        ∏ d ∈ Nat.properDivisors k, eval x (cyclotomic d ℤ) := by
      apply Finset.prod_congr rfl
      intro d hd
      rw [Nat.mem_properDivisors] at hd
      exact ih d (Nat.pos_of_dvd_of_pos hd.1 hk) (by omega)
    simp only [cycv]
    rw [hc, ← hprod, Int.mul_ediv_cancel _ hP.ne']

/-- If `o ∣ N`, `q ^ e ∣ N` and `q ^ e ∤ o`, then `o ∣ N / q`. -/
theorem dvd_div_of_not_pow_dvd {o N q e : ℕ} (hq : q.Prime) (hoN : o ∣ N) (hqe : q ^ e ∣ N)
    (hne : ¬ q ^ e ∣ o) : o ∣ N / q := by
  obtain ⟨t, rfl⟩ := hoN
  have hqt : q ∣ t := by
    by_contra h
    have cop : Nat.Coprime (q ^ e) t :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 h)
    exact hne (cop.dvd_of_dvd_mul_right hqe)
  obtain ⟨t', rfl⟩ := hqt
  rw [show o * (q * t') = q * (o * t') by ring, Nat.mul_div_cancel_left _ hq.pos]
  exact dvd_mul_right _ _

theorem prod_pow_dvd (o : ℕ) : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
    (∀ x ∈ L, x.1.Prime) → (∀ x ∈ L, x.1 ^ x.2 ∣ o) → (L.map fun x => x.1 ^ x.2).prod ∣ o := by
  intro L
  induction L with
  | nil => intro _ _ _; simp
  | cons y L ih =>
    intro hnd hpr hdv
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.map_cons, List.prod_cons]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hdv y (by simp))
      (ih hnd.2 (fun x hx => hpr x (by simp [hx])) (fun x hx => hdv x (by simp [hx])))
    rw [Nat.coprime_list_prod_right_iff]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes (hpr y (by simp)) (hpr x (by simp [hx]))]
    rintro h
    exact hnd.1 ⟨x, hx, h.symm⟩

/-- Pocklington's test: a factored part `F` of `p - 1` with `p < (F + 1) ^ 2`. -/
theorem pock_cert (p a : ℕ) (L : List (ℕ × ℕ)) (hp : 2 ≤ p) (hbits : p < 2 ^ 512)
    (hnd : (L.map Prod.fst).Nodup) (hpr : ∀ x ∈ L, x.1.Prime)
    (hF : (L.map fun x => x.1 ^ x.2).prod ∣ p - 1)
    (hbig : p < ((L.map fun x => x.1 ^ x.2).prod + 1) ^ 2)
    (h1 : pm p 512 a (p - 1) = 1)
    (h2 : ∀ x ∈ L, Nat.gcd (pm p 512 a ((p - 1) / x.1) + (p - 1)) p = 1) : p.Prime := by
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 512 := fun k hk => by omega
  by_contra hnp
  set r := p.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ p := Nat.minFac_dvd p
  have hsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have := Fact.mk hrp
  -- reduction mod r of a power known mod p
  have modr : ∀ k, ((a ^ k % p : ℕ) : ZMod r) = (a : ZMod r) ^ k := by
    intro k
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hrdvd]
  have ha1 : (a : ZMod r) ^ (p - 1) = 1 := by
    rw [← modr, ← pm_eq p 512 a _ (hlt _ le_rfl), h1, Nat.cast_one]
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at ha1; exact zero_ne_one ha1
  set o := orderOf (a : ZMod r)
  have hoN : o ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha1
  have hqo : ∀ x ∈ L, x.1 ^ x.2 ∣ o := by
    intro x hx
    by_contra hne
    have hxN : x.1 ^ x.2 ∣ p - 1 :=
      (List.dvd_prod (List.mem_map.2 ⟨x, hx, rfl⟩)).trans hF
    have hd := dvd_div_of_not_pow_dvd (hpr x hx) hoN hxN hne
    have hpow : (a : ZMod r) ^ ((p - 1) / x.1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
    have hg := h2 x hx
    rw [pm_eq p 512 a _ (hlt _ (Nat.div_le_self _ _))] at hg
    have hrd : r ∣ a ^ ((p - 1) / x.1) % p + (p - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
      rw [modr, hpow, (ZMod.natCast_eq_zero_iff p r).2 hrdvd]
      ring
    have := Nat.dvd_gcd hrd hrdvd
    rw [hg] at this
    exact hrp.one_lt.ne' (Nat.dvd_one.1 this)
  have hFo := prod_pow_dvd o L hnd hpr hqo
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one ha0
  have hFr := Nat.le_of_dvd (by have := hrp.two_le; omega) (hFo.trans hor)
  have : ((L.map fun x => x.1 ^ x.2).prod + 1) ^ 2 ≤ r ^ 2 :=
    Nat.pow_le_pow_left (by have := hrp.two_le; omega) 2
  omega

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

theorem P109 : Nat.Prime 109 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P137 : Nat.Prime 137 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P157 : Nat.Prime 157 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P181 : Nat.Prime 181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P199 : Nat.Prime 199 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P211 : Nat.Prime 211 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P229 : Nat.Prime 229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P241 : Nat.Prime 241 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P271 : Nat.Prime 271 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P281 : Nat.Prime 281 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P307 : Nat.Prime 307 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P353 : Nat.Prime 353 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P401 : Nat.Prime 401 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P421 : Nat.Prime 421 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P433 : Nat.Prime 433 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P463 : Nat.Prime 463 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P523 : Nat.Prime 523 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P601 : Nat.Prime 601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P677 : Nat.Prime 677 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P757 : Nat.Prime 757 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1069 : Nat.Prime 1069 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1123 : Nat.Prime 1123 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1249 : Nat.Prime 1249 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1259 : Nat.Prime 1259 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1303 : Nat.Prime 1303 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1483 : Nat.Prime 1483 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1723 : Nat.Prime 1723 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1931 : Nat.Prime 1931 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2437 : Nat.Prime 2437 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2551 : Nat.Prime 2551 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2971 : Nat.Prime 2971 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3137 : Nat.Prime 3137 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3169 : Nat.Prime 3169 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3307 : Nat.Prime 3307 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3541 : Nat.Prime 3541 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3613 : Nat.Prime 3613 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3833 : Nat.Prime 3833 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3907 : Nat.Prime 3907 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4421 : Nat.Prime 4421 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4423 : Nat.Prime 4423 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4831 : Nat.Prime 4831 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5113 : Nat.Prime 5113 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5179 : Nat.Prime 5179 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5701 : Nat.Prime 5701 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6007 : Nat.Prime 6007 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6163 : Nat.Prime 6163 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6481 : Nat.Prime 6481 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8011 : Nat.Prime 8011 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8191 : Nat.Prime 8191 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8837 : Nat.Prime 8837 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9901 : Nat.Prime 9901 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13421 : Nat.Prime 13421 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P38737 : Nat.Prime 38737 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P49831 : Nat.Prime 49831 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P87211 : Nat.Prime 87211 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P132631 : Nat.Prime 132631 :=
  lucas_cert 132631 3 [2, 3, 5, 4421] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P4421)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P246241 : Nat.Prime 246241 :=
  lucas_cert 246241 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 19] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P262657 : Nat.Prime 262657 :=
  lucas_cert 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P279073 : Nat.Prime 279073 :=
  lucas_cert 279073 10 [2, 2, 2, 2, 2, 3, 3, 3, 17, 19] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P17 | exact P19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P292561 : Nat.Prime 292561 :=
  lucas_cert 292561 7 [2, 2, 2, 2, 3, 5, 23, 53] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P23 | exact P53)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P531299 : Nat.Prime 531299 :=
  lucas_cert 531299 2 [2, 211, 1259] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      all_goals first | exact P2 | exact P211 | exact P1259)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P732541 : Nat.Prime 732541 :=
  lucas_cert 732541 10 [2, 2, 3, 5, 29, 421] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P29 | exact P421)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P922561 : Nat.Prime 922561 :=
  lucas_cert 922561 7 [2, 2, 2, 2, 2, 2, 3, 5, 31, 31] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1062599 : Nat.Prime 1062599 :=
  lucas_cert 1062599 13 [2, 531299] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      all_goals first | exact P2 | exact P531299)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1824841 : Nat.Prime 1824841 :=
  lucas_cert 1824841 13 [2, 2, 2, 3, 3, 5, 37, 137] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P37 | exact P137)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3500201 : Nat.Prime 3500201 :=
  lucas_cert 3500201 3 [2, 2, 2, 5, 5, 11, 37, 43] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P11 | exact P37 | exact P43)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4778021 : Nat.Prime 4778021 :=
  lucas_cert 4778021 2 [2, 2, 5, 13, 17, 23, 47] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P13 | exact P17 | exact P23 | exact P47)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7308913 : Nat.Prime 7308913 :=
  lucas_cert 7308913 7 [2, 2, 2, 2, 3, 13, 13, 17, 53] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P13 | exact P17 | exact P53)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P13842121 : Nat.Prime 13842121 :=
  lucas_cert 13842121 7 [2, 2, 2, 3, 5, 31, 61, 61] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P31 | exact P61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P17846401 : Nat.Prime 17846401 :=
  lucas_cert 17846401 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11, 13, 13] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P13)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P28792661 : Nat.Prime 28792661 :=
  lucas_cert 28792661 2 [2, 2, 5, 13, 37, 41, 73] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P13 | exact P37 | exact P41 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P48037081 : Nat.Prime 48037081 :=
  lucas_cert 48037081 17 [2, 2, 2, 3, 5, 7, 13, 53, 83] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P53 | exact P83)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P52822061 : Nat.Prime 52822061 :=
  lucas_cert 52822061 2 [2, 2, 5, 17, 43, 3613] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P17 | exact P43 | exact P3613)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P71630833 : Nat.Prime 71630833 :=
  lucas_cert 71630833 10 [2, 2, 2, 2, 3, 7, 13, 23, 23, 31] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P23 | exact P31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P80005193 : Nat.Prime 80005193 :=
  lucas_cert 80005193 3 [2, 2, 2, 1931, 5179] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P1931 | exact P5179)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P13564461457 : Nat.Prime 13564461457 :=
  lucas_cert 13564461457 10 [2, 2, 2, 2, 3, 3, 7, 7, 13, 19, 43, 181] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P19 | exact P43 | exact P181)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P16936647121 : Nat.Prime 16936647121 :=
  lucas_cert 16936647121 29 [2, 2, 2, 2, 3, 3, 5, 17, 19, 19, 3833] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P17 | exact P19 | exact P3833)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P211554960109 : Nat.Prime 211554960109 :=
  lucas_cert 211554960109 2 [2, 2, 3, 47, 353, 1062599] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P47 | exact P353 | exact P1062599)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P399917037031 : Nat.Prime 399917037031 :=
  lucas_cert 399917037031 3 [2, 3, 5, 7, 17, 43, 1069, 2437] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P17 | exact P43 | exact P1069 | exact P2437)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P438668366137 : Nat.Prime 438668366137 :=
  lucas_cert 438668366137 5 [2, 2, 2, 3, 7, 11, 13, 19, 29, 31, 1069] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P11 | exact P13 | exact P19 | exact P29 | exact P31 | exact P1069)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P654022685443 : Nat.Prime 654022685443 :=
  lucas_cert 654022685443 3 [2, 3, 7, 31, 43, 47, 199, 1249] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P31 | exact P43 | exact P47 | exact P199 | exact P1249)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P742912017121 : Nat.Prime 742912017121 :=
  lucas_cert 742912017121 11 [2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 19, 229, 1303] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P19 | exact P229 | exact P1303)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P16806825723601 : Nat.Prime 16806825723601 :=
  lucas_cert 16806825723601 34 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 23, 401, 5113] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P23 | exact P401 | exact P5113)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P61085389725361 : Nat.Prime 61085389725361 :=
  lucas_cert 61085389725361 29 [2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 11, 13, 53, 271, 281] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P13 | exact P53 | exact P271 | exact P281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2681921038140191 : Nat.Prime 2681921038140191 :=
  lucas_cert 2681921038140191 7 [2, 5, 7, 11, 17, 31, 49831, 132631] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P7 | exact P11 | exact P17 | exact P31 | exact P49831 | exact P132631)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P700994606958659438042689 : Nat.Prime 700994606958659438042689 :=
  lucas_cert 700994606958659438042689 29 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 97, 523, 1931, 3169, 80005193] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P97 | exact P523 | exact P1931 | exact P3169 | exact P80005193)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11090678776644650055694088523425795586203361311764318182599803923899631942581652348333375976005940128167183976157610535442930728961 : Nat.Prime 11090678776644650055694088523425795586203361311764318182599803923899631942581652348333375976005940128167183976157610535442930728961 :=
  pock_cert 11090678776644650055694088523425795586203361311764318182599803923899631942581652348333375976005940128167183976157610535442930728961 23 [(2, 36), (3, 4), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (109, 1), (241, 1), (433, 1), (38737, 1), (87211, 1), (246241, 1), (262657, 1), (279073, 1), (211554960109, 1)] (by norm_num) (by decide +kernel) (by decide +kernel)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P17 | exact P19 | exact P37 | exact P73 | exact P109 | exact P241 | exact P433 | exact P38737 | exact P87211 | exact P246241 | exact P262657 | exact P279073 | exact P211554960109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem W1 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((1 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [Polynomial.cyclotomic_two]; norm_num⟩

theorem W2 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((2 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((2 : ℕ) : ℤ) 2 2).natAbs = 3 by decide +kernel]
    exact P3⟩

theorem W3 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((3 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((3 : ℕ) : ℤ) 1 1).natAbs = 2 by decide +kernel]
    exact P2⟩

theorem W4 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((4 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((4 : ℕ) : ℤ) 1 1).natAbs = 3 by decide +kernel]
    exact P3⟩

theorem W5 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((5 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((5 : ℕ) : ℤ) 3 3).natAbs = 31 by decide +kernel]
    exact P31⟩

theorem W6 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((6 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((6 : ℕ) : ℤ) 1 1).natAbs = 5 by decide +kernel]
    exact P5⟩

theorem W7 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((7 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((7 : ℕ) : ℤ) 6 6).natAbs = 43 by decide +kernel]
    exact P43⟩

theorem W8 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((8 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((8 : ℕ) : ℤ) 1 1).natAbs = 7 by decide +kernel]
    exact P7⟩

theorem W9 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((9 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((9 : ℕ) : ℤ) 6 6).natAbs = 73 by decide +kernel]
    exact P73⟩

theorem W10 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((10 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((10 : ℕ) : ℤ) 2 2).natAbs = 11 by decide +kernel]
    exact P11⟩

theorem W11 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((11 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((11 : ℕ) : ℤ) 10 10).natAbs = 13421 by decide +kernel]
    exact P13421⟩

theorem W12 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((12 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((12 : ℕ) : ℤ) 1 1).natAbs = 11 by decide +kernel]
    exact P11⟩

theorem W13 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((13 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((13 : ℕ) : ℤ) 6 6).natAbs = 157 by decide +kernel]
    exact P157⟩

theorem W14 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((14 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((14 : ℕ) : ℤ) 1 1).natAbs = 13 by decide +kernel]
    exact P13⟩

theorem W15 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((15 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((15 : ℕ) : ℤ) 3 3).natAbs = 241 by decide +kernel]
    exact P241⟩

theorem W16 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((16 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((16 : ℕ) : ℤ) 2 2).natAbs = 17 by decide +kernel]
    exact P17⟩

theorem W17 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((17 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((17 : ℕ) : ℤ) 3 3).natAbs = 307 by decide +kernel]
    exact P307⟩

theorem W18 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((18 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((18 : ℕ) : ℤ) 1 1).natAbs = 17 by decide +kernel]
    exact P17⟩

theorem W19 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((19 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨20, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 20 20 (by norm_num) le_rfl,
      show (cycv ((19 : ℕ) : ℤ) 20 20).natAbs = 16936647121 by decide +kernel]
    exact P16936647121⟩

theorem W20 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((20 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((20 : ℕ) : ℤ) 1 1).natAbs = 19 by decide +kernel]
    exact P19⟩

theorem W21 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((21 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((21 : ℕ) : ℤ) 3 3).natAbs = 463 by decide +kernel]
    exact P463⟩

theorem W22 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((22 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((22 : ℕ) : ℤ) 2 2).natAbs = 23 by decide +kernel]
    exact P23⟩

theorem W23 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((23 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((23 : ℕ) : ℤ) 5 5).natAbs = 292561 by decide +kernel]
    exact P292561⟩

theorem W24 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((24 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((24 : ℕ) : ℤ) 1 1).natAbs = 23 by decide +kernel]
    exact P23⟩

theorem W25 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((25 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((25 : ℕ) : ℤ) 6 6).natAbs = 601 by decide +kernel]
    exact P601⟩

theorem W26 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((26 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((26 : ℕ) : ℤ) 4 4).natAbs = 677 by decide +kernel]
    exact P677⟩

theorem W27 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((27 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((27 : ℕ) : ℤ) 3 3).natAbs = 757 by decide +kernel]
    exact P757⟩

theorem W28 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((28 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((28 : ℕ) : ℤ) 2 2).natAbs = 29 by decide +kernel]
    exact P29⟩

theorem W29 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((29 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((29 : ℕ) : ℤ) 5 5).natAbs = 732541 by decide +kernel]
    exact P732541⟩

theorem W30 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((30 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((30 : ℕ) : ℤ) 1 1).natAbs = 29 by decide +kernel]
    exact P29⟩

theorem W31 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((31 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((31 : ℕ) : ℤ) 12 12).natAbs = 922561 by decide +kernel]
    exact P922561⟩

theorem W32 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((32 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((32 : ℕ) : ℤ) 1 1).natAbs = 31 by decide +kernel]
    exact P31⟩

theorem W33 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((33 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((33 : ℕ) : ℤ) 3 3).natAbs = 1123 by decide +kernel]
    exact P1123⟩

theorem W34 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((34 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((34 : ℕ) : ℤ) 6 6).natAbs = 1123 by decide +kernel]
    exact P1123⟩

theorem W35 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((35 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨22, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 22 22 (by norm_num) le_rfl,
      show (cycv ((35 : ℕ) : ℤ) 22 22).natAbs = 2681921038140191 by decide +kernel]
    exact P2681921038140191⟩

theorem W36 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((36 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((36 : ℕ) : ℤ) 2 2).natAbs = 37 by decide +kernel]
    exact P37⟩

theorem W37 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((37 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((37 : ℕ) : ℤ) 10 10).natAbs = 1824841 by decide +kernel]
    exact P1824841⟩

theorem W38 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((38 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((38 : ℕ) : ℤ) 1 1).natAbs = 37 by decide +kernel]
    exact P37⟩

theorem W39 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((39 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((39 : ℕ) : ℤ) 6 6).natAbs = 1483 by decide +kernel]
    exact P1483⟩

theorem W40 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((40 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((40 : ℕ) : ℤ) 2 2).natAbs = 41 by decide +kernel]
    exact P41⟩

theorem W41 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((41 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((41 : ℕ) : ℤ) 3 3).natAbs = 1723 by decide +kernel]
    exact P1723⟩

theorem W42 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((42 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((42 : ℕ) : ℤ) 1 1).natAbs = 41 by decide +kernel]
    exact P41⟩

theorem W43 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((43 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((43 : ℕ) : ℤ) 5 5).natAbs = 3500201 by decide +kernel]
    exact P3500201⟩

theorem W44 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((44 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((44 : ℕ) : ℤ) 1 1).natAbs = 43 by decide +kernel]
    exact P43⟩

theorem W45 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((45 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨20, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 20 20 (by norm_num) le_rfl,
      show (cycv ((45 : ℕ) : ℤ) 20 20).natAbs = 16806825723601 by decide +kernel]
    exact P16806825723601⟩

theorem W46 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((46 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((46 : ℕ) : ℤ) 2 2).natAbs = 47 by decide +kernel]
    exact P47⟩

theorem W47 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((47 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((47 : ℕ) : ℤ) 10 10).natAbs = 4778021 by decide +kernel]
    exact P4778021⟩

theorem W48 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((48 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((48 : ℕ) : ℤ) 1 1).natAbs = 47 by decide +kernel]
    exact P47⟩

theorem W49 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((49 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨14, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 14 14 (by norm_num) le_rfl,
      show (cycv ((49 : ℕ) : ℤ) 14 14).natAbs = 13564461457 by decide +kernel]
    exact P13564461457⟩

theorem W50 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((50 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((50 : ℕ) : ℤ) 3 3).natAbs = 2551 by decide +kernel]
    exact P2551⟩

theorem W51 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((51 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((51 : ℕ) : ℤ) 6 6).natAbs = 2551 by decide +kernel]
    exact P2551⟩

theorem W52 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((52 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((52 : ℕ) : ℤ) 12 12).natAbs = 7308913 by decide +kernel]
    exact P7308913⟩

theorem W53 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((53 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((53 : ℕ) : ℤ) 15 15).natAbs = 61085389725361 by decide +kernel]
    exact P61085389725361⟩

theorem W54 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((54 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((54 : ℕ) : ℤ) 3 3).natAbs = 2971 by decide +kernel]
    exact P2971⟩

theorem W55 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((55 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((55 : ℕ) : ℤ) 6 6).natAbs = 2971 by decide +kernel]
    exact P2971⟩

theorem W56 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((56 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((56 : ℕ) : ℤ) 4 4).natAbs = 3137 by decide +kernel]
    exact P3137⟩

theorem W57 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((57 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((57 : ℕ) : ℤ) 3 3).natAbs = 3307 by decide +kernel]
    exact P3307⟩

theorem W58 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((58 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((58 : ℕ) : ℤ) 2 2).natAbs = 59 by decide +kernel]
    exact P59⟩

theorem W59 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((59 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((59 : ℕ) : ℤ) 3 3).natAbs = 3541 by decide +kernel]
    exact P3541⟩

theorem W60 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((60 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((60 : ℕ) : ℤ) 1 1).natAbs = 59 by decide +kernel]
    exact P59⟩

theorem W61 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((61 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((61 : ℕ) : ℤ) 12 12).natAbs = 13842121 by decide +kernel]
    exact P13842121⟩

theorem W62 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((62 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((62 : ℕ) : ℤ) 1 1).natAbs = 61 by decide +kernel]
    exact P61⟩

theorem W63 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((63 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((63 : ℕ) : ℤ) 6 6).natAbs = 3907 by decide +kernel]
    exact P3907⟩

theorem W64 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((64 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨252, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 252 252 (by norm_num) le_rfl,
      show (cycv ((64 : ℕ) : ℤ) 252 252).natAbs = 11090678776644650055694088523425795586203361311764318182599803923899631942581652348333375976005940128167183976157610535442930728961 by decide +kernel]
    exact P11090678776644650055694088523425795586203361311764318182599803923899631942581652348333375976005940128167183976157610535442930728961⟩

theorem W65 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((65 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((65 : ℕ) : ℤ) 12 12).natAbs = 17846401 by decide +kernel]
    exact P17846401⟩

theorem W66 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((66 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((66 : ℕ) : ℤ) 2 2).natAbs = 67 by decide +kernel]
    exact P67⟩

theorem W67 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((67 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((67 : ℕ) : ℤ) 6 6).natAbs = 4423 by decide +kernel]
    exact P4423⟩

theorem W68 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((68 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((68 : ℕ) : ℤ) 1 1).natAbs = 67 by decide +kernel]
    exact P67⟩

theorem W69 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((69 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((69 : ℕ) : ℤ) 3 3).natAbs = 4831 by decide +kernel]
    exact P4831⟩

theorem W70 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((70 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((70 : ℕ) : ℤ) 2 2).natAbs = 71 by decide +kernel]
    exact P71⟩

theorem W71 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((71 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((71 : ℕ) : ℤ) 3 3).natAbs = 5113 by decide +kernel]
    exact P5113⟩

theorem W72 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((72 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((72 : ℕ) : ℤ) 1 1).natAbs = 71 by decide +kernel]
    exact P71⟩

theorem W73 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((73 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((73 : ℕ) : ℤ) 5 5).natAbs = 28792661 by decide +kernel]
    exact P28792661⟩

theorem W74 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((74 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((74 : ℕ) : ℤ) 1 1).natAbs = 73 by decide +kernel]
    exact P73⟩

theorem W75 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((75 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((75 : ℕ) : ℤ) 3 3).natAbs = 5701 by decide +kernel]
    exact P5701⟩

theorem W76 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((76 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((76 : ℕ) : ℤ) 6 6).natAbs = 5701 by decide +kernel]
    exact P5701⟩

theorem W77 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((77 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((77 : ℕ) : ℤ) 3 3).natAbs = 6007 by decide +kernel]
    exact P6007⟩

theorem W78 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((78 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((78 : ℕ) : ℤ) 2 2).natAbs = 79 by decide +kernel]
    exact P79⟩

theorem W79 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((79 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((79 : ℕ) : ℤ) 6 6).natAbs = 6163 by decide +kernel]
    exact P6163⟩

theorem W80 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((80 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((80 : ℕ) : ℤ) 1 1).natAbs = 79 by decide +kernel]
    exact P79⟩

theorem W81 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((81 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((81 : ℕ) : ℤ) 6 6).natAbs = 6481 by decide +kernel]
    exact P6481⟩

theorem W82 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((82 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((82 : ℕ) : ℤ) 2 2).natAbs = 83 by decide +kernel]
    exact P83⟩

theorem W83 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((83 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((83 : ℕ) : ℤ) 5 5).natAbs = 48037081 by decide +kernel]
    exact P48037081⟩

theorem W84 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((84 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((84 : ℕ) : ℤ) 1 1).natAbs = 83 by decide +kernel]
    exact P83⟩

theorem W85 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((85 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((85 : ℕ) : ℤ) 5 5).natAbs = 52822061 by decide +kernel]
    exact P52822061⟩

theorem W86 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((86 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨14, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 14 14 (by norm_num) le_rfl,
      show (cycv ((86 : ℕ) : ℤ) 14 14).natAbs = 399917037031 by decide +kernel]
    exact P399917037031⟩

theorem W87 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((87 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((87 : ℕ) : ℤ) 7 7).natAbs = 438668366137 by decide +kernel]
    exact P438668366137⟩

theorem W88 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((88 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((88 : ℕ) : ℤ) 2 2).natAbs = 89 by decide +kernel]
    exact P89⟩

theorem W89 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((89 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((89 : ℕ) : ℤ) 3 3).natAbs = 8011 by decide +kernel]
    exact P8011⟩

theorem W90 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((90 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((90 : ℕ) : ℤ) 1 1).natAbs = 89 by decide +kernel]
    exact P89⟩

theorem W91 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((91 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((91 : ℕ) : ℤ) 6 6).natAbs = 8191 by decide +kernel]
    exact P8191⟩

theorem W92 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((92 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((92 : ℕ) : ℤ) 12 12).natAbs = 71630833 by decide +kernel]
    exact P71630833⟩

theorem W93 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((93 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((93 : ℕ) : ℤ) 7 7).natAbs = 654022685443 by decide +kernel]
    exact P654022685443⟩

theorem W94 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((94 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((94 : ℕ) : ℤ) 4 4).natAbs = 8837 by decide +kernel]
    exact P8837⟩

theorem W95 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((95 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((95 : ℕ) : ℤ) 7 7).natAbs = 742912017121 by decide +kernel]
    exact P742912017121⟩

theorem W96 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((96 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((96 : ℕ) : ℤ) 2 2).natAbs = 97 by decide +kernel]
    exact P97⟩

theorem W97 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((97 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨42, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 42 42 (by norm_num) le_rfl,
      show (cycv ((97 : ℕ) : ℤ) 42 42).natAbs = 700994606958659438042689 by decide +kernel]
    exact P700994606958659438042689⟩

theorem W98 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((98 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((98 : ℕ) : ℤ) 1 1).natAbs = 97 by decide +kernel]
    exact P97⟩

theorem W99 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((99 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((99 : ℕ) : ℤ) 3 3).natAbs = 9901 by decide +kernel]
    exact P9901⟩

theorem W100 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((100 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((100 : ℕ) : ℤ) 2 2).natAbs = 101 by decide +kernel]
    exact P101⟩

theorem holds : ∀ n : ℕ, 0 < n → n ≤ 100 →
    ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime := by
  intro n h1 h2
  interval_cases n
  · exact W1
  · exact W2
  · exact W3
  · exact W4
  · exact W5
  · exact W6
  · exact W7
  · exact W8
  · exact W9
  · exact W10
  · exact W11
  · exact W12
  · exact W13
  · exact W14
  · exact W15
  · exact W16
  · exact W17
  · exact W18
  · exact W19
  · exact W20
  · exact W21
  · exact W22
  · exact W23
  · exact W24
  · exact W25
  · exact W26
  · exact W27
  · exact W28
  · exact W29
  · exact W30
  · exact W31
  · exact W32
  · exact W33
  · exact W34
  · exact W35
  · exact W36
  · exact W37
  · exact W38
  · exact W39
  · exact W40
  · exact W41
  · exact W42
  · exact W43
  · exact W44
  · exact W45
  · exact W46
  · exact W47
  · exact W48
  · exact W49
  · exact W50
  · exact W51
  · exact W52
  · exact W53
  · exact W54
  · exact W55
  · exact W56
  · exact W57
  · exact W58
  · exact W59
  · exact W60
  · exact W61
  · exact W62
  · exact W63
  · exact W64
  · exact W65
  · exact W66
  · exact W67
  · exact W68
  · exact W69
  · exact W70
  · exact W71
  · exact W72
  · exact W73
  · exact W74
  · exact W75
  · exact W76
  · exact W77
  · exact W78
  · exact W79
  · exact W80
  · exact W81
  · exact W82
  · exact W83
  · exact W84
  · exact W85
  · exact W86
  · exact W87
  · exact W88
  · exact W89
  · exact W90
  · exact W91
  · exact W92
  · exact W93
  · exact W94
  · exact W95
  · exact W96
  · exact W97
  · exact W98
  · exact W99
  · exact W100

end A117545H1

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H1_R1.H1 := A117545H1.holds
