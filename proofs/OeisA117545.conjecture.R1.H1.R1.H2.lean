import OMAReductions.R_OeisA117545_conjecture_R1_H1_R1

-- Step OeisA117545.conjecture.R1.H1.R1.H2: for 100 < n ≤ 300 some Φ_k(n) with 0 < k ≤ 400 is prime (up to sign).
-- Credit: @NickLeko (claude-code, model unknown)
-- One explicit k per n. The value Φ_k(n) is computed by `cycv`, the recursion
-- Φ_k(x) = (x^k - 1) / ∏_{d ∣ k, d < k} Φ_d(x), proved equal to the cyclotomic polynomial's
-- value via `prod_cyclotomic_eq_X_pow_sub_one`, and evaluated by the kernel. Primality: trial
-- division below 10^5, Lucas' test with a fully factored p - 1 above (binary exponentiation `pm`
-- proved equal to `b ^ e % m`). For n = 243 the only prime value is the 287-digit Φ_175(243);
-- it is certified by the Brillhart–Lehmer–Selfridge cube-root test (factored part F of p - 1
-- with p < F^3), proved here: prime factors of p are 1 mod F, so a composite p would be
-- (1 + uF)(1 + vF), excluded by F + 1 ∤ p and the discriminant c₁² - 4c₂ not being a square.

namespace A117545H2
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

/-- Every prime factor `r` of `p` is `1` modulo the certified factored part of `p - 1`. -/
theorem fpart_dvd (B p a r : ℕ) (L : List (ℕ × ℕ)) (hp : 2 ≤ p) (hbits : p < 2 ^ B)
    (hrp : r.Prime) (hrdvd : r ∣ p)
    (hnd : (L.map Prod.fst).Nodup) (hpr : ∀ x ∈ L, x.1.Prime)
    (hF : (L.map fun x => x.1 ^ x.2).prod ∣ p - 1)
    (h1 : pm p B a (p - 1) = 1)
    (h2 : ∀ x ∈ L, Nat.gcd (pm p B a ((p - 1) / x.1) + (p - 1)) p = 1) :
    (L.map fun x => x.1 ^ x.2).prod ∣ r - 1 := by
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ B := fun k hk => by omega
  have := Fact.mk hrp
  have modr : ∀ k, ((a ^ k % p : ℕ) : ZMod r) = (a : ZMod r) ^ k := by
    intro k
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hrdvd]
  have ha1 : (a : ZMod r) ^ (p - 1) = 1 := by
    rw [← modr, ← pm_eq p B a _ (hlt _ le_rfl), h1, Nat.cast_one]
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
    rw [pm_eq p B a _ (hlt _ (Nat.div_le_self _ _))] at hg
    have hrd : r ∣ a ^ ((p - 1) / x.1) % p + (p - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
      rw [modr, hpow, (ZMod.natCast_eq_zero_iff p r).2 hrdvd]
      ring
    have := Nat.dvd_gcd hrd hrdvd
    rw [hg] at this
    exact hrp.one_lt.ne' (Nat.dvd_one.1 this)
  exact (prod_pow_dvd o L hnd hpr hqo).trans (ZMod.orderOf_dvd_card_sub_one ha0)

/-- The Brillhart–Lehmer–Selfridge cube-root test: a factored part `F` of `p - 1` with
`p < F ^ 3`, `F + 1 ∤ p`, and `c₁² - 4c₂` strictly between `t²` and `(t + 1)²` (or negative), where `p - 1 = c₂F² + c₁F`, `c₁ < F`. -/
theorem bls_cert (B p a F t : ℕ) (L : List (ℕ × ℕ)) (hp : 2 ≤ p) (hbits : p < 2 ^ B)
    (hFL : (L.map fun x => x.1 ^ x.2).prod = F)
    (hnd : (L.map Prod.fst).Nodup) (hpr : ∀ x ∈ L, x.1.Prime)
    (hF : F ∣ p - 1) (hcube : p < F ^ 3) (hF1 : p % (F + 1) ≠ 0)
    (hdisc : ((p - 1) / F % F) ^ 2 < 4 * ((p - 1) / F / F) ∨
      (t ^ 2 < ((p - 1) / F % F) ^ 2 - 4 * ((p - 1) / F / F) ∧
        ((p - 1) / F % F) ^ 2 - 4 * ((p - 1) / F / F) < (t + 1) ^ 2))
    (h1 : pm p B a (p - 1) = 1)
    (h2 : ∀ x ∈ L, Nat.gcd (pm p B a ((p - 1) / x.1) + (p - 1)) p = 1) : p.Prime := by
  have key : ∀ r, r.Prime → r ∣ p → F ∣ r - 1 := fun r hr hrd =>
    hFL ▸ fpart_dvd B p a r L hp hbits hr hrd hnd hpr (hFL ▸ hF) h1 h2
  -- every prime factor is `> F`
  have big : ∀ r, r.Prime → r ∣ p → F + 1 ≤ r := by
    intro r hr hrd
    have := Nat.le_of_dvd (by have := hr.two_le; omega) (key r hr hrd)
    have := hr.two_le; omega
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨s, hs⟩ : r ∣ p := Nat.minFac_dvd p
  have hr1 := big r hr ⟨s, hs⟩
  have hs1 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · interval_cases s
      · omega
      · rw [mul_one] at hs; exact (hnp (hs ▸ hr)).elim
    · exact h
  -- `s` is prime: otherwise `p ≥ (F + 1) ^ 3`
  have hsp : s.Prime := by
    by_contra hsn
    have ht := Nat.minFac_prime (show s ≠ 1 by omega)
    have htd : s.minFac ∣ p := hs ▸ Dvd.dvd.mul_left (Nat.minFac_dvd s) r
    have ht1 := big _ ht htd
    have hsq := Nat.minFac_sq_le_self (by omega) hsn
    have : (F + 1) ^ 3 ≤ p := by
      rw [hs]
      calc (F + 1) ^ 3 = (F + 1) * (F + 1) ^ 2 := by ring
        _ ≤ r * s.minFac ^ 2 := Nat.mul_le_mul hr1 (Nat.pow_le_pow_left ht1 2)
        _ ≤ r * s := Nat.mul_le_mul_left _ hsq
    have : F ^ 3 ≤ (F + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hs1' := big s hsp ⟨r, by rw [hs, mul_comm]⟩
  obtain ⟨u, hu⟩ := key r hr ⟨s, hs⟩
  obtain ⟨v, hv⟩ := key s hsp ⟨r, by rw [hs, mul_comm]⟩
  have hFpos : 0 < F := Nat.pos_of_ne_zero (by rintro rfl; simp at hcube)
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; omega
    · exact h
  have hr' : r = F * u + 1 := by omega
  have hs' : s = F * v + 1 := by omega
  have hp0 : p = F * (u + v + u * v * F) + 1 := by rw [hs, hr', hs']; ring
  have hp1 : p - 1 = F * (u + v + u * v * F) := by omega
  have hq : (p - 1) / F = u + v + u * v * F := by
    rw [hp1, Nat.mul_div_cancel_left _ hFpos]
  -- `u v < F`
  have huv : u * v < F := by
    by_contra h
    push Not at h
    have : F ^ 3 ≤ p - 1 := by
      rw [hp1]
      calc F ^ 3 = F * (F * F) := by ring
        _ ≤ F * (u + v + u * v * F) := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  have hsum : u + v ≤ u * v + 1 := by nlinarith
  rcases Nat.lt_or_ge (u + v) F with hlt | hge
  · have hc1 : (p - 1) / F % F = u + v := by
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hc2 : (p - 1) / F / F = u * v := by
      rw [hq, Nat.add_mul_div_right _ _ hFpos, Nat.div_eq_of_lt hlt, zero_add]
    rw [hc1, hc2] at hdisc
    have sq : ∀ x w : ℕ, ¬ ((x + (x + w)) ^ 2 < 4 * (x * (x + w)) ∨
        (t ^ 2 < (x + (x + w)) ^ 2 - 4 * (x * (x + w)) ∧
          (x + (x + w)) ^ 2 - 4 * (x * (x + w)) < (t + 1) ^ 2)) := by
      intro x w hd
      rw [show (x + (x + w)) ^ 2 = w ^ 2 + 4 * (x * (x + w)) by ring, Nat.add_sub_cancel] at hd
      rcases hd with hd | ⟨ha, hb⟩
      · omega
      · have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 ha
        have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 hb
        omega
    rcases le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact sq u w hdisc
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      apply sq v w
      rwa [show v + w + v = v + (v + w) by ring, show (v + w) * v = v * (v + w) by ring] at hdisc
  · -- `u + v = F` forces `u = 1` or `v = 1`, i.e. `F + 1 ∣ p`
    have h1' : u = 1 ∨ v = 1 := by
      by_contra h
      push Not at h
      have : 2 ≤ u := by omega
      have : 2 ≤ v := by omega
      nlinarith
    apply hF1
    rcases h1' with rfl | rfl
    · rw [hs, hr', mul_one]; exact Nat.mul_mod_right _ _
    · rw [hs, hs', mul_one]; exact Nat.mul_mod_left _ _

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

theorem P239 : Nat.Prime 239 := (isPrimeB_iff _).1 (by decide +kernel)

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

theorem P313 : Nat.Prime 313 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P349 : Nat.Prime 349 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P353 : Nat.Prime 353 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P383 : Nat.Prime 383 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P389 : Nat.Prime 389 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P397 : Nat.Prime 397 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P419 : Nat.Prime 419 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P433 : Nat.Prime 433 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P491 : Nat.Prime 491 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P509 : Nat.Prime 509 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P521 : Nat.Prime 521 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P601 : Nat.Prime 601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P607 : Nat.Prime 607 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P613 : Nat.Prime 613 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P701 : Nat.Prime 701 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P727 : Nat.Prime 727 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P733 : Nat.Prime 733 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P743 : Nat.Prime 743 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P821 : Nat.Prime 821 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P853 : Nat.Prime 853 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P881 : Nat.Prime 881 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P971 : Nat.Prime 971 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P991 : Nat.Prime 991 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1031 : Nat.Prime 1031 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1069 : Nat.Prime 1069 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1093 : Nat.Prime 1093 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1181 : Nat.Prime 1181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1201 : Nat.Prime 1201 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1277 : Nat.Prime 1277 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1321 : Nat.Prime 1321 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1613 : Nat.Prime 1613 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1747 : Nat.Prime 1747 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1777 : Nat.Prime 1777 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1867 : Nat.Prime 1867 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1873 : Nat.Prime 1873 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1879 : Nat.Prime 1879 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P1973 : Nat.Prime 1973 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2053 : Nat.Prime 2053 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2131 : Nat.Prime 2131 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2137 : Nat.Prime 2137 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2293 : Nat.Prime 2293 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2347 : Nat.Prime 2347 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2389 : Nat.Prime 2389 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2473 : Nat.Prime 2473 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2551 : Nat.Prime 2551 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2617 : Nat.Prime 2617 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P2647 : Nat.Prime 2647 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3217 : Nat.Prime 3217 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3571 : Nat.Prime 3571 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P3691 : Nat.Prime 3691 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4153 : Nat.Prime 4153 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4219 : Nat.Prime 4219 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4243 : Nat.Prime 4243 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4447 : Nat.Prime 4447 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4561 : Nat.Prime 4561 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4603 : Nat.Prime 4603 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4969 : Nat.Prime 4969 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P4973 : Nat.Prime 4973 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5153 : Nat.Prime 5153 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P5591 : Nat.Prime 5591 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6229 : Nat.Prime 6229 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P6917 : Nat.Prime 6917 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7187 : Nat.Prime 7187 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7321 : Nat.Prime 7321 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7351 : Nat.Prime 7351 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7673 : Nat.Prime 7673 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P7823 : Nat.Prime 7823 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8009 : Nat.Prime 8009 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8053 : Nat.Prime 8053 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8069 : Nat.Prime 8069 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8161 : Nat.Prime 8161 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8263 : Nat.Prime 8263 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8821 : Nat.Prime 8821 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P8951 : Nat.Prime 8951 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P9601 : Nat.Prime 9601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P10303 : Nat.Prime 10303 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P10513 : Nat.Prime 10513 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P11131 : Nat.Prime 11131 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12097 : Nat.Prime 12097 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12433 : Nat.Prime 12433 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P12583 : Nat.Prime 12583 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13457 : Nat.Prime 13457 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P13807 : Nat.Prime 13807 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14281 : Nat.Prime 14281 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14401 : Nat.Prime 14401 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P14437 : Nat.Prime 14437 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15271 : Nat.Prime 15271 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15313 : Nat.Prime 15313 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15377 : Nat.Prime 15377 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P15877 : Nat.Prime 15877 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P16421 : Nat.Prime 16421 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P17293 : Nat.Prime 17293 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P17957 : Nat.Prime 17957 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P19183 : Nat.Prime 19183 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P19441 : Nat.Prime 19441 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P19801 : Nat.Prime 19801 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P20023 : Nat.Prime 20023 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P20593 : Nat.Prime 20593 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21013 : Nat.Prime 21013 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21317 : Nat.Prime 21317 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P21757 : Nat.Prime 21757 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P22651 : Nat.Prime 22651 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P23563 : Nat.Prime 23563 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P24181 : Nat.Prime 24181 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P24571 : Nat.Prime 24571 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P25147 : Nat.Prime 25147 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P25601 : Nat.Prime 25601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26083 : Nat.Prime 26083 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26227 : Nat.Prime 26227 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26251 : Nat.Prime 26251 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P26407 : Nat.Prime 26407 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P27061 : Nat.Prime 27061 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P28057 : Nat.Prime 28057 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P28393 : Nat.Prime 28393 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P28901 : Nat.Prime 28901 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P30103 : Nat.Prime 30103 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P31153 : Nat.Prime 31153 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P33857 : Nat.Prime 33857 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P35533 : Nat.Prime 35533 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P35911 : Nat.Prime 35911 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P36013 : Nat.Prime 36013 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P37057 : Nat.Prime 37057 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P37813 : Nat.Prime 37813 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P37831 : Nat.Prime 37831 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P41057 : Nat.Prime 41057 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P41413 : Nat.Prime 41413 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P41617 : Nat.Prime 41617 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P42643 : Nat.Prime 42643 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P43891 : Nat.Prime 43891 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P46441 : Nat.Prime 46441 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P47743 : Nat.Prime 47743 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P53593 : Nat.Prime 53593 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P55933 : Nat.Prime 55933 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P60271 : Nat.Prime 60271 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P60763 : Nat.Prime 60763 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P61967 : Nat.Prime 61967 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P67601 : Nat.Prime 67601 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P71023 : Nat.Prime 71023 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P74257 : Nat.Prime 74257 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P78121 : Nat.Prime 78121 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P82657 : Nat.Prime 82657 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P83233 : Nat.Prime 83233 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P84391 : Nat.Prime 84391 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P86143 : Nat.Prime 86143 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P90001 : Nat.Prime 90001 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P92459 : Nat.Prime 92459 := (isPrimeB_iff _).1 (by decide +kernel)

theorem P119101 : Nat.Prime 119101 :=
  lucas_cert 119101 10 [2, 2, 3, 5, 5, 397] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P397)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P143137 : Nat.Prime 143137 :=
  lucas_cert 143137 5 [2, 2, 2, 2, 2, 3, 3, 7, 71] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P71)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P153067 : Nat.Prime 153067 :=
  lucas_cert 153067 2 [2, 3, 97, 263] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P97 | exact P263)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P159431 : Nat.Prime 159431 :=
  lucas_cert 159431 23 [2, 5, 107, 149] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P107 | exact P149)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P217081 : Nat.Prime 217081 :=
  lucas_cert 217081 11 [2, 2, 2, 3, 3, 3, 3, 5, 67] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P67)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P237409 : Nat.Prime 237409 :=
  lucas_cert 237409 11 [2, 2, 2, 2, 2, 3, 2473] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P2473)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P263677 : Nat.Prime 263677 :=
  lucas_cert 263677 2 [2, 2, 3, 7, 43, 73] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P43 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P269167 : Nat.Prime 269167 :=
  lucas_cert 269167 3 [2, 3, 113, 397] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P113 | exact P397)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P301993 : Nat.Prime 301993 :=
  lucas_cert 301993 5 [2, 2, 2, 3, 12583] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P12583)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P319411 : Nat.Prime 319411 :=
  lucas_cert 319411 2 [2, 3, 3, 3, 5, 7, 13, 13] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P357073 : Nat.Prime 357073 :=
  lucas_cert 357073 5 [2, 2, 2, 2, 3, 43, 173] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P43 | exact P173)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P391151 : Nat.Prime 391151 :=
  lucas_cert 391151 13 [2, 5, 5, 7823] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P7823)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P394201 : Nat.Prime 394201 :=
  lucas_cert 394201 7 [2, 2, 2, 3, 3, 3, 5, 5, 73] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P487313 : Nat.Prime 487313 :=
  lucas_cert 487313 3 [2, 2, 2, 2, 7, 19, 229] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P7 | exact P19 | exact P229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P511627 : Nat.Prime 511627 :=
  lucas_cert 511627 2 [2, 3, 71, 1201] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P71 | exact P1201)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1530601 : Nat.Prime 1530601 :=
  lucas_cert 1530601 17 [2, 2, 2, 3, 5, 5, 2551] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P2551)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1968749 : Nat.Prime 1968749 :=
  lucas_cert 1968749 2 [2, 2, 31, 15877] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P31 | exact P15877)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2127857 : Nat.Prime 2127857 :=
  lucas_cert 2127857 5 [2, 2, 2, 2, 17, 7823] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P17 | exact P7823)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8655349 : Nat.Prime 8655349 :=
  lucas_cert 8655349 10 [2, 2, 3, 13, 113, 491] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P13 | exact P113 | exact P491)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P15273509 : Nat.Prime 15273509 :=
  lucas_cert 15273509 2 [2, 2, 613, 6229] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P613 | exact P6229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P22996651 : Nat.Prime 22996651 :=
  lucas_cert 22996651 2 [2, 3, 5, 5, 19, 8069] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P8069)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P33510401 : Nat.Prime 33510401 :=
  lucas_cert 33510401 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 11, 17] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P7 | exact P11 | exact P17)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P47482849 : Nat.Prime 47482849 :=
  lucas_cert 47482849 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 2617] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P2617)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P59274119 : Nat.Prime 59274119 :=
  lucas_cert 59274119 7 [2, 83, 357073] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      all_goals first | exact P2 | exact P83 | exact P357073)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P70173073 : Nat.Prime 70173073 :=
  lucas_cert 70173073 5 [2, 2, 2, 2, 3, 3, 487313] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P487313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P76602853 : Nat.Prime 76602853 :=
  lucas_cert 76602853 2 [2, 2, 3, 3, 2127857] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P2127857)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P115616513 : Nat.Prime 115616513 :=
  lucas_cert 115616513 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 41057] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P11 | exact P41057)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P141146281 : Nat.Prime 141146281 :=
  lucas_cert 141146281 14 [2, 2, 2, 3, 3, 3, 5, 11, 109, 109] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P109)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P149783581 : Nat.Prime 149783581 :=
  lucas_cert 149783581 6 [2, 2, 3, 3, 3, 3, 5, 92459] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P92459)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P212601841 : Nat.Prime 212601841 :=
  lucas_cert 212601841 34 [2, 2, 2, 2, 3, 5, 11, 11, 7321] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P7321)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P223364311 : Nat.Prime 223364311 :=
  lucas_cert 223364311 3 [2, 3, 5, 13, 41, 61, 229] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P41 | exact P61 | exact P229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P231233027 : Nat.Prime 231233027 :=
  lucas_cert 231233027 2 [2, 115616513] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      all_goals first | exact P2 | exact P115616513)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P262209281 : Nat.Prime 262209281 :=
  lucas_cert 262209281 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P127 | exact P1613)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P279086341 : Nat.Prime 279086341 :=
  lucas_cert 279086341 6 [2, 2, 3, 5, 13, 43, 53, 157] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P43 | exact P53 | exact P157)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P303999937 : Nat.Prime 303999937 :=
  lucas_cert 303999937 5 [2, 2, 2, 2, 2, 2, 3, 743, 2131] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P743 | exact P2131)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P310565641 : Nat.Prime 310565641 :=
  lucas_cert 310565641 41 [2, 2, 2, 3, 5, 7, 11, 19, 29, 61] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P19 | exact P29 | exact P61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P329708341 : Nat.Prime 329708341 :=
  lucas_cert 329708341 6 [2, 2, 3, 3, 3, 5, 13, 67, 701] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P67 | exact P701)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P445120421 : Nat.Prime 445120421 :=
  lucas_cert 445120421 2 [2, 2, 5, 29, 73, 10513] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P29 | exact P73 | exact P10513)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P603727801 : Nat.Prime 603727801 :=
  lucas_cert 603727801 11 [2, 2, 2, 3, 5, 5, 13, 17, 29, 157] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P17 | exact P29 | exact P157)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P883050313 : Nat.Prime 883050313 :=
  lucas_cert 883050313 5 [2, 2, 2, 3, 17, 103, 21013] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P17 | exact P103 | exact P21013)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P943280801 : Nat.Prime 943280801 :=
  lucas_cert 943280801 3 [2, 2, 2, 2, 2, 5, 5, 7, 11, 15313] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P7 | exact P11 | exact P15313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1121479633 : Nat.Prime 1121479633 :=
  lucas_cert 1121479633 20 [2, 2, 2, 2, 3, 3, 7, 13, 23, 61, 61] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P23 | exact P61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1171316401 : Nat.Prime 1171316401 :=
  lucas_cert 1171316401 11 [2, 2, 2, 2, 3, 5, 5, 23, 31, 37, 37] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P23 | exact P31 | exact P37)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1387398163 : Nat.Prime 1387398163 :=
  lucas_cert 1387398163 3 [2, 3, 231233027] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P231233027)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1710287119 : Nat.Prime 1710287119 :=
  lucas_cert 1710287119 7 [2, 3, 3, 353, 269167] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P353 | exact P269167)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1880816081 : Nat.Prime 1880816081 :=
  lucas_cert 1880816081 3 [2, 2, 2, 2, 5, 11, 13, 17, 19, 509] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P11 | exact P13 | exact P17 | exact P19 | exact P509)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2342560001 : Nat.Prime 2342560001 :=
  lucas_cert 2342560001 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 11, 11, 11, 11] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2461933381 : Nat.Prime 2461933381 :=
  lucas_cert 2461933381 2 [2, 2, 3, 5, 37, 223, 4973] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P37 | exact P223 | exact P4973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2562840001 : Nat.Prime 2562840001 :=
  lucas_cert 2562840001 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 7, 113] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P113)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2666986681 : Nat.Prime 2666986681 :=
  lucas_cert 2666986681 11 [2, 2, 2, 3, 5, 19, 227, 5153] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P227 | exact P5153)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2750006041 : Nat.Prime 2750006041 :=
  lucas_cert 2750006041 7 [2, 2, 2, 3, 5, 19, 23, 229, 229] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P23 | exact P229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3276517921 : Nat.Prime 3276517921 :=
  lucas_cert 3276517921 19 [2, 2, 2, 2, 2, 3, 5, 13, 13, 13, 13, 239] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P239)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3544475761 : Nat.Prime 3544475761 :=
  lucas_cert 3544475761 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 7, 61, 61] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3782742017 : Nat.Prime 3782742017 :=
  lucas_cert 3782742017 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 31, 31, 31] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3859624501 : Nat.Prime 3859624501 :=
  lucas_cert 3859624501 13 [2, 2, 3, 5, 5, 5, 29, 83, 1069] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P29 | exact P83 | exact P1069)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3953375501 : Nat.Prime 3953375501 :=
  lucas_cert 3953375501 19 [2, 2, 5, 5, 5, 17, 17, 109, 251] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P17 | exact P109 | exact P251)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4081021561 : Nat.Prime 4081021561 :=
  lucas_cert 4081021561 17 [2, 2, 2, 3, 3, 5, 7, 11, 23, 37, 173] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P23 | exact P37 | exact P173)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4178766091 : Nat.Prime 4178766091 :=
  lucas_cert 4178766091 2 [2, 3, 5, 17, 127, 149, 433] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P17 | exact P127 | exact P149 | exact P433)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4244897281 : Nat.Prime 4244897281 :=
  lucas_cert 4244897281 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 17, 41, 61] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P17 | exact P41 | exact P61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4345561601 : Nat.Prime 4345561601 :=
  lucas_cert 4345561601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 257, 1321] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P257 | exact P1321)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4640402521 : Nat.Prime 4640402521 :=
  lucas_cert 4640402521 7 [2, 2, 2, 3, 3, 3, 3, 5, 13, 29, 29, 131] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P29 | exact P131)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4802611441 : Nat.Prime 4802611441 :=
  lucas_cert 4802611441 29 [2, 2, 2, 2, 3, 5, 11, 263, 6917] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P263 | exact P6917)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4950230741 : Nat.Prime 4950230741 :=
  lucas_cert 4950230741 3 [2, 2, 5, 7, 13, 19, 37, 53, 73] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P7 | exact P13 | exact P19 | exact P37 | exact P53 | exact P73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5236041961 : Nat.Prime 5236041961 :=
  lucas_cert 5236041961 11 [2, 2, 2, 3, 3, 3, 5, 67, 269, 269] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P67 | exact P269)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5549114897 : Nat.Prime 5549114897 :=
  lucas_cert 5549114897 3 [2, 2, 2, 2, 13, 1747, 15271] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P13 | exact P1747 | exact P15271)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5657051951 : Nat.Prime 5657051951 :=
  lucas_cert 5657051951 17 [2, 5, 5, 11, 137, 193, 389] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P11 | exact P137 | exact P193 | exact P389)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5740013401 : Nat.Prime 5740013401 :=
  lucas_cert 5740013401 7 [2, 2, 2, 3, 5, 5, 11, 23, 37813] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P23 | exact P37813)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P5908670381 : Nat.Prime 5908670381 :=
  lucas_cert 5908670381 2 [2, 2, 5, 139, 277, 7673] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P139 | exact P277 | exact P7673)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6620731261 : Nat.Prime 6620731261 :=
  lucas_cert 6620731261 2 [2, 2, 3, 5, 11, 13, 17, 19, 2389] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P13 | exact P17 | exact P19 | exact P2389)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P6667273471 : Nat.Prime 6667273471 :=
  lucas_cert 6667273471 6 [2, 3, 5, 11, 13, 19, 157, 521] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P13 | exact P19 | exact P157 | exact P521)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7676563457 : Nat.Prime 7676563457 :=
  lucas_cert 7676563457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 37, 37, 37] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P37)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7754717521 : Nat.Prime 7754717521 :=
  lucas_cert 7754717521 17 [2, 2, 2, 2, 3, 3, 3, 5, 11, 37, 8821] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P37 | exact P8821)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P7992449401 : Nat.Prime 7992449401 :=
  lucas_cert 7992449401 7 [2, 2, 2, 3, 5, 5, 13, 13, 23, 23, 149] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P23 | exact P149)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P61070817601 : Nat.Prime 61070817601 :=
  lucas_cert 61070817601 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 13, 139, 2347] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P139 | exact P2347)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2098303812601 : Nat.Prime 2098303812601 :=
  lucas_cert 2098303812601 11 [2, 2, 2, 3, 5, 5, 59, 59274119] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P59 | exact P59274119)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2333350772341 : Nat.Prime 2333350772341 :=
  lucas_cert 2333350772341 31 [2, 2, 3, 5, 7, 23, 29, 1873, 4447] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P23 | exact P29 | exact P1873 | exact P4447)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8897836752781 : Nat.Prime 8897836752781 :=
  lucas_cert 8897836752781 2 [2, 2, 3, 5, 59, 16421, 153067] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P59 | exact P16421 | exact P153067)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P11016462577051 : Nat.Prime 11016462577051 :=
  lucas_cert 11016462577051 2 [2, 3, 3, 5, 5, 7, 31, 103, 149, 7351] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P31 | exact P103 | exact P149 | exact P7351)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P16157823282721 : Nat.Prime 16157823282721 :=
  lucas_cert 16157823282721 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 37, 53, 53, 53, 97] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P37 | exact P53 | exact P97)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P25002115044733 : Nat.Prime 25002115044733 :=
  lucas_cert 25002115044733 2 [2, 2, 3, 3, 3, 3, 3, 3, 7, 19, 19, 19, 43, 4153] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P19 | exact P43 | exact P4153)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P41631195371767 : Nat.Prime 41631195371767 :=
  lucas_cert 41631195371767 3 [2, 3, 7, 11, 13, 17, 31, 2647, 4969] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P11 | exact P13 | exact P17 | exact P31 | exact P2647 | exact P4969)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P48551233240513 : Nat.Prime 48551233240513 :=
  lucas_cert 48551233240513 29 [2, 2, 2, 2, 2, 2, 3, 3, 191, 191, 191, 12097] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P191 | exact P12097)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P117037014538627 : Nat.Prime 117037014538627 :=
  lucas_cert 117037014538627 3 [2, 3, 3, 7, 13, 17, 19, 37, 43, 163, 853] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P17 | exact P19 | exact P37 | exact P43 | exact P163 | exact P853)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P169145005496461 : Nat.Prime 169145005496461 :=
  lucas_cert 169145005496461 6 [2, 2, 3, 5, 7, 19, 47, 59, 127, 139, 433] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P19 | exact P47 | exact P59 | exact P127 | exact P139 | exact P433)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P396109924202611 : Nat.Prime 396109924202611 :=
  lucas_cert 396109924202611 11 [2, 3, 3, 3, 3, 5, 271, 271, 271, 24571] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P271 | exact P24571)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P490563386242441 : Nat.Prime 490563386242441 :=
  lucas_cert 490563386242441 13 [2, 2, 2, 3, 5, 7, 109, 281, 727, 26227] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P109 | exact P281 | exact P727 | exact P26227)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P589824581036191 : Nat.Prime 589824581036191 :=
  lucas_cert 589824581036191 12 [2, 3, 5, 37, 383, 1387398163] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P37 | exact P383 | exact P1387398163)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P697979488493827 : Nat.Prime 697979488493827 :=
  lucas_cert 697979488493827 3 [2, 3, 3, 3, 3, 7, 11, 67, 149, 1321, 4243] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P11 | exact P67 | exact P149 | exact P1321 | exact P4243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2936286128417731 : Nat.Prime 2936286128417731 :=
  lucas_cert 2936286128417731 19 [2, 3, 5, 11, 8897836752781] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P8897836752781)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P17181861667239601 : Nat.Prime 17181861667239601 :=
  lucas_cert 17181861667239601 7 [2, 2, 2, 2, 3, 3, 3, 5, 5, 53, 107, 107, 107, 107, 229] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P53 | exact P107 | exact P229)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P36764961690006289 : Nat.Prime 36764961690006289 :=
  lucas_cert 36764961690006289 14 [2, 2, 2, 2, 3, 3, 8053, 61967, 511627] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P8053 | exact P61967 | exact P511627)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P51963194757316081 : Nat.Prime 51963194757316081 :=
  lucas_cert 51963194757316081 19 [2, 2, 2, 2, 3, 5, 7, 17, 31, 41, 61, 89, 263677] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P17 | exact P31 | exact P41 | exact P61 | exact P89 | exact P263677)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P60081451169922001 : Nat.Prime 60081451169922001 :=
  lucas_cert 60081451169922001 22 [2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 31, 601, 1968749] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P31 | exact P601 | exact P1968749)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P441179540280075469 : Nat.Prime 441179540280075469 :=
  lucas_cert 441179540280075469 2 [2, 2, 3, 36764961690006289] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P36764961690006289)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1151901497068423921 : Nat.Prime 1151901497068423921 :=
  lucas_cert 1151901497068423921 22 [2, 2, 2, 2, 3, 3, 5, 7, 13, 181, 181, 1777, 301993] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P181 | exact P1777 | exact P301993)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1487319446744617201 : Nat.Prime 1487319446744617201 :=
  lucas_cert 1487319446744617201 23 [2, 2, 2, 2, 3, 5, 5, 11, 13, 17, 31, 47, 181, 269, 7187] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P13 | exact P17 | exact P31 | exact P47 | exact P181 | exact P269 | exact P7187)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1559555708812695313 : Nat.Prime 1559555708812695313 :=
  lucas_cert 1559555708812695313 5 [2, 2, 2, 2, 3, 17, 103, 21013, 883050313] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P17 | exact P103 | exact P21013 | exact P883050313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2459374189984879201 : Nat.Prime 2459374189984879201 :=
  lucas_cert 2459374189984879201 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 199, 199, 199, 199, 19801] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P11 | exact P199 | exact P19801)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2758390168567407151 : Nat.Prime 2758390168567407151 :=
  lucas_cert 2758390168567407151 3 [2, 3, 5, 5, 7, 29, 37, 43, 67, 101, 1031, 8161] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P29 | exact P37 | exact P43 | exact P67 | exact P101 | exact P1031 | exact P8161)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4236788916445091761 : Nat.Prime 4236788916445091761 :=
  lucas_cert 4236788916445091761 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 53, 71, 71, 71, 71, 107, 349] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P53 | exact P71 | exact P107 | exact P349)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P4894089763731084001 : Nat.Prime 4894089763731084001 :=
  lucas_cert 4894089763731084001 22 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 17, 31, 109, 277, 419, 971] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P17 | exact P31 | exact P109 | exact P277 | exact P419 | exact P971)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P8649270237608151841 : Nat.Prime 8649270237608151841 :=
  lucas_cert 8649270237608151841 11 [2, 2, 2, 2, 2, 3, 3, 5, 13, 29, 61, 79, 89, 233, 159431] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P13 | exact P29 | exact P61 | exact P79 | exact P89 | exact P233 | exact P159431)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P20248745063943374161 : Nat.Prime 20248745063943374161 :=
  lucas_cert 20248745063943374161 22 [2, 2, 2, 2, 3, 5, 7, 7, 7, 7, 13, 17, 37, 37, 37, 37, 43, 1973] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P17 | exact P37 | exact P43 | exact P1973)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P40997198072299574641 : Nat.Prime 40997198072299574641 :=
  lucas_cert 40997198072299574641 19 [2, 2, 2, 2, 3, 5, 47, 71, 283, 1867, 8009, 12097] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P47 | exact P71 | exact P283 | exact P1867 | exact P8009 | exact P12097)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P2346320474383711003267 : Nat.Prime 2346320474383711003267 :=
  lucas_cert 2346320474383711003267 2 [2, 3, 11, 23, 71, 101, 137, 881, 5591, 319411] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P11 | exact P23 | exact P71 | exact P101 | exact P137 | exact P881 | exact P5591 | exact P319411)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3416516508195339882861023497 : Nat.Prime 3416516508195339882861023497 :=
  lucas_cert 3416516508195339882861023497 37 [2, 2, 2, 3, 3, 3, 7, 7, 11, 13, 19, 61, 197, 197, 211, 2053, 3217, 36013] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P11 | exact P13 | exact P19 | exact P61 | exact P197 | exact P211 | exact P2053 | exact P3217 | exact P36013)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9268083170677055675093747311 : Nat.Prime 9268083170677055675093747311 :=
  lucas_cert 9268083170677055675093747311 11 [2, 3, 3, 5, 7, 7, 7, 43, 71, 107, 313, 2936286128417731] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P43 | exact P71 | exact P107 | exact P313 | exact P2936286128417731)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P38388136780797099494125767841 : Nat.Prime 38388136780797099494125767841 :=
  lucas_cert 38388136780797099494125767841 23 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 241, 241, 1093, 8263, 19441, 237409] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P13 | exact P241 | exact P1093 | exact P8263 | exact P19441 | exact P237409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P1719123581448138027562643544243028633 : Nat.Prime 1719123581448138027562643544243028633 :=
  lucas_cert 1719123581448138027562643544243028633 5 [2, 2, 2, 3, 3, 7, 13, 19, 79, 103, 127, 3571, 14437, 25147, 217081, 47482849] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P7 | exact P13 | exact P19 | exact P79 | exact P103 | exact P127 | exact P3571 | exact P14437 | exact P25147 | exact P217081 | exact P47482849)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P9728856030052409345441917701015540001 : Nat.Prime 9728856030052409345441917701015540001 :=
  lucas_cert 9728856030052409345441917701015540001 19 [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 17, 41, 41, 41, 41, 103, 21013, 1559555708812695313] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P17 | exact P41 | exact P103 | exact P21013 | exact P1559555708812695313)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P3300858755870761330802332018946952560321 : Nat.Prime 3300858755870761330802332018946952560321 :=
  lucas_cert 3300858755870761330802332018946952560321 7 [2, 2, 2, 2, 2, 2, 5, 17, 37, 53, 59, 113, 821, 33510401, 303999937, 5549114897] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P5 | exact P17 | exact P37 | exact P53 | exact P59 | exact P113 | exact P821 | exact P33510401 | exact P303999937 | exact P5549114897)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P35792133474583554973841412894654212574781 : Nat.Prime 35792133474583554973841412894654212574781 :=
  lucas_cert 35792133474583554973841412894654212574781 6 [2, 2, 3, 3, 3, 3, 5, 7, 13, 19, 43, 127, 179, 3691, 4603, 143137, 70173073, 76602853] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P19 | exact P43 | exact P127 | exact P179 | exact P3691 | exact P4603 | exact P143137 | exact P70173073 | exact P76602853)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P286766907934000005344533511826140260681801 : Nat.Prime 286766907934000005344533511826140260681801 :=
  lucas_cert 286766907934000005344533511826140260681801 7 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 19, 37, 67, 67, 67, 67, 67, 67, 67, 67, 67, 73, 163, 2137, 149783581] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P19 | exact P37 | exact P67 | exact P73 | exact P163 | exact P2137 | exact P149783581)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18788077485006177059187404270829744210862854254401 : Nat.Prime 18788077485006177059187404270829744210862854254401 :=
  lucas_cert 18788077485006177059187404270829744210862854254401 31 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 13, 19, 23, 97, 113, 113, 113, 733, 991, 1277, 2293, 4219, 15273509, 1710287119] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P19 | exact P23 | exact P97 | exact P113 | exact P733 | exact P991 | exact P1277 | exact P2293 | exact P4219 | exact P15273509 | exact P1710287119)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P60642762024776630618548144033976511585264903474210444721 : Nat.Prime 60642762024776630618548144033976511585264903474210444721 :=
  lucas_cert 60642762024776630618548144033976511585264903474210444721 29 [2, 2, 2, 2, 3, 3, 5, 7, 13, 31, 37, 53, 73, 113, 197, 211, 211, 211, 229, 607, 1879, 8655349, 441179540280075469] (by norm_num) (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P13 | exact P31 | exact P37 | exact P53 | exact P73 | exact P113 | exact P197 | exact P211 | exact P229 | exact P607 | exact P1879 | exact P8655349 | exact P441179540280075469)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem P18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 : Nat.Prime 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 :=
  bls_cert 1024 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 17 753305339346986924946243905845658113105143046704700967792360067415543476823737124571037808112114121570982359360645379183050000 747994909445092937117761489644951834249351503976593439806127074487503633804232077318938380892971609169738278357170954258105110 [(2, 4), (3, 25), (5, 5), (7, 1), (11, 2), (13, 1), (31, 1), (61, 1), (101, 1), (151, 1), (227, 1), (271, 1), (601, 1), (1181, 1), (2551, 1), (4561, 1), (8951, 1), (9601, 1), (26251, 1), (119101, 1), (391151, 1), (394201, 1), (1530601, 1), (22996651, 1), (61070817601, 1), (2098303812601, 1), (589824581036191, 1)] (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact P2 | exact P3 | exact P5 | exact P7 | exact P11 | exact P13 | exact P31 | exact P61 | exact P101 | exact P151 | exact P227 | exact P271 | exact P601 | exact P1181 | exact P2551 | exact P4561 | exact P8951 | exact P9601 | exact P26251 | exact P119101 | exact P391151 | exact P394201 | exact P1530601 | exact P22996651 | exact P61070817601 | exact P2098303812601 | exact P589824581036191)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem W101 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((101 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((101 : ℕ) : ℤ) 3 3).natAbs = 10303 by decide +kernel]
    exact P10303⟩

theorem W102 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((102 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((102 : ℕ) : ℤ) 1 1).natAbs = 101 by decide +kernel]
    exact P101⟩

theorem W103 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((103 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨19, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 19 19 (by norm_num) le_rfl,
      show (cycv ((103 : ℕ) : ℤ) 19 19).natAbs = 1719123581448138027562643544243028633 by decide +kernel]
    exact P1719123581448138027562643544243028633⟩

theorem W104 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((104 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((104 : ℕ) : ℤ) 1 1).natAbs = 103 by decide +kernel]
    exact P103⟩

theorem W105 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((105 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((105 : ℕ) : ℤ) 3 3).natAbs = 11131 by decide +kernel]
    exact P11131⟩

theorem W106 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((106 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((106 : ℕ) : ℤ) 2 2).natAbs = 107 by decide +kernel]
    exact P107⟩

theorem W107 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((107 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨24, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 24 24 (by norm_num) le_rfl,
      show (cycv ((107 : ℕ) : ℤ) 24 24).natAbs = 17181861667239601 by decide +kernel]
    exact P17181861667239601⟩

theorem W108 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((108 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((108 : ℕ) : ℤ) 1 1).natAbs = 107 by decide +kernel]
    exact P107⟩

theorem W109 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((109 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((109 : ℕ) : ℤ) 12 12).natAbs = 141146281 by decide +kernel]
    exact P141146281⟩

theorem W110 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((110 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((110 : ℕ) : ℤ) 1 1).natAbs = 109 by decide +kernel]
    exact P109⟩

theorem W111 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((111 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((111 : ℕ) : ℤ) 3 3).natAbs = 12433 by decide +kernel]
    exact P12433⟩

theorem W112 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((112 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((112 : ℕ) : ℤ) 2 2).natAbs = 113 by decide +kernel]
    exact P113⟩

theorem W113 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((113 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨45, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 45 45 (by norm_num) le_rfl,
      show (cycv ((113 : ℕ) : ℤ) 45 45).natAbs = 18788077485006177059187404270829744210862854254401 by decide +kernel]
    exact P18788077485006177059187404270829744210862854254401⟩

theorem W114 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((114 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((114 : ℕ) : ℤ) 1 1).natAbs = 113 by decide +kernel]
    exact P113⟩

theorem W115 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((115 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((115 : ℕ) : ℤ) 7 7).natAbs = 2333350772341 by decide +kernel]
    exact P2333350772341⟩

theorem W116 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((116 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((116 : ℕ) : ℤ) 4 4).natAbs = 13457 by decide +kernel]
    exact P13457⟩

theorem W117 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((117 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((117 : ℕ) : ℤ) 3 3).natAbs = 13807 by decide +kernel]
    exact P13807⟩

theorem W118 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((118 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((118 : ℕ) : ℤ) 6 6).natAbs = 13807 by decide +kernel]
    exact P13807⟩

theorem W119 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((119 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((119 : ℕ) : ℤ) 3 3).natAbs = 14281 by decide +kernel]
    exact P14281⟩

theorem W120 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((120 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((120 : ℕ) : ℤ) 4 4).natAbs = 14401 by decide +kernel]
    exact P14401⟩

theorem W121 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((121 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((121 : ℕ) : ℤ) 10 10).natAbs = 212601841 by decide +kernel]
    exact P212601841⟩

theorem W122 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((122 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((122 : ℕ) : ℤ) 5 5).natAbs = 223364311 by decide +kernel]
    exact P223364311⟩

theorem W123 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((123 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((123 : ℕ) : ℤ) 15 15).natAbs = 51963194757316081 by decide +kernel]
    exact P51963194757316081⟩

theorem W124 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((124 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((124 : ℕ) : ℤ) 4 4).natAbs = 15377 by decide +kernel]
    exact P15377⟩

theorem W125 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((125 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨30, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 30 30 (by norm_num) le_rfl,
      show (cycv ((125 : ℕ) : ℤ) 30 30).natAbs = 60081451169922001 by decide +kernel]
    exact P60081451169922001⟩

theorem W126 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((126 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((126 : ℕ) : ℤ) 2 2).natAbs = 127 by decide +kernel]
    exact P127⟩

theorem W127 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((127 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((127 : ℕ) : ℤ) 5 5).natAbs = 262209281 by decide +kernel]
    exact P262209281⟩

theorem W128 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((128 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((128 : ℕ) : ℤ) 1 1).natAbs = 127 by decide +kernel]
    exact P127⟩

theorem W129 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((129 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((129 : ℕ) : ℤ) 5 5).natAbs = 279086341 by decide +kernel]
    exact P279086341⟩

theorem W130 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((130 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((130 : ℕ) : ℤ) 2 2).natAbs = 131 by decide +kernel]
    exact P131⟩

theorem W131 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((131 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((131 : ℕ) : ℤ) 3 3).natAbs = 17293 by decide +kernel]
    exact P17293⟩

theorem W132 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((132 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((132 : ℕ) : ℤ) 1 1).natAbs = 131 by decide +kernel]
    exact P131⟩

theorem W133 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((133 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((133 : ℕ) : ℤ) 10 10).natAbs = 310565641 by decide +kernel]
    exact P310565641⟩

theorem W134 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((134 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((134 : ℕ) : ℤ) 4 4).natAbs = 17957 by decide +kernel]
    exact P17957⟩

theorem W135 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((135 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((135 : ℕ) : ℤ) 10 10).natAbs = 329708341 by decide +kernel]
    exact P329708341⟩

theorem W136 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((136 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((136 : ℕ) : ℤ) 2 2).natAbs = 137 by decide +kernel]
    exact P137⟩

theorem W137 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((137 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨11, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 11 11 (by norm_num) le_rfl,
      show (cycv ((137 : ℕ) : ℤ) 11 11).natAbs = 2346320474383711003267 by decide +kernel]
    exact P2346320474383711003267⟩

theorem W138 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((138 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((138 : ℕ) : ℤ) 1 1).natAbs = 137 by decide +kernel]
    exact P137⟩

theorem W139 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((139 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((139 : ℕ) : ℤ) 6 6).natAbs = 19183 by decide +kernel]
    exact P19183⟩

theorem W140 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((140 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((140 : ℕ) : ℤ) 1 1).natAbs = 139 by decide +kernel]
    exact P139⟩

theorem W141 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((141 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((141 : ℕ) : ℤ) 3 3).natAbs = 20023 by decide +kernel]
    exact P20023⟩

theorem W142 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((142 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((142 : ℕ) : ℤ) 6 6).natAbs = 20023 by decide +kernel]
    exact P20023⟩

theorem W143 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((143 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((143 : ℕ) : ℤ) 3 3).natAbs = 20593 by decide +kernel]
    exact P20593⟩

theorem W144 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((144 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((144 : ℕ) : ℤ) 6 6).natAbs = 20593 by decide +kernel]
    exact P20593⟩

theorem W145 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((145 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((145 : ℕ) : ℤ) 5 5).natAbs = 445120421 by decide +kernel]
    exact P445120421⟩

theorem W146 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((146 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((146 : ℕ) : ℤ) 4 4).natAbs = 21317 by decide +kernel]
    exact P21317⟩

theorem W147 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((147 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((147 : ℕ) : ℤ) 3 3).natAbs = 21757 by decide +kernel]
    exact P21757⟩

theorem W148 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((148 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((148 : ℕ) : ℤ) 2 2).natAbs = 149 by decide +kernel]
    exact P149⟩

theorem W149 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((149 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((149 : ℕ) : ℤ) 7 7).natAbs = 11016462577051 by decide +kernel]
    exact P11016462577051⟩

theorem W150 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((150 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((150 : ℕ) : ℤ) 1 1).natAbs = 149 by decide +kernel]
    exact P149⟩

theorem W151 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((151 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((151 : ℕ) : ℤ) 6 6).natAbs = 22651 by decide +kernel]
    exact P22651⟩

theorem W152 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((152 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((152 : ℕ) : ℤ) 1 1).natAbs = 151 by decide +kernel]
    exact P151⟩

theorem W153 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((153 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((153 : ℕ) : ℤ) 3 3).natAbs = 23563 by decide +kernel]
    exact P23563⟩

theorem W154 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((154 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((154 : ℕ) : ℤ) 6 6).natAbs = 23563 by decide +kernel]
    exact P23563⟩

theorem W155 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((155 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((155 : ℕ) : ℤ) 3 3).natAbs = 24181 by decide +kernel]
    exact P24181⟩

theorem W156 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((156 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((156 : ℕ) : ℤ) 2 2).natAbs = 157 by decide +kernel]
    exact P157⟩

theorem W157 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((157 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((157 : ℕ) : ℤ) 10 10).natAbs = 603727801 by decide +kernel]
    exact P603727801⟩

theorem W158 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((158 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((158 : ℕ) : ℤ) 1 1).natAbs = 157 by decide +kernel]
    exact P157⟩

theorem W159 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((159 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨9, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 9 9 (by norm_num) le_rfl,
      show (cycv ((159 : ℕ) : ℤ) 9 9).natAbs = 16157823282721 by decide +kernel]
    exact P16157823282721⟩

theorem W160 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((160 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((160 : ℕ) : ℤ) 4 4).natAbs = 25601 by decide +kernel]
    exact P25601⟩

theorem W161 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((161 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((161 : ℕ) : ℤ) 3 3).natAbs = 26083 by decide +kernel]
    exact P26083⟩

theorem W162 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((162 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((162 : ℕ) : ℤ) 2 2).natAbs = 163 by decide +kernel]
    exact P163⟩

theorem W163 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((163 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((163 : ℕ) : ℤ) 6 6).natAbs = 26407 by decide +kernel]
    exact P26407⟩

theorem W164 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((164 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((164 : ℕ) : ℤ) 1 1).natAbs = 163 by decide +kernel]
    exact P163⟩

theorem W165 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((165 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((165 : ℕ) : ℤ) 6 6).natAbs = 27061 by decide +kernel]
    exact P27061⟩

theorem W166 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((166 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((166 : ℕ) : ℤ) 2 2).natAbs = 167 by decide +kernel]
    exact P167⟩

theorem W167 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((167 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((167 : ℕ) : ℤ) 3 3).natAbs = 28057 by decide +kernel]
    exact P28057⟩

theorem W168 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((168 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((168 : ℕ) : ℤ) 1 1).natAbs = 167 by decide +kernel]
    exact P167⟩

theorem W169 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((169 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((169 : ℕ) : ℤ) 6 6).natAbs = 28393 by decide +kernel]
    exact P28393⟩

theorem W170 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((170 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((170 : ℕ) : ℤ) 4 4).natAbs = 28901 by decide +kernel]
    exact P28901⟩

theorem W171 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((171 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨9, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 9 9 (by norm_num) le_rfl,
      show (cycv ((171 : ℕ) : ℤ) 9 9).natAbs = 25002115044733 by decide +kernel]
    exact P25002115044733⟩

theorem W172 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((172 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((172 : ℕ) : ℤ) 2 2).natAbs = 173 by decide +kernel]
    exact P173⟩

theorem W173 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((173 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((173 : ℕ) : ℤ) 3 3).natAbs = 30103 by decide +kernel]
    exact P30103⟩

theorem W174 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((174 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((174 : ℕ) : ℤ) 1 1).natAbs = 173 by decide +kernel]
    exact P173⟩

theorem W175 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((175 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((175 : ℕ) : ℤ) 5 5).natAbs = 943280801 by decide +kernel]
    exact P943280801⟩

theorem W176 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((176 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((176 : ℕ) : ℤ) 3 3).natAbs = 31153 by decide +kernel]
    exact P31153⟩

theorem W177 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((177 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((177 : ℕ) : ℤ) 6 6).natAbs = 31153 by decide +kernel]
    exact P31153⟩

theorem W178 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((178 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((178 : ℕ) : ℤ) 2 2).natAbs = 179 by decide +kernel]
    exact P179⟩

theorem W179 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((179 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨19, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 19 19 (by norm_num) le_rfl,
      show (cycv ((179 : ℕ) : ℤ) 19 19).natAbs = 35792133474583554973841412894654212574781 by decide +kernel]
    exact P35792133474583554973841412894654212574781⟩

theorem W180 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((180 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((180 : ℕ) : ℤ) 1 1).natAbs = 179 by decide +kernel]
    exact P179⟩

theorem W181 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((181 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨20, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 20 20 (by norm_num) le_rfl,
      show (cycv ((181 : ℕ) : ℤ) 20 20).natAbs = 1151901497068423921 by decide +kernel]
    exact P1151901497068423921⟩

theorem W182 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((182 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((182 : ℕ) : ℤ) 1 1).natAbs = 181 by decide +kernel]
    exact P181⟩

theorem W183 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((183 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((183 : ℕ) : ℤ) 12 12).natAbs = 1121479633 by decide +kernel]
    exact P1121479633⟩

theorem W184 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((184 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((184 : ℕ) : ℤ) 4 4).natAbs = 33857 by decide +kernel]
    exact P33857⟩

theorem W185 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((185 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((185 : ℕ) : ℤ) 12 12).natAbs = 1171316401 by decide +kernel]
    exact P1171316401⟩

theorem W186 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((186 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((186 : ℕ) : ℤ) 7 7).natAbs = 41631195371767 by decide +kernel]
    exact P41631195371767⟩

theorem W187 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((187 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((187 : ℕ) : ℤ) 15 15).natAbs = 1487319446744617201 by decide +kernel]
    exact P1487319446744617201⟩

theorem W188 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((188 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((188 : ℕ) : ℤ) 3 3).natAbs = 35533 by decide +kernel]
    exact P35533⟩

theorem W189 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((189 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((189 : ℕ) : ℤ) 3 3).natAbs = 35911 by decide +kernel]
    exact P35911⟩

theorem W190 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((190 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((190 : ℕ) : ℤ) 2 2).natAbs = 191 by decide +kernel]
    exact P191⟩

theorem W191 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((191 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨9, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 9 9 (by norm_num) le_rfl,
      show (cycv ((191 : ℕ) : ℤ) 9 9).natAbs = 48551233240513 by decide +kernel]
    exact P48551233240513⟩

theorem W192 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((192 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((192 : ℕ) : ℤ) 1 1).natAbs = 191 by decide +kernel]
    exact P191⟩

theorem W193 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((193 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((193 : ℕ) : ℤ) 6 6).natAbs = 37057 by decide +kernel]
    exact P37057⟩

theorem W194 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((194 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((194 : ℕ) : ℤ) 1 1).natAbs = 193 by decide +kernel]
    exact P193⟩

theorem W195 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((195 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((195 : ℕ) : ℤ) 6 6).natAbs = 37831 by decide +kernel]
    exact P37831⟩

theorem W196 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((196 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((196 : ℕ) : ℤ) 2 2).natAbs = 197 by decide +kernel]
    exact P197⟩

theorem W197 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((197 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨28, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 28 28 (by norm_num) le_rfl,
      show (cycv ((197 : ℕ) : ℤ) 28 28).natAbs = 3416516508195339882861023497 by decide +kernel]
    exact P3416516508195339882861023497⟩

theorem W198 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((198 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((198 : ℕ) : ℤ) 1 1).natAbs = 197 by decide +kernel]
    exact P197⟩

theorem W199 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((199 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨24, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 24 24 (by norm_num) le_rfl,
      show (cycv ((199 : ℕ) : ℤ) 24 24).natAbs = 2459374189984879201 by decide +kernel]
    exact P2459374189984879201⟩

theorem W200 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((200 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((200 : ℕ) : ℤ) 1 1).natAbs = 199 by decide +kernel]
    exact P199⟩

theorem W201 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((201 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨54, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 54 54 (by norm_num) le_rfl,
      show (cycv ((201 : ℕ) : ℤ) 54 54).natAbs = 286766907934000005344533511826140260681801 by decide +kernel]
    exact P286766907934000005344533511826140260681801⟩

theorem W202 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((202 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((202 : ℕ) : ℤ) 15 15).natAbs = 2758390168567407151 by decide +kernel]
    exact P2758390168567407151⟩

theorem W203 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((203 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((203 : ℕ) : ℤ) 3 3).natAbs = 41413 by decide +kernel]
    exact P41413⟩

theorem W204 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((204 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((204 : ℕ) : ℤ) 4 4).natAbs = 41617 by decide +kernel]
    exact P41617⟩

theorem W205 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((205 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨40, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 40 40 (by norm_num) le_rfl,
      show (cycv ((205 : ℕ) : ℤ) 40 40).natAbs = 9728856030052409345441917701015540001 by decide +kernel]
    exact P9728856030052409345441917701015540001⟩

theorem W206 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((206 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((206 : ℕ) : ℤ) 3 3).natAbs = 42643 by decide +kernel]
    exact P42643⟩

theorem W207 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((207 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((207 : ℕ) : ℤ) 6 6).natAbs = 42643 by decide +kernel]
    exact P42643⟩

theorem W208 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((208 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((208 : ℕ) : ℤ) 5 5).natAbs = 1880816081 by decide +kernel]
    exact P1880816081⟩

theorem W209 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((209 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((209 : ℕ) : ℤ) 3 3).natAbs = 43891 by decide +kernel]
    exact P43891⟩

theorem W210 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((210 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((210 : ℕ) : ℤ) 2 2).natAbs = 211 by decide +kernel]
    exact P211⟩

theorem W211 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((211 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨90, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 90 90 (by norm_num) le_rfl,
      show (cycv ((211 : ℕ) : ℤ) 90 90).natAbs = 60642762024776630618548144033976511585264903474210444721 by decide +kernel]
    exact P60642762024776630618548144033976511585264903474210444721⟩

theorem W212 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((212 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((212 : ℕ) : ℤ) 1 1).natAbs = 211 by decide +kernel]
    exact P211⟩

theorem W213 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((213 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨24, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 24 24 (by norm_num) le_rfl,
      show (cycv ((213 : ℕ) : ℤ) 24 24).natAbs = 4236788916445091761 by decide +kernel]
    exact P4236788916445091761⟩

theorem W214 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((214 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨42, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 42 42 (by norm_num) le_rfl,
      show (cycv ((214 : ℕ) : ℤ) 42 42).natAbs = 9268083170677055675093747311 by decide +kernel]
    exact P9268083170677055675093747311⟩

theorem W215 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((215 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((215 : ℕ) : ℤ) 3 3).natAbs = 46441 by decide +kernel]
    exact P46441⟩

theorem W216 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((216 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((216 : ℕ) : ℤ) 6 6).natAbs = 46441 by decide +kernel]
    exact P46441⟩

theorem W217 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((217 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((217 : ℕ) : ℤ) 15 15).natAbs = 4894089763731084001 by decide +kernel]
    exact P4894089763731084001⟩

theorem W218 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((218 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((218 : ℕ) : ℤ) 3 3).natAbs = 47743 by decide +kernel]
    exact P47743⟩

theorem W219 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((219 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((219 : ℕ) : ℤ) 6 6).natAbs = 47743 by decide +kernel]
    exact P47743⟩

theorem W220 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((220 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨8, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 8 8 (by norm_num) le_rfl,
      show (cycv ((220 : ℕ) : ℤ) 8 8).natAbs = 2342560001 by decide +kernel]
    exact P2342560001⟩

theorem W221 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((221 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((221 : ℕ) : ℤ) 7 7).natAbs = 117037014538627 by decide +kernel]
    exact P117037014538627⟩

theorem W222 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((222 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((222 : ℕ) : ℤ) 2 2).natAbs = 223 by decide +kernel]
    exact P223⟩

theorem W223 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((223 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((223 : ℕ) : ℤ) 10 10).natAbs = 2461933381 by decide +kernel]
    exact P2461933381⟩

theorem W224 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((224 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((224 : ℕ) : ℤ) 1 1).natAbs = 223 by decide +kernel]
    exact P223⟩

theorem W225 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((225 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((225 : ℕ) : ℤ) 12 12).natAbs = 2562840001 by decide +kernel]
    exact P2562840001⟩

theorem W226 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((226 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((226 : ℕ) : ℤ) 2 2).natAbs = 227 by decide +kernel]
    exact P227⟩

theorem W227 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((227 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((227 : ℕ) : ℤ) 5 5).natAbs = 2666986681 by decide +kernel]
    exact P2666986681⟩

theorem W228 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((228 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((228 : ℕ) : ℤ) 1 1).natAbs = 227 by decide +kernel]
    exact P227⟩

theorem W229 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((229 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((229 : ℕ) : ℤ) 12 12).natAbs = 2750006041 by decide +kernel]
    exact P2750006041⟩

theorem W230 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((230 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((230 : ℕ) : ℤ) 1 1).natAbs = 229 by decide +kernel]
    exact P229⟩

theorem W231 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((231 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((231 : ℕ) : ℤ) 3 3).natAbs = 53593 by decide +kernel]
    exact P53593⟩

theorem W232 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((232 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((232 : ℕ) : ℤ) 2 2).natAbs = 233 by decide +kernel]
    exact P233⟩

theorem W233 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((233 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((233 : ℕ) : ℤ) 15 15).natAbs = 8649270237608151841 by decide +kernel]
    exact P8649270237608151841⟩

theorem W234 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((234 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((234 : ℕ) : ℤ) 1 1).natAbs = 233 by decide +kernel]
    exact P233⟩

theorem W235 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((235 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨7, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 7 7 (by norm_num) le_rfl,
      show (cycv ((235 : ℕ) : ℤ) 7 7).natAbs = 169145005496461 by decide +kernel]
    exact P169145005496461⟩

theorem W236 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((236 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((236 : ℕ) : ℤ) 3 3).natAbs = 55933 by decide +kernel]
    exact P55933⟩

theorem W237 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((237 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((237 : ℕ) : ℤ) 6 6).natAbs = 55933 by decide +kernel]
    exact P55933⟩

theorem W238 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((238 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((238 : ℕ) : ℤ) 2 2).natAbs = 239 by decide +kernel]
    exact P239⟩

theorem W239 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((239 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((239 : ℕ) : ℤ) 5 5).natAbs = 3276517921 by decide +kernel]
    exact P3276517921⟩

theorem W240 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((240 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((240 : ℕ) : ℤ) 1 1).natAbs = 239 by decide +kernel]
    exact P239⟩

theorem W241 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((241 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨28, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 28 28 (by norm_num) le_rfl,
      show (cycv ((241 : ℕ) : ℤ) 28 28).natAbs = 38388136780797099494125767841 by decide +kernel]
    exact P38388136780797099494125767841⟩

theorem W242 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((242 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((242 : ℕ) : ℤ) 1 1).natAbs = 241 by decide +kernel]
    exact P241⟩

theorem W243 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((243 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨175, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 175 175 (by norm_num) le_rfl,
      show (cycv ((243 : ℕ) : ℤ) 175 175).natAbs = 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 by decide +kernel]
    exact P18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001⟩

theorem W244 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((244 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((244 : ℕ) : ℤ) 12 12).natAbs = 3544475761 by decide +kernel]
    exact P3544475761⟩

theorem W245 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((245 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((245 : ℕ) : ℤ) 3 3).natAbs = 60271 by decide +kernel]
    exact P60271⟩

theorem W246 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((246 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((246 : ℕ) : ℤ) 3 3).natAbs = 60763 by decide +kernel]
    exact P60763⟩

theorem W247 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((247 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((247 : ℕ) : ℤ) 6 6).natAbs = 60763 by decide +kernel]
    exact P60763⟩

theorem W248 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((248 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨8, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 8 8 (by norm_num) le_rfl,
      show (cycv ((248 : ℕ) : ℤ) 8 8).natAbs = 3782742017 by decide +kernel]
    exact P3782742017⟩

theorem W249 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((249 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((249 : ℕ) : ℤ) 5 5).natAbs = 3859624501 by decide +kernel]
    exact P3859624501⟩

theorem W250 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((250 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((250 : ℕ) : ℤ) 2 2).natAbs = 251 by decide +kernel]
    exact P251⟩

theorem W251 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((251 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((251 : ℕ) : ℤ) 10 10).natAbs = 3953375501 by decide +kernel]
    exact P3953375501⟩

theorem W252 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((252 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((252 : ℕ) : ℤ) 1 1).natAbs = 251 by decide +kernel]
    exact P251⟩

theorem W253 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((253 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((253 : ℕ) : ℤ) 10 10).natAbs = 4081021561 by decide +kernel]
    exact P4081021561⟩

theorem W254 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((254 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((254 : ℕ) : ℤ) 5 5).natAbs = 4178766091 by decide +kernel]
    exact P4178766091⟩

theorem W255 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((255 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((255 : ℕ) : ℤ) 5 5).natAbs = 4244897281 by decide +kernel]
    exact P4244897281⟩

theorem W256 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((256 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((256 : ℕ) : ℤ) 2 2).natAbs = 257 by decide +kernel]
    exact P257⟩

theorem W257 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((257 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((257 : ℕ) : ℤ) 10 10).natAbs = 4345561601 by decide +kernel]
    exact P4345561601⟩

theorem W258 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((258 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((258 : ℕ) : ℤ) 1 1).natAbs = 257 by decide +kernel]
    exact P257⟩

theorem W259 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((259 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨24, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 24 24 (by norm_num) le_rfl,
      show (cycv ((259 : ℕ) : ℤ) 24 24).natAbs = 20248745063943374161 by decide +kernel]
    exact P20248745063943374161⟩

theorem W260 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((260 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((260 : ℕ) : ℤ) 4 4).natAbs = 67601 by decide +kernel]
    exact P67601⟩

theorem W261 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((261 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((261 : ℕ) : ℤ) 12 12).natAbs = 4640402521 by decide +kernel]
    exact P4640402521⟩

theorem W262 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((262 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((262 : ℕ) : ℤ) 2 2).natAbs = 263 by decide +kernel]
    exact P263⟩

theorem W263 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((263 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((263 : ℕ) : ℤ) 5 5).natAbs = 4802611441 by decide +kernel]
    exact P4802611441⟩

theorem W264 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((264 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((264 : ℕ) : ℤ) 1 1).natAbs = 263 by decide +kernel]
    exact P263⟩

theorem W265 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((265 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((265 : ℕ) : ℤ) 5 5).natAbs = 4950230741 by decide +kernel]
    exact P4950230741⟩

theorem W266 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((266 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((266 : ℕ) : ℤ) 3 3).natAbs = 71023 by decide +kernel]
    exact P71023⟩

theorem W267 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((267 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((267 : ℕ) : ℤ) 6 6).natAbs = 71023 by decide +kernel]
    exact P71023⟩

theorem W268 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((268 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((268 : ℕ) : ℤ) 2 2).natAbs = 269 by decide +kernel]
    exact P269⟩

theorem W269 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((269 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((269 : ℕ) : ℤ) 12 12).natAbs = 5236041961 by decide +kernel]
    exact P5236041961⟩

theorem W270 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((270 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((270 : ℕ) : ℤ) 1 1).natAbs = 269 by decide +kernel]
    exact P269⟩

theorem W271 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((271 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨18, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 18 18 (by norm_num) le_rfl,
      show (cycv ((271 : ℕ) : ℤ) 18 18).natAbs = 396109924202611 by decide +kernel]
    exact P396109924202611⟩

theorem W272 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((272 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((272 : ℕ) : ℤ) 1 1).natAbs = 271 by decide +kernel]
    exact P271⟩

theorem W273 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((273 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((273 : ℕ) : ℤ) 6 6).natAbs = 74257 by decide +kernel]
    exact P74257⟩

theorem W274 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((274 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((274 : ℕ) : ℤ) 5 5).natAbs = 5657051951 by decide +kernel]
    exact P5657051951⟩

theorem W275 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((275 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((275 : ℕ) : ℤ) 5 5).natAbs = 5740013401 by decide +kernel]
    exact P5740013401⟩

theorem W276 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((276 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((276 : ℕ) : ℤ) 2 2).natAbs = 277 by decide +kernel]
    exact P277⟩

theorem W277 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((277 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((277 : ℕ) : ℤ) 5 5).natAbs = 5908670381 by decide +kernel]
    exact P5908670381⟩

theorem W278 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((278 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((278 : ℕ) : ℤ) 1 1).natAbs = 277 by decide +kernel]
    exact P277⟩

theorem W279 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((279 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((279 : ℕ) : ℤ) 3 3).natAbs = 78121 by decide +kernel]
    exact P78121⟩

theorem W280 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((280 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((280 : ℕ) : ℤ) 2 2).natAbs = 281 by decide +kernel]
    exact P281⟩

theorem W281 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((281 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨14, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 14 14 (by norm_num) le_rfl,
      show (cycv ((281 : ℕ) : ℤ) 14 14).natAbs = 490563386242441 by decide +kernel]
    exact P490563386242441⟩

theorem W282 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((282 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((282 : ℕ) : ℤ) 1 1).natAbs = 281 by decide +kernel]
    exact P281⟩

theorem W283 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((283 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨15, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 15 15 (by norm_num) le_rfl,
      show (cycv ((283 : ℕ) : ℤ) 15 15).natAbs = 40997198072299574641 by decide +kernel]
    exact P40997198072299574641⟩

theorem W284 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((284 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((284 : ℕ) : ℤ) 1 1).natAbs = 283 by decide +kernel]
    exact P283⟩

theorem W285 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((285 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨5, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 5 5 (by norm_num) le_rfl,
      show (cycv ((285 : ℕ) : ℤ) 5 5).natAbs = 6620731261 by decide +kernel]
    exact P6620731261⟩

theorem W286 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((286 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((286 : ℕ) : ℤ) 10 10).natAbs = 6667273471 by decide +kernel]
    exact P6667273471⟩

theorem W287 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((287 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((287 : ℕ) : ℤ) 3 3).natAbs = 82657 by decide +kernel]
    exact P82657⟩

theorem W288 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((288 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((288 : ℕ) : ℤ) 3 3).natAbs = 83233 by decide +kernel]
    exact P83233⟩

theorem W289 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((289 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((289 : ℕ) : ℤ) 6 6).natAbs = 83233 by decide +kernel]
    exact P83233⟩

theorem W290 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((290 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((290 : ℕ) : ℤ) 3 3).natAbs = 84391 by decide +kernel]
    exact P84391⟩

theorem W291 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((291 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨6, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 6 6 (by norm_num) le_rfl,
      show (cycv ((291 : ℕ) : ℤ) 6 6).natAbs = 84391 by decide +kernel]
    exact P84391⟩

theorem W292 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((292 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨2, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 2 2 (by norm_num) le_rfl,
      show (cycv ((292 : ℕ) : ℤ) 2 2).natAbs = 293 by decide +kernel]
    exact P293⟩

theorem W293 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((293 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨3, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 3 3 (by norm_num) le_rfl,
      show (cycv ((293 : ℕ) : ℤ) 3 3).natAbs = 86143 by decide +kernel]
    exact P86143⟩

theorem W294 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((294 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨1, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 1 1 (by norm_num) le_rfl,
      show (cycv ((294 : ℕ) : ℤ) 1 1).natAbs = 293 by decide +kernel]
    exact P293⟩

theorem W295 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((295 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨17, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 17 17 (by norm_num) le_rfl,
      show (cycv ((295 : ℕ) : ℤ) 17 17).natAbs = 3300858755870761330802332018946952560321 by decide +kernel]
    exact P3300858755870761330802332018946952560321⟩

theorem W296 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((296 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨8, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 8 8 (by norm_num) le_rfl,
      show (cycv ((296 : ℕ) : ℤ) 8 8).natAbs = 7676563457 by decide +kernel]
    exact P7676563457⟩

theorem W297 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((297 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨10, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 10 10 (by norm_num) le_rfl,
      show (cycv ((297 : ℕ) : ℤ) 10 10).natAbs = 7754717521 by decide +kernel]
    exact P7754717521⟩

theorem W298 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((298 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨14, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 14 14 (by norm_num) le_rfl,
      show (cycv ((298 : ℕ) : ℤ) 14 14).natAbs = 697979488493827 by decide +kernel]
    exact P697979488493827⟩

theorem W299 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((299 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨12, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 12 12 (by norm_num) le_rfl,
      show (cycv ((299 : ℕ) : ℤ) 12 12).natAbs = 7992449401 by decide +kernel]
    exact P7992449401⟩

theorem W300 : ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (((300 : ℕ) : ℤ) : ℤ)).natAbs.Prime :=
  ⟨4, by norm_num, by norm_num, by
    rw [← cycv_eq _ (by norm_num) 4 4 (by norm_num) le_rfl,
      show (cycv ((300 : ℕ) : ℤ) 4 4).natAbs = 90001 by decide +kernel]
    exact P90001⟩

theorem holds : ∀ n : ℕ, 100 < n → n ≤ 300 →
    ∃ k : ℕ, 0 < k ∧ k ≤ 400 ∧ ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime := by
  intro n h1 h2
  interval_cases n
  · exact W101
  · exact W102
  · exact W103
  · exact W104
  · exact W105
  · exact W106
  · exact W107
  · exact W108
  · exact W109
  · exact W110
  · exact W111
  · exact W112
  · exact W113
  · exact W114
  · exact W115
  · exact W116
  · exact W117
  · exact W118
  · exact W119
  · exact W120
  · exact W121
  · exact W122
  · exact W123
  · exact W124
  · exact W125
  · exact W126
  · exact W127
  · exact W128
  · exact W129
  · exact W130
  · exact W131
  · exact W132
  · exact W133
  · exact W134
  · exact W135
  · exact W136
  · exact W137
  · exact W138
  · exact W139
  · exact W140
  · exact W141
  · exact W142
  · exact W143
  · exact W144
  · exact W145
  · exact W146
  · exact W147
  · exact W148
  · exact W149
  · exact W150
  · exact W151
  · exact W152
  · exact W153
  · exact W154
  · exact W155
  · exact W156
  · exact W157
  · exact W158
  · exact W159
  · exact W160
  · exact W161
  · exact W162
  · exact W163
  · exact W164
  · exact W165
  · exact W166
  · exact W167
  · exact W168
  · exact W169
  · exact W170
  · exact W171
  · exact W172
  · exact W173
  · exact W174
  · exact W175
  · exact W176
  · exact W177
  · exact W178
  · exact W179
  · exact W180
  · exact W181
  · exact W182
  · exact W183
  · exact W184
  · exact W185
  · exact W186
  · exact W187
  · exact W188
  · exact W189
  · exact W190
  · exact W191
  · exact W192
  · exact W193
  · exact W194
  · exact W195
  · exact W196
  · exact W197
  · exact W198
  · exact W199
  · exact W200
  · exact W201
  · exact W202
  · exact W203
  · exact W204
  · exact W205
  · exact W206
  · exact W207
  · exact W208
  · exact W209
  · exact W210
  · exact W211
  · exact W212
  · exact W213
  · exact W214
  · exact W215
  · exact W216
  · exact W217
  · exact W218
  · exact W219
  · exact W220
  · exact W221
  · exact W222
  · exact W223
  · exact W224
  · exact W225
  · exact W226
  · exact W227
  · exact W228
  · exact W229
  · exact W230
  · exact W231
  · exact W232
  · exact W233
  · exact W234
  · exact W235
  · exact W236
  · exact W237
  · exact W238
  · exact W239
  · exact W240
  · exact W241
  · exact W242
  · exact W243
  · exact W244
  · exact W245
  · exact W246
  · exact W247
  · exact W248
  · exact W249
  · exact W250
  · exact W251
  · exact W252
  · exact W253
  · exact W254
  · exact W255
  · exact W256
  · exact W257
  · exact W258
  · exact W259
  · exact W260
  · exact W261
  · exact W262
  · exact W263
  · exact W264
  · exact W265
  · exact W266
  · exact W267
  · exact W268
  · exact W269
  · exact W270
  · exact W271
  · exact W272
  · exact W273
  · exact W274
  · exact W275
  · exact W276
  · exact W277
  · exact W278
  · exact W279
  · exact W280
  · exact W281
  · exact W282
  · exact W283
  · exact W284
  · exact W285
  · exact W286
  · exact W287
  · exact W288
  · exact W289
  · exact W290
  · exact W291
  · exact W292
  · exact W293
  · exact W294
  · exact W295
  · exact W296
  · exact W297
  · exact W298
  · exact W299
  · exact W300

end A117545H2

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H1_R1.H2 := A117545H2.holds
