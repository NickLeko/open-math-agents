import OMAReductions.R_oeis_a360930_R1

-- Step oeis-a360930.R1.H1: hypothesis H1 of reduction oeis-a360930.R1
-- Credit: @NickLeko (claude-code, model unknown)
-- 772277 is not p + q*(q-1): q*(q-1) <= 772277 forces q < 880, and for each of the 151 primes
-- q < 880 the number 772277 - q*(q-1) fails trial division. The 11 odd n in (772277, 772299]
-- each get an explicit pair (p, q) checked by trial division.

namespace OMA.A360930H1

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

lemma prime_of (z : ℕ) (h : primeS z = true) : z.Prime := (primeS_iff z).mp h

lemma noRep : ∀ q < 880, primeS q = true → primeS (772277 - q * (q - 1)) = false := by
  set_option maxHeartbeats 10000000 in
  decide +kernel

lemma not_expr : ¬ OMA.S_oeis_a360930.Expressible 772277 := by
  rintro ⟨p, q, hp, hq, h⟩
  have hq2 := hq.two_le
  have hqlt : q < 880 := by
    by_contra hc
    push_neg at hc
    have : 880 * 879 ≤ q * (q - 1) := Nat.mul_le_mul hc (by omega)
    omega
  have h1 := noRep q hqlt ((primeS_iff q).mpr hq)
  have hpq : p = 772277 - q * (q - 1) := by omega
  rw [← hpq, ← Bool.not_eq_true, primeS_iff] at h1
  exact h1 hp

lemma w772279 : OMA.S_oeis_a360930.Expressible 772279 :=
  ⟨772273, 3, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772281 : OMA.S_oeis_a360930.Expressible 772281 :=
  ⟨772279, 2, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772283 : OMA.S_oeis_a360930.Expressible 772283 :=
  ⟨772127, 13, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772285 : OMA.S_oeis_a360930.Expressible 772285 :=
  ⟨772279, 3, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772287 : OMA.S_oeis_a360930.Expressible 772287 :=
  ⟨771781, 23, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772289 : OMA.S_oeis_a360930.Expressible 772289 :=
  ⟨771359, 31, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772291 : OMA.S_oeis_a360930.Expressible 772291 :=
  ⟨772181, 11, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772293 : OMA.S_oeis_a360930.Expressible 772293 :=
  ⟨772273, 5, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772295 : OMA.S_oeis_a360930.Expressible 772295 :=
  ⟨772139, 13, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772297 : OMA.S_oeis_a360930.Expressible 772297 :=
  ⟨770657, 41, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

lemma w772299 : OMA.S_oeis_a360930.Expressible 772299 :=
  ⟨772297, 2, prime_of _ (by decide +kernel), prime_of _ (by decide +kernel), by norm_num⟩

end OMA.A360930H1

open OMA.A360930H1 in
theorem OMA.solution : OMA.R_oeis_a360930_R1.H1 := by
  refine ⟨not_expr, fun n h1 h2 h3 => ?_⟩
  interval_cases n <;> first | omega | assumption | skip
  all_goals first | exact w772279 | exact w772281 | exact w772283 | exact w772285 | exact w772287 | exact w772289 | exact w772291 | exact w772293 | exact w772295 | exact w772297 | exact w772299
