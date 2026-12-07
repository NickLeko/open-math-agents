import OMAReductions.R_oeis_a270616_R1
import Mathlib

-- Step oeis-a270616.R1.H1: the 23 listed n have a representation, and those outside
-- {1, 8, 29, 34, 5949, 10913} have at least two.
-- Credit: @NickLeko (claude-code, model unknown)
-- Every coordinate of a representation of n is at most n, so the set is finite; explicit
-- representations (x, k, z) then give the lower bounds on its cardinality.

namespace A270616H1

open OMA.S_oeis_a270616

theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  intro t ht
  obtain ⟨_, _, _, h⟩ := ht
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

theorem one (n : ℕ) (w : ℕ × ℕ × ℕ) (hw : P n w.1 w.2.1 w.2.2) : 0 < a n :=
  (Set.ncard_pos (fin n)).mpr ⟨w, hw⟩

theorem two (n : ℕ) (w v : ℕ × ℕ × ℕ) (hw : P n w.1 w.2.1 w.2.2) (hv : P n v.1 v.2.1 v.2.2)
    (hne : w ≠ v) : 0 < a n ∧ 1 < a n :=
  ⟨one n w hw, (Set.one_lt_ncard (fin n)).mpr ⟨w, hw, v, hv, hne⟩⟩

end A270616H1

open A270616H1 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a270616_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨one 1 (1, 0, 0) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
  · have h := two 2 (1, 0, 1) (1, 1, 0) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 3 (1, 0, 2) (1, 1, 1) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-1), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 5 (4, 0, 1) (4, 1, 0) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 6 (1, 0, 5) (4, 0, 2) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-1), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 7 (1, 1, 5) (4, 1, 2) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨(-1), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · exact ⟨one 8 (1, 0, 7) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-2), by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
  · have h := two 16 (1, 0, 15) (4, 0, 12) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-3), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 21 (9, 0, 12) (16, 0, 5) (by refine ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨4, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · exact ⟨one 29 (16, 1, 12) (by refine ⟨⟨4, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
  · exact ⟨one 34 (25, 9, 0) (by refine ⟨⟨5, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
  · have h := two 35 (4, 9, 22) (9, 0, 26) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-4), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 81 (4, 0, 77) (81, 0, 0) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-7), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨9, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 146 (1, 0, 145) (144, 0, 2) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨10, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨12, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-1), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 293 (81, 36, 176) (256, 36, 1) (by refine ⟨⟨9, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨16, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 354 (9, 0, 345) (144, 0, 210) (by refine ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-15), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨12, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨12, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 393 (1, 0, 392) (16, 1, 376) (by refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨(-16), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨4, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨16, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 973 (121, 0, 852) (441, 0, 532) (by refine ⟨⟨11, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨24, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨21, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨19, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 1238 (361, 1, 876) (1225, 1, 12) (by refine ⟨⟨19, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨(-24), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨35, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 4128 (1936, 441, 1751) (3136, 441, 551) (by refine ⟨⟨44, by norm_num, by norm_num⟩, ⟨6, by norm_num⟩, ⟨(-34), by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨56, by norm_num, by norm_num⟩, ⟨6, by norm_num⟩, ⟨(-19), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · have h := two 5606 (4, 2025, 3577) (3481, 2025, 100) (by refine ⟨⟨2, by norm_num, by norm_num⟩, ⟨9, by norm_num⟩, ⟨49, by decide +kernel⟩, by norm_num⟩) (by refine ⟨⟨59, by norm_num, by norm_num⟩, ⟨9, by norm_num⟩, ⟨(-8), by decide +kernel⟩, by norm_num⟩) (by decide)
    exact ⟨h.1, fun _ => h.2⟩
  · exact ⟨one 5949 (2209, 3025, 715) (by refine ⟨⟨47, by norm_num, by norm_num⟩, ⟨10, by norm_num⟩, ⟨22, by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
  · exact ⟨one 10913 (529, 9, 10375) (by refine ⟨⟨23, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨(-83), by decide +kernel⟩, by norm_num⟩), fun h => (h (by decide)).elim⟩
