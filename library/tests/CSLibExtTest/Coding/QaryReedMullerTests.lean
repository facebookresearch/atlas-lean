/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.QaryReedMuller
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial

-- Degree one in two variables gives precisely the affine forms: the generating monomials
-- of the bounded-degree submodule are 1, X₀, and X₁.
private theorem eval_eq_affine (p : MvPolynomial (Fin 2) (ZMod 3)) (hp : p.totalDegree ≤ 1) :
    ∃ a b c : ZMod 3, ∀ x : Fin 2 → ZMod 3, eval x p = a + b * x 0 + c * x 1 := by
  have hp' := (mem_restrictTotalDegree (Fin 2) 1 p).mpr hp
  change p ∈ restrictSupport (ZMod 3) {v | (v.sum fun _ n ↦ n) ≤ 1} at hp'
  rw [restrictSupport_eq_span] at hp'
  refine Submodule.span_induction (p := fun P _ ↦ ∃ a b c : ZMod 3, ∀ x : Fin 2 → ZMod 3,
    eval x P = a + b * x 0 + c * x 1) ?_ ?_ ?_ ?_ hp'
  · rintro _ ⟨v, hv, rfl⟩
    change (v.sum fun _ n ↦ n) ≤ 1 at hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hz | ho
    · have hsum : v 0 + v 1 = 0 := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hz
      have h0 : v 0 = 0 := by omega
      have h1 : v 1 = 0 := by omega
      have he : v = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
      subst v
      exact ⟨1, 0, 0, by simp [monomial_zero']⟩
    · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff v).mp ho
      fin_cases i
      · exact ⟨0, 1, 0, fun x ↦ by change eval x (X 0) = _; simp⟩
      · exact ⟨0, 0, 1, fun x ↦ by change eval x (X 1) = _; simp⟩
  · exact ⟨0, 0, 0, by simp⟩
  · rintro p r _ _ ⟨a, b, c, hp⟩ ⟨a', b', c', hr⟩
    refine ⟨a + a', b + b', c + c', fun x ↦ ?_⟩
    rw [map_add, hp, hr]
    ring
  · rintro k p _ ⟨a, b, c, hp⟩
    refine ⟨k * a, k * b, k * c, fun x ↦ ?_⟩
    rw [smul_eq_C_mul, map_mul, eval_C, hp]
    ring

private theorem projection_mem : (fun x : Fin 2 → ZMod 3 ↦ x 0) ∈ code (ZMod 3) (Fin 2) 1 :=
  mem_code_iff.mpr ⟨X 0, (totalDegree_X 0).le, fun _ ↦ eval_X 0⟩

-- Degree one allows sums involving both variables, not just words depending on the first.
example : (fun x : Fin 2 → ZMod 3 ↦ x 0 + x 1) ∈ code (ZMod 3) (Fin 2) 1 :=
  mem_code_iff.mpr ⟨X 0 + X 1, (totalDegree_add _ _).trans (by simp), by simp⟩

-- The projection is nonzero on the two rows with first coordinate 1 or 2 (three points each).
private theorem projection_weight : hammingNorm (fun x : Fin 2 → ZMod 3 ↦ x 0) = 6 := by decide

-- A nonconstant affine form has three zeros: a nonzero coefficient gives one solution for
-- each of the three choices of the other coordinate. A nonzero constant has no zeros.
-- Check this on the 27 coefficient triples, independently of the distance theorem.
private theorem affine_weights : ∀ a b c : ZMod 3,
    hammingNorm (fun x : Fin 2 → ZMod 3 ↦ a + b * x 0 + c * x 1) = 0 ∨
      6 ≤ hammingNorm (fun x : Fin 2 → ZMod 3 ↦ a + b * x 0 + c * x 1) := by decide

example : (code (ZMod 3) (Fin 2) 1).minDist = 6 := by
  rw [LinearCode.minDist_eq_minWeight]
  apply le_antisymm
  · have hn : (fun x : Fin 2 → ZMod 3 ↦ x 0) ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, projection_weight]
      decide
    simpa [projection_weight] using LinearCode.minWeight_le projection_mem hn
  · apply LinearCode.le_minWeight_iff.mpr
    intro w hw hn
    obtain ⟨p, hd, h⟩ := mem_code_iff.mp hw
    obtain ⟨a, b, c, he⟩ := eval_eq_affine p hd
    have hw' : w = fun x ↦ a + b * x 0 + c * x 1 := funext fun x ↦ (h x).symm.trans (he x)
    rw [hw'] at hn ⊢
    have hpos := hammingNorm_ne_zero_iff.mpr hn
    exact_mod_cast (affine_weights a b c).resolve_left hpos

-- Order zero is the length-nine repetition code: any two distinct constants disagree everywhere.
example (u v : (Fin 2 → ZMod 3) → ZMod 3) (hu : u ∈ code (ZMod 3) (Fin 2) 0)
    (hv : v ∈ code (ZMod 3) (Fin 2) 0) (hne : u ≠ v) : hammingDist u v = 9 := by
  obtain ⟨p, hp, hup⟩ := mem_code_iff.mp hu
  obtain ⟨r, hr, hvr⟩ := mem_code_iff.mp hv
  let a := p.coeff 0
  let b := r.coeff 0
  have ha : p = C a := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp)
  have hb : r = C b := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr)
  have eu : u = fun _ ↦ a := funext fun x ↦ by simpa [ha] using (hup x).symm
  have ev : v = fun _ ↦ b := funext fun x ↦ by simpa [hb] using (hvr x).symm
  rw [eu, ev] at hne ⊢
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  simp [hammingDist, hab, ZMod.card]

-- With no variables there is one evaluation point, so the constant words 0 and 1 differ once.
example : ∃ u ∈ code (ZMod 3) (Fin 0) 0, hammingDist u 0 = 1 := by
  refine ⟨fun _ ↦ 1, mem_code_iff.mpr ⟨C 1, by simp, fun _ ↦ eval_C 1⟩, ?_⟩
  simp [hammingDist]

-- At d = q = 3, the minimum distance is still positive, not the value zero obtained by
-- extrapolating the low-degree formula. X₀(X₀ - 1) is supported only where x₀ = 2.
example : (code (ZMod 3) (Fin 1) 3).minDist = 1 := by
  let w (x : Fin 1 → ZMod 3) := x 0 * (x 0 - 1)
  have hw : w ∈ code (ZMod 3) (Fin 1) 3 := by
    refine mem_code_iff.mpr ⟨X 0 * (X 0 - C 1), ?_, fun x ↦ ?_⟩
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_X 0).le
        ((totalDegree_sub_C_le (X 0) 1).trans (totalDegree_X 0).le)).trans (by decide))
    · simp [w, eval_sub]
  have hd : hammingDist w 0 = 1 := by decide
  have hn : w ≠ 0 := hammingDist_pos.mp (by rw [hd]; decide)
  refine le_antisymm ?_ (LinearCode.one_le_minDist _)
  simpa [hd] using LinearCode.minDist_le hw (code (ZMod 3) (Fin 1) 3).zero_mem hn

-- Public API client: in three variables over F₃, a polynomial of degree at most two can attain
-- the minimum by vanishing on two of the three first-coordinate slices.
example : (code (ZMod 3) (Fin 3) 2).minDist = 9 := by
  simpa [ZMod.card] using (distance_bounds (F := ZMod 3) 2 2).2 (by decide)

end Cslib.CodingTheory.ReedMuller
