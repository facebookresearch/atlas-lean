/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Smooth conics over odd finite fields

## References

* Mark Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf), §6, Theorem 6 and zero count, pp. 13–16.
-/

open Finset Polynomial
open scoped LinearAlgebra.Projectivization

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F]

private lemma binary_cancellation [DecidableEq F] (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ z : F × F, quadraticChar F (z.1 ^ 2 - d * z.2 ^ 2) = 0 := by
  obtain ⟨t, ht⟩ := quadraticChar_exists_neg_one hF
  have ht₀ : t ≠ 0 := by rintro rfl; simp at ht
  have hf : degree (X ^ 2 : F[X]) = 2 := by simp
  have hg : degree (C (-d) * X ^ 2 + C (-t)) = 2 := by
    rw [degree_add_C (by rw [degree_C_mul_X_pow 2 (neg_ne_zero.mpr hd)]; norm_num),
      degree_C_mul_X_pow 2 (neg_ne_zero.mpr hd)]; rfl
  obtain ⟨u, v, he⟩ := exists_root_sum_quadratic hf hg (odd_card_of_char_ne_two hF)
  simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul] at he
  have hn : u ^ 2 - d*v^2 = t := by linear_combination he
  let A (z : F × F) : F × F := (u*z.1+d*v*z.2, v*z.1+u*z.2)
  have inj : Function.Injective A := by
    rintro ⟨x,y⟩ ⟨a,b⟩ H
    have h₁ := congrArg Prod.fst H; have h₂ := congrArg Prod.snd H
    change u*x+d*v*y = u*a+d*v*b at h₁; change v*x+u*y = v*a+u*b at h₂
    apply Prod.ext <;> apply mul_left_cancel₀ ht₀ <;> rw [← hn]
    · linear_combination u*h₁ - d*v*h₂
    · linear_combination u*h₂ - v*h₁
  let N (z : F × F) := z.1^2 - d*z.2^2
  have hN (z : F × F) : N (A z) = t * N z := by dsimp [N,A]; rw [← hn]; ring
  have hs := (Finite.injective_iff_bijective.mp inj).sum_comp (fun z ↦ quadraticChar F (N z))
  change (∑ z, quadraticChar F (N (A z))) = _ at hs
  simp_rw [hN, map_mul, ht, neg_one_mul, sum_neg_distrib] at hs
  change (∑ z, quadraticChar F (N z)) = 0; omega

private lemma affine_count (hF : ringChar F ≠ 2) (a : Fin 3 → Fˣ) :
    Nat.card {v : Fin 3 → F // ∑ i, (a i : F)*v i^2 = 0} = Fintype.card F ^ 2 := by
  classical
  let s : F := -(a 0 : F) / a 2
  let d : F := -(a 1 : F) / a 0
  let f (z : F × F) := s * (z.1^2 - d*z.2^2)
  let e : (Fin 3 → F) ≃ (F × F) × F :=
    ⟨fun v ↦ ((v 0,v 1),v 2), fun z ↦ ![z.1.1, z.1.2, z.2],
      fun v ↦ by funext i; fin_cases i <;> rfl, fun ⟨⟨_,_⟩,_⟩ ↦ rfl⟩
  have H (v : Fin 3 → F) : (∑ i, (a i : F)*v i^2 = 0) ↔ (e v).2^2 = f (e v).1 := by
    simp only [Fin.sum_univ_three]; dsimp [e, f, s, d]; field_simp; constructor <;> intro h
    all_goals linear_combination h
  let e' := e.subtypeEquiv (q := fun z ↦ z.2^2 = f z.1) H
  let g : {z : (F × F) × F // z.2^2 = f z.1} ≃ (Σ z : F × F, {t : F // t^2 = f z}) :=
    ⟨fun z ↦ ⟨z.1.1, ⟨z.1.2, z.2⟩⟩, fun z ↦ ⟨(z.1,z.2.1), z.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hv (z : F × F) : (Fintype.card {t : F // t^2 = f z} : ℤ) = quadraticChar F (f z) + 1 := by
    simpa [Fintype.card_subtype] using quadraticChar_card_sqrts hF (f z)
  rw [Nat.card_congr (e'.trans g), Nat.card_eq_fintype_card, Fintype.card_sigma]
  zify; simp_rw [hv, f, map_mul, sum_add_distrib, ← mul_sum]
  rw [binary_cancellation hF (d := d) (div_ne_zero (neg_ne_zero.mpr (a 1).ne_zero) (a 0).ne_zero)]
  simp [pow_two]

/-- **Points on a smooth plane conic.** The isotropic lines of a nondegenerate quadratic form on
a three-dimensional vector space over an odd finite field of order $q$ form a smooth projective
conic with exactly $q+1$ rational points.

Source: M. Hubenthal, [*Maximal subspaces of zeros of quadratic forms over finite fields*](https://www.whitman.edu/documents/Academics/Mathematics/hubentjm.pdf),
§6, Theorem 6 and the zero count, pp. 13–16, for the affine count. The projective count is
derived by grouping the nonzero zeros into lines. -/
public theorem card_smooth_projective_conic {V : Type*} [AddCommGroup V] [Module F V]
    [Invertible (2 : F)] (Q : QuadraticForm F V)
    (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft) (h₃ : Module.finrank F V = 3) :
    Nat.card {p : ℙ F V // Q p.rep = 0} = Fintype.card F + 1 := by
  classical
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ h₃
  have hF : ringChar F ≠ 2 := by
    intro he; apply (isUnit_of_invertible (2 : F)).ne_zero
    simpa [he] using CharP.cast_eq_zero F (ringChar F)
  have hd := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hQ
  rw [h₃] at hd
  obtain ⟨a, ⟨e⟩⟩ := hd
  have ha : Nat.card {v : V // Q v = 0} = Fintype.card F ^ 2 := by
    rw [← affine_count hF a]; apply Nat.card_congr; apply e.toEquiv.subtypeEquiv; intro x
    have hh := e.map_app x
    rw [QuadraticMap.weightedSumSquares_apply] at hh
    change Q x = 0 ↔ _; rw [← hh]; simp [Units.smul_def, smul_eq_mul, pow_two]
  let S := {p : ℙ F V // Q p.rep = 0}
  let g : Option (S × Fˣ) → {v : V // Q v = 0}
    | none => ⟨0, map_zero Q⟩
    | some (p,u) => ⟨(u : F) • p.1.rep, by rw [Q.map_smul, p.2, smul_zero]⟩
  have hm (p : ℙ F V) (u : Fˣ) : Projectivization.mk F ((u : F) • p.rep)
      (smul_ne_zero u.ne_zero p.rep_ne_zero) = p := by
    conv_rhs => rw [← p.mk_rep]
    exact (Projectivization.mk_eq_mk_iff F ..).mpr ⟨u, rfl⟩
  have hb : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨p,u⟩) (_ | ⟨r,t⟩) h
      · rfl
      · exact False.elim ((smul_ne_zero t.ne_zero r.1.rep_ne_zero) (congrArg Subtype.val h).symm)
      · exact False.elim ((smul_ne_zero u.ne_zero p.1.rep_ne_zero) (congrArg Subtype.val h))
      · have eq : (u : F) • p.1.rep = (t : F) • r.1.rep := congrArg Subtype.val h
        have hp : p = r := Subtype.ext (by rw [← hm p.1 u, ← hm r.1 t]; congr 1)
        subst r
        have hu : u = t := Units.ext (smul_left_injective F p.1.rep_ne_zero eq)
        rw [hu]
    · rintro ⟨v, hv⟩
      by_cases hz : v = 0
      · exact ⟨none, Subtype.ext hz.symm⟩
      let p := Projectivization.mk F v hz
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hz
      have hp : Q p.rep = 0 := by
        change Q (Projectivization.mk F v hz).rep = 0
        rw [← hu]; change Q ((u : F) • v) = 0; rw [Q.map_smul, hv, smul_zero]
      exact ⟨some (⟨p,hp⟩,u⁻¹), Subtype.ext (by change u⁻¹ • _ = v; rw [← hu, inv_smul_smul])⟩
  have : Finite V := Module.finite_of_finite F
  have H := Nat.card_congr (Equiv.ofBijective g hb)
  let := Fintype.ofFinite S
  rw [ha, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_units,
    Fintype.card_eq_nat_card (α := S)] at H
  have hp : 0 < Fintype.card F := Fintype.card_pos
  have hq := Fintype.one_lt_card (α := F)
  apply Nat.mul_right_cancel (m := Fintype.card F - 1) (by omega)
  change Nat.card S * _ = _
  zify [show 1 ≤ Fintype.card F by omega] at H ⊢; nlinarith

end FiniteField
