/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
import MathlibExt.RingTheory.SimpleModule.BrauerNesbittField
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Recovering semisimple conjugacy from a finite interval of traces

The product of the two characteristic polynomials annihilates both operators. Reducing modulo
that product and inverting the initial power of the variable recovers all polynomial traces
from the given interval. Newton's identities and Brauer–Nesbitt then recover the polynomial
module, without assuming either operator splits over the ground field.
-/

namespace MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted

open Polynomial Module

universe u v w

variable {K : Type u} [Field K] [charZero : CharZero K]
  {V : Type v} [AddCommGroup V] [Module K V] [finiteV : FiniteDimensional K V]
  {W : Type w} [AddCommGroup W] [Module K W] [finiteW : FiniteDimensional K W]

section

omit [CharZero K]

private lemma constant_ne_zero (A : Module.End K V) (hA : IsUnit A) : A.charpoly.coeff 0 ≠ 0 := by
  intro h
  exact (LinearMap.isUnit_det A hA).ne_zero (by
    rw [LinearMap.det_eq_sign_charpoly_coeff, h, mul_zero])

private lemma expand_shift {U : Type*} [AddCommGroup U] [Module K U] (T : Module.End K U)
    {H p : K[X]} (hT : aeval T H = 0) {s d : ℕ} (hq : (p %ₘ H).natDegree < d) :
    aeval T (X ^ s * p) = ∑ i ∈ Finset.range d, (p %ₘ H).coeff i • T ^ (s + i) := by
  rw [map_mul, map_pow, aeval_X, ← aeval_modByMonic_eq_self_of_root (p := p) hT,
    aeval_eq_sum_range' hq, Finset.mul_sum]
  simp only [mul_smul_comm, ← pow_add]

private lemma eval_shift_inverse {U : Type*} [AddCommGroup U] [Module K U] (T : Module.End K U)
    {H u v : K[X]} (hT : aeval T H = 0) {s : ℕ} (huv : u * X ^ s + v * H = 1) (p : K[X]) :
    aeval T (X ^ s * (u * p)) = aeval T p := by
  have hu : aeval T (u * X ^ s) = 1 := by
    simpa only [map_add, map_mul, hT, mul_zero, add_zero, map_one] using congrArg (aeval T) huv
  rw [← mul_assoc, mul_comm (X ^ s) u, map_mul, hu, one_mul]

-- Reduce the polynomial part of a shifted trace to the known finite interval.
omit [FiniteDimensional K V] [FiniteDimensional K W] in
private lemma shifted_trace (A : Module.End K V) (B : Module.End K W) (H : K[X])
    (hH : H.Monic) (hA : aeval A H = 0) (hB : aeval B H = 0) (s d : ℕ) (hd : 0 < d)
    (hdeg : H.natDegree ≤ d) (ht : ∀ i < d, LinearMap.trace K V (A ^ (s + i)) =
      LinearMap.trace K W (B ^ (s + i))) (p : K[X]) :
    LinearMap.trace K V (aeval A (X ^ s * p)) = LinearMap.trace K W (aeval B (X ^ s * p)) := by
  let q := p %ₘ H
  have hq : q.natDegree < d := by
    by_cases h : H = 1
    · simpa [q, h] using hd
    · exact (natDegree_modByMonic_lt p hH h).trans_le hdeg
  rw [expand_shift A hA (s := s) hq, expand_shift B hB (s := s) hq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [map_smul, map_smul, ht i (Finset.mem_range.mp hi)]

-- X is invertible modulo a common annihilating polynomial with nonzero constant term.
private lemma polynomial_traces (A : Module.End K V) (B : Module.End K W) (r s : ℕ)
    (hr : 0 < r) (hV : finrank K V ≤ r) (hW : finrank K W ≤ r) (hA : IsUnit A) (hB : IsUnit B)
    (ht : ∀ i < 2 * r, LinearMap.trace K V (A ^ (s + i)) = LinearMap.trace K W (B ^ (s + i)))
    (p : K[X]) : LinearMap.trace K V (aeval A p) = LinearMap.trace K W (aeval B p) := by
  let H := A.charpoly * B.charpoly
  have ha : aeval A H = 0 := by simp [H, LinearMap.aeval_self_charpoly]
  have hb : aeval B H = 0 := by simp [H, LinearMap.aeval_self_charpoly]
  have hH : H.Monic := A.charpoly_monic.mul B.charpoly_monic
  have hdeg : H.natDegree ≤ 2 * r := by
    rw [show H.natDegree = _ from natDegree_mul A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero,
      A.charpoly_natDegree, B.charpoly_natDegree]; omega
  have hX : IsCoprime X H := (irreducible_X.isCoprime_or_dvd H).resolve_right (fun h ↦ by
    have h0 := X_dvd_iff.mp h
    exact (mul_ne_zero (constant_ne_zero A hA) (constant_ne_zero B hB)) (by simpa [H] using h0))
  obtain ⟨u, v, huv⟩ := hX.pow_left (m := s)
  simpa only [eval_shift_inverse A ha huv p, eval_shift_inverse B hb huv p] using
    shifted_trace A B H hH ha hb s (2 * r) (by omega) hdeg ht (u * p)

end

private lemma charpoly_of_power_traces (A : Module.End K V) (B : Module.End K W)
    (h : ∀ j : ℕ, LinearMap.trace K V (A ^ j) = LinearMap.trace K W (B ^ j)) :
    A.charpoly = B.charpoly := by
  classical
  let a := Module.finBasis K V
  let b := Module.finBasis K W
  let M := LinearMap.toMatrix a a A
  let N := LinearMap.toMatrix b b B
  have hd : finrank K V = finrank K W := by exact_mod_cast (by simpa using h 0 :
    (finrank K V : K) = (finrank K W : K))
  have ht (i : ℕ) : (M ^ i).trace = (N ^ i).trace := by
    simpa only [LinearMap.trace_eq_matrix_trace K a, LinearMap.trace_eq_matrix_trace K b,
      LinearMap.toMatrix_pow, M, N] using h i
  have he : M.charpolyRev = N.charpolyRev := by
    ext j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ k =>
        have h₁ := Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum M k
        have h₂ := Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum N k
        have hs : ∑ u ∈ Finset.antidiagonal k, M.charpolyRev.coeff u.1 * (M ^ (u.2+1)).trace =
            ∑ u ∈ Finset.antidiagonal k, N.charpolyRev.coeff u.1 * (N ^ (u.2+1)).trace := by
          apply Finset.sum_congr rfl
          intro u hu
          have := Finset.mem_antidiagonal.mp hu
          rw [ih u.1 (by omega), ht]
        exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k : (k : K) + 1 ≠ 0)
          (h₁.trans ((congrArg Neg.neg hs).trans h₂.symm))
  rw [← M.reverse_charpoly, ← N.reverse_charpoly] at he
  change (reflect M.charpoly.natDegree M.charpoly) = reflect N.charpoly.natDegree N.charpoly at he
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at he
  simp only [Fintype.card_fin, hd] at he
  have hh := congrArg (reflect (finrank K W)) he
  simpa only [reflect_reflect, M, N, LinearMap.charpoly_toMatrix] using hh

/-!
Source: A. Rojas León, *An effective criterion for finite monodromy of ℓ-adic sheaves*,
[arXiv:2207.07155v1](https://arxiv.org/pdf/2207.07155v1), proof of Theorem 4, p. 5, invokes
Deligne's Lemma 2.9 to identify geometrically constant factors from consecutive Frobenius traces.
The conjugacy criterion below over an arbitrary characteristic-zero field, without a splitting
hypothesis, is derived here.
-/

include charZero finiteV finiteW in
/-- **Deligne, Lemma 2.9**, in terms of linear conjugacy: two invertible
semisimple endomorphisms on spaces of dimensions at most `r` are linearly
conjugate exactly when their traces agree on any `2 * r` consecutive positive
powers. Over a general characteristic-zero field, semisimplicity is understood
as semisimplicity of the induced `K[X]`-module, as in Mathlib. -/
public theorem trace_powers_iff_linear_conjugate
    (A : Module.End K V) (B : Module.End K W) (r start : ℕ)
    (hV : Module.finrank K V ≤ r) (hW : Module.finrank K W ≤ r)
    (hA : IsUnit A) (hB : IsUnit B)
    (hsemisimpleA : A.IsSemisimple) (hsemisimpleB : B.IsSemisimple) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      LinearMap.trace K V (A ^ (start + k)) =
        LinearMap.trace K W (B ^ (start + k))) ↔
      ∃ e : V ≃ₗ[K] W, e.conj A = B := by
  classical
  constructor
  · intro ht
    by_cases hr : r = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (by omega : finrank K V = 0)
      have : Subsingleton W := Module.finrank_zero_iff.mp (by omega : finrank K W = 0)
      exact ⟨LinearEquiv.ofSubsingleton V W, Subsingleton.elim _ _⟩
    have h (p : K[X]) : LinearMap.trace K V (aeval A p) = LinearMap.trace K W (aeval B p) := by
      apply polynomial_traces A B r (start + 1) (Nat.pos_of_ne_zero hr) hV hW hA hB _ p
      intro i hi
      rw [show start + 1 + i = start + (i + 1) by omega]
      exact ht (i + 1) (by omega) (by omega)
    let _ : IsSemisimpleModule K[X] (AEval' A) := hsemisimpleA
    let _ : IsSemisimpleModule K[X] (AEval' B) := hsemisimpleB
    obtain ⟨e⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq (k := K) (A := K[X])
      (M := AEval' A) (N := AEval' B) (X := Set.univ) Submodule.span_univ (fun p _ ↦ by
        apply charpoly_of_power_traces
        intro j
        change LinearMap.trace K V ((aeval A p) ^ j) = LinearMap.trace K W ((aeval B p) ^ j)
        simpa only [map_pow] using h (p ^ j))
    let f := (AEval'.of A).trans ((e.restrictScalars K).trans (AEval'.of B).symm)
    refine ⟨f, ?_⟩
    ext y
    obtain ⟨v, rfl⟩ := f.surjective y
    rw [LinearEquiv.conj_apply_apply, f.symm_apply_apply]
    change (AEval'.of B).symm (e (AEval'.of A (A v))) = B ((AEval'.of B).symm (e _))
    rw [← AEval'.X_smul_of, map_smul, AEval'.of_symm_X_smul]
    rfl
  · rintro ⟨e, rfl⟩ k _ _
    have he := (e.conjAlgEquiv K).map_pow A (start + k)
    change e.conj (A ^ (start + k)) = (e.conj A) ^ (start + k) at he
    rw [← he, LinearMap.trace_conj']

end MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted
