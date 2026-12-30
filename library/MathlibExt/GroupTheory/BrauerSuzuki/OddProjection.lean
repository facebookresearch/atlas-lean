/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
import MathlibExt.RepresentationTheory.CharacterInnerProduct
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Group

/-!
# The odd spectral projection of an integral central kernel

An integral class function with rational character coefficients gives a convolution matrix
with integral eigenvalues. An integer polynomial separates the even and odd eigenvalues.
The resulting scaled projection identity holds on the regular space, not just on characters:
the column at the identity is obtained from a class function, and determines all the others.
-/

noncomputable section

namespace BrauerSuzuki

open Finset Polynomial Matrix BurnsidePaqb

variable {I : Type*} [Fintype I]

private def evenRoots (z : I → ℤ) : ℤ[X] :=
  ∏ i ∈ univ.filter (fun i => Even (z i)), (X - C (z i))

private def scale (z : I → ℤ) : ℤ :=
  ∏ i ∈ univ.filter (fun i => Odd (z i)), (evenRoots z).eval (z i)

private def cut (z : I → ℤ) : ℤ[X] :=
  C (scale z) - ∏ i ∈ univ.filter (fun i => Odd (z i)),
    (C ((evenRoots z).eval (z i)) - evenRoots z)

private lemma cut_odd (z : I → ℤ) (i : I) (hi : Odd (z i)) :
    (cut z).eval (z i) = scale z := by
  classical
  rw [cut, eval_sub, eval_C, eval_prod]
  rw [prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hi⟩) (by simp), sub_zero]

private lemma cut_even (z : I → ℤ) (i : I) (hi : Even (z i)) :
    (cut z).eval (z i) = 0 := by
  classical
  have he : (evenRoots z).eval (z i) = 0 := by
    rw [evenRoots, eval_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hi⟩) (by simp)
  rw [cut, eval_sub, eval_C, eval_prod]
  simp only [eval_sub, eval_C, he, sub_zero, scale, sub_self]

private lemma odd_scale (z : I → ℤ) : Odd (scale z) := by
  unfold scale
  apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro i hi
  rw [evenRoots, eval_prod]
  apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
  intro j hj
  simp only [eval_sub, eval_X, eval_C]
  exact (mem_filter.mp hi).2.sub_even (mem_filter.mp hj).2

variable {G : Type} [Group G] [Fintype G]

private def invariant (A : Matrix G G ℤ) :=
  ∀ g x y z, A (g * y * x) (g * z * x) = A y z

private lemma invariant_mul {A B : Matrix G G ℤ} (ha : invariant A) (hb : invariant B) :
    invariant (A * B) := by
  intro g x y z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_equiv ((Equiv.mulLeft g).trans (Equiv.mulRight x))
  intro t
  change _ = A (g * y * x) (g * t * x) * B (g * t * x) (g * z * x)
  rw [ha, hb]

private lemma invariant_poly [DecidableEq G] {A : Matrix G G ℤ} (ha : invariant A)
    (p : ℤ[X]) : invariant (aeval A p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro g x y z
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, Matrix.one_apply, mul_left_inj, mul_right_inj]
  | add p q hp hq =>
    intro g x y z
    rw [map_add, Matrix.add_apply, Matrix.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact invariant_mul ih ha

omit [Group G] in
private lemma poly_action [DecidableEq G] {A : Matrix G G ℤ} {v : G → ℂ} {s : ℂ}
    (h : A.map (Int.castRingHom ℂ) *ᵥ v = s • v) (p : ℤ[X]) :
    (aeval A p).map (Int.castRingHom ℂ) *ᵥ v = aeval s p • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.map_smul _ _ (by simp),
      Matrix.map_one _ (by simp) (by simp), smul_mulVec, one_mulVec]
    ext x
    simp [Pi.smul_apply]
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.map_add _ (map_add _), add_mulVec, hp, hq, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval A), map_mul (aeval s), aeval_X, aeval_X,
      Matrix.map_mul,
      ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm s]

private lemma integral_scalar {A : Matrix G G ℤ} {v : G → ℂ} {s : ℂ}
    (h : A.map (Int.castRingHom ℂ) *ᵥ v = s • v) (hv : v 1 ≠ 0)
    (hs : ∃ q : ℚ, (q : ℂ) = s) : ∃ z : ℤ, (z : ℂ) = s := by
  classical
  obtain ⟨q, rfl⟩ := hs
  have hi : IsIntegral ℤ ((algebraMap ℚ ℂ) q) := by
    refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
    have he := congrFun (poly_action h A.charpoly) 1
    rw [Matrix.aeval_self_charpoly, Matrix.map_zero _ (map_zero _), zero_mulVec,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hv
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
  refine ⟨z, ?_⟩
  rw [← hz]
  simp

omit [Fintype G] in
/-- The degree of an irreducible character of a finite group is nonzero by
`CharacterTheory.finrank_pos_of_isIrreducible` applied to its representative. -/
public theorem degree_ne_zero [Finite G] (i : Irr G) : Irr.charFun G i 1 ≠ 0 := by
  have := (Irr.repBundle G i).2
  have := irreducible_of_simple_fdrep G (Irr.repBundle G i).1
  let ρ : Representation ℂ G ↥(Irr.repBundle G i).1 := (Irr.repBundle G i).1.ρ
  rw [Irr.charFun_one]
  exact Nat.cast_ne_zero.mpr (CharacterTheory.finrank_pos_of_isIrreducible ρ).ne'

/-- For an irreducible character of a finite group, the mean at the product of a random
conjugate of `t` with `a` equals the product of the values at `t` and `a` divided by the
degree, by `CharacterTheory.groupAverage_comp_comp_inv_eq_trace_smul`. -/
public theorem average_product (i : Irr G) (t a : G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, Irr.charFun G i (g * t * g⁻¹ * a) =
      Irr.charFun G i t / Irr.charFun G i 1 * Irr.charFun G i a := by
  have := (Irr.repBundle G i).2
  have := irreducible_of_simple_fdrep G (Irr.repBundle G i).1
  let V := ↥(Irr.repBundle G i).1
  let ρ : Representation ℂ G V := (Irr.repBundle G i).1.ρ
  have h := CharacterTheory.groupAverage_comp_comp_inv_eq_trace_smul ρ (ρ t)
  apply_fun (fun f : V →ₗ[ℂ] V => LinearMap.trace ℂ V (f ∘ₗ ρ a)) at h
  have comp (f : G → V →ₗ[ℂ] V) : (∑ g, f g) ∘ₗ ρ a = ∑ g, (f g ∘ₗ ρ a) := by
    ext v
    simp [LinearMap.sum_apply]
  simp only [LinearMap.smul_comp, comp, LinearMap.id_comp, map_smul, map_sum,
    smul_eq_mul] at h
  rw [Irr.charFun_one]
  simp only [Irr.charFun_eq_repBundle_char]
  change _ = LinearMap.trace ℂ V (ρ t) / (Module.finrank ℂ V : ℂ) * LinearMap.trace ℂ V (ρ a)
  rw [← h]
  apply congrArg (fun z : ℂ => (Nat.card G : ℂ)⁻¹ * z)
  apply sum_congr rfl
  intro g _
  change LinearMap.trace ℂ V (ρ (g * t * g⁻¹ * a)) = _
  simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]

private def kernel (h : G → ℤ) : Matrix G G ℤ := of fun x y => h (y * x⁻¹)

private def scalarAt (h : G → ℤ) (i : Irr G) : ℂ :=
  (∑ g, (h g : ℂ) * Irr.charFun G i g) / Irr.charFun G i 1

private lemma kernel_action (h : G → ℤ) (hc : ∀ g x, h (g * x * g⁻¹) = h x) (i : Irr G) :
    (kernel h).map (Int.castRingHom ℂ) *ᵥ Irr.charFun G i = scalarAt h i • Irr.charFun G i := by
  funext a
  have he (x : G) : ∑ g, (h g : ℂ) * Irr.charFun G i (g * a) =
      ∑ g, (h g : ℂ) * Irr.charFun G i (x * g * x⁻¹ * a) := by
    symm
    apply Fintype.sum_equiv (MulAut.conj x).toEquiv
    intro g
    change _ = (h (x * g * x⁻¹) : ℂ) * Irr.charFun G i (x * g * x⁻¹ * a)
    rw [hc]
  calc
    _ = ∑ g, (h g : ℂ) * Irr.charFun G i (g * a) := by
      symm
      apply Fintype.sum_equiv (Equiv.mulRight a)
      intro g
      change _ = (h (g * a * a⁻¹) : ℂ) * Irr.charFun G i (g * a)
      rw [mul_inv_cancel_right]
    _ = (Nat.card G : ℂ)⁻¹ * ∑ x : G, ∑ g, (h g : ℂ) * Irr.charFun G i (x * g * x⁻¹ * a) := by
      simp_rw [← he, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [inv_mul_cancel_left₀ (NeZero.ne _)]
    _ = _ := by
      rw [Pi.smul_apply, smul_eq_mul, scalarAt, sum_comm, mul_sum, sum_div, sum_mul]
      apply sum_congr rfl
      intro g _
      rw [← mul_sum, mul_left_comm, average_product]
      ring

private lemma sq_of_diagonal {D : Matrix G G ℤ} (hi : invariant D) (c : ℤ)
    (a : Irr G → ℂ) (ha : ∀ i, a i = 0 ∨ a i = c)
    (hd : ∀ i, D.map (Int.castRingHom ℂ) *ᵥ Irr.charFun G i = a i • Irr.charFun G i) :
    ∀ x y, ∑ z, D x z * D z y = c * D x y := by
  classical
  let E := D.map (Int.castRingHom ℂ)
  have hδ : E *ᵥ E *ᵥ deltaOne G = (c : ℂ) • (E *ᵥ deltaOne G) := by
    rw [classfun_expand G (deltaOne_classfun G)]
    simp only [mulVec_sum, mulVec_smul, smul_sum]
    apply sum_congr rfl
    intro i _
    have he : E *ᵥ Irr.charFun G i = a i • Irr.charFun G i := hd i
    rw [he, mulVec_smul, he]
    rcases ha i with hz | hz
    · simp [hz]
    · rw [hz]
      exact smul_comm ..
  have hcol (x : G) : (E *ᵥ deltaOne G) x = E x 1 := by
    simp [Matrix.mulVec, dotProduct, deltaOne]
  have hs (x : G) : ∑ z, D x z * D z 1 = c * D x 1 := by
    apply Int.cast_injective (α := ℂ)
    have he := congrFun hδ x
    rw [Pi.smul_apply, smul_eq_mul, hcol] at he
    change ∑ z, E x z * (E *ᵥ deltaOne G) z = _ at he
    simp only [hcol] at he
    push_cast
    exact he
  intro x y
  have hr (a b : G) : D (a * y) (b * y) = D a b := by simpa using hi 1 y a b
  calc
    _ = ∑ z, D (x * y⁻¹) z * D z 1 := by
      symm
      apply Fintype.sum_equiv (Equiv.mulRight y)
      intro z
      change _ = D x (z * y) * D (z * y) y
      simpa using congrArg₂ (· * ·) (hr (x * y⁻¹) z).symm (hr z 1).symm
    _ = _ := by rw [hs, ← hr (x * y⁻¹) 1]; simp

private lemma cut_action [DecidableEq G] (h : G → ℤ) (hc : ∀ g x, h (g * x * g⁻¹) = h x)
    (z : Irr G → ℤ) (hz : ∀ i, (z i : ℂ) = scalarAt h i) (i : Irr G) :
    (aeval (kernel h) (cut z)).map (Int.castRingHom ℂ) *ᵥ Irr.charFun G i =
      (((cut z).eval (z i) : ℤ) : ℂ) • Irr.charFun G i := by
  rw [poly_action (kernel_action h hc i), ← hz]
  congr 1
  change aeval ((algebraMap ℤ ℂ) (z i)) (cut z) = _
  rw [aeval_algebraMap_apply]
  simp [aeval_def]

/-- On a finite group, let `h` be a central integral function with odd sum and rational
sums against all irreducible characters. There is a bi-translation invariant integral
matrix squaring to an odd multiple of itself. It acts diagonally on irreducible characters,
by that multiple on the trivial character and by zero for each vanishing sum against `h`. -/
public theorem odd_projection (h : G → ℤ) (hc : ∀ g x, h (g * x * g⁻¹) = h x)
    (ho : Odd (∑ g, h g))
    (hq : ∀ i : Irr G, ∃ q : ℚ, (q : ℂ) = ∑ g, (h g : ℂ) * Irr.charFun G i g) :
    ∃ (D : Matrix G G ℤ) (c : ℤ) (a : Irr G → ℂ), Odd c ∧
      (∀ x y, ∑ z, D x z * D z y = c * D x y) ∧
      (∀ g x y z, D (g * y * x) (g * z * x) = D y z) ∧
      (∀ i, D.map (Int.castRingHom ℂ) *ᵥ Irr.charFun G i = a i • Irr.charFun G i) ∧
      a (Irr.triv G) = c ∧ (∀ i, (∑ g, (h g : ℂ) * Irr.charFun G i g) = 0 → a i = 0) := by
  classical
  have hi : invariant (kernel h) := by
    intro g x y z
    change h (g * z * x * (g * y * x)⁻¹) = h (z * y⁻¹)
    rw [show g * z * x * (g * y * x)⁻¹ = g * (z * y⁻¹) * g⁻¹ by group, hc]
  have hz' (i : Irr G) : ∃ n : ℤ, (n : ℂ) = scalarAt h i := by
    apply integral_scalar (kernel_action h hc i) (degree_ne_zero i)
    obtain ⟨q, hq⟩ := hq i
    refine ⟨q / Module.finrank ℂ ↥(Irr.repBundle G i).1, ?_⟩
    simp only [scalarAt, Rat.cast_div, Rat.cast_natCast, hq, Irr.charFun_one]
  choose z hz using hz'
  let a (i : Irr G) := (((cut z).eval (z i) : ℤ) : ℂ)
  have ha (i : Irr G) : a i = 0 ∨ a i = scale z := by
    rcases Int.even_or_odd (z i) with he | ho
    · left; simp [a, cut_even z i he]
    · right; simp only [a, cut_odd z i ho]
  have hd := cut_action h hc z hz
  have hinv := invariant_poly hi (cut z)
  refine ⟨_, scale z, a, odd_scale z, sq_of_diagonal hinv _ a ha hd, hinv, hd, ?_, ?_⟩
  · have ht : z (Irr.triv G) = ∑ g, h g := by
      apply Int.cast_injective (α := ℂ)
      rw [hz]
      simp [scalarAt, Irr.charFun_triv]
    simp only [a, cut_odd z _ (show Odd (z (Irr.triv G)) by rwa [ht])]
  · intro i he
    have hi : z i = 0 := by
      apply Int.cast_injective (α := ℂ)
      rw [hz, scalarAt, he, zero_div, Int.cast_zero]
    simp [a, cut_even z i (hi.symm ▸ Even.zero)]

end BrauerSuzuki
