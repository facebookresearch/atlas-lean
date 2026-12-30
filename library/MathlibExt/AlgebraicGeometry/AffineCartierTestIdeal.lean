/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import MathlibExt.AlgebraicGeometry.AffineCartierTraceIdeals
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The least nonzero ideal compatible with Cartier-linear maps

Let `R` be a Noetherian domain of characteristic `p` whose `p ^ e`-th power map is finite, with
`e ≠ 0`, and let `φ : R → R` be a nonzero `p^{-e}`-linear map (`CartierTrace`). Then some nonzero
element of `R` lies in every nonzero ideal `I` with `φ I ⊆ I`
(`exists_ne_zero_forall_mem_of_isCompatible`). Hence, for a family of such maps in which one map is
as above, the infimum of the nonzero ideals compatible with every map is nonzero
(`indexedCompatibleIdealInfimum_ne_bot`); by `isLeast_indexedCompatibleIdealInfimum` it is then the
least nonzero compatible ideal.
-/

public section

namespace MathlibExt.AlgebraicGeometry.AffineCartierTraceIdeals

open Matrix in
/-- Let `R` be a finite algebra over a domain `S` and `ψ : R → S` an `S`-linear form such that the
pairing `(z, w) ↦ ψ (z * w)` is nondegenerate. Then there are a nonzero `c : S` and finite families
`x`, `y` in `R` such that `c • z = ∑ i, ψ (y i * z) • x i` for every `z : R`. -/
private lemma exists_smul_eq_sum_smul {S R : Type*} [CommRing S] [IsDomain S] [CommRing R]
    [Algebra S R] [Module.Finite S R] (ψ : R →ₗ[S] S)
    (hψ : ∀ w, (∀ z, ψ (z * w) = 0) → w = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → R) (c : S),
      c ≠ 0 ∧ ∀ z, c • z = ∑ i, ψ (y i * z) • x i := by
  classical
  -- A linearly independent family `x` whose span contains `s • R` for some `s ≠ 0`.
  obtain ⟨_, v, hv⟩ := Module.Finite.exists_fin (R := S) (M := R)
  obtain ⟨I, hI, s, hs0, hs⟩ := exists_linearIndepOn_smul_mem_span hv
  let x (i : I) : R := v i
  have hx (z : R) : ∃ a : I → S, ∑ i, a i • x i = s • z := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Set.image_eq_range]
    exact hs z
  -- The Gram matrix of `x` has a nonzero determinant.
  let G : Matrix I I S := .of fun i j ↦ ψ (x i * x j)
  have hG (a : I → S) (i : I) : (G *ᵥ a) i = ψ (x i * ∑ j, a j • x j) := by
    simp [G, mulVec, dotProduct, Finset.mul_sum, mul_comm]
  have hdet : G.det ≠ 0 := by
    intro h
    obtain ⟨a, ha0, ha⟩ := exists_mulVec_eq_zero_iff.mpr h
    refine ha0 (funext (Fintype.linearIndependent_iff.mp hI a (hψ _ fun z ↦ ?_)))
    obtain ⟨b, hb⟩ := hx z
    have h0 : s * ψ (z * ∑ j, a j • x j) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← hb, Finset.sum_mul, map_sum]
      simp [← hG, ha]
    exact (mul_eq_zero.mp h0).resolve_left hs0
  -- Solve for the coordinates of `s • z` by Cramer's rule.
  refine ⟨I, inferInstance, fun i ↦ ∑ j, G.adjugate j i • x j, fun i ↦ s • x i, G.det * s,
    mul_ne_zero hdet hs0, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := hx z
  have hGa : G *ᵥ a = fun i ↦ ψ (s • x i * z) := by
    ext i
    rw [hG, ha, mul_smul_comm, smul_mul_assoc]
  calc (G.det * s) • z = ∑ j, (G.det • a) j • x j := by
        simp [mul_smul, ← ha, Finset.smul_sum]
    _ = ∑ j, (G.adjugate *ᵥ fun i ↦ ψ (s • x i * z)) j • x j := by
        rw [← hGa, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    _ = ∑ i, ψ (s • x i * z) • ∑ j, G.adjugate j i • x j := by
        simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
        simp only [smul_smul, mul_comm]

variable {R : Type} [CommRing R] {p e : ℕ}

/-- Let `φ` be a nonzero `p^{-e}`-linear map on a domain `R` of characteristic `p` whose `p ^ e`-th
power map is finite. Then there are a nonzero `d : R` and finite families `x`, `y` in `R` such that
`d * z = ∑ i, φ (y i * z) ^ p ^ e * x i` for every `z : R`. -/
private lemma exists_mul_eq_sum_pow_mul [IsDomain R] [Fact p.Prime] [CharP R p]
    (hR : (iterateFrobenius R p e).Finite) (φ : CartierTrace R p e) (hφ : φ.toAddMonoidHom ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → R) (d : R), d ≠ 0 ∧
      ∀ z, d * z = ∑ i, φ.toAddMonoidHom (y i * z) ^ p ^ e * x i := by
  let F := iterateFrobenius R p e
  have : Module.Finite F.range R :=
    RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite (f := F.rangeRestrict) hR)
  let ψ : R →ₗ[F.range] F.range :=
    { toFun := fun z ↦ F.rangeRestrict (φ.toAddMonoidHom z)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := by
        rintro ⟨_, a, rfl⟩ z
        change F.rangeRestrict (φ.toAddMonoidHom (a ^ p ^ e * z)) = _
        rw [φ.scalar, map_mul]
        rfl }
  have hψ (w : R) (hw : ∀ z, ψ (z * w) = 0) : w = 0 := by
    by_contra hw0
    refine hφ (AddMonoidHom.ext fun z ↦ ?_)
    have h : F (φ.toAddMonoidHom (z * w ^ (p ^ e - 1) * w)) = 0 := congrArg Subtype.val (hw _)
    have hz : z * w ^ (p ^ e - 1) * w = w ^ p ^ e * z := by
      rw [mul_assoc, pow_sub_one_mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_comm]
    rw [hz, φ.scalar, map_eq_zero_iff F (iterateFrobenius_inj R p e)] at h
    exact (mul_eq_zero.mp h).resolve_left hw0
  obtain ⟨ι, _, x, y, d, hd, h⟩ := exists_smul_eq_sum_smul ψ hψ
  exact ⟨ι, _, x, y, d, fun h0 ↦ hd (Subtype.ext h0), h⟩

/-- In a Noetherian domain, a nonzero ideal `I` with `d I ⊆ I ^ 2` contains a power of `d`. -/
private lemma exists_pow_mem_of_mul_mem_sq [IsDomain R] [IsNoetherianRing R] {d : R} {I : Ideal R}
    (hI : I ≠ ⊥) (h : ∀ z ∈ I, d * z ∈ I ^ 2) : ∃ n, d ^ n ∈ I := by
  obtain ⟨P, hP, -, hcoeff, h0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R
      (algebraMap R (Module.End R I) d) I (by
        rintro _ ⟨z, rfl⟩
        rw [Submodule.mem_smul_top_iff, smul_eq_mul, ← pow_two]
        exact h z z.2)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hroot : P.eval d = 0 := by
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h0
    have h1 : P.eval d * z = 0 := congrArg (fun f : Module.End R I ↦ (f ⟨z, hz⟩ : R)) h0
    exact (mul_eq_zero.mp h1).resolve_right hz0
  refine ⟨P.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hroot
  rw [eq_neg_of_add_eq_zero_right hroot]
  refine I.neg_mem (I.sum_mem fun k hk ↦ I.mul_mem_right _ (Ideal.pow_le_self ?_ (hcoeff k)))
  exact (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne'

-- Let `φ` be a nonzero `p^{-e}`-linear map, with `e ≠ 0`, on a Noetherian domain `R` of
-- characteristic `p` whose `p ^ e`-th power map is finite. Then some nonzero `t : R` lies in every
-- nonzero ideal `I` with `φ I ⊆ I`.
theorem exists_ne_zero_forall_mem_of_isCompatible [IsDomain R] [IsNoetherianRing R]
    [Fact p.Prime] [CharP R p] (he : e ≠ 0) (hR : (iterateFrobenius R p e).Finite)
    (φ : CartierTrace R p e) (hφ : φ.toAddMonoidHom ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ ∀ I : Ideal R, I ≠ ⊥ → IsCompatible φ I → t ∈ I := by
  have hq : 2 ≤ p ^ e := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow he p)
  obtain ⟨ι, _, x, y, d, hd, h⟩ := exists_mul_eq_sum_pow_mul hR φ hφ
  obtain ⟨u, hu⟩ : ∃ u, φ.toAddMonoidHom u ≠ 0 := by
    by_contra! h0
    exact hφ (AddMonoidHom.ext h0)
  refine ⟨(d * φ.toAddMonoidHom u) ^ 3, pow_ne_zero _ (mul_ne_zero hd hu), fun I hI hφI ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, d ^ m ∈ I := by
    refine exists_pow_mem_of_mul_mem_sq hI fun z hz ↦ ?_
    rw [h]
    refine sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hq ?_)
    exact Ideal.pow_mem_pow (hφI _ (I.mul_mem_left _ hz)) _
  -- Applying `φ` lowers the exponent of a power of `d * φ u` in `I`, down to `3`.
  have hstep (l : ℕ) (hl : (d * φ.toAddMonoidHom u) ^ (l + 4) ∈ I) :
      (d * φ.toAddMonoidHom u) ^ (l + 3) ∈ I := by
    have h1 : (d * φ.toAddMonoidHom u) ^ (l + 2) * φ.toAddMonoidHom u ∈ I := by
      rw [← φ.scalar, ← pow_mul]
      exact hφI _ (I.mul_mem_right _ (I.pow_mem_of_pow_mem hl (by nlinarith)))
    rw [pow_succ, mul_left_comm]
    exact I.mul_mem_left d h1
  have hdesc (l : ℕ) : (d * φ.toAddMonoidHom u) ^ (l + 3) ∈ I →
      (d * φ.toAddMonoidHom u) ^ 3 ∈ I := by
    induction l with
    | zero => exact id
    | succ l ih => exact fun hl ↦ ih (hstep l hl)
  refine hdesc m ?_
  rw [mul_pow, pow_add, mul_assoc]
  exact I.mul_mem_right _ hm

-- Let `φ i` be a `p^{-degree i}`-linear map on a Noetherian domain `R` of characteristic `p` for
-- every index `i`. If, for some `i`, the map `φ i` is nonzero, `degree i ≠ 0` and the
-- `p ^ degree i`-th power map of `R` is finite, then the infimum of the nonzero ideals compatible
-- with every `φ j` is nonzero.
theorem indexedCompatibleIdealInfimum_ne_bot [IsDomain R] [IsNoetherianRing R]
    [Fact p.Prime] [CharP R p] {ι : Type} (degree : ι → ℕ) (φ : ∀ i, CartierTrace R p (degree i))
    (i : ι) (hi : degree i ≠ 0) (hR : (iterateFrobenius R p (degree i)).Finite)
    (hφ : (φ i).toAddMonoidHom ≠ 0) : indexedCompatibleIdealInfimum degree φ ≠ ⊥ := by
  obtain ⟨t, ht0, ht⟩ := exists_ne_zero_forall_mem_of_isCompatible hi hR (φ i) hφ
  exact (Submodule.ne_bot_iff _).mpr
    ⟨t, Submodule.mem_sInf.mpr fun I hI ↦ ht I hI.1 (hI.2 i), ht0⟩

end MathlibExt.AlgebraicGeometry.AffineCartierTraceIdeals
