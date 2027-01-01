/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Bezout

/-!
# Tests for the intersection multiplicity of projective Bézout

On the projective line over an algebraically closed field `K`, the form `X₀ ^ k` with `k ≥ 1`
vanishes only at the point `[0 : 1]`. We check that its intersection multiplicity there is `k`,
without using Bézout's theorem.
-/

namespace MetaMathlibExt

open MvPolynomial
open MathlibExt.AlgebraicGeometry.BezoutWanted.AlgebraicGeometry
  (ProjSpace vanishingSet chartIndex chartIndex_rep_ne_zero affineConeCoord
    intersectionMultiplicity)
open MathlibExt.AlgebraicGeometry.Bezout (localRingAt finrank_eq_finsum_length)

variable {K : Type*} [Field K]

/-- The intersection multiplicity is the length of the quotient of the local ring at the affine
cone coordinates by the extension of `(f_1, …, f_n, X_i - 1)`, `i` the chart index. -/
private lemma intersectionMultiplicity_eq_length {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) K) (p : ProjSpace K n) {q : Fin (n + 1) → K}
    {i : Fin (n + 1)} (hq : affineConeCoord p = q) (hi : chartIndex p = i) :
    intersectionMultiplicity f p =
      Module.length (localRingAt q)
        (localRingAt q ⧸
          (Ideal.span (Set.range f ∪ {X i - C 1})).map (algebraMap _ (localRingAt q))) := by
  subst hq hi
  rw [Ideal.map_span, Set.image_union, Set.image_singleton, ← Set.range_comp]
  rfl

private lemma vec_ne_zero : (![0, 1] : Fin 2 → K) ≠ 0 := fun h => by
  simpa using congrFun h 1

/-- At a point of the projective line whose representative has first coordinate `0`, the chart
index is `1` and the affine cone coordinates are `(0, 1)`. -/
private lemma chart_of_rep_zero (p : ProjSpace K 1) (hp : p.rep 0 = 0) :
    chartIndex p = 1 ∧ affineConeCoord p = ![0, 1] := by
  have h := chartIndex_rep_ne_zero p
  have hi : chartIndex p = 1 := by
    revert h
    generalize chartIndex p = i
    fin_cases i <;> simp [hp]
  refine ⟨hi, funext fun j => ?_⟩
  rw [hi] at h
  fin_cases j <;> simp [affineConeCoord, hi, hp, h]

private lemma rep_mk_zero :
    (Projectivization.mk K ![0, 1] vec_ne_zero : ProjSpace K 1).rep 0 = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (vec_ne_zero (K := K))
  rw [← ha]
  simp

/-- For `k ≥ 1`, the only zero of `X₀ ^ k` on the projective line is `[0 : 1]`. -/
private lemma vanishingSet_X_pow {k : ℕ} (hk : k ≠ 0) :
    vanishingSet (n := 1) (X 0 ^ k : MvPolynomial (Fin 2) K) =
      {Projectivization.mk K ![0, 1] vec_ne_zero} := by
  ext p
  simp only [vanishingSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, map_pow, eval_X,
    pow_eq_zero_iff hk]
  refine ⟨fun hp => ?_, fun hp => hp ▸ rep_mk_zero⟩
  rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
  exact ⟨p.rep 1, funext fun j => by fin_cases j <;> simp [hp]⟩

/-- The ideal `(X₀ ^ k, X₁ - 1)` of `K[X₀, X₁]`. -/
private noncomputable abbrev J (k : ℕ) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span (Set.range ![X 0 ^ k] ∪ {X 1 - C 1})

/-- The evaluation `X₀ ↦ X`, `X₁ ↦ 1` kills `(X₀ ^ k, X₁ - 1)`. -/
private lemma J_le_ker (k : ℕ) :
    J k ≤ RingHom.ker (aeval (R := K) ![AdjoinRoot.root (Polynomial.X ^ k : Polynomial K), 1]) := by
  rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff]
  refine ⟨fun j => ?_, ?_⟩
  · rw [SetLike.mem_coe, RingHom.mem_ker, Fin.fin_one_eq_zero j]
    simp only [Matrix.cons_val_zero, map_pow, aeval_X]
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  · simp

/-- The map `K[X₀, X₁] / (X₀ ^ k, X₁ - 1) → K[X] / (X ^ k)`, `X₀ ↦ X`, `X₁ ↦ 1`. -/
private noncomputable def toAdjoin (k : ℕ) :
    (MvPolynomial (Fin 2) K ⧸ J k) →ₐ[K] AdjoinRoot (Polynomial.X ^ k : Polynomial K) :=
  Ideal.Quotient.liftₐ _ (aeval ![AdjoinRoot.root _, 1]) fun _ ha =>
    (RingHom.mem_ker).1 (J_le_ker k ha)

private lemma toAdjoin_mk (k : ℕ) (g : MvPolynomial (Fin 2) K) :
    toAdjoin k (Ideal.Quotient.mk _ g) = aeval ![AdjoinRoot.root _, 1] g :=
  rfl

private lemma X_pow_mem_J (k : ℕ) : (X 0 ^ k : MvPolynomial (Fin 2) K) ∈ J k :=
  Ideal.subset_span (Or.inl ⟨0, rfl⟩)

private lemma X_sub_mem_J (k : ℕ) : (X 1 - C 1 : MvPolynomial (Fin 2) K) ∈ J k :=
  Ideal.subset_span (Or.inr rfl)

/-- The map `K[X] / (X ^ k) → K[X₀, X₁] / (X₀ ^ k, X₁ - 1)`, `X ↦ X₀`. -/
private noncomputable def ofAdjoin (k : ℕ) :
    AdjoinRoot (Polynomial.X ^ k : Polynomial K) →ₐ[K] (MvPolynomial (Fin 2) K ⧸ J k) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K _) (Ideal.Quotient.mk _ (X 0)) (by
    rw [Polynomial.eval₂_X_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (X_pow_mem_J k))

/-- `K[X₀, X₁] / (X₀ ^ k, X₁ - 1)` is isomorphic to `K[X] / (X ^ k)`. -/
private noncomputable def quotEquiv (k : ℕ) :
    (MvPolynomial (Fin 2) K ⧸ J k) ≃ₐ[K] AdjoinRoot (Polynomial.X ^ k : Polynomial K) :=
  AlgEquiv.ofAlgHom (toAdjoin k) (ofAdjoin k)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, ofAdjoin, AdjoinRoot.liftAlgHom_root, toAdjoin_mk]
      simp))
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      rw [toAdjoin_mk, aeval_X]
      fin_cases i
      · simp [ofAdjoin, AdjoinRoot.liftAlgHom_root]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_one]
        refine (Ideal.Quotient.eq.2 ?_).symm
        simpa using X_sub_mem_J (K := K) k)

private lemma X_pow_ne_zero (k : ℕ) : (Polynomial.X ^ k : Polynomial K) ≠ 0 :=
  pow_ne_zero k Polynomial.X_ne_zero

private instance instFiniteDimensionalQuotJ (k : ℕ) :
    FiniteDimensional K (MvPolynomial (Fin 2) K ⧸ J k) :=
  haveI := (AdjoinRoot.powerBasis (X_pow_ne_zero (K := K) k)).finite
  LinearEquiv.finiteDimensional (quotEquiv k).symm.toLinearEquiv

private lemma finrank_quot (k : ℕ) : Module.finrank K (MvPolynomial (Fin 2) K ⧸ J k) = k := by
  rw [(quotEquiv k).toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis (X_pow_ne_zero k)).finrank,
    AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]

/-- For `k ≥ 1`, the only zero of `(X₀ ^ k, X₁ - 1)` is `(0, 1)`. -/
private lemma zeroSet_eq {k : ℕ} (hk : k ≠ 0) :
    {v : Fin 2 → K | ∀ g ∈ J k, eval v g = 0} = {![0, 1]} := by
  ext v
  change J k ≤ RingHom.ker (eval v) ↔ _
  simp only [J, Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, Set.mem_singleton_iff,
    Matrix.cons_val_fin_one, forall_const, map_pow, eval_X, pow_eq_zero_iff hk, map_sub, eval_C,
    sub_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j <;> simp [h0, h1]
  · rintro rfl
    simp

/-- The intersection multiplicity of `X₀ ^ k` at `[0 : 1]` is `k`, for `k ≥ 1`. -/
private lemma intersectionMultiplicity_X_pow [IsAlgClosed K] {k : ℕ} (hk : k ≠ 0) :
    intersectionMultiplicity (n := 1) ![X 0 ^ k]
      (Projectivization.mk K ![0, 1] vec_ne_zero) = k := by
  obtain ⟨hi, hq⟩ := chart_of_rep_zero _ (rep_mk_zero (K := K))
  rw [intersectionMultiplicity_eq_length _ _ hq hi]
  obtain ⟨-, h⟩ := finrank_eq_finsum_length (J (K := K) k)
  rw [zeroSet_eq hk, finsum_mem_singleton, finrank_quot] at h
  exact h.symm

/-- The double zero of `X₀ ^ 2` at `[0 : 1]` on the projective line has multiplicity `2`. -/
example [IsAlgClosed K] :
    intersectionMultiplicity (n := 1) ![X 0 ^ 2]
      (Projectivization.mk K ![0, 1] vec_ne_zero) = 2 :=
  intersectionMultiplicity_X_pow two_ne_zero

/-- The simple zero of `X₀` at `[0 : 1]` on the projective line has multiplicity `1`. -/
example [IsAlgClosed K] :
    intersectionMultiplicity (n := 1) ![X 0]
      (Projectivization.mk K ![0, 1] vec_ne_zero) = 1 := by
  simpa using intersectionMultiplicity_X_pow (K := K) one_ne_zero

/-- Summing over the zero set of `X₀ ^ 2` gives its degree `2`, as Bézout's theorem predicts. -/
example [IsAlgClosed K] :
    ∑ᶠ p ∈ vanishingSet (n := 1) (X 0 ^ 2 : MvPolynomial (Fin 2) K),
      intersectionMultiplicity (n := 1) ![X 0 ^ 2] p = 2 := by
  rw [vanishingSet_X_pow two_ne_zero, finsum_mem_singleton,
    intersectionMultiplicity_X_pow two_ne_zero]
  rfl

end MetaMathlibExt
