/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`ZInQKernel/Contrib/OneProof/Ms7TS/Reduction.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`da12dc6bb96c11475f537fada92c3ed37f178376`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.

Changes from the source (its section `Frobenius`, with `red_map_frob` and
`exists_tateEquiv_frob`):
- `σ` is an automorphism of `K` that is a Frobenius element at `O` in the sense of
  `ValuationSubring.IsFrobeniusAt`, and `ρ` vanishes on the maximal ideal of `O`; the source's
  hypotheses, that `σ` preserves `O` and that `ρ (σ o) = ρ o ^ q`, are derived from these.
- The reduction takes values in any field `L` over the finite field `k` (algebraically closed for
  the Tate modules), not only in `AlgebraicClosure k`.
- The `ℓ`-adic Tate module, for every prime `ℓ` that is a unit of `O`, replaces the `2`-adic one,
  and an equation for `IsGoodModel.reduceTateModule` replaces the existential statement.
- The source's `frobPts`, `T2Red` and `frobT`, defined in
  `ZInQKernel/Contrib/OneProof/Ms7HK/Frobenius.lean` at the same commit, are not used: the
  statements use `Point.map` of `FiniteField.frobeniusAlgHom k L` and `TateModule.mapLinearMap`.
- Not in the source: the trace and determinant statements and the statement over
  `AlgebraicClosure ℚ`.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReductionGalois
public import MathlibExt.RingTheory.Valuation.FrobeniusExists

/-!
# Reduction of torsion points: Frobenius elements

Let `F → K` and `k → L` be fields, `O` a valuation subring of `K`, `W` a good model over `F` at `O`
(`hW : W.IsGoodModel O`), `Er` a Weierstrass curve over `k`, and `ρ : O →+* L` a ring homomorphism
carrying the `O`-form of `W` to `Er` over `L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`), as in
`AlgebraicGeometry/EllipticCurve/TorsionReduction` and
`AlgebraicGeometry/EllipticCurve/TorsionReductionGalois`. Suppose moreover that `k` is finite, with
`q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be an automorphism of `K`
over `F` that is a Frobenius element at `O` for `q` (`ValuationSubring.IsFrobeniusAt`: `σ` lies in
the decomposition group of `O` and acts on the residue field of `O` by `x ↦ x ^ q`). This file
shows that reduction carries the action of `σ` to that of the arithmetic Frobenius
`FiniteField.frobeniusAlgHom k L`, the `k`-algebra endomorphism `x ↦ x ^ q` of `L`:

* `WeierstrassCurve.IsGoodModel.reducePoint_map_of_isFrobeniusAt`: on points.
* `WeierstrassCurve.IsGoodModel.reduceTateModule_map_of_isFrobeniusAt`: on `ℓ`-adic Tate modules,
  through `IsGoodModel.reduceTateModule`, if `K` and `L` are algebraically closed and `ℓ` is a
  prime that is a unit of `O`.
* `WeierstrassCurve.IsGoodModel.trace_mapLinearMap_of_isFrobeniusAt` and
  `WeierstrassCurve.IsGoodModel.det_mapLinearMap_of_isFrobeniusAt`: in the same setting, `σ` on
  `T_ℓ(W(K))` and the arithmetic Frobenius on `T_ℓ(Er(L))` have the same trace and the same
  determinant.
* `WeierstrassCurve.IsGoodModel.exists_isFrobeniusAt_reduceTateModule_map`: for a Weierstrass
  curve over `ℚ`, a valuation subring of `AlgebraicClosure ℚ` lying over a prime `p` and a
  reduction to a curve over `ZMod p`, some Frobenius element at `O` for `p`
  (`ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime`) acts on the `ℓ`-adic Tate module as
  the arithmetic Frobenius `x ↦ x ^ p` does on that of the reduction.

For `τ` the arithmetic Frobenius, the compatibility `ρ (σ o) = τ (ρ o)` required by
`IsGoodModel.reducePoint_map` and `IsGoodModel.reduceTateModule_map` reads `ρ (σ o) = ρ o ^ q`;
a Frobenius element at `O` satisfies it because `ρ` vanishes on the maximal ideal of `O`.

## References

* J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006,
  https://www.jmilne.org/math/Books/ectext6.pdf: Chapter V, §8, pp. 222–223 (for a prime `𝔭` over
  `p` of the ring of integers `𝒪_K` of a finite Galois extension `K` of `ℚ`, the decomposition
  group of `𝔭` maps onto `Gal(k(𝔭)/𝔽_p)`, isomorphically if and only if `p` is unramified in `K`;
  a Frobenius element `F_𝔭` at `𝔭` is an element of the decomposition group mapping to `x ↦ x^p`,
  that is, an element with `F_𝔭 𝔭 = 𝔭` and `F_𝔭 x ≡ x^p mod 𝔭` for all `x ∈ 𝒪_K`; it is a lift
  determined up to the kernel of that map, the inertia group of `𝔭`, and it is unique exactly when
  `p` is unramified in `K`), and Proposition 8.3
  with its proof, p. 224 (for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a prime
  `p ≠ ℓ`, the reduction map `P ↦ P̄` induces an isomorphism `T_ℓ E → T_ℓ E_p`, and a Frobenius
  element at `p` and the arithmetic Frobenius `x ↦ x^p` on the algebraic closure of `𝔽_p` have the
  same action on `T_ℓ E`, so that `Tr(ρ_ℓ(F_p) | T_ℓ E)` is the trace of that Frobenius on
  `T_ℓ E_p`; Milne then evaluates this trace as `p + 1 - N_p(E)` by his (7.5)).
-/

public section

noncomputable section

open scoped Pointwise

open WeierstrassCurve.Affine

namespace WeierstrassCurve.IsGoodModel

open MathlibExt.Algebra.Module.Torsion

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {O : ValuationSubring K}

/-- A Frobenius element at `O` preserves `O`. -/
private theorem comap_eq_of_isFrobeniusAt {σ : K ≃ₐ[F] K} {q : ℕ} (h : O.IsFrobeniusAt σ q) :
    O.comap ((σ : K →ₐ[F] K) : K →+* K) = O := by
  have hσ : σ • O = O := MulAction.mem_stabilizer_iff.mp h.mem_decompositionSubgroup
  ext x
  rw [ValuationSubring.mem_comap]
  change σ x ∈ O ↔ x ∈ O
  conv_lhs => rw [← hσ]
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← AlgEquiv.smul_def, inv_smul_smul]

/-- A Frobenius element at `O` for `q` acts on the residue field of `O` by `x ↦ x ^ q`. -/
private theorem residue_eq_pow_of_isFrobeniusAt {σ : K ≃ₐ[F] K} {q : ℕ}
    (h : O.IsFrobeniusAt σ q) (o : O) (ho : σ o ∈ O) :
    IsLocalRing.residue O ⟨σ o, ho⟩ = IsLocalRing.residue O o ^ q := by
  have e : (⟨σ o, ho⟩ : O) =
      (⟨σ, h.mem_decompositionSubgroup⟩ : O.decompositionSubgroup F) • o := Subtype.ext rfl
  rw [e, IsLocalRing.ResidueField.residue_smul, h.smul_residue_eq]

/-- If `ρ` vanishes on the maximal ideal of `O`, a Frobenius element `σ` at `O` for `q` satisfies
`ρ (σ o) = ρ o ^ q`. -/
private theorem apply_eq_pow_of_isFrobeniusAt {R : Type*} [CommRing R] {ρ : O →+* R}
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) {σ : K ≃ₐ[F] K} {q : ℕ}
    (h : O.IsFrobeniusAt σ q) (o : O) (ho : σ o ∈ O) : ρ ⟨σ o, ho⟩ = ρ o ^ q := by
  have h2 : (⟨σ o, ho⟩ : O) - o ^ q ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow,
      residue_eq_pow_of_isFrobeniusAt h o ho, sub_self]
  have h3 := hρm h2
  rwa [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at h3

section Frobenius

variable {W : WeierstrassCurve F} {k L : Type*} [Field k] [Field L] [Algebra k L]
  {hW : W.IsGoodModel O} {Er : WeierstrassCurve k} {ρ : O →+* L}
  (hρ : hW.model.toAffine.map ρ = Er⁄L)

include hρ

/-- **Reduction carries a Frobenius element at `O` to the arithmetic Frobenius.** In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), suppose that
`k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be an
automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`: `σ` lies in the decomposition group of `O` and acts on the
residue field of `O` by `x ↦ x ^ q`). Then for every point `P` of `W⁄K`,
`reducePoint hρ (σ P) = φ (reducePoint hρ P)`, where `φ = FiniteField.frobeniusAlgHom k L` is the
arithmetic Frobenius `x ↦ x ^ q` of `L`, and `σ` and `φ` act on points through
`WeierstrassCurve.Affine.Point.map`. -/
theorem reducePoint_map_of_isFrobeniusAt [Fintype k] [DecidableEq K] [DecidableEq L]
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) {σ : K ≃ₐ[F] K}
    (hσ : O.IsFrobeniusAt σ (Fintype.card k)) (P : (W⁄K).Point) :
    reducePoint hρ (Point.map (W' := W) (σ : K →ₐ[F] K) P) =
      Point.map (W' := Er) (FiniteField.frobeniusAlgHom k L) (reducePoint hρ P) :=
  reducePoint_map hρ (σ : K →ₐ[F] K) (comap_eq_of_isFrobeniusAt hσ)
    (FiniteField.frobeniusAlgHom k L) (apply_eq_pow_of_isFrobeniusAt hρm hσ) P

section TateModule

variable [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Conjugation by `reduceTateModule` carries the map of Tate modules induced by `σ` to the one
induced by a compatible `τ`. -/
private theorem conj_reduceTateModule (hℓ : (ℓ : K) ∉ O.nonunits) (σ : K →ₐ[F] K)
    (hσ : O.comap (σ : K →+* K) = O) (τ : L →ₐ[k] L)
    (hτ : ∀ (o : O) (h : σ o ∈ O), ρ ⟨σ o, h⟩ = τ (ρ o)) :
    (reduceTateModule hρ hℓ).conj (TateModule.mapLinearMap (Point.map (W' := W) σ)) =
      TateModule.mapLinearMap (Point.map (W' := Er) τ) := by
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearEquiv.conj_apply_apply, reduceTateModule_map hρ hℓ σ hσ τ hτ,
    LinearEquiv.apply_symm_apply]

variable [Fintype k]

/-- **On Tate modules, reduction carries a Frobenius element at `O` to the arithmetic
Frobenius.** In the setting of `IsGoodModel.reduceTateModule` (fields `F → K` and `k → L`, a
valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`, with `K` and `L` algebraically closed and `ℓ` a prime that is a unit of `O`), suppose
that `k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be
an automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`). Then the isomorphism `reduceTateModule hρ hℓ` of `ℓ`-adic Tate
modules `T_ℓ(W(K)) ≃ T_ℓ(Er(L))` carries the map induced by `σ` to the one induced by the
arithmetic Frobenius `FiniteField.frobeniusAlgHom k L`, `x ↦ x ^ q` (both through
`WeierstrassCurve.Affine.Point.map` and `TateModule.mapLinearMap`).

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of
Proposition 8.3, p. 224: for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a prime
`p ≠ ℓ`, a Frobenius element at `p` and the arithmetic Frobenius `x ↦ x^p` on the algebraic
closure of `𝔽_p` have the same action on `T_ℓ E ≃ T_ℓ E_p`. -/
theorem reduceTateModule_map_of_isFrobeniusAt (hℓ : (ℓ : K) ∉ O.nonunits)
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) {σ : K ≃ₐ[F] K}
    (hσ : O.IsFrobeniusAt σ (Fintype.card k)) (x : TateModule ℓ (W⁄K).Point) :
    reduceTateModule hρ hℓ (TateModule.mapLinearMap (Point.map (W' := W) (σ : K →ₐ[F] K)) x) =
      TateModule.mapLinearMap (Point.map (W' := Er) (FiniteField.frobeniusAlgHom k L))
        (reduceTateModule hρ hℓ x) :=
  reduceTateModule_map hρ hℓ (σ : K →ₐ[F] K) (comap_eq_of_isFrobeniusAt hσ)
    (FiniteField.frobeniusAlgHom k L) (apply_eq_pow_of_isFrobeniusAt hρm hσ) x

/-- **A Frobenius element at `O` and the arithmetic Frobenius have the same trace on Tate
modules.** In the setting of `IsGoodModel.reduceTateModule` (fields `F → K` and `k → L`, a
valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`, with `K` and `L` algebraically closed and `ℓ` a prime that is a unit of `O`), suppose
that `k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be
an automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`). Then the trace over `ℤ_ℓ` of the map of `T_ℓ(W(K))` induced by
`σ` equals the trace of the map of `T_ℓ(Er(L))` induced by the arithmetic Frobenius
`FiniteField.frobeniusAlgHom k L`, `x ↦ x ^ q`.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of
Proposition 8.3, p. 224, where this identity reduces the trace of `ρ_ℓ(F_p)` on `T_ℓ E` to the
trace of the Frobenius on `T_ℓ E_p`. -/
theorem trace_mapLinearMap_of_isFrobeniusAt (hℓ : (ℓ : K) ∉ O.nonunits)
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) {σ : K ≃ₐ[F] K}
    (hσ : O.IsFrobeniusAt σ (Fintype.card k)) :
    LinearMap.trace ℤ_[ℓ] (TateModule ℓ (W⁄K).Point)
        (TateModule.mapLinearMap (Point.map (W' := W) (σ : K →ₐ[F] K))) =
      LinearMap.trace ℤ_[ℓ] (TateModule ℓ (Er⁄L).Point)
        (TateModule.mapLinearMap (Point.map (W' := Er) (FiniteField.frobeniusAlgHom k L))) := by
  rw [← conj_reduceTateModule hρ hℓ (σ : K →ₐ[F] K) (comap_eq_of_isFrobeniusAt hσ)
    (FiniteField.frobeniusAlgHom k L) (apply_eq_pow_of_isFrobeniusAt hρm hσ),
    LinearMap.trace_conj']

/-- **A Frobenius element at `O` and the arithmetic Frobenius have the same determinant on Tate
modules.** In the setting of `IsGoodModel.reduceTateModule` (fields `F → K` and `k → L`, a
valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`, with `K` and `L` algebraically closed and `ℓ` a prime that is a unit of `O`), suppose
that `k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be
an automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`). Then the determinant over `ℤ_ℓ` of the map of `T_ℓ(W(K))`
induced by `σ` equals the determinant of the map of `T_ℓ(Er(L))` induced by the arithmetic
Frobenius `FiniteField.frobeniusAlgHom k L`, `x ↦ x ^ q`. -/
theorem det_mapLinearMap_of_isFrobeniusAt (hℓ : (ℓ : K) ∉ O.nonunits)
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) {σ : K ≃ₐ[F] K}
    (hσ : O.IsFrobeniusAt σ (Fintype.card k)) :
    LinearMap.det (TateModule.mapLinearMap (p := ℓ) (Point.map (W' := W) (σ : K →ₐ[F] K))) =
      LinearMap.det (TateModule.mapLinearMap (p := ℓ)
        (Point.map (W' := Er) (FiniteField.frobeniusAlgHom k L))) := by
  rw [← conj_reduceTateModule hρ hℓ (σ : K →ₐ[F] K) (comap_eq_of_isFrobeniusAt hσ)
    (FiniteField.frobeniusAlgHom k L) (apply_eq_pow_of_isFrobeniusAt hρm hσ),
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end TateModule

end Frobenius

/-- **Over `ℚ`, some Frobenius element at a place of good reduction acts on the Tate module as the
arithmetic Frobenius of the reduction.** Let `p` be a prime, `O` a valuation subring of
`AlgebraicClosure ℚ` lying over `p` (`O.LiesOverPrime p`: `p` is a nonunit of `O`), `W` a
Weierstrass curve over `ℚ` that is a good model at `O` (`hW : W.IsGoodModel O`), `Er` a Weierstrass
curve over `ZMod p`, `L` an algebraically closed field over `ZMod p`, and `ρ : O →+* L` a ring
homomorphism that vanishes on the maximal ideal of `O` and carries the `O`-form of `W` to `Er` over
`L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`). Let `ℓ` be a prime that is a unit of `O`
(`(ℓ : AlgebraicClosure ℚ) ∉ O.nonunits`). Then some automorphism `σ` of `AlgebraicClosure ℚ`
over `ℚ` is a Frobenius element at `O` for `p` (`ValuationSubring.IsFrobeniusAt`), and the
isomorphism `reduceTateModule hρ hℓ` of `ℓ`-adic Tate modules carries the map induced by `σ` to the
one induced by the arithmetic Frobenius `FiniteField.frobeniusAlgHom (ZMod p) L`, `x ↦ x ^ p`.

Source: J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, p. 223 (Frobenius
elements) and proof of Proposition 8.3, p. 224. -/
theorem exists_isFrobeniusAt_reduceTateModule_map {p : ℕ} [Fact p.Prime]
    {O : ValuationSubring (AlgebraicClosure ℚ)} (hO : O.LiesOverPrime p)
    {W : WeierstrassCurve ℚ} {hW : W.IsGoodModel O} {L : Type*} [Field L] [IsAlgClosed L]
    [Algebra (ZMod p) L] {Er : WeierstrassCurve (ZMod p)} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ)
    [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq L] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : AlgebraicClosure ℚ) ∉ O.nonunits) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, O.IsFrobeniusAt σ p ∧
      ∀ x : TateModule ℓ (W⁄(AlgebraicClosure ℚ)).Point,
        reduceTateModule hρ hℓ (TateModule.mapLinearMap
            (Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)) x) =
          TateModule.mapLinearMap (Point.map (W' := Er) (FiniteField.frobeniusAlgHom (ZMod p) L))
            (reduceTateModule hρ hℓ x) := by
  obtain ⟨σ, hσ⟩ :=
    ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime (Fact.out : p.Prime) O hO
  have hσ' : O.IsFrobeniusAt σ (Fintype.card (ZMod p)) := by rwa [ZMod.card]
  exact ⟨σ, hσ, reduceTateModule_map_of_isFrobeniusAt hρ hℓ hρm hσ'⟩

end WeierstrassCurve.IsGoodModel
