/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
import MathlibExt.AlgebraicGeometry.DirectSummandHochster
import MathlibExt.AlgebraicGeometry.DirectSummandMonicRoot
import MathlibExt.AlgebraicGeometry.DirectSummandNormal
import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoid
import MathlibExt.AlgebraicGeometry.DirectSummandPurityTrace

/-!
# Splittings in mixed characteristic from roots of monic polynomials

Let `R` be a regular local ring of mixed characteristic `(0, p)` and `S` a finite `R`-algebra into
which `R` maps injectively. Then the map `R → S` has an `R`-linear retraction
(`exists_map_one_eq_one_of_mixedCharZero`).

Source: cf. L. Ma, *A short proof of the direct summand theorem via the flatness lemma*,
https://www.math.purdue.edu/~ma326/DSC.pdf (Theorem 0.1 and Claim 0.2).

Source: cf. B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Theorem 5.4).
-/

open IsLocalRing

namespace DirectSummandAux.Internal

universe u v

/-- Let `C` be a perfectoid algebra over `R` in which `g` divides a power of `p` and `F`, scaled by
`p`, has a root. If `S` maps to every `R`-algebra in which `g` is a unit and `F` has a root, then
there is an `R`-linear map from `S` to `C` sending `1` to a given `p`-power root of `p`. -/
private theorem exists_functional (R : Type u) (S : Type v) (C : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [CommRing C] [Algebra R C] (p : ℕ) (hp : p.Prime)
    (a : ℕ → C) (hC : Perfectoid p a) (F : Polynomial R) (g : R)
    (hS : ∀ (D : Type u) [CommRing D] [Algebra R D] (y : D), IsUnit (algebraMap R D g) →
      Polynomial.aeval y F = 0 → Nonempty (S →ₐ[R] D))
    (hd : ∃ n : ℕ, algebraMap R C g ∣ (p : C) ^ n) (y : C)
    (hy : Polynomial.aeval y (F.scaleRoots (p : R)) = 0) (k : ℕ) :
    ∃ φ : S →ₗ[R] C, φ 1 = a k := by
  let D := Localization.Away (p : C)
  obtain ⟨n, hn⟩ := hd
  have hpD : IsUnit (p : D) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := D) (p : C)
  have hg : IsUnit (algebraMap R D g) := by
    rw [IsScalarTower.algebraMap_apply R C D]
    exact isUnit_of_dvd_unit (map_dvd (algebraMap C D) hn) (by simpa using hpD.pow n)
  obtain ⟨z, hz⟩ : ∃ z : D, (p : D) * z = algebraMap C D y := by
    obtain ⟨v, hv⟩ := hpD.exists_right_inv
    exact ⟨v * algebraMap C D y, by rw [← mul_assoc, hv, one_mul]⟩
  have hzF : Polynomial.aeval z F = 0 := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := F) (algebraMap R D) z (p : R)
    have h0 : Polynomial.eval₂ (algebraMap R D) (algebraMap C D y) (F.scaleRoots (p : R)) = 0 := by
      change Polynomial.aeval (algebraMap C D y) _ = 0
      rw [Polynomial.aeval_algebraMap_apply, hy, map_zero]
    rw [map_natCast, hz, h0] at h
    exact (hpD.pow F.natDegree).mul_right_eq_zero.mp h.symm
  obtain ⟨ψ⟩ := hS D z hg hzF
  have hψ : ∀ s, ψ s ∈ integralClosure C D := fun s =>
    ((Algebra.IsIntegral.isIntegral (R := R) s).map ψ).tower_top
  let i := ψ.codRestrict ((integralClosure C D).restrictScalars R) hψ
  obtain ⟨l, hl⟩ := AlmostPurity.scaled_of_generic_retraction p hp a hC (AlgHom.id D D) k
  refine ⟨l.restrictScalars R ∘ₗ i.toLinearMap, ?_⟩
  change l (i 1) = _
  rw [map_one]
  exact hl

/-- The splitting over a complete regular local ring with perfect residue field. -/
private theorem split_of_perfect (U : Type u) (V : Type v) [CommRing U] [IsRegularLocalRing U]
    [CharZero U] [IsAdicComplete (maximalIdeal U) U] [PerfectField (ResidueField U)] [CommRing V]
    [IsDomain V] [Algebra U V] [Module.Finite U V] [FaithfulSMul U V] (p : ℕ) (hp : p.Prime)
    (hm : (p : U) ∈ maximalIdeal U) : ∃ π : V →ₗ[U] U, π 1 = 1 := by
  have := IsRegularLocalRing.isDomain U
  have := regular_normal U
  obtain ⟨F, g, hF, hdeg, hg, hV⟩ := MonicRoot.exists_monic_presentation.{u, v, u} U V
  obtain ⟨A, _, _, a, b, y, hA, hb, _, hy⟩ :=
    MonicRoot.exists_perfectoid_root U p hp hm F hF hdeg g
  refine almost_descent U V A p hp hm g hg a b hA.roots hb ⊤ ?_ (fun _ _ => Algebra.mem_top) ?_
  · exact Module.FaithfullyFlat.of_linearEquiv U A
      (Subalgebra.topEquiv.toLinearEquiv.restrictScalars U)
  · intro k m
    obtain ⟨C, _, _, hC, hd, ρ, hρ⟩ := riemann_extension A p hp a b hA _ hb k m
    let : Algebra U C := ((algebraMap A C).comp (algebraMap U A)).toAlgebra
    have : IsScalarTower U A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨φ, hφ⟩ := exists_functional U V C p hp _ hC F g hV hd (algebraMap A C y)
      (by rw [Polynomial.aeval_algebraMap_apply, hy, map_zero]) k
    refine ⟨ρ.restrictScalars U ∘ₗ φ, ?_⟩
    change ρ (φ 1) = _
    rw [hφ, Function.comp_apply, Algebra.algebraMap_eq_smul_one, map_smul, hρ, Algebra.smul_def]
    change red p m (a k) * red p m _ = _
    rw [← map_mul]
    congr 1
    ring

open DirectSummandAux.Internal in
/-- If a regular local ring `R` of mixed characteristic acts faithfully on a finite `R`-algebra `S`,
then some `R`-linear map `S → R` sends `1` to `1`. This is the local case of the direct summand
theorem in mixed characteristic.

Source: Y. André, *La conjecture du facteur direct* (arXiv:1609.00345v1, 2016, Conjecture 0.1.1
and Théorème 0.2.1).

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Theorem 5.4). -/
public theorem _root_.DirectSummandAux.exists_map_one_eq_one_of_mixedCharZero
    (R S : Type*) [CommRing R]
    [IsRegularLocalRing R] (p : ℕ) (hp : p.Prime) [MixedCharZero R p] [CommRing S] [Algebra R S]
    [Module.Finite R S] [FaithfulSMul R S] :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  apply completion_reduction R S p
  intro C D _ _ _ _ _ _ _ _ _ hm
  apply Hochster.to_perfect C D p hp hm
  intro U V _ _ _ _ _ _ _ _ _ _ hpm _
  exact split_of_perfect U V p hp hpm

end DirectSummandAux.Internal
