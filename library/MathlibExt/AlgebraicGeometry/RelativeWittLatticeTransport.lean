/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization

/-!
# Transport from unramified tensor lattices to Witt lattices

This module implements `unramifiedLatticeTransport`. Its characteristic and perfectness
hypotheses are those of the stated comparison; the construction does not use them.

The proof of fullness adapts the commuting-square argument in
`MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodBoundFrameIndependence`
for a linear change of frame to a semilinear change of rings.
-/

set_option autoImplicit false

open MathlibExt.LinearAlgebra.LocalizedLattices
open scoped TensorProduct

namespace WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Transport

variable {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)

/-- Tensoring the two semilinear equivalences also respects the action of the larger rings. -/
private def tensorEquiv {C D M N : Type} [CommRing C] [CommRing D] [Algebra A C] [Algebra B D]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (q : C ≃+* D) (h : ∀ a, q (algebraMap A C a) = algebraMap B D (e a))
    (f : M ≃ₛₗ[(e : A →+* B)] N) : (C ⊗[A] M) ≃ₛₗ[(q : C →+* D)] (D ⊗[B] N) := by
  let g : C ≃ₛₗ[(e : A →+* B)] D :=
    { __ := q.toAddEquiv
      map_smul' := fun a c ↦ by
        change q (a • c) = e a • q c
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, h] }
  refine { __ := (TensorProduct.congr g f).toAddEquiv, map_smul' := ?_ }
  intro a x
  change TensorProduct.congr g f (a • x) = q a • TensorProduct.congr g f x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul c m =>
    rw [TensorProduct.smul_tmul', TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
    exact congrArg (fun d ↦ d ⊗ₜ[B] f m) (map_mul q a c)

variable {r : A} {s : B} {n : ℕ}
  (q : Localization.Away r ≃+* Localization.Away s)
  (h : ∀ a, q (algebraMap A _ a) = algebraMap B _ (e a))

/-- Coordinatewise action of the localized equivalence, semilinear over the integral one. -/
private def coords (n : ℕ) : Ambient A r n ≃ₛₗ[(e : A →+* B)] Ambient B s n where
  toEquiv := Equiv.piCongrRight fun _ ↦ q.toEquiv
  map_add' x y := funext fun i ↦ map_add q (x i) (y i)
  map_smul' a x := by
    funext i
    change q (a • x i) = e a • q (x i)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, h]

private theorem map_scaled_standard (a : Localization.Away r) :
    ((standard A r n).map (scale A r n a)).map (coords e q h n).toLinearMap =
      (standard B s n).map (scale B s n (q a)) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨fun i ↦ e (v i), rfl⟩, ?_⟩
    funext i
    change q a * algebraMap B _ (e (v i)) = q (a * algebraMap A _ (v i))
    rw [map_mul, h]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨fun i ↦ e.symm (v i), rfl⟩, rfl⟩, ?_⟩
    funext i
    change q (a * algebraMap A _ (e.symm (v i))) = q a * algebraMap B _ (v i)
    rw [map_mul, h, e.apply_symm_apply]

private theorem map_bounds (hr : e r = s) (P : Submodule A (Ambient A r n)) (N : ℕ) :
    (lower A r n N ≤ P ∧ P ≤ upper A r n N) ↔
      (lower B s n N ≤ P.map (coords e q h n).toLinearMap ∧
        P.map (coords e q h n).toLinearMap ≤ upper B s n N) := by
  have hi : q (IsLocalization.Away.invSelf r) = IsLocalization.Away.invSelf s := by
    apply left_inv_eq_right_inv _ (IsLocalization.Away.mul_invSelf s)
    have hu := (h r).trans (congrArg (algebraMap B (Localization.Away s)) hr)
    rw [mul_comm, ← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hm := Submodule.map_le_map_iff_of_injective (f := (coords e q h n).toLinearMap)
    (coords e q h n).injective
  rw [← hm (lower A r n N) P, ← hm P (upper A r n N)]
  unfold lower upper
  rw [map_scaled_standard, map_scaled_standard, map_pow, h, hr, map_pow, hi]

private theorem map_rank (L : Lattice A r n) :
    HasLocalRank B s n (L.module.map (coords e q h n).toLinearMap) := by
  intro y
  let x := PrimeSpectrum.comap e.toRingHom y
  let u := IsLocalization.ringEquivOfRingEquiv (M := x.asIdeal.primeCompl)
    (T := y.asIdeal.primeCompl) (Localization.AtPrime x.asIdeal) (Localization.AtPrime y.asIdeal)
    e (e.map_primeCompl_comap_eq y.asIdeal)
  let t := tensorEquiv e u (fun a ↦ IsLocalization.ringEquivOfRingEquiv_eq _ a)
    ((coords e q h n).submoduleMap L.module)
  obtain ⟨hfree, hrank⟩ := L.rank x
  refine ⟨Module.Free.of_equiv t, ?_⟩
  have he := rank_eq_of_equiv_equiv u t.toAddEquiv u.bijective (fun a m ↦ t.map_smulₛₗ a m)
  exact (congrArg Cardinal.toNat he).symm.trans hrank

private theorem map_full (L : Lattice A r n) :
    Function.Bijective (localizationMap B s n (L.module.map (coords e q h n).toLinearMap)) := by
  let F := coords e q h n
  let t := tensorEquiv e q h (F.submoduleMap L.module)
  have square : localizationMap B s n (L.module.map F.toLinearMap) ∘ t =
      F ∘ localizationMap A r n L.module := by
    funext z
    simp only [Function.comp_apply]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      change localizationMap B s n _ (q a ⊗ₜ[B] F.submoduleMap L.module v) = _
      rw [localizationMap, localizationMap, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul]
      funext i
      exact (map_mul q a (v.val i)).symm
  apply (Function.Bijective.of_comp_iff _ t.bijective).mp
  rw [square]
  exact F.bijective.comp L.full

/-- The semilinear coordinate image is again a lattice. -/
private def mapLattice (hr : e r = s) (L : Lattice A r n) : Lattice B s n where
  module := L.module.map (coords e q h n).toLinearMap
  finite := Module.Finite.of_surjective ((coords e q h n).submoduleMap L.module).toLinearMap
    ((coords e q h n).submoduleMap L.module).surjective
  projective := Module.Projective.of_equiv ((coords e q h n).submoduleMap L.module)
  rank := map_rank e q h L
  full := map_full e q h L
  bounded := by
    obtain ⟨N, hN⟩ := L.bounded
    exact ⟨N, (map_bounds e q h hr L.module N).mp hN⟩

/-- The inverse ring equivalences give the inverse on lattices. -/
private def latticeEquiv (hr : e r = s) (n : ℕ) : Lattice A r n ≃ Lattice B s n := by
  have hinv : ∀ b, q.symm (algebraMap B _ b) = algebraMap A _ (e.symm b) := by
    intro b
    apply q.injective
    rw [q.apply_symm_apply, h, e.apply_symm_apply]
  refine ⟨mapLattice e q h hr, mapLattice e.symm q.symm hinv (e.symm_apply_eq.mpr hr.symm),
    ?_, ?_⟩
  · intro L
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    exact (Submodule.map_symm_eq_iff (coords e q h n)).mpr rfl
  · intro L
    apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
    exact (Submodule.map_symm_eq_iff (coords e q h n)).mp rfl

end Transport

open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization

/-- The comparison only needs a commutative base ring, given the scalar extension. -/
private def wittComparison (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (n : ℕ)
    (D : ScalarExtension p k (WittVector p k) (p : WittVector p k) n) :
    LatticeComparison p k n D where
  lattice R := latticeEquiv (integralEquiv p k R) (rationalEquiv p k R)
    (rationalEquiv_unit p k R) (by simp only [map_natCast]) n
  coordinates R L v := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
  base_change_image {R S} f L := by
    let F := coords (integralEquiv p k S) (rationalEquiv p k S) (rationalEquiv_unit p k S) n
    change (D.map f L).module.map F.toLinearMap = _
    rw [D.image, coordinateSpan, Submodule.map_span, directCoordinateSpan]
    apply congrArg (Submodule.span (WittVector p S.obj))
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨_, x.val, x.property, rfl⟩, funext fun i ↦ rationalEquiv_naturality p k f (x.val i)⟩
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, funext fun i ↦ rationalEquiv_naturality p k f (x i)⟩
  bounds R L N := map_bounds (integralEquiv p k R) (rationalEquiv p k R)
    (rationalEquiv_unit p k R) (by simp only [map_natCast]) L.module N

set_option linter.unusedVariables false in
/-- Transport of lattices to Witt vectors: let $p$ be a prime, $k$ a perfect field of characteristic
$p$ (its Frobenius $x ↦ x^p$ is bijective), $n ∈ ℕ$, and `D` a scalar extension, along maps of
perfect $k$-algebras, of the lattices in $(W(R) ⊗_{W(k)} W(k))[1/p]^n$. Then for every perfect
$k$-algebra $R$ there is a bijection from these lattices to the finite projective $W(R)$-lattices in
$W(R)[1/p]^n$, given on coordinates by the ring isomorphism $(W(R) ⊗_{W(k)} W(k))[1/p] ≅ W(R)[1/p]$,
that carries the scalar extension `D` along $R → S$ to the $W(S)$-span of the image under
$W(R)[1/p] → W(S)[1/p]$ and preserves each bound $N$ (`LatticeComparison`). -/
public def unramifiedLatticeTransport
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (perfect : Function.Bijective (fun x : k ↦ x ^ p)) (n : ℕ)
    (D : ScalarExtension p k (WittVector p k) (p : WittVector p k) n) :
    LatticeComparison p k n D :=
  wittComparison p k n D

end

end WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons
