/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicBinomial
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# A family of fifth-root extensions

Over a domain `A`, for `SimpleTwist s` and `h ≠ 0`, construct an integral model of `s(t) u⁵ = h`
allowing an arbitrary family of free coordinates.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The twist is monic and has a simple zero at the origin. -/
def SimpleTwist (s : k[X]) : Prop := s.Monic ∧ s.coeff 0 = 0 ∧ s.coeff 1 ≠ 0

/-- The universal equation for a fifth root over a polynomial ring. -/
private def twistEq (s : k[X]) (h : A) : A[X][X] :=
  C (s.map (algebraMap k A)) * X ^ 5 - C (C h)

/-- Coordinate algebra of the two-variable equation over `A`. -/
private abbrev Twist (s : k[X]) (h : A) := AdjoinRoot (twistEq s h)

/-- The base coordinate in the twist. -/
private def parameter (s : k[X]) (h : A) : Twist s h := AdjoinRoot.of (twistEq s h) X

/-- The fifth-root coordinate. -/
private def radical (s : k[X]) (h : A) : Twist s h := AdjoinRoot.root (twistEq s h)

variable {s : k[X]} {h : A}

/-- For a domain `A`, `SimpleTwist s` and `h ≠ 0`, the ring `Twist s h` is a domain. -/
private theorem twist_domain [IsDomain A] (hs : SimpleTwist s) (hh : h ≠ 0) :
    IsDomain (Twist s h) := by
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {twistEq s h})).mpr
  apply twisted_binomial_prime _ (hs.1.map _) _ _ hh (by decide : Nat.Prime 5)
  · rw [coeff_map, hs.2.1, map_zero]
  · rw [coeff_map]
    exact (_root_.map_ne_zero _).mpr hs.2.2

/-- For a domain `A` and `SimpleTwist s`, the coefficient map into `Twist s h` is injective for
every `h`. -/
private theorem twist_injective [IsDomain A] (hs : SimpleTwist s) (h : A) :
    Function.Injective (algebraMap A (Twist s h)) := by
  have hdeg : (twistEq s h).natDegree = 5 := by
    have he := natDegree_C_mul_X_pow 5 _ (hs.1.map (algebraMap k A)).ne_zero
    unfold twistEq
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, he]; decide), he]
  have hpos : 0 < (twistEq s h).degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; decide)
  exact (AdjoinRoot.of.injective_of_degree_ne_zero hpos.ne').comp C_injective

/-- The two universal coordinates satisfy the defining relation. -/
private theorem twist_relation (s : k[X]) (h : A) :
    aeval (parameter s h) s * radical s h ^ 5 = algebraMap A (Twist s h) h := by
  let f := AdjoinRoot.ofAlgHom k (twistEq s h)
  have he : aeval (parameter s h) s = f (s.map (algebraMap k A)) := by
    change aeval (f X) s = _
    rw [aeval_algHom_apply]
    congr 1
  rw [he]
  have hp := AdjoinRoot.eval₂_root (twistEq s h)
  unfold twistEq at hp
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hp
  exact hp

/-- A solution of the equation in any algebra gives a map from the twist. -/
private theorem twist_lift (s : k[X]) (h : A) (i : A →ₐ[k] B) (t u : B)
    (he : aeval t s * u ^ 5 = i h) :
    ∃ f : Twist s h →ₐ[k] B, (∀ a, f (algebraMap A (Twist s h) a) = i a) ∧
      f (parameter s h) = t ∧ f (radical s h) = u := by
  let j := aevalTower i t
  have hs : j (s.map (algebraMap k A)) = aeval t s := by
    change eval₂ i.toRingHom t _ = _
    rw [eval₂_map, aeval_def]
    congr 1
    exact i.comp_algebraMap
  have heq : (twistEq s h).eval₂ j.toRingHom u = 0 := by
    rw [twistEq, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_C]
    change j (s.map (algebraMap k A)) * u ^ 5 - j (C h) = 0
    rw [hs, he, show j (C h) = i h from aevalTower_C _ _ _, sub_self]
  refine ⟨AdjoinRoot.liftAlgHom _ j u heq, ?_, ?_, AdjoinRoot.liftAlgHom_root ..⟩
  · intro a
    exact (AdjoinRoot.liftAlgHom_of (twistEq s h) j u heq (C a)).trans (aevalTower_C _ _ _)
  · exact (AdjoinRoot.liftAlgHom_of (twistEq s h) j u heq X).trans (aevalTower_X _ _)

/-- For a domain `A`, `SimpleTwist s` and `h ≠ 0`, the equation `s(t) u⁵ = h` with arbitrary free
coordinates has a domain model containing `A` and specialising to every solution. -/
theorem exists_twist (τ : Type) [IsDomain A] (hs : SimpleTwist s) (hh : h ≠ 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra k D) (_ : IsDomain D)
      (i : A →ₐ[k] D) (t u : D) (z : τ → D), Function.Injective i ∧
      aeval t s * u ^ 5 = i h ∧
      ∀ (R : Type) [_ring : CommRing R] [_alg : Algebra k R] (j : A →ₐ[k] R) (r w : R) (v : τ → R),
        aeval r s * w ^ 5 = j h → ∃ l : D →ₐ[k] R,
          (∀ a, l (i a) = j a) ∧ l t = r ∧ l u = w ∧ ∀ b, l (z b) = v b := by
  let T := Twist s h
  have hT : IsDomain T := twist_domain hs hh
  let D := MvPolynomial τ T
  let i := IsScalarTower.toAlgHom k A T
  let c := IsScalarTower.toAlgHom k T D
  refine ⟨D, inferInstance, inferInstance, inferInstance, c.comp i, c (parameter s h),
    c (radical s h), MvPolynomial.X, ?_, ?_, ?_⟩
  · have hc : Function.Injective c := MvPolynomial.C_injective τ T
    exact hc.comp (twist_injective hs h)
  · rw [aeval_algHom_apply, ← map_pow, ← map_mul, twist_relation]; rfl
  · intro R _ _ j r w v he
    obtain ⟨f, hi, ht, hu⟩ := twist_lift s h j r w he
    let l := MvPolynomial.aevalTower f v
    have hc (a : T) : l (c a) = f a := MvPolynomial.aevalTower_C ..
    exact ⟨l, fun a => (hc (i a)).trans (hi a), (hc _).trans ht, (hc _).trans hu,
      fun b => MvPolynomial.aevalTower_X ..⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
