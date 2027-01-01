/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import CSLibExt.Crypto.PublicKey.DHSecurity
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Uniform images under surjective homomorphisms of finite abelian groups

A random element with the uniform law on a finite abelian group `G`, defined on a finite probability
space, is sent by a surjective group homomorphism `f` from `G` onto a finite abelian group `H` to a
random element with the uniform law on `H` (`map_comp_uniform_of_surjective`). The σ-algebras on the
sample space and on both groups contain every singleton. The statement keeps the source's
commutativity hypothesis on both groups; the proof does not use it.

## References

* [V. Shoup, *A Computational Introduction to Number Theory and Algebra*
  (§8.3, Theorem 8.5, p. 223)][shoup2008ntb]
-/

public section

open MeasureTheory
open scoped Pointwise

namespace Cslib.Probability

/-- **Uniform images under surjective homomorphisms of finite abelian groups.** Let $G$ and $H$ be
finite abelian groups and let $f : G \to H$ be a surjective group homomorphism, given as a map with
$f(xy) = f(x)f(y)$ for all $x, y \in G$. Let $(\Omega, \mu)$ be a finite probability space: $\Omega$
is a finite set whose σ-algebra contains every singleton, and $\mu$ is a probability measure on it.
Equip $G$ and $H$ with σ-algebras that contain every singleton, and let $X : \Omega \to G$ have the
uniform law on $G$: its law, the push-forward of $\mu$ along $X$, is the uniform distribution on
$G$, which gives every element of $G$ the mass $1/|G|$. Then $f(X)$ has the uniform law on $H$: its
law is the uniform distribution on $H$, and for each $h \in H$,

$$
\Pr[f(X) = h] = \frac{1}{|H|}.
$$

Source: [V. Shoup, *A Computational Introduction to Number Theory and Algebra*
(§8.3, Theorem 8.5, p. 223)][shoup2008ntb]. -/
theorem map_comp_uniform_of_surjective {Ω G H : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [CommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [CommGroup H] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (f : G →ₙ* H) (hf : Function.Surjective f) (X : Ω → G)
    (hX : ProbabilityMeasure.map ⟨μ, inferInstance⟩ X =
      ⟨(PMF.uniformFintype G).toMeasure, inferInstance⟩) :
    ProbabilityMeasure.map ⟨μ, inferInstance⟩ (f ∘ X) =
        ⟨(PMF.uniformFintype H).toMeasure, inferInstance⟩ ∧
      ∀ h : H, ProbabilityMeasure.map ⟨μ, inferInstance⟩ (f ∘ X) {h} = 1 / Fintype.card H := by
  classical
  -- `f` as a bundled group homomorphism `φ`, and its kernel `K`.
  let φ : G →* H := MonoidHom.mk' f (map_mul f)
  let K : Subgroup G := MonoidHom.ker φ
  -- Two elements have the same image exactly when they lie in the same left coset of `K`.
  have hcoset (a g : G) : f g = f a ↔ a • (K : Set G) = g • (K : Set G) := by
    rw [leftCoset_eq_iff, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact eq_comm
  -- So each fibre of `f` is a left coset of `K`, and has `|K|` elements.
  have hcard (h : H) : (Finset.univ.filter fun g => f g = h).card = Nat.card K := by
    obtain ⟨a, rfl⟩ := hf h
    have hset : {g | f g = f a} = a • (K : Set G) := by
      ext g
      change f g = f a ↔ g ∈ a • (K : Set G)
      rw [hcoset, mem_leftCoset_iff, leftCoset_eq_iff]
      exact SetLike.mem_coe.symm
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change Nat.card {g | f g = f a} = Nat.card K
    rw [hset, Nat.card_coe_set_eq, Set.ncard_smul_set, ← Nat.card_coe_set_eq]
    rfl
  -- Lagrange's theorem and `G ⧸ K ≃ H` give `|G| = |H| |K|`.
  have hG : Fintype.card G = Fintype.card H * Nat.card K := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup K,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hf).toEquiv,
      Nat.card_eq_fintype_card]
  -- All fibres have `|G| / |H|` elements, so `f` maps the uniform distribution to the uniform one.
  have hkdf : Cslib.Crypto.PublicKey.DHSecurity.IsUniformKDF f :=
    Cslib.Crypto.PublicKey.DHSecurity.isUniformKDF_of_card_fiber fun h => by
      rw [hcard h, hG, mul_comm]
  have hG' : Cslib.Probability.PMF.uniformOfFintype G = PMF.uniformFintype G :=
    PMF.ext fun _ => by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.uniformFintype_apply]
  have hH' : Cslib.Probability.PMF.uniformOfFintype H = PMF.uniformFintype H :=
    PMF.ext fun _ => by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.uniformFintype_apply]
  have hpmf : (PMF.uniformFintype G).map f = PMF.uniformFintype H := by
    rw [← hG', ← hH']
    exact hkdf
  -- On the finite probability space every map is measurable; push the law of `X` forward by `f`.
  have hlaw : μ.map X = (PMF.uniformFintype G).toMeasure := congrArg Subtype.val hX
  have hmap : μ.map (f ∘ X) = (PMF.uniformFintype H).toMeasure := by
    rw [← Measure.map_map (measurable_of_finite f) (measurable_of_finite X), hlaw,
      PMF.toMeasure_map _ _ (measurable_of_finite f), hpmf]
  have hlaw' : ProbabilityMeasure.map ⟨μ, inferInstance⟩ (f ∘ X) =
      ⟨(PMF.uniformFintype H).toMeasure, inferInstance⟩ := Subtype.ext hmap
  refine ⟨hlaw', fun h => ?_⟩
  rw [hlaw', ProbabilityMeasure.mk_apply,
    PMF.toMeasure_apply_singleton _ h (measurableSet_singleton h),
    PMF.uniformFintype_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]

end Cslib.Probability
