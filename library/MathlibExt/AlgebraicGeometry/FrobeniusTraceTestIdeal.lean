/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FrobeniusTraceSections
import MathlibExt.AlgebraicGeometry.AffineCartierTestIdeal

/-!
# The local test infimum of a Frobenius trace system is nonzero

On a nonempty affine open subset of a normal variety in characteristic `p`, with local trace frames
on which some trace of the system is nonzero, the infimum of the nonzero ideals compatible with
every trace is nonzero, provided that the iterated Frobenius is finite for every admissible exponent
(`localTestInfimum_ne_bot`). By `localTestInfimum_isLeast` it is then the least nonzero ideal
compatible with every trace.
-/

public section

namespace MathlibExt.AlgebraicGeometry.FrobeniusTraceSections

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry
open MathlibExt.AlgebraicGeometry.DualizingFrobeniusInterfaces
open MathlibExt.AlgebraicGeometry.BoundaryFrobeniusTraces
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- On the sections over an open set, the `e`-th iterated Frobenius is the `p ^ e`-th power map. -/
private lemma iterated_appLE_apply (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]
    (hp : IsInCharacteristic X p) (e : ℕ) (U : X.Opens)
    (h : U ≤ iterated X p hp e ⁻¹ᵁ U) (g : Γ(X, U)) :
    (iterated X p hp e).appLE U U h g = g ^ p ^ e := by
  induction e generalizing g with
  | zero =>
    rw [pow_zero, pow_one]
    exact congr($((Category.id_comp _).trans (X.presheaf.map_id _)) g)
  | succ e ih =>
    calc (iterated X p hp (e + 1)).appLE U U h g
        = (iterated X p hp e).appLE U U (iterated_preimage X p hp e U).ge
            ((absoluteFrobenius X p hp).app U g) :=
          congr($(Scheme.Hom.comp_appLE (iterated X p hp e) (absoluteFrobenius X p hp) U U h) g)
      _ = g ^ p ^ (e + 1) := by rw [absoluteFrobenius_app_apply, ih, ← pow_mul, pow_succ']

/-- If the `e`-th iterated Frobenius of a scheme is finite, then so is the `p ^ e`-th power map on
the sections over each affine open set. -/
private lemma finite_iterateFrobenius (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]
    (hp : IsInCharacteristic X p) (e : ℕ) [IsFinite (iterated X p hp e)] (U : X.affineOpens)
    [CharP Γ(X, U.val) p] : (iterateFrobenius Γ(X, U.val) p e).Finite := by
  have hU := iterated_preimage X p hp e U.val
  have h : iterateFrobenius Γ(X, U.val) p e =
      ((iterated X p hp e).appLE U.val U.val hU.ge).hom :=
    RingHom.ext fun g ↦ (iterated_appLE_apply X p hp e U.val _ g).symm
  rw [h, Scheme.Hom.appLE, CommRingCat.hom_comp]
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ ?_) (IsFinite.finite_app _ _ U.2)
  exact (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom hU.symm).op)).2

/-- **Nonzero infimum of the nonzero ideals compatible with Frobenius traces.** Let $p$ be a prime,
$k$ a field of characteristic $p$ and $V$ a normal variety over $k$ of dimension $n$ whose local
rings at codimension-one points are discrete valuation rings, with a chosen canonical divisor
(`CanonicalWeilReference`), an $\mathbb{R}$-divisor $D$, and a trace system $S$ for the pair with
coefficients in $\mathcal{O}_V$: traces $\varphi_e$ for the admissible exponents $e$. Assume that
derived direct images of module sheaves exist (`HasDerivedPushforwards`) and that the $e$-th
iterated Frobenius of $V$ is finite for every admissible $e$. Let $U$ be a nonempty affine open
subset of $V$ with local trace frames on which some $\varphi_e$ is nonzero. Then the infimum of the
nonzero ideals of $\Gamma(U, \mathcal{O}_V)$ compatible with every $\varphi_e$ is nonzero
(Schwede, *F-adjunction*, Proposition 4.8 (i)). -/
theorem localTestInfimum_ne_bot
    {k : Type} [Field k] {n : ℕ} (V : NormalVariety k n) (p : ℕ) [Fact p.Prime]
    [CharP k p]
    [∀ q : PrimePoint V, IsDiscreteValuationRing (LocalRing V q.val)]
    [HasDerivedPushforwards.{0}]
    (C : CanonicalWeilReference V) (D : RealWeil V)
    (hp : IsInCharacteristic V.X.left p)
    (S : TraceSystem V C D p hp (structureModule V.X.left))
    [∀ a : AdmissibleExponent V C D p, IsFinite (iterated V.X.left p hp a.val)]
    (U : V.X.left.affineOpens) (hU : (U.val : Set V.X.left).Nonempty)
    (A : LocalFrames V C D p hp S U.val)
    (hnonzero : ∃ a : AdmissibleExponent V C D p,
      letI := S.adjoints a
      (affineTrace V C D p hp a.val (S.identification a) (boundaryData V C D p a)
        (A a)).toAddMonoidHom ≠ 0) :
    localTestInfimum V C D p hp S U.val A ≠ ⊥ := by
  obtain ⟨a, ha⟩ := hnonzero
  have : Nonempty U.val := hU.to_subtype
  have : IsNoetherianRing Γ(V.X.left, U.val) := IsLocallyNoetherian.component_noetherian U
  have : CharP Γ(V.X.left, U.val) p :=
    charP_of_injective_ringHom ((V.X.left.presheaf.map (homOfLE le_top).op).hom.comp
      (globalScalarMap V.X.hom)).injective p
  exact AffineCartierTraceIdeals.indexedCompatibleIdealInfimum_ne_bot _ _ a
    (boundaryData V C D p a).positive.ne' (finite_iterateFrobenius V.X.left p hp a.val U) ha

end MathlibExt.AlgebraicGeometry.FrobeniusTraceSections
