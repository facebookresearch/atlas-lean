/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FixedParameterLambdaModuli

/-!
# The framed flat connection of a parameter-one family
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies
open ProjectiveLineSystems BettiCharacteristicClasses FixedParameterLambdaModuli

-- This construction works for every fixed family at one, independently of the geometric
-- hypotheses on X in the moduli problem and without changing the base.
private def flatOfFixedFamily {X : ComplexScheme} {x : scalarBase ⟶ X} {n d : ℕ}
    {P : PullbackSystem X x n} {V : UnitFibreComparison X x n P} {H : LineBundle X.left}
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    {F : FibreTests X x n P V d H}
    {D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y)}
    {Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f)}
    {T : ProjectiveBundleTheory D Q} {S : ComplexScheme}
    (E : FixedFamily X x n P V d H D Q T F 1 S) : OneFlatRealization X x n P V d H D Q T F E := by
  rcases E with ⟨⟨a, N, hn, frame⟩, _, ha⟩
  change a = scalarParameter S 1 at ha
  have h : a = 1 := ha.trans (map_one _)
  cases h.symm
  refine ⟨⟨N, hn, frame⟩, Iso.refl _, ?_, ?_, by simp⟩
  all_goals
    intro U s
    simp
    rfl

/-- At λ = 1, an admissible family is a framed flat connection. Let $X$ be an integral, Noetherian,
proper and projective complex variety, smooth of dimension $d$, with a complex point $x$ and an
ample line bundle $H$, and let $n > 0$. Families over a complex scheme $S$ are framed rank-$n$
relative λ-connections on $X \times S$ over $S$; admissibility (`IsAdmissible`) is taken for the
given pullback system with its coherence, unit-fibre comparison and fibre tests, and the given
dualizing complexes, proper pullbacks and characteristic class theory. Then for every complex scheme
$S$ and every admissible family $E$ over $S$ with constant parameter $1$, there are a framed
rank-$n$ relative λ-connection with parameter $1$, that is, an integrable relative connection
(`FlatFamily`), and an isomorphism from the bundle of $E$ to its bundle carrying both connection
operators of $E$ to its operators and the frame of $E$ to its frame (`OneFlatRealization`). -/
def oneFlatRealization
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (S : ComplexScheme) (E : FixedFamily X x n P V d H D Q T.toProjectiveBundleTheory F 1 S) :
    OneFlatRealization X x n P V d H D Q T.toProjectiveBundleTheory F E := by
  have _ := PC -- Coherence is part of the stated hypotheses, not needed over a fixed base.
  exact flatOfFixedFamily E

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
