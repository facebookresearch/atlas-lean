/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicTrivialActionArithmetic
public import MathlibExt.RingTheory.OriginalIdealNativeCocycleUniverseComparison
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Original ideal arithmetic retains independent ring and finite-group worlds

Use the existing normalized integer ideal representation. The original group
generator lifts through its actual up/down group map, and the original ideal
action and cardinal annihilation lift pointwise. Native cyclic cohomology then
recovers the original lifted coefficient module in all positive degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uG

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction.NativeBridge

variable {R : Type uR} [Ring R] {G : Type uG} [CommGroup G] [Fintype G]

/-- **The actual original cyclic generator lifts across the independent ring height.**
Fix an original finite commutative group \(G\), a ring universe \(u_R\), and
\(g\in G\) with \(G=\langle g\rangle\). The actual up/down group map gives
\[\operatorname{ULift}_{u_R}(G)=\langle\operatorname{up}(g)\rangle.\]
The original integer-power witness is retained; no smallness hypothesis is used.

Source: derived here.
-/
theorem originalCyclicGenerator_liftsAtRingHeight (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∀ x : ULift.{uR} G, x ∈ Subgroup.zpowers (ULift.up g : ULift.{uR} G) := by
  intro x
  rcases Subgroup.mem_zpowers_iff.mp (hg x.down) with ⟨z, hz⟩
  refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
  apply ULift.ext
  change g ^ z = x.down
  exact hz

/-- **The original trivial ideal action lifts through the existing native representation.**
Fix an arbitrary ring \(R\), a two-sided ideal \(I\), an original finite group
\(G\), and \(v:G\to R^\times\). Suppose every original conjugation fixes
the original coefficient: \(v(g)bv(g)^{-1}=b\) for \(b\in I\).
The existing common-height integer representation then satisfies
\[\widehat\rho(\hat g)\hat b=\hat b.\]
The original ring and group universes remain independent.

Source: derived here.
-/
theorem originalNormalizedIdeal_action_trivial
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ)
    (hρ : ∀ g : G, ∀ b : I, unitIdealConjugation I (v g) b = b) :
    ∀ g : ULift.{uR} G, ∀ b : ULift.{uG} I,
      (normalizedIdealConjugationIntRep I v).ρ g b = b := by
  intro g b
  apply ULift.ext
  rw [normalizedIdealConjugationIntRep_down, hρ]

/-- **Original cardinal annihilation lifts on the actual ideal coefficient.**
Fix \(R,G,I\) above. If the original additive ideal is killed by \(|G|\), then
the original lifted coefficient is killed by the lifted group cardinality:
\[|\operatorname{ULift}_{u_R}(G)|\,\hat b=0.\]
The actual finite-group cardinality and original additive coefficient map are retained.

Source: derived here.
-/
theorem originalNormalizedIdeal_cardinal_annihilation
    (I : Ideal R) [I.IsTwoSided]
    (hcard : ∀ b : I, (Fintype.card G) • b = 0) :
    ∀ b : ULift.{uG} I, (Fintype.card (ULift.{uR} G)) • b = 0 := by
  intro b
  apply ULift.ext
  change (Fintype.card (ULift.{uR} G)) • b.down = 0
  rw [Fintype.card_ulift]
  exact hcard b.down

/-- **Original trivial ideal arithmetic recovers every positive native cyclic class.**
Fix \(R,G,I,v,g\) above, with the actual original cyclic generator, original
trivial conjugation action on \(I\), and \(|G|I=0\). In every original \(n>0\),
the existing normalized native integer representation \(\widehat A_{I,v}\) has
\[H^n(\operatorname{ULift}(G),\widehat A_{I,v})
  \simeq\operatorname{ULift}(I).\]
The isomorphism uses actual native cyclic and zero-differential homology charts;
its hypotheses describe the original maps and additive arithmetic.

Source: derived here.
-/
def originalIdealPositiveCyclicCohomologyIso
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hρ : ∀ t : G, ∀ b : I, unitIdealConjugation I (v t) b = b)
    (hcard : ∀ b : I, (Fintype.card G) • b = 0) (n : ℕ) (hn : 0 < n) :
    groupCohomology (normalizedIdealConjugationIntRep I v) n ≅
      ModuleCat.of (ULift.{max uR uG} ℤ) (ULift.{uG} I) :=
  originalPositiveCohomologyIso_of_trivial_cardinal_action
    (normalizedIdealConjugationIntRep I v) (ULift.up g)
    (show ∀ x : ULift.{uR} G,
      x ∈ Subgroup.zpowers (ULift.up g : ULift.{uR} G) from
      originalCyclicGenerator_liftsAtRingHeight g hg)
    (originalNormalizedIdeal_action_trivial I v hρ)
    (originalNormalizedIdeal_cardinal_annihilation I hcard) n hn

/-- **Every original positive cyclic zero object detects the original lifted ideal.**
For \(R,G,I,v,g,h_G,h_\rho,h_{\mathrm{card}},n>0\) above,
\[H^n(\operatorname{ULift}(G),\widehat A_{I,v})\text{ is zero}
  \ \Longleftrightarrow\ \operatorname{ULift}(I)\text{ is zero}.\]
This retains the original coefficient and arbitrary independent ring/group worlds.

Source: derived here.
-/
theorem originalIdealPositiveCyclicCohomology_isZero_iff
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hρ : ∀ t : G, ∀ b : I, unitIdealConjugation I (v t) b = b)
    (hcard : ∀ b : I, (Fintype.card G) • b = 0) (n : ℕ) (hn : 0 < n) :
    IsZero (groupCohomology (normalizedIdealConjugationIntRep I v) n) ↔
      IsZero (ModuleCat.of (ULift.{max uR uG} ℤ) (ULift.{uG} I)) :=
  (originalIdealPositiveCyclicCohomologyIso I v g hg hρ hcard n hn).isZero_iff

end MathlibExt.OriginalFiniteCyclicCoefficients
