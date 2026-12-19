/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Completion.AdjoinRootEquivOfGlobalEquiv

/-!
# Compositional completion identification from a global adjoin-root equivalence

This is the compositional adapter corresponding to ATLAS `NumberTheoryI` item
N234 / Theorem 11.20, specifically `LocalGlobal.lean` lines 517--548:
<https://github.com/facebookresearch/atlas-lean/blob/e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6/v1/Atlas/NumberTheoryI/code/LocalGlobal.lean#L517-L548>

Completion identification is supplied by the preceding modules and this theorem
only composes equivalences; it does not construct `L`, `w`, `eL`, the
polynomial, or the approximation/Krasner data.

## ATLAS source-to-API map

ATLAS's supplied `M ≃ AdjoinRoot(g_v)` and the preceding completion equivalence
map to `completion_algEquiv_of_adjoinRoot_globalEquiv`, which composes them as
`eM.trans eW.symm`. This is a **partial stage** of N234, not the full target.
-/

@[expose] public section

namespace IsDedekindDomain.HeightOneSpectrum

open scoped NumberField NumberField.LiesOver

theorem completion_algEquiv_of_adjoinRoot_globalEquiv
    {K L M : Type*} [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    [Algebra (v.adicCompletion K) M]
    (g : Polynomial K)
    (hg : Irreducible (g.map (algebraMap K (v.adicCompletion K))))
    (eL : L ≃ₐ[K] AdjoinRoot g)
    (hM : Nonempty (M ≃ₐ[v.adicCompletion K]
      AdjoinRoot (g.map (algebraMap K (v.adicCompletion K))))) :
    Nonempty (M ≃ₐ[v.adicCompletion K] w.adicCompletion L) := by
  obtain ⟨eM⟩ := hM
  obtain ⟨eW⟩ :=
    adicCompletion_algEquiv_adjoinRoot_of_globalEquiv v w g hg eL
  exact ⟨eM.trans eW.symm⟩

/-- **Completion identification from global and local adjoin-root equivalences.**
Let $K \subseteq L$ be number fields, let $v$ be a finite place of $K$, and let $w$ be a finite
place of $L$ above $v$. Write $K_v$ and $L_w$ for their completions, and let $M$ be a field
extension of $K_v$. For $g \in K[X]$, let $g_v$ be its image in $K_v[X]$. If there are algebra
isomorphisms $L \cong_K K[X]/(g)$ and $M \cong_{K_v} K_v[X]/(g_v)$, then
$M \cong_{K_v} L_w$ for the canonical $K_v$-algebra structure on $L_w$. The second isomorphism
makes $K_v[X]/(g_v)$ a field, so $g_v$ is irreducible without a separate hypothesis.

Source: ATLAS, *Number Theory I* (Theorem 11.20, N234), `LocalGlobal.lean`, lines 517–548,
<https://github.com/facebookresearch/atlas-lean/blob/e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6/v1/Atlas/NumberTheoryI/code/LocalGlobal.lean#L517-L548>.
The cited composition step takes the irreducibility of $g_v$ as a premise; this companion derives
it as above. -/
theorem completion_algEquiv_of_adjoinRoot_globalEquiv_of_localEquiv
    {K L M : Type*} [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]
    [Algebra (v.adicCompletion K) M]
    (g : Polynomial K)
    (eL : L ≃ₐ[K] AdjoinRoot g)
    (hM : Nonempty (M ≃ₐ[v.adicCompletion K]
      AdjoinRoot (g.map (algebraMap K (v.adicCompletion K))))) :
    Nonempty (M ≃ₐ[v.adicCompletion K] w.adicCompletion L) := by
  obtain ⟨eM⟩ := hM
  have hg : Irreducible (g.map (algebraMap K (v.adicCompletion K))) :=
    AdjoinRoot.isField_iff_irreducible.mp
      (eM.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField M))
  exact completion_algEquiv_of_adjoinRoot_globalEquiv v w g hg eL ⟨eM⟩

end IsDedekindDomain.HeightOneSpectrum
