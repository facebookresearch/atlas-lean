/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FiniteGroupAlgebraBasis
public import MathlibExt.RepresentationTheory.GroupAlgebraAugmentationIdeal

/-! # The annihilator of the trivial group module -/

open MonoidAlgebra
open WantedExt.RepresentationTheory.AugmentationIdeal (augmentationIdeal)

namespace TrivialAction

/-- **The augmentation ideal is the full annihilator of the trivial module.** Let $G$ be a
finite group and $R$ a commutative ring with identity. Write $\varepsilon$ and $I_G$ for
the augmentation and its kernel from
`WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal`.
Give $R$ the $R[G]$-module structure `Module.compHom` along $\varepsilon$. Then $x$ acts on
$r$ by $\varepsilon(x)r$, so each group element in `MonoidAlgebra.finiteGroupAlgebraBasis`
acts as the identity. An element $x$ lies in $I_G$ exactly when it kills every $r \in R$.
Thus $I_G$ is the annihilator of $R$ as an $R[G]$-module.

Source: [Peter Webb, *A Course in Finite Group Representation Theory* (author’s prepublication
version of 23 February 2016, §6.3, Proposition 6.3.3(1) and its proof,
p. 92)][webb2016course] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (RingHom.toModule_smul, MonoidAlgebra.basis_apply,
Finsupp.sum_single_index, RingHom.mem_ker and
Module.mem_annihilator)][mathlib-v4-36-0] (not read; unverified). -/
public theorem criterion (G R : Type*) [Group G] [Finite G] [CommRing R] :
    let ε := (augmentationIdeal G R).val.1
    let I := (augmentationIdeal G R).val.2
    letI : Module R[G] R := Module.compHom R ε
    (∀ x : R[G], ∀ r : R, x • r = ε x * r) ∧
    (∀ g : G, ∀ r : R, (finiteGroupAlgebraBasis R G).1 g • r = r) ∧
    (∀ x : R[G], x ∈ I ↔ ∀ r : R, x • r = 0) ∧ I = Module.annihilator R[G] R := by
  intro ε I
  let _ : Module R[G] R := Module.compHom R ε
  have act (x : R[G]) (r : R) : x • r = ε x * r := ε.toModule_smul x r
  have mem (x : R[G]) : x ∈ I ↔ ∀ r : R, x • r = 0 := by
    rw [show I = RingHom.ker ε from (augmentationIdeal G R).property.2.1, RingHom.mem_ker]
    constructor
    · intro hx r
      rw [act, hx, zero_mul]
    · intro hx
      simpa only [act, mul_one] using hx 1
  refine ⟨act, ?_, mem, ?_⟩
  · intro g r
    change (single g 1 : R[G]) • r = r
    rw [act, (augmentationIdeal G R).property.1]
    simp
  · ext x
    rw [mem, Module.mem_annihilator]

end TrivialAction
