/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ZeroDivisorGraph
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Module.Torsion.Basic

/-! # Artinianness from a principal ideal and its annihilator -/

namespace ZeroDivisorGraph.Vertex

/-- Let $x$ be a nonzero zero divisor in a nontrivial commutative ring $R$. If the principal
ideal $Rx$ and its annihilator $\{r\in R:rx=0\}$ are Artinian as $R$-modules, then $R$ is
an Artinian ring. The vertex supplies $x$; the implication itself needs no further use of
nontriviality or the zero-divisor property.

Source: M. Behboodi and Z. Rakeei,
[*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2)
(2011), §1, proof of Theorem 1.1, pp. 3–4, descending case; the quotient isomorphism and
extension step are on p. 4 (not read; unverified). -/
public lemma isArtinianRing_of_span_and_annihilator {R : Type*} [CommRing R]
    [_nontrivial : Nontrivial R] (x : Vertex R) (hI : IsArtinian R (Ideal.span {(x : R)}))
    (hP : IsArtinian R (Ideal.span {(x : R)}).annihilator) : IsArtinianRing R := by
  refine (isArtinian_iff_submodule_quotient (Ideal.span {(x : R)}).annihilator).mpr ⟨hP, ?_⟩
  change IsArtinian R (R ⧸ (Submodule.span R {(x : R)}).annihilator)
  rw [Ideal.annihilator_span_singleton_eq_torsionOf]
  exact (Ideal.quotTorsionOfEquivSpanSingleton R R (x : R)).isArtinian_iff.mpr hI

end ZeroDivisorGraph.Vertex
