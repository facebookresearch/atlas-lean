/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Complex subfields closed for straightedge-and-compass construction

Following Lipman, a subfield `E` of `ℂ` is a constructible field when it contains the complex
conjugate of each of its elements and every complex square root of each of its elements
(`Subfield.IsLipmanConstructible`). The name records a closure property of the field; it does not
say that the elements of `E` can be constructed from `0` and `1` alone.

The whole of `ℂ` is constructible (`Subfield.isLipmanConstructible_top`), the infimum of any set
of constructible subfields is constructible (`Subfield.IsLipmanConstructible.sInf`), and so every
subset of `ℂ` lies in a least constructible subfield
(`Subfield.exists_isLeast_isLipmanConstructible`).

## References

* [J. Lipman, *Notes and Exercises on Constructibility* (p. 1, opening
  paragraph)][lipman2009constructibility]
-/

open ComplexConjugate

namespace Subfield

@[expose] public section

/-- **Complex subfields closed for straightedge-and-compass construction.** A subfield $E$ of
$\mathbb{C}$ is a *constructible field* in Lipman's sense if it satisfies two closure conditions:
for each $z \in E$ its complex conjugate $\overline{z}$ belongs to $E$, and whenever
$w \in \mathbb{C}$ satisfies $w^2 = z$ for some $z \in E$, one has $w \in E$. This names a closure
property of a field, not a requirement that all of its elements be constructible starting only
from $0$ and $1$.

Source: [J. Lipman, *Notes and Exercises on Constructibility* (p. 1, definition in the opening
paragraph)][lipman2009constructibility]. -/
def IsLipmanConstructible (E : Subfield ℂ) : Prop :=
  (∀ z ∈ E, conj z ∈ E) ∧ ∀ z ∈ E, ∀ w : ℂ, w ^ 2 = z → w ∈ E

end

-- The whole of `ℂ` is a constructible subfield.
public theorem isLipmanConstructible_top : (⊤ : Subfield ℂ).IsLipmanConstructible :=
  ⟨fun z _ => mem_top (conj z), fun _ _ w _ => mem_top w⟩

-- The infimum of a set of constructible subfields of `ℂ` is constructible.
public theorem IsLipmanConstructible.sInf {S : Set (Subfield ℂ)}
    (hS : ∀ E ∈ S, E.IsLipmanConstructible) : (sInf S).IsLipmanConstructible := by
  refine ⟨fun z hz => mem_sInf.mpr fun E hE => (hS E hE).1 z (mem_sInf.mp hz E hE),
    fun z hz w hw => mem_sInf.mpr fun E hE => (hS E hE).2 z (mem_sInf.mp hz E hE) w hw⟩

-- Every subset of `ℂ` lies in a least constructible subfield of `ℂ`: the infimum of the
-- constructible subfields that contain it.
public theorem exists_isLeast_isLipmanConstructible (s : Set ℂ) :
    ∃ E : Subfield ℂ, IsLeast {F : Subfield ℂ | s ⊆ F ∧ F.IsLipmanConstructible} E :=
  ⟨sInf {F : Subfield ℂ | s ⊆ F ∧ F.IsLipmanConstructible},
    ⟨fun _ hx => mem_sInf.mpr fun _ hF => hF.1 hx, IsLipmanConstructible.sInf fun _ hF => hF.2⟩,
    fun _ hF => sInf_le hF⟩

end Subfield
