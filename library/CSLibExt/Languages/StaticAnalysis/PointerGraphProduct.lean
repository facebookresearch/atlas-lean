/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.StaticAnalysis.RegularGraphConstraints
public import Mathlib.Basic.Finite.Prod

/-!
# Products of regular graph constraints

A pair of vertices is allowed exactly when its two coordinates agree on root
and null status. Thus both projections reflect each distinguished vertex.
The cited version is an unrefereed technical report.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.PointerGraph

/-- The allowed pairs of vertices of two finite pointer graphs `A` and `B`.
A coordinate is the root exactly when the other is the root, and likewise
for the null vertex.

Source: Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph
Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1).
Section 2.9.1, Definition 24 and Proposition 25, pp. 6–7 (not read; unverified). -/
def prodVertices (A B : PointerGraph) : Set (A.V × B.V) :=
  {p | (p.1 = A.root ↔ p.2 = B.root) ∧ (p.1 = A.null ↔ p.2 = B.null)}

/-- The product carrier is the union of the two distinguished pairs and the
Cartesian product of the two sets of ordinary vertices.

Source: Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph
Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1).
Section 2.9.1, Definition 24 and Proposition 25, pp. 6–7 (not read; unverified). -/
theorem prodVertices_eq (A B : PointerGraph) :
    A.prodVertices B = {(A.root, B.root), (A.null, B.null)} ∪
      ({A.root, A.null}ᶜ ×ˢ {B.root, B.null}ᶜ) := by
  ext ⟨a, b⟩
  simp only [prodVertices, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_prod, Set.mem_compl_iff, Prod.ext_iff]
  grind [A.root_ne_null, B.root_ne_null]

/-- The product of two finite pointer graphs has the matched root and null
pairs as distinguished vertices and all pairs of ordinary vertices as its other
vertices. Each of the two edge labels must hold in both coordinates.

Source: Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph
Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1).
Section 2.9.1, Definition 24 and Proposition 25, pp. 6–7 (not read; unverified). -/
abbrev prod (A B : PointerGraph) : PointerGraph where
  V := A.prodVertices B
  root := ⟨(A.root, B.root), by simp [prodVertices, A.root_ne_null, B.root_ne_null]⟩
  null := ⟨(A.null, B.null), by simp [prodVertices, A.root_ne_null.symm, B.root_ne_null.symm]⟩
  root_ne_null h := A.root_ne_null (congrArg (fun p : A.prodVertices B => p.val.1) h)
  s₁ p q := A.s₁ p.val.1 q.val.1 ∧ B.s₁ p.val.2 q.val.2
  s₂ p q := A.s₂ p.val.1 q.val.1 ∧ B.s₂ p.val.2 q.val.2
  s₁_null_iff q := by simp [A.s₁_null_iff, B.s₁_null_iff, Subtype.ext_iff, Prod.ext_iff]
  s₂_null_iff q := by simp [A.s₂_null_iff, B.s₂_null_iff, Subtype.ext_iff, Prod.ext_iff]

/-- For any finite pointer graphs `G`, `A` and `B`, a homomorphism from `G` into
the restricted product exists exactly when homomorphisms from `G` to both factors
exist. This holds without any heap hypothesis on the graphs.

Source: Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph
Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1).
Section 2.9.1, Definition 24 and Proposition 25, pp. 6–7 (not read; unverified). -/
theorem satisfies_prod (G A B : PointerGraph) :
    G.Satisfies (A.prod B) ↔ G.Satisfies A ∧ G.Satisfies B := by
  constructor
  · rintro ⟨f, hf⟩
    have hr (x : G.V) : (f x).val.1 = A.root ↔ x = G.root := by
      rw [← hf.eq_root_iff x, Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun h => ⟨h, (f x).property.1.mp h⟩, And.left⟩
    have hn (x : G.V) : (f x).val.1 = A.null ↔ x = G.null := by
      rw [← hf.eq_null_iff x, Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun h => ⟨h, (f x).property.2.mp h⟩, And.left⟩
    exact ⟨⟨fun x => (f x).val.1, fun x y h => (hf.map_s₁ x y h).1,
        fun x y h => (hf.map_s₂ x y h).1, hr, hn⟩,
      ⟨fun x => (f x).val.2, fun x y h => (hf.map_s₁ x y h).2,
        fun x y h => (hf.map_s₂ x y h).2, fun x => (f x).property.1.symm.trans (hr x),
        fun x => (f x).property.2.symm.trans (hn x)⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    let pair : G.V → (A.prod B).V := fun x =>
      ⟨(f x, g x), (hf.eq_root_iff x).trans (hg.eq_root_iff x).symm,
        (hf.eq_null_iff x).trans (hg.eq_null_iff x).symm⟩
    refine ⟨pair, fun x y h => ⟨hf.map_s₁ x y h, hg.map_s₁ x y h⟩,
      fun x y h => ⟨hf.map_s₂ x y h, hg.map_s₂ x y h⟩, ?_, ?_⟩
    · intro x
      simp [pair, prod, Subtype.ext_iff, Prod.ext_iff, hf.eq_root_iff, hg.eq_root_iff]
    · intro x
      simp [pair, prod, Subtype.ext_iff, Prod.ext_iff, hf.eq_null_iff, hg.eq_null_iff]

end Cslib.StaticAnalysis.PointerGraph
