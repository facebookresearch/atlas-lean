/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.EndpointReplacement
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# Recognizing maps of fundamental groupoids on components and marked loops

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Exercise 13, printed p. 39.
-/

public noncomputable section

open CategoryTheory Function

namespace FundamentalGroupoid

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Fullness on the fundamental groupoid means replacement with fixed endpoints.**
The functor induced by a continuous map $f:X\to Y$ is full exactly when, for each pair
$a,b\in X$, every path from $f(a)$ to $f(b)$ is homotopic relative to its endpoints to
the image of a path from $a$ to $b$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, poses the path-replacement criterion
for a path-connected subspace. The functorial formulation is derived here. -/
theorem full_iff_endpoint_replacement (f : C(X, Y)) : (map f).Full ↔
    ∀ a b : X, ∀ v : Path (f a) (f b), ∃ w : Path a b, v.Homotopic (w.map f.continuous) := by
  constructor
  · intro h a b v
    obtain ⟨W, hW⟩ := h.map_surjective (X := mk a) (Y := mk b) (Path.Homotopic.Quotient.mk v)
    obtain ⟨w, rfl⟩ := Path.Homotopic.Quotient.mk_surjective W
    exact ⟨w, Path.Homotopic.Quotient.eq.mp hW.symm⟩
  · intro h; constructor; rintro ⟨a⟩ ⟨b⟩ V
    obtain ⟨v, rfl⟩ := Path.Homotopic.Quotient.mk_surjective V
    obtain ⟨w, hw⟩ := h a b v
    exact ⟨Path.Homotopic.Quotient.mk w, Path.Homotopic.Quotient.eq.mpr hw.symm⟩

private lemma joined_of_mk_eq {a b : X} (h : ZerothHomotopy.mk a = .mk b) : Joined a b :=
  Quotient.exact (s := pathSetoid X) h

/-- **Fullness tests component injectivity and surjectivity on marked loop groups.**
Let $B\subseteq X$ meet each path component of $X$. The functor on fundamental groupoids
induced by $f:X\to Y$ is full if and only if the map on path components is injective
and the induced maps on fundamental groups at the points of $B$ are surjective. No
local connectivity, nonemptiness, or restriction on the target components is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, poses the one-basepoint subspace case.
The component obstruction and marked-set criterion are derived here. -/
theorem full_iff_components_and_loops (f : C(X, Y)) (B : Set X)
    (hB : ∀ a, ∃ o ∈ B, Joined o a) : (map f).Full ↔
      Injective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) ∧
      ∀ o ∈ B, Surjective (FundamentalGroup.map f o) := by
  constructor
  · intro h; have rep := (full_iff_endpoint_replacement f).mp h
    constructor
    · intro A D he
      obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective A
      obtain ⟨d, rfl⟩ := ZerothHomotopy.mk_surjective D
      obtain ⟨v⟩ := joined_of_mk_eq (show ZerothHomotopy.mk (f a) = .mk (f d) from he)
      obtain ⟨w, _⟩ := rep a d v
      exact ZerothHomotopy.sound w
    · intro o _ g
      obtain ⟨s, hs⟩ := h.map_surjective (X := mk o) (Y := mk o) g.asHom
      exact ⟨.of s, End.ext hs⟩
  · rintro ⟨hi, hs⟩; apply (full_iff_endpoint_replacement f).mpr; intro a b v
    obtain ⟨o, ho, ⟨l⟩⟩ := hB a
    have hab : Joined a b := joined_of_mk_eq (hi (a₁ := .mk a) (a₂ := .mk b)
      (ZerothHomotopy.sound v))
    exact (exists_replacement_iff_mem_range f l (l.trans hab.somePath) v).mpr (hs o ho _)

/-- **Faithfulness on the fundamental groupoid is detected on marked loop groups.**
If $B$ meets each path component of $X$, the functor induced by $f:X\to Y$ is faithful
exactly when the fundamental-group homomorphism at each point of $B$ is injective.
Unlike fullness, this imposes no injectivity condition on the map of path components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, asks for existence of endpoint-fixed
replacements. This uniqueness criterion on classes is derived here. -/
theorem faithful_iff_marked_loops (f : C(X, Y)) (B : Set X)
    (hB : ∀ a, ∃ o ∈ B, Joined o a) : (map f).Faithful ↔
      ∀ o ∈ B, Injective (FundamentalGroup.map f o) := by
  constructor
  · intro h o _ g k hg; apply End.ext
    exact h.map_injective (X := mk o) (Y := mk o) (congrArg End.asHom hg)
  · intro hi; constructor; rintro ⟨a⟩ ⟨b⟩ P Q he
    obtain ⟨o, ho, ⟨l⟩⟩ := hB a
    obtain ⟨v, _⟩ := Path.Homotopic.Quotient.mk_surjective P
    let r := l.trans v
    apply (closePathEquiv l r).injective; apply hi o ho
    rw [closePathEquiv_map, closePathEquiv_map]
    exact congrArg (closePathEquiv _ _) he

/-- **Essential surjectivity means reaching every target path component.**
The functor on fundamental groupoids induced by a continuous map is essentially
surjective exactly when the induced map of path components is surjective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Proposition 1.2, p. 26, for endpoint-fixed path classes,
and p. 28 for paths joining basepoints in one path component. The essential-surjectivity
formulation is derived here. -/
theorem essSurj_iff_components (f : C(X, Y)) : (map f).EssSurj ↔
    Surjective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) := by
  constructor
  · intro h Q; obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective Q
    obtain ⟨⟨x⟩, ⟨i⟩⟩ := h.mem_essImage (mk y)
    obtain ⟨v, _⟩ := Path.Homotopic.Quotient.mk_surjective i.hom
    exact ⟨.mk x, ZerothHomotopy.sound v⟩
  · intro h; constructor; rintro ⟨y⟩
    obtain ⟨A, hA⟩ := h (.mk y)
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective A
    obtain ⟨w⟩ := joined_of_mk_eq (show ZerothHomotopy.mk (f x) = .mk y from hA)
    exact ⟨mk x, ⟨(Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk w)⟩⟩

/-- **Equivalence on fundamental groupoids is detected by components and marked loops.**
Let $B$ meet every path component of $X$. The functor induced by $f:X\to Y$ is an
equivalence of fundamental groupoids if and only if the induced map on path components
is bijective and the induced maps on loop groups at the points of $B$ are bijective.
This is a criterion on fundamental groupoids, not a homotopy equivalence criterion for spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, poses the connected-source subspace
surjectivity criterion. The combined equivalence criterion is derived here. -/
theorem isEquivalence_iff_components_and_loops (f : C(X, Y)) (B : Set X)
    (hB : ∀ a, ∃ o ∈ B, Joined o a) : (map f).IsEquivalence ↔
      Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) ∧
      ∀ o ∈ B, Bijective (FundamentalGroup.map f o) := by
  constructor
  · intro h
    obtain ⟨hi, hs⟩ := (full_iff_components_and_loops f B hB).mp h.full
    exact ⟨⟨hi, (essSurj_iff_components f).mp h.essSurj⟩, fun o ho =>
      ⟨(faithful_iff_marked_loops f B hB).mp h.faithful o ho, hs o ho⟩⟩
  · rintro ⟨h, hb⟩
    exact ⟨(faithful_iff_marked_loops f B hB).mpr (fun o ho => (hb o ho).1),
      (full_iff_components_and_loops f B hB).mpr ⟨h.1, fun o ho => (hb o ho).2⟩,
      (essSurj_iff_components f).mpr h.2⟩

end FundamentalGroupoid
