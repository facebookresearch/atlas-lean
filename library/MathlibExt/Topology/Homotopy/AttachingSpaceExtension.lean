/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
import Mathlib.Topology.CompactOpen

/-!
# Homotopy extension after attaching a space

If the pair $(X,A)$ has the homotopy extension property, attaching $X$ to $Y$ along any
continuous map $A\to Y$ gives a pair with the same property. The homotopy is prescribed on
$Y$; the attaching map need not be an inclusion. No closedness or separation is assumed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  Exercise 28, p. 20. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits Topology ContinuousMap
open scoped unitInterval

universe u v

namespace TopCat

-- The point-set pushout is a quotient of the disjoint union. Use it to glue maps into targets
-- of any universe, not just objects of the pushout's own universe.
private theorem exists_gluedMap {A X Y P : TopCat.{u}} {i : A ⟶ X} {f : A ⟶ Y}
    {j : X ⟶ P} {k : Y ⟶ P} (sq : IsPushout i f j k) {W : Type v} [TopologicalSpace W]
    (l : C(X, W)) (r : C(Y, W)) (h : ∀ a, l (i a) = r (f a)) :
    ∃ d : C(P, W), (∀ x, d (j x) = l x) ∧ ∀ y, d (k y) = r y := by
  let U := forget TopCat.{u}
  let i' := U.map i
  let f' := U.map f
  let q := sq.map U
  let m := q.desc (Types.Pushout.inl i' f') (Types.Pushout.inr i' f') (Types.Pushout.condition ..)
  let g : Types.Pushout i' f' → W := Quot.lift (Sum.elim l r) (by rintro _ _ ⟨a⟩; exact h a)
  let d : P → W := g ∘ m
  have hl (x : X) : d (j x) = l x := by
    change g (m (j x)) = g ((Types.Pushout.inl i' f') x)
    exact congrArg g (congrArg (fun w : U.obj X ⟶ Types.Pushout i' f' ↦ w x)
      (q.inl_desc (Types.Pushout.inl i' f') (Types.Pushout.inr i' f') (Types.Pushout.condition ..)))
  have hr (y : Y) : d (k y) = r y := by
    change g (m (k y)) = g ((Types.Pushout.inr i' f') y)
    exact congrArg g (congrArg (fun w : U.obj Y ⟶ Types.Pushout i' f' ↦ w y)
      (q.inr_desc (Types.Pushout.inl i' f') (Types.Pushout.inr i' f') (Types.Pushout.condition ..)))
  have he : d ∘ (Sum.elim j k : X ⊕ Y → P) = Sum.elim l r := by
    funext a; cases a with
    | inl x => exact hl x
    | inr y => exact hr y
  refine ⟨⟨d, (isQuotientMap_sumElim_of_isPushout sq).continuous_iff.mpr ?_⟩, hl, hr⟩
  rw [he]; exact l.continuous.sumElim r.continuous

variable {X Y P : TopCat.{u}} {A : Set X} {f : TopCat.of A ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}

/-- **The old space embeds in an adjunction space.** Let $A$ be a subspace of $X$ and attach
$X$ to $Y$ by a continuous map $A\to Y$. Then the canonical map from $Y$ to the resulting
pushout is a topological embedding, even if the attaching map identifies points of $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Exercise 28, p. 20 (the subspace in the adjunction pair). -/
theorem isEmbedding_inr_of_attachingSpace (sq : IsPushout (ofHom (subtypeVal A)) f j k) :
    IsEmbedding k := by
  refine ⟨⟨TopologicalSpace.ext (funext fun V ↦ propext ?_)⟩,
    Types.pushoutCocone_inr_injective_of_isColimit (sq.map (forget TopCat)).isColimit
      Subtype.val_injective⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hV ↦ ?_, fun ⟨W, hW, he⟩ ↦ he ▸ hW.preimage k.hom.continuous⟩
  obtain ⟨U, hU, he⟩ := IsInducing.subtypeVal.isOpen_iff.mp (hV.preimage f.hom.continuous)
  let l : C(X, Prop) := ⟨(· ∈ U), isOpen_iff_continuous_mem.mp hU⟩
  let r : C(Y, Prop) := ⟨(· ∈ V), isOpen_iff_continuous_mem.mp hV⟩
  obtain ⟨d, _, hd⟩ := exists_gluedMap sq l r (fun a ↦ propext (Set.ext_iff.mp he a))
  exact ⟨{p | d p}, isOpen_iff_continuous_mem.mpr d.continuous, Set.ext fun y ↦ Iff.of_eq (hd y)⟩

/-- **Extending a homotopy after an attachment.** Let $P$ be the pushout which attaches $X$ to
$Y$ by a continuous map $f:A\to Y$ on a subspace $A\subseteq X$, and let $k:Y\to P$ be the
canonical map. Suppose $(X,A)$ has the homotopy extension property. For each map $g:P\to Z$,
a homotopy $h:I\times Y\to Z$ starting at $g\circ k$ extends to a homotopy on $P$ starting at
$g$, whose restriction along $k$ is $h$ at every time. Here $I=[0,1]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Exercise 28, p. 20. -/
theorem exists_homotopyExtension_of_isPushout
    (sq : IsPushout (ofHom (subtypeVal A)) f j k) (hA : A.HasHomotopyExtensionProperty.{u, v})
    {Z : Type v} [TopologicalSpace Z] (g : C(P, Z)) (h : C(I × Y, Z))
    (h₀ : ∀ y, h (0, y) = g (k y)) :
    ∃ H : C(I × P, Z), (∀ p, H (0, p) = g p) ∧ ∀ t y, H (t, k y) = h (t, y) := by
  let hA' : C(I × A, Z) := h.comp ((ContinuousMap.id I).prodMap f.hom)
  obtain ⟨L, hL₀, hLA⟩ := hA Z (g.comp j.hom) hA' (fun a ↦
    (h₀ (f a)).trans (congrArg g (CategoryTheory.congr_fun sq.w a).symm))
  let l := (L.comp prodSwap).curry
  let r := (h.comp prodSwap).curry
  obtain ⟨d, hl, hr⟩ := exists_gluedMap sq l r (fun a ↦ ContinuousMap.ext fun t ↦ hLA t a)
  let H := d.uncurry.comp prodSwap
  have hX (t : I) (x : X) : H (t, j x) = L (t, x) := congrArg (fun p : C(I, Z) ↦ p t) (hl x)
  have hY (t : I) (y : Y) : H (t, k y) = h (t, y) := congrArg (fun p : C(I, Z) ↦ p t) (hr y)
  refine ⟨H, ?_, hY⟩
  intro p
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) p
  · exact (hX 0 x).trans (hL₀ x)
  · exact (hY 0 y).trans (h₀ y)

/-- **Homotopy extension for the adjunction pair.** If $(X,A)$ has the homotopy extension
property and $P$ is obtained by attaching $X$ to $Y$ along a continuous map $A\to Y$, then the
image of $Y$ in $P$, with its subspace topology, has the homotopy extension property in $P$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Exercise 28, p. 20. -/
theorem hasHomotopyExtensionProperty_range_of_isPushout
    (sq : IsPushout (ofHom (subtypeVal A)) f j k) (hA : A.HasHomotopyExtensionProperty.{u, v}) :
    (Set.range k).HasHomotopyExtensionProperty.{u, v} := by
  intro Z _ g h h₀
  let s : C(Y, Set.range k) := ⟨fun y ↦ ⟨k y, Set.mem_range_self y⟩, k.hom.continuous.subtype_mk _⟩
  obtain ⟨H, H₀, Hk⟩ := exists_homotopyExtension_of_isPushout sq hA g
    (h.comp ((ContinuousMap.id I).prodMap s)) (fun y ↦ h₀ (s y))
  refine ⟨H, H₀, ?_⟩
  rintro t ⟨_, y, rfl⟩; exact Hk t y

end TopCat
