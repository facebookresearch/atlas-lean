/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Contractible
public import MathlibExt.Topology.Homotopy.Cofibration

/-!
# Collapsing a contractible subspace with the homotopy extension property

If a subspace `A` of `X` has the homotopy extension property and is contractible,
then the quotient map `X → X/A` collapsing `A` to a point is a homotopy equivalence.
The quotient `X/A` is described by any quotient map `q : X → Z` whose fibres are the
singletons of points outside `A` together with `A` itself.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0, Proposition 0.17, p. 15.
-/

public section

open scoped unitInterval
open Topology

universe u v w

namespace Set.HasHomotopyExtensionProperty

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

/-- **Collapsing a contractible subspace with the homotopy extension property is a homotopy
equivalence.** Let $A \subseteq X$ be a contractible subspace such that the pair $(X, A)$ has the
homotopy extension property. Let $q \colon X \to Z$ be a quotient map with $q(x) = q(y)$ exactly
when $x = y$ or both $x$ and $y$ lie in $A$, so that $Z$ is the quotient space $X/A$ obtained by
collapsing $A$ to a point and $q$ is the quotient map. Then $q$ is a homotopy equivalence: there
is a homotopy equivalence $X \simeq Z$ whose underlying map is $q$.

A. Hatcher, *Algebraic Topology*, Chapter 0, Proposition 0.17, p. 15. -/
theorem exists_homotopyEquiv_of_isQuotientMap {A : Set X}
    (hA : A.HasHomotopyExtensionProperty.{u, max u w}) [ContractibleSpace A]
    (q : C(X, Z)) (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    ∃ e : ContinuousMap.HomotopyEquiv X Z, e.toFun = q := by
  -- A contraction `F` of `A` to a point `a₀`.
  obtain ⟨a₀, ⟨F⟩⟩ := id_nullhomotopic A
  let ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- Extend the contraction, viewed as a homotopy of the inclusion, to a homotopy of `id X`
  -- (with values in a copy of `X` in the universe that the extension property allows).
  let up : C(X, ULift.{w} X) := ⟨ULift.up, continuous_uliftUp⟩
  let down : C(ULift.{w} X, X) := ⟨ULift.down, continuous_uliftDown⟩
  obtain ⟨H', hH0', hHA'⟩ := hA (ULift.{w} X) up ((up.comp ι).comp F.toContinuousMap)
    (fun a => by simp [up, ι])
  let H : C(I × X, X) := down.comp H'
  have hH0 : ∀ x : X, H (0, x) = x := fun x => by simp [H, down, hH0', up]
  have hHA : ∀ (t : I) (a : A), H (t, a.val) = (F (t, a)).val := fun t a => by
    simp [H, down, hHA', up, ι]
  have hHmem : ∀ (t : I) (x : X), x ∈ A → H (t, x) ∈ A := by
    intro t x hx
    rw [hHA t ⟨x, hx⟩]
    exact (F (t, ⟨x, hx⟩)).property
  have hH1 : ∀ x : X, x ∈ A → H (1, x) = a₀ := by
    intro x hx
    rw [hHA 1 ⟨x, hx⟩]
    simp
  -- Each stage of the extended homotopy descends to the quotient.
  have hfactor : ∀ t : I, Function.FactorsThrough (q.comp (H.curry t)) q := by
    intro t x y hxy
    rcases (hker x y).mp hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact (hker _ _).mpr (Or.inr ⟨hHmem t x hx, hHmem t y hy⟩)
  let G : I × Z → Z := fun p => hq.lift (q.comp (H.curry p.1)) (hfactor p.1) p.2
  have hGq : ∀ (t : I) (x : X), G (t, q x) = q (H (t, x)) := by
    intro t x
    exact DFunLike.congr_fun (hq.lift_comp (q.comp (H.curry t)) (hfactor t)) x
  have hGcont : Continuous G := by
    refine hq.continuous_lift_prod_right ?_
    have : (fun p : I × X => G (p.1, q p.2)) = fun p => q (H p) := by
      funext p
      exact hGq p.1 p.2
    rw [this]
    exact q.continuous.comp H.continuous
  -- The final stage sends `A` to `a₀`, hence descends to a map `g : Z → X`.
  have hfactor₁ : Function.FactorsThrough (H.curry 1) q := by
    intro x y hxy
    rcases (hker x y).mp hxy with rfl | ⟨hx, hy⟩
    · rfl
    · simp only [ContinuousMap.curry_apply]
      rw [hH1 x hx, hH1 y hy]
  let g : C(Z, X) := hq.lift (H.curry 1) hfactor₁
  have hgq : ∀ x : X, g (q x) = H (1, x) := fun x =>
    DFunLike.congr_fun (hq.lift_comp (H.curry 1) hfactor₁) x
  -- `g ∘ q` is the final stage of the homotopy `H` starting at the identity.
  let HX : ContinuousMap.Homotopy (ContinuousMap.id X) (g.comp q) :=
    { toContinuousMap := H
      map_zero_left := fun x => hH0 x
      map_one_left := fun x => (hgq x).symm }
  -- `q ∘ g` is the final stage of the descended homotopy starting at the identity.
  let HZ : ContinuousMap.Homotopy (ContinuousMap.id Z) (q.comp g) :=
    { toContinuousMap := ⟨G, hGcont⟩
      map_zero_left := by
        intro z
        obtain ⟨x, rfl⟩ := hq.surjective z
        change G (0, q x) = q x
        rw [hGq, hH0]
      map_one_left := by
        intro z
        obtain ⟨x, rfl⟩ := hq.surjective z
        change G (1, q x) = q (g (q x))
        rw [hGq, hgq] }
  exact ⟨⟨q, g, ⟨HX.symm⟩, ⟨HZ.symm⟩⟩, rfl⟩

end Set.HasHomotopyExtensionProperty
