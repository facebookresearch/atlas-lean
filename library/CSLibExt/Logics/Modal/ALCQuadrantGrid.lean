/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Logic.Relation

/-!
# Total successors with commuting squares give a map from the quadrant grid

In an ALC interpretation with role names `x` and `y`, suppose every element reachable from `d₀`
along `x`- and `y`-edges has an `x`-successor and a `y`-successor, and that at every such element
the two-step paths "first `y`, then `x`" and "first `x`, then `y`" end at the same element. Then
the quadrant grid `ℕ × ℕ` maps into the domain, sending the origin to `d₀`, horizontal steps to
`x`-edges and vertical steps to `y`-edges.
-/

public section

namespace Cslib.Logic.Modal.ALC

universe u v w d

/-- **Total successors with commuting squares give a map from the quadrant grid.** Let `I` be an
ALC interpretation, `x` and `y` role names and $d_0$ an element of its domain, and call an element
*forward reachable* when a finite path from $d_0$ leads to it, each step going from an element to
an `x`-successor or a `y`-successor of it. Suppose that every forward reachable element has an
`x`-successor and a `y`-successor, and that for every forward reachable element $e$ and all
elements $e_1, e_2, d, d'$ with $(e, e_1) \in y^I$, $(e_1, d) \in x^I$, $(e, e_2) \in x^I$ and
$(e_2, d') \in y^I$ we have $d = d'$. Then there is a map $\pi \colon \mathbb N \times \mathbb N \to
\Delta^I$ with $\pi(0, 0) = d_0$ such that $(\pi(i, j), \pi(i + 1, j)) \in x^I$ and
$(\pi(i, j), \pi(i, j + 1)) \in y^I$ for all natural numbers $i$ and $j$.

Source: the ATLAS roadmap page *Total successors with commuting squares give a map from the
quadrant grid*, after [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in
description logic* (Section 6.2, proof of Lemma 27, the inductive definition of the map $\pi$,
pp. 751–752)][bonatti2009circumscription]. -/
theorem Interpretation.exists_quadrant_grid_map {ConceptName : Type u} {Role : Type v}
    {Individual : Type w} (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (x y : Role) (d₀ : I.Domain)
    (hsucc : ∀ e, Relation.ReflTransGen (fun a b => I.modal.toFrame.diagonal x a b ∨
        I.modal.toFrame.diagonal y a b) d₀ e →
      (∃ d', I.modal.toFrame.diagonal x e d') ∧ ∃ d', I.modal.toFrame.diagonal y e d')
    (hcomm : ∀ e, Relation.ReflTransGen (fun a b => I.modal.toFrame.diagonal x a b ∨
        I.modal.toFrame.diagonal y a b) d₀ e →
      ∀ e₁ e₂ d₁ d₂, I.modal.toFrame.diagonal y e e₁ → I.modal.toFrame.diagonal x e₁ d₁ →
        I.modal.toFrame.diagonal x e e₂ → I.modal.toFrame.diagonal y e₂ d₂ → d₁ = d₂) :
    ∃ π : ℕ × ℕ → I.Domain, π (0, 0) = d₀ ∧ ∀ i j : ℕ,
      I.modal.toFrame.diagonal x (π (i, j)) (π (i + 1, j)) ∧
        I.modal.toFrame.diagonal y (π (i, j)) (π (i, j + 1)) := by
  let R : I.Domain → I.Domain → Prop := fun a b =>
    I.modal.toFrame.diagonal x a b ∨ I.modal.toFrame.diagonal y a b
  let S := {e : I.Domain // Relation.ReflTransGen R d₀ e}
  let xs : S → S := fun e =>
    ⟨(hsucc e.1 e.2).1.choose, e.2.tail (Or.inl (hsucc e.1 e.2).1.choose_spec)⟩
  let ys : S → S := fun e =>
    ⟨(hsucc e.1 e.2).2.choose, e.2.tail (Or.inr (hsucc e.1 e.2).2.choose_spec)⟩
  have hxs : ∀ e : S, I.modal.toFrame.diagonal x e.1 (xs e).1 := fun e =>
    (hsucc e.1 e.2).1.choose_spec
  have hys : ∀ e : S, I.modal.toFrame.diagonal y e.1 (ys e).1 := fun e =>
    (hsucc e.1 e.2).2.choose_spec
  let col : ℕ → S := fun j => Nat.rec ⟨d₀, Relation.ReflTransGen.refl⟩ (fun _ e => ys e) j
  let f : ℕ → ℕ → S := fun i j => Nat.rec (col j) (fun _ e => xs e) i
  refine ⟨fun p => (f p.1 p.2).1, rfl, fun i j => ⟨hxs (f i j), ?_⟩⟩
  change I.modal.toFrame.diagonal y (f i j).1 (f i (j + 1)).1
  induction i with
  | zero => exact hys (col j)
  | succ i ih =>
    obtain ⟨d₂, hd₂⟩ := (hsucc (xs (f i j)).1 (xs (f i j)).2).2
    have h := hcomm (f i j).1 (f i j).2 (f i (j + 1)).1 (xs (f i j)).1 (xs (f i (j + 1))).1 d₂
      ih (hxs (f i (j + 1))) (hxs (f i j)) hd₂
    change I.modal.toFrame.diagonal y (xs (f i j)).1 (xs (f i (j + 1))).1
    rw [h]
    exact hd₂

end Cslib.Logic.Modal.ALC
