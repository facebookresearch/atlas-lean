/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order

/-!
# Davis's characterization of complete lattices

A missing infimum yields a chain `c` with no supremum. A second chain, in the upper bounds
of `c`, lets us construct a monotone map with no fixed point. Neither chain needs to be
well-ordered by the lattice order: we use an auxiliary well-order to break ties.
-/

namespace Lattice

variable {α : Type*}

-- A maximal lower bound would be greatest, since lower bounds are closed under binary joins.
private theorem exists_unbounded_chain_of_no_glb [SemilatticeSup α] {s : Set α}
    (hs : ¬ ∃ a, IsGLB s a) :
    ∃ c ⊆ lowerBounds s, IsChain (· ≤ ·) c ∧ ∀ x ∈ lowerBounds s, x ∉ upperBounds c := by
  by_contra! h
  obtain ⟨m, hm, hmax⟩ := zorn_le₀ (lowerBounds s) fun c hcs hc => h c hcs hc
  refine hs ⟨m, hm, ?_⟩
  intro x hx
  have hsup : m ⊔ x ∈ lowerBounds s := fun _ hy => sup_le (hm hy) (hx hy)
  exact le_sup_right.trans (hmax hsup le_sup_left)

-- Pick the earliest chain element not below the argument in a fixed auxiliary well-order.
-- As the argument increases the choice either stays put or is passed by the argument.
private theorem exists_chain_selector [Preorder α] {c : Set α} (hc : IsChain (· ≤ ·) c) :
    ∃ f : {x // x ∉ upperBounds c} →o α, ∀ x, f x ∈ c ∧ ¬ f x ≤ x.val := by
  let candidates (x : {x // x ∉ upperBounds c}) := {z ∈ c | ¬ z ≤ x.val}
  have hn (x) : (candidates x).Nonempty := by
    by_contra h
    exact x.property fun z hz => Classical.byContradiction fun hzx => h ⟨z, hz, hzx⟩
  have wf : WellFounded (WellOrderingRel : α → α → Prop) := WellOrderingRel.isWellOrder.wf
  let f (x) := wf.min (candidates x) (hn x)
  have hf (x) : f x ∈ candidates x := wf.min_mem _ _
  refine ⟨⟨f, ?_⟩, hf⟩
  intro x y hxy
  rcases hc.total (hf x).1 (hf y).1 with h | h
  · exact h
  have hmem : f x ∈ candidates y := ⟨(hf x).1, fun h' => (hf y).2 (h.trans h')⟩
  have heq : f y = f x := wf.min_eq_of_forall_not_lt hmem fun z hz =>
    wf.not_lt_min (candidates x) ⟨hz.1, fun hzx => hz.2 (hzx.trans hxy)⟩
  exact heq.ge

open OrderDual in
private theorem exists_isGLB_of_fixedPointProperty [Lattice α]
    (h : ∀ f : α →o α, ∃ x, Function.IsFixedPt f x) (s : Set α) : ∃ a, IsGLB s a := by
  classical
  by_contra hs
  obtain ⟨c, hcs, hc, hgap⟩ := exists_unbounded_chain_of_no_glb hs
  have hno : ¬ ∃ a, IsLUB c a := by
    rintro ⟨a, ha⟩
    exact hgap a (fun _ hy => ha.2 fun _ hz => hcs hz hy) ha.1
  obtain ⟨d, hd, hchain, hsep⟩ := exists_unbounded_chain_of_no_glb (α := αᵒᵈ) (s := c) hno
  obtain ⟨up, hup⟩ := exists_chain_selector hc
  obtain ⟨down, hdown⟩ := exists_chain_selector hchain
  let u (x : α) (hx : x ∈ upperBounds c) : {z // z ∉ upperBounds d} :=
    ⟨toDual x, hsep (toDual x) hx⟩
  -- Every value on the lower side belongs to `c`, and every value on the upper side bounds `c`.
  let f (x : α) := if hx : x ∈ upperBounds c then ofDual (down (u x hx)) else up ⟨x, hx⟩
  have hf : Monotone f := by
    intro x y hxy
    dsimp only [f]
    split_ifs with hx hy hy
    · exact down.mono (a := u y hy) (b := u x hx) hxy
    · exact (hy (upperBounds_mono_mem hxy hx)).elim
    · exact hd (hdown (u y hy)).1 (hup ⟨x, hx⟩).1
    · exact up.mono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
  obtain ⟨x, hx⟩ := h ⟨f, hf⟩
  change f x = x at hx
  dsimp only [f] at hx
  split_ifs at hx with hxc
  · exact (hdown (u x hxc)).2 hx.ge
  · exact (hup ⟨x, hxc⟩).2 hx.le

/-- **Davis's characterization of complete lattices.** Let $L$ be a lattice. Every monotone
map $f : L \to L$ has a fixed point if and only if every subset of $L$, including the empty
set, has both a least upper bound and a greatest lower bound in $L$.

Source: [Anne C. Davis, *A characterization of complete lattices*, Pacific Journal of Mathematics
5 (1955), no. 2 (pp. 311–319)][davis1955complete]. -/
public theorem fixedPointProperty_iff_complete (α : Type*) [Lattice α] :
    (∀ f : α →o α, ∃ x, Function.IsFixedPt f x) ↔
      ∀ s : Set α, (∃ a, IsLUB s a) ∧ (∃ a, IsGLB s a) := by
  constructor
  · intro h s
    obtain ⟨a, ha⟩ := exists_isGLB_of_fixedPointProperty h (upperBounds s)
    exact ⟨⟨a, isGLB_upperBounds.mp ha⟩, exists_isGLB_of_fixedPointProperty h s⟩
  · intro h f
    let : SupSet α := ⟨fun s => (h s).1.choose⟩
    let := completeLatticeOfSup α fun s => (h s).1.choose_spec
    exact ⟨f.lfp, f.isFixedPt_lfp⟩

end Lattice
