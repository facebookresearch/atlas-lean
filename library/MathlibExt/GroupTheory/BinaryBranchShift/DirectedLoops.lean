/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.Realization
import MathlibExt.GroupTheory.BinaryBranchShift.InactiveSheets

/-!
# Obtaining two different directed loops

Suppose a subgroup property passes from both projected stabilizers to a subgroup
containing a flip. Minimize directed edge count among full diagrams with finite edge
set realized in subgroups failing the property. After matching the swap edges, balance
would permit pruning after two lifts. An odd walk therefore supplies a loop labelled
`b` or `c`. Insert it and lift until its label is `d`. A second application supplies a
different loop.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter Diagram

/-- Two different directed labels, one of them `d`, fix possibly different cosets. -/
def TwoLoops (H : Subgroup Γ) : Prop :=
  ∃ p q, Edge H p (gen d) p ∧ (Edge H q (gen b) q ∨ Edge H q (gen c) q)

private structure Chart (P : Subgroup Γ → Prop) where
  V : Type
  E : Type
  [finiteE : Finite E]
  G : Diagram V E
  H : Subgroup Γ
  f : V → Γ
  bad : ¬ P H
  full : G.Full
  realized : G.Realized H f

namespace Chart

attribute [local instance] finiteE

variable {P : Subgroup Γ → Prop}

private def Least (X : Chart P) : Prop := ∀ Y : Chart P, X.G.cost ≤ Y.G.cost

private def Loop (X : Chart P) (x : Letter) : Prop :=
  ∃ e, X.G.src e = X.G.dst e ∧ X.G.lab e = x

private def Closed (P : Subgroup Γ → Prop) : Prop :=
  ∀ H, Flips H → (∀ i, P (child H i)) → P H

private theorem lift {X : Chart P} (hc : Closed P) (h : X.Least) :
    ∃ Y : Chart P, Y.Least ∧ (∀ x : Letter, x.live = true → X.Loop x → Y.Loop (x.part true)) ∧
      (X.G.Alternates → False) := by
  have hn : ¬ ∀ i, P (child X.H i) :=
    fun he => X.bad (hc _ (X.realized.flips X.full.active) he)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  obtain ⟨g, hg⟩ := X.realized.lift X.full.active j
  let Y : Chart P := ⟨_, _, X.G.lift, _, g, hj, X.full.lift, hg⟩
  refine ⟨Y, fun Z => (cost_lift _).trans_le (h Z), ?_, ?_⟩
  · rintro x hl ⟨e, he, hx⟩
    have hr : x.pass true = true := by cases x <;> simp_all [Letter.live, pass]
    exact ⟨(e, true), by simp [Y, Diagram.lift, he, hx, hr], congrArg (·.part true) hx⟩
  · intro ha
    obtain ⟨e, he, hf⟩ := X.full.prune_lift ha
    let u := (X.G.src e, true)
    let Z : Chart P := ⟨_, _, X.G.lift.replace (e, true) u idle, _, g, hj, hf u,
      hg.replace _ _ (by rw [gen_idle]; exact edge_refl _ _)⟩
    have hlt : Z.G.cost < X.G.lift.cost :=
      cost_replace_idle (G := X.G.lift) (e := (e, true)) ((part_live _ _).mpr ⟨he, rfl⟩) u
    exact (h Z).not_gt (hlt.trans_eq (cost_lift X.G))

private theorem normalize {X : Chart P} (h : X.Least) :
    ∃ Y : Chart P, Y.Least ∧ Y.G.Matched ∧ ∀ x, X.Loop x → Y.Loop x := by
  obtain ⟨U, q, g, hj, hm, hf, he⟩ := X.realized.normalize X.full
  let J : Diagram U X.E := ⟨q ∘ X.G.src, q ∘ X.G.dst, X.G.lab⟩
  let Y : Chart P := ⟨_, _, J, _, g, X.bad, hf, hj⟩
  refine ⟨Y, fun Z => he.trans_le (h Z), hm, ?_⟩
  rintro x ⟨e, he, hx⟩
  exact ⟨e, congrArg q he, hx⟩

private theorem unbalanced {X : Chart P} (hc : Closed P) (h : X.Least)
    (hm : X.G.Matched) : ¬ X.G.Balanced := by
  intro hb
  have hn : ¬ ∀ i, P (child X.H i) :=
    fun he => X.bad (hc _ (X.realized.flips X.full.active) he)
  obtain ⟨j, hj⟩ := not_forall.mp hn
  obtain ⟨g, hg⟩ := X.realized.lift X.full.active j
  let Y : Chart P := ⟨_, _, X.G.lift, _, g, hj, X.full.lift, hg⟩
  have hy : Y.Least := fun Z => (cost_lift _).trans_le (h Z)
  obtain ⟨_, _, _, hn'⟩ := lift hc hy
  exact hn' (hm.alternates_lift hb)

private theorem available {X : Chart P} (hc : Closed P) (h : X.Least)
    (hm : X.G.Matched) :
    ∃ v x, (x = b ∨ x = c) ∧ Edge X.H (X.f v) (gen x) (X.f v) := by
  obtain ⟨v, w, hw, hl, ho⟩ := odd_walk (unbalanced hc h hm)
  have hd (x : Letter) (hx : x ∈ w) : x ≠ a := fun he => by
    subst x
    exact Bool.false_ne_true (hl a hx)
  obtain ⟨x, _, he, hx⟩ := directed_word hd
  refine ⟨v, x, ?_, he ▸ X.realized.read hw⟩
  have ht := hx.symm.trans ho
  cases x <;> simp_all [Letter.bit]

private theorem insert_loop {X : Chart P} (hc : Closed P) (h : X.Least)
    (hm : X.G.Matched) : ∃ Y : Chart P, Y.Least ∧ (Y.Loop b ∨ Y.Loop c) := by
  obtain ⟨v, x, hx, he⟩ := available hc h hm
  have hb : x.bit (false, true, true) = true := by rcases hx with rfl | rfl <;> rfl
  obtain ⟨e, hl, hf⟩ := X.full.exchange x hb
  let Y : Chart P := ⟨_, _, X.G.replace e v x, _, X.f, X.bad, hf v, X.realized.replace e v he⟩
  have hpos : (X.G.lab e).live = x.live := by
    cases hy : X.G.lab e <;> cases x <;> simp_all [Letter.bit, Letter.live]
  have hy : Y.Loop x := ⟨e, by simp [Y, Diagram.replace]⟩
  refine ⟨Y, fun Z => (cost_replace hpos v).trans_le (h Z), ?_⟩
  rcases hx with rfl | rfl
  · exact Or.inl hy
  · exact Or.inr hy

private theorem d_loop {X : Chart P} (hc : Closed P) (h : X.Least) :
    ∃ Y : Chart P, Y.Least ∧ Y.Loop d := by
  obtain ⟨A, ha, hm, _⟩ := normalize h
  obtain ⟨B, hb, hbc⟩ := insert_loop hc ha hm
  obtain ⟨C, hc', hl, _⟩ := lift hc hb
  rcases hbc with h' | h'
  · obtain ⟨D, hd, hl', _⟩ := lift hc hc'
    exact ⟨D, hd, hl' c rfl (hl b rfl h')⟩
  · exact ⟨C, hc', hl c rfl h'⟩

end Chart

/-- Suppose a subgroup property passes from both projected stabilizers
to a subgroup containing a flip. If it holds whenever there is a flip and
two directed loops as in `TwoLoops`, then it holds for any subgroup realizing
a full diagram with a finite edge set. -/
theorem of_full (P : Subgroup Γ → Prop)
    (hc : ∀ H, Flips H → (∀ i, P (child H i)) → P H)
    (hp : ∀ H, Flips H → TwoLoops H → P H)
    {V E : Type} [Finite E] {G : Diagram V E} {H : Subgroup Γ} {f : V → Γ}
    (hf : G.Full) (hr : G.Realized H f) : P H := by
  classical
  by_contra hn
  let W : Chart P := ⟨_, _, G, H, f, hn, hf, hr⟩
  have he : ∃ n : ℕ, ∃ X : Chart P, X.G.cost = n := ⟨_, W, rfl⟩
  obtain ⟨X, hx⟩ := Nat.find_spec he
  have hm : X.Least := fun Y => hx.trans_le (Nat.find_min' he ⟨Y, rfl⟩)
  obtain ⟨Y, hy, hd⟩ := Chart.d_loop hc hm
  obtain ⟨Z, hz, hm', hl⟩ := Chart.normalize hy
  obtain ⟨e, he, hd'⟩ := hl d hd
  obtain ⟨v, x, hx, hq⟩ := Chart.available hc hz hm'
  refine Z.bad (hp _ (Z.realized.flips Z.full.active) ⟨Z.f (Z.G.dst e), Z.f v, ?_, ?_⟩)
  · simpa only [he, hd'] using Z.realized e
  · rcases hx with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq

end MathlibExt.GroupTheory.BinaryBranchShift
