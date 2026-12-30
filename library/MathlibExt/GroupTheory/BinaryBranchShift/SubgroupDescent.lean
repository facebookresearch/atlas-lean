/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.ConnectingWords
public import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.BinaryBranchShift.InactiveSheets
import Mathlib.Data.Set.Finite.List

/-!
# Section descent for finitely generated subgroups

In a smallest counterexample, an inactive diagram would have strictly
simpler projections unless they are already finite. Four lifts therefore
give a full diagram, which also rules out a counterexample. For a finite
generating set, take as vertices all words up to a bound for their lengths,
and include every step valid in the coset graph of the subgroup.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Diagram Letter

private def Simpler (n : ℕ) : Prop :=
  ∀ {V E : Type} [Finite E] (G : Diagram V E) (u : V), G.cost < n →
    G.Spans u → Tame (G.loops u)

private theorem next {n : ℕ} (ih : Simpler n)
    {V E : Type} [Finite E] {G : Diagram V E} {u : V} (hc : G.cost = n)
    (hs : G.Spans u) (hb : ¬ Tame (G.loops u)) :
    G.Active ∧ ∃ i, G.lift.Spans (u, i) ∧ ¬ Tame (G.lift.loops (u, i)) := by
  have ha : G.Active := by
    by_contra hn
    exact hb (inactive hs hn fun J hj => ih J u (hj.trans_eq hc))
  have hn : ¬ ∀ i, Tame (child (G.loops u) i) := fun h => hb (.join h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact ⟨ha, i, hs.lift ha i, by rwa [loops_lift]⟩

/-- In a connected diagram with finitely many edge indices, the group of
closed walks at the base is obtained from finite subgroups and the full
group by the two-child rule. -/
theorem Diagram.Spans.tame {V E : Type} [Finite E] {G : Diagram V E} {u : V}
    (hs : G.Spans u) : Tame (G.loops u) := by
  suffices aux : ∀ n, Simpler n from aux _ G u (Nat.lt_succ_self _) hs
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E _ J v hl hv
    by_cases he : J.cost < n
    · exact ih _ _ he hv
    have h₀ : J.cost = n := by omega
    by_contra hn
    obtain ⟨_, _, s₁, b₁⟩ := next ih h₀ hv hn
    have h₁ := (cost_lift _).trans h₀
    obtain ⟨a₁, _, s₂, b₂⟩ := next ih h₁ s₁ b₁
    have h₂ := (cost_lift _).trans h₁
    obtain ⟨a₂, _, s₃, b₃⟩ := next ih h₂ s₂ b₂
    have h₃ := (cost_lift _).trans h₂
    obtain ⟨a₃, _, s₄, b₄⟩ := next ih h₃ s₃ b₃
    obtain ⟨_, hr⟩ := s₄.realized
    exact b₄ (hr.tame (full_four a₁ a₂ a₃ s₃.join))

private abbrev Ball (n : ℕ) := {w : List Letter // w.length ≤ n}

private abbrev Links (H : Subgroup Γ) (n : ℕ) :=
  {e : Ball n × Letter × Ball n // Edge H (eval e.1.val) (gen e.2.1) (eval e.2.2.val)}

private def words (H : Subgroup Γ) (n : ℕ) : Diagram (Ball n) (Links H n) :=
  ⟨fun e => e.val.1, fun e => e.val.2.2, fun e => e.val.2.1⟩

private def base (n : ℕ) : Ball n := ⟨[], Nat.zero_le _⟩

private theorem walk (H : Subgroup Γ) {n : ℕ} (w : List Letter) (h : w.length ≤ n) :
    (words H n).Read (base n) w ⟨w, h⟩ := by
  induction w using List.reverseRecOn with
  | nil => exact Read.nil _
  | append_singleton w x ih =>
    have hw : w.length ≤ n := by simp at h; omega
    let e : Links H n := ⟨(⟨w, hw⟩, x, ⟨w ++ [x], h⟩), by
      change Edge H (eval w) (gen x) (eval (w ++ [x]))
      simpa using edge_right H (eval w) (gen x)⟩
    exact (ih hw).append (.cons (.fwd e) (.nil _))

private theorem represented {H : Subgroup Γ} {n : ℕ} {w : List Letter}
    (hw : w.length ≤ n) (hg : eval w ∈ H) : eval w ∈ (words H n).loops (base n) := by
  let e : Links H n := ⟨(⟨w, hw⟩, idle, base n), by
    change Edge H (eval w) (gen idle) 1
    simpa [Edge] using hg⟩
  exact ⟨w ++ [idle], (walk H w hw).append (.cons (.fwd e) (.nil _)), by simp⟩

/-- Every finitely generated subgroup of the binary group is obtained
from finite subgroups and the whole group by finitely many applications
of the two-child rule. -/
theorem tame_of_fg {H : Subgroup Γ} (h : H.FG) : Tame H := by
  obtain ⟨s, hs, hf⟩ := H.fg_iff.mp h
  choose w hw using spelling
  obtain ⟨n, hn⟩ := (hf.image (fun g => (w g).length)).bddAbove
  let : Finite (Ball n) := List.finite_length_le Letter n
  have he : (words H n).loops (base n) = H := by
    apply le_antisymm
    · have hr : (words H n).Realized H (fun v => eval v.val) := fun e => e.property
      rintro _ ⟨z, hz, rfl⟩
      have ht := hr.read hz
      change Edge H 1 (eval z) 1 at ht
      simpa [Edge] using ht
    · conv_lhs => rw [← hs]
      rw [Subgroup.closure_le]
      intro g hg
      have hm : g ∈ H := hs ▸ (Subgroup.subset_closure hg : g ∈ Subgroup.closure s)
      rw [← hw g] at hm ⊢
      exact represented (hn (Set.mem_image_of_mem _ hg)) hm
  have hsp : (words H n).Spans (base n) := fun v => ⟨_, walk H v.val v.property⟩
  exact he ▸ hsp.tame

end MathlibExt.GroupTheory.BinaryBranchShift
