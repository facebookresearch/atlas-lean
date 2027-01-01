/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBoundedDefs
public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The labels occurring in a digraph

The vertex count is binary, so the certificate need only record the
endpoints of arcs. Isolated vertices can be drawn at fresh points
and belong to every kernel. On a well-formed arc list, counting
entries with fixed source or target gives the respective degrees.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel
open SimpleGraph SimpleGraph.PlanarGrid

/-- Ordered pairs of vertex labels. -/
abbrev Arc := ℕ × ℕ

/-- Endpoint labels in list order, including repetitions. -/
def labels (l : List Arc) := l.flatMap fun e => [e.1, e.2]

variable {l : List Arc} {i : KernelInstance} {a b : ℕ}

/-- There are two endpoint occurrences per arc. -/
theorem length_labels (l : List Arc) : (labels l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [labels] at ih ⊢; omega

/-- A label occurs precisely when it is an endpoint of some arc. -/
theorem mem_labels : a ∈ labels l ↔ ∃ e ∈ l, a = e.1 ∨ a = e.2 := by
  simp [labels]

/-- The tail of a listed arc occurs among the endpoint labels. -/
theorem tail_mem (h : (a, b) ∈ l) : a ∈ labels l := mem_labels.mpr ⟨_, h, .inl rfl⟩

/-- The head of a listed arc occurs among the endpoint labels. -/
theorem head_mem (h : (a, b) ∈ l) : b ∈ labels l := mem_labels.mpr ⟨_, h, .inr rfl⟩

/-- All endpoint labels of a well-formed kernel instance are in range. -/
theorem label_lt (h : Kernel.WellFormed i) (ha : a ∈ labels i.2) : a < i.1 := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_labels.mp ha
  · exact (h.2 e he).1
  exact (h.2 e he).2.1

/-- Each bit is the NOR of the bits at its outgoing neighbors.
In particular this forces the bit of any unlisted label to be true. -/
def Solves (l : List Arc) (s : ℕ → Bool) : Prop :=
  ∀ x, s x = true ↔ ¬∃ y, (x, y) ∈ l ∧ s y = true

/-- On a well-formed kernel instance, existence of a kernel is equivalent
to solvability of the NOR equations on all natural labels. -/
theorem kernel_iff (h : Kernel.WellFormed i) : KernelFeasible i ↔ ∃ s, Solves i.2 s := by
  classical
  constructor
  · rintro ⟨S, hi, hc⟩
    let s (a : ℕ) := decide (∀ e : a < i.1, (⟨a,e⟩ : Fin i.1) ∈ S)
    have eq (a : ℕ) (e : a < i.1) : s a = true ↔ (⟨a,e⟩ : Fin i.1) ∈ S := by
      simp [s, e]
    refine ⟨s, fun a => ⟨?_, ?_⟩⟩
    · rintro ha ⟨b, he, hb⟩
      exact hi _ ((eq a (h.2 _ he).1).mp ha) _ ((eq b (h.2 _ he).2.1).mp hb) he
    intro hn
    unfold s
    rw [decide_eq_true_eq]
    intro ha
    by_contra e
    obtain ⟨b, hb, he⟩ := hc _ e
    exact hn ⟨b.val, he, (eq _ b.isLt).mpr hb⟩
  rintro ⟨s, hs⟩
  refine ⟨Finset.univ.filter (fun a => s a.val = true), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun a ha b hb he => (hs _).mp ha ⟨_, he, hb⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro a ha
  obtain ⟨b, he, hb⟩ := not_not.mp (mt (hs _).mpr ha)
  exact ⟨⟨b, (h.2 _ he).2.1⟩, hb, he⟩

/-- Number of entries with a given source. -/
def leaving (l : List Arc) (a : ℕ) := (l.filter fun e => e.1 == a).length

/-- Number of entries with a given target. -/
def entering (l : List Arc) (a : ℕ) := (l.filter fun e => e.2 == a).length

/-- For a well-formed arc list, the out-degree equals the source count. -/
theorem out_count (h : Kernel.WellFormed i) (v : Fin i.1) :
    outDegree i v = leaving i.2 v.val := by
  unfold outDegree leaving
  rw [← List.toFinset_card_of_nodup (h.1.filter _)]
  refine Finset.card_bij (fun a _ => (v.val, a.val)) ?_ ?_ ?_
  · intro a ha
    simpa using (Finset.mem_filter.mp ha).2
  · intro x _ y _ e
    exact Fin.ext (Prod.mk.inj e).2
  rintro ⟨x,y⟩ hxy
  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hxy
  obtain ⟨he, rfl⟩ := hxy
  exact ⟨⟨y, (h.2 _ he).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- For a well-formed arc list, the in-degree equals the target count. -/
theorem in_count (h : Kernel.WellFormed i) (v : Fin i.1) :
    inDegree i v = entering i.2 v.val := by
  unfold inDegree entering
  rw [← List.toFinset_card_of_nodup (h.1.filter _)]
  refine Finset.card_bij (fun a _ => (a.val, v.val)) ?_ ?_ ?_
  · intro a ha
    simpa using (Finset.mem_filter.mp ha).2
  · intro x _ y _ e
    exact Fin.ext (Prod.mk.inj e).1
  rintro ⟨x,y⟩ hxy
  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hxy
  obtain ⟨he, rfl⟩ := hxy
  exact ⟨⟨x, (h.2 _ he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- At most two incoming and two outgoing entries, with at most
three in total at the given label. -/
def Caps (l : List Arc) (a : ℕ) : Prop :=
  entering l a + leaving l a ≤ 3 ∧ entering l a ≤ 2 ∧ leaving l a ≤ 2

/-- The degree tests on the finite vertex type of a well-formed instance
are equivalent to the three count bounds at just the endpoint labels. -/
theorem caps_iff (h : Kernel.WellFormed i) :
    (∀ v, inDegree i v + outDegree i v ≤ 3 ∧ inDegree i v ≤ 2 ∧ outDegree i v ≤ 2) ↔
      ∀ x ∈ labels i.2, Caps i.2 x := by
  simp only [out_count h, in_count h]
  constructor
  · exact fun f x hx => f ⟨x, label_lt h hx⟩
  intro f v
  by_cases hv : v.val ∈ labels i.2
  · exact f _ hv
  have e : (i.2.filter fun e => e.2 == v.val) = [] := by
    refine List.filter_eq_nil_iff.mpr fun a ha he => hv (mem_labels.mpr ⟨a, ha, .inr ?_⟩)
    exact (beq_iff_eq.mp he).symm
  have k : (i.2.filter fun e => e.1 == v.val) = [] := by
    refine List.filter_eq_nil_iff.mpr fun a ha he => hv (mem_labels.mpr ⟨a, ha, .inl ?_⟩)
    exact (beq_iff_eq.mp he).symm
  simp [entering, leaving, e, k]

/-- Distinct labels appearing in an arc list. -/
abbrev Active (l : List Arc) := ↥(labels l).toFinset

/-- The underlying undirected graph on the endpoint labels only. -/
def activeGraph (l : List Arc) : SimpleGraph (Active l) :=
  fromRel (fun a b => (a.val, b.val) ∈ l)

/-- The number of active labels is at most twice the number of arcs,
by `List.toFinset_card_le` and `length_labels`. -/
theorem card_active (l : List Arc) : Fintype.card (Active l) ≤ 2 * l.length := by
  unfold Active
  rw [Fintype.card_coe, ← length_labels]
  exact List.toFinset_card_le _

private def atFin (h : Kernel.WellFormed i) (a : Active i.2) : Fin i.1 :=
  ⟨a.val, label_lt h (List.mem_toFinset.mp a.property)⟩

private theorem atFin_inj (h : Kernel.WellFormed i) : Function.Injective (atFin h) :=
  fun _ _ he => Subtype.ext (congrArg Fin.val he)

private theorem edge_iff (h : Kernel.WellFormed i) (a b : Active i.2) :
    (activeGraph i.2).Adj a b ↔ (fromRel (Graph i).Adj).Adj (atFin h a) (atFin h b) := by
  rw [activeGraph, fromRel_adj, fromRel_adj, (atFin_inj h).ne_iff]
  rfl

/-- For a well-formed instance with planar underlying graph, the graph on
just the active labels is also planar by `MetaMathlibExt.FiveColor.planar_of_injective_hom`. -/
theorem active_planar (h : Kernel.WellFormed i)
    (hp : (fromRel (Graph i).Adj).IsPlanar) : (activeGraph i.2).IsPlanar :=
  MetaMathlibExt.FiveColor.planar_of_injective_hom hp
    ⟨atFin h, fun {a b} e => (edge_iff h a b).mp e⟩ (atFin_inj h)

private theorem lift_arc (a b : Fin i.1) (e : (fromRel (Graph i).Adj).Adj a b) :
    a.val ∈ labels i.2 ∧ b.val ∈ labels i.2 := by
  rcases ((fromRel_adj _ _ _).mp e).2 with x | x
  · exact ⟨tail_mem x, head_mem x⟩
  exact ⟨head_mem x, tail_mem x⟩

/-- For a well-formed kernel instance, an injective crossing-free
placement of the active labels with nonnegative first coordinates
extends to a planar drawing on every vertex. Isolated vertices
receive distinct negative first coordinates. -/
theorem extend_planar (h : Kernel.WellFormed i) (p : Active i.2 → Point)
    (hi : Function.Injective p) (hc : Clear p (activeGraph i.2)) (hn : ∀ a, 0 ≤ (p a).1) :
    (fromRel (Graph i).Adj).IsPlanar := by
  let f (a : Fin i.1) : Point := if he : a.val ∈ (labels i.2).toFinset then
    p ⟨a.val, he⟩ else (-((a.val : ℝ)+1), 0)
  have eq (a : Active i.2) : f (atFin h a) = p a := by
    simp [f, atFin, List.mem_toFinset.mp a.property]
  have hf : Function.Injective f := by
    intro a b e
    unfold f at e
    split at e <;> split at e
    · exact Fin.ext (congrArg Subtype.val (hi e))
    · rename_i ha _
      have et := congrArg Prod.fst e
      dsimp at et
      linarith [hn ⟨a.val, ha⟩, Nat.cast_nonneg (α := ℝ) b.val]
    · rename_i _ hb
      have et := congrArg Prod.fst e
      dsimp at et
      linarith [hn ⟨b.val, hb⟩, Nat.cast_nonneg (α := ℝ) a.val]
    · exact Fin.ext (by simpa using congrArg Prod.fst e)
  have lift (a b) (e : (fromRel (Graph i).Adj).Adj a b) :
      ∃ x y, a = atFin h x ∧ b = atFin h y := by
    obtain ⟨i, j⟩ := lift_arc _ _ e
    exact ⟨⟨_, List.mem_toFinset.mpr i⟩, ⟨_, List.mem_toFinset.mpr j⟩, rfl, rfl⟩
  refine .inr ⟨f, hf, fun _ _ e => hf.ne e.ne, ?_⟩
  intro a b c d ab cd ne
  obtain ⟨x,y,rfl,rfl⟩ := lift a b ab
  obtain ⟨z,t,rfl,rfl⟩ := lift c d cd
  simp only [eq]
  exact hc ((edge_iff h _ _).mpr ab) ((edge_iff h _ _).mpr cd)
    (by simpa only [ne_eq, Set.pair_eq_pair_iff, (atFin_inj h).eq_iff] using ne)

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
