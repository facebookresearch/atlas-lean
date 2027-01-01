/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Anchors
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Strips
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith

/-!
# Contracting groups of paired vertices

Each point carries the label of its group. Every change of label between
successive pairs costs at least a fixed positive amount. If the budget
cannot pay for as many changes as there are labels, a covering sequence
can visit each group in only one block. A lower bound on each possible
link then recovers a spanning path in the prescribed relation.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open Boundary

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {ι : Type} {adj : ι → ι → Prop} {lab : (V) → ι} {t δ : ℝ}
  {p q : D} {ps : List (D)} {s : List (V)} {m : (V) → V}

/-- A path from `i` that visits every label exactly once and obeys
`adj` at every step. -/
def Spans (adj : ι → ι → Prop) (i : ι) : Prop :=
  ∃ l : List ι, (i :: l).Nodup ∧ (∀ j, j ∈ i :: l) ∧ (i :: l).IsChain adj

private theorem cost_nonneg (p : D) (ps : List (D)) : 0 ≤ cost p ps := by
  induction ps generalizing p with
  | nil => exact le_rfl
  | cons q ps ih => exact add_nonneg (toll_nonneg _ _) (ih _)

private theorem collapse (ht : cost p ps ≤ t)
    (h : ∀ x ∈ p :: ps, ∀ y ∈ p :: ps, lab x.1 ≠ lab y.1 → toll x y ≤ t →
      adj (lab x.1) (lab y.1) ∧ δ ≤ toll x y) :
    ∃ l : List ι, (lab p.1 :: l).IsChain adj ∧ (l.length : ℝ) * δ ≤ cost p ps ∧
      ∀ q ∈ p :: ps, lab q.1 ∈ lab p.1 :: l := by
  induction ps generalizing p with
  | nil => exact ⟨[], List.isChain_singleton _, by simp [cost], by simp⟩
  | cons q ps ih =>
    rw [cost] at ht ⊢
    have h₁ := toll_nonneg p q
    obtain ⟨l, hl, hlen, hm⟩ := ih (p := q) (by linarith) (fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    by_cases he : lab p.1 = lab q.1
    · rw [he]
      refine ⟨l, hl, by linarith, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [he]
      exact hm x hx'
    · obtain ⟨hstep, hd⟩ := h p (by simp) q (by simp) he (by linarith [cost_nonneg q ps])
      refine ⟨lab q.1 :: l, hl.cons_cons hstep, ?_, ?_⟩
      · rw [List.length_cons, Nat.cast_succ]
        linarith
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (hm x hx')

/-- If the first points cover a finite label type and every affordable
step between different labels satisfies `adj` and costs at least `δ > 0`,
a path costing at most `t < card ι * δ` contracts to a spanning path. -/
theorem contract [Fintype ι] (ht : cost p ps ≤ t) (hd : 0 < δ)
    (hgap : t < (Fintype.card ι : ℝ) * δ)
    (hcover : ∀ j, ∃ x ∈ p :: ps, lab x.1 = j)
    (h : ∀ x ∈ p :: ps, ∀ y ∈ p :: ps, lab x.1 ≠ lab y.1 → toll x y ≤ t →
      adj (lab x.1) (lab y.1) ∧ δ ≤ toll x y) : Spans adj (lab p.1) := by
  classical
  obtain ⟨l, hl, hlen, hm⟩ := collapse ht h
  have hall (j : ι) : j ∈ lab p.1 :: l := by
    obtain ⟨x, hx, rfl⟩ := hcover j
    exact hm x hx
  refine ⟨l, ?_, hall, hl⟩
  have hlt := lt_of_mul_lt_mul_right ((hlen.trans ht).trans_lt hgap) hd.le
  have hn : l.length < Fintype.card ι := by exact_mod_cast hlt
  have hc : (lab p.1 :: l).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun j => List.mem_toFinset.mpr (hall j))
  rw [List.nodup_iff_le_length_dedup]
  change (lab p.1 :: l).length ≤ (lab p.1 :: l).toFinset.card
  rw [hc, Finset.card_univ, List.length_cons]
  exact hn

/-- Separation and cost hypotheses on a list of small points. The map
`m` specifies mates, `lab` gives their group, `adj` lists the permitted
changes of group, `δ` is the lower bound per change, and `t` the budget. -/
structure Charges [Fintype ι] (adj : ι → ι → Prop) (lab : (V) → ι) (m : (V) → V)
    (s : List (V)) (δ t : ℝ) : Prop where
  positive : 0 < δ
  budget : t < (Fintype.card ι : ℝ) * δ
  paired : Paired m t s
  shared : ∀ x ∈ s, lab (m x) = lab x
  cover : ∀ j, ∃ x ∈ s, lab x = j
  change : ∀ x ∈ s, ∀ y ∈ s, lab x ≠ lab y → toll (x, m x) (y, m y) ≤ t →
    adj (lab x) (lab y) ∧ δ ≤ toll (x, m x) (y, m y)

variable [Fintype ι]

/-- Suppose the label type is finite and `Charges adj lab m s δ t` holds. If all listed pairs
are mates, their rails enumerate `s`, and their total link cost is at most `t`, the groups
admit a spanning path starting at the first pair's label. -/
theorem Charges.spans (h : Charges adj lab m s δ t) (hp : (rails (p :: ps)).Perm s)
    (hm : ∀ x ∈ p :: ps, Mates m x.1 x.2) (ht : cost p ps ≤ t) : Spans adj (lab p.1) := by
  have hx (q : D) (hq : q ∈ p :: ps) : q.1 ∈ s := by
    apply hp.mem_iff.mp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  apply contract ht h.positive h.budget
  · intro j
    obtain ⟨x, hx', rfl⟩ := h.cover j
    rcases List.mem_append.mp (hp.mem_iff.mpr hx') with h' | h'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h'
      exact ⟨q, hq, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h')
      exact ⟨q, hq, by rw [← (hm _ hq).1, h.shared _ (hx _ hq)]⟩
  intro x hx' y hy hn
  have he := h.change _ (hx x hx') _ (hx y hy) hn
  rwa [(hm x hx').1, (hm y hy).1] at he

open MinimumAreaPolygonalization (MinimumAreaPolygonalizationInstance point WellFormed)
open QuadraticProgramming (ratVal)
open Anchors (B)

/-- A well-formed anchored instance with the indicated doubled area
threshold, diagonal inequalities, and size bounds. The list `s` excludes
both distant vertices and both endpoints of the vertical base. -/
structure Frame (i : MinimumAreaPolygonalizationInstance) (g : Anchors) (s : List (V))
    (t : ℝ) : Prop where
  valid : WellFormed i
  vertices : (List.ofFn (point i)).Perm (g.P :: g.Q :: g.A :: B :: s)
  inside : ∀ x ∈ s, g.Inside x
  room : g.Room s.length t
  target : 2 * (ratVal i.2 : ℝ) = g.target t

variable {i : MinimumAreaPolygonalizationInstance} {g : Anchors}

/-- For an anchored instance with a finite label type, the stated charge bounds, general
position of the small points, a paired vertical base, and a positive
even number of ordinary points, feasibility forces a spanning path
through the groups starting at the upper base point's group. -/
theorem Frame.sound (f : Frame i g s t) (h : Charges adj lab m (B :: g.A :: s) δ t)
    (hg : General (B :: g.A :: s)) (hm : Mates m g.A B)
    (hn : s ≠ []) (he : s.length % 2 = 0) (hy : MaximumAreaPolygonalizationFeasible i) :
    Spans adj (lab g.A) := by
  obtain ⟨r, hr, hc, ht⟩ :=
    (g.feasible_iff f.valid f.vertices f.inside f.room f.target).mp hy
  have hp := (hr.cons g.A).cons B
  have hd := f.vertices.nodup (List.nodup_ofFn.mpr (Anchors.point_inj f.valid))
  have hd' := (List.Perm.swap B g.A s).nodup (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
  have hside (x : V) (hx : x ∈ r) : turn B g.A x < 0 := by
    have hh := f.inside x (hr.mem_iff.mp hx)
    have h₀ : 0 < x.1 := by linarith [hh.2.2.1, hh.2.2.2, g.pos]
    simp [turn_eq, term, Anchors.B, Anchors.A, mul_pos g.pos h₀]
  have hne : r ≠ [] := by intro h₀; subst r; simp at hr; contradiction
  obtain ⟨ps, hps, hpair, hcost⟩ :=
    ordered_pairs hne (by rwa [hr.length_eq]) (hp.symm.nodup hd') (hg.subset hp.subset)
      hc hside hm (h.paired.subset hp.subset) ht
  apply h.spans (p := (g.A, B)) (ps := ps) _ _ hcost
  · rw [rails_cons, ← hps]
    exact ((List.perm_middle.trans (List.Perm.cons B (by simpa using hr))).cons g.A).trans
      (List.Perm.swap B g.A s)
  · intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hm
    exact hpair _ hmem'

/-- Conversely, an ordered collection of pairs whose rails enumerate
the ordinary points gives a feasible anchored polygon whenever it
satisfies the strip conditions from the vertical base and the total
link cost is within budget. -/
theorem Frame.complete (f : Frame i g s t) (hp : (rails ps).Perm s)
    (h : Strips (g.A, B) ps) (ht : cost (g.A, B) ps ≤ t) :
    MaximumAreaPolygonalizationFeasible i := by
  apply (g.feasible_iff f.valid f.vertices f.inside f.room f.target).mpr
  refine ⟨_, hp, (g.close (fun x hx => f.inside x (hp.mem_iff.mp hx))).mpr h.clear, ?_⟩
  rw [h.area]
  exact neg_le_neg ht

/-- For an anchored frame with charges on a finite label type, suppose the base endpoints
are mates, the small points are in general position, and the ordinary point count is positive
and even. Suppose a spanning path from the upper base label implies there exists a strip chain
from the base whose rails enumerate the ordinary points and whose cost is at most `t`. Then
the instance is feasible exactly when there is such a spanning path. -/
theorem Frame.iff_spans (f : Frame i g s t) (h : Charges adj lab m (B :: g.A :: s) δ t)
    (hg : General (B :: g.A :: s)) (hm : Mates m g.A B)
    (hn : s ≠ []) (he : s.length % 2 = 0)
    (build : Spans adj (lab g.A) → ∃ ps, (rails ps).Perm s ∧ Strips (g.A, B) ps ∧
      cost (g.A, B) ps ≤ t) :
    MaximumAreaPolygonalizationFeasible i ↔ Spans adj (lab g.A) := by
  refine ⟨f.sound h hg hm hn he, fun hpath => ?_⟩
  obtain ⟨_, hp, hs, ht⟩ := build hpath
  exact f.complete hp hs ht

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
