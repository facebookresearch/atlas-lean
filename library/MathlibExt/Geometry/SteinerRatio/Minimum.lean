/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Networks
import Mathlib.Tactic.Linarith

/-!
# A minimum among rooted networks

A rooted binary branch has one incoming link and either a terminal tip or a
junction with two outgoing branches. Coincident endpoints are allowed. Starting
from any terminal, grow such a branch and prune it back to the required leaves.

For a fixed partition of the leaves, optimize the two smaller branches first.
Their optimal lengths are Lipschitz in the attachment point. The remaining
junction ranges over a compact ball, since the incoming link alone bounds its
distance. Finally minimize over the finitely many partitions.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- A branch specified by a single tip or by a junction and two subbranches. -/
inductive Branch where
  | tip (x : Plane)
  | fork (x : Plane) (left right : Branch)

namespace Branch

/-- First vertex reached on the branch. -/
def head : Branch → Plane
  | .tip x | .fork x _ _ => x

/-- Positions of all tips, with repetitions forgotten. -/
noncomputable def leaves : Branch → Finset Plane
  | .tip x => {x}
  | .fork _ a b => a.leaves ∪ b.leaves

/-- No repeated tips. Junction positions are unrestricted. -/
def Clean : Branch → Prop
  | .tip _ => True
  | .fork _ a b => a.Clean ∧ b.Clean ∧ Disjoint a.leaves b.leaves

/-- Links of a branch, including the incoming link from the specified point. -/
def links : Branch → Plane → Links
  | .tip x, p => [(p, x)]
  | .fork x a b, p => (p, x) :: (a.links x ++ b.links x)

/-- Length including the incoming link. -/
noncomputable def cost (a : Branch) (p : Plane) := linkCost (a.links p)

/-- A single tip at `x` attached at `p` costs the distance from `p` to `x`. -/
@[simp] theorem cost_tip (x p : Plane) : (tip x).cost p = ‖p - x‖ := by
  simp [cost, links]

/-- A fork at `x` attached at `p` costs the distance from `p` to `x` plus the costs of
both subbranches attached at `x`. -/
@[simp] theorem cost_fork (x p : Plane) (a b : Branch) :
    (fork x a b).cost p = ‖p - x‖ + (a.cost x + b.cost x) := by
  simp [cost, links]

/-- The cost of a branch is nonnegative at every attachment point. -/
theorem cost_nonneg (a : Branch) (p : Plane) : 0 ≤ a.cost p := linkCost_nonneg _

/-- Every branch has at least one tip. -/
theorem leaves_nonempty (a : Branch) : a.leaves.Nonempty := by
  induction a with
  | tip x => exact ⟨x, by simp [leaves]⟩
  | fork x a b ih _ => exact ih.mono (Finset.subset_union_left (s₁ := a.leaves) (s₂ := b.leaves))

private theorem cost_triangle (a : Branch) (p q : Plane) : a.cost p ≤ ‖p - q‖ + a.cost q := by
  cases a with
  | tip x => simpa using norm_sub_le_norm_sub_add_norm_sub p q x
  | fork x b c =>
    rw [cost_fork, cost_fork, ← add_assoc ‖p - q‖]
    exact add_le_add_left (norm_sub_le_norm_sub_add_norm_sub p q x) _

/-- A predicate stable across every link of a branch takes the same truth value at each
tip as at the attachment point. -/
theorem connected {P : Plane → Prop} (a : Branch) (p : Plane) (h : Stable (a.links p) P) :
    ∀ x ∈ a.leaves, P x ↔ P p := by
  induction a generalizing p with
  | tip x =>
    intro y hy
    simp only [leaves, Finset.mem_singleton] at hy
    subst y
    exact (h _ List.mem_cons_self).symm
  | fork x a b ha hb =>
    simp only [links, stable_cons, stable_append] at h
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (ha x h.2.1 y hy).trans h.1.symm
    · exact (hb x h.2.2 y hy).trans h.1.symm

/-- A predicate stable across every link of a branch takes the same truth value at the
first endpoint of each link as at the attachment point. -/
theorem endpoints_connected {P : Plane → Prop} (a : Branch) (p : Plane)
    (h : Stable (a.links p) P) : ∀ e ∈ a.links p, P e.1 ↔ P p := by
  induction a generalizing p with
  | tip x => simp [links]
  | fork x a b ha hb =>
    simp only [links, stable_cons, stable_append] at h
    intro e he
    simp only [links, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact Iff.rfl
    · exact (ha x h.2.1 e he).trans h.1.symm
    · exact (hb x h.2.2 e he).trans h.1.symm

private theorem add_tip (a : Branch) (p y : Plane) {x : Plane} (h : x ∈ a.leaves) :
    ∃ b : Branch, b.leaves = insert y a.leaves ∧ b.cost p = a.cost p + ‖x - y‖ := by
  induction a generalizing p with
  | tip z =>
    simp only [leaves, Finset.mem_singleton] at h
    subst z
    exact ⟨fork x (tip x) (tip y), by ext; simp [leaves, or_comm], by simp⟩
  | fork z a b ha hb =>
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨c, hc, he⟩ := ha z h
      exact ⟨fork z c b, by simp [leaves, hc], by simp [he]; ring⟩
    · obtain ⟨c, hc, he⟩ := hb z h
      exact ⟨fork z a c, by simp [leaves, hc], by simp [he]; ring⟩

private theorem trim (a : Branch) (p : Plane) (s : Finset Plane)
    (hs : s.Nonempty) (ha : s ⊆ a.leaves) :
    ∃ b : Branch, b.Clean ∧ b.leaves = s ∧ b.cost p ≤ a.cost p := by
  induction a generalizing s p with
  | tip x =>
    refine ⟨tip x, trivial, Finset.Subset.antisymm ?_ ha, le_rfl⟩
    obtain ⟨y, hy⟩ := hs
    have e := ha hy
    simp [leaves] at e
    simpa [leaves, e] using hy
  | fork x a b ia ib =>
    rw [cost_fork]
    by_cases h₁ : s ⊆ a.leaves
    · obtain ⟨c, h, e, f⟩ := ia x s hs h₁
      exact ⟨c, h, e, by linarith [c.cost_triangle p x, b.cost_nonneg x]⟩
    by_cases h₂ : s ⊆ b.leaves
    · obtain ⟨c, h, e, f⟩ := ib x s hs h₂
      exact ⟨c, h, e, by linarith [c.cost_triangle p x, a.cost_nonneg x]⟩
    let u := s ∩ a.leaves
    have hu : u.Nonempty := by
      obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.mpr h₂
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨h, (Finset.mem_union.mp (ha h)).resolve_right hn⟩⟩
    have hv : (s \ u).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h => h₁ (h.trans Finset.inter_subset_right)
    have hsub : s \ u ⊆ b.leaves := by
      intro y hy
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hy
      exact (Finset.mem_union.mp (ha h)).resolve_left fun h' => hn (Finset.mem_inter.mpr ⟨h, h'⟩)
    obtain ⟨c, hc, ec, fc⟩ := ia x u hu Finset.inter_subset_right
    obtain ⟨d, hd, ed, fd⟩ := ib x _ hv hsub
    refine ⟨fork x c d, ⟨hc, hd, ?_⟩, ?_, ?_⟩
    · rw [ec, ed]
      exact Finset.disjoint_sdiff
    · rw [leaves, ec, ed]
      exact Finset.union_sdiff_of_subset Finset.inter_subset_left
    · rw [cost_fork]
      exact add_le_add_right (add_le_add fc fd) _

/-- A link network spanning V, rooted at a terminal p, can be pruned to a branch
whose tips are precisely a prescribed nonempty subset of V, with no repeated
tips and no increase in cost. -/
theorem of_spans {V s : Finset Plane} {es : Links} {p : Plane} (h : Spans es V)
    (hp : p ∈ V) (hs : s.Nonempty) (hv : s ⊆ V) :
    ∃ b : Branch, b.Clean ∧ b.leaves = s ∧ b.cost p ≤ linkCost es := by
  let C := fun u t => ∃ a : Branch, a.leaves = u ∧ a.cost p = t
  have base : C {p} 0 := ⟨tip p, rfl, by simp⟩
  have step : ∀ u t x y, x ∈ u → y ∉ u → C u t → C (insert y u) (t + ‖x - y‖) := by
    rintro _ _ x y hx _ ⟨a, rfl, rfl⟩
    exact add_tip a p y hx
  obtain ⟨_, _, hv', ⟨a, rfl, rfl⟩, hle⟩ := h.grow hp C base step
  obtain ⟨b, hb, he, hc⟩ := trim a p s hs (hv.trans hv')
  exact ⟨b, hb, he, hc.trans hle⟩

/-- The branch has exactly the prescribed tips, no repeated tips, and least cost
among such branches attached at p. -/
def Best (s : Finset Plane) (p : Plane) (a : Branch) : Prop :=
  a.Clean ∧ a.leaves = s ∧ ∀ b : Branch, b.Clean → b.leaves = s → a.cost p ≤ b.cost p

private theorem best_continuous {s : Finset Plane} {f : Plane → Branch}
    (hf : ∀ x, Best s x (f x)) : Continuous fun x => (f x).cost x := by
  suffices LipschitzWith 1 (fun x => (f x).cost x) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_le]
  have upper (u v : Plane) : (f u).cost u ≤ ‖u - v‖ + (f v).cost v :=
    ((hf u).2.2 _ (hf v).1 (hf v).2.1).trans ((f v).cost_triangle u v)
  have h := upper y x
  rw [norm_sub_rev] at h
  constructor <;> linarith [upper x y]

private theorem minimize_split {s t : Finset Plane} (p : Plane) (hd : Disjoint s t)
    (hs : ∀ x, ∃ a, Best s x a) (ht : ∀ x, ∃ b, Best t x b) :
    ∃ c : Branch, c.Clean ∧ c.leaves = s ∪ t ∧
      ∀ x a b, a.Clean → b.Clean → a.leaves = s → b.leaves = t →
        c.cost p ≤ (fork x a b).cost p := by
  choose f hf using hs
  choose g hg using ht
  let v := fun x => ‖p - x‖ + ((f x).cost x + (g x).cost x)
  have hc : Continuous v := (continuous_const.sub continuous_id).norm.add
    ((best_continuous hf).add (best_continuous hg))
  have hn : 0 ≤ v p := add_nonneg (norm_nonneg _)
    (add_nonneg ((f p).cost_nonneg p) ((g p).cost_nonneg p))
  have hp := Metric.mem_closedBall_self (x := p) hn
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall p (v p)).exists_isMinOn ⟨p, hp⟩ hc.continuousOn
  have low (y : Plane) : v x ≤ v y := by
    by_cases hy : y ∈ Metric.closedBall p (v p)
    · exact hx hy
    · refine (hx hp).trans ?_
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
      exact (le_of_not_ge hy).trans
        (le_add_of_nonneg_right (add_nonneg ((f y).cost_nonneg _) ((g y).cost_nonneg _)))
  refine ⟨fork x (f x) (g x), ⟨(hf x).1, (hg x).1, ?_⟩, ?_, ?_⟩
  · rwa [(hf x).2.1, (hg x).2.1]
  · rw [leaves, (hf x).2.1, (hg x).2.1]
  · intro y a b ha hb ea eb
    rw [cost_fork, cost_fork]
    exact (low y).trans (add_le_add_right (add_le_add
      ((hf y).2.2 _ ha ea) ((hg y).2.2 _ hb eb)) _)

private theorem split_parts {a b : Branch} {s : Finset Plane} (hd : Disjoint a.leaves b.leaves)
    (he : a.leaves ∪ b.leaves = s) : a.leaves ⊂ s ∧ b.leaves = s \ a.leaves := by
  subst s
  obtain ⟨x, hx⟩ := b.leaves_nonempty
  refine ⟨(Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨x, Finset.mem_union_right _ hx, Finset.disjoint_left.mp hd.symm hx⟩, ?_⟩
  rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]

/-- For any nonempty finite set of tips and any attachment point, there exists
a least-cost branch with exactly those tips and no repetitions. -/
theorem exists_best (s : Finset Plane) (hs : s.Nonempty) (p : Plane) :
    ∃ a, Best s p a := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases hcard : s.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨tip x, trivial, rfl, ?_⟩
      rintro (_ | ⟨y, a, b⟩) h e
      · simp only [leaves, Finset.singleton_inj] at e
        subst x
        exact le_rfl
      · have hsub := (split_parts h.2.2 e).1
        have := Finset.card_lt_card hsub
        simp only [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at this
        exact (a.leaves_nonempty.ne_empty this).elim
    let parts := s.powerset.filter fun t => t.Nonempty ∧ t ⊂ s
    have ne : parts.Nonempty := by
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp
        (show 1 < s.card by have := Finset.card_pos.mpr hs; omega)
      have hsub := Finset.singleton_subset_iff.mpr hx
      exact ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
        Finset.singleton_nonempty _, (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨y, hy, by simpa using hne.symm⟩⟩⟩
    have minimize (t : parts) : ∃ c : Branch, c.Clean ∧ c.leaves = s ∧
        ∀ x a b, a.Clean → b.Clean → a.leaves = t.val → b.leaves = s \ t.val →
          c.cost p ≤ (fork x a b).cost p := by
      obtain ⟨ht, hsub⟩ := (Finset.mem_filter.mp t.property).2
      have h₁ := ih t.val hsub ht
      have h₂ := ih _ (Finset.sdiff_ssubset hsub.1 ht) (Finset.sdiff_nonempty.mpr hsub.2)
      simpa only [Finset.union_sdiff_of_subset hsub.1] using
        minimize_split p Finset.disjoint_sdiff h₁ h₂
    choose f hf hg hk using minimize
    have : Nonempty parts := ne.to_subtype
    obtain ⟨t, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun t => (f t).cost p)
      Finset.univ_nonempty
    refine ⟨f t, hf t, hg t, ?_⟩
    intro d h e
    cases d with
    | tip x => exact (hcard (by rw [← e, leaves, Finset.card_singleton])).elim
    | fork x a b =>
      obtain ⟨hsub, he⟩ := split_parts h.2.2 e
      let u : parts := ⟨a.leaves, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub.1,
        a.leaves_nonempty, hsub⟩⟩
      exact (hmin u (Finset.mem_univ _)).trans (hk u x a b h.1 h.2.1 rfl he)

end Branch

end MathlibExt.Geometry.SteinerRatio
