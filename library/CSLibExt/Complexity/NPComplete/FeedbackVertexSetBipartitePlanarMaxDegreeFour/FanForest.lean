/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# A forest from a vertex cover

Remove all ports and the center in a covered disk, and all joints in each other disk.
The surviving spokes form a subdivided star, or the surviving arm links form a path.
Rank these trees from the center or the first arm. All other middle vertices are leaves
or isolated vertices, so give them a larger rank. A maximum on a cycle is impossible.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

open SimpleGraph Finset Sum

variable {V E : Type} {w : Wiring V E}

/-- Each port can serve at most one distinct source edge, at either end. -/
@[expose] public def Exclusive (w : Wiring V E) : Prop :=
  ∀ (p : V × Fin 3) (e f : E), (p = (w e).1 ∨ p = (w e).2) →
    (p = (w f).1 ∨ p = (w f).2) → e = f

/-- The sites and middle vertices give a two-coloring for any wiring. -/
public theorem bipartite (w : Wiring V E) : (graph w).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  rintro (s | m) (t | n) h
  · exact False.elim h
  · exact zero_ne_one
  · exact one_ne_zero
  · exact False.elim h

private def incident (i : Fin 11) : Finset (Fin 16) :=
  univ.filter (fun k => i = (internal k).1 ∨ i = (internal k).2)

private theorem incident_bound : ∀ i, (incident i).card + (if i.val ≥ 8 then 2 else 0) ≤ 4 := by
  decide +kernel

section Degree

variable [Fintype V] [Fintype E]

open Classical in
private theorem site_degree (hw : Exclusive w) (v : V) (i : Fin 11) :
    (graph w).degree (inl (v, i)) ≤ 4 := by
  let A : Finset (Vertex V E) := (incident i).image fun k => inr (inl (v, k))
  let B := univ.filter fun e : E =>
    (v, i) = (ends w (inr (e, false))).1 ∨ (v, i) = (ends w (inr (e, false))).2
  have member (e : E) (he : e ∈ B) : 8 ≤ i.val ∧
      ((v, ⟨i.val - 8, by omega⟩) = (w e).1 ∨ (v, ⟨i.val - 8, by omega⟩) = (w e).2) := by
    rcases (mem_filter.mp he).2 with he | he <;>
      simp [ends, Prod.ext_iff, port, Fin.ext_iff] at he ⊢ <;> grind
  have hb : B.card * 2 ≤ if i.val ≥ 8 then 2 else 0 := by
    split
    · have h1 : B.card ≤ 1 := card_le_one.mpr (fun e he f hf =>
        hw _ e f (member e he).2 (member f hf).2)
      omega
    · have h0 : B = ∅ := eq_empty_of_forall_notMem fun e he => by
        have := (member e he).1
        omega
      simp [h0]
  let T : Finset (Vertex V E) := (B ×ˢ (univ : Finset Bool)).image fun x => inr (inr x)
  have sub : (graph w).neighborFinset (inl (v, i)) ⊆ A ∪ T := by
    intro x hx
    rw [mem_neighborFinset] at hx
    rcases x with s | (⟨z, k⟩ | ⟨e, b⟩)
    · exact False.elim hx
    · have he : v = z ∧ (i = (internal k).1 ∨ i = (internal k).2) := by
        change (v, i) = (z, (internal k).1) ∨ (v, i) = (z, (internal k).2) at hx
        simp only [Prod.mk.injEq] at hx
        tauto
      rw [← he.1]
      exact mem_union_left _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, he.2⟩, rfl⟩)
    · have he : e ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨(e, b), mem_product.mpr ⟨he, mem_univ _⟩, rfl⟩)
  have ha : A.card ≤ (incident i).card := card_image_le
  have ht : T.card ≤ B.card * 2 := card_image_le.trans (by simp)
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add ha (ht.trans hb)).trans (incident_bound i)))

open Classical in
/-- If each port serves at most one edge, the degree of every vertex is at most four. -/
public theorem degree_le (hw : Exclusive w) (x : Vertex V E) : (graph w).degree x ≤ 4 := by
  rcases x with ⟨v, i⟩ | m
  · exact site_degree hw v i
  · have sub : (graph w).neighborFinset (inr m) ⊆
        {inl (ends w m).1, inl (ends w m).2} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      cases x with
      | inl s => simpa using (show s = (ends w m).1 ∨ s = (ends w m).2 from hx)
      | inr n => exact False.elim hx
    rw [← card_neighborFinset_eq_degree]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

end Degree

private def cut (b : Bool) (i : Fin 11) : Bool :=
  if b then i == 0 || 8 ≤ i.val else 5 ≤ i.val && i.val < 8

private def height (b : Bool) (i : Fin 11) : ℕ :=
  if b then if i.val ≤ 4 then 4 * (i.val - 1) else 4 * (i.val - 5) + 2
  else if i.val = 0 then 0 else 2

private def level (b : Bool) (k : Fin 16) : ℕ :=
  if b then if 4 ≤ k.val ∧ k.val < 10 then 2 * (k.val - 4) + 1 else 30
  else if k.val < 4 then 1 else 30

private theorem down_site : ∀ (b : Bool) (i : Fin 11), cut b i = false →
    ∀ k ∈ incident i, level b k ≤ height b i →
    ∀ l ∈ incident i, level b l ≤ height b i → k = l := by
  decide +kernel

private theorem down_middle : ∀ (b : Bool) (k : Fin 16),
    cut b (internal k).1 = false → cut b (internal k).2 = false →
    height b (internal k).1 ≤ level b k → height b (internal k).2 ≤ level b k → False := by
  decide +kernel

section Forest

variable [DecidableEq V] (C : Finset V)

private def rank : Vertex V E → ℕ
  | inl (v, i) => height (decide (v ∈ C)) i
  | inr (inl (v, k)) => level (decide (v ∈ C)) k
  | inr (inr _) => 30

private def removed : Vertex V E → Bool
  | inl (v, i) => cut (decide (v ∈ C)) i
  | inr _ => false

private theorem down_left (s : Site V) (hs : removed C (E := E) (inl s) = false)
    (m n : Middle V E) (hm : (graph w).Adj (inl s) (inr m))
    (hn : (graph w).Adj (inl s) (inr n)) (hr : rank C (inr m) ≤ rank (E := E) C (inl s))
    (ht : rank C (inr n) ≤ rank (E := E) C (inl s)) : m = n := by
  obtain ⟨v, i⟩ := s
  have hlt : height (decide (v ∈ C)) i < 30 := by
    have : ∀ b j, height b j < 30 := by decide
    exact this _ _
  have loc (z : Middle V E) (hz : (graph w).Adj (inl (v, i)) (inr z))
      (hl : rank C (inr z) ≤ height (decide (v ∈ C)) i) :
      ∃ k ∈ incident i, z = inl (v, k) := by
    rcases z with ⟨u, k⟩ | e
    · change (v, i) = (u, (internal k).1) ∨ (v, i) = (u, (internal k).2) at hz
      simp only [Prod.mk.injEq] at hz
      refine ⟨k, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> grind
    · exact (hlt.not_ge hl).elim
  obtain ⟨k, hk, rfl⟩ := loc m hm hr
  obtain ⟨l, hl, rfl⟩ := loc n hn ht
  rw [down_site (decide (v ∈ C)) i hs k hk hr l hl ht]

private theorem down_right (hc : ∀ e, (w e).1.1 ∈ C ∨ (w e).2.1 ∈ C)
    (m : Middle V E) (s t : Site V) (hs : removed C (E := E) (inl s) = false)
    (ht : removed C (E := E) (inl t) = false)
    (hm : (graph w).Adj (inr m) (inl s)) (hn : (graph w).Adj (inr m) (inl t))
    (hr : rank (E := E) C (inl s) ≤ rank C (inr m))
    (hu : rank (E := E) C (inl t) ≤ rank C (inr m)) : s = t := by
  let ok (x : Site V) := removed (E := E) C (inl x) = false ∧
    rank (E := E) C (inl x) ≤ rank C (inr m)
  have h : ok (ends w m).1 → ok (ends w m).2 → False := by
    intro ha hb
    rcases m with ⟨v, k⟩ | ⟨e, b⟩
    · exact down_middle (decide (v ∈ C)) k ha.1 hb.1 ha.2 hb.2
    · rcases hc e with h | h
      · have he := ha.1
        simp [ends, removed, cut, h, port] at he
      · have he := hb.1
        simp [ends, removed, cut, h, port] at he
  change s = (ends w m).1 ∨ s = (ends w m).2 at hm
  change t = (ends w m).1 ∨ t = (ends w m).2 at hn
  have h1 : ok s := ⟨hs, hr⟩
  have h2 : ok t := ⟨ht, hu⟩
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
  · rfl
  · exact (h h1 h2).elim
  · exact (h h2 h1).elim
  · rfl

private theorem forest (hc : ∀ e, (w e).1.1 ∈ C ∨ (w e).2.1 ∈ C) :
    ((graph w).induce {x | removed C x = false}).IsAcyclic := by
  classical
  let S := {x : Vertex V E | removed C x = false}
  let G := (graph w).induce S
  let r (x : S) := rank C x.val
  have unique (x y z : S) (hy : G.Adj x y) (hz : G.Adj x z)
      (hr : r y ≤ r x) (ht : r z ≤ r x) : y = z := by
    rcases x with ⟨s | m, hx⟩ <;> rcases y with ⟨a | b, ha⟩ <;> rcases z with ⟨u | v, hu⟩
    all_goals try first | exact False.elim hy | exact False.elim hz
    · exact Subtype.ext (congrArg inr (down_left C s hx b v hy hz hr ht))
    · exact Subtype.ext (congrArg inl (down_right C hc m a u ha hu hy hz hr ht))
  change G.IsAcyclic
  intro a p hp
  obtain ⟨x, hx, hmax⟩ := p.support.toFinset.exists_max_image r
    ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  have hmem := List.mem_toFinset.mp hx
  let q := p.rotate x hmem
  have hq : q.IsCycle := hp.rotate hmem
  have high (i : ℕ) : r (q.getVert i) ≤ r x := hmax _
    (List.mem_toFinset.mpr ((p.mem_support_rotate_iff x hmem).mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate (unique x _ _ (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm (high 1) (high (q.length - 1)))

variable [DecidableEq E] [Fintype V] [Fintype E]

omit [DecidableEq E] in
private theorem cost : #{x : Vertex V E | removed C x} = 3 * Fintype.card V + C.card := by
  have hd (v : V) : (∑ i : Fin 11, if cut (decide (v ∈ C)) i then 1 else 0 : ℕ) =
      3 + if v ∈ C then 1 else 0 := by
    rw [← card_filter]
    by_cases hv : v ∈ C <;> simp only [hv, decide_true, decide_false, ↓reduceIte] <;> decide
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ v : V, ∑ i : Fin 11, if cut (decide (v ∈ C)) i then 1 else 0) +
    (∑ _ : Middle V E, (0 : ℕ)) = _
  simp only [sum_const_zero, add_zero, hd]
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole, Nat.cast_id]
  simp [Nat.mul_comm]

/-- For a vertex cover `C`, the subdivided graph has a feedback set of cardinality
`3 * Fintype.card V + C.card`. -/
public theorem feedback_of_cover (hc : ∀ e, (w e).1.1 ∈ C ∨ (w e).2.1 ∈ C) :
    ∃ D : Finset (Vertex V E), D.card = 3 * Fintype.card V + C.card ∧
      ((graph w).induce (↑Dᶜ : Set (Vertex V E))).IsAcyclic := by
  let D := univ.filter fun x : Vertex V E => removed C x = true
  refine ⟨D, cost (E := E) C, ?_⟩
  have he : (↑Dᶜ : Set (Vertex V E)) = {x | removed C x = false} := by
    ext
    simp [D]
  rw [he]
  exact forest C hc

end Forest

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
