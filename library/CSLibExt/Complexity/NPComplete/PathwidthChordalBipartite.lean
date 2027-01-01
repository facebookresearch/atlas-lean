/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to pathwidth on chordal bipartite graphs

`satDec_polyManyOneRed_pathwidthChordalBipartite` reduces SAT to CLIQUE and then builds a
chordal bipartite graph in polynomial time. In a path decomposition of the required width,
two anchor bicliques force the complete bipartite core into a common bag. The size bound on
nearby bags limits how many core vertices the attachments on each side can meet. The omitted
vertices identify a clique. Conversely, a clique determines a partition of the attachments
and hence a path decomposition of the required width.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

open Finset SimpleGraph

private abbrev Vertex (C J : Type) (w h : ℕ) := C ⊕ (J × (Fin w ⊕ Fin h))

private def side {C J : Type} {w h : ℕ} (s : C → Bool) (o : J → Bool) : Vertex C J w h → Bool
  | .inl a => s a
  | .inr (j, .inl _) => o j
  | .inr (j, .inr _) => !o j

private def attached {C J : Type} {w h : ℕ} (s : C → Bool) (o : J → Bool) (N : J → Finset C) :
    SimpleGraph (Vertex C J w h) where
  Adj a b := side s o a ≠ side s o b ∧
    match a, b with
    | .inl _, .inl _ => True
    | .inl c, .inr p | .inr p, .inl c => c ∈ N p.1
    | .inr p, .inr q => p.1 = q.1
  symm := ⟨by rintro (a | a) (b | b) <;> simp [eq_comm]⟩
  loopless := ⟨fun _ ha => ha.1 rfl⟩

private lemma attached_bipartite {C J : Type} {w h : ℕ} (s : C → Bool)
    (o : J → Bool) (N : J → Finset C) : (attached (w := w) (h := h) s o N).IsBipartite := by
  refine ⟨Coloring.mk (fun v => if side s o v then 1 else 0) ?_⟩
  intro a b hab he
  apply hab.1
  cases ha : side s o a <;> cases hb : side s o b <;> simp_all

private def firstShore {C J : Type} {w h : ℕ} [DecidableEq J] (j : J) (A : Finset C) :
    Finset (Vertex C J w h) :=
  A.disjSum (({j} : Finset J) ×ˢ ((univ : Finset (Fin w)).disjSum ∅))

private def secondShore {C J : Type} {w h : ℕ} (j : J) :
    Fin h ↪ Vertex C J w h where
  toFun v := .inr (j, .inr v)
  inj' := by intro a b hh; simpa using hh

private lemma bag_intervals {V : Type} {G : SimpleGraph V} {r : ℕ} {X : Fin r → Finset V}
    (hx : G.IsPathDecomposition X) :
    ∃ l u : V → Fin r, ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v := by
  classical
  let times (v : V) := univ.filter (fun t => v ∈ X t)
  have ne (v : V) : (times v).Nonempty := by
    obtain ⟨t, ht⟩ := hx.1 v
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  refine ⟨fun v => (times v).min' (ne v), fun v => (times v).max' (ne v), fun v t => ?_⟩
  constructor
  · intro ht
    have hm : t ∈ times v := mem_filter.mpr ⟨mem_univ _, ht⟩
    exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩
  · rintro ⟨hl, hu⟩
    have hm : (times v).min' (ne v) ∈ times v := min'_mem _ _
    have hM : (times v).max' (ne v) ∈ times v := max'_mem _ _
    exact hx.2.2 v _ _ _ hl hu (mem_filter.mp hm).2 (mem_filter.mp hM).2

private lemma common_bag {V : Type} {r : ℕ} {X : Fin r → Finset V}
    {l u : V → Fin r} (hi : ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v)
    {A : Finset V} (hne : A.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ A, l a ≤ u b) :
    ∃ t, A ⊆ X t := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image A l hne
  exact ⟨l a, fun b hb => (hi b _).mpr ⟨hmax b hb, h a ha b hb⟩⟩

private lemma forced_intersection {V : Type} {G : SimpleGraph V} {r h B : ℕ}
    {X : Fin r → Finset V} (hx : G.IsPathDecomposition X) (hb : ∀ t, (X t).card ≤ B)
    (hh : B < h) {l u : V → Fin r} (hi : ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v)
    (e : Fin h ↪ V) {a b : V} (ha : ∀ v, G.Adj a (e v)) (hc : ∀ v, G.Adj b (e v)) :
    l a ≤ u b := by
  classical
  -- If the two intervals are disjoint in this order, every common neighbor spans the gap.
  by_contra! hlt
  have sub : univ.map e ⊆ X (l a) := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_map.mp hv
    obtain ⟨p, hb, hp⟩ := hx.2.1 b (e i) (hc i)
    obtain ⟨q, ha, hq⟩ := hx.2.1 a (e i) (ha i)
    exact (hi _ _).mpr
      ⟨((hi _ _).mp hp).1.trans (((hi _ _).mp hb).2.trans hlt.le),
        ((hi _ _).mp ha).1.trans ((hi _ _).mp hq).2⟩
  exact hh.not_ge (by simpa using (card_le_card sub).trans (hb (l a)))

section Attachments

variable {C J : Type}
variable {w h B : ℕ} (s : C → Bool) (o : J → Bool) (N : J → Finset C)

private lemma edge_overlap {r : ℕ} {X : Fin r → Finset (Vertex C J w h)}
    (hx : (attached s o N).IsPathDecomposition X) {l u : Vertex C J w h → Fin r}
    (hi : ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v) {a b}
    (ha : (attached s o N).Adj a b) : l a ≤ u b := by
  obtain ⟨t, ht, ht'⟩ := hx.2.1 a b ha
  exact ((hi _ _).mp ht).1.trans ((hi _ _).mp ht').2

private lemma core_overlap {r : ℕ} {X : Fin r → Finset (Vertex C J w h)}
    (hx : (attached s o N).IsPathDecomposition X) (bound : ∀ t, (X t).card ≤ B)
    (hh : B < h) {l u : Vertex C J w h → Fin r}
    (hi : ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v)
    (anchor : ∀ b : Bool, ∃ j, o j = b ∧ ∀ c, s c = b → c ∈ N j)
    (a b : C) : l (.inl a) ≤ u (.inl b) := by
  by_cases he : s a = s b
  · obtain ⟨j, hj, hN⟩ := anchor (s b)
    apply forced_intersection hx bound hh hi (secondShore j)
    · intro i
      change s a ≠ !o j ∧ a ∈ N j
      refine ⟨?_, hN a he⟩
      rw [he, hj]
      cases s b <;> decide
    · intro i
      change s b ≠ !o j ∧ b ∈ N j
      refine ⟨?_, hN b rfl⟩
      rw [hj]
      cases s b <;> decide
  · exact edge_overlap s o N hx hi (a := .inl a) (b := .inl b) ⟨he, trivial⟩

private lemma attachment_time [DecidableEq J] {r : ℕ}
    {X : Fin r → Finset (Vertex C J w h)}
    (hx : (attached s o N).IsPathDecomposition X) (bound : ∀ t, (X t).card ≤ B)
    (hh : B < h) (hw : 0 < w) {l u : Vertex C J w h → Fin r}
    (hi : ∀ v t, v ∈ X t ↔ l v ≤ t ∧ t ≤ u v)
    (core : ∀ a b : C, l (.inl a) ≤ u (.inl b)) (j : J) :
    ∃ t, firstShore j (N j) ⊆ X t := by
  have nonempty : (firstShore (w := w) (h := h) j (N j)).Nonempty :=
    ⟨.inr (j, .inl ⟨0, hw⟩), by simp [firstShore]⟩
  have center_adj (a : C) (hm : a ∈ N j) (hs : s a = o j) (i : Fin h) :
      (attached (w := w) s o N).Adj (.inl a) (secondShore j i) := by
    refine ⟨?_, hm⟩
    change s a ≠ !o j
    rw [hs]
    cases o j <;> decide
  have private_adj (a : Fin w) (i : Fin h) :
      (attached s o N).Adj (Sum.inr (j, Sum.inl a)) (secondShore j i) := by
    refine ⟨?_, rfl⟩
    change o j ≠ !o j
    cases o j <;> decide
  apply common_bag hi nonempty
  rintro (a | ⟨k, a | a⟩) ha (b | ⟨i, b | b⟩) hb <;>
    simp only [firstShore, inl_mem_disjSum, inr_mem_disjSum, mem_product, mem_singleton,
      mem_univ, notMem_empty, and_true, and_false] at ha hb
  · exact core a b
  · subst i
    by_cases he : s a = o j
    · exact forced_intersection hx bound hh hi (secondShore j) (center_adj a ha he)
        (private_adj b)
    · exact edge_overlap s o N hx hi ⟨he, ha⟩
  · subst k
    by_cases he : s b = o j
    · exact forced_intersection hx bound hh hi (secondShore j) (private_adj a)
        (center_adj b hb he)
    · exact edge_overlap s o N hx hi ⟨Ne.symm he, hb⟩
  · subst k i
    exact forced_intersection hx bound hh hi (secondShore j) (private_adj a) (private_adj b)

private def covered [DecidableEq C] (S : Finset J) : Finset C := S.biUnion N

private lemma side_budget [DecidableEq C] [DecidableEq J] {r D : ℕ}
    {X : Fin r → Finset (Vertex C J w h)} (hx : (attached s o N).IsPathDecomposition X)
    (bound : ∀ t, (X t).card ≤ w + D) {center : Fin r}
    (hc : ∀ c, Sum.inl c ∈ X center) (time : J → Fin r)
    (ht : ∀ j, firstShore j (N j) ⊆ X (time j))
    (S : Finset J) (left : Bool)
    (hside : ∀ j ∈ S, if left then time j ≤ center else center ≤ time j) :
    (covered N S).card ≤ D := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [covered]
  have closest : ∃ j ∈ S, ∀ i ∈ S,
      if left then time i ≤ time j else time j ≤ time i := by
    cases left
    · simpa using exists_min_image S time hn
    · simpa using exists_max_image S time hn
  obtain ⟨j, hj, hnear⟩ := closest
  -- At the attachment nearest the center, all earlier core neighbors are still present.
  have hsub : firstShore (w := w) (h := h) j (covered N S) ⊆ X (time j) := by
    rintro (c | p) hp
    · obtain ⟨i, hi, hm⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hp)
      have he := ht i (inl_mem_disjSum.mpr hm)
      have hs := hside j hj
      have hn := hnear i hi
      cases left
      · exact hx.2.2 _ _ _ _ hs hn (hc c) he
      · exact hx.2.2 _ _ _ _ hn hs he (hc c)
    · exact ht j (by simpa only [firstShore, inr_mem_disjSum] using hp)
  have hcard := (card_le_card hsub).trans (bound (time j))
  simp [firstShore] at hcard
  omega

private lemma groups_of_bags [Finite C] [Fintype J] [DecidableEq C] [DecidableEq J] [Nonempty C]
    {r D : ℕ} {X : Fin r → Finset (Vertex C J w h)}
    (hx : (attached s o N).IsPathDecomposition X) (bound : ∀ t, (X t).card ≤ w + D)
    (hh : w + D < h) (hw : 0 < w)
    (anchor : ∀ b : Bool, ∃ j, o j = b ∧ ∀ c, s c = b → c ∈ N j) :
    ∃ S : Finset J, (covered N S).card ≤ D ∧ (covered N Sᶜ).card ≤ D := by
  classical
  obtain ⟨l, u, hi⟩ := bag_intervals hx
  have core := core_overlap s o N hx bound hh hi anchor
  let instCoreFintype := Fintype.ofFinite C
  let centerVertices : Finset (Vertex C J w h) := univ.disjSum ∅
  obtain ⟨center, hc⟩ := common_bag hi
    (A := centerVertices) ⟨.inl (Classical.arbitrary C), by simp [centerVertices]⟩ (by
      rintro (a | a) ha (b | b) hb <;> simp [centerVertices] at ha hb
      exact core a b)
  choose time ht using attachment_time s o N hx bound hh hw hi core
  let S : Finset J := univ.filter fun j => time j ≤ center
  have hc' (c : C) : Sum.inl c ∈ X center := hc (by simp [centerVertices])
  refine ⟨S, side_budget s o N hx bound hc' time ht S true ?_,
    side_budget s o N hx bound hc' time ht Sᶜ false ?_⟩
  · simp [S]
  · intro j hj
    exact (lt_of_not_ge (by simpa [S] using hj)).le

private lemma bags_of_groups [Fintype C] [Fintype J] [DecidableEq C] [DecidableEq J]
    {D : ℕ} (hc : Fintype.card C ≤ w + D + 1) (hh : 0 < h)
    (S : Finset J) (hL : (covered N S).card ≤ D) (hR : (covered N Sᶜ).card ≤ D) :
    (attached (w := w) (h := h) s o N).HasPathwidthAtMost (w + D) := by
  -- Give each attachment a block of h bags. Its small shore stays throughout the block,
  -- while the vertices of its large shore occur one at a time.
  let m := Fintype.card J
  let index := Fintype.equivFin J
  let slot (j : J) : ℕ := if j ∈ S then (index j).val else m + 1 + (index j).val
  have left_slot (j : J) (hj : j ∈ S) : slot j < m := by
    simp [slot, hj, m]
  have right_slot (j : J) (hj : j ∉ S) : m < slot j := by
    simp only [slot, ite_eq_right hj]
    omega
  have slot_lt (j : J) : slot j < 2 * m + 1 := by
    have hn : (index j).val < m := (index j).isLt
    unfold slot
    split <;> omega
  have slot_inj : Function.Injective slot := by
    intro i j hij
    have hl (k : J) : k ∈ S ↔ slot k < m :=
      ⟨left_slot k, fun hk => by
        by_contra he
        exact (right_slot k he).not_gt hk⟩
    have same := (hl i).trans (hij ▸ (hl j).symm)
    apply index.injective
    apply Fin.ext
    by_cases hi : i ∈ S
    · simpa [slot, hi, same.mp hi] using hij
    · have hj : j ∉ S := mt same.mpr hi
      simpa [slot, hi, hj] using hij
  let r := (2 * m + 1) * h
  let tcenter : Fin r := ⟨m * h, Nat.mul_lt_mul_of_pos_right (by omega) hh⟩
  let point (j : J) (k : Fin h) : Fin r := ⟨slot j * h + k.val, by
    have ht := Nat.mul_le_mul_right h (slot_lt j)
    rw [Nat.succ_mul] at ht
    exact (Nat.add_lt_add_left k.isLt _).trans_le ht⟩
  let block (t : Fin r) := t.val / h
  let pos (t : Fin r) : Fin h := ⟨t.val % h, Nat.mod_lt _ hh⟩
  have bp (j : J) (k : Fin h) : block (point j k) = slot j := by
    change (slot j * h + k.val) / h = slot j
    rw [Nat.add_comm, Nat.mul_comm (slot j), Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt k.isLt, zero_add]
  have pp (j : J) (k : Fin h) : pos (point j k) = k := by
    apply Fin.ext
    simp [pos, point, Nat.mul_comm (slot j), Nat.mod_eq_of_lt k.isLt]
  have bc : block tcenter = m := by
    change m * h / h = m
    exact Nat.mul_div_cancel _ hh
  have mono : Monotone block := fun _ _ hle => Nat.div_le_div_right hle
  let base (i : ℕ) := if i < m then covered N S else if m < i then covered N Sᶜ else univ
  let active (i : ℕ) : Finset J := univ.filter fun j => slot j = i
  let X (t : Fin r) : Finset (Vertex C J w h) :=
    (base (block t)).disjSum
      (active (block t) ×ˢ ((univ : Finset (Fin w)).disjSum {pos t}))
  have center_mem (c : C) : Sum.inl c ∈ X tcenter := by simp [X, bc, base]
  have point_mem (j : J) (k : Fin h) (c : C) (hc : c ∈ N j) :
      Sum.inl c ∈ X (point j k) := by
    have cover (T : Finset J) (hj : j ∈ T) : c ∈ covered N T := mem_biUnion.mpr ⟨j, hj, hc⟩
    by_cases hj : j ∈ S
    · simpa [X, bp, base, left_slot j hj] using cover S hj
    · rw [show Sum.inl c ∈ X (point j k) ↔ c ∈ base (slot j) by simp [X, bp]]
      simpa [base, right_slot j hj, (right_slot j hj).not_gt] using cover Sᶜ (by simpa)
  have small_mem (j : J) (k : Fin h) (a : Fin w) : Sum.inr (j, Sum.inl a) ∈ X (point j k) := by
    simp [X, bp, active]
  have big_mem (j : J) (k : Fin h) : Sum.inr (j, Sum.inr k) ∈ X (point j k) := by
    simp [X, bp, pp, active]
  let zero : Fin h := ⟨0, hh⟩
  refine ⟨r, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (c | ⟨j, a | a⟩)
    · exact ⟨tcenter, center_mem c⟩
    · exact ⟨point j zero, small_mem j zero a⟩
    · exact ⟨point j a, big_mem j a⟩
  · rintro (a | ⟨i, a | a⟩) (b | ⟨j, b | b⟩) hadj
    · exact ⟨tcenter, center_mem a, center_mem b⟩
    · exact ⟨point j zero, point_mem j zero a hadj.2, small_mem j zero b⟩
    · exact ⟨point j b, point_mem j b a hadj.2, big_mem j b⟩
    · exact ⟨point i zero, small_mem i zero a, point_mem i zero b hadj.2⟩
    · have e : i = j := hadj.2
      subst j
      exact (hadj.1 rfl).elim
    · have e : i = j := hadj.2
      subst j
      exact ⟨point i b, small_mem i b a, big_mem i b⟩
    · exact ⟨point i a, big_mem i a, point_mem i a b hadj.2⟩
    · have e : i = j := hadj.2
      subst j
      exact ⟨point i a, big_mem i a, small_mem i a b⟩
    · have e : i = j := hadj.2
      subst j
      exact (hadj.1 rfl).elim
  · rintro (c | ⟨d, v | v⟩) i j k hij hjk hi hk
    · simp only [X, inl_mem_disjSum] at hi hk ⊢
      by_cases hleft : block j < m
      · simpa [base, hleft] using (show c ∈ covered N S from by
          simpa [base, (mono hij).trans_lt hleft] using hi)
      · by_cases hright : m < block j
        · have hk' := hright.trans_le (mono hjk)
          simpa [base, hleft, hright] using (show c ∈ covered N Sᶜ from by
            simpa [base, hk'.not_gt, hk'] using hk)
        · simp [base, hleft, hright]
    · simp only [X, inr_mem_disjSum, mem_product, inl_mem_disjSum, active, mem_filter,
        mem_univ, true_and, and_true] at hi hk ⊢
      exact (hi.trans_le (mono hij)).antisymm ((mono hjk).trans_eq hk.symm)
    · simp only [X, inr_mem_disjSum, mem_product, inr_mem_disjSum, active, mem_filter,
        mem_univ, true_and, mem_singleton] at hi hk ⊢
      have same : i = k := by
        apply Fin.ext
        have e₁ := Nat.mod_add_div i.val h
        have e₂ := Nat.mod_add_div k.val h
        have eq := congrArg Fin.val (hi.2.symm.trans hk.2)
        change i.val % h = k.val % h at eq
        have eq' := hi.1.symm.trans hk.1
        change i.val / h = k.val / h at eq'
        rw [eq, eq'] at e₁
        exact e₁.symm.trans e₂
      have e : i = j := hij.antisymm (same ▸ hjk)
      simpa [← e] using hi
  · intro t
    have hact : (active (block t)).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      have h₁ : slot i = block t := (mem_filter.mp hi).2
      have h₂ : slot j = block t := (mem_filter.mp hj).2
      exact slot_inj (h₁.trans h₂.symm)
    have hcard : (X t).card ≤ (base (block t)).card + (w + 1) := by
      simpa [X] using Nat.add_le_add_left (Nat.mul_le_mul_right (w + 1) hact) (base (block t)).card
    rcases lt_trichotomy (block t) m with hl | he | hr
    · have hb : (base (block t)).card ≤ D := by simpa [base, hl] using hL
      omega
    · have hempty : active (block t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hslot : slot j = m := (mem_filter.mp hj).2.trans he
        by_cases hmem : j ∈ S
        · exact (left_slot j hmem).ne hslot
        · exact (right_slot j hmem).ne hslot.symm
      simp only [X, hempty, empty_product, card_disjSum, card_empty, add_zero]
      simpa [base, he] using hc
    · have hb : (base (block t)).card ≤ D := by simpa [base, hr.not_gt, hr] using hR
      omega

-- Comparable neighborhoods of the two neighbors of a cycle vertex force a chord.
private lemma no_long_cycle {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 6 ≤ k)
    (f : cycleGraph k ↪g G)
    (hw : ∃ v, (∀ i, f i = v → ∀ a b, G.Adj v (f a) → G.Adj v (f b) →
      (∀ t, G.Adj (f a) (f t) → G.Adj (f b) (f t)) ∨
      (∀ t, G.Adj (f b) (f t) → G.Adj (f a) (f t))) ∧ ∃ i, f i = v) :
    False := by
  have instCycleNeZero : NeZero k := ⟨by omega⟩
  have step (i : Fin k) : G.Adj (f i) (f (i + 1)) := by
    apply f.map_rel_iff.mpr
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [cycleGraph_adj]
    exact Or.inr (by simp)
  have add₁ (i : Fin k) : i + 1 + 1 = i + 2 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k)]
  have add₂ (i : Fin k) : i + 2 + 1 = i + 3 := by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 3 < k)]
  have chord (i : Fin k) : ¬ G.Adj (f i) (f (i + 3)) := by
    intro hadj
    have hadj' := f.map_rel_iff.mp hadj
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [cycleGraph_adj, add_sub_cancel_left] at hadj'
    rcases hadj' with h | h
    · have he : (3 : Fin (d + 3)) + 1 = 0 := by
        apply add_left_cancel (a := i)
        simpa only [add_comm, add_left_comm, add_assoc, add_zero] using
          (sub_eq_iff_eq_add.mp h).symm
      have hv := congrArg Fin.val he
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < d + 3),
        Nat.mod_eq_of_lt (by omega : 3 < d + 3),
        Nat.mod_eq_of_lt (by omega : 4 < d + 3)] at hv
    · have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < d + 3),
        Nat.mod_eq_of_lt (by omega : 3 < d + 3)] at hv
  obtain ⟨v, hv, i, rfl⟩ := hw
  let t : Fin k := i - 2
  have ht : t + 2 = i := sub_add_cancel _ _
  have h₁ := step (t + 1)
  have h₂ := step (t + 2)
  rw [add₁, ht] at h₁
  rw [add₂, ht] at h₂
  rcases hv i rfl (t + 1) (t + 3) h₁.symm h₂ with h | h
  · exact chord t (h t (step t).symm).symm
  · apply chord (t + 1)
    have hstep := step (t + 3)
    have e : t + 1 + 3 = t + 3 + 1 := by
      rw [add_assoc, add_assoc, add_comm (1 : Fin k)]
    rw [e]
    exact h _ hstep

private lemma bool_eq_of_ne {a b c : Bool} (h₁ : a ≠ c) (h₂ : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_not_ne {a b : Bool} : (!a) ≠ b ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma attached_chordal {k : ℕ} (hk : 6 ≤ k)
    (regular : J → Prop)
    (anchor : ∀ j, ¬ regular j → ∀ c, c ∈ N j ↔ s c = o j)
    (uniform : ∀ j, regular j → ∀ a ∈ N j, ∀ b ∈ N j, s a = s b →
      ∀ i, a ∈ N i ↔ b ∈ N i) :
    ¬(cycleGraph k).IsIndContained (attached (w := w) (h := h) s o N) := by
  let G := attached (w := w) (h := h) s o N
  rintro ⟨f⟩
  have sameCore {a b : C} (hs : s a = s b) (hn : ∀ i, a ∈ N i ↔ b ∈ N i)
      (v : Vertex C J w h) : G.Adj (.inl a) v ↔ G.Adj (.inl b) v := by
    rcases v with c | ⟨i, c | c⟩ <;> simp [G, attached, side, hs, hn]
  have bigIntoCore {j : J} {b : C} {a : Fin h} (hb : b ∈ N j)
      (hs : s b ≠ o j) (v : Vertex C J w h) :
      G.Adj (.inr (j, .inr a)) v → G.Adj (.inl b) v := by
    rcases v with c | ⟨i, c | c⟩
    · change ((!o j) ≠ s c ∧ c ∈ N j) → s b ≠ s c ∧ True
      exact fun ht => ⟨(bool_not_ne.mp ht.1) ▸ hs, trivial⟩
    · change ((!o j) ≠ o i ∧ j = i) → s b ≠ o i ∧ b ∈ N i
      rintro ⟨-, rfl⟩
      exact ⟨hs, hb⟩
    · change ((!o j) ≠ (!o i) ∧ j = i) → _
      rintro ⟨hne, rfl⟩
      exact (hne rfl).elim
  by_cases hs : ∃ i j a, f i = Sum.inr (j, Sum.inl a)
  · obtain ⟨i, j, a, hi⟩ := hs
    apply no_long_cycle G hk f
    refine ⟨_, ?_, i, hi⟩
    intro _ _ x y hx hy
    have neighbor (v : Vertex C J w h) (hv : G.Adj (.inr (j, .inl a)) v) :
        (∃ b : C, v = .inl b ∧ b ∈ N j ∧ s b ≠ o j) ∨
          ∃ b : Fin h, v = .inr (j, .inr b) := by
      rcases v with b | ⟨i, b | b⟩
      · exact .inl ⟨b, rfl, hv.2, Ne.symm hv.1⟩
      · have he : j = i := hv.2
        subst i
        exact (hv.1 rfl).elim
      · have he : j = i := hv.2
        subst i
        exact .inr ⟨b, rfl⟩
    rcases neighbor _ hx with ⟨b, hb, hm, hd⟩ | ⟨b, hb⟩ <;>
      rcases neighbor _ hy with ⟨c, hc, hn, he⟩ | ⟨c, hc⟩
    · left
      rw [hb, hc]
      have hreg : regular j := by
        by_contra h
        exact hd ((anchor _ h _).mp hm)
      have heq : s b = s c := bool_eq_of_ne hd he
      exact fun t => (sameCore heq (uniform j hreg b hm c hn heq) _).mp
    · right
      rw [hb, hc]
      exact fun t => bigIntoCore hm hd _
    · left
      rw [hb, hc]
      exact fun t => bigIntoCore hn he _
    · left
      rw [hb, hc]
      intro t ht
      rcases hft : f t with v | ⟨v, l | l⟩ <;> rw [hft] at ht <;> exact ht
  by_cases hb : ∃ i j a, regular j ∧ f i = Sum.inr (j, Sum.inr a)
  · obtain ⟨i, j, a, hreg, hi⟩ := hb
    apply no_long_cycle G hk f
    refine ⟨_, ?_, i, hi⟩
    intro _ _ x y hx hy
    have neighbor (t : Fin k) (ht : G.Adj (.inr (j, .inr a)) (f t)) :
        ∃ b : C, f t = .inl b ∧ b ∈ N j ∧ s b = o j := by
      rcases hf : f t with b | ⟨p, b | b⟩
      · rw [hf] at ht
        exact ⟨b, rfl, ht.2, (bool_not_ne.mp ht.1).symm⟩
      · exact (hs ⟨t, p, b, hf⟩).elim
      · rw [hf] at ht
        have he : j = p := ht.2
        subst p
        exact (ht.1 rfl).elim
    obtain ⟨b, hx', hbm, hbs⟩ := neighbor x hx
    obtain ⟨c, hy', hcm, hcs⟩ := neighbor y hy
    have he := hbs.trans hcs.symm
    left
    rw [hx', hy']
    exact fun t => (sameCore he (uniform j hreg b hbm c hcm he) _).mp
  have all_center_twins {b c : C} (he : s b = s c) (t : Fin k) :
      G.Adj (.inl b) (f t) ↔ G.Adj (.inl c) (f t) := by
    rcases hf : f t with a | ⟨j, a | a⟩
    · simp [G, attached, side, he]
    · exact (hs ⟨t, j, a, hf⟩).elim
    · have hreg : ¬ regular j := fun h => hb ⟨t, j, a, h, hf⟩
      simp [G, attached, side, he, anchor j hreg]
  by_cases hbig : ∃ i j a, f i = Sum.inr (j, Sum.inr a)
  · obtain ⟨i, j, a, hi⟩ := hbig
    apply no_long_cycle G hk f
    refine ⟨_, ?_, i, hi⟩
    intro _ _ x y hx hy
    have hh : ¬ regular j := fun h => hb ⟨i, j, a, h, hi⟩
    have center (t : Fin k) (ht : G.Adj (.inr (j, .inr a)) (f t)) :
        ∃ c : C, f t = .inl c ∧ s c = o j := by
      rcases hft : f t with c | ⟨p, c | c⟩
      · rw [hft] at ht
        exact ⟨c, rfl, (anchor _ hh _).mp ht.2⟩
      · exact (hs ⟨t, p, c, hft⟩).elim
      · rw [hft] at ht
        have he : j = p := ht.2
        subst p
        exact (ht.1 rfl).elim
    obtain ⟨b, hx', hbs⟩ := center x hx
    obtain ⟨c, hy', hcs⟩ := center y hy
    left
    rw [hx', hy']
    exact fun t => (all_center_twins (hbs.trans hcs.symm) t).mp
  have all_core (i : Fin k) : ∃ a : C, f i = .inl a := by
    rcases hf : f i with a | ⟨j, a | a⟩
    · exact ⟨a, rfl⟩
    · exact (hs ⟨i, j, a, hf⟩).elim
    · exact (hbig ⟨i, j, a, hf⟩).elim
  have instCycleNeZero : NeZero k := ⟨by omega⟩
  obtain ⟨a, ha⟩ := all_core 0
  apply no_long_cycle G hk f
  refine ⟨_, ?_, 0, ha⟩
  intro _ _ x y hx hy
  obtain ⟨b, hxb⟩ := all_core x
  obtain ⟨c, hyc⟩ := all_core y
  rw [hxb] at hx
  rw [hyc] at hy
  have he : s b = s c := by
    have hx' : s a ≠ s b := hx.1
    have hy' : s a ≠ s c := hy.1
    exact bool_eq_of_ne hx'.symm hy'.symm
  left
  rw [hxb, hyc]
  exact fun t => (all_center_twins he t).mp

end Attachments

section Clique

variable {n k : ℕ}

-- A left key represents a vertex and a right key an ordered pair. The multiplicities make
-- n - k left keys and k² right keys occupy the same number of places in the core.
private abbrev Left (n k : ℕ) := Fin n × Fin (2 * (k * k))
private abbrev Right (n k : ℕ) := (Fin n × Fin n) × Fin (2 * (n - k))
private abbrev Core (n k : ℕ) := Left n k ⊕ Right n k
private abbrev Item (n : ℕ) := Bool ⊕ (Fin n × (Fin n × Fin n))

private def shore : Core n k → Bool
  | .inl _ => false
  | .inr _ => true

private def orientation : Item n → Bool
  | .inl b => b
  | .inr _ => false

private def conflicts (ok : Fin n × Fin n → Bool) (a : Fin n) (p : Fin n × Fin n) : Bool :=
  (a == p.1) || (a == p.2) || !ok p

private def needsTest (ok : Fin n × Fin n → Bool) (j : Item n) (c : Core n k) : Bool :=
  match j, c with
  | .inl b, c => shore c == b
  | .inr (a, p), .inl x => conflicts ok a p && (x.1 == a)
  | .inr (a, p), .inr x => conflicts ok a p && (x.1 == p)

private def needs (ok : Fin n × Fin n → Bool) (j : Item n) : Finset (Core n k) :=
  univ.filter fun c => needsTest ok j c = true

@[simp] private lemma mem_needs (ok : Fin n × Fin n → Bool) (j : Item n) (c : Core n k) :
    c ∈ needs ok j ↔
      match j, c with
      | .inl b, c => shore c = b
      | .inr (a, p), .inl x => conflicts ok a p = true ∧ x.1 = a
      | .inr (a, p), .inr x => conflicts ok a p = true ∧ x.1 = p := by
  rw [needs, mem_filter, and_iff_right (mem_univ _)]
  rcases j with b | ⟨a, p⟩ <;> cases c <;> simp [needsTest]

private def quota (n k : ℕ) := 2 * ((n - k) * (k * k))
private def coreSize (n k : ℕ) := n * (2 * (k * k)) + (n * n) * (2 * (n - k))
private def free (n k : ℕ) := coreSize n k - quota n k
private def small (n k : ℕ) := coreSize n k + 1
private def large (n k : ℕ) := small n k + free n k + 2

private lemma core_card : Fintype.card (Core n k) = coreSize n k := by
  simp [coreSize]

private lemma quota_lt (hk : 0 < k) (hn : k < n) : 1 < quota n k := by
  have h : 0 < (n - k) * (k * k) := Nat.mul_pos (by omega) (Nat.mul_pos hk hk)
  unfold quota
  omega

private lemma quota_le : quota n k ≤ coreSize n k := by
  have h := Nat.mul_le_mul_right (2 * (k * k)) (Nat.sub_le n k)
  unfold quota coreSize
  nlinarith only [h, Nat.zero_le ((n * n) * (2 * (n - k)))]

private lemma anchored (ok : Fin n × Fin n → Bool) (b : Bool) :
    ∃ j : Item n, orientation j = b ∧ ∀ c : Core n k, shore c = b → c ∈ needs ok j :=
  ⟨.inl b, rfl, fun c hc => by simpa using hc⟩

private lemma member_iff_same_key
    (ok : Fin n × Fin n → Bool) (j : Item n) {a b : Core n k}
    (h : (∃ x y : Left n k, a = .inl x ∧ b = .inl y ∧ x.1 = y.1) ∨
      (∃ x y : Right n k, a = .inr x ∧ b = .inr y ∧ x.1 = y.1)) :
    a ∈ needs ok j ↔ b ∈ needs ok j := by
  rcases h with ⟨x, y, rfl, rfl, he⟩ | ⟨x, y, rfl, rfl, he⟩ <;>
    rcases j with b | ⟨a, p⟩ <;> simp [shore, he]

private lemma constructed_chordal (ok : Fin n × Fin n → Bool) {d : ℕ} (hd : 6 ≤ d) :
    ¬ (cycleGraph d).IsIndContained
      (attached (w := small n k) (h := large n k) shore orientation (needs (k := k) ok)) := by
  apply attached_chordal _ _ _ hd (fun j => ∃ p, j = Sum.inr p)
  · intro j hj c
    cases j with
    | inl b => simp [orientation]
    | inr p => exact (hj ⟨p, rfl⟩).elim
  · rintro _ ⟨⟨i, p⟩, rfl⟩ (a | a) ha (b | b) hb hcolor j <;>
      simp only [mem_needs] at ha hb
    · exact member_iff_same_key ok j (.inl ⟨a, b, rfl, rfl, ha.2.trans hb.2.symm⟩)
    · cases hcolor
    · cases hcolor
    · exact member_iff_same_key ok j (.inr ⟨a, b, rfl, rfl, ha.2.trans hb.2.symm⟩)

private lemma image_capacity {α : Type} [DecidableEq α] {m f : ℕ}
    (hf : 0 < f) (T : Finset (α × Fin (2 * f)))
    (ht : m * (2 * f) ≤ T.card + 1) : m ≤ (T.image Prod.fst).card := by
  have sub : T ⊆ T.image Prod.fst ×ˢ univ := by
    intro a ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
  have bound := card_le_card sub
  simp only [card_product, card_univ, Fintype.card_fin] at bound
  by_contra! h
  have h' := Nat.mul_le_mul_right (2 * f) h
  nlinarith

private lemma split_implies_clique (ok : Fin n × Fin n → Bool) (hk : 0 < k) (hn : k < n)
    (S : Finset (Item n)) (hL : (covered (needs (k := k) ok) S).card ≤ free n k + 1)
    (hR : (covered (needs (k := k) ok) Sᶜ).card ≤ free n k + 1) :
    ∃ T : Finset (Fin n), T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, ok (a, b) = true := by
  let N : Item n → Finset (Core n k) := needs ok
  have hquota : 1 < quota n k := quota_lt hk hn
  have hc : quota n k ≤ coreSize n k := quota_le
  have hsep (A : Finset (Item n)) (hA : (covered N A).card ≤ free n k + 1)
      (hl : Sum.inl false ∈ A) (hr : Sum.inl true ∈ A) : False := by
    have hfull : covered N A = univ := by
      apply eq_univ_of_forall
      rintro (c | c)
      · exact mem_biUnion.mpr ⟨.inl false, hl, by simp [N, shore]⟩
      · exact mem_biUnion.mpr ⟨.inl true, hr, by simp [N, shore]⟩
    rw [hfull, card_univ, core_card] at hA
    unfold free at hA
    omega
  have orient : ∃ A : Finset (Item n), Sum.inl false ∈ A ∧ Sum.inl true ∈ Aᶜ ∧
      (covered N A).card ≤ free n k + 1 ∧ (covered N Aᶜ).card ≤ free n k + 1 := by
    by_cases hm : Sum.inl false ∈ S
    · exact ⟨S, hm, mem_compl.mpr fun hh => hsep S hL hm hh, hL, hR⟩
    · refine ⟨Sᶜ, mem_compl.mpr hm, ?_, hR, by simpa using hL⟩
      exact mem_compl.mpr fun hh => hsep _ hR (mem_compl.mpr hm) hh
  obtain ⟨A, aL, aR, bL, bR⟩ := orient
  -- A conflict between missing keys would need an attachment on neither side.
  let M : Finset (Left n k) := univ.filter fun x => Sum.inl x ∉ covered N Aᶜ
  let P : Finset (Right n k) := univ.filter fun x => Sum.inr x ∉ covered N A
  have missingL : (covered N Aᶜ)ᶜ = M.disjSum ∅ := by
    ext (c | c)
    · simp [M]
    · have hm : Sum.inr c ∈ covered N Aᶜ :=
        mem_biUnion.mpr ⟨.inl true, aR, by simp [N, shore]⟩
      simp [hm]
  have missingR : (covered N A)ᶜ = (∅ : Finset (Left n k)).disjSum P := by
    ext (c | c)
    · have hm : Sum.inl c ∈ covered N A :=
        mem_biUnion.mpr ⟨.inl false, aL, by simp [N, shore]⟩
      simp [hm]
    · simp [P]
  have hm := card_compl_add_card (covered N Aᶜ)
  have hp := card_compl_add_card (covered N A)
  rw [missingL, card_disjSum, card_empty, add_zero, core_card] at hm
  rw [missingR, card_disjSum, card_empty, zero_add, core_card] at hp
  have cL : (n - k) * (2 * (k * k)) ≤ M.card + 1 := by
    have hb : quota n k ≤ M.card + 1 := by unfold free at bR; omega
    simpa only [quota, Nat.mul_left_comm (n - k) 2] using hb
  have cR : (k * k) * (2 * (n - k)) ≤ P.card + 1 := by
    have hb : quota n k ≤ P.card + 1 := by unfold free at bL; omega
    simpa only [quota, Nat.mul_comm (n - k) (k * k), Nat.mul_left_comm (k * k) 2] using hb
  let T : Finset (Fin n) := (M.image Prod.fst)ᶜ
  let Q : Finset (Fin n × Fin n) := P.image Prod.fst
  have hM := image_capacity (Nat.mul_pos hk hk) M cL
  have hQ : k * k ≤ Q.card := image_capacity (by omega) P cR
  have hT : T.card ≤ k := by
    have h := card_compl_add_card (M.image Prod.fst)
    simp only [Fintype.card_fin] at h
    change T.card + (M.image Prod.fst).card = n at h
    omega
  have good {a p} (ha : a ∈ M.image Prod.fst) (hp : p ∈ Q) : conflicts ok a p = false := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    have hx' : Sum.inl x ∉ covered N Aᶜ := (mem_filter.mp hx).2
    have hy' : Sum.inr y ∉ covered N A := (mem_filter.mp hy).2
    cases he : conflicts ok x.1 y.1
    · rfl
    · by_cases hj : Sum.inr (x.1, y.1) ∈ A
      · exact (hy' (mem_biUnion.mpr ⟨_, hj, by simp [N, he]⟩)).elim
      · exact (hx' (mem_biUnion.mpr ⟨_, mem_compl.mpr hj, by simp [N, he]⟩)).elim
  have sub : Q ⊆ T ×ˢ T := by
    intro p hp
    apply mem_product.mpr
    constructor
    · apply mem_compl.mpr
      intro h
      simpa [conflicts] using good h hp
    · apply mem_compl.mpr
      intro h
      simpa [conflicts] using good h hp
  have bound := (hQ.trans (card_le_card sub))
  rw [card_product] at bound
  have hcard : T.card = k := by
    by_contra h
    have hlt := lt_of_le_of_ne hT h
    have h' := Nat.mul_lt_mul_of_pos_right hlt hk
    have h'' := Nat.mul_le_mul_left T.card hT
    omega
  have hfull : Q = T ×ˢ T := eq_of_subset_of_card_le sub (by simpa [card_product, hcard] using hQ)
  have hnM : (M.image Prod.fst).Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hnM
  refine ⟨T, hcard, fun a ha b hb => ?_⟩
  have hp : (a, b) ∈ Q := hfull ▸ mem_product.mpr ⟨ha, hb⟩
  simpa [conflicts] using (Bool.or_eq_false_iff.mp (good hx hp)).2

private lemma clique_implies_split (ok : Fin n × Fin n → Bool)
    (T : Finset (Fin n)) (hT : T.card = k)
    (hgood : ∀ a ∈ T, ∀ b ∈ T, ok (a, b) = true) :
    ∃ S : Finset (Item n), (covered (needs (k := k) ok) S).card ≤ free n k ∧
      (covered (needs (k := k) ok) Sᶜ).card ≤ free n k := by
  let N : Item n → Finset (Core n k) := needs ok
  let R : Finset (Core n k) := (∅ : Finset (Left n k)).disjSum ((T ×ˢ T) ×ˢ univ)
  let L : Finset (Core n k) := (Tᶜ ×ˢ univ).disjSum ∅
  let S : Finset (Item n) := univ.filter fun j => Disjoint (N j) R
  have cl : L.card = quota n k := by
    simp [L, hT, card_compl, quota, Nat.mul_left_comm (n - k) 2]
  have cr : R.card = quota n k := by
    simp only [R, card_disjSum, card_empty, zero_add, card_product, hT, card_univ,
      Fintype.card_fin, quota]
    ring
  have hsep (j : Item n) : Disjoint (N j) L ∨ Disjoint (N j) R := by
    cases j with
    | inl b =>
      cases b
      · right
        rw [Finset.disjoint_left]
        rintro (c | c) hc hd <;> simp_all [N, R, shore]
      · left
        rw [Finset.disjoint_left]
        rintro (c | c) hc hd <;> simp_all [N, L, shore]
    | inr p =>
      obtain ⟨a, b, c⟩ := p
      by_cases hac : a ∈ T
      · left
        rw [Finset.disjoint_left]
        rintro (x | x) hx hy
        · have e : x.1 = a := ((mem_needs _ _ _).mp hx).2
          simp [L, e, hac] at hy
        · simp [L] at hy
      · right
        rw [Finset.disjoint_left]
        rintro (x | x) hx hy
        · simp [R] at hy
        · have h := (mem_needs _ _ _).mp hx
          have hm : x.1 ∈ T ×ˢ T := (mem_product.mp (inr_mem_disjSum.mp hy)).1
          obtain ⟨hb, hc⟩ := mem_product.mp hm
          rw [h.2] at hb hc
          simp [conflicts, hgood _ hb _ hc, show a ≠ b from fun e => hac (e.symm ▸ hb),
            show a ≠ c from fun e => hac (e.symm ▸ hc)] at h
  have right : covered N S ⊆ Rᶜ := by
    intro a ha
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp ha
    exact mem_compl.mpr (Finset.disjoint_left.mp ((mem_filter.mp hj).2) hm)
  have left : covered N Sᶜ ⊆ Lᶜ := by
    intro a ha
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp ha
    have hr : ¬ Disjoint (N j) R := by simpa [S] using hj
    exact mem_compl.mpr (Finset.disjoint_left.mp ((hsep j).resolve_right hr) hm)
  exact ⟨S, (card_le_card right).trans_eq (by rw [card_compl, core_card, cr]; rfl),
    (card_le_card left).trans_eq (by rw [card_compl, core_card, cl]; rfl)⟩

private lemma pathwidth_iff_clique (ok : Fin n × Fin n → Bool) (hk : 0 < k) (hn : k < n) :
    (attached (w := small n k) (h := large n k) shore orientation
        (needs (k := k) ok)).HasPathwidthAtMost (small n k + free n k) ↔
      ∃ T : Finset (Fin n), T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, ok (a, b) = true := by
  constructor
  · rintro ⟨r, X, hx, hb⟩
    have hpos : 0 < 2 * (k * k) := Nat.mul_pos (by decide) (Nat.mul_pos hk hk)
    let instCoreNonempty : Nonempty (Core n k) := ⟨.inl (⟨0, by omega⟩, ⟨0, hpos⟩)⟩
    obtain ⟨S, hL, hR⟩ := groups_of_bags shore orientation (needs ok) hx
      (D := free n k + 1) (fun t => by simpa [Nat.add_assoc] using hb t)
      (by unfold large; omega) (by simp [small]) (anchored ok)
    exact split_implies_clique ok hk hn S hL hR
  · rintro ⟨T, hT, hgood⟩
    obtain ⟨S, hL, hR⟩ := clique_implies_split ok T hT hgood
    exact bags_of_groups shore orientation (needs ok) (by rw [core_card]; unfold small; omega)
      (by unfold large; omega) S hL hR

end Clique

section Encoding

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance Graph PathwidthChordalGraphsFeasible)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp

private abbrev Edges := List (ℕ × ℕ)
private abbrev Code := ℕ × ℕ

-- Reserve the last vertex so that even a clique using every input vertex has k < n.
private def goodPair (n : ℕ) (es : Edges) (a b : ℕ) : Bool :=
  decide (a + 1 < n) && decide (b + 1 < n) &&
    ((a == b) || es.contains (a, b) || es.contains (b, a))

private def count (n k : ℕ) : ℕ := coreSize n k + (2 + n * (n * n)) * (small n k + large n k)

private def itemNumber (n : ℕ) : Item n ≃ Fin (2 + n * (n * n)) :=
  (Equiv.sumCongr finTwoEquiv.symm
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

private def vertexNumber (n k : ℕ) : Vertex (Core n k) (Item n) (small n k) (large n k) ≃
    Fin (count n k) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
        finSumFinEquiv)
    ((Equiv.prodCongr (itemNumber n) finSumFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

private def vertexCode (n k v : ℕ) : Code :=
  let l := n * (2 * (k * k))
  if v < l then (0, v / (2 * (k * k)))
  else if v < coreSize n k then (1, (v - l) / (2 * (n - k)))
  else
    let u := v - coreSize n k
    let d := small n k + large n k
    (if u % d < small n k then 2 else 3, u / d)

private lemma block_arith {x c d : ℕ} (hd : c < d) :
    x * d + c < (x + 1) * d ∧ (x * d + c) / d = x ∧ (x * d + c) % d = c := by
  have hp : 0 < d := by omega
  refine ⟨by rw [Nat.succ_mul]; omega, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.mul_comm x, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, zero_add]
  · simp [Nat.mul_comm x, Nat.mod_eq_of_lt hd]

private lemma vertexCode_number (n k : ℕ) (v : Vertex (Core n k) (Item n) (small n k) (large n k)) :
    vertexCode n k (vertexNumber n k v).val =
      match v with
      | .inl (.inl a) => (0, a.1.val)
      | .inl (.inr p) => (1, (finProdFinEquiv p.1).val)
      | .inr (j, .inl _) => (2, (itemNumber n j).val)
      | .inr (j, .inr _) => (3, (itemNumber n j).val) := by
  rcases v with (⟨a, i⟩ | ⟨p, i⟩) | ⟨j, i | i⟩
  · have h := block_arith (x := a.val) i.isLt
    have hl := h.1.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt))
    have hval : (vertexNumber n k (.inl (.inl (a, i)))).val = a.val * (2 * (k * k)) + i.val := by
      change i.val + (2 * (k * k)) * a.val = _
      ring
    rw [hval]
    simp [vertexCode, hl, h.2.1]
  · let p' := finProdFinEquiv p
    let l := n * (2 * (k * k))
    let x := p'.val * (2 * (n - k)) + i.val
    have h := block_arith (x := p'.val) i.isLt
    have hl : ¬ l + x < l := by omega
    have hc : l + x < coreSize n k := by
      unfold coreSize
      exact Nat.add_lt_add_left
        (h.1.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt p'.isLt))) l
    have hval : (vertexNumber n k (.inl (.inr (p, i)))).val = l + x := by
      change l + (i.val + (2 * (n - k)) * p'.val) = l + x
      dsimp only [x]
      ring
    rw [hval]
    dsimp only [vertexCode]
    change (if l + x < l then _ else if l + x < coreSize n k then
      (1, (l + x - l) / (2 * (n - k))) else _) = (1, p'.val)
    rw [ite_eq_right hl, ite_eq_left hc, Nat.add_sub_cancel_left, h.2.1]
  · let d := small n k + large n k
    let m := (itemNumber n j).val
    have h : i.val < d := i.isLt.trans_le (Nat.le_add_right _ _)
    have hc : ¬ coreSize n k + (m * d + i.val) < coreSize n k := by omega
    have hl : ¬ coreSize n k + (m * d + i.val) < n * (2 * (k * k)) := by
      unfold coreSize
      omega
    have hval : (vertexNumber n k (.inr (j, .inl i))).val =
        coreSize n k + (m * d + i.val) := by
      change coreSize n k + (i.val + d * m) = _
      ring
    rw [hval]
    simp only [vertexCode, ite_eq_right hl, ite_eq_right hc, Nat.add_sub_cancel_left]
    change ((if (m * d + i.val) % d < small n k then 2 else 3), (m * d + i.val) / d) = (2, m)
    rw [(block_arith (x := m) h).2.1, (block_arith (x := m) h).2.2, ite_eq_left i.isLt]
  · let d := small n k + large n k
    let m := (itemNumber n j).val
    let z := small n k + i.val
    have h : z < d := Nat.add_lt_add_left i.isLt _
    have hc : ¬ coreSize n k + (m * d + z) < coreSize n k := by omega
    have hl : ¬ coreSize n k + (m * d + z) < n * (2 * (k * k)) := by
      unfold coreSize
      omega
    have hval : (vertexNumber n k (.inr (j, .inr i))).val =
        coreSize n k + (m * d + z) := by
      change coreSize n k + (z + d * m) = _
      ring
    rw [hval]
    have hz : ¬ z < small n k := by dsimp [z]; omega
    simp only [vertexCode, ite_eq_right hl, ite_eq_right hc, Nat.add_sub_cancel_left]
    change ((if (m * d + z) % d < small n k then 2 else 3), (m * d + z) / d) = (3, m)
    rw [(block_arith (x := m) h).2.1, (block_arith (x := m) h).2.2, ite_eq_right hz]

private def codeSide (a : Code) : Bool :=
  (a.1 == 1) || ((a.1 == 2) && (a.2 == 1)) || ((a.1 == 3) && !(a.2 == 1))

private def touches (n : ℕ) (es : Edges) (a : Code) (j : ℕ) : Bool :=
  if j < 2 then a.1 == j
  else
    let l := (j - 2) / (n * n)
    let r := (j - 2) % (n * n)
    let b := r / n
    let c := r % n
    ((l == b) || (l == c) || !goodPair n es b c) &&
      (if a.1 == 0 then a.2 == l else a.2 == r)

private def linked (n : ℕ) (es : Edges) (a b : Code) : Bool :=
  !(codeSide a == codeSide b) &&
    (if a.1 < 2 then if b.1 < 2 then true else touches n es a b.2
      else if b.1 < 2 then touches n es b a.2 else a.2 == b.2)

private lemma linked_symm (n : ℕ) (es : Edges) (a b : Code) :
    linked n es a b = linked n es b a := by
  have hcolor : (codeSide a == codeSide b) = (codeSide b == codeSide a) := by
    cases codeSide a <;> cases codeSide b <;> rfl
  have hkey : (a.2 == b.2) = (b.2 == a.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm
  by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2 <;> simp [linked, ha, hb, hcolor, hkey]

private lemma itemNumber_bool (n : ℕ) (b : Bool) :
    (itemNumber n (.inl b)).val = if b then 1 else 0 := by
  cases b <;> rfl

private lemma itemNumber_triple (n : ℕ) (a b c : Fin n) :
    (itemNumber n (.inr (a, b, c))).val =
      2 + (a.val * (n * n) + (finProdFinEquiv (b, c)).val) := by
  simp [itemNumber, Equiv.sumCongr_apply, Equiv.prodCongr_apply, finSumFinEquiv_apply_right,
    finProdFinEquiv_apply_val]
  ring

private lemma itemNumber_one (n : ℕ) (j : Item n) :
    ((itemNumber n j).val == 1) = orientation j := by
  rcases j with b | ⟨a, b, c⟩
  · cases b <;> rfl
  · rw [itemNumber_triple]
    exact beq_eq_false_iff_ne.mpr (by omega)

private lemma codeSide_number (n k : ℕ) (v : Vertex (Core n k) (Item n) (small n k) (large n k)) :
    codeSide (vertexCode n k (vertexNumber n k v).val) = side shore orientation v := by
  rw [vertexCode_number]
  rcases v with (a | p) | ⟨j, a | a⟩ <;> simp [codeSide, side, shore, itemNumber_one]

private lemma touches_number (n k : ℕ) (es : Edges) (a : Core n k) (j : Item n) :
    touches n es (vertexCode n k (vertexNumber n k (.inl a)).val) (itemNumber n j).val = true ↔
      a ∈ needs (fun p => goodPair n es p.1.val p.2.val) j := by
  rw [vertexCode_number]
  rcases j with j | ⟨i, b, c⟩
  · rcases a with a | a <;> cases j <;> simp [itemNumber_bool, touches, shore]
  · let r : Fin (n * n) := finProdFinEquiv (b, c)
    have hr : r.val = b.val * n + c.val := by
      simp [r, finProdFinEquiv_apply_val]
      ring
    have h := block_arith (x := i.val) r.isLt
    have h' := block_arith (x := b.val) c.isLt
    have hnum : (itemNumber n (.inr (i, b, c))).val = 2 + (i.val * (n * n) + r.val) :=
      itemNumber_triple _ _ _ _
    have hh : ¬ 2 + (i.val * (n * n) + r.val) < 2 := by omega
    have hdiv : r.val / n = b.val := hr ▸ h'.2.1
    have hmod : r.val % n = c.val := hr ▸ h'.2.2
    simp only [hnum, touches, ite_eq_right hh, Nat.add_sub_cancel_left,
      h.2.1, h.2.2, hdiv, hmod]
    rcases a with a | a
    · simp [conflicts, Fin.ext_iff]
    · simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, Bool.and_eq_true, mem_needs]
      apply and_congr
      · simp [conflicts, Fin.ext_iff]
      · rw [beq_iff_eq]
        exact Fin.ext_iff.symm.trans finProdFinEquiv.injective.eq_iff

private def builtEdges (n k : ℕ) (es : Edges) : Edges :=
  ((List.range (count n k)).product (List.range (count n k))).filter fun p =>
    decide (p.1 < p.2) && linked n es (vertexCode n k p.1) (vertexCode n k p.2)

private def builtInstance (n k : ℕ) (es : Edges) : PathwidthChordalGraphsInstance :=
  (count n k, builtEdges n k es, small n k + free n k)

private lemma built_mem {n k : ℕ} {es : Edges} {u v : ℕ} :
    (u, v) ∈ builtEdges n k es ↔
      u < count n k ∧ v < count n k ∧ u < v ∧
        linked n es (vertexCode n k u) (vertexCode n k v) = true := by
  simp [builtEdges, and_assoc]

private lemma links_adj (n k : ℕ) (es : Edges) (a b : Vertex (Core n k) (Item n)
    (small n k) (large n k)) :
    linked n es (vertexCode n k (vertexNumber n k a).val)
        (vertexCode n k (vertexNumber n k b).val) = true ↔
      (attached shore orientation (needs (fun p => goodPair n es p.1.val p.2.val))).Adj a b := by
  unfold linked
  have hside : (!(codeSide (vertexCode n k (vertexNumber n k a).val) ==
      codeSide (vertexCode n k (vertexNumber n k b).val))) = true ↔
      side shore orientation a ≠ side shore orientation b := by
    simp [codeSide_number]
  rw [Bool.and_eq_true, hside]
  apply and_congr_right
  intro _
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · cases a <;> cases b <;> simp [vertexCode_number]
  · have ht := touches_number n k es a j
    cases a <;> cases b <;>
      simpa only [vertexCode_number, Nat.reduceLT, ite_true, ite_false] using ht
  · have ht := touches_number n k es b i
    cases a <;> cases b <;>
      simpa only [vertexCode_number, Nat.reduceLT, ite_true, ite_false] using ht
  · cases a <;> cases b <;>
      simp [vertexCode_number, ← Fin.ext_iff, (itemNumber n).injective.eq_iff]

private def builtIso (n k : ℕ) (es : Edges) :
    attached (w := small n k) (h := large n k) shore orientation
        (needs (n := n) (k := k) (fun p => goodPair n es p.1.val p.2.val)) ≃g
      Graph (builtInstance n k es) where
  toEquiv := vertexNumber n k
  map_rel_iff' := by
    intro a b
    let u := vertexNumber n k a
    let v := vertexNumber n k b
    change (edgeGraph (count n k) (builtEdges n k es)).Adj u v ↔ _
    rw [edgeGraph, fromRel_adj, built_mem, built_mem,
      linked_symm n es (vertexCode n k v.val) (vertexCode n k u.val)]
    simp only [u.isLt, v.isLt, true_and]
    constructor
    · exact fun hd => (links_adj n k es a b).mp (hd.2.elim And.right And.right)
    · intro hd
      have hne : u.val ≠ v.val := fun hh => hd.ne ((vertexNumber n k).injective (Fin.ext hh))
      have he := (links_adj n k es a b).mpr hd
      exact ⟨fun hh => hne (congrArg Fin.val hh), (lt_or_gt_of_ne hne).imp
        (fun h => ⟨h, he⟩) (fun h => ⟨h, he⟩)⟩

private lemma map_bags {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d : ℕ} (h : G.HasPathwidthAtMost d) : H.HasPathwidthAtMost d := by
  obtain ⟨r, B, hb, hs⟩ := h
  let X (t : Fin r) := (B t).map e.toEquiv.toEmbedding
  have mem (v : W) (t : Fin r) : v ∈ X t ↔ e.symm v ∈ B t := by
    change _ ↔ e.toEquiv.symm v ∈ B t
    simp only [X, mem_map_equiv]
  refine ⟨r, X, ⟨?_, ?_, ?_⟩, fun t => by simpa [X] using hs t⟩
  · intro v
    obtain ⟨t, ht⟩ := hb.1 (e.symm v)
    exact ⟨t, (mem v t).mpr ht⟩
  · intro a b hab
    obtain ⟨t, ha, hb⟩ := hb.2.1 _ _ (e.symm.map_rel_iff.mpr hab)
    exact ⟨t, (mem a t).mpr ha, (mem b t).mpr hb⟩
  · intro v i j k hij hjk hi hk
    exact (mem v j).mpr (hb.2.2 _ _ _ _ hij hjk ((mem v i).mp hi) ((mem v k).mp hk))

private lemma built_wf (n k : ℕ) (es : Edges) : WellFormed (builtInstance n k es) := by
  let e := builtIso n k es
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hm
    obtain ⟨ha, hb, hab, -⟩ := built_mem.mp hm
    exact ⟨ha, hb, hab.ne, fun h => hab.not_gt (built_mem.mp h).2.2.1⟩
  · obtain ⟨c⟩ := attached_bipartite (w := small n k) (h := large n k)
      shore orientation (needs (n := n) (k := k) (fun p => goodPair n es p.1.val p.2.val))
    exact ⟨Coloring.mk (fun v => c (e.symm v)) (by
      intro a b hadj
      exact c.valid (e.symm.map_rel_iff.mpr hadj))⟩
  · intro d hd h
    obtain ⟨f⟩ := h
    exact constructed_chordal (k := k) _ hd ⟨f.trans e.symm.toEmbedding⟩
  · change 0 < small n k + free n k
    unfold small
    omega

private lemma built_correct (es : Edges) {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    pathwidthChordalBipartiteDec (bitEncode (builtInstance n k es)) = true ↔
      ∃ T : Finset (Fin n), T.card = k ∧
        ∀ a ∈ T, ∀ b ∈ T, goodPair n es a.val b.val = true := by
  classical
  rw [pathwidthChordalBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (built_wf n k es)]
  change (Graph (builtInstance n k es)).HasPathwidthAtMost _ ↔ _
  let e := builtIso n k es
  exact (show _ ↔ _ from ⟨map_bags e.symm, map_bags e⟩).trans (pathwidth_iff_clique _ hk hn)

end Encoding

section Bitstrings

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (natAdd natSub natMul natDiv boolOp)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph (DensestKSubgraphInstance)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Bits := List Bool
private abbrev Input := Bits × DensestKSubgraphInstance

private def yesInstance : PathwidthChordalGraphsInstance := (1, [], 1)
private def noInstance : PathwidthChordalGraphsInstance := (0, [], 0)

-- Bound enumeration in terms of the original bit string, even for arbitrary decoded inputs.
private def fits (i : Input) : Bool :=
  decide (i.2.1 ≤ i.1.length) && decide (i.2.2.2.1 ≤ i.2.1)

private def outputCount (i : Input) : ℕ :=
  if fits i then count (i.2.1 + 1) i.2.2.2.1 else 0

private def outputEdges (i : Input) : Edges :=
  let n := i.2.1 + 1
  let k := i.2.2.2.1
  ((List.range (outputCount i)).product (List.range (outputCount i))).filter fun p =>
    decide (p.1 < p.2) && linked n i.2.2.1 (vertexCode n k p.1) (vertexCode n k p.2)

private def output (i : Input) : PathwidthChordalGraphsInstance :=
  if i.2.2.2.1 = 0 then yesInstance else
    if fits i then
      (outputCount i, outputEdges i, small (i.2.1 + 1) i.2.2.2.1 + free (i.2.1 + 1) i.2.2.2.1)
    else noInstance

private lemma count_bound {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) : count n k ≤ 52 * n ^ 6 := by
  have hC : coreSize n k ≤ 4 * n ^ 3 := calc
    coreSize n k ≤ n * (2 * (n * n)) + (n * n) * (2 * n) := by
      unfold coreSize
      gcongr
      exact Nat.sub_le _ _
    _ = _ := by ring
  have hPow : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hw : small n k + large n k ≤ 16 * n ^ 3 := by
    have hf : free n k ≤ coreSize n k := Nat.sub_le _ _
    unfold small large
    unfold small
    omega
  have hj : 2 + n * (n * n) ≤ 3 * n ^ 3 := by
    have e : n * (n * n) = n ^ 3 := by ring
    omega
  have hh : n ^ 3 ≤ n ^ 6 := by
    calc
      n ^ 3 = n ^ 3 * 1 := by simp
      _ ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul_left _ hPow
      _ = _ := by ring
  unfold count
  calc
    _ ≤ 4 * n ^ 6 + (3 * n ^ 3) * (16 * n ^ 3) :=
      Nat.add_le_add (hC.trans (Nat.mul_le_mul_left _ hh)) (Nat.mul_le_mul hj hw)
    _ = _ := by ring

private lemma input_length (i : Input) : i.1.length ≤ (bitEncode i).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have h := PolyRaw.length_le_encode_list i.1
  omega

section Raw

variable {α : Type} [BitstringEncoding α]

private lemma testPair {test : ℕ × ℕ → Bool} (ht : PolyRaw test)
    {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => test (f x, g x)) :=
  (hf.pair hg).comp ht

private lemma rawCase {β : Type} [BitstringEncoding β] {P : α → Prop} [DecidablePred P]
    {f g : α → β} (hP : PolyRaw (fun a => decide (P a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if P a then f a else g a) :=
  (PolyRaw.ite hP hf hg).congr fun a => by simp

private lemma rawContains {f : α → Edges} {a b : α → ℕ}
    (hf : PolyRaw f) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => (f x).contains (a x, b x)) := by
  have htest : PolyRaw (fun p : α × (ℕ × ℕ) => (p.2.1 == a p.1) && (p.2.2 == b p.1)) :=
    boolOp (· && ·) (testPair PolyRaw.natEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp ha))
      (testPair PolyRaw.natEq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hb))
  have hmap := PolyRaw.listFlatMap (f := fun x p =>
    if (p.1 == a x) && (p.2 == b x) then [true] else []) hf
    (PolyRaw.ite htest (PolyRaw.const [true]) (PolyRaw.const ([] : Bits)))
  refine (testPair PolyRaw.natLt (PolyRaw.const 0) (hmap.comp PolyRaw.length)).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  have empty : ((f x).flatMap fun p =>
      if (p.1 == a x) && (p.2 == b x) then [true] else []) = [] ↔ (a x, b x) ∉ f x := by
    rw [List.flatMap_eq_nil_iff]
    constructor
    · intro hh hm
      simpa using hh (a x, b x) hm
    · intro hh p hp
      have hne : p ≠ (a x, b x) := fun e => hh (e ▸ hp)
      have he : ¬ (p.1 = a x ∧ p.2 = b x) := fun h => hne (Prod.ext h.1 h.2)
      simp [he]
  simp only [decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, List.length_eq_zero_iff,
    empty, not_not, List.contains_iff_mem]

private lemma rawGoodPair {n a b : α → ℕ} {es : α → Edges}
    (hn : PolyRaw n) (ha : PolyRaw a) (hb : PolyRaw b) (he : PolyRaw es) :
    PolyRaw (fun x => goodPair (n x) (es x) (a x) (b x)) :=
  boolOp (· && ·)
    (boolOp (· && ·) (testPair PolyRaw.natLt (ha.comp PolyRaw.succ) hn)
      (testPair PolyRaw.natLt (hb.comp PolyRaw.succ) hn))
    (boolOp (· || ·) (boolOp (· || ·) (testPair PolyRaw.natEq ha hb) (rawContains he ha hb))
      (rawContains he hb ha))

private lemma rawCore {n k : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) :
    PolyRaw (fun x => coreSize (n x) (k x)) :=
  natAdd (natMul hn (natMul (PolyRaw.const 2) (natMul hk hk)))
    (natMul (natMul hn hn) (natMul (PolyRaw.const 2) (natSub hn hk)))

private lemma rawFree {n k : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) :
    PolyRaw (fun x => free (n x) (k x)) :=
  natSub (rawCore hn hk) (natMul (PolyRaw.const 2) (natMul (natSub hn hk) (natMul hk hk)))

private lemma rawSmall {n k : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) :
    PolyRaw (fun x => small (n x) (k x)) :=
  (rawCore hn hk).comp PolyRaw.succ

private lemma rawLarge {n k : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) :
    PolyRaw (fun x => large (n x) (k x)) :=
  natAdd (natAdd (rawSmall hn hk) (rawFree hn hk)) (PolyRaw.const 2)

private lemma rawCount {n k : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) :
    PolyRaw (fun x => count (n x) (k x)) :=
  natAdd (rawCore hn hk) (natMul (natAdd (PolyRaw.const 2) (natMul hn (natMul hn hn)))
    (natAdd (rawSmall hn hk) (rawLarge hn hk)))

private lemma rawVertexCode {n k v : α → ℕ} (hn : PolyRaw n) (hk : PolyRaw k)
    (hv : PolyRaw v) : PolyRaw (fun x => vertexCode (n x) (k x) (v x)) := by
  have lf := natMul (PolyRaw.const 2) (natMul hk hk)
  have rf := natMul (PolyRaw.const 2) (natSub hn hk)
  have l := natMul hn lf
  have c := rawCore hn hk
  have u := natSub hv c
  have w := rawSmall hn hk
  have d := natAdd w (rawLarge hn hk)
  have inner := testPair PolyRaw.natLt ((u.pair d).comp natMod_raw) w
  exact rawCase (testPair PolyRaw.natLt hv l) ((PolyRaw.const 0).pair (natDiv hv lf))
    (rawCase (testPair PolyRaw.natLt hv c) ((PolyRaw.const 1).pair (natDiv (natSub hv l) rf))
      ((rawCase inner (PolyRaw.const 2) (PolyRaw.const 3)).pair (natDiv u d)))

private lemma rawCodeSide {a : α → Code} (ha : PolyRaw a) :
    PolyRaw (fun x => codeSide (a x)) := by
  have ht := ha.comp PolyRaw.fst
  have hi := testPair PolyRaw.natEq (ha.comp PolyRaw.snd) (PolyRaw.const 1)
  have tag (i : ℕ) := testPair PolyRaw.natEq ht (PolyRaw.const i)
  exact boolOp (· || ·) (boolOp (· || ·) (tag 1) (boolOp (· && ·) (tag 2) hi))
    (boolOp (fun x y => x && !y) (tag 3) hi)

private lemma rawTouches {n j : α → ℕ} {es : α → Edges} {a : α → Code}
    (hn : PolyRaw n) (hj : PolyRaw j) (he : PolyRaw es) (ha : PolyRaw a) :
    PolyRaw (fun x => touches (n x) (es x) (a x) (j x)) := by
  have t := ha.comp PolyRaw.fst
  have u := ha.comp PolyRaw.snd
  have q := natSub hj (PolyRaw.const 2)
  have nn := natMul hn hn
  have l := natDiv q nn
  have r := (q.pair nn).comp natMod_raw
  have b := natDiv r hn
  have c := (r.pair hn).comp natMod_raw
  have endpoint := boolOp (· || ·) (testPair PolyRaw.natEq l b) (testPair PolyRaw.natEq l c)
  have conflict := boolOp (fun x y => x || !y) endpoint (rawGoodPair hn b c he)
  exact rawCase (testPair PolyRaw.natLt hj (PolyRaw.const 2)) (testPair PolyRaw.natEq t hj)
    (boolOp (· && ·) conflict (PolyRaw.ite (testPair PolyRaw.natEq t (PolyRaw.const 0))
      (testPair PolyRaw.natEq u l) (testPair PolyRaw.natEq u r)))

private lemma rawLinked {n : α → ℕ} {es : α → Edges} {a b : α → Code}
    (hn : PolyRaw n) (he : PolyRaw es) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => linked (n x) (es x) (a x) (b x)) := by
  have ac := testPair PolyRaw.natLt (ha.comp PolyRaw.fst) (PolyRaw.const 2)
  have bc := testPair PolyRaw.natLt (hb.comp PolyRaw.fst) (PolyRaw.const 2)
  exact boolOp (· && ·) (PolyRaw.boolOp (fun a b => !(a == b)) (rawCodeSide ha) (rawCodeSide hb))
    (rawCase ac (rawCase bc (PolyRaw.const true) (rawTouches hn (hb.comp PolyRaw.snd) he ha))
      (rawCase bc (rawTouches hn (ha.comp PolyRaw.snd) he hb)
        (testPair PolyRaw.natEq (ha.comp PolyRaw.snd) (hb.comp PolyRaw.snd))))

end Raw

private lemma rawN : PolyRaw (fun i : Input => i.2.1 + 1) :=
  (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.succ

private lemma rawK : PolyRaw (fun i : Input => i.2.2.2.1) :=
  PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))

private lemma rawFits : PolyRaw fits := by
  have n : PolyRaw (fun i : Input => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  exact boolOp (· && ·) ((n.pair (PolyRaw.fst.comp PolyRaw.length)).comp natLe_raw)
    ((rawK.pair n).comp natLe_raw)

private lemma rawOutputCount : PolyRaw outputCount :=
  PolyRaw.ite rawFits (rawCount rawN rawK) (PolyRaw.const 0)

private lemma rawRange : PolyRaw (fun i : Input => List.range (outputCount i)) := by
  apply PolyRaw.range rawOutputCount (Polynomial.C 52 * (Polynomial.X + 1)^6)
  intro i
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, outputCount]
  split
  · rename_i h
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn' := h.1.trans (input_length i)
    have hk' := h.2
    refine (count_bound (show i.2.2.2.1 ≤ i.2.1 + 1 by omega) (Nat.succ_pos _)).trans ?_
    gcongr
  · exact Nat.zero_le _

private lemma rawOutputEdges : PolyRaw outputEdges := by
  let L := fun i : Input => List.range (outputCount i)
  let P (i : Input) (a b : ℕ) :=
    decide (a < b) && linked (i.2.1 + 1) i.2.2.1 (vertexCode (i.2.1 + 1) i.2.2.2.1 a)
      (vertexCode (i.2.1 + 1) i.2.2.2.1 b)
  let a : (Input × ℕ) × ℕ → ℕ := fun p => p.1.2
  let b : (Input × ℕ) × ℕ → ℕ := fun p => p.2
  let i : (Input × ℕ) × ℕ → Input := fun p => p.1.1
  have ra : PolyRaw a := PolyRaw.fst.comp PolyRaw.snd
  have rb : PolyRaw b := PolyRaw.snd
  have ri : PolyRaw i := PolyRaw.fst.comp PolyRaw.fst
  have rn := ri.comp rawN
  have rk := ri.comp rawK
  have re : PolyRaw (fun p => (i p).2.2.1) :=
    ri.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hP : PolyRaw (fun p => P (i p) (a p) (b p)) :=
    boolOp (· && ·) (testPair PolyRaw.natLt ra rb)
      (rawLinked rn re (rawVertexCode rn rk ra) (rawVertexCode rn rk rb))
  have hrow : PolyRaw (fun p : Input × ℕ => (L p.1).flatMap fun b =>
      if P p.1 p.2 b then [(p.2, b)] else []) :=
    PolyRaw.listFlatMap (PolyRaw.fst.comp rawRange)
      (PolyRaw.ite hP (PolyRaw.singleton (ra.pair rb)) (PolyRaw.const ([] : Edges)))
  refine (PolyRaw.listFlatMap (f := fun i a =>
    (L i).flatMap fun b => if P i a b then [(a, b)] else []) rawRange hrow).congr fun x => ?_
  have filter_row (a : ℕ) (l : List ℕ) :
      (l.map (fun b => (a, b))).filter (fun p => P x p.1 p.2) =
        l.flatMap fun b => if P x a b then [(a, b)] else [] := by
    induction l with
    | nil => rfl
    | cons b l ih => cases h : P x a b <;> simp [h, ih]
  change (L x).flatMap _ = ((L x).product (L x)).filter (fun p => P x p.1 p.2)
  rw [List.product, List.filter_flatMap]
  exact List.flatMap_congr fun a _ => (filter_row a (L x)).symm

private lemma rawOutput : PolyRaw output :=
  rawCase (testPair PolyRaw.natEq rawK (PolyRaw.const 0)) (PolyRaw.const yesInstance)
    (PolyRaw.ite rawFits (rawOutputCount.pair (rawOutputEdges.pair
      (natAdd (rawSmall rawN rawK) (rawFree rawN rawK)))) (PolyRaw.const noInstance))

private def reduction (x : Bits) : Bits :=
  bitEncode ((bitDecode (α := Input) (delimit (bitEncode x) ++ cliqueToDensest x)).elim
    noInstance output)

private lemma reduction_poly : IsPolyTime reduction := by
  have hc : PolyCanonical Input :=
    polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
          polyCanonical_nat)) (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  have hd : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)) (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  exact (polyPack polyEncode isPolyTime_cliqueToDensest).comp
    ((PolyRaw.decodeElim hc hd rawOutput noInstance).comp polyEncode)

private lemma good_of_edges {n : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length)
    {a b : ℕ} :
    goodPair (n + 1) (edgesOfBits n bs) a b = true ↔
      a < n ∧ b < n ∧ (a = b ∨ adjBits n bs a b = true) := by
  simp only [goodPair, Bool.and_eq_true, decide_eq_true_eq, Nat.add_lt_add_iff_right,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  rw [and_assoc]
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hb
  rcases lt_trichotomy a b with h | rfl | h
  · have hno : (b, a) ∉ edgesOfBits n bs := fun hh => h.not_gt (edge_increasing hh).1
    simp [(mem_edges hlen h hb), hno, h.ne]
  · simp
  · have hno : (a, b) ∉ edgesOfBits n bs := fun hh => h.not_gt (edge_increasing hh).1
    rw [adjBits_comm n bs a b]
    simp [mem_edges hlen h ha, hno, h.ne.symm]

private lemma encoded_clique_iff {n k : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length) :
    (∃ T : Finset (Fin (n + 1)), T.card = k ∧
      ∀ a ∈ T, ∀ b ∈ T, goodPair (n + 1) (edgesOfBits n bs) a.val b.val = true) ↔
      ∃ T, (toGraph n bs).IsNClique k T := by
  rw [exists_natClique_iff]
  let e : Fin (n + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  constructor
  · rintro ⟨T, hT, hgood⟩
    refine ⟨T.map e, ?_, by simpa using hT, ?_⟩
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      exact ((good_of_edges hlen).mp (hgood a ha a ha)).1
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
      exact ((good_of_edges hlen).mp (hgood u hu v hv)).2.2.resolve_left hab.ne
  · rintro ⟨T, hT, hcard, hgood⟩
    let S := T.preimage (Fin.val : Fin (n + 1) → ℕ) Fin.val_injective.injOn
    have sub : (T : Set ℕ) ⊆ Set.range (Fin.val : Fin (n + 1) → ℕ) :=
      fun a ha => ⟨⟨a, (hT a ha).trans (Nat.lt_succ_self n)⟩, rfl⟩
    refine ⟨S, ?_, ?_⟩
    · simpa only [S, card_preimage, filter_true_of_mem (fun v hv => sub hv)] using hcard
    · intro a ha b hb
      have ha' : a.val ∈ T := mem_preimage.mp ha
      have hb' : b.val ∈ T := mem_preimage.mp hb
      apply (good_of_edges hlen).mpr
      refine ⟨hT _ ha', hT _ hb', ?_⟩
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact .inr (hgood _ ha' _ hb' h)
      · exact .inl h
      · rw [adjBits_comm n bs a.val b.val]
        exact .inr (hgood _ hb' _ ha' h)

private lemma no_answer : pathwidthChordalBipartiteDec (bitEncode noInstance) = false := by
  classical
  simp [pathwidthChordalBipartiteDec, noInstance, WellFormed]

private lemma yes_answer : pathwidthChordalBipartiteDec (bitEncode yesInstance) = true := by
  classical
  simp only [pathwidthChordalBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold yesInstance
  refine ⟨⟨by simp, ?_, ?_, by decide⟩, ?_⟩
  · refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro a b hab
    exact (hab.ne (Subsingleton.elim _ _)).elim
  · intro d hd
    rintro ⟨e⟩
    have hh := Fintype.card_le_of_injective e e.injective
    change Fintype.card (Fin d) ≤ Fintype.card (Fin 1) at hh
    simp only [Fintype.card_fin] at hh
    omega
  · refine ⟨1, fun _ => univ, ⟨fun a => ⟨0, mem_univ a⟩, ?_, ?_⟩, ?_⟩
    · exact fun a b _ => ⟨0, mem_univ a, mem_univ b⟩
    · exact fun a _ _ _ _ _ _ _ => mem_univ a
    · intro t
      simp

private lemma blank_input (x : Bits) (h : cliqueToDensest x = []) :
    reduction x = bitEncode noInstance := by
  rw [reduction, h, ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
  have hd : bitDecode (α := DensestKSubgraphInstance) [] = none := rfl
  simp [hd]

private lemma reduction_correct (x : Bits) :
    cliqueDec x = pathwidthChordalBipartiteDec (reduction x) := by
  have no (h : cliqueToDensest x = []) : pathwidthChordalBipartiteDec (reduction x) = false :=
    (congrArg pathwidthChordalBipartiteDec (blank_input x h)).trans no_answer
  cases hx : decodeKG x with
  | none =>
    rw [no (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bs⟩ := v
    have henc := decodeKG_eq_some_iff.mp hx
    have ans : cliqueDec x = true ↔
        bs.length = (pairs n).length ∧ ∃ T, (toGraph n bs).IsNClique k T := by
      rw [henc]
      exact kgDec_encodeKG_eq_true
    by_cases hlen : bs.length = (pairs n).length
    · have hn : n ≤ x.length := by rw [henc]; simp [encodeKG]; omega
      have hred : reduction x = bitEncode (output (x, n, edgesOfBits n bs, k, k.choose 2)) := by
        simp only [reduction, cliqueToDensest, hx, hlen, ite_true]
        change bitEncode ((bitDecode (α := Input) (bitEncode
          (x, n, edgesOfBits n bs, k, k.choose 2))).elim noInstance output) = _
        rw [bitDecode_bitEncode]
        rfl
      rw [hred]
      apply Bool.eq_iff_iff.mpr
      rw [ans, and_iff_right hlen]
      by_cases hk : k = 0
      · subst k
        have empty : ∃ T, (toGraph n bs).IsNClique 0 T :=
          (exists_natClique_iff _ _ _).mpr ⟨∅, by simp, rfl, by simp⟩
        change _ ↔ pathwidthChordalBipartiteDec (bitEncode yesInstance) = true
        exact iff_of_true empty yes_answer
      · by_cases hf : k ≤ n
        · have hfits : fits (x, n, edgesOfBits n bs, k, k.choose 2) = true := by
            simp [fits, hn, hf]
          have hout : output (x, n, edgesOfBits n bs, k, k.choose 2) =
              builtInstance (n + 1) k (edgesOfBits n bs) := by
            unfold output
            rw [ite_eq_right hk, ite_eq_left hfits]
            simp [outputCount, outputEdges, builtInstance, builtEdges, hfits]
          rw [hout, built_correct _ (Nat.pos_of_ne_zero hk) (by omega)]
          exact (encoded_clique_iff hlen).symm
        · have hfits : fits (x, n, edgesOfBits n bs, k, k.choose 2) = false := by
            simp [fits, hf]
          unfold output
          rw [ite_eq_right hk, hfits]
          simp only [Bool.false_eq_true, ite_false, no_answer, iff_false]
          rintro ⟨T, hc⟩
          exact hf (hc.card_eq ▸ (T.card_le_univ.trans_eq (Fintype.card_fin n)))
    · rw [no (by simp [cliqueToDensest, hx, hlen])]
      exact Bool.eq_false_iff.mpr fun h => hlen ((ans.mp h).1)

end Bitstrings

/-- **SAT reduces to PATHWIDTH OF CHORDAL BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kloks, Bodlaender, Müller and Kratsch (1993). -/
public theorem satDec_polyManyOneRed_pathwidthChordalBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthChordalBipartiteDec
    := by
  obtain ⟨f, hf, h⟩ := Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
  exact ⟨reduction ∘ f, hf.comp reduction_poly, fun x => (h x).trans (reduction_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
