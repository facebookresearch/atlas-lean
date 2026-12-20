/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedTreeStorageAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# ROOTED TREE STORAGE ASSIGNMENT belongs to NP

The certificate lists nonempty paths with parent labels and increasing ranks, together with
input and path row lengths. It need not enumerate the binary-sized universe.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

open SimpleGraph
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private abbrev Instance := RootedTreeStorageAssignmentInstance
private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Row := List Entry
private abbrev Cert := List Row × List ℕ × List ℕ

private def step (a b : Entry) := a.1 = b.2.1 ∧ a.2.2 < b.2.2

private def covers (s : List ℕ) (l : Row) := ∀ x ∈ s, ∃ a ∈ l, a.1 = x

private def consistent (ls : List Row) :=
  ∀ l ∈ ls, ∀ a ∈ l, ∀ m ∈ ls, ∀ b ∈ m, a.1 = b.1 → a.2 = b.2

private def check (i : Instance) (c : Cert) :=
  0 < i.1 ∧ WellFormed i ∧ List.Forall₂ covers i.2.1 c.1 ∧
    (∀ l ∈ c.1, l ≠ [] ∧ (∀ a ∈ l, a.1 < i.1) ∧ l.IsChain step) ∧ consistent c.1 ∧
    i.2.1.map List.length = c.2.1 ∧ c.1.map List.length = c.2.2 ∧
    c.2.2.sum ≤ i.2.2 + c.2.1.sum

/-! ### Completing a partial parent relation -/

section
variable {V : Type} [Finite V]

private theorem tree_of_parent (r : V) (p : V → V) (d : V → ℕ)
    (hp : ∀ y, y ≠ r → d (p y) < d y) :
    ∃ G : SimpleGraph V, G.IsTree ∧ ∀ y, y ≠ r →
      G.Adj (p y) y ∧ G.dist r y = G.dist r (p y) + 1 := by
  classical
  let G := fromRel fun x y => y ≠ r ∧ p y = x
  have adj (y) (hy : y ≠ r) : G.Adj (p y) y :=
    (fromRel_adj _ _ _).mpr ⟨ne_of_apply_ne d (hp y hy).ne, Or.inl ⟨hy, rfl⟩⟩
  have conn : G.Connected := by
    refine (connected_iff_exists_forall_reachable G).mpr ⟨r, fun y => ?_⟩
    induction y using (measure d).wf.induction with
    | h y ih =>
      by_cases hy : y = r
      · exact hy ▸ Reachable.rfl
      · exact (ih (p y) (hp y hy)).trans (adj y hy).reachable
  have sub : G.edgeSet ⊆ (fun y => s(p y, y)) '' ({r} : Set V)ᶜ := by
    rintro ⟨x, y⟩ h
    change G.Adj x y at h
    rcases ((fromRel_adj _ _ _).mp h).2 with ⟨hy, rfl⟩ | ⟨hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
    · exact ⟨x, hx, Sym2.eq_swap⟩
  have tree : G.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨conn, le_antisymm ?_
      conn.card_vert_le_card_edgeSet_add_one⟩
    have h : Nat.card G.edgeSet ≤ ({r} : Set V)ᶜ.ncard := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le
    have he := Set.ncard_compl_add_ncard ({r} : Set V)
    rw [Set.ncard_singleton] at he
    omega
  -- The path following parent pointers backwards is simple by strict decrease.
  have paths (y) : ∃ q : G.Walk r y, q.IsPath ∧ ∀ x ∈ q.support, d x ≤ d y := by
    induction y using (measure d).wf.induction with
    | h y ih =>
      by_cases hy : y = r
      · subst y; exact ⟨.nil, by simp, by simp⟩
      obtain ⟨q, hq, hd⟩ := ih (p y) (hp y hy)
      refine ⟨q.concat (adj y hy), (Walk.isPath_concat _).mpr
        ⟨hq, fun h => (hp y hy).not_ge (hd y h)⟩, fun x hx => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hd x hx).trans (hp y hy).le
      · exact le_rfl
  have len {y} (q : G.Walk r y) (hq : q.IsPath) : q.length = G.dist r y := by
    obtain ⟨t, ht, he⟩ := conn.exists_path_of_dist r y
    rwa [(tree.existsUnique_path r y).unique hq ht]
  refine ⟨G, tree, fun y hy => ⟨adj y hy, ?_⟩⟩
  obtain ⟨q, hq, hd⟩ := paths (p y)
  have h := (Walk.isPath_concat (adj y hy)).mpr ⟨hq, fun h => (hp y hy).not_ge (hd y h)⟩
  rw [← len _ h, Walk.length_concat, len q hq]

private theorem extend [Nonempty V] (rank : V → ℕ) (R : V → V → Prop)
    (lt : ∀ {x y}, R x y → rank x < rank y)
    (uniq : ∀ {x y z}, R x z → R y z → x = y) :
    ∃ (G : SimpleGraph V) (r : V), G.IsTree ∧
      ∀ x y, R x y → G.Adj x y ∧ G.dist r y = G.dist r x + 1 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨r, -, hr⟩ := Finset.univ.exists_min_image rank Finset.univ_nonempty
  let p (y) := if h : ∃ x, R x y then h.choose else r
  let d (x) := if x = r then 0 else rank x + 1
  have hp (y) (hy : y ≠ r) : d (p y) < d y := by
    simp only [d, p, ite_eq_right hy]
    split
    · rename_i h
      have := lt h.choose_spec
      split <;> omega
    · simp
  obtain ⟨G, ht, hg⟩ := tree_of_parent r p d hp
  refine ⟨G, r, ht, fun x y h => ?_⟩
  have ne : y ≠ r := by
    rintro rfl
    exact (lt h).not_ge (hr x (Finset.mem_univ x))
  have he : p y = x := by
    have ex : ∃ z, R z y := ⟨x, h⟩
    rw [show p y = ex.choose from dite_eq_left ex]
    exact uniq ex.choose_spec h
  simpa only [he] using hg y ne

end

/-! ### Reading the paths and charging for extra vertices -/

private theorem realize {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (a : Entry) (l : Row) (ha : a.1 < n) (hb : ∀ b ∈ l, b.1 < n)
    (hc : (a :: l).IsChain step)
    (he : ∀ b ∈ a :: l, ∀ c ∈ a :: l, step b c → ∀ (u v : Fin n),
      u.val = b.1 → v.val = c.1 → G.Adj u v ∧ G.dist r v = G.dist r u + 1) :
    ∃ v, ∃ p : G.Walk ⟨a.1, ha⟩ v, p.support.map Fin.val = (a :: l).map Prod.fst ∧
      G.dist r v = G.dist r ⟨a.1, ha⟩ + p.length := by
  induction l generalizing a with
  | nil => exact ⟨_, .nil, rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨hs, hc⟩ := List.isChain_cons_cons.mp hc
    have h := hb b List.mem_cons_self
    obtain ⟨v, p, hp, hd⟩ := ih b h (fun c h => hb c (List.mem_cons_of_mem _ h)) hc
      (fun c h d k => he c (List.mem_cons_of_mem _ h) d (List.mem_cons_of_mem _ k))
    obtain ⟨hadj, hdist⟩ := he a (by simp) b (by simp) hs ⟨a.1, ha⟩ ⟨b.1, h⟩ rfl rfl
    exact ⟨v, .cons hadj p, by simp only [Walk.support_cons, List.map_cons, hp],
      by rw [Walk.length_cons, hd, hdist]; omega⟩

private theorem account {n : ℕ} {s : List ℕ} (hs : s.Nodup) {X : Finset (Fin n)}
    (h : ∀ a ∈ s, ∃ x ∈ X, x.val = a) :
    (X.filter fun x => x.val ∉ s).card + s.length = X.card := by
  have he : (X.filter fun x => x.val ∈ s).image Fin.val = s.toFinset := by
    ext a
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · intro ha
      obtain ⟨x, hx, rfl⟩ := h a ha
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩, rfl⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hs] at hc
  rw [← hc, add_comm]
  exact Finset.card_filter_add_card_filter_not _

private theorem sound {i : Instance} {c : Cert} (h : check i c) :
    WellFormed i ∧ RootedTreeStorageAssignmentFeasible i := by
  classical
  obtain ⟨hn, hw, hc, hb, hf, hi, ho, hk⟩ := h
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  let occurs (x : Fin i.1) (a : Entry) := ∃ l ∈ c.1, a ∈ l ∧ a.1 = x.val
  let label (x : Fin i.1) := if h : ∃ a, occurs x a then h.choose.2 else (0, 0)
  have lab (l) (hl : l ∈ c.1) (a) (ha : a ∈ l) (x : Fin i.1) (hx : x.val = a.1) :
      label x = a.2 := by
    have e : ∃ b, occurs x b := ⟨a, l, hl, ha, hx.symm⟩
    obtain ⟨m, hm, he, hv⟩ := e.choose_spec
    simpa only [label, dite_eq_left e] using hf m hm _ he l hl a ha (hv.trans hx)
  obtain ⟨G, r, ht, hg⟩ := extend (fun x => (label x).2)
    (fun x y => x.val = (label y).1 ∧ (label x).2 < (label y).2)
    (fun h => h.2) (fun h k => Fin.ext (h.1.trans k.1.symm))
  obtain ⟨hl, hc⟩ := List.forall₂_iff_get.mp hc
  let row (j : Fin i.2.1.length) := c.1[j.val]'(hl ▸ j.isLt)
  have rows (j : Fin i.2.1.length) : ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      p.support.map Fin.val = (row j).map Prod.fst ∧ G.dist r v = G.dist r u + p.length := by
    have hm : row j ∈ c.1 := List.getElem_mem _
    obtain ⟨hne, hu, hs⟩ := hb _ hm
    generalize row j = L at *
    obtain _ | ⟨a, l⟩ := L
    · contradiction
    obtain ⟨v, p, hp, he⟩ := realize G r a l (hu _ (by simp))
      (fun b h => hu _ (List.mem_cons_of_mem _ h)) hs (by
        intro b h d k hd x y hx hy
        apply hg
        rw [lab _ hm b h x hx, lab _ hm d k y hy, hx]
        exact hd)
    refine ⟨_, v, p, p.isPath_of_length_eq_dist ?_, hp, he⟩
    have := ht.connected.dist_triangle (u := r) (v := (⟨a.1, hu _ (by simp)⟩ : Fin i.1)) (w := v)
    have := dist_le p
    omega
  choose u v p hpath he hd using rows
  let X (j) := (p j).support.toFinset
  have inc (j : Fin i.2.1.length) (a) (ha : a ∈ i.2.1[j]) : ∃ x ∈ X j, x.val = a := by
    have hm : a ∈ (row j).map Prod.fst := List.mem_map.mpr (hc j j.isLt _ a ha)
    rw [← he, List.mem_map] at hm
    simpa only [X, List.mem_toFinset] using hm
  refine ⟨hw, X, fun j x hx => ?_, ?_, G, ht, r, fun j => ⟨_, _, p j, hpath j, rfl, hd j⟩⟩
  · obtain ⟨y, hy, hxy⟩ := inc j x hx
    exact Fin.ext hxy ▸ hy
  · have eq : List.ofFn row = c.1 := by
      apply List.ext_getElem
      · simp [hl]
      · intro j hj hk; simp [row]
    rw [← hi, ← ho, ← eq, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_fun_getElem] at hk
    apply Nat.le_of_add_le_add_right (b := ∑ j : Fin i.2.1.length, i.2.1[j].length)
    rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hk
    have hlen := congrArg List.length (he j)
    simp only [List.length_map] at hlen
    exact le_of_eq ((account (hw.1 _ (List.getElem_mem j.isLt)).1 (inc j)).trans
      ((List.toFinset_card_of_nodup (hpath j).support_nodup).trans hlen))

/-! ### Suppressing vertices absent from the input -/

section
variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem prefix_bound {r v : Fin n} (p : G.Walk r v) (x : Fin n) (h : x ∈ p.support) :
    G.dist r x ≤ p.length := by
  induction p using Walk.concatRec with
  | Hnil => simp at h; subst x; simp
  | @Hconcat u v w q e ih =>
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rw [Walk.length_concat]; exact Nat.le_succ_of_le (ih h)
    · exact dist_le _

private theorem compress (ht : G.IsTree) (active : Fin n → Bool) (r : Fin n) :
    ∃ f : Fin n → Entry, (∀ x, (f x).1 = x.val ∧ (f x).2.1 < n ∧ (f x).2.2 < n) ∧
      ∀ {u v} (p : G.Walk u v), G.dist r v = G.dist r u + p.length →
        ((p.support.filter active).map f).IsChain step := by
  classical
  choose path hp hd using ht.connected.exists_path_of_dist
  let parent (u x : Fin n) := (((path u x).support.filter active).dropLast.getLast?).getD u
  let f (u x : Fin n) : Entry := (x.val, (parent u x).val, G.dist u x)
  have chain {u v} (q : G.Walk u v) (hq : q.length = G.dist u v) :
      (q.support.filter active).IsChain (fun a b => step (f u a) (f u b)) := by
    induction q using Walk.concatRec with
    | @Hnil u => cases h : active u <;> simp [h]
    | @Hconcat u v w q e ih =>
      have he : q.length = G.dist u v := by
        have h1 := dist_le q
        have h2 := ht.connected.dist_triangle (u := u) (v := v) (w := w)
        rw [dist_eq_one_iff_adj.mpr e] at h2
        rw [Walk.length_concat] at hq
        omega
      specialize ih he
      rw [Walk.support_concat, List.filter_append]
      by_cases hw : active w = true
      · simp only [List.filter_cons_of_pos hw, List.filter_nil]
        refine List.isChain_append.mpr ⟨ih, .singleton _, ?_⟩
        intro x hx y hy
        change (q.support.filter active).getLast? = some x at hx
        have ey : w = y := Option.some.inj hy
        subst y
        have ep := (ht.existsUnique_path u w).unique (hp u w)
          ((q.concat e).isPath_of_length_eq_dist hq)
        have hx' : x ∈ q.support.filter active := List.mem_of_getLast? hx
        have hlt := prefix_bound q x (List.mem_filter.mp hx').1
        refine ⟨?_, ?_⟩
        · change x.val = (parent u w).val
          simp [parent, ep, Walk.support_concat, List.filter_append, hw, hx]
        · change G.dist u x < G.dist u w
          rw [← hq, Walk.length_concat]; omega
      · simpa [hw] using ih
  refine ⟨f r, fun x => ⟨rfl, (parent r x).isLt, ?_⟩, ?_⟩
  · have h := (hp r x).support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin, hd] at h
    exact h
  · intro u v p h
    rw [List.isChain_map]
    exact (chain ((path r u).append p) (by rw [Walk.length_append, hd, h])).suffix
      (((path r u).support_suffix_support_append p).filter active)

end

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : RootedTreeStorageAssignmentFeasible i) :
    ∃ ls : List Row, check i (ls, i.2.1.map List.length, ls.map List.length) ∧
      ls.length = i.2.1.length ∧ ∀ l ∈ ls, l.length ≤ i.2.1.flatten.length + 1 ∧
        ∀ a ∈ l, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.2.2 < i.1 := by
  classical
  obtain ⟨X, hX, hk, G, ht, r, h⟩ := hf
  choose u v p hp he hd using h
  let active (x : Fin i.1) := decide (x.val ∈ i.2.1.flatten)
  obtain ⟨f, hlabel, hchain⟩ := compress ht active r
  let keep (j) := (p j).support.filter active
  -- Empty input sets may still cost one vertex.
  let vs (j) := if keep j = [] then [r] else keep j
  let row (j) := (vs j).map f
  have ne (j) : vs j ≠ [] := by by_cases h : keep j = [] <;> simp [vs, h]
  have inc (j : Fin i.2.1.length) (a) (ha : a ∈ i.2.1[j]) : ∃ x ∈ X j, x.val = a := by
    let x : Fin i.1 := ⟨a, (hw.1 _ (List.getElem_mem j.isLt)).2 a ha⟩
    exact ⟨x, hX j x ha, rfl⟩
  have cov (j) : covers i.2.1[j] (row j) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := inc j a ha
    have hmem : x ∈ keep j := List.mem_filter.mpr ⟨List.mem_toFinset.mp ((he j).symm ▸ hx),
      decide_eq_true (List.mem_flatten.mpr ⟨_, List.getElem_mem j.isLt, ha⟩)⟩
    have hne : keep j ≠ [] := List.ne_nil_of_mem hmem
    exact ⟨f x, List.mem_map_of_mem (by simpa [vs, hne] using hmem), (hlabel x).1⟩
  have short (j) : (row j).length ≤ i.2.1.flatten.length + 1 := by
    rw [show row j = (vs j).map f from rfl, List.length_map]
    unfold vs
    split
    · simp
    · have hn := ((hp j).support_nodup.filter active).map Fin.val_injective
      have hs : (keep j).map Fin.val ⊆ i.2.1.flatten := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      simpa [keep] using Nat.le_succ_of_le (hn.length_le_of_subset hs)
  have members {l} (hl : l ∈ List.ofFn row) {a} (ha : a ∈ l) : ∃ x, f x = a := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨x, rfl⟩
  have bounds {l} (hl : l ∈ List.ofFn row) {a} (ha : a ∈ l) :
      a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.2.2 < i.1 := by
    obtain ⟨x, rfl⟩ := members hl ha
    exact ⟨by rw [(hlabel x).1]; exact x.isLt, (hlabel x).2⟩
  refine ⟨List.ofFn row, ⟨Nat.zero_lt_of_lt r.isLt, hw, ?_, ?_, ?_, rfl, rfl, ?_⟩,
    List.length_ofFn, fun l hl => ⟨?_, fun _ h => bounds hl h⟩⟩
  · refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm, fun j hj _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact cov ⟨j, hj⟩
  · intro l hl
    refine ⟨?_, fun _ h => (bounds hl h).1, ?_⟩ <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    · simpa [row] using ne j
    · unfold row vs
      split
      · simp
      · exact hchain _ (hd j)
  · intro l hl a ha m hm b hb hab
    obtain ⟨x, rfl⟩ := members hl ha
    obtain ⟨y, rfl⟩ := members hm hb
    rw [(hlabel x).1, (hlabel y).1] at hab
    rw [Fin.ext hab]
  · simp only [List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_fun_getElem]
    refine le_trans ?_ (Nat.add_le_add_right hk _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc := account (hw.1 _ (List.getElem_mem j.isLt)).1 (inc j)
    change (row j).length ≤ _
    refine le_trans (b := (X j).card) ?_ hc.ge
    rw [← he, List.toFinset_card_of_nodup (hp j).support_nodup]
    simp only [row, List.length_map, vs]
    split
    · simp [Walk.length_support]
    · exact List.length_filter_le _ _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact short j

/-! ### Certificate size for any successful input decoding -/

private abbrev Bits := List Bool

private def bound {R : Type} [Semiring R] (n : R) :=
  let lengths := (n + 2) * (2 * (n + 2) + 1)
  let entries := (n + 1) * (2 * (5 * (n + 1) + 2) + 1)
  2 * (n * (2 * entries + 1)) + 1 + (2 * lengths + 1 + lengths)

private theorem short_cert {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : RootedTreeStorageAssignmentFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ bound x.length := by
  obtain ⟨ls, hc, hl, hb⟩ := complete hw hf
  refine ⟨_, hc, ?_⟩
  have hn : i.1.size ≤ x.length + 1 ∧ i.2.1.flatten.length ≤ x.length := by
    obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hx
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts ht
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hu
    have hd : decodeNat s = i.1 := Option.some.inj hs
    have := size_decodeNat_le s
    rw [hd] at this
    simp only [List.length_flatten, List.length_append, length_delimit]
    exact ⟨by omega, h.trans (by omega)⟩
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hs (l) (h : l ∈ ls) : (bitEncode l).length ≤
      (x.length + 1) * (2 * (5 * (x.length + 1) + 2) + 1) := by
    refine (length_encode_list_le l _ ?_).trans (Nat.mul_le_mul_right _ ((hb l h).1.trans
      (Nat.succ_le_succ hn.2)))
    intro a ha
    obtain ⟨ha, hp, hd⟩ := (hb l h).2 a ha
    have hv := Nat.size_le_size ha.le
    have hu := Nat.size_le_size hp.le
    have ht := Nat.size_le_size hd.le
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hls := length_encode_list_le ls _ hs
  rw [hl] at hls
  have hi := bounded_nat_list_encode_length_le (i.2.1.map List.length) (x.length + 2)
    (by rw [List.length_map]; omega) (by
      intro a ha
      obtain ⟨l, he, rfl⟩ := List.mem_map.mp ha
      have h := (List.sublist_flatten_of_mem he).length_le
      omega)
  have ho := bounded_nat_list_encode_length_le (ls.map List.length) (x.length + 2)
    (by rw [List.length_map]; omega) (by
      intro a ha
      obtain ⟨l, he, rfl⟩ := List.mem_map.mp ha
      have := (hb l he).1
      omega)
  change (delimit (bitEncode ls) ++ (delimit (bitEncode (i.2.1.map List.length)) ++
    bitEncode (ls.map List.length))).length ≤ _
  simp only [List.length_append, length_delimit, bound]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (hls.trans (Nat.mul_le_mul_right _ hm))) _) (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _) ho)

/-! ### Checking noncanonical frames -/

private theorem all_iff {α : Type} [BitstringEncoding α] {s c : Bits} {l : List α}
    (h : bitDecode s = some l) {p : Bits → Bits → Bool} {Q : α → Prop}
    (hp : ∀ t a, bitDecode t = some a → (p c t = true ↔ Q a)) :
    allF p c s = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun t a ht =>
    Bool.eq_iff_iff.mpr ((hp t a ht).trans (by simp)))]
  simp

private theorem two_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t c : Bits} {l : List α} {m : List β} (h : bitDecode s = some l)
    (k : bitDecode t = some m) {p : Bits → Bits → Bits → Bool} {Q : α → β → Prop}
    (hp : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (p c u v = true ↔ Q a b)) :
    all2 p c s t = true ↔ List.Forall₂ Q l m := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) h k (fun u v a b ha hb =>
    Bool.eq_iff_iff.mpr ((hp u v a b ha hb).trans (by simp))), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private def nameOf (a : Bits) := decodeNat (firstFrame a)
private def prev (a : Bits) := decodeNat (firstFrame (afterFrame a))
private def rankOf (a : Bits) := decodeNat (afterFrame (afterFrame a))

private theorem fields {t : Bits} {a : Entry} (ha : bitDecode t = some a) :
    nameOf t = a.1 ∧ prev t = a.2.1 ∧ rankOf t = a.2.2 := by
  obtain ⟨hx, hr⟩ := decode_pair_fields ha
  obtain ⟨hy, hz⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hx, Option.some.inj hy, Option.some.inj hz⟩

private def matchAll (n s l : Bits) :=
  (bitDecode (α := List ℕ) s).any (fun S => decide S.Nodup) &&
    allF (fun c x => decide (decodeNat x < nameOf c) &&
      anyF (fun y a => decide (nameOf a = decodeNat y)) x (afterFrame c)) (delimit n ++ l) s

private theorem matchAll_iff {n s l : Bits} {S : List ℕ} {L : Row}
    (hs : bitDecode s = some S) (hl : bitDecode l = some L) :
    matchAll n s l = true ↔ S.Nodup ∧ ∀ x ∈ S, x < decodeNat n ∧ ∃ a ∈ L, a.1 = x := by
  simp only [matchAll, hs, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => all_iff hs ?_
  intro t x hx
  have ht : decodeNat t = x := Option.some.inj hx
  simp only [nameOf, firstFrame_delimit, afterFrame_delimit, ht, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [anyF_decode (Q := fun a => decide (a.1 = x)) hl (fun b a hb => by
    simp only [ht, show decodeNat (firstFrame b) = a.1 from (fields hb).1])]
  simp

private def nextOk (n a b : Bits) :=
  decide (nameOf b = decodeNat n) || (decide (nameOf a = prev b) && decide (rankOf a < rankOf b))

private def pathOk (n l : Bits) :=
  !frameCountEq [] l && allF (fun m a => decide (nameOf a < decodeNat m)) n l &&
    all2 nextOk n l (afterFrame (l ++ delimit (delimit n ++ delimit [])))

private theorem shift {l : Bits} {L : Row} (hl : bitDecode l = some L) (n : Bits) :
    bitDecode (afterFrame (l ++ delimit (delimit n ++ delimit []))) =
      some (L ++ [(decodeNat n, 0, 0)]).tail := by
  obtain ⟨bs, rfl, hm⟩ := (KAnonymity.bitDecode_list_iff l L).mp hl
  let marker := delimit n ++ delimit []
  have ha : bitDecode marker = some ((decodeNat n, 0, 0) : Entry) := by
    have inner : bitDecode (delimit []) = some ((0, 0) : ℕ × ℕ) := rfl
    unfold marker
    rw [KAnonymity.bitDecode_pair, inner]
    rfl
  refine (KAnonymity.bitDecode_list_iff _ _).mpr ⟨(bs ++ [marker]).tail, ?_, ?_⟩
  · cases bs with
    | nil => simpa [marker] using afterFrame_delimit marker []
    | cons a bs => simp [List.flatten_append, marker]
  · cases hm with
    | nil => exact .nil
    | cons _ hm => exact List.rel_append hm (List.Forall₂.cons ha .nil)

private theorem pathOk_iff {l : Bits} {L : Row} (hl : bitDecode l = some L) (n : Bits) :
    pathOk n l = true ↔ L ≠ [] ∧ (∀ a ∈ L, a.1 < decodeNat n) ∧ L.IsChain step := by
  let R (a b : Entry) := b.1 = decodeNat n ∨ step a b
  have test := two_iff (p := nextOk) (Q := R) (c := n) hl (shift hl n) (by
    intro s t a b hs ht
    simp [nextOk, R, step, (fields hs).1, (fields ht).1, (fields ht).2.1,
      (fields hs).2.2, (fields ht).2.2])
  have bounds := all_iff (p := fun m a => decide (nameOf a < decodeNat m)) (c := n)
    (Q := fun a => a.1 < decodeNat n) hl (fun _ _ h => by simp [(fields h).1])
  simp only [pathOk, Bool.and_eq_true, frameCountEq_decode hl, Bool.not_eq_true',
    decide_eq_false_iff_not, show decodeNat [] = 0 from rfl, List.length_eq_zero_iff,
    bounds, test, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  let z : Entry := (decodeNat n, 0, 0)
  have he : (L ++ [z]).IsChain R ↔ List.Forall₂ R L (L ++ [z]).tail := by
    rw [List.isChain_iff_forall₂, List.dropLast_concat]
  rw [← he, List.isChain_append]
  have stop : ∀ x ∈ L.getLast?, ∀ y ∈ [z].head?, R x y := by
    intro x _ y hy
    exact Or.inl (congrArg Prod.fst (Option.some.inj hy).symm)
  rw [and_iff_left ⟨.singleton _, stop⟩]
  clear test bounds hl
  suffices ∀ m : Row, (∀ a ∈ m, a.1 < decodeNat n) → (m.IsChain R ↔ m.IsChain step) from
    this L h
  intro m hm
  induction m with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons, List.isChain_cons_cons, ih (fun _ k => hm _ (by simp [k]))]
      simp only [R, (hm b (by simp)).ne, false_or]

private def agrees (a b : Bits) :=
  !decide (nameOf a = nameOf b) || (decide (prev a = prev b) && decide (rankOf a = rankOf b))

private def uniform (ls : Bits) :=
  allF (fun rows l => allF (fun rs a => allF (fun b m => allF agrees b m) a rs) rows l) ls ls

private theorem uniform_iff {s : Bits} {ls : List Row} (hs : bitDecode s = some ls) :
    uniform s = true ↔ consistent ls := by
  unfold uniform consistent
  refine all_iff hs fun l L hl => all_iff hl fun a A ha =>
    all_iff hs fun m M hm => all_iff hm fun b B hb => ?_
  simp only [agrees, (fields ha).1, (fields hb).1, (fields ha).2.1, (fields hb).2.1,
    (fields ha).2.2, (fields hb).2.2, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, ← Prod.ext_iff]
  tauto

private def lengths (xs ns : Bits) := all2 (fun _ x d => frameCountEq d x) [] xs ns

private theorem lengths_iff {α : Type} [BitstringEncoding α] {xs ns : Bits} {L : List (List α)}
    {N : List ℕ} (h : bitDecode xs = some L) (k : bitDecode ns = some N) :
    lengths xs ns = true ↔ L.map List.length = N := by
  unfold lengths
  refine (two_iff h k (Q := fun l n => l.length = n) ?_).trans ?_
  · intro s t a b ha hb
    rw [frameCountEq_decode ha, decide_eq_true_eq, show decodeNat t = b from Option.some.inj hb]
  · clear h k
    induction L generalizing N with
    | nil => cases N <;> simp
    | cons a l ih => cases N <;> simp [ih]

private def total (ns : Bits) := firstFrame (Partition.reduceToSubsetSum ns)

private theorem total_eq {ns : Bits} {N : List ℕ} (h : bitDecode ns = some N) :
    decodeNat (total ns) = N.sum := by
  simp only [total, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit]
  exact Option.some.inj (bitDecode_bitEncode N.sum)

private def raw (x w : Bits) :=
  let n := firstFrame x
  let ss := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let ls := firstFrame w
  let ds := firstFrame (afterFrame w)
  let es := afterFrame (afterFrame w)
  decide (0 < decodeNat n) && decide (0 < decodeNat k) && all2 matchAll n ss ls &&
    allF pathOk n ls && uniform ls && lengths ss ds && lengths ls es &&
    !decide (decodeNat (encodeNat (decodeNat k + decodeNat (total ds))) < decodeNat (total es))

private theorem raw_iff {x w : Bits} {i : Instance} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : raw x w = true ↔ check i c := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields ht
  obtain ⟨hl, hu⟩ := decode_pair_fields hw
  obtain ⟨hd, he⟩ := decode_pair_fields hu
  have n : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have k : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have paths := all_iff (p := pathOk) (c := firstFrame x) hl
    (Q := fun l => l ≠ [] ∧ (∀ a ∈ l, a.1 < i.1) ∧ l.IsChain step)
    (fun _ _ h => by rw [pathOk_iff h, n])
  let valid (s : List ℕ) := s.Nodup ∧ ∀ a ∈ s, a < i.1
  have pairs := two_iff (p := matchAll) (c := firstFrame x) hs hl
    (Q := fun s l => valid s ∧ covers s l) (by
      intro _ _ s l h h'
      rw [matchAll_iff h h', n]
      simp only [valid, covers, forall_and, and_assoc])
  have split (ss : List (List ℕ)) (ls : List Row) :
      List.Forall₂ (fun s l => valid s ∧ covers s l) ss ls ↔
      (∀ s ∈ ss, valid s) ∧ List.Forall₂ covers ss ls := by
    induction ss generalizing ls with
    | nil => cases ls <;> simp
    | cons a as ih => cases ls <;> simp [ih]; tauto
  simp only [raw, check, WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, decode_encodeNat, total_eq hd, total_eq he,
    n, k, paths, pairs, split, valid, uniform_iff hl, lengths_iff hs hd, lengths_iff hl he, not_lt]
  tauto

/-! ### Polynomial time on the actual encodings -/

private theorem polyMatch : IsPolyTime fun s =>
    matchAll (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have member := polyAnyF (P := fun y b => decide (nameOf b = decodeNat y))
    (polyNatEq (a.comp f) f) a (f.comp a)
  exact combine Bool.and (BanksWinner.polyNodupNat (a.comp f))
    (polyAllF (P := fun c x => decide (decodeNat x < nameOf c) &&
      anyF (fun y b => decide (nameOf b = decodeNat y)) x (afterFrame c))
      (combine Bool.and (polyNatLt a (f.comp f)) member) (polyPack f (a.comp a)) (a.comp f))

private theorem polyPath : IsPolyTime fun s => pathOk (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := a.comp f
  have y := a.comp a
  have edge : IsPolyTime fun s =>
      nextOk (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (y.comp f) f) (combine Bool.and
      (polyNatEq (x.comp f) ((y.comp a).comp f))
      (polyNatLt ((x.comp a).comp a) ((y.comp a).comp a)))
  have tail := (polyAppend a ((polyPack f (polyConst (delimit []))).comp polyDelimit)).comp a
  exact combine Bool.and (combine Bool.and (polyNotB (polyFrameCountEq (polyConst []) a))
    (polyAllF (P := fun m b => decide (nameOf b < decodeNat m)) (polyNatLt (a.comp f) f) f a))
    (polyAll2 edge f a tail)

private theorem polyUniform {ls : Bits → Bits} (hl : IsPolyTime ls) :
    IsPolyTime fun s => uniform (ls s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have eq : IsPolyTime fun s => agrees (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (f.comp f) (a.comp f))) (combine Bool.and
      (polyNatEq ((f.comp a).comp f) ((a.comp a).comp f))
      (polyNatEq ((f.comp a).comp a) ((a.comp a).comp a)))
  have inner := polyAllF (P := fun b m => allF agrees b m) (polyAllF eq f a) a f
  have outer := polyAllF (P := fun rs b => allF (fun d m => allF agrees d m) b rs) inner f a
  exact polyAllF (P := fun rows l =>
    allF (fun rs b => allF (fun d m => allF agrees d m) b rs) rows l) outer hl hl

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := hx.comp f
  have ss := (hx.comp a).comp f
  have k := (hx.comp a).comp a
  have ls := hw.comp f
  have ds := (hw.comp a).comp f
  have es := (hw.comp a).comp a
  have count {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => lengths (u s) (v s) :=
    polyAll2 (P := fun _ b d => frameCountEq d b) (polyFrameCountEq (a.comp a) (a.comp f))
      (polyConst []) hu hv
  have tot : IsPolyTime total := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp f
  have pos := combine Bool.and (polyNatLt (polyConst []) n) (polyNatLt (polyConst []) k)
  have rows := combine Bool.and (combine Bool.and pos (polyAll2 polyMatch n ss ls))
    (polyAllF polyPath n ls)
  have lens := combine Bool.and (combine Bool.and (combine Bool.and rows (polyUniform ls))
    (count ss ds)) (count ls es)
  exact combine Bool.and lens (polyNotB (polyNatLt (polyEncodeAdd k (ds.comp tot)) (es.comp tot)))

private def verify (z : Bits × Bits) :=
  (bitDecode (α := Instance) z.1).isSome && (bitDecode (α := Cert) z.2).isSome && raw z.1 z.2

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have inst : PolyDecodable Instance := polyDecodable_prod n (polyDecodable_prod
    (polyDecodable_list l) n)
  have row : PolyDecodable Row := polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))
  have cert : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list row)
    (polyDecodable_prod l l)
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyRaw x w)) ?_
  rintro ⟨s, t⟩
  have e : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **ROOTED TREE STORAGE ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rootedTreeStorageAssignment_mem_NP :
    rootedTreeStorageAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [rootedTreeStorageAssignmentDec, hx, verify]
  | some i =>
    simp only [rootedTreeStorageAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := short_cert hx hw hf
      refine ⟨bitEncode c, by simpa [bound] using hs, ?_⟩
      simpa [verify, hx, bitDecode_bitEncode] using (raw_iff hx (bitDecode_bitEncode c)).mpr hc
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((raw_iff hx hw).mp (Bool.and_eq_true_iff.mp h).2)

end MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment
