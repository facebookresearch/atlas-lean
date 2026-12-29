/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.Emit
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The emitted edges are the edges of the guarded join

For a formula whose clauses all have three literals, the emitted list consists exactly of the
edges of the guarded join of 53 copies of the formula graph, each listed once with its guard or
guarded end first, under the numbering `vertexEquiv`.

We enumerate occurrences in increasing label order. On each variable, the cyclic successor
then agrees with `follows`. Each occurrence contributes 848 fixed edges and at most one
cycle link per copy, as well as four guard edges for each of its 220 guarded vertices.
We exhibit every oriented edge in the list. Their number attains this length bound, so the
list has neither extra edges nor repetitions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL Internal.Gadget

namespace Internal.Reduction

variable {m : ℕ}

private def label (o : Occ m) := 3 * o.1.val + o.2.val

private def ordered (m : ℕ) : List (Occ m) :=
  (List.finRange m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]

private theorem mem_ordered (o : Occ m) : o ∈ ordered m := by
  rcases o with ⟨j, k⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  fin_cases k <;> simp

private theorem length_ordered (m : ℕ) : (ordered m).length = 3 * m := by
  simp [ordered, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem ordered_lt (m : ℕ) : (ordered m).Pairwise (fun p q => label p < label q) := by
  rw [ordered, List.pairwise_flatMap]
  constructor
  · intro j _
    simp [List.pairwise_cons, label]
  · have h : (List.finRange m).Pairwise (fun i j => i.val < j.val) := by
      rw [List.pairwise_iff_getElem]
      simp
    refine h.imp fun {i j} hij p hp q hq => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp only [label] <;> omega

private theorem label_inj : Function.Injective (label (m := m)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  simp only [label] at h
  have hi : i.val = j.val := by omega
  have hk : k.val = l.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hk)

private theorem clauses_eq {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3) : clauses φ = φ := by
  have h : [] ∉ φ := fun he => by simpa using hw [] he
  exact ite_eq_right h

private theorem enumerate {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3) {α : Type}
    (f : (ℕ × Bool) → ℕ → ℕ → α) :
    (φ.zipIdx.flatMap fun cj => cj.1.zipIdx.map fun lk => f lk.1 cj.2 lk.2) =
      (ordered (clauses φ).length).map fun o => f (literal φ o) o.1.val o.2.val := by
  have hz : φ.zipIdx = (List.finRange (clauses φ).length).map fun j =>
      ((clauses φ).get j, j.val) := by
    conv_lhs => rw [← clauses_eq hw]
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  rw [hz, List.flatMap_map, ordered, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  have hall : ∀ c ∈ clauses φ, c.length = 3 := by rwa [clauses_eq hw]
  have h := hall _ (List.get_mem (clauses φ) j)
  change ((clauses φ).get j).zipIdx.map (fun lk => f lk.1 j.val lk.2) =
    [f (literal φ (j, 0)) j.val 0, f (literal φ (j, 1)) j.val 1,
      f (literal φ (j, 2)) j.val 2]
  dsimp only [literal]
  generalize (clauses φ).get j = c at h ⊢
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | t⟩⟩⟩ <;> first | rfl | simp at h

private theorem occs_map {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3) :
    occs φ = (ordered (clauses φ).length).map fun o => (literal φ o, label o) :=
  enumerate hw fun a j k => (a, 3 * j + k)

private theorem occList_map {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3) :
    occList φ = (ordered (clauses φ).length).map fun o => (o.1.val, o.2.val, (literal φ o).2) :=
  enumerate hw fun a j k => (j, k, a.2)

private theorem mem_variable (lit : Occ m → ℕ × Bool) (x : ℕ) (o : Occ m) :
    o ∈ occurrences lit x ↔ (lit o).1 = x := by
  change o ∈ (ordered m).filter _ ↔ _
  simp [mem_ordered]

private theorem inside_zero {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3) (x lo hi : ℕ) :
    inside (occs φ) x lo hi = 0 ↔
      ∀ r ∈ occurrences (literal φ) x, lo ≤ label r → hi ≤ label r := by
  simp only [inside, occs_map hw, List.countP_eq_zero, List.forall_mem_map, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, mem_variable,
    mem_ordered, true_implies, not_and, and_imp]

-- In an increasing list, the cyclic successor is the least larger element, or the minimum.
private theorem successor_iff {l : List (Occ m)}
    (hlt : l.Pairwise fun p q => label p < label q) {p q : Occ m} (hp : p ∈ l) (hq : q ∈ l)
    {last : Prop} [Decidable last] (hlast : last ↔ ∀ r ∈ l, label r ≤ label p) :
    l.formPerm p = q ↔ if last then ∀ r ∈ l, label q ≤ label r
      else label p < label q ∧ ∀ r ∈ l, label p + 1 ≤ label r → label q ≤ label r := by
  have nd : l.Nodup := hlt.imp fun {_ _} h e => h.ne (congrArg label e)
  have ord := List.pairwise_iff_getElem.mp hlt
  have le {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : i ≤ j) :
      label l[i] ≤ label l[j] := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ord i j hi hj h).le
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  by_cases hn : i + 1 < l.length
  · have hnl : ¬ last := fun h => (ord i (i+1) hi hn (by omega)).not_ge
      (hlast.mp h _ (List.getElem_mem hn))
    rw [List.formPerm_apply_lt_getElem l nd i hn, ite_eq_right hnl]
    have lt := ord i (i+1) hi hn (by omega)
    have least (r) (hr : r ∈ l) (h : label l[i] + 1 ≤ label r) : label l[i+1] ≤ label r := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      apply le hn hj
      by_contra! hji
      exact (Nat.lt_of_succ_le h).not_ge (le hj hi (by omega))
    constructor
    · rintro rfl
      exact ⟨lt, least⟩
    · rintro ⟨h, hmin⟩
      exact label_inj (le_antisymm (least _ hq h) (hmin _ (List.getElem_mem hn) lt))
  · have hl : last := by
      apply hlast.mpr
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact le hj hi (by omega)
    have h0 : 0 < l.length := by omega
    have e : l.formPerm l[i] = l[0] := by
      rw [List.formPerm_apply_getElem l nd i hi]
      congr 1
      rw [show i + 1 = l.length by omega, Nat.mod_self]
    rw [e, ite_eq_left hl]
    have least (r) (hr : r ∈ l) : label l[0] ≤ label r := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact le h0 hj (Nat.zero_le _)
    constructor
    · rintro rfl
      exact least
    · exact fun h => label_inj (le_antisymm (least q hq) (h _ (List.getElem_mem h0)))

/-- The first switch follows the third switch of the preceding occurrence of its variable. -/
private theorem prevSwitch_iff_follows (φ : CNF) (hw : ∀ c ∈ φ, c.length = 3)
    (o p : Occ (clauses φ).length) :
    prevSwitch (literal φ) (o, 0) = (p, 2) ↔
      follows (occs φ) (literal φ p, 3 * p.1.val + p.2.val)
        (literal φ o, 3 * o.1.val + o.2.val) = true := by
  let x := (literal φ o).1
  let l := occurrences (literal φ) x
  have ho : o ∈ l := (mem_variable _ _ _).mpr rfl
  have hlt : l.Pairwise (fun p q => label p < label q) :=
    List.Pairwise.filter _ (ordered_lt _)
  change (l.formPerm.symm o, (2 : Fin 3)) = (p, 2) ↔
    follows (occs φ) (literal φ p, label p) (literal φ o, label o) = true
  rw [Prod.mk.injEq, and_iff_left rfl, Equiv.symm_apply_eq, eq_comm]
  by_cases he : x = (literal φ p).1
  · have hp : p ∈ l := (mem_variable _ _ _).mpr he.symm
    have last : inside (occs φ) x (label p + 1) (occs φ).length = 0 ↔
        ∀ r ∈ l, label r ≤ label p := by
      rw [inside_zero hw]
      have len : (occs φ).length = 3 * (clauses φ).length := by
        rw [occs_map hw, List.length_map, length_ordered]
      constructor
      · intro h r hr
        by_contra! hgr
        have hb := h r hr hgr
        unfold label at hb
        omega
      · intro h r hr hgr
        exact absurd (h r hr) (Nat.not_le_of_gt hgr)
    rw [successor_iff hlt hp ho last]
    simp only [follows, ← he, show (literal φ o).1 = x from rfl, decide_true, Bool.true_and]
    split <;> simp [inside_zero hw, l]
  · have hn : l.formPerm p ≠ o := by
      intro e
      have hp := l.formPerm_mem_iff_mem.mp (e.symm ▸ ho : l.formPerm p ∈ l)
      exact he ((mem_variable _ _ _).mp hp).symm
    simp [hn, follows, show (literal φ o).1 ≠ (literal φ p).1 from he]

/-! ### Length of the output -/

private theorem flat_length_le {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    omega

private theorem single_link {α β : Type} {l : List α} (hd : l.Nodup)
    (P : α → Bool) (f : α → β) (h : ∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) :
    (l.flatMap fun a => if P a then [f a] else []).length ≤ 1 := by
  classical
  have e : (l.flatMap fun a => if P a then [f a] else []) = (l.filter P).map f := by
    clear h hd
    induction l with
    | nil => rfl
    | cons a l ih => cases ha : P a <;> simp [List.flatMap_cons, ha, ih]
  rw [e, List.length_map, ← List.toFinset_card_of_nodup (hd.filter P)]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [List.mem_toFinset, List.mem_filter] at ha hb
  exact h a ha.1 b hb.1 ha.2 hb.2

private theorem link_unique {φ : CNF} (hw : ∀ c ∈ φ, c.length = 3)
    (p q r : Occ (clauses φ).length)
    (hq : follows (occs φ) (literal φ p, label p) (literal φ q, label q))
    (hr : follows (occs φ) (literal φ p, label p) (literal φ r, label r)) : q = r := by
  have next (a : Occ (clauses φ).length)
      (ha : follows (occs φ) (literal φ p, label p) (literal φ a, label a)) :
      a = (occurrences (literal φ) (literal φ p).1).formPerm p := by
    have he : (literal φ a).1 = (literal φ p).1 := by
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    have h := (prevSwitch_iff_follows φ hw a p).mpr ha
    simp only [prevSwitch, ite_true, Prod.mk.injEq, and_true, he, Equiv.symm_apply_eq] at h
    exact h
  exact (next q hq).trans (next r hr).symm

private theorem occ_length (B M j k : ℕ) (s : Bool) : (occEdges B M j k s).length = 848 := by
  have ht : pinTable.length = 92 := by decide
  simp only [occEdges, fixEdges, limPins, conPins, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_map, ht, List.length_cons, List.length_nil]

private theorem length_bound (φ : CNF) (hw : ∀ c ∈ φ, c.length = 3) :
    (edges φ).length ≤ 53 * (1729 * (3 * (clauses φ).length)) := by
  have len := congrArg List.length (occList_map hw)
  rw [List.length_map, length_ordered] at len
  have len' := congrArg List.length (occs_map hw)
  rw [List.length_map, length_ordered] at len'
  have hm := congrArg List.length (clauses_eq hw)
  unfold edges
  dsimp only
  refine (flat_length_le _ _ (1729 * (3 * (clauses φ).length)) ?_).trans_eq (by
    rw [List.length_range])
  intro c _
  rw [List.length_append, List.length_append]
  refine (Nat.add_le_add (Nat.add_le_add (flat_length_le _ _ 848 ?_)
    (flat_length_le _ _ 1 ?_)) (flat_length_le _ _ 4 ?_)).trans ?_
  · intro q _; exact (occ_length _ _ _ _ _).le
  · intro p hp
    rw [occs_map hw] at hp
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hp
    conv_lhs => arg 1; arg 2; rw [occs_map hw]
    rw [List.flatMap_map]
    have nd : (ordered (clauses φ).length).Nodup :=
      (ordered_lt _).imp fun {_ _} h e => h.ne (congrArg label e)
    exact single_link nd (fun q => follows (occs φ) (literal φ o, label o)
      (literal φ q, label q)) (fun q => (c * (1302 * φ.length) + 3 * label o + 2,
        c * (1302 * φ.length) + 220 * (3 * φ.length) + 3 * label q))
      fun a _ b _ => link_unique hw o a b
  · intro a _; simp
  · rw [List.length_range]
    omega

/-! ### Offsets in the vertex numbering -/

private def limIdx : Limited m → ℕ
  | .inl (o, t) => 3 * label o + t.val
  | .inr (o, i) => 3 * (3 * m) + 2 * label o + i.val

private def conIdx : Connector m → ℕ
  | .inl (o, i) => 2 * label o + i.val
  | .inr (o, i) => 2 * (3 * m) + 2 * label o + i.val

private def pinIdx : Pin m → ℕ
  | .inl a => limIdx a
  | .inr z => 5 * (3 * m) + conIdx z

private def aIdx : A m → ℕ
  | .inl a => limIdx a
  | .inr (.inl (o, i)) => 5 * (3 * m) + 2 * label o + i.val
  | .inr (.inr (.inl (o, i))) => 7 * (3 * m) + 2 * label o + i.val
  | .inr (.inr (.inr (.inl (a, j)))) => 9 * (3 * m) + 23 * limIdx a + j.val
  | .inr (.inr (.inr (.inr (z, j)))) => 124 * (3 * m) + 24 * conIdx z + j.val

private def uIdx : U m → ℕ
  | .inl (o, t) => 3 * label o + t.val
  | .inr (.inl z) => 3 * (3 * m) + conIdx z
  | .inr (.inr (p, i)) => 7 * (3 * m) + 23 * pinIdx p + i.val

private abbrev Vertex (m : ℕ) := (Fin 53 × (A m ⊕ U m)) ⊕ Fin 4

private def num (v : Vertex m) : ℕ := (vertexEquiv m v).val

private theorem num_guard (g : Fin 4) :
    num (m := m) (.inr g) = 53 * (1302 * m) + g.val := by
  simp [num, vertexEquiv]

private theorem num_a (c : Fin 53) (a : A m) :
    num (.inl (c, .inl a)) = c.val * (1302 * m) + aIdx a := by
  rcases a with (⟨o, t⟩ | ⟨o, i⟩) | ⟨o, i⟩ | ⟨o, i⟩ | ⟨⟨o, t⟩ | ⟨o, i⟩, j⟩ |
    ⟨⟨o, i⟩ | ⟨o, i⟩, j⟩ <;>
    simp [num, vertexEquiv, aIdx, limIdx, conIdx, label] <;> ring

private theorem num_u (c : Fin 53) (u : U m) :
    num (.inl (c, .inr u)) = c.val * (1302 * m) + 220 * (3 * m) + uIdx u := by
  rcases u with ⟨o, t⟩ | (⟨o, i⟩ | ⟨o, i⟩) |
    ⟨(⟨o, t⟩ | ⟨o, i⟩) | (⟨o, i⟩ | ⟨o, i⟩), j⟩ <;>
    simp [num, vertexEquiv, uIdx, pinIdx, limIdx, conIdx, label] <;> ring

/-! ### Every oriented edge occurs in the list -/

private theorem from_occurrence {φ : CNF} (hw : ∀ d ∈ φ, d.length = 3) (c : Fin 53)
    (o : Occ (clauses φ).length) {e : ℕ × ℕ}
    (he : e ∈ occEdges (c.val * (1302 * (clauses φ).length)) (3 * (clauses φ).length)
      o.1.val o.2.val (literal φ o).2) : e ∈ edges φ := by
  refine List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(o.1.val, o.2.val, (literal φ o).2), ?_, ?_⟩))⟩
  · rw [occList_map hw]
    exact List.mem_map.mpr ⟨o, mem_ordered _, rfl⟩
  · rw [← congrArg List.length (clauses_eq hw)]
    exact he

private theorem from_cycle {φ : CNF} (hw : ∀ d ∈ φ, d.length = 3) (c : Fin 53)
    (p o : Occ (clauses φ).length) (h : prevSwitch (literal φ) (o, 0) = (p, 2)) :
    (num (.inl (c, .inl (.inl (.inl (p, 2))))), num (.inl (c, .inr (.inl (o, 0))))) ∈ edges φ := by
  have mem (z : Occ (clauses φ).length) : (literal φ z, label z) ∈ occs φ := by
    rw [occs_map hw]
    exact List.mem_map.mpr ⟨z, mem_ordered _, rfl⟩
  have hf : follows (occs φ) (literal φ p, label p) (literal φ o, label o) = true :=
    (prevSwitch_iff_follows φ hw o p).mp h
  refine List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, mem p, List.mem_flatMap.mpr ⟨_, mem o, ?_⟩⟩))⟩
  simp only [hf, ite_true, List.mem_singleton, num_a, num_u, aIdx, uIdx, limIdx,
    congrArg List.length (clauses_eq hw), Fin.val_zero, Nat.add_zero, Nat.add_assoc]
  rfl

private theorem switch_local (lit : Occ m → ℕ × Bool) (B : ℕ) (o : Occ m) (t : Fin 3)
    (a : A m) (ha : a ∈ neighbors lit (.inl (o, t)))
    (hne : ¬ (t = 0 ∧ a = .inl (.inl (prevSwitch lit (o, t))))) :
    (B + aIdx a, B + 220 * (3 * m) + uIdx (.inl (o, t))) ∈
      occEdges B (3 * m) o.1.val o.2.val (lit o).2 := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at ha
  unfold occEdges
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  unfold fixEdges
  rcases ha with rfl | rfl | rfl
  · fin_cases t <;> simp [aIdx, uIdx, limIdx, label, Nat.add_assoc]
  · have ht : t ≠ 0 := fun h => hne ⟨h, rfl⟩
    fin_cases t <;> first | exact (ht rfl).elim |
      simp [prevSwitch, aIdx, uIdx, limIdx, label, Nat.add_assoc]
  · cases hs : (lit o).2 <;> fin_cases t <;>
      simp [switchPort, hs, aIdx, uIdx, limIdx, label, Nat.add_assoc]

private theorem connector_local (lit : Occ m → ℕ × Bool) (B : ℕ) (o : Occ m) (i : Fin 2)
    (z : Connector m) (hz : z = .inl (o, i) ∨ z = .inr (o, i)) (a : A m)
    (ha : a ∈ connectorNeighbors z) :
    (B + aIdx a, B + 220 * (3 * m) + uIdx (.inr (.inl z))) ∈
      occEdges B (3 * m) o.1.val o.2.val (lit o).2 := by
  have hn : (o.2 + 1).val = (if o.2.val < 2 then o.2.val + 1 else 0) := by
    rcases o with ⟨j, k⟩
    fin_cases k <;> rfl
  unfold occEdges
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  unfold fixEdges
  rcases hz with rfl | rfl <;> fin_cases i <;>
    simp only [connectorNeighbors, Fin.zero_eta, Fin.mk_one, one_ne_zero, ite_true, ite_false,
      Finset.mem_insert, Finset.mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl <;>
    simp [aIdx, uIdx, limIdx, conIdx, pinVertex, hn, label, Nat.add_assoc]

private theorem pin_entry (p : Pin m) (i : Fin 23) (a : A m) (ha : a ∈ pinNeighbors p i) :
    ∃ k : Fin 24, a = pinVertex p k ∧ (i.val, k.val, k.val - 1) ∈ pinTable := by
  have step : ∀ r : Fin 23, ∀ k ∈ ({r.castSucc, pinEnd (r + 1), (r + 4).castSucc,
      pinEnd (r + 10)} : Finset (Fin 24)), (r.val, k.val, k.val - 1) ∈ pinTable := by
    decide +kernel
  simp only [pinNeighbors, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, step i _ (by simp)⟩

private theorem limited_list (a : Limited m) : ∃ o : Occ m, limIdx a ∈
    [3 * label o, 3 * label o + 1, 3 * label o + 2, 3 * (3*m) + 2 * label o,
      3 * (3*m) + 2 * label o + 1] := by
  rcases a with ⟨o, t⟩ | ⟨o, t⟩ <;> refine ⟨o, ?_⟩ <;> fin_cases t <;> simp [limIdx]

private theorem connector_list (z : Connector m) : ∃ o : Occ m, conIdx z ∈
    [2 * label o, 2 * label o + 1, 2 * (3*m) + 2 * label o,
      2 * (3*m) + 2 * label o + 1] := by
  rcases z with ⟨o, i⟩ | ⟨o, i⟩ <;> refine ⟨o, ?_⟩ <;> fin_cases i <;> simp [conIdx]

private theorem pin_local (lit : Occ m → ℕ × Bool) (B : ℕ) (p : Pin m) (i : Fin 23)
    (a : A m) (ha : a ∈ pinNeighbors p i) :
    ∃ o : Occ m, (B + aIdx a, B + 220 * (3 * m) + uIdx (.inr (.inr (p, i)))) ∈
      occEdges B (3 * m) o.1.val o.2.val (lit o).2 := by
  obtain ⟨k, rfl, hk⟩ := pin_entry p i a ha
  rcases p with l | z
  · obtain ⟨o, ho⟩ := limited_list l
    refine ⟨o, List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨limIdx l, ho, List.mem_map.mpr ⟨_, hk, ?_⟩⟩))⟩
    cases k using Fin.cases <;> simp [aIdx, uIdx, pinIdx, pinVertex, Nat.add_assoc]
  · obtain ⟨o, ho⟩ := connector_list z
    refine ⟨o, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨conIdx z, ho, List.mem_map.mpr ⟨_, hk, ?_⟩⟩)⟩
    simp [aIdx, uIdx, pinIdx, pinVertex, Nat.add_assoc]

private theorem listed {φ : CNF} (hw : ∀ d ∈ φ, d.length = 3) (c : Fin 53)
    (u : U (clauses φ).length) (a : A (clauses φ).length) (ha : a ∈ neighbors (literal φ) u) :
    (num (.inl (c, .inl a)), num (.inl (c, .inr u))) ∈ edges φ := by
  rcases u with ⟨o, t⟩ | z | ⟨p, i⟩
  · by_cases h : t = 0 ∧ a = .inl (.inl (prevSwitch (literal φ) (o, t)))
    · obtain ⟨rfl, rfl⟩ := h
      exact from_cycle hw c ((occurrences (literal φ) (literal φ o).1).formPerm.symm o) o rfl
    rw [num_a, num_u]
    exact from_occurrence hw c o (switch_local (literal φ) _ o t _ ha h)
  · rw [num_a, num_u]
    rcases z with ⟨o, i⟩ | ⟨o, i⟩
    · exact from_occurrence hw c o (connector_local (literal φ) _ o i _ (.inl rfl) _ ha)
    · exact from_occurrence hw c o (connector_local (literal φ) _ o i _ (.inr rfl) _ ha)
  · rw [num_a, num_u]
    obtain ⟨o, ho⟩ := pin_local (literal φ) (c.val * (1302 * (clauses φ).length)) p i a ha
    exact from_occurrence hw c o ho

private theorem aIdx_lt (a : A m) : aIdx a < 220 * (3 * m) := by
  rcases a with (⟨o, t⟩ | ⟨o, i⟩) | ⟨o, i⟩ | ⟨o, i⟩ | ⟨⟨o, t⟩ | ⟨o, i⟩, j⟩ |
    ⟨⟨o, i⟩ | ⟨o, i⟩, j⟩ <;>
    simp only [aIdx, limIdx, conIdx, label] <;> omega

private theorem listed_guard {φ : CNF} (hw : ∀ d ∈ φ, d.length = 3) (c : Fin 53)
    (a : A (clauses φ).length) (g : Fin 4) :
    (num (m := (clauses φ).length) (.inr g), num (.inl (c, .inl a))) ∈ edges φ := by
  rw [num_guard, num_a]
  have hb := aIdx_lt a
  have hm := congrArg List.length (clauses_eq hw)
  refine List.mem_flatMap.mpr ⟨c.val, List.mem_range.mpr c.isLt,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨aIdx a, List.mem_range.mpr (by omega), ?_⟩)⟩
  rw [← hm]
  fin_cases g <;> simp

/-! ### Counting the oriented edges -/

-- A row is identified by its unguarded end; a guard edge by its guarded end and guard.
private abbrev EdgeIndex (lit : Occ m → ℕ × Bool) :=
  Fin 53 × ((Σ u : U m, ↥(neighbors lit u)) ⊕ (A m × Fin 4))

private def ends {lit : Occ m → ℕ × Bool} : EdgeIndex lit → Vertex m × Vertex m
  | (c, .inl ⟨u, a⟩) => (.inl (c, .inl a.val), .inl (c, .inr u))
  | (c, .inr (a, g)) => (.inr g, .inl (c, .inl a))

private theorem ends_injective (lit : Occ m → ℕ × Bool) :
    Function.Injective (ends (lit := lit)) := by
  rintro ⟨c, ⟨u, a⟩ | ⟨a, g⟩⟩ ⟨d, ⟨v, b⟩ | ⟨b, h⟩⟩ he <;>
    simp only [ends, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, false_and] at he
  · obtain ⟨⟨rfl, hab⟩, _, rfl⟩ := he
    rw [Subtype.ext hab]
  · obtain ⟨rfl, rfl, rfl⟩ := he
    rfl

private def numbered {lit : Occ m → ℕ × Bool} (i : EdgeIndex lit) : ℕ × ℕ :=
  (num (ends i).1, num (ends i).2)

private theorem numbered_injective (lit : Occ m → ℕ × Bool) :
    Function.Injective (numbered (lit := lit)) := by
  intro i j h
  have hnum : Function.Injective (num (m := m)) := Fin.val_injective.comp (vertexEquiv m).injective
  exact ends_injective lit (Prod.ext (hnum (congrArg Prod.fst h)) (hnum (congrArg Prod.snd h)))

private theorem index_card (lit : Occ m → ℕ × Bool) :
    Fintype.card (EdgeIndex lit) = 53 * (1729 * (3 * m)) := by
  have hc : Fintype.card (Σ u : U m, ↥(neighbors lit u)) = 849 * (3 * m) :=
    card_neighborhoods m lit
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, hc]
  simp only [A, Limited, Connector, Switch, PairIdx, Occ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

-- Once a list covers an injective image and has no more entries, membership and uniqueness follow.
private theorem exact_list {α β : Type} [Fintype α] {f : α → β} (hf : Function.Injective f)
    (l : List β) (hl : ∀ a, f a ∈ l) (hlen : l.length ≤ Fintype.card α) :
    l.Nodup ∧ ∀ e, e ∈ l ↔ ∃ i, f i = e := by
  classical
  have hsub : Finset.univ.image f ⊆ l.toFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr (hl i)
  have hle : l.length ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    exact hlen
  have eq := Finset.eq_of_subset_of_card_le hsub ((List.toFinset_card_le l).trans hle)
  refine ⟨List.nodup_iff_le_length_dedup.mpr ?_, fun e => ?_⟩
  · rw [← List.card_toFinset, ← eq]
    exact hle
  · rw [← List.mem_toFinset, ← eq]
    simp

private theorem edges_exact (φ : CNF) (hw : ∀ d ∈ φ, d.length = 3) :
    (edges φ).Nodup ∧ ∀ e, e ∈ edges φ ↔ ∃ i : EdgeIndex (literal φ), numbered i = e := by
  apply exact_list (numbered_injective (literal φ))
  · rintro ⟨c, ⟨u, a⟩ | ⟨a, g⟩⟩
    · exact listed hw c u a.val a.property
    · exact listed_guard hw c a g
  · rw [index_card]
    exact length_bound φ hw

/-- The emitted list consists of precisely the numbered oriented edges of the guarded join. -/
theorem mem_edges_iff (φ : CNF) (hw : ∀ c ∈ φ, c.length = 3) (p q : ℕ) :
    (p, q) ∈ edges φ ↔ ∃ x y, Oriented x y ∧ (guardedJoin (Bphi φ) (guardedPhi φ) 53).Adj x y ∧
      p = (vertexEquiv (clauses φ).length x : ℕ) ∧ q = (vertexEquiv (clauses φ).length y : ℕ) := by
  rw [(edges_exact φ hw).2]
  constructor
  · rintro ⟨⟨c, ⟨u, a⟩ | ⟨a, g⟩⟩, he⟩
    · exact ⟨.inl (c, .inl a.val), .inl (c, .inr u), trivial, ⟨rfl, a.property⟩,
        (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    · exact ⟨.inr g, .inl (c, .inl a), trivial, trivial,
        (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · rintro ⟨(⟨c, a | u⟩ | g), (⟨d, b | v⟩ | h), ho, ha, rfl, rfl⟩ <;> try exact ho.elim
    · obtain ⟨rfl, hv⟩ := ha
      exact ⟨(c, .inl ⟨v, ⟨a, hv⟩⟩), rfl⟩
    · exact ⟨(d, .inr (b, g)), rfl⟩

/-- For a formula of three-literal clauses, the emitted list has no repetition. -/
theorem edges_nodup (φ : CNF) (hw : ∀ c ∈ φ, c.length = 3) : (edges φ).Nodup :=
  (edges_exact φ hw).1

end Internal.Reduction

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
