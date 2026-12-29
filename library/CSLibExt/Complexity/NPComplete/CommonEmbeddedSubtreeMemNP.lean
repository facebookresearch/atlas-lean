/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# COMMON EMBEDDED SUBTREE belongs to NP

This module proves `commonEmbeddedSubtree_mem_NP`: COMMON EMBEDDED SUBTREE belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

open UnorderedTreeEditDistance (LabeledForest ofList)

/-! ### Climbing lists -/

/-- `L` gives each node the node followed by the list of its parent, or the node alone for a
root. -/
private def Climbs (F : LabeledForest) (L : Fin F.n → List ℕ) : Prop :=
  ∀ j, L j = j.val :: (F.parent j).elim [] L

private theorem length_lt {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    {a b : Fin F.n} (h : F.parent a = some b) : (L b).length < (L a).length := by
  have e := hL a
  rw [h, Option.elim_some] at e
  rw [e, List.length_cons]
  exact Nat.lt_succ_self _

private theorem ancestor_iff {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (x y : Fin F.n) : IsAncestor F x y ↔ x.val ∈ (L y).tail := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h =>
      rw [hL _, h, Option.elim_some, List.tail_cons, hL x]
      exact List.mem_cons_self
    | head h _ ih =>
      rw [hL _, h, Option.elim_some, List.tail_cons]
      exact List.mem_of_mem_tail ih
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, (L y).length = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing y with
    | _ n ih =>
      rw [hL y] at h
      cases hp : F.parent y with
      | none => simp [hp] at h
      | some z =>
        have hz : L z = z.val :: (L z).tail := by rw [hL z]; rfl
        rw [hp, Option.elim_some, List.tail_cons, hz] at h
        rcases List.mem_cons.mp h with h | h
        · exact .single (by rw [hp, Fin.ext h])
        · exact .head hp (ih _ (hn ▸ length_lt hL hp) z h rfl)

private theorem isTree {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    {r : Fin F.n} (hr : F.parent r = none) (hall : ∀ k, r.val ∈ L k) : F.IsTree := by
  refine ⟨fun x hx => ?_, r, hr, fun k hk => ?_⟩
  · -- the lists get shorter along every chain of parents
    have drop (y : Fin F.n) (h : Relation.TransGen (fun a b => F.parent a = some b) x y) :
        (L y).length < (L x).length := by
      induction h with
      | single h => exact length_lt hL h
      | tail _ h ih => exact (length_lt hL h).trans ih
    exact lt_irrefl _ (drop x hx)
  have h := hall k
  rw [hL k, hk] at h
  exact (Fin.ext (by simpa using h)).symm

open Classical in
/-- The number of proper ancestors of a node. -/
private noncomputable def depth (F : LabeledForest) (j : Fin F.n) : ℕ :=
  (Finset.univ.filter fun z => Relation.TransGen (fun a b => F.parent a = some b) j z).card

private theorem depth_parent {F : LabeledForest} (ha : F.Acyclic) {j z : Fin F.n}
    (h : F.parent j = some z) : depth F j = depth F z + 1 := by
  classical
  unfold depth
  rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter _) (a := z) (by simpa using ha z)]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [Relation.TransGen.head'_iff, ← Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨b, hb, hw⟩
    rw [h, Option.some.injEq] at hb
    exact hb ▸ hw
  · exact fun hw => ⟨z, h, hw⟩

private theorem depth_root {F : LabeledForest} {j : Fin F.n} (h : F.parent j = none) :
    depth F j = 0 := by
  classical
  unfold depth
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.mp hw
  simp [h] at hb

/-- The parent code of an optional parent: `0` for none and `k + 1` for the parent `k`. -/
private def code {n : ℕ} (o : Option (Fin n)) : ℕ := o.elim 0 fun z => z.val + 1

/-- The node, followed by the nodes reached by following parents, for at most `f` steps. -/
private def climb (F : LabeledForest) : ℕ → Fin F.n → List ℕ
  | 0, j => [j.val]
  | f + 1, j => j.val :: (F.parent j).elim [] (climb F f)

private theorem climbs {F : LabeledForest} (ha : F.Acyclic) :
    Climbs F fun j => climb F (depth F j) j := by
  intro j
  dsimp only
  cases hp : F.parent j with
  | none => rw [depth_root hp]; rfl
  | some z => rw [depth_parent ha hp, climb, hp]; rfl

private theorem root_mem {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (ht : F.IsTree) {r : Fin F.n} (hr : F.parent r = none) (k : Fin F.n) : r.val ∈ L k := by
  obtain ⟨n, hn⟩ : ∃ n, (L k).length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rw [hL k]
    cases hp : F.parent k with
    | none =>
      obtain ⟨_, _, hu⟩ := ht.2
      simp [show k = r from (hu k hp).trans (hu r hr).symm]
    | some z =>
      rw [Option.elim_some]
      exact List.mem_cons_of_mem _ (ih _ (hn ▸ length_lt hL hp) z rfl)

/-! ### Checking climbing lists of a tree table -/

/-- A row with parent code `c` against its list `s`: `s` is nonempty, and its tail is empty when
`c = 0` and otherwise starts with `c - 1`, which is below `S.length`, and equals the list that `S`
holds at `c - 1`. -/
private def rowOk (S : List (List ℕ)) (c : ℕ) (s : List ℕ) : Bool :=
  !s.isEmpty && if c = 0 then s.tail.isEmpty else
    !s.tail.isEmpty && decide (s.tail.headD 0 + 1 = c) && decide (s.tail.headD 0 < S.length) &&
      decide (S.getD (s.tail.headD 0) [] = s.tail)

/-- `S` is nonempty, the head of its first list (`0` for an empty list) is `0`, and each later list
is empty or has as head one more than the head of the list before it. -/
private def headsOk (S : List (List ℕ)) : Bool :=
  decide ((S.headD []).headD 0 = 0) && (decide (S.length = (S.tail ++ [[]]).length) &&
    (S.zip (S.tail ++ [[]])).all fun p => p.2.isEmpty || decide (p.2.headD 0 = p.1.headD 0 + 1))

/-- The parent codes `cs` against the climbing lists `a.1` and the root `a.2`: one list per node,
every row passes `rowOk`, the lists pass `headsOk`, `a.2` is a node with code `0`, and every list
contains `a.2`. -/
private def treeOk (cs : List ℕ) (a : List (List ℕ) × ℕ) : Bool :=
  decide (cs.length = a.1.length) && (cs.zip a.1).all (fun p => rowOk a.1 p.1 p.2) &&
    headsOk a.1 && decide (a.2 < cs.length) && decide (cs.getD a.2 0 = 0) &&
    a.1.all fun s => decide (a.2 ∈ s)

private theorem code_parent {t : List (ℕ × ℕ)} (j : Fin (ofList t).n)
    (hv : (t.getD j.val (0, 0)).1 ≤ t.length) :
    code ((ofList t).parent j) = (t.getD j.val (0, 0)).1 := by
  obtain ⟨k, hk⟩ := j
  change k < t.length at hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hv ⊢
  cases hc : t[k].1 with
  | zero => simp [ofList, hc, code]
  | succ c =>
    rw [hc] at hv
    simp [ofList, hc, code, show c < t.length by omega]

private theorem eq_none_of_code {n : ℕ} {o : Option (Fin n)} (h : code o = 0) : o = none := by
  cases o with
  | none => rfl
  | some z => exact absurd h (Nat.succ_ne_zero _)

private theorem eq_some_of_code {n c : ℕ} {o : Option (Fin n)} (h : code o = c + 1) :
    ∃ z, o = some z ∧ z.val = c := by
  cases o with
  | none => exact absurd h.symm (Nat.succ_ne_zero _)
  | some z => exact ⟨z, rfl, Nat.succ_injective h⟩

private theorem heads {S : List (List ℕ)} (hS : ∀ k < S.length, S.getD k [] ≠ [])
    (h : headsOk S = true) : ∀ k < S.length, (S.getD k []).headD 0 = k := by
  simp only [headsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  intro k hk
  induction k with
  | zero =>
    cases S with
    | nil => simp at hk
    | cons s S => simpa using h.1
  | succ k ih =>
    have e := List.all_eq_true.mp h.2.2 (S[k], (S.tail ++ [[]])[k]'(by simp; omega))
      (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
    have hne := hS (k + 1) hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hne ⊢
    simp only [List.getElem_append_left (show k < S.tail.length by simp; omega),
      List.getElem_tail, Bool.or_eq_true, List.isEmpty_iff, hne, false_or,
      decide_eq_true_eq] at e
    have e' := ih (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < S.length by omega),
      Option.getD_some] at e'
    omega

private theorem tree_sound {t : List (ℕ × ℕ)} {a : List (List ℕ) × ℕ}
    (h : treeOk (t.map Prod.fst) a = true) :
    (∀ p ∈ t, p.1 ≤ t.length) ∧ Climbs (ofList t) (fun j => a.1.getD j.val []) ∧
      (ofList t).IsTree := by
  obtain ⟨S, r⟩ := a
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map] at h
  obtain ⟨⟨⟨⟨⟨hlen, hrows⟩, hheads⟩, hr⟩, hr0⟩, hrm⟩ := h
  have hrow (k : ℕ) (hk : k < t.length) : rowOk S (t.getD k (0, 0)).1 (S.getD k []) = true := by
    have e := hrows ((t.map Prod.fst)[k]'(by simpa using hk), S[k]'(hlen ▸ hk))
      (List.mem_iff_getElem.mpr ⟨k, by simp [hk, ← hlen], by simp⟩)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk), hk] using e
  have hval (k : ℕ) (hk : k < t.length) : (t.getD k (0, 0)).1 ≤ t.length := by
    have e := hrow k hk
    cases hcode : (t.getD k (0, 0)).1 with
    | zero => exact Nat.zero_le _
    | succ c =>
      simp only [rowOk, hcode, Nat.succ_ne_zero, ite_false, Bool.and_eq_true,
        decide_eq_true_eq] at e
      omega
  have hne (k : ℕ) (hk : k < S.length) : S.getD k [] ≠ [] := by
    have e := hrow k (hlen ▸ hk)
    simp only [rowOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at e
    exact e.1
  have hh := heads hne hheads
  have hc : Climbs (ofList t) (fun j => S.getD j.val []) := by
    intro j
    have hs : S.getD j.val [] = j.val :: (S.getD j.val []).tail := by
      have h1 := hne j (hlen ▸ j.isLt)
      have h2 := hh j (hlen ▸ j.isLt)
      revert h1 h2
      cases S.getD j.val [] <;> simp_all
    have hp := code_parent j (hval j j.isLt)
    have e := hrow j j.isLt
    dsimp only
    rw [hs]
    congr 1
    cases hcode : (t.getD j.val (0, 0)).1 with
    | zero =>
      simp only [rowOk, hcode, ite_true, Bool.and_eq_true, List.isEmpty_iff] at e
      rw [eq_none_of_code (hp.trans hcode), e.2]
      rfl
    | succ c =>
      simp only [rowOk, hcode, Nat.succ_ne_zero, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, decide_eq_true_eq, Nat.add_right_cancel_iff] at e
      obtain ⟨-, ⟨⟨-, e1⟩, -⟩, e3⟩ := e
      obtain ⟨z, hz, hzc⟩ := eq_some_of_code (hp.trans hcode)
      rw [hz, Option.elim_some, hzc, ← e1]
      exact e3.symm
  refine ⟨fun p hp => ?_, hc, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hval k hk
  · have hr' : (t.getD r (0, 0)).1 = 0 := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] using hr0
    have hroot : (ofList t).parent ⟨r, hr⟩ = none :=
      eq_none_of_code ((code_parent ⟨r, hr⟩ (hval r hr)).trans hr')
    refine isTree hc hroot fun k => ?_
    refine hrm _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ k.isLt), Option.getD_some]
    exact List.getElem_mem _

private theorem heads_complete {S : List (List ℕ)} (hS : 0 < S.length)
    (h : ∀ k (hk : k < S.length), S[k].headD 0 = k) :
    headsOk S = true := by
  simp only [headsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, by simp; omega, fun p hp => ?_⟩
  · cases S with
    | nil => rfl
    | cons s S => exact h 0 (by simp)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_append, List.length_tail, List.length_singleton,
      lt_min_iff] at hi
    simp only [List.getElem_zip, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq]
    by_cases hi' : i + 1 < S.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, h _ hi', h _ hi.1]
      exact Or.inr rfl
    · left
      rw [List.getElem_append_right (by simp; omega)]
      simp

private theorem climb_lt (F : LabeledForest) (f : ℕ) (j : Fin F.n) :
    ∀ v ∈ climb F f j, v < F.n := by
  induction f generalizing j with
  | zero => simp [climb]
  | succ f ih =>
    simp only [climb, List.mem_cons]
    rintro v (rfl | hv)
    · exact j.isLt
    · cases hp : F.parent j with
      | none => simp [hp] at hv
      | some z => exact ih z v (by simpa [hp] using hv)

private theorem length_climb (F : LabeledForest) (f : ℕ) (j : Fin F.n) :
    (climb F f j).length ≤ f + 1 := by
  induction f generalizing j with
  | zero => simp [climb]
  | succ f ih =>
    simp only [climb, List.length_cons, Nat.add_le_add_iff_right]
    cases F.parent j with
    | none => simp
    | some z => exact ih z

private theorem tree_complete {t : List (ℕ × ℕ)} (hv : ∀ p ∈ t, p.1 ≤ t.length)
    (ht : (ofList t).IsTree) :
    ∃ a : List (List ℕ) × ℕ, treeOk (t.map Prod.fst) a = true ∧ a.1.length = t.length ∧
      a.2 < t.length ∧ ∀ s ∈ a.1, s.length ≤ t.length + 1 ∧ ∀ v ∈ s, v < t.length := by
  obtain ⟨r, hr, -⟩ := ht.2
  let L : Fin (ofList t).n → List ℕ := fun j => climb (ofList t) (depth (ofList t) j) j
  have hL : Climbs (ofList t) L := climbs ht.1
  have hval (k : ℕ) : (t.getD k (0, 0)).1 ≤ t.length := by
    rw [List.getD_eq_getElem?_getD]
    cases h : t[k]? with
    | none => simp
    | some p => exact hv p (List.mem_of_getElem? h)
  have hcode (k : Fin (ofList t).n) : code ((ofList t).parent k) = (t.getD k.val (0, 0)).1 :=
    code_parent k (hval k)
  have hlen : (List.ofFn L).length = t.length := List.length_ofFn
  have hget (k : Fin (ofList t).n) : (List.ofFn L).getD k.val [] = L k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [k.isLt]
  have hrow (k : Fin (ofList t).n) : rowOk (List.ofFn L) (t.getD k.val (0, 0)).1 (L k) = true := by
    rw [← hcode k, hL k]
    cases hp : (ofList t).parent k with
    | none => rfl
    | some z =>
      have hhd : (L z).headD 0 = z.val := by rw [hL z]; rfl
      have hne : (L z).isEmpty = false := by rw [hL z]; rfl
      have hzl : z.val < t.length := z.isLt
      simp only [rowOk, code, Option.elim_some, List.tail_cons, hhd, hne]
      simp [hlen, hzl]
  refine ⟨(List.ofFn L, r.val), ?_, hlen, r.isLt, ?_⟩
  · simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
      hlen, true_and]
    refine ⟨⟨⟨⟨fun p hp => ?_, ?_⟩, r.isLt⟩, ?_⟩, fun s hs => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_map, hlen, min_self] at hk
      have e := hrow ⟨k, hk⟩
      simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using e
    · refine heads_complete (by rw [hlen]; exact Nat.zero_lt_of_lt r.isLt) fun k hk => ?_
      simp only [List.getElem_ofFn]
      rw [hL]
      rfl
    · have := (hcode r).symm.trans (congrArg code hr)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.isLt, code] using this
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
      exact root_mem hL ht hr k
  · intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    have hd : depth (ofList t) k ≤ t.length := by
      classical
      unfold depth
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact le_rfl
    exact ⟨(length_climb _ _ _).trans (Nat.add_le_add_right hd 1), climb_lt _ _ _⟩

/-! ### Tables of forests -/

private theorem code_injective {n : ℕ} : Function.Injective (code (n := n))
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (Fin.ext (Nat.succ_injective h))
  | none, some _, h => absurd h.symm (Nat.succ_ne_zero _)
  | some _, none, h => absurd h (Nat.succ_ne_zero _)

/-- The table of a forest: the parent code and the label of each node. -/
private def table (F : LabeledForest) : List (ℕ × ℕ) :=
  List.ofFn fun y => (code (F.parent y), F.label y)

private theorem forest_ext {m : ℕ} {p : Fin m → Option (Fin m)} {l : Fin m → ℕ}
    {G : LabeledForest} (hm : G.n = m) (hp : ∀ j, code (G.parent j) = code (p (Fin.cast hm j)))
    (hl : ∀ j, G.label j = l (Fin.cast hm j)) : G = ⟨m, p, l⟩ := by
  obtain ⟨n, q, k⟩ := G
  change n = m at hm
  subst hm
  have hq : q = p := funext fun j => code_injective (hp j)
  have hk : k = l := funext hl
  rw [hq, hk]

private theorem valid_table (F : LabeledForest) : ∀ p ∈ table F, p.1 ≤ (table F).length := by
  intro p hp
  obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hp
  rw [show (table F).length = F.n from List.length_ofFn]
  rcases F.parent y with _ | z
  exacts [Nat.zero_le _, z.isLt]

private theorem ofList_table (F : LabeledForest) : ofList (table F) = F := by
  have hm : (ofList (table F)).n = F.n := List.length_ofFn
  have hget (j : Fin (ofList (table F)).n) :
      (table F).getD j.val (0, 0) = (code (F.parent (Fin.cast hm j)), F.label (Fin.cast hm j)) := by
    have hj : j.val < F.n := hm ▸ j.isLt
    simp [table, List.getD_eq_getElem?_getD, hj, Fin.cast]
  have label_ofList (j : Fin (ofList (table F)).n) :
      (ofList (table F)).label j = ((table F).getD j.val (0, 0)).2 := by
    obtain ⟨k, hk⟩ := j
    change k < (table F).length at hk
    simp [ofList, List.getD_eq_getElem?_getD, hk]
  have hv (j : Fin (ofList (table F)).n) :
      ((table F).getD j.val (0, 0)).1 ≤ (table F).length := by
    rw [hget j, show (table F).length = F.n from List.length_ofFn]
    rcases F.parent (Fin.cast hm j) with _ | z
    exacts [Nat.zero_le _, z.isLt]
  obtain ⟨n, p, l⟩ := F
  refine forest_ext hm (fun j => ?_) (fun j => ?_)
  · rw [code_parent j (hv j), hget j]
  · rw [label_ofList, hget j]

/-! ### The certificate -/

/-- An instance: the trees `T₁` and `T₂`, and the bound `K`. -/
private abbrev Inst := CommonEmbeddedSubtreeInstance

/-- Climbing lists of a tree, and its root. -/
private abbrev Anc := List (List ℕ) × ℕ

/-- A node of the common tree: its parent code and its images in `T₁` and `T₂`. -/
private abbrev Node := Prod ℕ (ℕ × ℕ)

/-- A certificate: climbing lists of `T₁` and of `T₂`, the nodes of the common tree, and its
climbing lists. -/
private abbrev Cert := Anc × Anc × List Node × Anc

/-- The images `g v` of the nodes `v` of `u` in a tree `t` with climbing lists `S`, where `S'` holds
the climbing lists of `u`'s nodes: `u` and `S'` have the same length, every image is a node of `t`,
two nodes with the same image have lists with the same head, and the head of one node's list lies
in the tail of another's exactly when the first image lies in the tail of the second image's list
in `S`. -/
private def embOk (t : List (ℕ × ℕ)) (S : List (List ℕ)) (u : List Node) (S' : List (List ℕ))
    (g : Node → ℕ) : Bool :=
  u.all (fun v => decide (g v < t.length)) &&
    (decide (u.length = S'.length) && (u.zip S').all fun a =>
      decide (u.length = S'.length) && (u.zip S').all fun b =>
        (!decide (g b.1 = g a.1) || decide (b.2.headD 0 = a.2.headD 0)) &&
          (decide (b.2.headD 0 ∈ a.2.tail) == decide (g b.1 ∈ (S.getD (g a.1) []).tail)))

/-- The image in `T₂` of each node has the label of its image in `T₁`. -/
private def labelsOk (t₁ t₂ : List (ℕ × ℕ)) (u : List Node) : Bool :=
  u.all fun v => decide ((t₂.getD v.2.2 (0, 0)).2 = (t₁.getD v.2.1 (0, 0)).2)

/-- The check of a certificate: `0 < K`; the climbing lists of `T₁`, of `T₂` and of the common
tree pass `treeOk`; the common tree has at least `K` nodes; and its images embed it into `T₁` and
into `T₂`, with matching labels. -/
private def test (i : Inst) (c : Cert) : Bool :=
  decide (0 < i.2.2) && treeOk (i.1.map Prod.fst) c.1 && treeOk (i.2.1.map Prod.fst) c.2.1 &&
    treeOk (c.2.2.1.map Prod.fst) c.2.2.2 && decide (i.2.2 ≤ c.2.2.1.length) &&
    embOk i.1 c.1.1 c.2.2.1 c.2.2.2.1 (·.2.1) && embOk i.2.1 c.2.1.1 c.2.2.1 c.2.2.2.1 (·.2.2) &&
    labelsOk i.1 i.2.1 c.2.2.1

private theorem head_climbs {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (j : Fin F.n) : (L j).headD 0 = j.val :=
  congrArg (List.headD · 0) (hL j)

private theorem emb_sound {t : List (ℕ × ℕ)} {S : List (List ℕ)} {u : List Node}
    {S' : List (List ℕ)} {g : Node → ℕ} {F : LabeledForest} (hn : F.n = u.length)
    (hT : Climbs (ofList t) fun j => S.getD j.val [])
    (hF : Climbs F fun j => S'.getD j.val []) (h : embOk t S u S' g = true) :
    ∃ f : Fin F.n → Fin (ofList t).n, Function.Injective f ∧
      (∀ x, (f x).val = g (u.getD x.val (0, 0, 0))) ∧
      ∀ x y, IsAncestor F x y ↔ IsAncestor (ofList t) (f x) (f y) := by
  simp only [embOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hg, hlen, hab⟩ := h
  let f : Fin F.n → Fin (ofList t).n := fun x => ⟨g (u.getD x.val (0, 0, 0)), hg _ (by
    rw [List.getD_eq_getElem _ _ (hn ▸ x.isLt)]
    exact List.getElem_mem _)⟩
  have pick {Q : Node × List ℕ → Prop} (hQ : ∀ a ∈ u.zip S', Q a) {k : ℕ} (hk : k < u.length) :
      Q (u.getD k (0, 0, 0), S'.getD k []) := by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hlen ▸ hk)]
    exact hQ _ (List.mem_iff_getElem.mpr ⟨k, by simp [hk, ← hlen], by simp⟩)
  have key (x y : Fin F.n) :
      (g (u.getD x.val (0, 0, 0)) = g (u.getD y.val (0, 0, 0)) → x = y) ∧
        (x.val ∈ (S'.getD y.val []).tail ↔
          g (u.getD x.val (0, 0, 0)) ∈ (S.getD (g (u.getD y.val (0, 0, 0))) []).tail) := by
    have hx : x.val < u.length := hn ▸ x.isLt
    have hy : y.val < u.length := hn ▸ y.isLt
    have e := pick (pick hab hy).2 hx
    have hhx : (S'.getD x.val []).headD 0 = x.val := head_climbs hF x
    have hhy : (S'.getD y.val []).headD 0 = y.val := head_climbs hF y
    simp only [hhx, hhy, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at e
    exact ⟨fun hxy => Fin.ext (e.1.resolve_left (not_not.mpr hxy)), e.2⟩
  refine ⟨f, fun x y hxy => (key x y).1 (congrArg Fin.val hxy), fun x => rfl, fun x y => ?_⟩
  rw [ancestor_iff hF, ancestor_iff hT]
  exact (key x y).2

private theorem sound {i : Inst} {c : Cert} (h : test i c = true) :
    WellFormed i ∧ CommonEmbeddedSubtreeFeasible i := by
  obtain ⟨t₁, t₂, K⟩ := i
  obtain ⟨a₁, a₂, u, a'⟩ := c
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, h₁⟩, h₂⟩, h'⟩, hsz⟩, he₁⟩, he₂⟩, hl⟩ := h
  obtain ⟨v₁, c₁, r₁⟩ := tree_sound h₁
  obtain ⟨v₂, c₂, r₂⟩ := tree_sound h₂
  let w := u.map fun v => (v.1, (t₁.getD v.2.1 (0, 0)).2)
  have hw : w.map Prod.fst = u.map Prod.fst := by simp [w, Function.comp_def]
  obtain ⟨-, c', r'⟩ := tree_sound (t := w) (hw ▸ h')
  have hn : (ofList w).n = u.length := List.length_map _
  obtain ⟨f₁, i₁, g₁, e₁⟩ := emb_sound hn c₁ c' he₁
  obtain ⟨f₂, i₂, g₂, e₂⟩ := emb_sound hn c₂ c' he₂
  have label_ofList (t : List (ℕ × ℕ)) (j : Fin (ofList t).n) :
      (ofList t).label j = (t.getD j.val (0, 0)).2 := by
    obtain ⟨k, hk⟩ := j
    change k < t.length at hk
    simp [ofList, List.getD_eq_getElem?_getD, hk]
  have hlab (x : Fin (ofList w).n) :
      (ofList w).label x = (t₁.getD (u.getD x.val (0, 0, 0)).2.1 (0, 0)).2 := by
    have hx : x.val < u.length := hn ▸ x.isLt
    rw [label_ofList]
    simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
  refine ⟨⟨⟨v₁, v₂, r₁, r₂⟩, hK⟩, ofList w, r', hn ▸ hsz, ⟨f₁, i₁, fun x => ?_, e₁⟩,
    ⟨f₂, i₂, fun x => ?_, e₂⟩⟩
  · rw [hlab, label_ofList, g₁]
  · rw [hlab, label_ofList, g₂]
    simp only [labelsOk, List.all_eq_true, decide_eq_true_eq] at hl
    refine (hl _ ?_).symm
    rw [List.getD_eq_getElem _ _ (hn ▸ x.isLt)]
    exact List.getElem_mem _

private theorem emb_complete {t w : List (ℕ × ℕ)} {S S' : List (List ℕ)} {u : List Node}
    {g : Node → ℕ} (hT : Climbs (ofList t) fun j => S.getD j.val [])
    (hW : Climbs (ofList w) fun j => S'.getD j.val []) (hu : u.length = w.length)
    (hS' : S'.length = w.length) (f : Fin (ofList w).n → Fin (ofList t).n)
    (hi : Function.Injective f)
    (he : ∀ x y, IsAncestor (ofList w) x y ↔ IsAncestor (ofList t) (f x) (f y))
    (hg : ∀ y : Fin (ofList w).n, g (u.getD y.val (0, 0, 0)) = (f y).val) :
    embOk t S u S' g = true := by
  have zip_index {a : Node × List ℕ} (h : a ∈ u.zip S') :
      ∃ k < u.length, a = (u.getD k (0, 0, 0), S'.getD k []) := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zip, lt_min_iff] at hk
    exact ⟨k, hk.1, by simp [List.getD_eq_getElem?_getD, hk.1, hk.2]⟩
  simp only [embOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun v hv => ?_, hu.trans hS'.symm, fun a ha => ⟨hu.trans hS'.symm, fun b hb => ?_⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hkw : k < w.length := hu ▸ hk
    have e := hg ⟨k, hkw⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at e
    rw [e]
    exact (f _).isLt
  · obtain ⟨ky, hky, rfl⟩ := zip_index ha
    obtain ⟨kx, hkx, rfl⟩ := zip_index hb
    have hkx' : kx < w.length := hu ▸ hkx
    have hky' : ky < w.length := hu ▸ hky
    let x : Fin (ofList w).n := ⟨kx, hkx'⟩
    let y : Fin (ofList w).n := ⟨ky, hky'⟩
    have hhx : (S'.getD kx []).headD 0 = kx := head_climbs hW x
    have hhy : (S'.getD ky []).headD 0 = ky := head_climbs hW y
    have hgx : g (u.getD kx (0, 0, 0)) = (f x).val := hg x
    have hgy : g (u.getD ky (0, 0, 0)) = (f y).val := hg y
    have hax : kx ∈ (S'.getD ky []).tail ↔ (f x).val ∈ (S.getD (f y).val []).tail :=
      (ancestor_iff hW x y).symm.trans ((he x y).trans (ancestor_iff hT (f x) (f y)))
    simp only [hhx, hhy, hgx, hgy, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, decide_eq_decide]
    refine ⟨?_, hax⟩
    by_cases hxy : f x = f y
    · exact Or.inr (congrArg Fin.val (hi hxy))
    · exact Or.inl fun h => hxy (Fin.ext h)

/-- Bounds on a certificate: its numbers are at most `N` and its lists have at most `N + 1`
entries. -/
private def Small (N : ℕ) (c : Cert) : Prop :=
  (∀ a ∈ [c.1, c.2.1, c.2.2.2], a.1.length ≤ N + 1 ∧ a.2 ≤ N ∧
    ∀ s ∈ a.1, s.length ≤ N + 1 ∧ ∀ v ∈ s, v ≤ N) ∧
  c.2.2.1.length ≤ N + 1 ∧ ∀ v ∈ c.2.2.1, v.1 ≤ N ∧ v.2.1 ≤ N ∧ v.2.2 ≤ N

private theorem complete {i : Inst} (hw : WellFormed i) (hf : CommonEmbeddedSubtreeFeasible i) :
    ∃ c : Cert, test i c = true ∧ Small (i.1.length + i.2.1.length) c := by
  obtain ⟨t₁, t₂, K⟩ := i
  obtain ⟨⟨v₁, v₂, r₁, r₂⟩, hK⟩ := hw
  obtain ⟨T, hT, hKT, ⟨f₁, i₁, l₁, e₁⟩, ⟨f₂, i₂, l₂, e₂⟩⟩ := hf
  obtain ⟨w, hv, rfl⟩ : ∃ w : List (ℕ × ℕ), (∀ p ∈ w, p.1 ≤ w.length) ∧ ofList w = T :=
    ⟨table T, valid_table T, ofList_table T⟩
  obtain ⟨a₁, ha₁, hl₁, hr₁, hs₁⟩ := tree_complete v₁ r₁
  obtain ⟨a₂, ha₂, hl₂, hr₂, hs₂⟩ := tree_complete v₂ r₂
  obtain ⟨a', ha', hl', hr', hs'⟩ := tree_complete hv hT
  obtain ⟨-, c₁, -⟩ := tree_sound ha₁
  obtain ⟨-, c₂, -⟩ := tree_sound ha₂
  obtain ⟨-, c', -⟩ := tree_sound ha'
  let u : List Node := List.ofFn fun y : Fin (ofList w).n =>
    ((w.getD y.val (0, 0)).1, (f₁ y).val, (f₂ y).val)
  have hlu : u.length = w.length := List.length_ofFn
  have hget (y : Fin (ofList w).n) :
      u.getD y.val (0, 0, 0) = ((w.getD y.val (0, 0)).1, (f₁ y).val, (f₂ y).val) := by
    simp [u, List.getD_eq_getElem?_getD, y.isLt]
  have hu : u.map Prod.fst = w.map Prod.fst := by
    refine List.ext_getElem (by simp [hlu]) fun k hk _ => ?_
    have hkw : k < w.length := by simpa [hlu] using hk
    have e := hget ⟨k, hkw⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < u.length),
      List.getElem?_eq_getElem hkw, Option.getD_some] at e
    simp [e]
  have hnw : w.length ≤ t₁.length := by
    have := Fintype.card_le_of_injective f₁ i₁
    simp only [Fintype.card_fin] at this
    exact this
  refine ⟨(a₁, a₂, u, a'), ?_, ?_⟩
  · simp only [test, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨hK, ha₁⟩, ha₂⟩, hu ▸ ha'⟩, hlu ▸ hKT⟩, ?_⟩, ?_⟩, ?_⟩
    · exact emb_complete c₁ c' hlu hl' f₁ i₁ e₁ fun y => by rw [hget]
    · exact emb_complete c₂ c' hlu hl' f₂ i₂ e₂ fun y => by rw [hget]
    · have label_ofList (t : List (ℕ × ℕ)) (j : Fin (ofList t).n) :
          (ofList t).label j = (t.getD j.val (0, 0)).2 := by
        obtain ⟨k, hk⟩ := j
        change k < t.length at hk
        simp [ofList, List.getD_eq_getElem?_getD, hk]
      simp only [labelsOk, List.all_eq_true, decide_eq_true_eq]
      intro v hv
      obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hv
      rw [← label_ofList, ← label_ofList, ← l₂, l₁]
  · change Small (t₁.length + t₂.length) (a₁, a₂, u, a')
    have hb {a : Anc} {n : ℕ} (hn : n ≤ t₁.length + t₂.length) (hl : a.1.length = n)
        (hr : a.2 < n) (hs : ∀ s ∈ a.1, s.length ≤ n + 1 ∧ ∀ v ∈ s, v < n) :
        a.1.length ≤ t₁.length + t₂.length + 1 ∧ a.2 ≤ t₁.length + t₂.length ∧
          ∀ s ∈ a.1, s.length ≤ t₁.length + t₂.length + 1 ∧
            ∀ v ∈ s, v ≤ t₁.length + t₂.length :=
      ⟨by omega, by omega, fun s h => ⟨by have := (hs s h).1; omega,
        fun v hv => by have := (hs s h).2 v hv; omega⟩⟩
    refine ⟨?_, by simp only [hlu]; omega, fun v hvu => ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hb (Nat.le_add_right _ _) hl₁ hr₁ hs₁
      · exact hb (Nat.le_add_left _ _) hl₂ hr₂ hs₂
      · exact hb (by omega) hl' hr' hs'
    · obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hvu
      have h1 := hv (w.getD y.val (0, 0)) (by
        rw [List.getD_eq_getElem _ _ y.isLt]
        exact List.getElem_mem _)
      have h2 := (f₁ y).isLt
      have h3 := (f₂ y).isLt
      change (w.getD y.val (0, 0)).1 ≤ w.length at h1
      change (f₁ y).val < t₁.length at h2
      change (f₂ y).val < t₂.length at h3
      dsimp only
      exact ⟨by omega, by omega, by omega⟩

/-! ### Reading encodings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- A list decoded from `x` is empty exactly when `x` is; otherwise its head is decoded from the
first frame of `x` and its tail from the bits after that frame. -/
private theorem decode_list {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) :
    (l = [] ∧ x = []) ∨ ∃ a as, l = a :: as ∧ bitDecode (α := α) (firstFrame x) = some a ∧
      bitDecode (α := List α) (afterFrame x) = some as := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hx : x = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact Or.inl ⟨rfl, by simpa using hx⟩
  | @cons b a bs' as hba _ =>
    refine Or.inr ⟨a, as, rfl, ?_⟩
    have hx' : x = delimit b ++ (bs'.map delimit).flatten := by simpa using hx
    rw [hx', Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hba] at h
    rw [hx', firstFrame_delimit, afterFrame_delimit]
    refine ⟨hba, ?_⟩
    cases hr : bitDecode (α := List α) (bs'.map delimit).flatten <;> simp_all

private theorem isEmpty_raw {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) : x.isEmpty = l.isEmpty := by
  rcases decode_list h with ⟨rfl, rfl⟩ | ⟨a, as, rfl, -, -⟩
  · rfl
  · cases x with
    | nil =>
      have e : bitDecode (α := List α) [] = some [] := rfl
      exact absurd (h.symm.trans e) (by simp)
    | cons b x => rfl

private theorem tail_raw {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) :
    bitDecode (α := List α) (afterFrame x) = some l.tail := by
  rcases decode_list h with ⟨rfl, rfl⟩ | ⟨a, as, rfl, -, h₂⟩
  exacts [rfl, h₂]

private theorem head_raw {x : List Bool} {l : List ℕ} (h : bitDecode (α := List ℕ) x = some l) :
    decodeNat (firstFrame x) = l.headD 0 := by
  rcases decode_list h with ⟨rfl, rfl⟩ | ⟨a, as, rfl, h₁, -⟩
  exacts [rfl, Option.some.inj h₁]

private theorem first_raw {α : Type} [BitstringEncoding α] {x : List Bool} {l : List (List α)}
    (h : bitDecode (α := List (List α)) x = some l) :
    bitDecode (α := List α) (firstFrame x) = some (l.headD []) := by
  rcases decode_list h with ⟨rfl, rfl⟩ | ⟨a, as, rfl, h₁, -⟩
  exacts [rfl, h₁]

private theorem frameAt_raw {α : Type} [BitstringEncoding α] {x : List Bool} {l : List (List α)}
    (h : bitDecode (α := List (List α)) x = some l) (j : List Bool) :
    bitDecode (α := List α) (frameAt j x) = some (l.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < l.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some]
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    change bitDecode (match undelimitBlocks x with
      | some bs => bs.getD (decodeNat j) [] | none => []) = _
    rw [hb]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show bs.length ≤ decodeNat j by omega), Option.getD_none]
    rfl

private theorem fields_raw {β : Type} [BitstringEncoding β] {x : List Bool} {t : List (ℕ × β)}
    (h : bitDecode (α := List (ℕ × β)) x = some t) (j : List Bool) :
    decodeNat (firstFrame (frameAt j x)) = (t.map Prod.fst).getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < t.length
  · have e := decode_pair_fields (frameAt_decode h hj)
    rw [Option.some.inj e.1]
    simp [List.getD_eq_getElem?_getD, hj]
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    have e : frameAt j x = [] := by
      simp only [frameAt, hb, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show bs.length ≤ decodeNat j by omega), Option.getD_none]
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]
    rfl

private theorem label_raw {x : List Bool} {t : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) x = some t) (j : List Bool) :
    decodeNat (afterFrame (frameAt j x)) = (t.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < t.length
  · have e := decode_pair_fields (frameAt_decode h hj)
    rw [Option.some.inj e.2]
    simp [List.getD_eq_getElem?_getD, hj]
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    have e : frameAt j x = [] := by
      simp only [frameAt, hb, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show bs.length ≤ decodeNat j by omega), Option.getD_none]
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-! ### The check on encodings -/

/-- `n ∈ s` on encodings. -/
private def rawMem (n s : List Bool) : Bool :=
  anyF (fun n v => decide (decodeNat n = decodeNat v)) n s

/-- `rowOk` on encodings. -/
private def rawRow (S c s : List Bool) : Bool :=
  !s.isEmpty && if c.isEmpty then (afterFrame s).isEmpty else
    !(afterFrame s).isEmpty &&
      decide (decodeNat (firstFrame (afterFrame s)) + 1 = decodeNat c) &&
      frameLt (firstFrame (afterFrame s)) S &&
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
        (frameAt (firstFrame (afterFrame s)) S) (afterFrame s)

/-- `headsOk` on encodings. -/
private def rawHeads (S : List Bool) : Bool :=
  (firstFrame (firstFrame S)).isEmpty &&
    all2 (fun _ a b =>
        b.isEmpty || decide (decodeNat (firstFrame b) = decodeNat (firstFrame a) + 1))
      [] S (afterFrame S ++ delimit [])

/-- `treeOk` on encodings: the table `t` (parent codes first), then the climbing lists and the
root. -/
private def rawTree (t a : List Bool) : Bool :=
  all2 (fun S p s => rawRow S (firstFrame p) s) (firstFrame a) t (firstFrame a) &&
    rawHeads (firstFrame a) && frameLt (afterFrame a) t &&
    (firstFrame (frameAt (afterFrame a) t)).isEmpty && allF rawMem (afterFrame a) (firstFrame a)

/-- One pair of `embOk`: the context holds the outer node, its climbing list and the climbing lists
of the target tree; `b` and `s'` are the inner node and its climbing list. -/
private def rawPair (g : List Bool → List Bool) (ctx b s' : List Bool) : Bool :=
  (!decide (decodeNat (g b) = decodeNat (g (firstFrame ctx))) ||
      decide (decodeNat (firstFrame s') = decodeNat (firstFrame (firstFrame (afterFrame ctx))))) &&
    (rawMem (firstFrame s') (afterFrame (firstFrame (afterFrame ctx))) ==
      rawMem (g b) (afterFrame (frameAt (g (firstFrame ctx)) (afterFrame (afterFrame ctx)))))

/-- `embOk` on encodings. The outer loop's context holds the target's climbing lists, then the
nodes and the climbing lists of the common tree. -/
private def rawEmb (g : List Bool → List Bool) (t S u S' : List Bool) : Bool :=
  allF (fun t v => frameLt (g v) t) t u &&
    all2 (fun ctx a s => all2 (rawPair g) (delimit a ++ (delimit s ++ firstFrame ctx))
      (firstFrame (afterFrame ctx)) (afterFrame (afterFrame ctx)))
      (delimit S ++ (delimit u ++ S')) u S'

/-- One node of `labelsOk` on encodings: the context holds `T₁`, then `T₂`. -/
private def rawLabel (ctx v : List Bool) : Bool :=
  decide (decodeNat (afterFrame (frameAt (afterFrame (afterFrame v)) (afterFrame ctx))) =
    decodeNat (afterFrame (frameAt (firstFrame (afterFrame v)) (firstFrame ctx))))

private theorem rawRow_eq {S c s : List Bool} {S' : List (List ℕ)} {s' : List ℕ}
    (hS : bitDecode S = some S') (hs : bitDecode s = some s') :
    rawRow S c s = rowOk S' (decodeNat c) s' := by
  have ht := tail_raw hs
  have hc : c.isEmpty = decide (decodeNat c = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  have list_eq (l m : List ℕ) :
      (decide (l.length = m.length) && (l.zip m).all fun p => decide (p.1 = p.2)) =
        decide (l = m) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      List.all_eq_true, ← congrFun (congrFun List.forall₂_eq_eq_eq l) m, List.forall₂_iff_zip]
    exact and_congr_right fun _ => ⟨fun h a b hab => by simpa using h _ hab,
      fun h p hp => by simpa using h hp⟩
  rw [rawRow, rowOk, isEmpty_raw hs, isEmpty_raw ht, head_raw ht, frameLt_decode hS,
    all2_decode (frameAt_raw hS _) ht (Q := fun a b => decide (a = b))
      fun a b a' b' ha hb => by rw [Option.some.inj ha, Option.some.inj hb], list_eq, head_raw ht,
    hc]
  simp only [decide_eq_true_eq]

private theorem rawHeads_eq {S : List Bool} {S' : List (List ℕ)} (hS : bitDecode S = some S') :
    rawHeads S = headsOk S' := by
  have hf := first_raw hS
  rw [rawHeads, headsOk, all2_decode hS
    (MaximumLeafSpanningTree.decode_shift hS (b := ([] : List ℕ)) rfl)
    (Q := fun a b => b.isEmpty || decide (b.headD 0 = a.headD 0 + 1))
    fun a b a' b' ha hb => by rw [isEmpty_raw hb, head_raw ha, head_raw hb]]
  have h0 : (firstFrame (firstFrame S)).isEmpty =
      decide (decodeNat (firstFrame (firstFrame S)) = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  rw [h0, head_raw hf]

private theorem rawTree_eq {β : Type} [BitstringEncoding β] {t a : List Bool} {t' : List (ℕ × β)}
    {a' : List (List ℕ) × ℕ} (ht : bitDecode t = some t') (ha : bitDecode a = some a') :
    rawTree t a = treeOk (t'.map Prod.fst) a' := by
  obtain ⟨hS, hr⟩ := decode_pair_fields (a := a'.1) (b := a'.2) ha
  have hr' : decodeNat (afterFrame a) = a'.2 := Option.some.inj hr
  have hrows : all2 (fun S p s => rawRow S (firstFrame p) s) (firstFrame a) t (firstFrame a) =
      (decide ((t'.map Prod.fst).length = a'.1.length) &&
        ((t'.map Prod.fst).zip a'.1).all fun p => rowOk a'.1 p.1 p.2) := by
    rw [all2_decode ht hS (Q := fun p s => rowOk a'.1 p.1 s)
      fun p s p' s' hp hs => by
        rw [rawRow_eq hS hs, Option.some.inj (decode_pair_fields (a := p'.1) (b := p'.2) hp).1]]
    simp [List.zip_map_left, List.all_map, Function.comp_def]
  have hroot : (firstFrame (frameAt (afterFrame a) t)).isEmpty =
      decide ((t'.map Prod.fst).getD a'.2 0 = 0) := by
    rw [← hr', ← fields_raw ht, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq,
      decodeNat_eq_zero_iff]
  rw [rawTree, treeOk, hrows, rawHeads_eq hS, frameLt_decode ht, hroot, hr',
    allF_decode hS (Q := fun s => decide (a'.2 ∈ s)) fun b s hb => by
      rw [rawMem, anyF_decode hb (Q := fun v => decide (a'.2 = v))
        fun c v hc => by rw [Option.some.inj hc, hr']]
      simp [List.any_eq]]
  simp

private theorem rawPair_eq {g : List Bool → List Bool} {g' : Node → ℕ}
    (hg : ∀ v v', bitDecode v = some v' → decodeNat (g v) = g' v') {a s S b s' : List Bool}
    {a' b' : Node} {s₀ s₁ : List ℕ} {S₀ : List (List ℕ)} (ha : bitDecode a = some a')
    (hs : bitDecode s = some s₀) (hS : bitDecode S = some S₀) (hb : bitDecode b = some b')
    (hs' : bitDecode s' = some s₁) :
    rawPair g (delimit a ++ (delimit s ++ S)) b s' =
      ((!decide (g' b' = g' a') || decide (s₁.headD 0 = s₀.headD 0)) &&
        (decide (s₁.headD 0 ∈ s₀.tail) == decide (g' b' ∈ (S₀.getD (g' a') []).tail))) := by
  -- membership in a decoded list, read on its encoding
  have mem (n s : List Bool) {l : List ℕ} (hl : bitDecode s = some l) :
      rawMem n s = decide (decodeNat n ∈ l) := by
    rw [rawMem, anyF_decode hl (Q := fun v => decide (decodeNat n = v))
      fun b v hb => by rw [Option.some.inj hb]]
    simp [List.any_eq]
  simp only [rawPair, firstFrame_delimit, afterFrame_delimit]
  rw [hg _ _ ha, hg _ _ hb, head_raw hs', head_raw hs, mem _ _ (tail_raw hs), head_raw hs',
    mem _ _ (tail_raw (frameAt_raw hS _)), hg _ _ hb, hg _ _ ha]

private theorem rawEmb_eq {g : List Bool → List Bool} {g' : Node → ℕ}
    (hg : ∀ v v', bitDecode v = some v' → decodeNat (g v) = g' v') {t S u S' : List Bool}
    {t' : List (ℕ × ℕ)} {S₀ : List (List ℕ)} {u' : List Node} {S₁ : List (List ℕ)}
    (ht : bitDecode t = some t') (hS : bitDecode S = some S₀) (hu : bitDecode u = some u')
    (hS' : bitDecode S' = some S₁) : rawEmb g t S u S' = embOk t' S₀ u' S₁ g' := by
  rw [rawEmb, embOk, allF_decode hu (Q := fun v => decide (g' v < t'.length))
    fun b v hb => by rw [frameLt_decode ht, hg _ _ hb]]
  congr 1
  refine all2_decode hu hS' (Q := fun a s₀ => decide (u'.length = S₁.length) &&
    (u'.zip S₁).all fun b => (!decide (g' b.1 = g' a) || decide (b.2.headD 0 = s₀.headD 0)) &&
      (decide (b.2.headD 0 ∈ s₀.tail) == decide (g' b.1 ∈ (S₀.getD (g' a) []).tail)))
    fun a s a' s₀ ha hs => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  exact all2_decode hu hS' (Q := fun b s₁ =>
      (!decide (g' b = g' a') || decide (s₁.headD 0 = s₀.headD 0)) &&
        (decide (s₁.headD 0 ∈ s₀.tail) == decide (g' b ∈ (S₀.getD (g' a') []).tail)))
    fun b s' b' s₁ hb hs' => rawPair_eq hg ha hs hS hb hs'

private theorem rawLabels_eq {t₁ t₂ u : List Bool} {t₁' t₂' : List (ℕ × ℕ)} {u' : List Node}
    (h₁ : bitDecode t₁ = some t₁') (h₂ : bitDecode t₂ = some t₂') (hu : bitDecode u = some u') :
    allF rawLabel (delimit t₁ ++ t₂) u = labelsOk t₁' t₂' u' := by
  refine allF_decode hu fun b v hb => ?_
  obtain ⟨-, hv⟩ := decode_pair_fields (a := v.1) (b := v.2) hb
  obtain ⟨hv₁, hv₂⟩ := decode_pair_fields (a := v.2.1) (b := v.2.2) hv
  simp only [rawLabel, firstFrame_delimit, afterFrame_delimit, label_raw h₁, label_raw h₂,
    Option.some.inj hv₁, Option.some.inj hv₂]

/-- The check on encodings of an instance `x` and a certificate `w`. -/
private def rawTest (x w : List Bool) : Bool :=
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Cert) w).isSome &&
    !(afterFrame (afterFrame x)).isEmpty &&
    rawTree (firstFrame x) (firstFrame w) &&
    rawTree (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    rawTree (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w))) &&
    (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w))) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w)))) &&
    rawEmb (fun v => firstFrame (afterFrame v)) (firstFrame x) (firstFrame (firstFrame w))
      (firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    rawEmb (fun v => afterFrame (afterFrame v)) (firstFrame (afterFrame x))
      (firstFrame (firstFrame (afterFrame w))) (firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    allF rawLabel (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame w)))

private theorem rawTest_eq {x w : List Bool} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : rawTest x w = test i c := by
  obtain ⟨t₁, t₂, K⟩ := i
  obtain ⟨a₁, a₂, u, a'⟩ := c
  obtain ⟨hx₁, hx'⟩ := decode_pair_fields hx
  obtain ⟨hx₂, hK⟩ := decode_pair_fields hx'
  obtain ⟨hw₁, hw'⟩ := decode_pair_fields hw
  obtain ⟨hw₂, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hu, ha'⟩ := decode_pair_fields hw''
  have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hsize : (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w))) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w)))) =
      decide (K ≤ u.length) := by
    rw [frameLt_decode hu, frameCountEq_decode hu, hK', Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
      ← decodeNat_eq_zero_iff, hK', decide_eq_true_eq]
    omega
  rw [rawTest, hx, hw, Option.isSome_some, Option.isSome_some, Bool.true_and, Bool.true_and,
    hpos, rawTree_eq hx₁ hw₁, rawTree_eq hx₂ hw₂, rawTree_eq hu ha', hsize,
    rawEmb_eq (g' := (·.2.1)) (fun v v' hv => Option.some.inj
      (decode_pair_fields (decode_pair_fields (a := v'.1) (b := v'.2) hv).2).1)
      hx₁ (decode_pair_fields hw₁).1 hu (decode_pair_fields ha').1,
    rawEmb_eq (g' := (·.2.2)) (fun v v' hv => Option.some.inj
      (decode_pair_fields (decode_pair_fields (a := v'.1) (b := v'.2) hv).2).2)
      hx₂ (decode_pair_fields hw₂).1 hu (decode_pair_fields ha').1,
    rawLabels_eq hx₁ hx₂ hu]
  rfl

/-! ### The check on encodings runs in polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

private theorem polyRawRow {S c s : List Bool → List Bool} (hS : IsPolyTime S)
    (hc : IsPolyTime c) (hs : IsPolyTime s) : IsPolyTime fun q => rawRow (S q) (c q) (s q) := by
  have tl := hs.comp polyAfterFrame
  have hd := tl.comp polyFirstFrame
  have same := polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) (polyFrameAt hd hS) tl
  have succ := polyNatEq (polyEncodeAdd hd (polyConst (encodeNat 1))) hc
  convert combine Bool.and (polyNotB (hs.comp polyIsEmpty))
    (polyIteB (hc.comp polyIsEmpty) (tl.comp polyIsEmpty)
      (combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (tl.comp polyIsEmpty)) succ)
        (polyFrameLt hd hS)) same)) using 1
  funext q
  simp only [rawRow, Function.comp_apply, decode_encodeNat]

private theorem polyRawHeads {S : List Bool → List Bool} (hS : IsPolyTime S) :
    IsPolyTime fun q => rawHeads (S q) := by
  have b := polyAfterFrame.comp polyAfterFrame
  have hP := combine Bool.or (b.comp polyIsEmpty)
    (polyNatEq (b.comp polyFirstFrame)
      (polyEncodeAdd ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
        (polyConst (encodeNat 1))))
  convert combine Bool.and (((hS.comp polyFirstFrame).comp polyFirstFrame).comp polyIsEmpty)
    (polyAll2 (P := fun _ a b =>
      b.isEmpty || decide (decodeNat (firstFrame b) = decodeNat (firstFrame a) + 1))
      (by simpa only [Function.comp_def, decode_encodeNat] using hP) (polyConst [])
      hS (polyAppend (hS.comp polyAfterFrame) (polyConst (delimit [])))) using 1
  funext q
  rfl

private theorem polyRawTree {t a : List Bool → List Bool} (ht : IsPolyTime t) (ha : IsPolyTime a) :
    IsPolyTime fun q => rawTree (t q) (a q) := by
  have S := ha.comp polyFirstFrame
  have r := ha.comp polyAfterFrame
  have rows := polyAll2 (P := fun S p s => rawRow S (firstFrame p) s)
    (polyRawRow polyFirstFrame ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) S ht S
  have mem := polyAllF (P := rawMem) (polyAnyF (P := fun n v => decide (decodeNat n = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame) r S
  have root := ((polyFrameAt r ht).comp polyFirstFrame).comp polyIsEmpty
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and rows
    (polyRawHeads S)) (polyFrameLt r ht)) root) mem

private theorem polyRawPair {g : List Bool → List Bool} (hg : IsPolyTime g)
    {ctx b s' : List Bool → List Bool} (hctx : IsPolyTime ctx) (hb : IsPolyTime b)
    (hs' : IsPolyTime s') : IsPolyTime fun q => rawPair g (ctx q) (b q) (s' q) := by
  have a := hctx.comp polyFirstFrame
  have s := (hctx.comp polyAfterFrame).comp polyFirstFrame
  have S := (hctx.comp polyAfterFrame).comp polyAfterFrame
  have polyRawMem {n s : List Bool → List Bool} (hn : IsPolyTime n) (hs : IsPolyTime s) :
      IsPolyTime fun q => rawMem (n q) (s q) :=
    polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hn hs
  have h₁ := combine Bool.or (polyNotB (polyNatEq (hb.comp hg) (a.comp hg)))
    (polyNatEq (hs'.comp polyFirstFrame) (s.comp polyFirstFrame))
  have h₂ := combine (· == ·) (polyRawMem (hs'.comp polyFirstFrame) (s.comp polyAfterFrame))
    (polyRawMem (hb.comp hg) ((polyFrameAt (a.comp hg) S).comp polyAfterFrame))
  exact combine Bool.and h₁ h₂

private theorem polyRawEmb {g : List Bool → List Bool} (hg : IsPolyTime g)
    {t S u S' : List Bool → List Bool} (ht : IsPolyTime t) (hS : IsPolyTime S)
    (hu : IsPolyTime u) (hS' : IsPolyTime S') :
    IsPolyTime fun q => rawEmb g (t q) (S q) (u q) (S' q) := by
  have inner : IsPolyTime fun s => all2 (rawPair g)
      (delimit (firstFrame (afterFrame s)) ++
        (delimit (afterFrame (afterFrame s)) ++ firstFrame (firstFrame s)))
      (firstFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame (firstFrame s))) :=
    polyAll2 (polyRawPair hg polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))
      (polyAppend ((polyAfterFrame.comp polyFirstFrame).comp polyDelimit)
        (polyAppend ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit)
          (polyFirstFrame.comp polyFirstFrame)))
      ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and
    (polyAllF (P := fun t v => frameLt (g v) t) (polyFrameLt (polyAfterFrame.comp hg)
      polyFirstFrame) ht hu)
    (polyAll2 (P := fun ctx a s => all2 (rawPair g) (delimit a ++ (delimit s ++ firstFrame ctx))
      (firstFrame (afterFrame ctx)) (afterFrame (afterFrame ctx))) inner
      (polyAppend (hS.comp polyDelimit) (polyAppend (hu.comp polyDelimit) hS')) hu hS')

private theorem polyRawLabel : IsPolyTime fun q => rawLabel (firstFrame q) (afterFrame q) :=
  polyNatEq
    ((polyFrameAt ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame)).comp polyAfterFrame)
    ((polyFrameAt ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
      (polyFirstFrame.comp polyFirstFrame)).comp polyAfterFrame)

private theorem polyRawTest {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun q => rawTest (x q) (w q) := by
  have nat := polyDecodable_nat
  have table := polyDecodable_list (polyDecodable_prod nat nat)
  have anc := polyDecodable_prod (polyDecodable_list (polyDecodable_list nat)) nat
  have hInst : PolyDecodable Inst := polyDecodable_prod table (polyDecodable_prod table nat)
  have hCert : PolyDecodable Cert := polyDecodable_prod anc (polyDecodable_prod anc
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat)))
      anc))
  have t₁ := hx.comp polyFirstFrame
  have t₂ := (hx.comp polyAfterFrame).comp polyFirstFrame
  have K := (hx.comp polyAfterFrame).comp polyAfterFrame
  have a₁ := hw.comp polyFirstFrame
  have a₂ := (hw.comp polyAfterFrame).comp polyFirstFrame
  have rest := (hw.comp polyAfterFrame).comp polyAfterFrame
  have u := rest.comp polyFirstFrame
  have a' := rest.comp polyAfterFrame
  have S' := a'.comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (hInst _ hx) (hCert _ hw)) (polyNotB (K.comp polyIsEmpty)))
      (polyRawTree t₁ a₁)) (polyRawTree t₂ a₂)) (polyRawTree u a'))
      (combine Bool.or (polyFrameLt K u) (polyFrameCountEq K u)))
      (polyRawEmb (polyAfterFrame.comp polyFirstFrame) t₁ (a₁.comp polyFirstFrame) u S'))
      (polyRawEmb (polyAfterFrame.comp polyAfterFrame) t₂ (a₂.comp polyFirstFrame) u S'))
    (polyAllF polyRawLabel (polyAppend (t₁.comp polyDelimit) t₂) u)

/-- The verifier on a pair of bit strings. -/
private def verifier : List Bool × List Bool → Bool := Function.uncurry rawTest

/-! ### The size of the certificate -/

private theorem encode_cert_le {N : ℕ} {c : Cert} (h : Small N c) :
    (bitEncode c).length ≤ 60 * (N + 1) ^ 3 := by
  have nat_le {n : ℕ} (hn : n ≤ N) : (bitEncode n).length ≤ N := by
    rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le.2 Nat.lt_two_pow_self).trans hn
  have anc_le {a : Anc} (ha : a.1.length ≤ N + 1 ∧ a.2 ≤ N ∧
      ∀ s ∈ a.1, s.length ≤ N + 1 ∧ ∀ v ∈ s, v ≤ N) :
      (bitEncode a).length ≤ 2 * ((N + 1) * (2 * ((N + 1) * (2 * N + 1)) + 1)) + 1 + N := by
    obtain ⟨h₁, h₂, h₃⟩ := ha
    have hS : (bitEncode a.1).length ≤ (N + 1) * (2 * ((N + 1) * (2 * N + 1)) + 1) := by
      refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun s hs => ?_).trans
        (Nat.mul_le_mul_right _ h₁)
      exact (MinimumEquivalentDigraph.length_encode_list_le _ _ fun v hv =>
        nat_le ((h₃ s hs).2 v hv)).trans (Nat.mul_le_mul_right _ (h₃ s hs).1)
    change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := nat_le h₂
    omega
  obtain ⟨ha, hu, hv⟩ := h
  have e₁ := anc_le (ha c.1 (by simp))
  have e₂ := anc_le (ha c.2.1 (by simp))
  have e₃ := anc_le (ha c.2.2.2 (by simp))
  have eu : (bitEncode c.2.2.1).length ≤ (N + 1) * (2 * (5 * N + 2) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun v hv' => ?_).trans
      (Nat.mul_le_mul_right _ hu)
    obtain ⟨h₁, h₂, h₃⟩ := hv v hv'
    change (delimit (bitEncode v.1) ++ (delimit (bitEncode v.2.1) ++ bitEncode v.2.2)).length ≤ _
    simp only [List.length_append, length_delimit]
    have := nat_le h₁
    have := nat_le h₂
    have := nat_le h₃
    omega
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
    (delimit (bitEncode c.2.2.1) ++ bitEncode c.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le N]

/-! ### Membership in NP -/

/-- **COMMON EMBEDDED SUBTREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem commonEmbeddedSubtree_mem_NP :
    commonEmbeddedSubtreeDec ∈ Cslib.Complexity.NP := by
  -- A certificate gives, for each of `T₁`, `T₂` and the common tree, the climbing list of every
  -- node (the node, then its parent, and so on up to the root) and the root; the nodes of the
  -- common tree come with their parent codes and their images in `T₁` and `T₂`. A climbing list is
  -- checked against its parent's, so proper ancestors are read off the lists and never computed.
  have hV : IsPolyTime verifier := by
    have unframe : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine polyFromRaw (polyRawTest (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe))
      fun ⟨x, w⟩ => ?_
    change rawTest (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
        (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
      (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
        (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = rawTest x w
    rw [firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, verifier, hV, fun x => ?_⟩
  cases hx : bitDecode (α := CommonEmbeddedSubtreeInstance) x with
  | none => simp [commonEmbeddedSubtreeDec, hx, verifier, rawTest]
  | some i =>
    simp only [commonEmbeddedSubtreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · have h := encode_cert_le hs
        have hN : i.1.length + i.2.1.length ≤ x.length := by
          obtain ⟨t₁, t₂, K⟩ := i
          obtain ⟨h₁, h'⟩ := decode_pair_fields hx
          obtain ⟨h₂, -⟩ := decode_pair_fields h'
          have l₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h₁
          have l₂ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h₂
          have f₁ := length_frames x
          have f₂ := length_frames (afterFrame x)
          change t₁.length + t₂.length ≤ x.length
          omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have : 60 * (i.1.length + i.2.1.length + 1) ^ 3 ≤ 60 * (x.length + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        exact_mod_cast h.trans this
      · change rawTest x (bitEncode c) = true
        rw [rawTest_eq hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      change rawTest x w = true at hv
      cases hc : bitDecode (α := Cert) w with
      | none => simp [rawTest, hc] at hv
      | some c =>
        rw [rawTest_eq hx hc] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree
