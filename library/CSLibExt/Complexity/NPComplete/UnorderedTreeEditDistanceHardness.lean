/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to UNORDERED TREE EDIT DISTANCE

Reduce from VERTEX COVER. Label the root `0` and its vertex children `1`. Edge `j` has
a leaf labeled `j + 2` at each endpoint. The target is a star with one leaf per edge
and all but `k` vertex nodes. The budget is the difference in sizes: only deletions fit.
Thus every edge must have a copy whose parent is one of the `k` deleted vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

/-! ### Deletions at a tight budget -/

-- A retained node may have one omitted parent between it and its desired parent.
private def Skips (F G : LabeledForest) (e : Fin G.n → Fin F.n) (x : Fin G.n) : Prop :=
  F.parent (e x) = (G.parent x).map e ∨
    ∃ p, (∀ y, e y ≠ p) ∧ F.parent (e x) = some p ∧ F.parent p = (G.parent x).map e

private theorem deleteOutside {F G : LabeledForest} (ha : F.Acyclic)
    (e : Fin G.n → Fin F.n) (hi : Function.Injective e) (hl : ∀ x, G.label x = F.label (e x))
    (hp : ∀ x, Skips F G e x) (v : Fin F.n) (hv : ∀ x, e x ≠ v) :
    ∃ H : LabeledForest, H.n + 1 = F.n ∧ H.Acyclic ∧ Deletes F H ∧
      ∃ d : Fin G.n → Fin H.n, Function.Injective d ∧ (∀ x, G.label x = H.label (d x)) ∧
        ∀ x, Skips H G d x := by
  rcases F with ⟨_ | n, f, l⟩
  · exact Fin.elim0 v
  change Fin (n + 1) → Option (Fin (n + 1)) at f
  let a := v.succAbove
  have ai : Function.Injective a := Fin.succAbove_right_injective
  have ex (x : Fin n) : ∃ y : Option (Fin n), y.map a =
      if f (a x) = some v then f v else f (a x) := by
    have lift (p : Option (Fin (n + 1))) (h : p ≠ some v) : ∃ y, Option.map a y = p := by
      cases p with
      | none => exact ⟨none, rfl⟩
      | some u =>
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (show u ≠ v by simpa using h)
        exact ⟨some y, rfl⟩
    split
    · exact lift _ fun h => ha v (.single h)
    · exact lift _ ‹_›
  choose q hq using ex
  choose d hd using fun x => Fin.exists_succAbove_eq (hv x)
  change ∀ x, a (d x) = e x at hd
  refine ⟨⟨n, q, l ∘ a⟩, rfl, ?_, ⟨v, a, ai, Fin.succAbove_ne v,
    fun _ h => Fin.exists_succAbove_eq h, fun _ => rfl, hq⟩, d, ?_, ?_, ?_⟩
  · intro x hx
    apply ha (a x)
    refine Relation.TransGen.lift' (r := fun i j => q i = some j) a ?_ x x hx
    intro i j h
    have h' := hq i
    rw [h, Option.map_some] at h'
    split at h'
    · exact .tail (.single ‹_›) h'.symm
    · exact .single h'.symm
  · exact fun x y h => hi (by rw [← hd, ← hd, h])
  · intro x
    change G.label x = l (a (d x))
    rw [hd]; exact hl x
  · intro x
    have step := hq (d x)
    rw [hd] at step
    have comp : (G.parent x).map e = ((G.parent x).map d).map a := by
      rw [Option.map_map, show a ∘ d = e from funext hd]
    have ne : (G.parent x).map e ≠ some v := by
      cases G.parent x with
      | none => simp
      | some y => simpa using hv y
    rcases hp x with h | ⟨p, hne, h, h'⟩
    · change f (e x) = _ at h
      rw [h, ite_eq_right ne] at step
      exact Or.inl (Option.map_injective ai (step.trans comp))
    · change f (e x) = some p at h
      change f p = _ at h'
      rw [h] at step
      by_cases he : p = v
      · subst p
        rw [ite_eq_left rfl, h'] at step
        exact Or.inl (Option.map_injective ai (step.trans comp))
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq he
      change a b = p at hb
      refine Or.inr ⟨b, fun y hy => hne y (by rw [← hd, hy, hb]), ?_, ?_⟩
      · apply Option.map_injective ai
        rw [ite_eq_right (mt Option.some.inj he)] at step
        exact step.trans (congrArg some hb.symm)
      · have last := hq b
        rw [hb, h', ite_eq_right ne] at last
        exact Option.map_injective ai (last.trans comp)

private theorem deleteTo {F G : LabeledForest} {k : ℕ} (ha : F.Acyclic) (hn : F.n = G.n + k)
    (e : Fin G.n → Fin F.n) (hi : Function.Injective e) (hl : ∀ x, G.label x = F.label (e x))
    (hp : ∀ x, Skips F G e x) :
    ∃ P : Fin (k + 1) → LabeledForest, P 0 = F ∧ Iso (P (Fin.last k)) G ∧
      (∀ j, (P j).Acyclic) ∧ ∀ j : Fin k, EditStep (P j.castSucc) (P j.succ) := by
  induction k generalizing F with
  | zero =>
    have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨hi, by simp [hn]⟩
    refine ⟨fun _ => F, rfl, ⟨Equiv.ofBijective e hb, ?_, hl⟩, fun _ => ha, Fin.elim0⟩
    intro x
    rcases hp x with h | ⟨p, h, -⟩
    · exact h.symm
    · obtain ⟨y, hy⟩ := hb.2 p
      exact (h y hy).elim
  | succ k ih =>
    have ns : ¬ Function.Surjective e := by
      intro h
      have hh := Fintype.card_le_of_surjective e h
      simp only [Fintype.card_fin] at hh
      omega
    obtain ⟨v, hv⟩ := not_forall.mp ns
    obtain ⟨H, hsize, hac, hdel, d, hd, hlabel, hpar⟩ :=
      deleteOutside ha e hi hl hp v (not_exists.mp hv)
    obtain ⟨P, h₀, hlast, hA, hS⟩ := ih hac (by omega) d hd hlabel hpar
    refine ⟨Fin.cases F P, by simp, ?_, ?_, ?_⟩
    · change Iso (Fin.cases F P (Fin.last k).succ) G
      rwa [Fin.cases_succ]
    · exact fun j => Fin.cases (by simpa using ha) (fun i => by simpa using hA i) j
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change EditStep F (Fin.cases F P (0 : Fin (k + 1)).succ)
        rw [Fin.cases_succ, h₀]
        exact .inr (.inl hdel)
      · simpa [← Fin.succ_castSucc] using hS i

private theorem tightPath_delete_size {F G : LabeledForest} (h : Deletes F G) :
    F.n = G.n + 1 := by
  obtain ⟨v, e, hi, hv, hs, -⟩ := h
  have image : Finset.univ.image e = ({v} : Finset (Fin F.n))ᶜ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, rfl⟩; exact hv x, hs y⟩
  have size := Finset.card_compl_add_card ({v} : Finset (Fin F.n))
  rw [← image, Finset.card_image_of_injective _ hi] at size
  simpa using size.symm

-- If a child and its parent both survive, they are still a child and its parent.
private theorem tightPath {k : ℕ} (P : Fin (k + 1) → LabeledForest) (G : LabeledForest)
    (hiso : Iso (P (Fin.last k)) G) (hs : ∀ j : Fin k, EditStep (P j.castSucc) (P j.succ)) :
    (P 0).n ≤ G.n + k ∧ ((P 0).n ≥ G.n + k →
      ∃ e : Fin G.n → Fin (P 0).n, Function.Injective e ∧ (∀ x, G.label x = (P 0).label (e x)) ∧
        ∀ x y, (P 0).parent (e x) = some (e y) → G.parent x = some y) := by
  induction k with
  | zero =>
    obtain ⟨e, hp, hl⟩ := hiso
    have hn : G.n = (P 0).n := by simpa using Fintype.card_congr e
    refine ⟨by omega, fun _ => ⟨e, e.injective, hl, ?_⟩⟩
    exact fun x y h => Option.map_injective e.injective ((hp x).trans h)
  | succ k ih =>
    obtain ⟨hsize, htail⟩ := ih (fun i => P i.succ) hiso fun i => hs i.succ
    change (P 1).n ≤ G.n + k at hsize
    have step : (P 0).n ≤ (P 1).n ∨ Deletes (P 0) (P 1) := by
      have s : EditStep (P 0) (P 1) := hs 0
      rcases s with ⟨a, -⟩ | h | ⟨_, a, ai, -⟩
      · left
        simpa using (Fintype.card_congr a).symm.le
      · exact Or.inr h
      · left
        simpa using Fintype.card_le_of_injective a ai
    rcases step with h | h
    · exact ⟨by omega, by omega⟩
    have bound := tightPath_delete_size h
    refine ⟨by omega, fun ht => ?_⟩
    rw [Fin.succ_zero_eq_one] at htail
    obtain ⟨e, hi, hl, hp⟩ := htail (by omega)
    obtain ⟨v, a, ai, av, _, al, ap⟩ := h
    refine ⟨a ∘ e, ai.comp hi, fun x => (hl x).trans (al _), fun x y hxy => hp x y ?_⟩
    change (P 0).parent (a (e x)) = some (a (e y)) at hxy
    have h := ap (e x)
    rw [hxy, ite_eq_right (mt Option.some.inj (av _))] at h
    exact Option.map_injective ai h

/-! ### The incidence tree and the target star -/

private abbrev Edges := List (ℕ × ℕ)

private def tree (n : ℕ) (rows : Edges) : Edges :=
  (0, 0) :: (List.replicate n (1, 1) ++ rows)

private def leaves (es : Edges) (code : ℕ × ℕ → ℕ) : Edges :=
  es.zipIdx.map fun p => (code p.1, p.2 + 2)

private def incidence (es : Edges) : Edges :=
  leaves es (fun e => e.1 + 2) ++ leaves es (fun e => e.2 + 2)

private def star (es : Edges) : Edges := leaves es (fun _ => 1)

private def trees (n k : ℕ) (es : Edges) : UnorderedTreeEditDistanceInstance :=
  (tree n (incidence es), tree (n - k) (star es), es.length + k)

private abbrev Node (n m : ℕ) := Option (Fin n ⊕ Fin m)

-- The two summands index the repeated vertex rows and the remaining leaf rows.
private def node (n : ℕ) {rows : Edges} {m : ℕ} (h : rows.length = m) :
    Node n m ≃ Fin (ofList (tree n rows)).n :=
  (Equiv.optionCongr finSumFinEquiv).trans ((finSuccEquiv _).symm.trans
    (finCongr (by simp [ofList, tree, h])))

private theorem childAt {t : Edges} {x p : Fin t.length} {l : ℕ}
    (hr : t[x.val] = (p.val + 1, l)) :
    (ofList t).label x = l ∧ (ofList t).parent x = some p := by
  simp [ofList, Fin.getElem_fin, hr, p.isLt]

private theorem branch {n m : ℕ} {rows : Edges} (h : rows.length = m) (i : Fin n) :
    (ofList (tree n rows)).label (node n h (some (.inl i))) = 1 ∧
    (ofList (tree n rows)).parent (node n h (some (.inl i))) = some (node n h none) := by
  apply childAt
  have hi : i.val < (List.replicate n ((1, 1) : ℕ × ℕ)).length := by simp
  change (tree n rows)[i.val + 1]'(by simp [tree]; omega) = (1, 1)
  simp only [tree, List.getElem_cons_succ, List.getElem_append_left hi, List.getElem_replicate]

private theorem tip {n m : ℕ} {rows : Edges} (h : rows.length = m) (j : Fin m)
    (p : Fin (ofList (tree n rows)).n) (l : ℕ)
    (hr : rows[j.val]'(by omega) = (p.val + 1, l)) :
    (ofList (tree n rows)).label (node n h (some (.inr j))) = l ∧
    (ofList (tree n rows)).parent (node n h (some (.inr j))) = some p := by
  apply childAt
  have hi : (List.replicate n ((1, 1) : ℕ × ℕ)).length ≤ n + j.val := by simp
  change (tree n rows)[n + j.val + 1]'(by simp [tree, h]) = (p.val + 1, l)
  simp only [tree, List.getElem_cons_succ, List.getElem_append_right hi,
    List.length_replicate, Nat.add_sub_cancel_left, hr]

private theorem tree_ok {n : ℕ} {rows : Edges} (h : ∀ p ∈ rows, 1 ≤ p.1 ∧ p.1 ≤ n + 1) :
    (∀ p ∈ tree n rows, p.1 ≤ (tree n rows).length) ∧ (ofList (tree n rows)).IsTree := by
  have bound (i : ℕ) (hi : i < (tree n rows).length) :
      (tree n rows)[i].1 ≤ i ∧ ((tree n rows)[i].1 = 0 → i = 0) := by
    cases i with
    | zero => simp [tree]
    | succ i =>
      simp only [tree, List.getElem_cons_succ]
      by_cases he : i < (List.replicate n ((1, 1) : ℕ × ℕ)).length
      · rw [List.getElem_append_left he, List.getElem_replicate]
        simp
      · rw [List.getElem_append_right (Nat.le_of_not_lt he)]
        simp only [List.length_replicate] at he ⊢
        have := h _ (List.getElem_mem (l := rows) (n := i - n) (by simp [tree] at hi; omega))
        omega
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact (bound i hi).1.trans hi.le
  have step (x : Fin (ofList (tree n rows)).n) :
      ((ofList (tree n rows)).parent x = none → x.val = 0) ∧
      ∀ y, (ofList (tree n rows)).parent x = some y → y.val < x.val := by
    have hx : x.val < (tree n rows).length := x.isLt
    have hb := bound x.val hx
    simp only [ofList, Fin.getElem_fin]
    cases he : (tree n rows)[x.val].1 with
    | zero => exact ⟨fun _ => hb.2 he, by simp⟩
    | succ k =>
      rw [he] at hb
      simp [show k < (tree n rows).length by omega]
      omega
  refine ⟨?_, ⟨⟨0, by simp [ofList, tree]⟩, rfl, fun x hx => Fin.ext ((step x).1 hx)⟩⟩
  intro x hx
  have cycle := Relation.TransGen.lift (p := fun u v : ℕ => u > v)
    (r := fun i j => (ofList (tree n rows)).parent i = some j) Fin.val
    (fun a b hab => (step a).2 b hab) x x hx
  change Relation.TransGen (· > ·) x.val x.val at cycle
  rw [Relation.transGen_eq_self] at cycle
  exact (lt_irrefl _ cycle)

private theorem trees_ok {n k : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (trees n k es) := by
  have src : ∀ p ∈ incidence es, 1 ≤ p.1 ∧ p.1 ≤ n + 1 := by
    intro p hp
    rcases List.mem_append.mp hp with ha | ha <;>
      obtain ⟨⟨e, j⟩, hej, rfl⟩ := List.mem_map.mp ha <;>
      have := h e (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hej)) <;>
      dsimp <;> omega
  have dst : ∀ p ∈ star es, 1 ≤ p.1 ∧ p.1 ≤ n - k + 1 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    simp
  exact ⟨(tree_ok src).1, (tree_ok dst).1, (tree_ok src).2, (tree_ok dst).2⟩

private theorem incidence_length (es : Edges) : (incidence es).length = es.length + es.length := by
  simp [incidence, leaves]

private theorem star_length (es : Edges) : (star es).length = es.length := by
  simp [star, leaves]

private theorem starTip (b : ℕ) (es : Edges) (j : Fin es.length) :
    let t := node b (star_length es)
    let G := ofList (tree b (star es))
    G.label (t (some (.inr j))) = j.val + 2 ∧ G.parent (t (some (.inr j))) = some (t none) := by
  apply tip
  simp only [star, leaves, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  rfl

section Cover

variable {n k : ℕ} {es : Edges} (ok : ∀ e ∈ es, e.1 < n ∧ e.2 < n)

private abbrev Copy (es : Edges) := Fin es.length ⊕ Fin es.length

private def endpoint : Copy es → Fin n
  | .inl j => ⟨es[j].1, (ok _ (List.getElem_mem j.isLt)).1⟩
  | .inr j => ⟨es[j].2, (ok _ (List.getElem_mem j.isLt)).2⟩

private theorem sourceTip (z : Copy es) :
    let s := node n (incidence_length es)
    let F := ofList (tree n (incidence es))
    let x := s (some (.inr (finSumFinEquiv z)))
    F.label x = (Sum.elim id id z).val + 2 ∧
      F.parent x = some (s (some (.inl (endpoint ok z)))) := by
  apply tip
  cases z with
  | inl j =>
    have h : j.val < (leaves es (fun e => e.1 + 2)).length := by simp [leaves]
    simp only [incidence, finSumFinEquiv_apply_left, Fin.val_castAdd, List.getElem_append_left h]
    simp only [leaves, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rfl
  | inr j =>
    have h : (leaves es (fun e => e.1 + 2)).length ≤ es.length + j.val := by simp [leaves]
    simp only [incidence, finSumFinEquiv_apply_right, Fin.val_natAdd, List.getElem_append_right h]
    simp only [leaves, List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left,
      List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rfl

-- Match each edge leaf of the star to a copy whose parent is in the cover, and
-- its vertex rows to the complement of the cover.
private theorem ofCover (c : Finset (Fin n)) (hc : c.card = k)
    (hit : ∀ j, endpoint ok (.inl j) ∈ c ∨ endpoint ok (.inr j) ∈ c) :
    UnorderedTreeEditDistanceFeasible (trees n k es) := by
  let F := ofList (tree n (incidence es))
  let G := ofList (tree (n - k) (star es))
  let s := node n (incidence_length es)
  let t := node (n - k) (star_length es)
  let f := (Finset.equivFinOfCardEq (s := cᶜ) (n := n - k)
    (by rw [Finset.card_compl, Fintype.card_fin, hc])).symm
  have ex (j : Fin es.length) : ∃ z : Copy es, Sum.elim id id z = j ∧ endpoint ok z ∈ c := by
    rcases hit j with h | h
    · exact ⟨.inl j, rfl, h⟩
    · exact ⟨.inr j, rfl, h⟩
  choose d hd hd' using ex
  let a : Node (n - k) es.length → Node n (es.length + es.length) :=
    Option.map (Sum.map (fun i => (f i).val) (finSumFinEquiv ∘ d))
  let e := s ∘ a ∘ t.symm
  have he (x) : e (t x) = s (a x) := by simp [e]
  have hk : k ≤ n := by simpa [hc] using c.card_le_univ
  refine ⟨es.length + k, le_rfl, deleteTo (F := F) (G := G) (trees_ok (k := k) ok).2.2.1.1
    ?_ e ?_ ?_ ?_⟩
  · simp only [F, G, ofList, tree, List.length_cons, List.length_append, List.length_replicate,
      incidence_length, star_length]
    omega
  · have di : Function.Injective d :=
      Function.LeftInverse.injective (g := Sum.elim id id) hd
    exact s.injective.comp ((Option.map_injective (Sum.map_injective.mpr
      ⟨Subtype.val_injective.comp f.injective, finSumFinEquiv.injective.comp di⟩)).comp
        t.symm.injective)
  · intro x
    obtain ⟨(_ | (i | j)), rfl⟩ := t.surjective x <;> rw [he]
    · rfl
    · exact (branch (star_length es) i).1.trans (branch (incidence_length es) (f i).val).1.symm
    · have h := (sourceTip ok (d j)).1
      rw [hd] at h
      exact (starTip _ es j).1.trans h.symm
  · intro x
    obtain ⟨(_ | (i | j)), rfl⟩ := t.surjective x <;> unfold Skips <;> rw [he]
    · exact Or.inl rfl
    · left
      rw [(branch (star_length es) i).2, Option.map_some, he]
      exact (branch (incidence_length es) (f i).val).2
    · refine Or.inr ⟨s (some (.inl (endpoint ok (d j)))), ?_, (sourceTip ok (d j)).2, ?_⟩
      · intro y hy
        obtain ⟨z, rfl⟩ := t.surjective y
        rw [he] at hy
        have h := s.injective hy
        rcases z with _ | (i | l)
        · contradiction
        · have h' : (f i).val = endpoint ok (d j) := Sum.inl.inj (Option.some.inj h)
          exact Finset.mem_compl.mp (f i).property (h'.symm ▸ hd' j)
        · simp [a] at h
      · rw [(starTip _ es j).2, Option.map_some, he]
        exact (branch (incidence_length es) _).2

-- The complement of the surviving vertex rows is a cover. A retained edge leaf
-- cannot have a surviving vertex as its parent, since its final parent is the root.
private theorem toCover (hk : k ≤ n) (h : UnorderedTreeEditDistanceFeasible (trees n k es)) :
    ∃ c : Finset (Fin n), c.card = k ∧
      ∀ j, endpoint ok (.inl j) ∈ c ∨ endpoint ok (.inr j) ∈ c := by
  let F := ofList (tree n (incidence es))
  let G := ofList (tree (n - k) (star es))
  let s := node n (incidence_length es)
  let t := node (n - k) (star_length es)
  obtain ⟨q, hq, P, h₀, he, _, hs⟩ := h
  change q ≤ es.length + k at hq
  change P 0 = F at h₀
  have ht := (tightPath P G he hs).2
  rw [h₀] at ht
  obtain ⟨e, hi, hl, hp⟩ := ht (by
    simp only [F, G, ofList, tree, List.length_cons, List.length_append, List.length_replicate,
      incidence_length, star_length]
    omega)
  have vertices (i : Fin (n - k)) : ∃ u : Fin n, e (t (some (.inl i))) = s (some (.inl u)) := by
    have h : F.label (e (t (some (.inl i)))) = 1 :=
      (hl _).symm.trans (branch (star_length es) i).1
    obtain ⟨(_ | (u | l)), hx⟩ := s.surjective (e (t (some (.inl i)))) <;> rw [← hx] at h
    · exact (Nat.zero_ne_one h).elim
    · exact ⟨u, hx.symm⟩
    · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective l
      have h' := (sourceTip ok z).1.symm.trans h
      omega
  choose f hf using vertices
  have fi : Function.Injective f := by
    intro i j hij
    exact Sum.inl.inj (Option.some.inj (t.injective (hi (by rw [hf, hf, hij]))))
  let kept := Finset.univ.image f
  refine ⟨keptᶜ, ?_, fun j => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, show kept.card = n - k by
      simp [kept, Finset.card_image_of_injective _ fi]]
    omega
  let x := t (some (.inr j))
  have h : F.label (e x) = j.val + 2 := (hl x).symm.trans (starTip _ es j).1
  obtain ⟨(_ | (u | l)), hx⟩ := s.surjective (e x) <;> rw [← hx] at h
  · change 0 = j.val + 2 at h
    omega
  · have h' := (branch (incidence_length es) u).1.symm.trans h
    omega
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective l
  have hj : Sum.elim id id z = j := Fin.ext (Nat.add_right_cancel
    ((sourceTip ok z).1.symm.trans h))
  have lost : endpoint ok z ∈ keptᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨i, _, hu⟩ := Finset.mem_image.mp hm
    have hpar := hp x (t (some (.inl i))) (by rw [← hx, hf, hu]; exact (sourceTip ok z).2)
    have heq := t.injective (Option.some.inj ((starTip (n - k) es j).2.symm.trans hpar))
    contradiction
  subst j
  cases z with
  | inl i => exact Or.inl lost
  | inr i => exact Or.inr lost

end Cover

private theorem feasible_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ c : Finset (Fin n), c.card = k ∧ (toGraph n bits).IsVertexCover (c : Set (Fin n))) ↔
      UnorderedTreeEditDistanceFeasible (trees n k (edgesOfBits n bits)) := by
  have ok : ∀ e ∈ edgesOfBits n bits, e.1 < n ∧ e.2 < n := fun _ hm =>
    ⟨(edge_increasing hm).1.trans (edge_increasing hm).2, (edge_increasing hm).2⟩
  constructor
  · rintro ⟨c, hc, h⟩
    apply ofCover ok c hc
    intro j
    have hm := List.getElem_mem (l := edgesOfBits n bits) j.isLt
    obtain ⟨huv, hv⟩ := edge_increasing hm
    apply h (v := endpoint ok (.inl j)) (w := endpoint ok (.inr j))
    exact ⟨fun he => huv.ne (congrArg Fin.val he), (mem_edges hb huv hv).mp hm⟩
  · intro h
    obtain ⟨c, hc, hit⟩ := toCover ok hk h
    have aux (u v : Fin n) (ha : (toGraph n bits).Adj u v) (huv : u.val < v.val) :
        u ∈ c ∨ v ∈ c := by
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((mem_edges hb huv v.isLt).mpr ha.2)
      have hu : endpoint ok (.inl ⟨j, hj⟩) = u := Fin.ext (congrArg Prod.fst he)
      have hv : endpoint ok (.inr ⟨j, hj⟩) = v := Fin.ext (congrArg Prod.snd he)
      rw [← hu, ← hv]
      exact hit _
    refine ⟨c, hc, ?_⟩
    intro u v ha
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha.ne) with hu | hv
    · exact aux u v ha hu
    · exact (aux v u ha.symm hv).symm

/-! ### Canonical bit strings -/

private abbrev Parsed := ℕ × Edges × ℕ × ℕ

-- The existing Karp parser outputs the vertex count, edge list, size and an unused field.
-- On malformed inputs it emits no bits, so return an impossible size instead.
private def parseGraph (x : List Bool) : Parsed :=
  (bitDecode (cliqueToDensest x)).elim (0, [], 1, 0) id

private theorem parse_invalid {x : List Bool} (h : cliqueToDensest x = []) :
    parseGraph x = (0, [], 1, 0) := by
  rw [parseGraph, h]
  rfl

private theorem parse_valid {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    parseGraph (encodeKG k n bits) = (n, edgesOfBits n bits, k, k.choose 2) := by
  simp [parseGraph, cliqueToDensest, hb, bitDecode_bitEncode]

private theorem parse_bound (x : List Bool) : (parseGraph x).1 ≤ (bitEncode x).length := by
  apply le_trans _ (PolyRaw.length_le_encode_list x)
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [parse_invalid (by simp [cliqueToDensest, hx])]
    exact Nat.zero_le _
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · rw [parse_valid hb]
    simp [encodeKG]; omega
  · rw [parse_invalid (by simp [cliqueToDensest, hb])]
    exact Nat.zero_le _

private def reduce (x : List Bool) : UnorderedTreeEditDistanceInstance :=
  let p := parseGraph x
  if p.1 < p.2.2.1 then ([], [], 0) else trees p.1 p.2.2.1 p.2.1

private theorem polyParse : PolyRaw parseGraph := by
  have hc : PolyCanonical Parsed := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  have hd : FrameLoop.PolyDecodable Parsed := by
    repeat' first
      | exact FrameLoop.polyDecodable_nat
      | apply FrameLoop.polyDecodable_prod
      | apply FrameLoop.polyDecodable_list
  exact PolyRaw.of_bits
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      (PolyRaw.decodeElim hc hd PolyRaw.id (0, [], 1, 0)))

private theorem polyTree {b : List Bool → ℕ} {rows : List Bool → Edges}
    (hb : PolyRaw b) (h : ∀ x, b x ≤ (bitEncode x).length) (hr : PolyRaw rows) :
    PolyRaw fun x => tree (b x) (rows x) := by
  have hs := PolyRaw.range hb Polynomial.X (fun x => by simpa using h x)
  have hv := PolyRaw.listMap (f := fun _ _ => ((1, 1) : ℕ × ℕ)) hs (PolyRaw.const _)
  exact (PolyRaw.cons (PolyRaw.const (0, 0)) (hv.append hr)).congr fun x => by
    simp [tree, List.map_const']

private theorem polyReduce : PolyRaw reduce := by
  have hn := polyParse.comp PolyRaw.fst
  have hk := ((polyParse.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have he := (polyParse.comp PolyRaw.snd).comp PolyRaw.fst
  have rows (code : ℕ × ℕ → ℕ) (hc : PolyRaw code) :
      PolyRaw fun x => leaves (parseGraph x).2.1 code :=
    PolyRaw.listMapIdx (f := fun _ p => (code p.1, p.2 + 2)) he
      (((PolyRaw.snd.comp PolyRaw.fst).comp hc).pair
        ((PolyRaw.snd.comp PolyRaw.snd).natAdd (PolyRaw.const 2)))
  have src := polyTree hn parse_bound ((rows _ (PolyRaw.fst.natAdd (PolyRaw.const 2))).append
    (rows _ (PolyRaw.snd.natAdd (PolyRaw.const 2))))
  have dst := polyTree (hn.natSub hk) (fun x => (Nat.sub_le _ _).trans (parse_bound x))
    (rows _ (PolyRaw.const 1))
  have cost := (he.comp PolyRaw.length).natAdd hk
  refine (PolyRaw.ite ((hn.pair hk).comp PolyRaw.natLt) (PolyRaw.const ([], [], 0))
    (src.pair (dst.pair cost))).congr fun x => ?_
  simp only [reduce, decide_eq_true_eq]
  rfl

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = unorderedTreeEditDistanceDec (bitEncode (reduce x)) := by
  have reject : unorderedTreeEditDistanceDec
      (bitEncode (([], [], 0) : UnorderedTreeEditDistanceInstance)) = false := by
    simp only [unorderedTreeEditDistanceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨⟨_, _, ⟨_, r, _⟩, _⟩, _⟩
    exact Fin.elim0 r
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [reduce, parse_invalid (by simp [cliqueToDensest, hx]), ite_eq_left (by decide), reject]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · rw [reduce, parse_valid hb]
    refine Bool.eq_iff_iff.mpr ?_
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    dsimp only
    split
    · rw [reject]
      refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨c, hc, _⟩
      have : k ≤ n := by simpa [hc] using c.card_le_univ
      omega
    · have ok : ∀ e ∈ edgesOfBits n bits, e.1 < n ∧ e.2 < n := fun _ hm =>
        ⟨(edge_increasing hm).1.trans (edge_increasing hm).2, (edge_increasing hm).2⟩
      simp only [unorderedTreeEditDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
      rw [and_iff_right (trees_ok ok), feasible_iff hb (by omega)]
  · rw [reduce, parse_invalid (by simp [cliqueToDensest, hb]), ite_eq_left (by decide), reject]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to UNORDERED TREE EDIT DISTANCE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Zhang, Statman and Shasha (1992). -/
public theorem satDec_polyManyOneRed_unorderedTreeEditDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unorderedTreeEditDistanceDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨bitEncode ∘ reduce, polyReduce.isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
