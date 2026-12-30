/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumSubforestDefs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import Mathlib.Combinatorics.Hall.Finite
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.List.Perm.Subperm

/-!
# MAXIMUM SUBFOREST belongs to NP

The verifier checks Hall obstructions to subtree embeddings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubforest

open SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open InducedSubgraphWithPropertyPi (SimpleEdgeList)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MinimumEquivalentDigraph (length_encode_list_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev State (m n : ℕ) := (Fin m × Fin m) × (Fin n × Fin n)

variable {m n : ℕ} {T : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}

/-! ## Extending a partial match along the unique paths in a tree -/

-- A state records the previous and current vertices of both walks. At a root
-- the two entries coincide. A child may not go back along the incoming edge.
private def Children (T : SimpleGraph (Fin m)) (p : Fin m × Fin m) : Set (Fin m) :=
  {x | T.Adj p.2 x ∧ x ≠ p.1}

private def Expands (T : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n))
    (R : State m n → Prop) (s : State m n) (f : Fin m → Fin n) : Prop :=
  Set.InjOn f (Children T s.1) ∧ ∀ x ∈ Children T s.1,
    f x ∈ Children G s.2 ∧ R ((s.1.2, x), (s.2.2, f x))

-- The largest family of states closed under choosing distinct images for all children.
private def Viable (T : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (s : State m n) : Prop :=
  ∃ R : State m n → Prop, R s ∧ ∀ t, R t → ∃ f, Expands T G R t f

private theorem viable_of_expands {s : State m n} {f : Fin m → Fin n}
    (h : Expands T G (Viable T G) s f) : Viable T G s := by
  refine ⟨fun t => t = s ∨ Viable T G t, Or.inl rfl, ?_⟩
  rintro t (rfl | ⟨R, ht, hr⟩)
  · exact ⟨f, h.1, fun x hx => ⟨(h.2 x hx).1, Or.inr (h.2 x hx).2⟩⟩
  · obtain ⟨g, hi, hg⟩ := hr t ht
    exact ⟨g, hi, fun x hx => ⟨(hg x hx).1, Or.inr ⟨R, (hg x hx).2, hr⟩⟩⟩

-- In a forest a walk with no immediate reversal is a path.
private theorem injective_of_local (hT : T.Connected) (hG : G.IsAcyclic) (f : T →g G)
    (hl : ∀ u, Set.InjOn f (T.neighborSet u)) : Function.Injective f := by
  have paths {u v} (p : T.Walk u v) (hp : p.IsPath) : (p.map f).IsPath := by
    induction p with
    | nil => simp
    | @cons u w v e p ih =>
      obtain ⟨ht, hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
      rw [Walk.map_cons, Walk.cons_isPath_iff]
      refine ⟨ih ht, fun hm => ?_⟩
      have eq := hG.eq_snd_of_adj_start (ih ht) (f.map_adj e.symm) hm
      cases p with
      | nil => exact (f.map_adj e).ne eq
      | @cons _ z _ d q =>
        rw [Walk.map_cons, Walk.snd_cons] at eq
        exact hn (by rw [hl w e.symm d eq]; simp)
  intro u v he
  obtain ⟨p, hp⟩ := (hT u v).exists_isPath
  have closed {a b : Fin n} (q : G.Walk a b) (hq : q.IsPath) (hab : a = b) : q.length = 0 := by
    subst b
    rw [Subtype.mk.inj ((hG.subsingleton_path a a).elim ⟨q, hq⟩ ⟨.nil, by simp⟩)]
    rfl
  apply Walk.eq_of_length_eq_zero (p := p)
  rw [← Walk.length_map f]
  exact closed _ (paths p hp) he

private def follow (F : State m n → Fin m → Fin n) (seed : State m n) :
    {u r : Fin m} → T.Walk u r → State m n
  | _, _, .nil => seed
  | u, _, .cons _ p =>
    let s := follow F seed p
    ((s.1.2, u), (s.2.2, F s u))

private theorem contains_of_viable (hT : T.IsTree) (hG : G.IsAcyclic) {r : Fin m} {v : Fin n}
    (h : Viable T G ((r, r), (v, v))) : T ⊑ G := by
  classical
  obtain ⟨R, hr, hex⟩ := h
  have : Nonempty (Fin n) := ⟨v⟩
  choose! F hF using hex
  let run (u z : Fin m) (p : T.Walk u z) := follow F ((z, z), (v, v)) p
  have inv {u} (p : T.Walk u r) (hp : p.IsPath) :
      R (run u r p) ∧ (run u r p).1 = (p.snd, u) := by
    induction p with
    | nil => exact ⟨hr, rfl⟩
    | @cons u w r e p ih =>
      obtain ⟨ht, hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
      obtain ⟨hs, he⟩ := ih hr ht
      have hc : u ∈ Children T (run w r p).1 := by
        rw [he]
        exact ⟨e.symm, fun eq => hn (by rw [eq]; exact p.getVert_mem_support 1)⟩
      refine ⟨((hF _ hs).2 u hc).2, ?_⟩
      change ((run w r p).1.2, u) = _
      rw [he, Walk.snd_cons]
  choose P hP huniq using fun u => hT.existsUnique_path u r
  let s (u : Fin m) := run u r (P u)
  let f (u : Fin m) := (s u).2.2
  have par (u) : (s u).2.1 = f (s u).1.1 := by
    suffices ∀ (p : T.Walk u r), p.IsPath → (run u r p).2.1 = f p.snd by
      have he : (s u).1 = _ := (inv _ (hP u)).2
      rw [he]
      exact this _ (hP u)
    intro p hp
    cases p with
    | nil =>
      change v = (run r r (P r)).2.2
      rw [← huniq r .nil (by simp)]
      rfl
    | @cons _ w _ e p =>
      rw [Walk.snd_cons, huniq w p hp.of_cons]
      rfl
  have next (u x) (hx : x ∈ Children T (s u).1) :
      f x = F (s u) x ∧ f x ∈ Children G (s u).2 := by
    have he : (s u).1 = _ := (inv _ (hP u)).2
    have hxu := hx
    rw [he] at hxu
    have ha : T.Adj u x := hxu.1
    have hpath : (Walk.cons ha.symm (P u)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hP u, fun hm => hxu.2
        (hT.isAcyclic.eq_snd_of_adj_start (hP u) ha hm)⟩
    have eq : f x = F (s u) x := by
      change (run x r (P x)).2.2 = _
      rw [← huniq _ _ hpath]
      rfl
    exact ⟨eq, eq.symm ▸ ((hF _ (inv _ (hP u)).1).2 x hx).1⟩
  have child {u x} (ha : T.Adj u x) (hn : x ≠ (s u).1.1) : x ∈ Children T (s u).1 := by
    exact ⟨by rw [show (s u).1 = _ from (inv _ (hP u)).2]; exact ha, hn⟩
  have adj {u x} (ha : T.Adj u x) : G.Adj (f u) (f x) := by
    by_cases hn : x = (s u).1.1
    · have hm : x ∈ (P u).support := by
        rw [hn, show (s u).1 = _ from (inv _ (hP u)).2]
        exact (P u).getVert_mem_support 1
      have hn' : u ≠ (s x).1.1 := by
        rw [show (s x).1 = _ from (inv _ (hP x)).2]
        have hnot := hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
          (hP u).reverse (hP x).reverse ha (by simpa using hm)
        rw [Walk.support_reverse, List.mem_reverse] at hnot
        exact fun e => hnot (by rw [e]; exact (P x).getVert_mem_support 1)
      exact ((next x u (child ha.symm hn')).2.1).symm
    · exact (next u x (child ha hn)).2.1
  let g : T →g G := ⟨f, @adj⟩
  refine ⟨g.toCopy (injective_of_local hT.connected hG g ?_)⟩
  intro u x hx y hy eq
  change f x = f y at eq
  by_cases ex : x = (s u).1.1
  · by_cases ey : y = (s u).1.1
    · exact ex.trans ey.symm
    · exact ((next u y (child hy ey)).2.2 (by rw [← eq, ex, par])).elim
  by_cases ey : y = (s u).1.1
  · exact ((next u x (child hx ex)).2.2 (by rw [eq, ey, par])).elim
  have cx := child hx ex
  have cy := child hy ey
  rw [(next _ _ cx).1, (next _ _ cy).1] at eq
  exact (hF _ (inv _ (hP u)).1).1 cx cy eq

/-! ## Hall obstructions -/

private abbrev Key := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Row := Key × List ℕ × List ℕ
private abbrev Table := List Row

private def key (s : State m n) : Key :=
  ((s.1.1, s.1.2), (s.2.1, s.2.2))

private def Forward (E : Edges) (p : ℕ × ℕ) (x : ℕ) : Prop :=
  x ≠ p.1 ∧ p.2 ≠ x ∧ ((p.2, x) ∈ E ∨ (x, p.2) ∈ E)

private theorem forward_iff {E : Edges} {p u x : Fin m} :
    Forward E (p, u) x ↔ x ∈ Children (edgeGraph m E) (p, u) := by
  simp only [Forward, Children, Set.mem_ofPred_eq, edgeGraph, fromRel_adj, Fin.val_inj, ne_eq]
  exact and_comm

-- S is a set of children whose possible images all lie in a smaller list N.
-- Pairs not covered by N must themselves be ruled out in the table.
private def Obstructs (m : ℕ) (A B : Edges) (U : List ℕ) (D : Table) (a : Row) : Prop :=
  a.2.1.Nodup ∧ a.2.2.length < a.2.1.length ∧
    ∀ x ∈ a.2.1, x < m ∧ Forward A a.1.1 x ∧
      ∀ y ∈ U, Forward B a.1.2 y → y ∈ a.2.2 ∨
        ((a.1.1.2, x), (a.1.2.2, y)) ∈ D.map Prod.fst

private def Excludes (m : ℕ) (A B : Edges) (U : List ℕ) (D : Table) : Prop :=
  (∀ y ∈ U, ((0, 0), (y, y)) ∈ D.map Prod.fst) ∧ ∀ a ∈ D, Obstructs m A B U D a

variable {A B : Edges} {D : Table}

private theorem excluded_step (hc : Excludes m A B (List.range n) D)
    (f : (edgeGraph m A).Copy (edgeGraph n B)) {p u : Fin m}
    (h : key ((p, u), (f p, f u)) ∈ D.map Prod.fst) :
    ∃ x ∈ Children (edgeGraph m A) (p, u), key ((u, x), (f u, f x)) ∈ D.map Prod.fst := by
  obtain ⟨⟨k, S, N⟩, ha, rfl'⟩ := List.mem_map.mp h
  change k = _ at rfl'
  subst k
  obtain ⟨hd, hlt, hrow⟩ := hc.2 _ ha
  by_contra! hno
  let g (i : Fin S.length) : Fin m := ⟨S.get i, (hrow _ (S.get_mem i)).1⟩
  have gi : Function.Injective g := fun _ _ e => List.nodup_iff_injective_get.mp hd
    (congrArg Fin.val e)
  have hN (i) : (f (g i)).val ∈ N := by
    obtain ⟨-, hx, hy⟩ := hrow _ (S.get_mem i)
    have hchild : g i ∈ Children (edgeGraph m A) (p, u) := forward_iff.mp hx
    have hmap : f (g i) ∈ Children (edgeGraph n B) (f p, f u) :=
      ⟨f.toHom.map_adj hchild.1, fun e => hchild.2 (f.injective e)⟩
    exact (hy _ (List.mem_range.mpr (f (g i)).isLt) (forward_iff.mpr hmap)).resolve_right
      (hno _ hchild)
  let inj (i : Fin S.length) : ↥N.toFinset := ⟨_, List.mem_toFinset.mpr (hN i)⟩
  have hi : Function.Injective inj := fun _ _ e =>
    gi (f.injective (Fin.ext (congrArg Subtype.val e)))
  have hle := Fintype.card_le_of_injective inj hi
  rw [Fintype.card_fin, Fintype.card_coe] at hle
  exact hlt.not_ge (hle.trans (List.toFinset_card_le N))

private theorem excludes_sound (hT : (edgeGraph m A).IsTree)
    (hc : Excludes m A B (List.range n) D) : (edgeGraph m A).Free (edgeGraph n B) := by
  rintro ⟨f⟩
  -- A copy would let us follow the obstructions along an arbitrarily long path.
  obtain ⟨v⟩ := hT.connected.nonempty
  let r : Fin m := ⟨0, Nat.zero_lt_of_lt v.isLt⟩
  have long (k : ℕ) : ∃ (u : Fin m) (p : (edgeGraph m A).Walk u r),
      p.IsPath ∧ p.length = k ∧
      key ((p.snd, u), (f p.snd, f u)) ∈ D.map Prod.fst := by
    induction k with
    | zero => exact ⟨r, .nil, by simp, rfl, hc.1 _ (List.mem_range.mpr (f r).isLt)⟩
    | succ k ih =>
      obtain ⟨u, p, hp, hl, h⟩ := ih
      obtain ⟨x, ⟨ha, hn⟩, hh⟩ := excluded_step hc f h
      refine ⟨x, .cons ha.symm p, (Walk.cons_isPath_iff _ _).mpr ⟨hp, fun hm => ?_⟩,
        by rw [Walk.length_cons, hl], ?_⟩
      · exact hn (hT.isAcyclic.eq_snd_of_adj_start hp ha hm)
      · rwa [Walk.snd_cons]
  obtain ⟨u, p, hp, hl, -⟩ := long m
  exact (Nat.lt_irrefl m) (by simpa [hl] using hp.length_lt)

-- The complement of viability has one Hall witness per state.
private theorem deficiency (s : State m n) (hs : ¬ Viable T G s) :
    ∃ (S : Finset {x // x ∈ Children T s.1}) (N : Finset (Fin n)), N.card < S.card ∧
      ∀ x ∈ S, ∀ y ∈ Children G s.2, y ∈ N ∨ ¬ Viable T G ((s.1.2, x.val), (s.2.2, y)) := by
  classical
  let L := {x // x ∈ Children T s.1}
  let candidates (x : L) := Finset.univ.filter fun y =>
    y ∈ Children G s.2 ∧ Viable T G ((s.1.2, x.val), (s.2.2, y))
  have fail : ¬ ∀ S : Finset L, S.card ≤ (S.biUnion candidates).card := by
    intro hall
    obtain ⟨g, hi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
    let f (x : Fin m) := if h : x ∈ Children T s.1 then g ⟨x, h⟩ else s.2.2
    apply hs
    apply viable_of_expands (f := f)
    constructor
    · intro x hx y hy he
      simp only [f, dite_eq_left hx, dite_eq_left hy] at he
      exact congrArg Subtype.val (hi he)
    · intro x hx
      rw [show f x = g ⟨x, hx⟩ from dite_eq_left hx]
      exact (Finset.mem_filter.mp (hg ⟨x, hx⟩)).2
  obtain ⟨S, hS⟩ := not_forall.mp fail
  refine ⟨S, S.biUnion candidates, lt_of_not_ge hS, fun x hx y hy => ?_⟩
  exact or_iff_not_imp_left.mpr fun hn hv => hn (Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hv⟩⟩)

private def SmallRow (b : ℕ) (a : Row) : Prop :=
  (a.1.1.1 ≤ b ∧ a.1.1.2 ≤ b) ∧ (a.1.2.1 ≤ b ∧ a.1.2.2 ≤ b) ∧
  (a.2.1.length ≤ b ∧ ∀ x ∈ a.2.1, x ≤ b) ∧ (a.2.2.length ≤ b ∧ ∀ y ∈ a.2.2, y ≤ b)

private theorem excludes_complete (hT : (edgeGraph m A).IsTree) (hG : (edgeGraph n B).IsAcyclic)
    (hf : (edgeGraph m A).Free (edgeGraph n B)) {b : ℕ} (hm : m ≤ b) (hn : n ≤ b) :
    ∃ D, Excludes m A B (List.range n) D ∧ D.length ≤ b * b * (b * b) ∧ ∀ a ∈ D, SmallRow b a := by
  classical
  let I := {s : State m n // ¬ Viable (edgeGraph m A) (edgeGraph n B) s}
  choose S N hlt hw using fun i : I => deficiency i.val i.property
  let row (i : I) : Row := (key i.val, (S i).toList.map fun x => x.val.val,
    (N i).toList.map Fin.val)
  let D := (Finset.univ : Finset I).toList.map row
  have marked (s : State m n) (hs : ¬ Viable (edgeGraph m A) (edgeGraph n B) s) :
      key s ∈ D.map Prod.fst := List.mem_map_of_mem
    (List.mem_map_of_mem (a := (⟨s, hs⟩ : I)) (by simp))
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v⟩ := hT.connected.nonempty
    let r : Fin m := ⟨0, Nat.zero_lt_of_lt v.isLt⟩
    intro y hy
    let w : Fin n := ⟨y, List.mem_range.mp hy⟩
    exact marked ((r, r), (w, w)) fun h => hf (contains_of_viable hT hG h)
  · simp only [D, List.forall_mem_map]
    intro i _
    refine ⟨(S i).nodup_toList.map (fun _ _ e => Subtype.ext (Fin.ext e)),
      by simpa [row] using hlt i, ?_⟩
    change ∀ x ∈ (S i).toList.map (fun z => z.val.val), _
    rw [List.forall_mem_map]
    intro x hx
    refine ⟨x.val.isLt, forward_iff.mpr x.property, ?_⟩
    intro y hy ha
    let z : Fin n := ⟨y, List.mem_range.mp hy⟩
    rcases hw i x (Finset.mem_toList.mp hx) z (forward_iff.mp ha) with h | h
    · exact Or.inl (List.mem_map_of_mem (Finset.mem_toList.mpr h))
    · exact Or.inr (marked _ h)
  · simp only [D, List.length_map, Finset.length_toList, Finset.card_univ]
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [State, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul hm hm) (Nat.mul_le_mul hn hn)
  · simp only [D, List.forall_mem_map]
    intro i _
    have hS : (S i).card ≤ m := by
      simpa using (S i).card_le_univ.trans (Fintype.card_subtype_le _)
    have hN : (N i).card ≤ n := by simpa using (N i).card_le_univ
    simp only [SmallRow, row, key, List.length_map, Finset.length_toList, List.forall_mem_map]
    exact ⟨⟨i.val.1.1.isLt.le.trans hm, i.val.1.2.isLt.le.trans hm⟩,
      ⟨i.val.2.1.isLt.le.trans hn, i.val.2.2.isLt.le.trans hn⟩,
      ⟨hS.trans hm, fun x _ => x.val.isLt.le.trans hm⟩,
      ⟨hN.trans hn, fun y _ => y.isLt.le.trans hn⟩⟩

/-! ## Checking the input trees and the retained edges -/

-- The indices of a simple list enumerate the undirected edges bijectively.
private theorem tree_card (hs : SimpleEdgeList n A) :
    (edgeGraph n A).IsTree ↔ (edgeGraph n A).Connected ∧ A.length + 1 = n := by
  have he (i : Fin A.length) := hs.2 _ (A.get_mem i)
  let u (i : Fin A.length) : Fin n := ⟨(A.get i).1, (he i).1⟩
  let v (i : Fin A.length) : Fin n := ⟨(A.get i).2, (he i).2.1⟩
  let f (i : Fin A.length) : (edgeGraph n A).edgeSet :=
    ⟨s(u i, v i), by
      rw [mem_edgeSet, edgeGraph, fromRel_adj]
      exact ⟨fun e => (he i).2.2.1 (congrArg Fin.val e), Or.inl (A.get_mem i)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      rcases Sym2.eq_iff.mp (show s(u i, v i) = s(u j, v j) from congrArg Subtype.val hij) with
        ⟨e, d⟩ | ⟨e, d⟩
      · exact List.nodup_iff_injective_get.mp hs.1
          (Prod.ext (congrArg Fin.val e) (congrArg Fin.val d))
      · have hr : ((A.get i).2, (A.get i).1) = A.get j :=
          Prod.ext (congrArg Fin.val d) (congrArg Fin.val e)
        exact ((he i).2.2.2 (hr.symm ▸ A.get_mem j)).elim
    · rintro ⟨e, ha⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, edgeGraph, fromRel_adj] at ha
        rcases ha.2 with h | h
        · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
          exact ⟨i, Subtype.ext (Sym2.eq_iff.mpr (Or.inl
            ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩))⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
          exact ⟨i, Subtype.ext (Sym2.eq_iff.mpr (Or.inr
            ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩))⟩
  rw [isTree_iff_connected_and_card, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_fin, Nat.card_fin]

-- R lists (vertex, rank) pairs. Every vertex other than 0 must have a lower-ranked
-- neighbor. Enumerating by edge count avoids a loop up to an unchecked binary input.
private def RankedTree (n : ℕ) (E R : Edges) : Prop :=
  SimpleEdgeList n E ∧ E.length + 1 = n ∧
    (∀ x ∈ List.range (E.length + 1), ∃ a ∈ R, a.1 = x) ∧
    ∀ a ∈ R, a.1 < n ∧ (a.1 = 0 ∨ ∃ d ∈ R, d.2 < a.2 ∧ Forward E (a.1, a.1) d.1)

private theorem tree_sound {R : Edges} (h : RankedTree n A R) :
    SimpleEdgeList n A ∧ (edgeGraph n A).IsTree := by
  obtain ⟨hs, he, hc, hr⟩ := h
  rw [he] at hc
  let r : Fin n := ⟨0, by omega⟩
  have reach (x : Fin n) : (edgeGraph n A).Reachable x r := by
    obtain ⟨a, ha, hx⟩ := hc x (List.mem_range.mpr x.isLt)
    suffices ∀ k, ∀ (a : ℕ × ℕ), a ∈ R → a.2 < k → ∀ x : Fin n, a.1 = x.val →
        (edgeGraph n A).Reachable x r from this _ a ha (Nat.lt_succ_self _) x hx
    intro k
    induction k with
    | zero => exact fun _ _ hk => (Nat.not_lt_zero _ hk).elim
    | succ k ih =>
      intro b hb hk y hy
      rcases (hr b hb).2 with hz | ⟨d, hd, hlt, hfor⟩
      · rw [show y = r from Fin.ext (hy.symm.trans hz)]
      rw [hy] at hfor
      let z : Fin n := ⟨d.1, (hr d hd).1⟩
      have had : z ∈ Children (edgeGraph n A) (y, y) := forward_iff.mp hfor
      exact had.1.reachable.trans (ih d hd (by omega) z rfl)
  have : Nonempty (Fin n) := ⟨r⟩
  exact ⟨hs, (tree_card hs).mpr ⟨⟨fun x y => (reach x).trans (reach y).symm⟩, he⟩⟩

private def SmallPairs (b : ℕ) (R : Edges) : Prop :=
  R.length ≤ b ∧ ∀ a ∈ R, a.1 ≤ b ∧ a.2 ≤ b

private theorem tree_complete (hs : SimpleEdgeList n A) (ht : (edgeGraph n A).IsTree)
    {b : ℕ} (hb : n ≤ b) : ∃ R, RankedTree n A R ∧ SmallPairs b R := by
  have he := ((tree_card hs).mp ht).2
  let r : Fin n := ⟨0, by omega⟩
  let a (x : Fin n) := (x.val, (edgeGraph n A).dist r x)
  let R := (Finset.univ : Finset (Fin n)).toList.map a
  have mem (x) : a x ∈ R := List.mem_map_of_mem (by simp)
  refine ⟨R, ⟨hs, he, ?_, ?_⟩, by simpa [R] using hb, ?_⟩
  · rw [he]
    intro x hx
    exact ⟨_, mem ⟨x, List.mem_range.mp hx⟩, rfl⟩
  · simp only [R, List.forall_mem_map]
    intro x _
    refine ⟨x.isLt, ?_⟩
    by_cases h : x = r
    · exact Or.inl (congrArg Fin.val h)
    obtain ⟨y, hd, hy⟩ := exists_parent ht.connected h
    exact Or.inr ⟨_, mem y, Nat.lt_of_succ_le hy.le, forward_iff.mpr ⟨hd, hd.ne'⟩⟩
  · simp only [R, List.forall_mem_map]
    intro x _
    obtain ⟨p, hp⟩ := ht.connected.exists_isPath r x
    have hl := hp.length_lt
    rw [Fintype.card_fin] at hl
    exact ⟨x.isLt.le.trans hb, (dist_le p).trans (hl.le.trans hb)⟩

-- Retained edges, host ranks, and a pool of (ranks, obstruction table) witnesses
-- in which every forbidden tree must find a valid entry.
private abbrev Cert := Edges × Edges × List (Edges × Table)

private def Accept (i : MaximumSubforestInstance) (c : Cert) : Prop :=
  RankedTree i.1 i.2.1 c.2.1 ∧ 0 < i.2.2.2 ∧ c.1.Nodup ∧
    (∀ e ∈ c.1, e ∈ i.2.1) ∧ ¬ c.1.length < i.2.2.2 ∧
    ∀ t ∈ i.2.2.1, ∃ a ∈ c.2.2, RankedTree t.1 t.2 a.1 ∧
      Excludes t.1 t.2 c.1 (List.range (i.2.1.length + 1)) a.2

private theorem sound {i : MaximumSubforestInstance} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MaximumSubforestFeasible i := by
  obtain ⟨hr, hk, hd, hs, hl, hc⟩ := h
  obtain ⟨he, ht⟩ := tree_sound hr
  obtain ⟨E, hp, hsub⟩ := hd.subperm (fun e h => hs e h)
  refine ⟨⟨he, ht, fun t h => ?_, hk⟩, E, hsub, by rw [hp.length_eq]; exact le_of_not_gt hl,
    fun t h => ?_⟩
  · obtain ⟨a, _, ha, -⟩ := hc t h
    exact tree_sound ha
  · obtain ⟨a, _, ha, ho⟩ := hc t h
    rw [hr.2.1] at ho
    have eq : edgeGraph i.1 E = edgeGraph i.1 c.1 := by
      ext x y
      simp only [edgeGraph, fromRel_adj, hp.mem_iff]
    rw [eq]
    exact excludes_sound (tree_sound ha).2 ho

/-! ## Polynomial time on canonical encodings -/

section Tests

open PolyRaw (fst snd const pair)

variable {X Y : Type} [encX : BitstringEncoding X] [encY : BitstringEncoding Y]

open Classical in
private def Tests (P : X → Prop) : Prop := PolyRaw fun x => decide (P x)

private theorem Tests.conj {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun x => P x ∧ Q x :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.disj {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun x => P x ∨ Q x :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.neg {P : X → Prop} (hp : Tests P) : Tests fun x => ¬ P x :=
  (PolyRaw.boolOp (fun b _ => !b) hp (const false)).congr fun _ => by simp

private theorem Tests.imp {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun x => P x → Q x := by
  simpa only [imp_iff_not_or] using hp.neg.disj hq

private theorem Tests.lt {a b : X → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Tests fun x => a x < b x :=
  ((ha.pair hb).comp PolyRaw.natLt).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem Tests.eq {a b : X → Y} (ha : PolyRaw a) (hb : PolyRaw b) :
    Tests fun x => a x = b x := by
  classical
  obtain ⟨f, hf, hfa⟩ := ha
  obtain ⟨g, hg, hgb⟩ := hb
  have he := (polyPair hf hg).comp Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq
  refine ⟨_, polyBit he, fun x => ?_⟩
  have inj : Function.Injective (bitEncode (α := Y)) := by
    intro y z h
    simpa using congrArg (bitDecode (α := Y)) h
  simp only [Function.comp_apply, hfa, hgb, PolyRaw.encode_bool, inj.eq_iff]

private theorem Tests.all {l : X → List Y} {P : X → Y → Prop} (hl : PolyRaw l)
    (hp : Tests fun z : X × Y => P z.1 z.2) : Tests fun x => ∀ y ∈ l x, P x y := by
  classical
  let w (x : X) (y : Y) := if decide (P x y) then ([] : List Bool) else [true]
  have hw := PolyRaw.listFlatMap (f := w) hl (PolyRaw.ite hp (const []) (const [true]))
  refine PolyRaw.congr (((hw.comp PolyRaw.length).pair (const 0)).comp PolyRaw.natEq) ?_
  intro x
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [w]

private theorem Tests.some {l : X → List Y} {P : X → Y → Prop} (hl : PolyRaw l)
    (hp : Tests fun z : X × Y => P z.1 z.2) : Tests fun x => ∃ y ∈ l x, P x y := by
  simpa using (Tests.all (P := fun x y => ¬ P x y) hl hp.neg).neg

private theorem Tests.mem {l : X → List Y} {a : X → Y} (ha : PolyRaw a) (hl : PolyRaw l) :
    Tests fun x => a x ∈ l x := by
  simpa using Tests.some (P := fun x y => y = a x) hl (.eq snd (fst.comp ha))

private theorem Tests.nats {l : X → List ℕ} (hl : PolyRaw l) : Tests fun x => (l x).Nodup := by
  obtain ⟨f, hf, he⟩ := hl
  refine ⟨_, polyBit (BanksWinner.polyNodupRaw true hf), fun x => ?_⟩
  rw [he, BanksWinner.nodupRaw_nat (bitDecode_bitEncode _), PolyRaw.encode_bool]
  rw [List.cons.injEq, Bool.eq_iff_iff]
  simp

private theorem Tests.edges {l : X → Edges} (hl : PolyRaw l) : Tests fun x => (l x).Nodup := by
  obtain ⟨f, hf, he⟩ := hl
  refine ⟨_, polyBit (BanksWinner.polyNodupRaw false hf), fun x => ?_⟩
  rw [he, BanksWinner.nodupRaw_pair (bitDecode_bitEncode _), PolyRaw.encode_bool]
  rw [List.cons.injEq, Bool.eq_iff_iff]
  simp

private theorem vertices {E : X → Edges} (he : PolyRaw E) :
    PolyRaw fun x => List.range ((E x).length + 1) :=
  (PolyRaw.cons (const (0, 0)) he).comp PolyRaw.rangeLength

private theorem Tests.forward {E : X → Edges} {p : X → ℕ × ℕ} {u : X → ℕ}
    (he : PolyRaw E) (hp : PolyRaw p) (hu : PolyRaw u) : Tests fun x => Forward (E x) (p x) (u x) :=
  .conj (.neg (.eq hu (hp.comp fst))) (.conj (.neg (.eq (hp.comp snd) hu))
    (.disj (.mem ((hp.comp snd).pair hu) he) (.mem (hu.pair (hp.comp snd)) he)))

private theorem Tests.simple {v : X → ℕ} {E : X → Edges} (hv : PolyRaw v) (he : PolyRaw E) :
    Tests fun x => SimpleEdgeList (v x) (E x) := by
  unfold SimpleEdgeList
  refine .conj (.edges he) (.all he ?_)
  exact .conj (.lt (snd.comp fst) (fst.comp hv)) (.conj (.lt (snd.comp snd) (fst.comp hv))
    (.conj (.neg (.eq (snd.comp fst) (snd.comp snd)))
      (.neg (.mem (pair (snd.comp snd) (snd.comp fst)) (fst.comp he)))))

private theorem Tests.ranked {v : X → ℕ} {E R : X → Edges}
    (hv : PolyRaw v) (he : PolyRaw E) (hr : PolyRaw R) :
    Tests fun x => RankedTree (v x) (E x) (R x) := by
  unfold RankedTree
  refine .conj (.simple hv he) (.conj (.eq ((he.comp PolyRaw.length).comp PolyRaw.succ) hv)
    (.conj (.all (vertices he) (.some (fst.comp hr) (.eq (snd.comp fst) (fst.comp snd))))
      (.all hr (.conj (.lt (snd.comp fst) (fst.comp hv))
        (.disj (.eq (snd.comp fst) (const 0)) (.some (fst.comp hr) ?_))))))
  exact .conj (.lt (snd.comp snd) (fst.comp (snd.comp snd)))
    (.forward (fst.comp (fst.comp he))
      (fst.comp (pair (snd.comp fst) (snd.comp fst))) (snd.comp fst))

private theorem keys {d : X → Table} (hd : PolyRaw d) : PolyRaw fun x => (d x).map Prod.fst :=
  PolyRaw.listMap (f := fun _ a => a.1) hd (snd.comp fst)

private theorem Tests.row {v : X → ℕ} {E L : X → Edges} {U : X → List ℕ}
    {d : X → Table} {a : X → Row} (hv : PolyRaw v) (he : PolyRaw E) (hl : PolyRaw L)
    (hu : PolyRaw U) (hd : PolyRaw d) (ha : PolyRaw a) :
    Tests fun z => Obstructs (v z) (E z) (L z) (U z) (d z) (a z) := by
  have hs := (ha.comp snd).comp fst
  have hn := (ha.comp snd).comp snd
  have hp := (ha.comp fst).comp fst
  have hq := (ha.comp fst).comp snd
  unfold Obstructs
  refine .conj (.nats hs) (.conj (.lt (hn.comp PolyRaw.length) (hs.comp PolyRaw.length))
    (.all hs (.conj (.lt snd (fst.comp hv))
      (.conj (.forward (fst.comp he) (fst.comp hp) snd) (.all (fst.comp hu) ?_)))))
  refine .imp (.forward (fst.comp (fst.comp hl)) (fst.comp (fst.comp hq)) snd)
    (.disj (.mem snd (fst.comp (fst.comp hn))) (.mem ?_ (fst.comp (fst.comp (keys hd)))))
  exact pair (pair (fst.comp (fst.comp (hp.comp snd))) (fst.comp snd))
    (pair (fst.comp (fst.comp (hq.comp snd))) snd)

private theorem Tests.excludes {v : X → ℕ} {E L : X → Edges} {U : X → List ℕ}
    {d : X → Table} (hv : PolyRaw v) (he : PolyRaw E) (hl : PolyRaw L)
    (hu : PolyRaw U) (hd : PolyRaw d) :
    Tests fun z => Excludes (v z) (E z) (L z) (U z) (d z) := by
  unfold Excludes
  exact .conj (.all hu (.mem (pair (const (0, 0)) (pair snd snd)) (fst.comp (keys hd))))
    (.all hd (.row (fst.comp hv) (fst.comp he) (fst.comp hl) (fst.comp hu) (fst.comp hd) snd))

private theorem tests_accept : Tests fun z : MaximumSubforestInstance × Cert => Accept z.1 z.2 := by
  unfold Accept
  have he : PolyRaw fun z : MaximumSubforestInstance × Cert => z.1.2.1 := fst.comp (snd.comp fst)
  have hk : PolyRaw fun z : MaximumSubforestInstance × Cert => z.1.2.2.2 :=
    fst.comp (snd.comp (snd.comp snd))
  have hl : PolyRaw fun z : MaximumSubforestInstance × Cert => z.2.1 := snd.comp fst
  refine .conj (.ranked (fst.comp fst) he (snd.comp (snd.comp fst))) (.conj (.lt (const 0) hk)
    (.conj (.edges hl) (.conj (.all hl (.mem snd (fst.comp he)))
      (.conj (.neg (.lt (hl.comp PolyRaw.length) hk))
        (.all (fst.comp (snd.comp (snd.comp fst)))
          (.some (fst.comp (snd.comp (snd.comp snd))) ?_))))))
  exact .conj (.ranked (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)) (snd.comp fst))
    (.excludes (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)) (fst.comp (fst.comp hl))
      (fst.comp (fst.comp (vertices he))) (snd.comp snd))

end Tests

/-! ## Polynomial certificate size -/

private def SmallCert (b : ℕ) (c : Cert) : Prop :=
  SmallPairs b c.1 ∧ SmallPairs b c.2.1 ∧ c.2.2.length ≤ b ∧
  ∀ a ∈ c.2.2, SmallPairs b a.1 ∧ a.2.length ≤ b * b * (b * b) ∧ ∀ t ∈ a.2, SmallRow b t

-- Use one more than the input length for b, even for noncanonical encodings.
private theorem complete {i : MaximumSubforestInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MaximumSubforestFeasible i) :
    ∃ c, Accept i c ∧ SmallCert (x.length + 1) c := by
  obtain ⟨n, E, H, k⟩ := i
  obtain ⟨hs, ht, hh, hk⟩ := hw
  obtain ⟨L, hL, hK, hfree⟩ := hf
  let b := x.length + 1
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n ≤ b := ((tree_card hs).mp ht).2.ge.trans (Nat.succ_le_succ hE)
  have hc := (decode_pair_fields (decode_pair_fields hx).2).2
  have hH := (decode_pair_fields hc).1
  have hsize : (firstFrame (afterFrame (afterFrame x))).length ≤ x.length := by
    have := length_frames (afterFrame (afterFrame x))
    have h₁ := length_afterFrame_le (afterFrame x)
    have h₂ := length_afterFrame_le x
    omega
  have hlen : H.length ≤ b := (decoded_list_length_le hH).trans (hsize.trans (Nat.le_succ _))
  have hsum := sum_le_of_decode (fun t : ℕ × Edges => t.2.length)
    (fun _ _ => decoded_snd_list_length_le) hH
  have hG : (edgeGraph n L).IsAcyclic := by
    apply IsAcyclic.anti _ ht.isAcyclic
    intro u v ha
    simp only [edgeGraph, fromRel_adj] at ha ⊢
    exact ⟨ha.1, ha.2.imp (fun h => hL.subset h) (fun h => hL.subset h)⟩
  obtain ⟨R, hR, hRs⟩ := tree_complete hs ht hn
  have one (t : {t // t ∈ H}) : ∃ a : Edges × Table,
      (RankedTree t.val.1 t.val.2 a.1 ∧ Excludes t.val.1 t.val.2 L (List.range n) a.2) ∧
      SmallPairs b a.1 ∧ a.2.length ≤ b * b * (b * b) ∧ ∀ z ∈ a.2, SmallRow b z := by
    obtain ⟨h₁, h₂⟩ := hh t.val t.property
    have hle : t.val.2.length ≤ x.length := (List.le_sum_of_mem
      (List.mem_map_of_mem t.property)).trans (hsum.trans hsize)
    have hm : t.val.1 ≤ b := ((tree_card h₁).mp h₂).2 ▸ Nat.succ_le_succ hle
    obtain ⟨P, hp, hps⟩ := tree_complete h₁ h₂ hm
    obtain ⟨D, hd, hds⟩ := excludes_complete h₂ hG (hfree _ t.property) hm hn
    exact ⟨(P, D), ⟨hp, hd⟩, hps, hds⟩
  choose f hpass hsmall using one
  refine ⟨(L, R, H.attach.map f), ⟨hR, hk, hL.nodup hs.1, fun _ he => hL.subset he,
    not_lt.mpr hK, ?_⟩, ⟨?_, ?_⟩, hRs, ?_, ?_⟩
  · intro t ht'
    rw [hR.2.1]
    exact ⟨_, List.mem_map_of_mem (List.mem_attach H ⟨t, ht'⟩), hpass ⟨t, ht'⟩⟩
  · exact hL.length_le.trans (hE.trans (Nat.le_succ _))
  · intro a ha
    obtain ⟨hu, hv, -⟩ := hs.2 a (hL.subset ha)
    exact ⟨hu.le.trans hn, hv.le.trans hn⟩
  · simpa using hlen
  · exact List.forall_mem_map.mpr fun t _ => hsmall t

private noncomputable def limit : Polynomial ℕ :=
  let b := Polynomial.X + 1
  let pairs := b * (Polynomial.C 4 * b + Polynomial.C 2 * b + Polynomial.C 3)
  let names := b * (Polynomial.C 2 * b + 1)
  let row := Polynomial.C 18 * b + Polynomial.C 10 + Polynomial.C 3 * names
  let table := b * b * (b * b) * (Polynomial.C 2 * row + 1)
  let entry := Polynomial.C 2 * pairs + 1 + table
  Polynomial.C 2 * pairs + 1 + (Polynomial.C 2 * pairs + 1 + b * (Polynomial.C 2 * entry + 1))

private theorem length_bound {l : ℕ} {c : Cert} (h : SmallCert (l + 1) c) :
    (bitEncode c).length ≤ limit.eval l := by
  let b := l + 1
  let pairs := b * (4 * b + 2 * b + 3)
  let names := b * (2 * b + 1)
  let row := 18 * b + 10 + 3 * names
  let table := b * b * (b * b) * (2 * row + 1)
  let entry := 2 * pairs + 1 + table
  have sm {u : ℕ} (hu : u ≤ b) : u.size ≤ b := Nat.size_le.mpr (hu.trans_lt Nat.lt_two_pow_self)
  have hp {E : Edges} (he : SmallPairs b E) : (bitEncode E).length ≤ pairs :=
    (ConjunctiveBooleanQuery.length_encode_pairs_le E b b (fun a ha =>
      ⟨sm (he.2 a ha).1, sm (he.2 a ha).2⟩)).trans (Nat.mul_le_mul_right _ he.1)
  have hn {S : List ℕ} (hs : S.length ≤ b ∧ ∀ x ∈ S, x ≤ b) : (bitEncode S).length ≤ names :=
    (list_nat_encode_length_le S b (fun x hx => sm (hs.2 x hx))).trans (Nat.mul_le_mul_right _ hs.1)
  have hr (a : Row) (ha : SmallRow b a) : (bitEncode a).length ≤ row := by
    have h₁ := sm ha.1.1
    have h₂ := sm ha.1.2
    have h₃ := sm ha.2.1.1
    have h₄ := sm ha.2.1.2
    have hS := hn ha.2.2.1
    have hN := hn ha.2.2.2
    rw [PolyRaw.encode_prod a, PolyRaw.encode_prod a.1, PolyRaw.encode_prod a.2]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    unfold row
    omega
  have he (a : Edges × Table) (ha : a ∈ c.2.2) : (bitEncode a).length ≤ entry := by
    obtain ⟨hP, hL, hD⟩ := h.2.2.2 a ha
    have hR := hp hP
    have hT : (bitEncode a.2).length ≤ table :=
      (length_encode_list_le a.2 row (fun t ht => hr t (hD t ht))).trans (Nat.mul_le_mul_right _ hL)
    rw [PolyRaw.encode_prod a, List.length_append, length_delimit]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ hR)) hT
  have hL := (length_encode_list_le c.2.2 entry he).trans (Nat.mul_le_mul_right _ h.2.2.1)
  have h₁ := hp h.1
  have h₂ := hp h.2.1
  rw [PolyRaw.encode_prod c, PolyRaw.encode_prod c.2]
  simp only [List.length_append, length_delimit, limit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ h₁))
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ h₂)) hL)

/-! ## Verification on arbitrary bit strings -/

open Classical in
private noncomputable def verify (z : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumSubforestInstance × Cert) (delimit z.1 ++ z.2)).elim false
    (fun p => decide (Accept p.1 p.2))

private theorem poly_verify : IsPolyTime verify := by
  classical
  have pack : PolyRaw fun z : List Bool × List Bool => delimit z.1 ++ z.2 :=
    (PolyRaw.fst.comp (PolyRaw.of_bits polyDelimit)).append PolyRaw.snd
  refine pack.isPolyTime.comp (PolyRaw.decodeElim
    (g := fun z : MaximumSubforestInstance × Cert => decide (Accept z.1 z.2))
    ?_ ?_ tests_accept false)
  · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list

private theorem verify_iff (x w : List Bool) : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := MaximumSubforestInstance) x <;>
    cases hw : bitDecode (α := Cert) w <;> simp [hx, hw]

/-- **MAXIMUM SUBFOREST belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumSubforest_mem_NP :
    maximumSubforestDec ∈ Cslib.Complexity.NP := by
  refine ⟨limit, verify, poly_verify, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := MaximumSubforestInstance) x with
    | none => simp [maximumSubforestDec, hx] at h
    | some i =>
      simp only [maximumSubforestDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hc, hs⟩ := complete hx h.1 h.2
      exact ⟨bitEncode c, length_bound hs,
        (verify_iff _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (verify_iff _ _).mp hw
    simpa [maximumSubforestDec, hx] using sound hc

end MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
