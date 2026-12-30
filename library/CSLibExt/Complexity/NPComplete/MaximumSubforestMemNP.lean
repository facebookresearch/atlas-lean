/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumSubforestDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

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

/-- The endpoints of `e` are distinct and below `n`, and the reverse edge is absent from `E`.
This is the per-edge clause of `InducedSubgraphWithPropertyPi.SimpleEdgeList` in `WellFormed`. -/
private def ValidEdge (n : ℕ) (E : Edges) (e : ℕ × ℕ) : Prop :=
  e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

-- The indices of a simple list enumerate the undirected edges bijectively.
private theorem tree_card (hs : A.Nodup ∧ ∀ e ∈ A, ValidEdge n A e) :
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
  (E.Nodup ∧ ∀ e ∈ E, ValidEdge n E e) ∧ E.length + 1 = n ∧
    (∀ x ∈ List.range (E.length + 1), ∃ a ∈ R, a.1 = x) ∧
    ∀ a ∈ R, a.1 < n ∧ (a.1 = 0 ∨ ∃ d ∈ R, d.2 < a.2 ∧ Forward E (a.1, a.1) d.1)

private theorem tree_sound {R : Edges} (h : RankedTree n A R) :
    (edgeGraph n A).IsTree := by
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
  exact (tree_card hs).mpr ⟨⟨fun x y => (reach x).trans (reach y).symm⟩, he⟩

private def SmallPairs (b : ℕ) (R : Edges) : Prop :=
  R.length ≤ b ∧ ∀ a ∈ R, a.1 ≤ b ∧ a.2 ≤ b

private theorem tree_complete (hs : A.Nodup ∧ ∀ e ∈ A, ValidEdge n A e)
    (ht : (edgeGraph n A).IsTree) {b : ℕ} (hb : n ≤ b) :
    ∃ R, RankedTree n A R ∧ SmallPairs b R := by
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
  obtain ⟨E, hp, hsub⟩ := hd.subperm (fun e h => hs e h)
  have trees (t) (h : t ∈ i.2.2.1) :
      (t.2.Nodup ∧ ∀ e ∈ t.2, ValidEdge t.1 t.2 e) ∧ (edgeGraph t.1 t.2).IsTree := by
    obtain ⟨a, _, ha, -⟩ := hc t h
    exact ⟨ha.1, tree_sound ha⟩
  have hw := And.intro hr.1 (And.intro (tree_sound hr) (And.intro trees hk))
  refine ⟨hw, E, hsub, by rw [hp.length_eq]; exact le_of_not_gt hl, fun t h => ?_⟩
  obtain ⟨a, _, ha, ho⟩ := hc t h
  rw [hr.2.1] at ho
  have eq : edgeGraph i.1 E = edgeGraph i.1 c.1 := by
    ext x y
    simp only [edgeGraph, fromRel_adj, hp.mem_iff]
  rw [eq]
  exact excludes_sound (tree_sound ha) ho

/-! ## Polynomial certificate size -/

private def SmallCert (b : ℕ) (c : Cert) : Prop :=
  SmallPairs b c.1 ∧ SmallPairs b c.2.1 ∧ c.2.2.length ≤ b ∧
  ∀ a ∈ c.2.2, SmallPairs b a.1 ∧ a.2.length ≤ b * b * (b * b) ∧ ∀ t ∈ a.2, SmallRow b t

-- The typed verifier handles noncanonical inputs, so it suffices to bound the certificate
-- in terms of the canonical encoding of the instance.
private theorem complete {i : MaximumSubforestInstance} (hw : WellFormed i)
    (hf : MaximumSubforestFeasible i) :
    ∃ c, Accept i c ∧ SmallCert ((bitEncode i).length + 1) c := by
  obtain ⟨n, E, H, k⟩ := i
  change (E.Nodup ∧ ∀ e ∈ E, ValidEdge n E e) ∧ (edgeGraph n E).IsTree ∧
    (∀ t ∈ H, (t.2.Nodup ∧ ∀ e ∈ t.2, ValidEdge t.1 t.2 e) ∧ (edgeGraph t.1 t.2).IsTree) ∧
    0 < k at hw
  obtain ⟨hs, ht, hh, hk⟩ := hw
  obtain ⟨L, hL, hK, hfree⟩ := hf
  let b := (bitEncode (n, E, H, k)).length + 1
  have hsize : E.length + (bitEncode H).length < b := by
    have := length_le_length_bitEncode E
    simp only [b, length_bitEncode_prod]
    omega
  have hE : E.length < b := lt_of_le_of_lt (Nat.le_add_right _ _) hsize
  have hn : n ≤ b := ((tree_card hs).mp ht).2.ge.trans hE
  have hlen : H.length ≤ b := by
    have := length_le_length_bitEncode H
    omega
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
    have hm : t.val.1 ≤ b := by
      have hmem := length_bitEncode_le_of_mem t.property
      rw [length_bitEncode_prod] at hmem
      have := length_le_length_bitEncode t.val.2
      have := ((tree_card h₁).mp h₂).2
      omega
    obtain ⟨P, hp, hps⟩ := tree_complete h₁ h₂ hm
    obtain ⟨D, hd, hds⟩ := excludes_complete h₂ hG (hfree _ t.property) hm hn
    exact ⟨(P, D), ⟨hp, hd⟩, hps, hds⟩
  choose f hpass hsmall using one
  refine ⟨(L, R, H.attach.map f), ⟨hR, hk, hL.nodup hs.1, fun _ he => hL.subset he,
    not_lt.mpr hK, ?_⟩, ⟨?_, ?_⟩, hRs, ?_, ?_⟩
  · intro t ht'
    rw [hR.2.1]
    exact ⟨_, List.mem_map_of_mem (List.mem_attach H ⟨t, ht'⟩), hpass ⟨t, ht'⟩⟩
  · exact hL.length_le.trans hE.le
  · intro a ha
    obtain ⟨hu, hv, -⟩ := hs.2 a (hL.subset ha)
    exact ⟨hu.le.trans hn, hv.le.trans hn⟩
  · simpa using hlen
  · exact List.forall_mem_map.mpr fun t _ => hsmall t

private noncomputable def limit : Polynomial ℕ :=
  let b := Polynomial.X + 1
  let pairs := b * (Polynomial.C 2 * (Polynomial.C 2 * b + b + 1) + 1)
  let names := b * (Polynomial.C 2 * b + 1)
  let row := Polynomial.C 18 * b + Polynomial.C 10 + Polynomial.C 3 * names
  let table := b * b * (b * b) * (Polynomial.C 2 * row + 1)
  let entry := Polynomial.C 2 * pairs + 1 + table
  Polynomial.C 2 * pairs + 1 + (Polynomial.C 2 * pairs + 1 + b * (Polynomial.C 2 * entry + 1))

private theorem length_bound {l : ℕ} {c : Cert} (h : SmallCert (l + 1) c) :
    (bitEncode c).length ≤ limit.eval l := by
  let b := l + 1
  let pairs := b * (2 * (2 * b + b + 1) + 1)
  let names := b * (2 * b + 1)
  let row := 18 * b + 10 + 3 * names
  let table := b * b * (b * b) * (2 * row + 1)
  let entry := 2 * pairs + 1 + table
  have sm {u : ℕ} (hu : u ≤ b) : u.size ≤ b := (size_le_self u).trans hu
  have hp {E : Edges} (he : SmallPairs b E) : (bitEncode E).length ≤ pairs := by
    refine (length_bitEncode_list_le (l := E) (m := 2 * b + b + 1) ?_).trans
      (Nat.mul_le_mul_right _ he.1)
    intro a ha
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (sm (he.2 a ha).1))
      (sm (he.2 a ha).2))
  have hn {S : List ℕ} (hs : S.length ≤ b ∧ ∀ x ∈ S, x ≤ b) : (bitEncode S).length ≤ names := by
    refine (length_bitEncode_list_le (l := S) (m := b) ?_).trans (Nat.mul_le_mul_right _ hs.1)
    intro x hx
    rw [BinaryNatEncoding.length_bitEncode]
    exact sm (hs.2 x hx)
  have hr (a : Row) (ha : SmallRow b a) : (bitEncode a).length ≤ row := by
    have h₁ := sm ha.1.1
    have h₂ := sm ha.1.2
    have h₃ := sm ha.2.1.1
    have h₄ := sm ha.2.1.2
    have hS := hn ha.2.2.1
    have hN := hn ha.2.2.2
    rw [length_bitEncode_prod a, length_bitEncode_prod a.1, length_bitEncode_prod a.2,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.bitEncode_pair_nat_length]
    unfold row
    omega
  have he (a : Edges × Table) (ha : a ∈ c.2.2) : (bitEncode a).length ≤ entry := by
    obtain ⟨hP, hL, hD⟩ := h.2.2.2 a ha
    have hR := hp hP
    have hT : (bitEncode a.2).length ≤ table :=
      (length_bitEncode_list_le (l := a.2) fun t ht => hr t (hD t ht)).trans
        (Nat.mul_le_mul_right _ hL)
    rw [length_bitEncode_prod a]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ hR)) hT
  have hL := (length_bitEncode_list_le he).trans (Nat.mul_le_mul_right _ h.2.2.1)
  have h₁ := hp h.1
  have h₂ := hp h.2.1
  rw [length_bitEncode_prod c, length_bitEncode_prod c.2]
  simp only [limit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ h₁))
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ h₂)) hL)

/-! ## Polynomial-time verification -/

open Classical in
private theorem polyRaw_accept :
    PolyRaw fun z : MaximumSubforestInstance × Cert => decide (Accept z.1 z.2) := by
  simp only [Accept, RankedTree, ValidEdge, Excludes, Obstructs, Forward, ne_eq,
    ← List.dedup_eq_self, List.range_succ, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, Bool.decide_or, decide_not]
  -- Expand the implication in an obstruction only after converting bounded quantifiers.
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, Bool.decide_and, decide_not]
  fun_prop

/-- **MAXIMUM SUBFOREST belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumSubforest_mem_NP :
    maximumSubforestDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := MaximumSubforestInstance) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ MaximumSubforestFeasible i) (fun x => ?_) polyRaw_accept
    (fun _ _ h => sound (of_decide_eq_true h)) limit ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := MaximumSubforestInstance) x <;> simp [maximumSubforestDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hs⟩ := complete hw hf
    exact ⟨c, by simpa using hc, length_bound hs⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
