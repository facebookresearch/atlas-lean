/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP

This module proves `binaryTreePartialGridRecognition_mem_NP`: the decision problem
`binaryTreePartialGridRecognitionDec` belongs to `Cslib.Complexity.NP`.

The verifier checks a decoded instance `(n, es)` against a list of vertex records
`(id, x, y, parent, depth, nbrs)`. It requires `es.length + 1 = n` and exactly `n` records.
It compares each `id` with its list index and checks that the grid positions `(x, y)` are
pairwise distinct. Each neighbor list has at most three entries. Each listed edge must join
distinct vertices below `n` at unit grid distance, and each endpoint must list the other as a
neighbor. Every nonzero vertex must have a listed edge to a parent of smaller depth. This proves
connectivity, which together with the edge count forces a tree with no repeated or reversed edges.

For a simple edge list whose graph on `Fin n` is a tree of maximum degree at most three and
embeds in the square grid, `check_complete` constructs records using distances from vertex zero
and a translated embedding with natural coordinates below `2 * n`. Since `n = es.length + 1`,
the encoding of this witness has length at most quadratic in the canonical input length.
`mem_NP_of_polyRaw` lifts the polynomial-time check to bit strings, including inputs that decode
but are not canonical.

## Main results

* `BinaryTreePartialGridRecognition.binaryTreePartialGridRecognition_mem_NP`:
  BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
  (UnitLengthTreeGridEmbeddingInstance Graph UnitLengthTreeGridEmbeddingFeasible)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The certificate check on decoded instances -/

/-- A vertex record `(id, x, y, parent, depth, nbrs)` in a certificate. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

/-- Default record used only for out-of-bounds `List.getD`. -/
private def defaultRec : Rec := (0, 0, 0, 0, 0, [])

/-- Whether two natural-number grid points are at `ℓ¹` distance `1`. -/
private def unitStep (x₁ y₁ x₂ y₂ : ℕ) : Bool :=
  ((decide (x₁ + 1 = x₂) || decide (x₂ + 1 = x₁)) && decide (y₁ = y₂)) ||
    (decide (x₁ = x₂) && (decide (y₁ + 1 = y₂) || decide (y₂ + 1 = y₁)))

/-- Edge check: endpoints are distinct and below `n`, recorded in both endpoints' neighbor lists,
and mapped to adjacent grid points. -/
private def edgeOk (n : ℕ) (R : List Rec) (e : ℕ × ℕ) : Bool :=
  let ru := R.getD e.1 defaultRec
  let rv := R.getD e.2 defaultRec
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    ru.2.2.2.2.2.any (fun w => decide (w = e.2)) &&
    rv.2.2.2.2.2.any (fun w => decide (w = e.1)) &&
    unitStep ru.2.1 ru.2.2.1 rv.2.1 rv.2.2.1

/-- Record check: at most `3` neighbors, a parent of smaller depth joined by a listed edge for
every nonzero vertex, and grid coordinates distinct from every other record's. -/
private def recOk (n : ℕ) (es : List (ℕ × ℕ)) (R : List Rec) (r : Rec) : Bool :=
  let rp := R.getD r.2.2.2.1 defaultRec
  decide (r.2.2.2.2.2.length ≤ 3) &&
    (decide (r.1 = 0) ||
      (decide (r.2.2.2.1 < n) && decide (rp.2.2.2.2.1 < r.2.2.2.2.1) &&
        es.any fun e =>
          (decide (e.1 = r.1) && decide (e.2 = r.2.2.2.1)) ||
          (decide (e.1 = r.2.2.2.1) && decide (e.2 = r.1)))) &&
    R.all fun s =>
      decide (r.1 = s.1) || !decide (r.2.1 = s.2.1) || !decide (r.2.2.1 = s.2.2.1)

/-- The check on a decoded instance `(n, es)` and certificate `R`. -/
private def check (i : UnitLengthTreeGridEmbeddingInstance) (R : List Rec) : Bool :=
  let n := i.1
  let es := i.2
  decide (es.length + 1 = n) &&
    decide (R.length = n) &&
    R.zipIdx.all (fun p => decide (p.1.1 = p.2)) &&
    es.all (edgeOk n R) &&
    R.all (recOk n es R)

/-! ### Soundness -/

private theorem unitStep_iff_adj (x₁ y₁ x₂ y₂ : ℕ) :
    unitStep x₁ y₁ x₂ y₂ = true ↔
      (StatMech.Lattice.hypercubicLattice 2).Adj
        (![(x₁ : ℤ), (y₁ : ℤ)] : StatMech.Lattice.Site 2)
        (![(x₂ : ℤ), (y₂ : ℤ)] : StatMech.Lattice.Site 2) := by
  have hsum : (∑ k : Fin 2, ((![(x₁ : ℤ), (y₁ : ℤ)] k) - (![(x₂ : ℤ), (y₂ : ℤ)] k)).natAbs) =
      ((x₁ : ℤ) - (x₂ : ℤ)).natAbs + ((y₁ : ℤ) - (y₂ : ℤ)).natAbs := by
    rw [Fin.sum_univ_two]
    rfl
  rw [StatMech.Lattice.hypercubicLattice_adj, hsum]
  simp only [unitStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem check_sound {i : UnitLengthTreeGridEmbeddingInstance} {R : List Rec}
    (h : check i R = true) :
    WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i := by
  classical
  obtain ⟨n, es⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨heslen, hRlen⟩, hzip⟩, hedges⟩, hrecs⟩ := h
  have hn_pos : 0 < n := by omega
  have hid (k : ℕ) (hk : k < n) : (R[k]'(hRlen ▸ hk)).1 = k :=
    hzip (R[k]'(hRlen ▸ hk), k) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hRlen, hk]))
  have hedge_info : ∀ e ∈ es,
      e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
      e.2 ∈ (R.getD e.1 defaultRec).2.2.2.2.2 ∧
      e.1 ∈ (R.getD e.2 defaultRec).2.2.2.2.2 ∧
      unitStep (R.getD e.1 defaultRec).2.1 (R.getD e.1 defaultRec).2.2.1
        (R.getD e.2 defaultRec).2.1 (R.getD e.2 defaultRec).2.2.1 = true := by
    intro e he
    have he' := hedges e he
    simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true] at he'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hne⟩, ⟨w1, hw1, hwe1⟩⟩, ⟨w2, hw2, hwe2⟩⟩, hu⟩ := he'
    exact ⟨h1, h2, hne, hwe1 ▸ hw1, hwe2 ▸ hw2, hu⟩
  -- Every vertex `v` is reachable from `0` in `Graph (n, es)` by strong induction on its depth.
  have hreach : ∀ v : Fin n, (Graph (n, es)).Reachable ⟨0, hn_pos⟩ v := by
    have haux : ∀ d (v : Fin n), (R[v.val]'(hRlen ▸ v.isLt)).2.2.2.2.1 = d →
        (Graph (n, es)).Reachable ⟨0, hn_pos⟩ v := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hd
        by_cases hv0 : v.val = 0
        · have hv : v = ⟨0, hn_pos⟩ := Fin.ext hv0
          subst hv
          exact SimpleGraph.Reachable.refl _
        · have hrmem : R[v.val]'(hRlen ▸ v.isLt) ∈ R := List.getElem_mem _
          have hrok := hrecs _ hrmem
          simp only [recOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            List.any_eq_true, List.all_eq_true] at hrok
          have hidv : (R[v.val]'(hRlen ▸ v.isLt)).1 = v.val := hid v.val v.isLt
          rcases hrok.1.2 with h0 | ⟨⟨hp_lt, hdp⟩, e, he, hedge⟩
          · exact absurd (hidv.symm.trans h0) hv0
          · let p : Fin n := ⟨(R[v.val]'(hRlen ▸ v.isLt)).2.2.2.1, hp_lt⟩
            rw [List.getD_eq_getElem _ _ (hRlen ▸ hp_lt)] at hdp
            have hrp : (Graph (n, es)).Reachable ⟨0, hn_pos⟩ p :=
              ih _ (hd ▸ hdp) p rfl
            have hne_vp : p ≠ v := by
              intro hpv
              have hpv' : (R[v.val]'(hRlen ▸ v.isLt)).2.2.2.1 = v.val := congrArg Fin.val hpv
              simp only [hpv'] at hdp
              exact lt_irrefl _ hdp
            have hadj : (Graph (n, es)).Adj p v := by
              change p ≠ v ∧ ((p.val, v.val) ∈ es ∨ (v.val, p.val) ∈ es)
              refine ⟨hne_vp, ?_⟩
              rw [hidv] at hedge
              rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right
                have : (v.val, p.val) = e := Prod.ext h1.symm h2.symm
                rwa [this]
              · left
                have : (p.val, v.val) = e := Prod.ext h1.symm h2.symm
                rwa [this]
            exact hrp.trans hadj.reachable
    intro v
    exact haux _ v rfl
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hconn : (Graph (n, es)).Connected := ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  -- Map `es` to `Sym2 (Fin n)` to compare `|(Graph (n, es)).edgeSet|` with `es.length = n - 1`.
  let toSym (e : ℕ × ℕ) : Sym2 (Fin n) :=
    if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
  let L : List (Sym2 (Fin n)) := es.map toSym
  have hsub : (Graph (n, es)).edgeFinset ⊆ L.toFinset := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hs
      change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hs
      rw [List.mem_toFinset]
      rcases hs.2 with he | he
      · refine List.mem_map.mpr ⟨(u.val, v.val), he, ?_⟩
        simp [toSym, u.isLt, v.isLt]
      · refine List.mem_map.mpr ⟨(v.val, u.val), he, ?_⟩
        simp only [toSym, u.isLt, v.isLt, and_self, ↓reduceDIte]
        exact Sym2.eq_swap
  have hlb : n ≤ Nat.card (Graph (n, es)).edgeSet + 1 := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    simpa [Nat.card_eq_fintype_card] using this
  have hcard_eq : Nat.card (Graph (n, es)).edgeSet = (Graph (n, es)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hub1 : (Graph (n, es)).edgeFinset.card ≤ L.toFinset.card := Finset.card_le_card hsub
  have hub2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hLlen : L.length = es.length := List.length_map _
  have hcard_es : Nat.card (Graph (n, es)).edgeSet + 1 = n := by omega
  have hLnodup : L.Nodup := by
    have hcardL : (Multiset.ofList L).toFinset.card = (Multiset.ofList L).card := by
      simpa [List.toFinset_coe] using (by omega : L.toFinset.card = L.length)
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp hcardL)
  have htree : (Graph (n, es)).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hconn, by simpa [Nat.card_eq_fintype_card] using hcard_es⟩
  have hnodup : es.Nodup := hLnodup.of_map toSym
  -- Build the grid embedding from `(x, y)` in `R`.
  let pos : Fin n → StatMech.Lattice.Site 2 := fun v =>
    ![((R[v.val]'(hRlen ▸ v.isLt)).2.1 : ℤ), ((R[v.val]'(hRlen ▸ v.isLt)).2.2.1 : ℤ)]
  refine ⟨⟨⟨⟨hnodup, fun e he => ?_⟩, htree⟩, fun v => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, hne, -, -, -⟩ := hedge_info e he
    refine ⟨h1, h2, hne, fun hrev => ?_⟩
    obtain ⟨j₁, hj₁, he₁⟩ := List.getElem_of_mem he
    obtain ⟨j₂, hj₂, he₂⟩ := List.getElem_of_mem hrev
    have hjne : j₁ ≠ j₂ := by
      intro hjeq
      subst hjeq
      have : e = (e.2, e.1) := he₁.symm.trans he₂
      exact hne (congrArg Prod.fst this)
    have hL1 : L[j₁]'(by simpa [hLlen] using hj₁) = s(⟨e.1, h1⟩, ⟨e.2, h2⟩) := by
      simp only [L, List.getElem_map, he₁, toSym, h1, h2, and_self, ↓reduceDIte]
    have hL2 : L[j₂]'(by simpa [hLlen] using hj₂) = s(⟨e.1, h1⟩, ⟨e.2, h2⟩) := by
      simp only [L, List.getElem_map, he₂, toSym, h1, h2, and_self, ↓reduceDIte]
      exact Sym2.eq_swap
    have hfin : (⟨j₁, by simpa [hLlen] using hj₁⟩ : Fin L.length) =
        ⟨j₂, by simpa [hLlen] using hj₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hLnodup) (hL1.trans hL2.symm)
    exact hjne (congrArg (fun x : Fin L.length => x.val) hfin)
  · -- Degree bound from `R[v].nbrs`.
    have hrmem : R[v.val]'(hRlen ▸ v.isLt) ∈ R := List.getElem_mem _
    have hrok := hrecs _ hrmem
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at hrok
    have hlen3 : (R[v.val]'(hRlen ▸ v.isLt)).2.2.2.2.2.length ≤ 3 := hrok.1.1
    let S : Finset ℕ := (R[v.val]'(hRlen ▸ v.isLt)).2.2.2.2.2.toFinset
    have hsubN : Fin.val '' ((Graph (n, es)).neighborSet v) ⊆ (S : Set ℕ) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hw
      change v ≠ w ∧ ((v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es) at hw
      simp only [S, Finset.mem_coe, List.mem_toFinset]
      rcases hw.2 with he | he
      · have := (hedge_info _ he).2.2.2.1
        rwa [List.getD_eq_getElem _ _ (hRlen ▸ v.isLt)] at this
      · have := (hedge_info _ he).2.2.2.2.1
        rwa [List.getD_eq_getElem _ _ (hRlen ▸ v.isLt)] at this
    calc ((Graph (n, es)).neighborSet v).ncard
        = (Fin.val '' ((Graph (n, es)).neighborSet v)).ncard :=
          (Set.ncard_image_of_injective _ Fin.val_injective).symm
      _ ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard hsubN (Finset.finite_toSet S)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (R[v.val]'(hRlen ▸ v.isLt)).2.2.2.2.2.length := List.toFinset_card_le _
      _ ≤ 3 := hlen3
  · -- Grid containment.
    have hinj : Function.Injective pos := by
      intro u v huv
      have hx : (R[u.val]'(hRlen ▸ u.isLt)).2.1 = (R[v.val]'(hRlen ▸ v.isLt)).2.1 := by
        have := congrFun huv 0
        simpa [pos] using this
      have hy : (R[u.val]'(hRlen ▸ u.isLt)).2.2.1 = (R[v.val]'(hRlen ▸ v.isLt)).2.2.1 := by
        have := congrFun huv 1
        simpa [pos] using this
      have huR : u.val < R.length := hRlen ▸ u.isLt
      have hvR : v.val < R.length := hRlen ▸ v.isLt
      have hrok := hrecs _ (List.getElem_mem huR)
      simp only [recOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hrok
      have hpair := hrok.2 _ (List.getElem_mem hvR)
      rcases hpair with (heq | hnx) | hny
      · rw [hid u.val u.isLt, hid v.val v.isLt] at heq
        exact Fin.ext heq
      · exact absurd hx hnx
      · exact absurd hy hny
    refine ⟨⟨⟨pos, fun {u v} hadj => ?_⟩, hinj⟩⟩
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hadj
    rcases hadj.2 with he | he
    · have hu := (hedge_info _ he).2.2.2.2.2
      rw [List.getD_eq_getElem _ _ (hRlen ▸ u.isLt),
        List.getD_eq_getElem _ _ (hRlen ▸ v.isLt)] at hu
      exact (unitStep_iff_adj _ _ _ _).mp hu
    · have hu := (hedge_info _ he).2.2.2.2.2
      rw [List.getD_eq_getElem _ _ (hRlen ▸ v.isLt),
        List.getD_eq_getElem _ _ (hRlen ▸ u.isLt)] at hu
      exact ((unitStep_iff_adj _ _ _ _).mp hu).symm

/-! ### Completeness and certificate size -/

private theorem walk_coord_diff_le {V : Type} {G : SimpleGraph V}
    (f : G.Copy (StatMech.Lattice.hypercubicLattice 2)) {u v : V} (w : G.Walk u v) (k : Fin 2) :
    (f u k - f v k).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hstep : (f a k - f b k).natAbs ≤ 1 := by
      have ha : (StatMech.Lattice.hypercubicLattice 2).Adj (f a) (f b) := f.toHom.map_adj hadj
      rw [StatMech.Lattice.hypercubicLattice_adj] at ha
      have hle : (f a k - f b k).natAbs ≤ ∑ j : Fin 2, (f a j - f b j).natAbs :=
        Finset.single_le_sum (f := fun j : Fin 2 => (f a j - f b j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have htri : (f a k - f c k).natAbs ≤ (f a k - f b k).natAbs + (f b k - f c k).natAbs := by
      have : f a k - f c k = (f a k - f b k) + (f b k - f c k) := by ring
      rw [this]
      exact Int.natAbs_add_le _ _
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem edgeList_length_eq_card_edgeSet {n : ℕ} {es : List (ℕ × ℕ)}
    (hnd : es.Nodup) (hsimple : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (hn : 0 < n) : es.length = Nat.card (Graph (n, es)).edgeSet := by
  classical
  let toSym (e : ℕ × ℕ) : Sym2 (Fin n) :=
    if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, hn⟩, ⟨0, hn⟩)
  let L : List (Sym2 (Fin n)) := es.map toSym
  have hLnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < es.length := by simpa [L] using i.isLt
    have hj : j.val < es.length := by simpa [L] using j.isLt
    have hei := hsimple _ (List.getElem_mem hi)
    have hej := hsimple _ (List.getElem_mem hj)
    simp only [L, List.getElem_map, toSym, hei.1, hei.2.1, hej.1, hej.2.1, and_self, ↓reduceDIte,
      Sym2.eq_iff, Fin.mk.injEq] at hij
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : es[i.val] = es[j.val] := Prod.ext h1 h2
      have hfin : (⟨i.val, hi⟩ : Fin es.length) = ⟨j.val, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) heq
      exact Fin.ext (congrArg (fun x : Fin es.length => x.val) hfin)
    · exfalso
      apply hei.2.2.2
      have : (es[i.val].2, es[i.val].1) = es[j.val] := Prod.ext h2 h1
      rw [this]
      exact List.getElem_mem hj
  have hset : L.toFinset = (Graph (n, es)).edgeFinset := by
    ext s
    rw [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro hs
        obtain ⟨e, he, hto⟩ := List.mem_map.mp hs
        have hse := hsimple e he
        simp only [toSym, hse.1, hse.2.1, and_self, ↓reduceDIte, Sym2.eq_iff] at hto
        change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)
        rcases hto with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : e.1 = u.val := congrArg Fin.val h1
          have h2' : e.2 = v.val := congrArg Fin.val h2
          exact ⟨fun huv => hse.2.2.1 (h1'.trans ((congrArg Fin.val huv).trans h2'.symm)),
            Or.inl (by rwa [← h1', ← h2'])⟩
        · have h1' : e.1 = v.val := congrArg Fin.val h1
          have h2' : e.2 = u.val := congrArg Fin.val h2
          exact ⟨fun huv => hse.2.2.1 (h1'.trans ((congrArg Fin.val huv).symm.trans h2'.symm)),
            Or.inr (by rwa [← h1', ← h2'])⟩
      · intro hs
        change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hs
        rcases hs.2 with he | he
        · refine List.mem_map.mpr ⟨(u.val, v.val), he, ?_⟩
          simp [toSym, u.isLt, v.isLt]
        · refine List.mem_map.mpr ⟨(v.val, u.val), he, ?_⟩
          simp only [toSym, u.isLt, v.isLt, and_self, ↓reduceDIte]
          exact Sym2.eq_swap
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hset,
    List.toFinset_card_of_nodup hLnodup, List.length_map]

private theorem check_complete {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (n, es)) (hf : UnitLengthTreeGridEmbeddingFeasible (n, es)) :
    ∃ R : List Rec, check (n, es) R = true ∧ R.length = n ∧ es.length + 1 = n ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < 2 * n ∧ r.2.2.1 < 2 * n ∧ r.2.2.2.1 < n ∧ r.2.2.2.2.1 < n ∧
        r.2.2.2.2.2.length ≤ 3 ∧ ∀ w ∈ r.2.2.2.2.2, w < n := by
  classical
  obtain ⟨⟨⟨hnd, hsimple⟩, htree⟩, hdeg⟩ := hw
  obtain ⟨f⟩ := hf
  have hne : Nonempty (Fin n) := htree.connected.nonempty
  have hn_pos : 0 < n := Fin.pos (Classical.arbitrary (Fin n))
  have hcard : Nat.card (Graph (n, es)).edgeSet + 1 = n := by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    simpa [Nat.card_eq_fintype_card] using this
  have heslen : es.length + 1 = n := by
    rw [edgeList_length_eq_card_edgeSet hnd hsimple hn_pos, hcard]
  let r₀ : Fin n := ⟨0, hn_pos⟩
  let d : Fin n → ℕ := fun v => (Graph (n, es)).dist r₀ v
  have hd_lt : ∀ v : Fin n, d v < n := by
    intro v
    obtain ⟨p, hp, hplen⟩ := (htree.connected r₀ v).exists_path_of_dist
    have hnodup : p.support.Nodup := hp.support_nodup
    have hlen : p.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
    have hsup : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    simp only [Fintype.card_fin] at hlen
    dsimp only [d]
    omega
  have hdiff : ∀ (v : Fin n) (k : Fin 2), (f v k - f r₀ k).natAbs < n := by
    intro v k
    obtain ⟨w, hwlen⟩ := htree.connected.exists_walk_length_eq_dist v r₀
    have hle := walk_coord_diff_le f w k
    have hcomm : (Graph (n, es)).dist v r₀ = d v := SimpleGraph.dist_comm
    have := hd_lt v
    omega
  let X : Fin n → ℕ := fun v => (f v 0 - f r₀ 0 + (n : ℤ)).toNat
  let Y : Fin n → ℕ := fun v => (f v 1 - f r₀ 1 + (n : ℤ)).toNat
  have hX_coe : ∀ v : Fin n, (X v : ℤ) = f v 0 - f r₀ 0 + (n : ℤ) := by
    intro v
    have h0 := hdiff v 0
    exact Int.toNat_of_nonneg (by omega)
  have hY_coe : ∀ v : Fin n, (Y v : ℤ) = f v 1 - f r₀ 1 + (n : ℤ) := by
    intro v
    have h1 := hdiff v 1
    exact Int.toNat_of_nonneg (by omega)
  have hX_lt : ∀ v : Fin n, X v < 2 * n := by
    intro v
    have h0 := hdiff v 0
    have hc := hX_coe v
    omega
  have hY_lt : ∀ v : Fin n, Y v < 2 * n := by
    intro v
    have h1 := hdiff v 1
    have hc := hY_coe v
    omega
  -- Choose a parent of strictly smaller distance for every nonzero vertex.
  have hpar_ex : ∀ v : Fin n, v ≠ r₀ → ∃ u : Fin n, (Graph (n, es)).Adj v u ∧ d u < d v := by
    intro v hv
    obtain ⟨w, hwlen⟩ := htree.connected.exists_walk_length_eq_dist v r₀
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ u _ hadj rest =>
      refine ⟨u, hadj, ?_⟩
      have hdu : d u ≤ rest.length := by
        dsimp only [d]
        rw [SimpleGraph.dist_comm]
        exact SimpleGraph.dist_le rest
      have hdv : d v = rest.length + 1 := by
        dsimp only [d]
        rw [SimpleGraph.dist_comm, ← hwlen]
        rfl
      omega
  let par : Fin n → ℕ := fun v =>
    if hv : v = r₀ then 0 else (Classical.choose (hpar_ex v hv)).val
  have hpar_lt : ∀ v : Fin n, par v < n := by
    intro v
    dsimp only [par]
    split_ifs with hv
    · exact hn_pos
    · exact (Classical.choose (hpar_ex v hv)).isLt
  let nbrs : Fin n → List ℕ := fun v => ((Graph (n, es)).neighborFinset v).toList.map Fin.val
  have hnbrs_len : ∀ v : Fin n, (nbrs v).length ≤ 3 := by
    intro v
    have hcard_n : (nbrs v).length = ((Graph (n, es)).neighborSet v).ncard := by
      simp only [nbrs, List.length_map, Finset.length_toList, SimpleGraph.neighborFinset_def,
        Set.ncard_eq_toFinset_card']
    rw [hcard_n]
    exact hdeg v
  let mkRec : Fin n → Rec := fun v => (v.val, X v, Y v, par v, d v, nbrs v)
  let R : List Rec := (List.finRange n).map mkRec
  have hRlen : R.length = n := by simp [R]
  have hRget : ∀ (k : ℕ) (hk : k < n), R.getD k defaultRec = mkRec ⟨k, hk⟩ := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (hRlen ▸ hk)]
    simp [R]
  refine ⟨R, ?_, hRlen, heslen, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, heslen, hRlen,
      true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨r, k⟩ hk
      have hget : R[k]? = some r := List.mem_zipIdx_iff_getElem?.mp hk
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      simp [R, mkRec]
    · -- Every listed edge satisfies `edgeOk`.
      intro e he
      obtain ⟨hu, hv, hne, -⟩ := hsimple e he
      simp only [edgeOk, hRget e.1 hu, hRget e.2 hv, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
      have hadj : (Graph (n, es)).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := by
        change (⟨e.1, hu⟩ : Fin n) ≠ ⟨e.2, hv⟩ ∧ ((e.1, e.2) ∈ es ∨ (e.2, e.1) ∈ es)
        exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      refine ⟨⟨⟨⟨⟨hu, hv⟩, hne⟩, ?_⟩, ?_⟩, ?_⟩
      · refine ⟨e.2, ?_, rfl⟩
        simp only [mkRec, nbrs, List.mem_map, Finset.mem_toList, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨e.2, hv⟩, hadj, rfl⟩
      · refine ⟨e.1, ?_, rfl⟩
        simp only [mkRec, nbrs, List.mem_map, Finset.mem_toList, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨e.1, hu⟩, hadj.symm, rfl⟩
      · rw [unitStep_iff_adj, StatMech.Lattice.hypercubicLattice_adj]
        have hfadj : (StatMech.Lattice.hypercubicLattice 2).Adj (f ⟨e.1, hu⟩) (f ⟨e.2, hv⟩) :=
          f.toHom.map_adj hadj
        rw [StatMech.Lattice.hypercubicLattice_adj] at hfadj
        refine (Finset.sum_congr rfl fun k _ => ?_).trans hfadj
        fin_cases k
        · simp [mkRec, hX_coe]
        · simp [mkRec, hY_coe]
    · -- Every record satisfies `recOk`.
      intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      simp only [recOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨hnbrs_len v, ?_⟩, ?_⟩
      · by_cases hv0 : v = r₀
        · left; simp [mkRec, hv0, r₀]
        · right
          let u := Classical.choose (hpar_ex v hv0)
          have hspec := Classical.choose_spec (hpar_ex v hv0)
          have hpar_eq : par v = u.val := by simp [par, hv0, u]
          refine ⟨⟨hpar_lt v, ?_⟩, ?_⟩
          · rw [show (mkRec v).2.2.2.1 = u.val from hpar_eq, hRget u.val u.isLt]
            exact hspec.2
          · have hadj : (Graph (n, es)).Adj v u := hspec.1
            change v ≠ u ∧ ((v.val, u.val) ∈ es ∨ (u.val, v.val) ∈ es) at hadj
            rcases hadj.2 with he | he
            · exact ⟨(v.val, u.val), he, Or.inl ⟨rfl, hpar_eq.symm⟩⟩
            · exact ⟨(u.val, v.val), he, Or.inr ⟨hpar_eq.symm, rfl⟩⟩
      · intro s hs
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs
        by_cases huv : v = u
        · left; left; simp [mkRec, huv]
        · by_cases hxy : X v = X u ∧ Y v = Y u
          · exfalso
            apply huv
            apply f.injective
            funext k
            fin_cases k
            · have h1 := hX_coe v
              have h2 := hX_coe u
              have hx : (X v : ℤ) = (X u : ℤ) := by exact_mod_cast hxy.1
              change f v 0 = f u 0
              linarith
            · have h1 := hY_coe v
              have h2 := hY_coe u
              have hy : (Y v : ℤ) = (Y u : ℤ) := by exact_mod_cast hxy.2
              change f v 1 = f u 1
              linarith
          · by_cases hx : X v = X u
            · right; exact fun hy => hxy ⟨hx, hy⟩
            · left; right; exact hx
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, hX_lt v, hY_lt v, hpar_lt v, hd_lt v, hnbrs_len v, fun w hw => ?_⟩
    simp only [mkRec, nbrs, List.mem_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact u.isLt

/-! ### Polynomial running time and NP membership -/

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : UnitLengthTreeGridEmbeddingInstance × List Rec => check z.1 z.2) := by
  unfold check edgeOk recOk unitStep
  fun_prop

/-- **BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem binaryTreePartialGridRecognition_mem_NP :
    binaryTreePartialGridRecognitionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ci : PolyCanonical UnitLengthTreeGridEmbeddingInstance :=
    polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn))
  have di : PolyDecodable UnitLengthTreeGridEmbeddingInstance :=
    polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn))
  have cr : PolyCanonical (List Rec) :=
    polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn))))))
  have dr : PolyDecodable (List Rec) :=
    polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn))))))
  refine mem_NP_of_polyRaw ci di cr dr
    (P := fun i => WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i)
    (fun x => ?_) polyCheck (fun _ _ h => check_sound h)
    (Polynomial.X * (Polynomial.C 40 * Polynomial.X + Polynomial.C 17)) ?_
  · cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x <;>
      simp [binaryTreePartialGridRecognitionDec, hx]
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    obtain ⟨R, hok, hRlen, heslen, hb⟩ := check_complete hw hf
    refine ⟨R, hok, ?_⟩
    have hn : n ≤ (bitEncode (n, es)).length := by
      rw [PolyRaw.length_encode_prod]
      have := PolyRaw.length_le_encode_list es
      dsimp only
      omega
    have hrec (r : Rec) (hr : r ∈ R) : (bitEncode r).length ≤ 20 * n + 8 := by
      obtain ⟨hid, hx, hy, hp, hd, hlen, hw⟩ := hb r hr
      have hsize {m k : ℕ} (h : m < k) : m.size ≤ k := Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
      have hnbrs := PolyRaw.length_encode_list_le r.2.2.2.2.2 n fun w he => by
        rw [BinaryNatEncoding.length_bitEncode]
        exact hsize (hw w he)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      linarith only [hsize hid, hsize hx, hsize hy, hsize hp, hsize hd,
        hnbrs.trans (Nat.mul_le_mul_right _ hlen)]
    refine (PolyRaw.length_encode_list_le R _ hrec).trans ?_
    rw [hRlen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul hn (by omega)

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition
