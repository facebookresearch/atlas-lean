/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP

This module proves `binaryTreePartialGridRecognition_mem_NP`: the decision problem
`binaryTreePartialGridRecognitionDec` belongs to `Cslib.Complexity.NP`.

A well-formed instance `(n, es)` has a simple edge list whose graph on `Fin n` is a tree, so
`n = es.length + 1` is linearly bounded by the length of the input encoding. A certificate is a list
of `n` vertex records `(id, x, y, parent, depth, nbrs)`, one for each vertex `0, …, n - 1`:

* `id = v` identifies the vertex at position `v`, checked by a lockstep successor scan;
* `(x, y) ∈ ℕ × ℕ` are non-negative shifted grid coordinates, pairwise distinct across vertices and
  at `ℓ¹` distance `1` across every listed edge (shifting any grid embedding of a connected
  `n`-vertex graph places all coordinates below `2 n`);
* `parent` and `depth` certify connectivity from vertex `0` (every nonzero vertex has an incident
  listed edge to a vertex of strictly smaller depth), which together with `es.length + 1 = n`
  implies both that the edge list is simple (no duplicates or reversed pairs) and that the graph is
  a tree;
* `nbrs` lists up to `3` neighbors per vertex covering every incident listed edge, certifying the
  degree bound `≤ 3`.

The raw bit-string verifier is composed from finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan`) and bounded frame loops
(`Cslib.Complexity.PolynomialEncoding.FrameLoop`), with a two-state binary increment scan for
unit-step and vertex-index comparisons.

## Main results

* `BinaryTreePartialGridRecognition.binaryTreePartialGridRecognition_mem_NP`:
  BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
  (UnitLengthTreeGridEmbeddingInstance Graph UnitLengthTreeGridEmbeddingFeasible)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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
    (R.zip (R.tail ++ [(n, 0, 0, 0, 0, [])])).all (fun p => decide (p.1.1 + 1 = p.2.1)) &&
    es.all (edgeOk n R) &&
    R.all (recOk n es R)

/-! ### Soundness -/

private theorem id_eq_of_zip_succ {n : ℕ} {R : List Rec} (hR : R.length = n)
    (hzip : ∀ p ∈ R.zip (R.tail ++ [(n, 0, 0, 0, 0, [])]), p.1.1 + 1 = p.2.1) :
    ∀ k (hk : k < n), (R[k]'(hR ▸ hk)).1 = k := by
  have hstep : ∀ k (hk : k < n),
      (R[k]'(hR ▸ hk)).1 + 1 =
        if h : k + 1 < n then (R[k + 1]'(hR ▸ h)).1 else n := by
    intro k hk
    have hlt : k < (R.zip (R.tail ++ [(n, 0, 0, 0, 0, [])])).length := by
      simp [List.length_zip, hR]; omega
    have hmem : (R.zip (R.tail ++ [(n, 0, 0, 0, 0, [])]))[k]'hlt ∈
        R.zip (R.tail ++ [(n, 0, 0, 0, 0, [])]) := List.getElem_mem hlt
    have heq := hzip _ hmem
    rw [List.getElem_zip] at heq
    have htail : (R.tail ++ [(n, 0, 0, 0, 0, [])])[k]'(by simp [hR]; omega) =
        if h : k + 1 < n then R[k + 1]'(hR ▸ h) else (n, 0, 0, 0, 0, []) := by
      by_cases h : k + 1 < n
      · rw [dite_eq_left h, List.getElem_append_left (by simp [hR]; omega), List.getElem_tail]
      · rw [dite_eq_right h, List.getElem_append_right (by simp [hR]; omega)]
        simp
    rw [htail] at heq
    split_ifs at heq ⊢ with h
    · exact heq
    · exact heq
  intro k hk
  suffices ∀ j, ∀ m (hm : m < n), n - 1 - m = j → (R[m]'(hR ▸ hm)).1 = m from
    this (n - 1 - k) k hk rfl
  intro j
  induction j with
  | zero =>
    intro m hm hj
    have hs := hstep m hm
    have hnot : ¬ m + 1 < n := by omega
    rw [dite_eq_right hnot] at hs
    omega
  | succ j ih =>
    intro m hm hj
    have hm1 : m + 1 < n := by omega
    have hs := hstep m hm
    rw [dite_eq_left hm1] at hs
    have ih' := ih (m + 1) hm1 (by omega)
    omega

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
  have hid := id_eq_of_zip_succ hRlen hzip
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
    · -- Lockstep vertex indices `0, …, n - 1` against `1, …, n`.
      intro p hp
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp
      have hkn : k < n := by simp [List.length_zip, hRlen] at hk; omega
      rw [List.getElem_zip] at hget
      rw [← hget]
      have hp1 : (R[k]'(hRlen ▸ hkn)).1 = k := by simp [R, mkRec]
      rw [hp1]
      by_cases hk1 : k + 1 < n
      · rw [List.getElem_append_left (by simp [hRlen]; omega), List.getElem_tail]
        simp [R, mkRec]
      · rw [List.getElem_append_right (by simp [hRlen]; omega)]
        simp
        omega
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

/-! ### Binary increment scan and raw bit-string verifier -/

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_incStep_false (l : List Bool) : scan incStep incFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem scan_incStep_true (l : List Bool) :
    scan incStep incFinish true l = Cslib.Complexity.ClosestBinarySucc.incBits l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => exact congrArg (true :: ·) (scan_incStep_false l)
    | true => exact congrArg (false :: ·) ih

private theorem polyIncBits : IsPolyTime Cslib.Complexity.ClosestBinarySucc.incBits := by
  have h := polyScan incStep incFinish true
  rwa [show scan incStep incFinish true = Cslib.Complexity.ClosestBinarySucc.incBits from
    funext scan_incStep_true] at h

/-- Raw test for `decodeNat a + 1 = decodeNat b`. -/
private def succEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (Cslib.Complexity.ClosestBinarySucc.incBits
    (Cslib.Complexity.FramedCNF.normalizeNat a)) = decodeNat b)

private theorem succEqRaw_eq (a b : List Bool) :
    succEqRaw a b = decide (decodeNat a + 1 = decodeNat b) := by
  rw [succEqRaw, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, decode_encodeNat]

private theorem polySuccEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => succEqRaw (a s) (b s) :=
  polyNatEq ((ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    polyIncBits) hb

/-! ### Field projections for raw vertex records -/

private def f1 (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def f2 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))
private def f3 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def f4 (s : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))
private def r5 (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))

private theorem polyF1 : IsPolyTime f1 := polyAfterFrame.comp polyFirstFrame
private theorem polyF2 : IsPolyTime f2 := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyF3 : IsPolyTime f3 :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem polyF4 : IsPolyTime f4 :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame
private theorem polyR5 : IsPolyTime r5 :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame

private theorem decode_rec_fields {b : List Bool} {r : Rec} (h : bitDecode b = some r) :
    decodeNat (firstFrame b) = r.1 ∧ decodeNat (f1 b) = r.2.1 ∧ decodeNat (f2 b) = r.2.2.1 ∧
      decodeNat (f3 b) = r.2.2.2.1 ∧ decodeNat (f4 b) = r.2.2.2.2.1 ∧
      bitDecode (α := List ℕ) (r5 b) = some r.2.2.2.2.2 := by
  obtain ⟨id, x, y, p, d, nbrs⟩ := r
  obtain ⟨h0, h1'⟩ := decode_pair_fields h
  obtain ⟨h1, h2'⟩ := decode_pair_fields h1'
  obtain ⟨h2, h3'⟩ := decode_pair_fields h2'
  obtain ⟨h3, h4'⟩ := decode_pair_fields h3'
  obtain ⟨h4, h5⟩ := decode_pair_fields h4'
  exact ⟨Option.some.inj h0, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3,
    Option.some.inj h4, h5⟩

/-! ### Raw checks matching `edgeOk`, `recOk` and `check` -/

private def memNatRaw (a xs : List Bool) : Bool :=
  anyF (fun k b => decide (decodeNat b = decodeNat k)) a xs

private def unitStepRaw (ru rv : List Bool) : Bool :=
  ((succEqRaw (f1 ru) (f1 rv) || succEqRaw (f1 rv) (f1 ru)) &&
      decide (decodeNat (f2 ru) = decodeNat (f2 rv))) ||
    (decide (decodeNat (f1 ru) = decodeNat (f1 rv)) &&
      (succEqRaw (f2 ru) (f2 rv) || succEqRaw (f2 rv) (f2 ru)))

private def edgeOkRaw (c e : List Bool) : Bool :=
  let N := firstFrame c
  let Rw := afterFrame c
  let u := firstFrame e
  let v := afterFrame e
  let ru := frameAt u Rw
  let rv := frameAt v Rw
  decide (decodeNat u < decodeNat N) && decide (decodeNat v < decodeNat N) &&
    !decide (decodeNat u = decodeNat v) &&
    memNatRaw v (r5 ru) && memNatRaw u (r5 rv) && unitStepRaw ru rv

private def adjEdgeRaw (p e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame p)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame p)))

private def injPairRaw (r s : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) ||
    !decide (decodeNat (f1 r) = decodeNat (f1 s)) ||
    !decide (decodeNat (f2 r) = decodeNat (f2 s))

private def recOkRaw (c r : List Bool) : Bool :=
  let N := firstFrame c
  let E := firstFrame (afterFrame c)
  let Rw := afterFrame (afterFrame c)
  let rp := frameAt (f3 r) Rw
  !frameLt [true, true] (r5 r) &&
    ((firstFrame r).isEmpty ||
      (decide (decodeNat (f3 r) < decodeNat N) &&
        decide (decodeNat (f4 rp) < decodeNat (f4 r)) &&
        anyF adjEdgeRaw (delimit (firstFrame r) ++ f3 r) E)) &&
    allF injPairRaw r Rw

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := afterFrame x
  frameCountEq N (delimit [] ++ E) &&
    frameCountEq N w &&
    all2 (fun _ a b => succEqRaw (firstFrame a) (firstFrame b)) [] w
      (afterFrame w ++ delimit (delimit N ++ [false, false, false, false])) &&
    allF edgeOkRaw (delimit N ++ w) E &&
    allF recOkRaw (delimit N ++ (delimit E ++ w)) w

/-- The verifier on canonical bit-string pairs `(x, w)`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := UnitLengthTreeGridEmbeddingInstance) q.1).isSome &&
    (bitDecode (α := List Rec) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### Equivalence of the raw check with `check` on decoded inputs -/

private theorem decode_sentinel (N : List Bool) :
    bitDecode (α := Rec) (delimit N ++ [false, false, false, false]) =
      some (decodeNat N, 0, 0, 0, 0, []) := by
  have h2 : bitDecode (α := ℕ × ℕ × ℕ × ℕ × List ℕ) [false, false, false, false] =
      some (0, 0, 0, 0, []) := rfl
  simp only [bitDecode, BitstringEncoding.toEncoding, undelimit_delimit]
  change (match bitDecode (α := ℕ) N, bitDecode (α := ℕ × ℕ × ℕ × ℕ × List ℕ)
      [false, false, false, false] with
    | some a, some b => some (a, b)
    | _, _ => none) = _
  rw [h2]
  rfl

private theorem decode_list_append_singleton {α : Type} [BitstringEncoding α]
    {xs b : List Bool} {as : List α} {a : α}
    (hxs : bitDecode (α := List α) xs = some as) (hb : bitDecode (α := α) b = some a) :
    bitDecode (α := List α) (xs ++ delimit b) = some (as ++ [a]) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hxs
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hxs
  have hflat : xs = (bs.map delimit).flatten := blocks_decode_sound hbs
  have happ : xs ++ delimit b = ((bs ++ [b]).map delimit).flatten := by
    simp [hflat]
  change (undelimitBlocks (xs ++ delimit b)).bind (List.mapM bitDecode) = some (as ++ [a])
  rw [happ, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hmap]
  simp [hb]

private theorem decode_tail_of_cons {α : Type} [BitstringEncoding α]
    {w : List Bool} {r₀ : α} {rs : List α}
    (hw : bitDecode (α := List α) w = some (r₀ :: rs)) :
    bitDecode (α := List α) (afterFrame w) = some rs := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some (r₀ :: rs) at hw
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hw
  cases bs with
  | nil => simp at hmap
  | cons b₀ bs' =>
    have hflat : w = delimit b₀ ++ (bs'.map delimit).flatten := by
      simpa using blocks_decode_sound hbs
    rw [hflat, afterFrame_delimit]
    simp only [List.mapM_cons, bind, Option.bind] at hmap
    cases hb₀ : bitDecode (α := α) b₀ with
    | none => simp [hb₀] at hmap
    | some a₀ =>
      cases hrest : bs'.mapM (bitDecode (α := α)) with
      | none => simp [hb₀, hrest] at hmap
      | some rs' =>
        simp only [hb₀, hrest, pure, Option.some.injEq, List.cons.injEq] at hmap
        change (undelimitBlocks (bs'.map delimit).flatten).bind (List.mapM bitDecode) = some rs
        rw [undelimitBlocks_flatten_delimit, Option.bind_some, hrest, hmap.2]

private theorem edgeOkRaw_eq (N Rw e : List Bool) {R : List Rec} {ed : ℕ × ℕ}
    (hR : bitDecode (α := List Rec) Rw = some R) (hRlen : R.length = decodeNat N)
    (he : bitDecode (α := ℕ × ℕ) e = some ed) :
    edgeOkRaw (delimit N ++ Rw) e = edgeOk (decodeNat N) R ed := by
  obtain ⟨u, v⟩ := ed
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  have eu : decodeNat (firstFrame e) = u := Option.some.inj hu
  have ev : decodeNat (afterFrame e) = v := Option.some.inj hv
  simp only [edgeOkRaw, edgeOk, firstFrame_delimit, afterFrame_delimit, eu, ev]
  by_cases hlt : u < decodeNat N ∧ v < decodeNat N
  · have huR : decodeNat (firstFrame e) < R.length := by omega
    have hvR : decodeNat (afterFrame e) < R.length := by omega
    have hru := frameAt_decode hR huR
    have hrv := frameAt_decode hR hvR
    simp only [eu] at hru
    simp only [ev] at hrv
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨-, hru1, hru2, -, -, hru5⟩ := decode_rec_fields hru
    obtain ⟨-, hrv1, hrv2, -, -, hrv5⟩ := decode_rec_fields hrv
    have hm1 : memNatRaw (afterFrame e) (r5 (frameAt (firstFrame e) Rw)) =
        (R[u]'(by omega)).2.2.2.2.2.any (fun w => decide (w = v)) := by
      rw [memNatRaw, anyF_decode hru5]
      intro b w hb
      rw [Option.some.inj hb, ev]
    have hm2 : memNatRaw (firstFrame e) (r5 (frameAt (afterFrame e) Rw)) =
        (R[v]'(by omega)).2.2.2.2.2.any (fun w => decide (w = u)) := by
      rw [memNatRaw, anyF_decode hrv5]
      intro b w hb
      rw [Option.some.inj hb, eu]
    have hs : unitStepRaw (frameAt (firstFrame e) Rw) (frameAt (afterFrame e) Rw) =
        unitStep (R[u]'(by omega)).2.1 (R[u]'(by omega)).2.2.1
          (R[v]'(by omega)).2.1 (R[v]'(by omega)).2.2.1 := by
      simp only [unitStepRaw, unitStep, succEqRaw_eq, hru1, hru2, hrv1, hrv2]
    rw [hm1, hm2, hs]
  · rw [not_and_or] at hlt
    rcases hlt with h | h <;> simp [h]

private theorem recOkRaw_eq (N E Rw rb : List Bool) {es : List (ℕ × ℕ)} {R : List Rec} {r : Rec}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es)
    (hR : bitDecode (α := List Rec) Rw = some R) (hRlen : R.length = decodeNat N)
    (hr : bitDecode (α := Rec) rb = some r) :
    recOkRaw (delimit N ++ (delimit E ++ Rw)) rb = recOk (decodeNat N) es R r := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := decode_rec_fields hr
  simp only [recOkRaw, recOk, firstFrame_delimit, afterFrame_delimit, hr3, hr4]
  have hdeg : (!frameLt [true, true] (r5 rb)) = decide (r.2.2.2.2.2.length ≤ 3) := by
    rw [frameLt_decode hr5]
    have h3 : decodeNat [true, true] = 3 := rfl
    rw [h3, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have hzero : (firstFrame rb).isEmpty = decide (r.1 = 0) := by
    rw [← hr0, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  have hinj : allF injPairRaw rb Rw =
      R.all fun s =>
        decide (r.1 = s.1) || !decide (r.2.1 = s.2.1) || !decide (r.2.2.1 = s.2.2.1) := by
    rw [allF_decode hR]
    intro sb s hs
    obtain ⟨hs0, hs1, hs2, -, -, -⟩ := decode_rec_fields hs
    simp only [injPairRaw, hr0, hr1, hr2, hs0, hs1, hs2]
  have hany : anyF adjEdgeRaw (delimit (firstFrame rb) ++ f3 rb) E =
      es.any fun e =>
        (decide (e.1 = r.1) && decide (e.2 = r.2.2.2.1)) ||
        (decide (e.1 = r.2.2.2.1) && decide (e.2 = r.1)) := by
    rw [anyF_decode hE]
    intro eb ed hed
    obtain ⟨he1, he2⟩ := decode_pair_fields hed
    simp only [adjEdgeRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj he1,
      Option.some.inj he2, hr0, hr3]
  rw [hdeg, hzero, hinj, hany]
  by_cases hp : r.2.2.2.1 < decodeNat N
  · have hpR : decodeNat (f3 rb) < R.length := by omega
    have hrp := frameAt_decode hR hpR
    simp only [hr3] at hrp
    obtain ⟨-, -, -, -, hrp4, -⟩ := decode_rec_fields hrp
    rw [List.getD_eq_getElem _ _ (by omega), hrp4]
  · simp [hp]

private theorem checkRaw_eq {x w : List Bool} {i : UnitLengthTreeGridEmbeddingInstance}
    {R : List Rec} (hx : bitDecode x = some i) (hw : bitDecode w = some R) :
    checkRaw x w = check i R := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hcntE : frameCountEq (firstFrame x) (delimit [] ++ afterFrame x) =
      decide (es.length + 1 = n) := by
    change (match undelimitBlocks (delimit [] ++ afterFrame x) with
      | some bs => decide (bs.length = decodeNat (firstFrame x))
      | none => false) = _
    change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some es at hE
    obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hE
    rw [blocks_delimit, hbs, Option.map_some]
    dsimp only
    rw [List.length_cons, ← length_eq_of_mapM_eq_some bitDecode hmap, en]
  have hcntR : frameCountEq (firstFrame x) w = decide (R.length = n) := by
    rw [frameCountEq_decode hw, en]
  simp only [checkRaw, check, hcntE, hcntR]
  by_cases hlen : es.length + 1 = n ∧ R.length = n
  · obtain ⟨heslen, hRlen⟩ := hlen
    have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
    obtain ⟨r₀, rs, rfl⟩ := List.exists_cons_of_ne_nil hRne
    have htail := decode_tail_of_cons hw
    have hsent := decode_sentinel (firstFrame x)
    rw [en] at hsent
    have hR2 := decode_list_append_singleton htail hsent
    have hzip : all2 (fun _ a b => succEqRaw (firstFrame a) (firstFrame b)) [] w
          (afterFrame w ++ delimit (delimit (firstFrame x) ++ [false, false, false, false])) =
        ((r₀ :: rs).zip ((r₀ :: rs).tail ++ [(n, 0, 0, 0, 0, [])])).all
          (fun p => decide (p.1.1 + 1 = p.2.1)) := by
      rw [all2_decode (Q := fun ra rb => decide (ra.1 + 1 = rb.1)) hw hR2]
      · simp
      · intro a b ra rb ha hb
        obtain ⟨ha0, -⟩ := decode_rec_fields ha
        obtain ⟨hb0, -⟩ := decode_rec_fields hb
        rw [succEqRaw_eq, ha0, hb0]
    have hed : allF edgeOkRaw (delimit (firstFrame x) ++ w) (afterFrame x) =
        es.all (edgeOk n (r₀ :: rs)) := by
      rw [allF_decode hE]
      intro eb ed hed'
      rw [edgeOkRaw_eq _ _ _ hw (by rw [en]; exact hRlen) hed', en]
    have hrc : allF recOkRaw (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ w)) w =
        (r₀ :: rs).all (recOk n es (r₀ :: rs)) := by
      rw [allF_decode hw]
      intro rb r hr
      rw [recOkRaw_eq _ _ _ _ hE hw (by rw [en]; exact hRlen) hr, en]
    rw [hzip, hed, hrc]
  · rw [not_and_or] at hlen
    rcases hlen with h | h <;> simp [h]

/-! ### The verifier runs in polynomial time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMem : IsPolyTime fun s => memNatRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (polyNatEq hA hF) hF hA
  have hUnit : IsPolyTime fun s => unitStepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and
        (combine Bool.or (polySuccEq (hF.comp polyF1) (hA.comp polyF1))
          (polySuccEq (hA.comp polyF1) (hF.comp polyF1)))
        (polyNatEq (hF.comp polyF2) (hA.comp polyF2)))
      (combine Bool.and
        (polyNatEq (hF.comp polyF1) (hA.comp polyF1))
        (combine Bool.or (polySuccEq (hF.comp polyF2) (hA.comp polyF2))
          (polySuccEq (hA.comp polyF2) (hF.comp polyF2))))
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) := by
    have hN := hF.comp hF
    have hRw := hF.comp hA
    have hu := hA.comp hF
    have hv := hA.comp hA
    have hru := polyFrameAt hu hRw
    have hrv := polyFrameAt hv hRw
    have hm1 : IsPolyTime fun s =>
        memNatRaw (afterFrame (afterFrame s))
          (r5 (frameAt (firstFrame (afterFrame s)) (afterFrame (firstFrame s)))) := by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
        (polyPack hv (hru.comp polyR5)).comp hMem
    have hm2 : IsPolyTime fun s =>
        memNatRaw (firstFrame (afterFrame s))
          (r5 (frameAt (afterFrame (afterFrame s)) (afterFrame (firstFrame s)))) := by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
        (polyPack hu (hrv.comp polyR5)).comp hMem
    have hust : IsPolyTime fun s =>
        unitStepRaw (frameAt (firstFrame (afterFrame s)) (afterFrame (firstFrame s)))
          (frameAt (afterFrame (afterFrame s)) (afterFrame (firstFrame s))) := by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
        (polyPack hru hrv).comp hUnit
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt hu hN) (polyNatLt hv hN))
      (polyNotB (polyNatEq hu hv))) hm1) hm2) hust
  have hAdj : IsPolyTime fun s => adjEdgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hInj : IsPolyTime fun s => injPairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
        (polyNotB (polyNatEq (hF.comp polyF1) (hA.comp polyF1))))
      (polyNotB (polyNatEq (hF.comp polyF2) (hA.comp polyF2)))
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) := by
    have hN := hF.comp hF
    have hE := (hF.comp hA).comp hF
    have hRw := (hF.comp hA).comp hA
    have hr := hA
    have hrp := polyFrameAt (hr.comp polyF3) hRw
    exact combine Bool.and
      (combine Bool.and
        (polyNotB (polyFrameLt (polyConst [true, true]) (hr.comp polyR5)))
        (combine Bool.or ((hr.comp hF).comp polyIsEmpty)
          (combine Bool.and
            (combine Bool.and (polyNatLt (hr.comp polyF3) hN)
              (polyNatLt (hrp.comp polyF4) (hr.comp polyF4)))
            (polyAnyF hAdj (polyPack (hr.comp hF) (hr.comp polyF3)) hE))))
      (polyAllF hInj hr hRw)
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hSent := polyPack hN (polyConst [false, false, false, false])
  have hTail := polyAppend (hW.comp hA) (hSent.comp polyDelimit)
  have hZip : IsPolyTime fun s =>
      all2 (fun _ a b => succEqRaw (firstFrame a) (firstFrame b)) [] (W s)
        (afterFrame (W s) ++
          delimit (delimit (firstFrame (X s)) ++ [false, false, false, false])) :=
    polyAll2 (polySuccEq ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (polyConst []) hW hTail
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyFrameCountEq hN (polyPack (polyConst []) hE))
          (polyFrameCountEq hN hW))
        hZip)
      (polyAllF hEdge (polyPack hN hW) hE))
    (polyAllF hRec (polyPack hN (polyPack hE hW)) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable UnitLengthTreeGridEmbeddingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List Rec) :=
    polyDecodable_list
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat
              (polyDecodable_prod polyDecodable_nat
                (polyDecodable_list polyDecodable_nat))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate bit-length bound and NP membership -/

private theorem length_bitEncode_rec_le (r : Rec) (M : ℕ)
    (h1 : r.1.size ≤ M) (h2 : r.2.1.size ≤ M) (h3 : r.2.2.1.size ≤ M)
    (h4 : r.2.2.2.1.size ≤ M) (h5 : r.2.2.2.2.1.size ≤ M)
    (hlen : r.2.2.2.2.2.length ≤ 3) (h6 : ∀ w ∈ r.2.2.2.2.2, w.size ≤ M) :
    (bitEncode r).length ≤ 16 * M + 8 := by
  obtain ⟨id, x, y, p, d, nbrs⟩ := r
  dsimp only at h1 h2 h3 h4 h5 hlen h6
  have hnbrs : (bitEncode nbrs).length ≤ 6 * M + 3 := by
    have := list_nat_encode_length_le nbrs M h6
    nlinarith
  change (delimit (bitEncode id) ++ (delimit (bitEncode x) ++ (delimit (bitEncode y) ++
    (delimit (bitEncode p) ++ (delimit (bitEncode d) ++ bitEncode nbrs))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_bitEncode_cert_le (R : List Rec) (M : ℕ)
    (h : ∀ r ∈ R, r.1.size ≤ M ∧ r.2.1.size ≤ M ∧ r.2.2.1.size ≤ M ∧ r.2.2.2.1.size ≤ M ∧
      r.2.2.2.2.1.size ≤ M ∧ r.2.2.2.2.2.length ≤ 3 ∧ ∀ w ∈ r.2.2.2.2.2, w.size ≤ M) :
    (bitEncode R).length ≤ R.length * (32 * M + 17) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    obtain ⟨h1, h2, h3, h4, h5, hlen, h6⟩ := h r (by simp)
    have hr := length_bitEncode_rec_le r M h1 h2 h3 h4 h5 hlen h6
    have hR := ih fun s hs => h s (by simp [hs])
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem binaryTreePartialGridRecognition_mem_NP :
    binaryTreePartialGridRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 81 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none =>
    simp [binaryTreePartialGridRecognitionDec, verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [binaryTreePartialGridRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, hok, hRlen, heslen, hb⟩ := check_complete hw hf
      have hes_le : es.length ≤ x.length := decoded_snd_list_length_le hx
      have hn_le : n ≤ x.length + 1 := by omega
      let M := 2 * (x.length + 1)
      have hsz : ∀ m < 2 * n, m.size ≤ M := fun m hm =>
        Nat.size_le.mpr (lt_of_lt_of_le (lt_of_lt_of_le hm (by omega : 2 * n ≤ M))
          (le_of_lt Nat.lt_two_pow_self))
      have hbound : (bitEncode R).length ≤ 81 * (x.length + 1) ^ 2 := by
        have h1 := length_bitEncode_cert_le R M fun r hr => by
          obtain ⟨a, b, c, d, e, fl, fw⟩ := hb r hr
          exact ⟨hsz _ (by omega), hsz _ b, hsz _ c, hsz _ (by omega), hsz _ (by omega), fl,
            fun w hw' => hsz _ (by have := fw w hw'; omega)⟩
        rw [hRlen] at h1
        have h2 : n * (32 * M + 17) ≤ (x.length + 1) * (32 * M + 17) :=
          Nat.mul_le_mul_right _ hn_le
        dsimp only [M] at h1 h2
        nlinarith
      refine ⟨bitEncode R, ?_, ?_⟩
      · simpa using hbound
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode R)]
        exact hok
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Rec) w with
      | none => simp [verify, hw] at hv
      | some R =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

/-! ### Concrete verifier checks on encoded inputs -/

/-- The raw verifier accepts a valid single-vertex instance with its valid certificate. -/
example :
    verify (bitEncode ((1, []) : UnitLengthTreeGridEmbeddingInstance),
      bitEncode ([(0, 0, 0, 0, 0, [])] : List Rec)) = true := by
  decide

/-- The raw verifier accepts a valid one-edge instance with its valid certificate. -/
example :
    verify (bitEncode ((2, [(0, 1)]) : UnitLengthTreeGridEmbeddingInstance),
      bitEncode ([(0, 0, 0, 0, 0, [1]), (1, 1, 0, 0, 1, [0])] : List Rec)) = true := by
  decide

/-- The raw verifier rejects a valid instance paired with a malformed encoded witness. -/
example :
    verify (bitEncode ((1, []) : UnitLengthTreeGridEmbeddingInstance), [true]) = false := by
  decide

/-- The raw verifier rejects a valid one-edge instance paired with a truncated witness. -/
example :
    verify (bitEncode ((2, [(0, 1)]) : UnitLengthTreeGridEmbeddingInstance),
      delimit (bitEncode ((0, 0, 0, 0, 0, [1]) : Rec)) ++ [true]) = false := by
  decide

/-- The raw verifier rejects a malformed encoded instance even with a well-formed certificate. -/
example :
    verify ([true], bitEncode ([(0, 0, 0, 0, 0, [])] : List Rec)) = false := by
  decide

/-- The raw verifier rejects a concrete witness for the disconnected graph `C_4 + K_1`, which has
`n - 1` edges, degree at most `2`, and a valid grid embedding, so the connectivity check fails. -/
example :
    verify (bitEncode ((5, [(0, 1), (1, 2), (2, 3), (3, 0)]) : UnitLengthTreeGridEmbeddingInstance),
      bitEncode ([(0, 0, 0, 0, 0, [1, 3]), (1, 1, 0, 0, 1, [0, 2]), (2, 1, 1, 1, 2, [1, 3]),
        (3, 0, 1, 2, 3, [2, 0]), (4, 2, 0, 0, 1, [])] : List Rec)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition
