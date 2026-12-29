/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# VERTEX K-CUT belongs to NP

A certificate for an instance `(n, E, P, w, K)` is a pair of lists. The first gives, for each
vertex `v < n` in order, a row `(ℓᵥ, sᵥ)`. A label `ℓᵥ = 0` puts `v` in the cut `C`, and `sᵥ` is
then the weight `w(v)`; otherwise `sᵥ = 0`. The second list repeats the numbers `sᵥ`, so that its
sum is the weight of `C`. The check `check i c` asks that the edge list describes a simple graph on
`n` vertices (the check of a GRAPH COLORING certificate, `GraphColoring.Verification.ok`, with the
edge list itself as the colors and `n` colors), that there are `n` weights and `K ≠ 0`, that the
rows match the weights and the second list, that every edge has an end in `C` or two ends with
equal labels, that the two vertices of every pair are outside `C` and carry different labels, and
that the second list sums to at most `K`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  vertex k-cut of weight at most `K`, the vertices of label `0` (labels stay equal along every
  path that avoids the cut), and a well-formed instance with such a cut `C` passes the certificate
  that labels each vertex outside `C` by the number, from `1`, of its connected component in the
  graph without `C`. That certificate has at most `16 (|x| + 1)²` bits on an encoding `x`
  (`length_certOf_le`).
* `checkPoly`: decoded tests compare rows with weights and selected weights in lockstep,
  look up labels at edge and pair endpoints, and bound the sum of the selected weights.
* `vertexKCut_mem_NP`: VERTEX K-CUT belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests (Checks mem_NP_of_checks)

/-! ### The check on decoded instances -/

/-- The certificate: a row `(ℓᵥ, sᵥ)` for each vertex `v`, and the list of the numbers `sᵥ`. -/
private abbrev Certificate := List (ℕ × ℕ) × List ℕ

/-- The label of the vertex `v`: the first entry of its row, `0` if it has none. -/
private def label (rows : List (ℕ × ℕ)) (v : ℕ) : ℕ := (rows.getD v (0, 0)).1

/-- A row `r = (ℓ, s)` of a vertex of weight `w`: `s = w` when `ℓ = 0`, and `s = 0` otherwise. -/
private def cutRowOk (r : ℕ × ℕ) (w : ℕ) : Bool :=
  if r.1 = 0 then decide (r.2 = w) else decide (r.2 = 0)

/-- Both ends of the edge `e` have rows, and one of them is in the cut or both labels agree. -/
private def cutEdgeOk (rows : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < rows.length) && decide (e.2 < rows.length) &&
    (decide (label rows e.1 = 0) || decide (label rows e.2 = 0) ||
      decide (label rows e.1 = label rows e.2))

/-- Both vertices of the pair `p` have rows, are outside the cut, and have different labels. -/
private def cutPairOk (rows : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < rows.length) && decide (p.2 < rows.length) && !decide (label rows p.1 = 0) &&
    !decide (label rows p.2 = 0) && !decide (label rows p.1 = label rows p.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : VertexKCutInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && decide (i.2.2.2.1.length = i.1) &&
    !decide (i.2.2.2.2 = 0) &&
    (decide (c.1.length = i.2.2.2.1.length) &&
      (c.1.zip i.2.2.2.1).all fun p => cutRowOk p.1 p.2) &&
    (decide (c.1.length = c.2.length) && (c.1.zip c.2).all fun p => decide (p.1.2 = p.2)) &&
    i.2.1.all (cutEdgeOk c.1) && i.2.2.1.all (cutPairOk c.1) &&
    !decide (i.2.2.2.2 < c.2.sum)

/-! ### The graph part: the GRAPH COLORING check with the edges as colors -/

private theorem ok_self_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n es es = true ↔
      es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  constructor
  · intro h
    exact (GraphColoring.Verification.sound h).1
  · rintro ⟨hnd, hes⟩
    have hrecs : GraphColoring.Verification.recs es es = es.map fun e => (e.1, e.2, e.1, e.2) :=
      List.zipWith_self
    simp only [GraphColoring.Verification.ok, hrecs, Bool.and_eq_true, beq_self_eq_true,
      true_and, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨⟨?_, fun e he => ?_⟩, ?_⟩
    · by_cases hn : n = 0 <;> simp [hn]
    · obtain ⟨h₁, h₂, h₃, -⟩ := hes e he
      rw [GraphColoring.Verification.single_iff]
      exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
    · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {e f} he hf hne => ?_) hnd
      rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hes e he).2.2.2 ?_, fun h => h,
        fun h => h, fun h => h, fun h => h⟩
      have hf' : (e.2, e.1) = f := Prod.ext h.2 h.1
      exact hf' ▸ hf

/-! ### Labels along paths that avoid the cut -/

/-- Labels agree along every path of the graph induced on a set of vertices with nonzero labels,
when every edge has an end of label `0` or equal labels at its ends. -/
private theorem label_eq_of_reachable {n : ℕ} {E rows : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, cutEdgeOk rows e = true) {S : Set (Fin n)}
    (hS : ∀ v ∈ S, label rows (v : ℕ) ≠ 0) {a b : S}
    (h : ((Cslib.Complexity.Karp.edgeGraph n E).induce S).Reachable a b) :
    label rows ((a : Fin n) : ℕ) = label rows ((b : Fin n) : ℕ) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons u v t hadj w ih =>
    rw [← ih]
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    have hu := hS _ u.2
    have hv := hS _ v.2
    rcases hadj.2 with he | he
    · have := hE _ he
      simp only [cutEdgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with (h | h) | h
      · exact absurd h hu
      · exact absurd h hv
      · exact h
    · have := hE _ he
      simp only [cutEdgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with (h | h) | h
      · exact absurd h hv
      · exact absurd h hu
      · exact h.symm

/-! ### Sums over the cut -/

-- The second entries of rows for all vertices `v < n`, summed over `v`.
private theorem sum_snd_eq {n : ℕ} {rows : List (ℕ × ℕ)} (hl : rows.length = n) :
    (rows.map Prod.snd).sum = ∑ v : Fin n, (rows.getD v (0, 0)).2 := by
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro j h₁ h₂
  simp only [List.length_map] at h₁
  simp [List.getElem?_eq_getElem h₁]

-- Rows that match the weights put the weight of each vertex of label `0` in its second entry.
private theorem snd_eq_of_rowOk {rows : List (ℕ × ℕ)} {W : List ℕ} (hl : rows.length = W.length)
    (hr : ∀ p ∈ rows.zip W, cutRowOk p.1 p.2 = true) {v : ℕ} (hv : v < rows.length) :
    (rows.getD v (0, 0)).2 = if label rows v = 0 then W.getD v 0 else 0 := by
  have hmem : (rows[v], W[v]'(hl ▸ hv)) ∈ rows.zip W := by
    have := List.getElem_mem (l := rows.zip W) (n := v)
      (by rw [List.length_zip, ← hl, Nat.min_self]; exact hv)
    simpa [List.getElem_zip] using this
  have := hr _ hmem
  simp only [cutRowOk] at this
  rw [label, List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ (hl ▸ hv)]
  split_ifs at this ⊢ <;> simpa using this

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a vertex k-cut of
weight at most `K`: the vertices of label `0`. -/
private theorem check_sound {i : VertexKCutInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ VertexKCutFeasible i := by
  classical
  obtain ⟨n, E, P, W, K⟩ := i
  obtain ⟨rows, sel⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgc, hWn⟩, hK⟩, hrl, hr⟩, hsl, hs⟩, hE⟩, hP⟩, hsum⟩ := h
  rw [ok_self_iff] at hgc
  have hsel : sel = rows.map Prod.snd := by
    apply List.ext_getElem (by simp [hsl])
    intro j h₁ h₂
    have hmem : (rows[j]'(hsl ▸ h₁), sel[j]) ∈ rows.zip sel := by
      have := List.getElem_mem (l := rows.zip sel) (n := j)
        (by rw [List.length_zip, hsl, Nat.min_self]; exact h₁)
      simpa [List.getElem_zip] using this
    simpa using (hs _ hmem).symm
  have hrn : rows.length = n := hrl.trans hWn
  have hPs : ∀ p ∈ P, p.1 < n ∧ p.2 < n ∧ label rows p.1 ≠ 0 ∧ label rows p.2 ≠ 0 ∧
      label rows p.1 ≠ label rows p.2 := by
    intro p hp
    have := hP p hp
    simp only [cutPairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := this
    exact ⟨hrn ▸ h₁, hrn ▸ h₂, h₃, h₄, h₅⟩
  refine ⟨⟨hgc, fun p hp => ⟨(hPs p hp).1, (hPs p hp).2.1⟩, hWn, Nat.pos_of_ne_zero hK⟩,
    Finset.univ.filter fun v : Fin n => label rows v = 0, ?_, ?_, ?_⟩
  · intro v hv p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨-, -, h₁, h₂, -⟩ := hPs p hp
    exact ⟨fun he => h₁ (he ▸ hv), fun he => h₂ (he ▸ hv)⟩
  · rw [Finset.sum_filter]
    have hW : ∀ v : Fin n, (if label rows v = 0 then W.getD v 0 else 0) =
        (rows.getD v (0, 0)).2 := fun v =>
      (snd_eq_of_rowOk hrl hr (hrn ▸ v.isLt)).symm
    rw [Finset.sum_congr rfl fun v _ => hW v, ← sum_snd_eq hrn, ← hsel]
    exact Nat.le_of_not_lt hsum
  · intro p hp hs ht hsC htC hreach
    obtain ⟨-, -, -, -, hne⟩ := hPs p hp
    have hS : ∀ v ∈ ((Finset.univ.filter fun v : Fin n => label rows v = 0 :
        Finset (Fin n)) : Set (Fin n))ᶜ, label rows (v : ℕ) ≠ 0 := by
      intro v hv
      simpa using hv
    exact hne (label_eq_of_reachable hE hS hreach)

/-! ### Completeness -/

/-- The graph of `i` without the vertices of `C`. -/
private abbrev rest (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    SimpleGraph ↥((C : Set (Fin i.1))ᶜ) :=
  (Graph i).induce ((C : Set (Fin i.1))ᶜ)

/-- The number, from `1`, of the connected component of a vertex `a` of the graph without `C`,
under a fixed numbering of those components. -/
private noncomputable def componentLabel (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) : ℕ :=
  (Finite.equivFin (rest i C).ConnectedComponent ((rest i C).connectedComponentMk a) : ℕ) + 1

private theorem componentLabel_eq_iff (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a b : ↥((C : Set (Fin i.1))ᶜ)) :
    componentLabel i C a = componentLabel i C b ↔ (rest i C).Reachable a b := by
  rw [componentLabel, componentLabel, Nat.add_right_cancel_iff, Fin.val_inj,
    Equiv.apply_eq_iff_eq, SimpleGraph.ConnectedComponent.eq]

private theorem componentLabel_le (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) : componentLabel i C a ≤ i.1 := by
  have h₁ := (Finite.equivFin (rest i C).ConnectedComponent
    ((rest i C).connectedComponentMk a)).isLt
  have h₂ : Nat.card (rest i C).ConnectedComponent ≤ Nat.card ↥((C : Set (Fin i.1))ᶜ) :=
    Nat.card_le_card_of_surjective _ fun c => c.ind fun v => ⟨v, rfl⟩
  have h₃ : Nat.card ↥((C : Set (Fin i.1))ᶜ) ≤ i.1 := by
    have := Finite.card_subtype_le fun v : Fin i.1 => v ∈ ((C : Set (Fin i.1))ᶜ)
    rwa [Nat.card_eq_fintype_card (α := Fin i.1), Fintype.card_fin] at this
  rw [componentLabel]
  omega

open Classical in
/-- The label of a vertex `v` for a cut `C`: `0` in `C` (and for `v ≥ n`), and otherwise the
number of its connected component in the graph without `C`. -/
private noncomputable def labelOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : ℕ) : ℕ :=
  if h : v < i.1 then
    if hC : (⟨v, h⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) then componentLabel i C ⟨⟨v, h⟩, hC⟩
    else 0
  else 0

/-- The rows of the certificate of a cut `C`. -/
private noncomputable def rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    List (ℕ × ℕ) :=
  (List.range i.1).map fun v =>
    (labelOf i C v, if labelOf i C v = 0 then i.2.2.2.1.getD v 0 else 0)

/-- The certificate of a cut `C`. -/
private noncomputable def certOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) : Certificate :=
  (rowsOf i C, (rowsOf i C).map Prod.snd)

private theorem length_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) :
    (rowsOf i C).length = i.1 := by
  simp [rowsOf]

private theorem getD_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) {v : ℕ}
    (hv : v < i.1) : (rowsOf i C).getD v (0, 0) =
      (labelOf i C v, if labelOf i C v = 0 then i.2.2.2.1.getD v 0 else 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_rowsOf] using hv)]
  simp [rowsOf]

private theorem label_rowsOf (i : VertexKCutInstance) (C : Finset (Fin i.1)) {v : ℕ}
    (hv : v < i.1) : label (rowsOf i C) v = labelOf i C v := by
  rw [label, getD_rowsOf i C hv]

private theorem labelOf_eq_zero_iff (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : Fin i.1) :
    labelOf i C v = 0 ↔ v ∈ C := by
  classical
  by_cases hC : v ∈ C
  · have : (⟨(v : ℕ), v.isLt⟩ : Fin i.1) ∉ ((C : Set (Fin i.1))ᶜ) := by simpa using hC
    simp [labelOf, this, hC]
  · have : (⟨(v : ℕ), v.isLt⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hC
    simp [labelOf, componentLabel, this, hC]

private theorem labelOf_of_mem_compl (i : VertexKCutInstance) (C : Finset (Fin i.1))
    (a : ↥((C : Set (Fin i.1))ᶜ)) :
    labelOf i C ((a : Fin i.1) : ℕ) = componentLabel i C a := by
  classical
  have h : (⟨((a : Fin i.1) : ℕ), (a : Fin i.1).isLt⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := a.2
  simp only [labelOf, (a : Fin i.1).isLt, dite_true, h]

/-- **Completeness.** A well-formed instance with a vertex k-cut `C` of weight at most `K` passes
the certificate of `C`. -/
private theorem check_complete {i : VertexKCutInstance} (hw : WellFormed i) {C : Finset (Fin i.1)}
    (hC : ∀ v ∈ C, ∀ p ∈ i.2.2.1, p.1 ≠ (v : ℕ) ∧ p.2 ≠ (v : ℕ))
    (hsum : ∑ v ∈ C, i.2.2.2.1.getD v 0 ≤ i.2.2.2.2)
    (hcut : ∀ p ∈ i.2.2.1, ∀ hs : p.1 < i.1, ∀ ht : p.2 < i.1,
      ∀ hsC : (⟨p.1, hs⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ),
        ∀ htC : (⟨p.2, ht⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ),
          ¬ ((Graph i).induce ((C : Set (Fin i.1))ᶜ)).Reachable
            ⟨⟨p.1, hs⟩, hsC⟩ ⟨⟨p.2, ht⟩, htC⟩) :
    check i (certOf i C) = true := by
  classical
  obtain ⟨hgc, hP, hWn, hK⟩ := hw
  have hrl := length_rowsOf i C
  have hrows : ∀ p ∈ (rowsOf i C).zip i.2.2.2.1, cutRowOk p.1 p.2 = true := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, lt_min_iff] at hj
    rw [← hpj, List.getElem_zip]
    have hr : (rowsOf i C)[j] = (labelOf i C j, if labelOf i C j = 0 then
        i.2.2.2.1.getD j 0 else 0) := by simp [rowsOf]
    rw [hr, List.getD_eq_getElem _ _ hj.2]
    simp only [cutRowOk]
    split_ifs <;> simp
  have hsel : ∀ p ∈ (rowsOf i C).zip ((rowsOf i C).map Prod.snd), p.1.2 = p.2 := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_map, Nat.min_self] at hj
    rw [← hpj]
    simp
  have hedges : ∀ e ∈ i.2.1, cutEdgeOk (rowsOf i C) e = true := by
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := hgc.2 e he
    simp only [cutEdgeOk, hrl, h₁, h₂, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, label_rowsOf i C h₁, label_rowsOf i C h₂]
    by_cases hu : (⟨e.1, h₁⟩ : Fin i.1) ∈ C
    · exact Or.inl (Or.inl ((labelOf_eq_zero_iff i C ⟨e.1, h₁⟩).2 hu))
    by_cases hv : (⟨e.2, h₂⟩ : Fin i.1) ∈ C
    · exact Or.inl (Or.inr ((labelOf_eq_zero_iff i C ⟨e.2, h₂⟩).2 hv))
    have hu' : (⟨e.1, h₁⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hu
    have hv' : (⟨e.2, h₂⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by simpa using hv
    have hadj : ((Graph i).induce ((C : Set (Fin i.1))ᶜ)).Adj ⟨⟨e.1, h₁⟩, hu'⟩
        ⟨⟨e.2, h₂⟩, hv'⟩ := by
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Graph,
        Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => h₃ (congrArg Fin.val h), Or.inl he⟩
    have e₁ := labelOf_of_mem_compl i C ⟨⟨e.1, h₁⟩, hu'⟩
    have e₂ := labelOf_of_mem_compl i C ⟨⟨e.2, h₂⟩, hv'⟩
    simp only at e₁ e₂
    exact Or.inr (by rw [e₁, e₂]; exact (componentLabel_eq_iff i C _ _).2 hadj.reachable)
  have hpairs : ∀ p ∈ i.2.2.1, cutPairOk (rowsOf i C) p = true := by
    intro p hp
    obtain ⟨hs, ht⟩ := hP p hp
    have hsC : (⟨p.1, hs⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by
      intro h
      exact (hC _ (by simpa using h) p hp).1 rfl
    have htC : (⟨p.2, ht⟩ : Fin i.1) ∈ ((C : Set (Fin i.1))ᶜ) := by
      intro h
      exact (hC _ (by simpa using h) p hp).2 rfl
    simp only [cutPairOk, hrl, hs, ht, decide_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, label_rowsOf i C hs, label_rowsOf i C ht]
    have e₁ := labelOf_of_mem_compl i C ⟨⟨p.1, hs⟩, hsC⟩
    have e₂ := labelOf_of_mem_compl i C ⟨⟨p.2, ht⟩, htC⟩
    simp only at e₁ e₂
    rw [e₁, e₂]
    exact ⟨⟨by simp [componentLabel], by simp [componentLabel]⟩,
      fun h => hcut p hp hs ht hsC htC ((componentLabel_eq_iff i C _ _).1 h)⟩
  have hsnd : ((rowsOf i C).map Prod.snd).sum = ∑ v ∈ C, i.2.2.2.1.getD v 0 := by
    rw [sum_snd_eq hrl, ← Finset.sum_filter_of_ne (p := fun v => v ∈ C) ?_]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [getD_rowsOf i C v.isLt, (labelOf_eq_zero_iff i C v).2 hv]
      simp
    · intro v _ hv
      by_contra hvC
      have h0 : labelOf i C v ≠ 0 := fun h => hvC ((labelOf_eq_zero_iff i C v).1 h)
      rw [getD_rowsOf i C v.isLt] at hv
      simp [h0] at hv
  change check i (rowsOf i C, (rowsOf i C).map Prod.snd) = true
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.length_map]
  exact ⟨⟨⟨⟨⟨⟨⟨(ok_self_iff _ _).2 hgc, hWn⟩, Nat.pos_iff_ne_zero.1 hK⟩, hrl.trans hWn.symm,
    hrows⟩, trivial, hsel⟩, hedges⟩, hpairs⟩, by omega⟩

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checkPoly : Checks (fun z : VertexKCutInstance × Certificate =>
    check z.1 z.2 = true) := by
  let Input := VertexKCutInstance × Certificate
  have input : Reads (fun z : Input => z) := source
  have edges := input.left.right.left
  have pairs := input.left.right.right.left
  have weights := input.left.right.right.right.left
  have bound := input.left.right.right.right.right
  have rows := input.right.left
  have selected := input.right.right
  -- Each zip checks the lengths as well as the entries.
  have row : Reads (fun z : Input × (ℕ × ℕ) × ℕ => z.2.1) := source.right.left
  have w : Reads (fun z : Input × (ℕ × ℕ) × ℕ => z.2.2) := source.right.right
  have zero := row.left.eq (fixed 0)
  have hrows := BusRouting.Reads.zip rows weights (p := fun _ r a => cutRowOk r a = true) (by
    simp only [cutRowOk, ite_eq_iff, decide_eq_true_eq]
    exact Checks.or (zero.both (row.right.eq w)) (zero.neg.both (row.right.eq (fixed 0))))
  have hsel := BusRouting.Reads.zip rows selected (p := fun _ r a => r.2 = a) (row.right.eq w)
  -- The two endpoint tests use the same label lookups, including the default for missing rows.
  have e : Reads (fun z : Input × ℕ × ℕ => z.2) := source.right
  have indices := (e.left.ltLen rows.up).both (e.right.ltLen rows.up)
  have u := (rows.up.getD e.left (0, 0)).left
  have v := (rows.up.getD e.right (0, 0)).left
  have hedges := edges.all (R := fun z a => cutEdgeOk z.2.1 a = true) (by
    simp only [cutEdgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact indices.both (Checks.or (Checks.or (u.eq (fixed 0)) (v.eq (fixed 0))) (u.eq v)))
  have hpairs := pairs.all (R := fun z a => cutPairOk z.2.1 a = true) (by
    simp only [cutPairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ((indices.both (u.eq (fixed 0)).neg).both (v.eq (fixed 0)).neg).both (u.eq v).neg)
  have graph := Checks.colour input.left.left edges edges
  have valid := (graph.and (weights.lenEq input.left.left)).and (bound.eq (fixed 0)).neg
  simpa only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip, Prod.forall] using
    ((((valid.and hrows).and hsel).and hedges).and hpairs).and (bound.lt selected.total).neg

/-! ### The certificate is short -/

private theorem labelOf_le (i : VertexKCutInstance) (C : Finset (Fin i.1)) (v : ℕ) :
    labelOf i C v ≤ i.1 := by
  classical
  unfold labelOf
  split_ifs with h hC
  · exact componentLabel_le _ _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

-- The entries of the rows of a cut are no longer in binary than `n` and a weight.
private theorem rowsOf_size_le (i : VertexKCutInstance) (C : Finset (Fin i.1)) {m : ℕ}
    (hWn : i.2.2.2.1.length = i.1) (hm : ∀ a ∈ i.2.2.2.1, a.size ≤ m) :
    ∀ r ∈ rowsOf i C, r.1.size ≤ i.1.size ∧ r.2.size ≤ m := by
  intro r hr
  simp only [rowsOf, List.mem_map, List.mem_range] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  refine ⟨Nat.size_le_size (labelOf_le i C v), ?_⟩
  dsimp only
  split_ifs
  · have hvW : v < i.2.2.2.1.length := hWn ▸ hv
    rw [List.getD_eq_getElem _ _ hvW]
    exact hm _ (List.getElem_mem hvW)
  · simp

/-- **The certificate is short.** On an encoding `x` of an instance with one weight per vertex,
the certificate of any set of vertices has at most `16 (|x| + 1)²` bits. -/
private theorem length_certOf_le {x : List Bool} {i : VertexKCutInstance}
    (hx : bitDecode x = some i) (hWn : i.2.2.2.1.length = i.1) (C : Finset (Fin i.1)) :
    (bitEncode (certOf i C)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, P, W, K⟩ := i
  obtain ⟨_, r₁, e₁, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨_, r₂, e₂, -, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨_, r₃, e₃, -, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Wp, _, e₄, hWp, -⟩ := decoded_pair_parts hr₃
  have hl : 2 * Wp.length + 1 ≤ x.length := by
    rw [e₁, e₂, e₃, e₄]
    simp only [List.length_append, length_delimit]
    omega
  dsimp only at hWn
  have hn : n ≤ x.length := by have := decoded_list_length_le hWp; omega
  have hm (a : ℕ) (ha : a ∈ W) : a.size ≤ x.length := by
    have h := (length_bitEncode_le_of_mem ha).trans (decoded_list_nat_encode_length_le hWp)
    rw [BinaryNatEncoding.length_bitEncode] at h
    omega
  have hrows := rowsOf_size_le (n, E, P, W, K) C hWn hm
  have hr := length_bitEncode_list_le (l := rowsOf (n, E, P, W, K) C) (m := 3 * x.length + 1)
    (fun r hr => by
      obtain ⟨h₁, h₂⟩ := hrows r hr
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have h₃ := h₁.trans ((size_le_self n).trans hn)
      omega)
  have hs := list_nat_encode_length_le ((rowsOf (n, E, P, W, K) C).map Prod.snd) x.length
    (fun a ha => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact (hrows r hr).2)
  simp only [List.length_map, length_rowsOf] at hr hs
  rw [certOf, length_bitEncode_prod]
  dsimp only
  nlinarith

/-- **VERTEX K-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem vertexKCut_mem_NP :
    vertexKCutDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable VertexKCutInstance := polyDecodable_prod hn (polyDecodable_prod hp
    (polyDecodable_prod hp (polyDecodable_prod (polyDecodable_list hn) hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod hp (polyDecodable_list hn)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ VertexKCutFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 16 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := VertexKCutInstance) x <;> simp [vertexKCutDec, hx]
  · obtain ⟨hw, C, hC, hsum, hcut⟩ := hg
    exact ⟨certOf i C, check_complete hw hC hsum hcut,
      by simpa using length_certOf_le hx hw.2.2.1 C⟩

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
