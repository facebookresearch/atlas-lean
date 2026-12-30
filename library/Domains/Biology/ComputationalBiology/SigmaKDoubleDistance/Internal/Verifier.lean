/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Labels
public import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# A verifier on lists

A certificate for a resolution of cost at most `b` at cutoff `.finite r` lists the switched singular
adjacencies, a label for each duplicated extremity, and, for the linear layout, a rank for each
extremity of either genome. The verifier checks that the instance is well formed with the required
layout, that labels agree along the adjacencies of the resolution and of the duplicated genome, and
that the score read off the labels gives a cost of at most `b`. For the linear layout it checks that
each extremity is a telomere or has a neighbour of smaller rank: the other end of its gene, or its
partner. An instance with bound `b` has a certificate exactly when it is well formed with the layout
and some resolution costs at most `b` at cutoff `.finite r`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

/-- Whether some pair of the list contains `v`. -/
def cov (E : List (ℕ × ℕ)) (v : ℕ) : Bool := E.any fun e => decide (e.1 = v) || decide (e.2 = v)

/-- The entries of `R` whose label in the list `L` is `t`. -/
def cls (R L : List ℕ) (t : ℕ) : List ℕ := R.filter fun v => decide (L.getD v 0 = t)

/-- The value of a class that is given as a list of extremities, as in `classValue`. -/
def clsVal (r : ℕ) (E₁ E₂ : List (ℕ × ℕ)) (C : List ℕ) : ℕ :=
  if (!C.isEmpty && (decide (C.length < 2 * r + 3) &&
    C.all fun v => cov E₁ v && cov E₂ v)) = true then 2
  else if (decide (C.length < 2 * r + 2) && decide (C.length - 2 * (C.length / 2) = 1)) = true
    then 1 else 0

/-- The sum of the values of the classes whose labels are in `R`. -/
def labScore (r : ℕ) (R : List ℕ) (E₁ E₂ : List (ℕ × ℕ)) (L : List ℕ) : ℕ :=
  (R.map fun t => clsVal r E₁ E₂ (cls R L t)).sum

/-- Whether labels agree along each pair of the list. -/
def closedB (E : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  E.all fun e => decide (L.getD e.1 0 = L.getD e.2 0)

/-- The entries of `E` are pairs of distinct numbers below `M`. -/
private def ValidPairs (M : ℕ) (E : List (ℕ × ℕ)) : Prop := ∀ e ∈ E, e.1 < M ∧ e.2 < M ∧ e.1 ≠ e.2

private theorem edgeGraph_adj {M : ℕ} {E : List (ℕ × ℕ)} {u v : Fin M} :
    (edgeGraph M E).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [edgeGraph, fromRel_adj]

private theorem cov_iff {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidPairs M E) (v : Fin M) :
    cov E v = true ↔ ∃ w, (edgeGraph M E).Adj v w := by
  simp only [cov, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, edgeGraph_adj]
  constructor
  · rintro ⟨⟨a, b⟩, he, h | h⟩ <;> obtain ⟨h1, h2, h3⟩ := hE _ he <;> simp only at h h1 h2 h3
    · exact ⟨⟨b, h2⟩, fun e => h3 (by rw [h, e]), .inl (by rw [← h]; exact he)⟩
    · exact ⟨⟨a, h1⟩, fun e => h3 (by rw [h, e]), .inr (by rw [← h]; exact he)⟩
  · rintro ⟨w, -, h | h⟩
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩

private theorem closedB_iff {M : ℕ} {E : List (ℕ × ℕ)} (hE : ValidPairs M E) (L : List ℕ) :
    closedB E L = true ↔ ∀ u v, (edgeGraph M E).Adj u v → L.getD u.val 0 = L.getD v.val 0 := by
  simp only [closedB, List.all_eq_true, decide_eq_true_eq, edgeGraph_adj]
  constructor
  · rintro h u v ⟨-, he | he⟩
    · exact h _ he
    · exact (h _ he).symm
  · rintro h ⟨a, b⟩ he
    obtain ⟨h1, h2, h3⟩ := hE _ he
    exact h ⟨a, h1⟩ ⟨b, h2⟩ ⟨fun e => h3 (congrArg Fin.val e), .inl he⟩

section Score

variable {n r : ℕ} {E₁ E₂ : List (ℕ × ℕ)}

private theorem mem_cls {M : ℕ} {L : List ℕ} {t v : ℕ} :
    v ∈ cls (List.range M) L t ↔ v < M ∧ L.getD v 0 = t := by
  simp [cls]

private theorem length_cls {L : List ℕ} {t : ℕ} : (cls (List.range (2 * n)) L t).length =
    (labelClass (fun v : Fin (2 * n) => L.getD v.val 0) t).card := by
  classical
  have hnd : (cls (List.range (2 * n)) L t).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext v
  simp only [List.mem_toFinset, Finset.mem_map, mem_labelClass, Fin.valEmbedding_apply, mem_cls]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w.isLt, h⟩

private theorem clsVal_eq (h1 : ValidPairs (2 * n) E₁) (h2 : ValidPairs (2 * n) E₂) (L : List ℕ)
    (t : ℕ) :
    clsVal r E₁ E₂ (cls (List.range (2 * n)) L t) =
      classValue (edgeGraph (2 * n) E₁) (edgeGraph (2 * n) E₂) r (fun v => L.getD v.val 0) t := by
  have hl := length_cls (n := n) (L := L) (t := t)
  have hc : ((!(cls (List.range (2 * n)) L t).isEmpty &&
      (decide ((cls (List.range (2 * n)) L t).length < 2 * r + 3) &&
        (cls (List.range (2 * n)) L t).all fun v => cov E₁ v && cov E₂ v)) = true) ↔
      ClassCycle (edgeGraph (2 * n) E₁) (edgeGraph (2 * n) E₂) r (fun v => L.getD v.val 0) t := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [← Finset.card_pos, ← hl, List.length_pos_iff, Bool.eq_false_iff, ne_eq,
        List.isEmpty_iff]
    · rw [hl]; omega
    · constructor
      · intro h v hv
        obtain ⟨h3, h4⟩ := h v.val (mem_cls.mpr ⟨v.isLt, mem_labelClass.mp hv⟩)
        exact ⟨(cov_iff h1 v).mp h3, (cov_iff h2 v).mp h4⟩
      · intro h v hv
        obtain ⟨h3, h4⟩ := mem_cls.mp hv
        obtain ⟨h5, h6⟩ := h ⟨v, h3⟩ (mem_labelClass.mpr h4)
        exact ⟨(cov_iff h1 ⟨v, h3⟩).mpr h5, (cov_iff h2 ⟨v, h3⟩).mpr h6⟩
  have ho : ((decide ((cls (List.range (2 * n)) L t).length < 2 * r + 2) &&
      decide ((cls (List.range (2 * n)) L t).length -
        2 * ((cls (List.range (2 * n)) L t).length / 2) = 1)) = true) ↔
      ClassOdd r (fun v : Fin (2 * n) => L.getD v.val 0) t := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ClassOdd, hl, Nat.odd_iff]
    omega
  unfold clsVal classValue
  by_cases h : ClassCycle (edgeGraph (2 * n) E₁) (edgeGraph (2 * n) E₂) r
      (fun v => L.getD v.val 0) t
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h]
    by_cases h' : ClassOdd r (fun v : Fin (2 * n) => L.getD v.val 0) t
    · rw [ite_eq_left (ho.mpr h'), ite_eq_left h']
    · rw [ite_eq_right (fun h'' => h' (ho.mp h'')), ite_eq_right h']

/-- **The program computes the sum of the class values** of a labelling, for two lists of pairs of
distinct numbers below `2 n`. -/
private theorem labScore_eq (h1 : ValidPairs (2 * n) E₁) (h2 : ValidPairs (2 * n) E₂) (L : List ℕ) :
    labScore r (List.range (2 * n)) E₁ E₂ L = ∑ t ∈ Finset.range (2 * n),
      classValue (edgeGraph (2 * n) E₁) (edgeGraph (2 * n) E₂) r (fun v => L.getD v.val 0) t := by
  unfold labScore
  simp only [clsVal_eq h1 h2]
  rfl

end Score

/-! ### Resolutions as lists -/

/-- Copy `c` of the singular extremity `a`, as a duplicated extremity. -/
def liftIdx (a c : ℕ) : ℕ := 4 * (a / 2) + 2 * c + (a - 2 * (a / 2))

/-- The adjacencies of the resolution of the singular adjacency list `es` that switches the
adjacencies in `S`. -/
def resList (es S : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.flatMap fun e =>
  if e ∈ S then [(liftIdx e.1 0, liftIdx e.2 1), (liftIdx e.1 1, liftIdx e.2 0)]
  else [(liftIdx e.1 0, liftIdx e.2 0), (liftIdx e.1 1, liftIdx e.2 1)]

private theorem mem_resList {es S : List (ℕ × ℕ)} {a b : ℕ} : (a, b) ∈ resList es S ↔
    ∃ e ∈ es, ∃ c < 2, ∃ d < 2, a = liftIdx e.1 c ∧ b = liftIdx e.2 d ∧ (c ≠ d ↔ e ∈ S) := by
  simp only [resList, List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun he => ?_
  by_cases h : e ∈ S
  · simp only [h, ite_true, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, iff_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨0, by omega, 1, by omega, h1, h2, by omega⟩
      · exact ⟨1, by omega, 0, by omega, h1, h2, by omega⟩
    · rintro ⟨c, hc, d, hd, h1, h2, h3⟩
      rcases (show (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
  · simp only [h, ite_false, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, iff_false,
      not_not]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨0, by omega, 0, by omega, h1, h2, rfl⟩
      · exact ⟨1, by omega, 1, by omega, h1, h2, rfl⟩
    · rintro ⟨c, hc, d, hd, h1, h2, rfl⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩

private theorem forget_liftIdx {a c : ℕ} (hc : c < 2) : forgetCopyIndex (liftIdx a c) = a := by
  unfold forgetCopyIndex liftIdx; omega

private theorem copy_liftIdx {a c : ℕ} (hc : c < 2) : liftIdx a c / 2 % 2 = c := by
  unfold liftIdx; omega

private theorem liftIdx_forget (u : ℕ) : liftIdx (forgetCopyIndex u) (u / 2 % 2) = u := by
  unfold forgetCopyIndex liftIdx; omega

private theorem validPairs_of_adjacencyList {M : ℕ} {es : List (ℕ × ℕ)} (h : IsAdjacencyList M es) :
    ValidPairs M es := fun e he => by have := h.2 e he; omega

private theorem validPairs_resList {n : ℕ} {es : List (ℕ × ℕ)} (h : IsAdjacencyList (2 * n) es)
    (S : List (ℕ × ℕ)) : ValidPairs (2 * (2 * n)) (resList es S) := by
  rintro ⟨a, b⟩ hab
  obtain ⟨e, he, c, hc, d, hd, rfl, rfl, -⟩ := mem_resList.mp hab
  have h1 := h.2 e he
  refine ⟨?_, ?_, fun h2 => ?_⟩
  · unfold liftIdx; simp only; omega
  · unfold liftIdx; simp only; omega
  · have := congrArg forgetCopyIndex h2
    simp only at this
    rw [forget_liftIdx hc, forget_liftIdx hd] at this
    omega

private theorem copyLabel_bne {n : ℕ} (u v : Fin (2 * (2 * n))) :
    (copyLabel u != copyLabel v) = decide (u.val / 2 % 2 ≠ v.val / 2 % 2) := by
  unfold copyLabel
  rcases Nat.mod_two_eq_zero_or_one (u.val / 2) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (v.val / 2) with h' | h' <;> simp [h, h']

/-- **The list of a resolution describes the resolved genome**, for an adjacency list `es` and a
list `S` that holds exactly those adjacencies of `es` that the choice switches. -/
private theorem edgeGraph_resList {n : ℕ} {es S : List (ℕ × ℕ)} (h : IsAdjacencyList (2 * n) es)
    (choose : Resolution n)
    (hS : ∀ u v : Fin (2 * n), (u.val, v.val) ∈ es →
      choose s(u, v) = decide ((u.val, v.val) ∈ S)) :
    edgeGraph (2 * (2 * n)) (resList es S) = resolved (edgeGraph (2 * n) es) choose := by
  have key (u v : Fin (2 * (2 * n))) : (u.val, v.val) ∈ resList es S ↔
      ((forgetCopy u).val, (forgetCopy v).val) ∈ es ∧
        (copyLabel u != copyLabel v) = choose s(forgetCopy u, forgetCopy v) := by
    rw [mem_resList, copyLabel_bne]
    constructor
    · rintro ⟨e, he, c, hc, d, hd, h1, h2, h3⟩
      have e1 : (forgetCopy u).val = e.1 := by simp only [forgetCopy, h1]; exact forget_liftIdx hc
      have e2 : (forgetCopy v).val = e.2 := by simp only [forgetCopy, h2]; exact forget_liftIdx hd
      have hm : ((forgetCopy u).val, (forgetCopy v).val) ∈ es := by rw [e1, e2]; exact he
      refine ⟨hm, ?_⟩
      rw [hS _ _ hm, e1, e2, h1, h2, copy_liftIdx hc, copy_liftIdx hd]
      exact decide_eq_decide.mpr h3
    · rintro ⟨hm, hc⟩
      rw [hS _ _ hm] at hc
      refine ⟨_, hm, u.val / 2 % 2, by omega, v.val / 2 % 2, by omega, (liftIdx_forget _).symm,
        (liftIdx_forget _).symm, decide_eq_decide.mp hc⟩
  ext u v
  rw [edgeGraph_adj, key u v, key v u]
  change _ ↔ (edgeGraph (2 * n) es).Adj _ _ ∧ _
  rw [edgeGraph_adj]
  have hcomm : ((copyLabel v != copyLabel u) = choose s(forgetCopy v, forgetCopy u)) ↔
      ((copyLabel u != copyLabel v) = choose s(forgetCopy u, forgetCopy v)) := by
    rw [Sym2.eq_swap, show (copyLabel v != copyLabel u) = (copyLabel u != copyLabel v) by
      cases copyLabel u <;> cases copyLabel v <;> rfl]
  rw [hcomm]
  constructor
  · rintro ⟨-, ⟨hm, hc⟩ | ⟨hm, hc⟩⟩
    · exact ⟨⟨fun e => by have := (h.2 _ hm).1; rw [e] at this; omega, .inl hm⟩, hc⟩
    · exact ⟨⟨fun e => by have := (h.2 _ hm).1; rw [e] at this; omega, .inr hm⟩, hc⟩
  · rintro ⟨⟨hne, hm⟩, hc⟩
    refine ⟨fun e => hne (by rw [e]), ?_⟩
    rcases hm with hm | hm
    · exact .inl ⟨hm, hc⟩
    · exact .inr ⟨hm, hc⟩

private theorem isGenome_resolved {n : ℕ} {G : SimpleGraph (Fin (2 * n))} (hG : IsGenome G)
    (choose : Resolution n) : IsGenome (resolved G choose) := by
  rintro u v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
  have hf := hG _ _ _ hv hw
  rw [hf, ← hw'] at hv'
  rw [copyLabel_bne, copyLabel_bne] at hv'
  have h1 := decide_eq_decide.mp hv'
  have h2 := congrArg Fin.val hf
  simp only [forgetCopy, forgetCopyIndex] at h2
  apply Fin.ext
  omega

/-! ### Well-formed instances -/

/-- Whether `E` is an adjacency list on the numbers below `M`. -/
def adjB (M : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  decide (E.Pairwise fun e f => (!decide (e = f)) = true) &&
    E.all fun e => decide (e.1 < e.2) && decide (e.2 < M)

/-- Whether any two pairs of the list that share a number are equal. -/
def genB (E : List (ℕ × ℕ)) : Bool := E.all fun e => E.all fun f =>
  !(decide (e.1 = f.1) || (decide (e.1 = f.2) || (decide (e.2 = f.1) || decide (e.2 = f.2)))) ||
    decide (e = f)

/-- The other end of the gene of an extremity. -/
def mate (v : ℕ) : ℕ := if v - 2 * (v / 2) = 0 then v + 1 else v - 1

/-- Whether each number of `R` is in no pair of `E` or has a neighbour of smaller rank: the other
end of its gene, or its partner in a pair of `E`. -/
def rankB (R : List ℕ) (E : List (ℕ × ℕ)) (ρ : List ℕ) : Bool := R.all fun v =>
  !cov E v || (decide (ρ.getD (mate v) 0 < ρ.getD v 0) || E.any fun e =>
    (decide (e.1 = v) && decide (ρ.getD e.2 0 < ρ.getD v 0)) ||
      (decide (e.2 = v) && decide (ρ.getD e.1 0 < ρ.getD v 0)))

/-- The check that the genome with adjacency list `E` on the extremities `R` has a layout; the
linear layout uses the ranks `ρ`. -/
def layB (layout : Layout) (R : List ℕ) (E : List (ℕ × ℕ)) (ρ : List ℕ) : Bool :=
  match layout with
  | .linear => rankB R E ρ
  | .circular => R.all fun v => cov E v
  | .unrestricted => true

private theorem adjB_iff {M : ℕ} {E : List (ℕ × ℕ)} : adjB M E = true ↔ IsAdjacencyList M E := by
  simp only [adjB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, IsAdjacencyList, List.Nodup, ne_eq]

private theorem genB_iff {M : ℕ} {E : List (ℕ × ℕ)} (hE : IsAdjacencyList M E) :
    genB E = true ↔ IsGenome (edgeGraph M E) := by
  simp only [genB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro h u v w hv hw
    rw [edgeGraph_adj] at hv hw
    apply Fin.ext
    rcases hv.2 with hv | hv <;> rcases hw.2 with hw | hw <;>
      have h1 := (hE.2 _ hv).1 <;> have h2 := (hE.2 _ hw).1 <;>
      rcases h _ hv _ hw with ⟨h3, h4, h5, h6⟩ | h3 <;>
      simp only [Prod.mk.injEq, not_true_eq_false] at * <;> omega
  · rintro h ⟨a, b⟩ he ⟨a', b'⟩ hf
    have h1 := hE.2 _ he
    have h2 := hE.2 _ hf
    simp only at h1 h2
    have adj {x y : ℕ} (hx : x < M) (hy : y < M) (hxy : (x, y) ∈ E ∨ (y, x) ∈ E) :
        (edgeGraph M E).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [edgeGraph_adj]
      refine ⟨fun e => ?_, hxy⟩
      have e' := congrArg Fin.val e
      simp only at e'
      rcases hxy with hxy | hxy <;> have := (hE.2 _ hxy).1 <;> simp only at this <;> omega
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h3, h4⟩ := hcon
    apply h4
    have h5 : a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by
      by_contra h6
      simp only [not_or] at h6
      exact h3 h6
    rcases h5 with rfl | rfl | rfl | rfl
    · have := h _ _ _ (adj (by omega) h1.2 (.inl he)) (adj (by omega) h2.2 (.inl hf))
      rw [Fin.ext_iff] at this; simp only at this; rw [this]
    · have := h _ _ _ (adj (by omega) h1.2 (.inl he)) (adj (by omega) (by omega) (.inr hf))
      rw [Fin.ext_iff] at this; simp only at this; omega
    · have := h _ _ _ (adj h1.2 (by omega) (.inr he)) (adj (by omega) h2.2 (.inl hf))
      rw [Fin.ext_iff] at this; simp only at this; omega
    · have := h _ _ _ (adj h1.2 (by omega) (.inr he)) (adj h2.2 (by omega) (.inr hf))
      rw [Fin.ext_iff] at this; simp only at this; rw [this]

section Layout

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem mate_lt {v : ℕ} (hv : v < 2 * n) : mate v < 2 * n := by
  unfold mate; split_ifs <;> omega

private theorem mate_adj {v w : Fin (2 * n)} : (geneLinks n).Adj v w ↔ w.val = mate v.val := by
  rw [geneLinks, fromRel_adj, ne_eq, Fin.ext_iff]
  unfold mate
  split_ifs <;> omega

/-- For an adjacency list, the neighbours of an extremity in the edge graph with the gene links
added are the other end of its gene and every other endpoint of an incident listed edge. -/
private theorem link_iff (hE : IsAdjacencyList (2 * n) E) {v : Fin (2 * n)} {P : ℕ → Prop} :
    (∃ w, (edgeGraph (2 * n) E ⊔ geneLinks n).Adj v w ∧ P w.val) ↔
      P (mate v.val) ∨ ∃ e ∈ E, (e.1 = v.val ∧ P e.2) ∨ (e.2 = v.val ∧ P e.1) := by
  constructor
  · rintro ⟨w, h | h, hP⟩
    · right
      rw [edgeGraph_adj] at h
      rcases h.2 with h | h
      · exact ⟨_, h, .inl ⟨rfl, hP⟩⟩
      · exact ⟨_, h, .inr ⟨rfl, hP⟩⟩
    · left; rw [mate_adj] at h; rw [← h]; exact hP
  · rintro (hP | ⟨⟨a, b⟩, he, ⟨h1, hP⟩ | ⟨h1, hP⟩⟩)
    · exact ⟨⟨mate v.val, mate_lt v.isLt⟩, .inr (mate_adj.mpr rfl), hP⟩
    · have h2 := hE.2 _ he
      simp only at h1 h2 hP
      refine ⟨⟨b, h2.2⟩, .inl (edgeGraph_adj.mpr ⟨fun e => ?_, .inl (by rw [← h1]; exact he)⟩), hP⟩
      have := congrArg Fin.val e; simp only at this; omega
    · have h2 := hE.2 _ he
      simp only at h1 h2 hP
      refine ⟨⟨a, by omega⟩, .inl (edgeGraph_adj.mpr ⟨fun e => ?_, .inr (by rw [← h1]; exact he)⟩),
        hP⟩
      have := congrArg Fin.val e; simp only at this; omega

private theorem isTelomere_iff (hE : IsAdjacencyList (2 * n) E) (v : Fin (2 * n)) :
    IsTelomere (edgeGraph (2 * n) E) v ↔ cov E v.val = false := by
  rw [IsTelomere, ← cov_iff (validPairs_of_adjacencyList hE), Bool.not_eq_true]

private theorem rankB_iff (hE : IsAdjacencyList (2 * n) E) (ρ : List ℕ) :
    rankB (List.range (2 * n)) E ρ = true ↔ ∀ v : Fin (2 * n),
      IsTelomere (edgeGraph (2 * n) E) v ∨ ∃ w, (edgeGraph (2 * n) E ⊔ geneLinks n).Adj v w ∧
        ρ.getD w.val 0 < ρ.getD v.val 0 := by
  simp only [rankB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · intro h v
    rw [isTelomere_iff hE, link_iff hE (P := fun x => ρ.getD x 0 < ρ.getD v.val 0)]
    exact h v.val v.isLt
  · intro h v hv
    have := h ⟨v, hv⟩
    rw [isTelomere_iff hE, link_iff hE (P := fun x => ρ.getD x 0 < ρ.getD v 0)] at this
    exact this

/-- **The layout check is sound**, for a genome given by an adjacency list and for any ranks. -/
private theorem hasLayout_of_layB (hE : IsAdjacencyList (2 * n) E) {layout : Layout} {ρ : List ℕ}
    (h : layB layout (List.range (2 * n)) E ρ = true) :
    HasLayout layout (edgeGraph (2 * n) E) := by
  cases layout with
  | unrestricted => trivial
  | circular =>
    intro u hu
    rw [isTelomere_iff hE] at hu
    simp only [layB, List.all_eq_true, List.mem_range] at h
    rw [h u.val u.isLt] at hu
    exact Bool.noConfusion hu
  | linear =>
    have h' := (rankB_iff hE ρ).mp h
    intro u
    induction hk : ρ.getD u.val 0 using Nat.strong_induction_on generalizing u with
    | _ k ih =>
      rcases h' u with ht | ⟨w, hw, hlt⟩
      · exact ⟨u, ht, Reachable.refl u⟩
      · obtain ⟨v, hv, hr⟩ := ih _ (hk ▸ hlt) w rfl
        exact ⟨v, hv, hw.reachable.trans hr⟩

/-- **The layout check is complete**: a genome given by an adjacency list and having the layout
passes it for some ranks, all at most `2 n`. -/
private theorem exists_layB (hE : IsAdjacencyList (2 * n) E) {layout : Layout}
    (h : HasLayout layout (edgeGraph (2 * n) E)) :
    ∃ ρ : List ℕ, ρ.length = 2 * n ∧ (∀ x ∈ ρ, x ≤ 2 * n) ∧
      layB layout (List.range (2 * n)) E ρ = true := by
  classical
  cases layout with
  | unrestricted => exact ⟨List.replicate (2 * n) 0, by simp, by simp, rfl⟩
  | circular =>
    refine ⟨List.replicate (2 * n) 0, by simp, by simp, ?_⟩
    simp only [layB, List.all_eq_true, List.mem_range]
    intro v hv
    have := h ⟨v, hv⟩
    rw [isTelomere_iff hE, Bool.not_eq_false] at this
    exact this
  | linear =>
    let G := edgeGraph (2 * n) E ⊔ geneLinks n
    have hex (u : Fin (2 * n)) : ∃ k, ∃ v, IsTelomere (edgeGraph (2 * n) E) v ∧
        ∃ p : G.Walk u v, p.length = k := by
      obtain ⟨v, hv, ⟨p⟩⟩ := h u
      exact ⟨_, v, hv, p, rfl⟩
    let d : Fin (2 * n) → ℕ := fun u => Nat.find (hex u)
    have hd (u) : d u ≤ 2 * n := by
      obtain ⟨v, hv, ⟨p⟩⟩ := h u
      have h1 : d u ≤ p.toPath.val.length := Nat.find_min' (hex u) ⟨v, hv, p.toPath.val, rfl⟩
      have h2 := p.toPath.property.length_lt
      rw [Fintype.card_fin] at h2
      omega
    have hget (v : Fin (2 * n)) : (List.ofFn d).getD v.val 0 = d v := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    refine ⟨List.ofFn d, by simp, ?_, (rankB_iff hE _).mpr fun u => ?_⟩
    · intro x hx
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
      exact hd u
    · obtain ⟨v, hv, p, hp⟩ := Nat.find_spec (hex u)
      cases p with
      | nil => exact .inl hv
      | @cons _ w _ ha p =>
        right
        refine ⟨w, ha, ?_⟩
        rw [hget, hget]
        have h1 : d w ≤ p.length := Nat.find_min' (hex w) ⟨v, hv, p, rfl⟩
        rw [Walk.length_cons] at hp
        change d w < Nat.find (hex u)
        omega

end Layout

/-! ### Certificates -/

/-- Certificates: the switched singular adjacencies, a label for each duplicated extremity, and
ranks for the extremities of the singular and of the duplicated genome. -/
abbrev Cert := List (ℕ × ℕ) × List ℕ × List ℕ × List ℕ

/-- The check that an instance is well formed with the layout, with ranks `ρ₁` and `ρ₂` for its
singular and its duplicated genome. -/
def wellFormedB (layout : Layout) (i : InstanceData) (ρ₁ ρ₂ : List ℕ) : Bool :=
  (i.1.all fun b => b) && (adjB (2 * i.1.length) i.2.1 && (adjB (4 * i.1.length) i.2.2 &&
    (genB i.2.1 && (genB i.2.2 && (layB layout (List.range (2 * i.1.length)) i.2.1 ρ₁ &&
      layB layout (List.range (4 * i.1.length)) i.2.2 ρ₂)))))

/-- The check that the labels `L` agree along the resolution that switches `S` and along the
duplicated genome, and that their score gives a cost of at most `b` at cutoff `.finite r`. -/
def costB (r : ℕ) (i : InstanceData) (b : ℕ) (S : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  closedB (resList i.2.1 S) L && (closedB i.2.2 L &&
    !decide (b + labScore r (List.range (4 * i.1.length)) (resList i.2.1 S) i.2.2 L <
      4 * i.1.length))

/-- The verifier: the instance is well formed with the layout, and the certificate gives a cost of
at most the bound. -/
def verify (layout : Layout) (r : ℕ) (p : (InstanceData × ℕ) × Cert) : Bool :=
  wellFormedB layout p.1.1 p.2.2.2.1 p.2.2.2.2 && costB r p.1.1 p.1.2 p.2.1 p.2.2.1

section Correct

variable {layout : Layout} {r : ℕ} {i : InstanceData}

private theorem four_mul_familyCount : 4 * i.1.length = 2 * (2 * familyCount i) := by
  unfold familyCount; omega

/-- **The check is sound**: an instance that passes it is well formed with the layout. -/
theorem wellFormed_of_wellFormedB {ρ₁ ρ₂ : List ℕ} (h : wellFormedB layout i ρ₁ ρ₂ = true) :
    WellFormed layout i := by
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have ha := adjB_iff.mp h2
  have hb := adjB_iff.mp h3
  have hb' := hb
  rw [four_mul_familyCount] at hb' h7
  exact ⟨h1, ha, hb, (genB_iff ha).mp h4, (genB_iff hb').mp h5, hasLayout_of_layB ha h6,
    hasLayout_of_layB hb' h7⟩

/-- **The check is complete**: an instance that is well formed with the layout passes it for some
ranks, at most `2 n` for the singular and at most `4 n` for the duplicated genome, where `n` is the
number of families. -/
theorem exists_wellFormedB (h : WellFormed layout i) : ∃ ρ₁ ρ₂ : List ℕ,
    (ρ₁.length = 2 * i.1.length ∧ ∀ x ∈ ρ₁, x ≤ 2 * i.1.length) ∧
    (ρ₂.length = 4 * i.1.length ∧ ∀ x ∈ ρ₂, x ≤ 4 * i.1.length) ∧
    wellFormedB layout i ρ₁ ρ₂ = true := by
  obtain ⟨h1, ha, hb, h4, h5, h6, h7⟩ := h
  have hb' : IsAdjacencyList (2 * (2 * familyCount i)) i.2.2 := by
    rw [← four_mul_familyCount]; exact hb
  obtain ⟨ρ₁, hl1, hr1, hB1⟩ := exists_layB ha h6
  obtain ⟨ρ₂, hl2, hr2, hB2⟩ := exists_layB hb' h7
  rw [← four_mul_familyCount] at hl2 hr2 hB2
  refine ⟨ρ₁, ρ₂, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, ?_⟩
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true]
  exact ⟨h1, adjB_iff.mpr ha, adjB_iff.mpr hb, (genB_iff ha).mpr h4, (genB_iff hb').mpr h5, hB1,
    hB2⟩

/-- **Certified costs are attained.** If an instance is well formed and `costB r i b S L` holds,
then some resolution costs at most `b` at cutoff `.finite r`. -/
theorem cost_of_costB (hi : WellFormed layout i) {b : ℕ} {S : List (ℕ × ℕ)} {L : List ℕ}
    (h : costB r i b S L = true) : ∃ choose, resolutionCost (.finite r) i choose ≤ (b : ℤ) := by
  classical
  have ha := hi.2.1
  have hb' : IsAdjacencyList (2 * (2 * familyCount i)) i.2.2 := by
    rw [← four_mul_familyCount]; exact hi.2.2.1
  let choose : Resolution (familyCount i) := Sym2.lift
    ⟨fun u v => decide ((min u.val v.val, max u.val v.val) ∈ S), fun u v => by
      simp only [min_comm, max_comm]⟩
  have hS (u v : Fin (2 * familyCount i)) (he : (u.val, v.val) ∈ i.2.1) :
      choose s(u, v) = decide ((u.val, v.val) ∈ S) := by
    have := (ha.2 _ he).1
    simp only at this
    simp only [choose, Sym2.lift_mk, min_eq_left this.le, max_eq_right this.le]
  have hres := edgeGraph_resList ha choose hS
  have hv1 := validPairs_resList ha S
  have hv2 := validPairs_of_adjacencyList hb'
  simp only [costB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [closedB_iff hv1] at h1
  rw [closedB_iff hv2] at h2
  rw [four_mul_familyCount, labScore_eq hv1 hv2] at h3
  have hle := sum_classValue_le (r := r) (A := edgeGraph _ (resList i.2.1 S))
    (B := edgeGraph _ i.2.2) (c := fun v => L.getD v.val 0) (by
      rw [hres]; exact isGenome_resolved hi.2.2.2.1 choose) (fun u v h => by
      rcases h with h | h
      · exact h1 u v h
      · exact h2 u v h) (Finset.range (2 * (2 * familyCount i)))
  refine ⟨choose, ?_⟩
  unfold resolutionCost singular duplicated
  rw [← hres]
  omega

/-- **Attained costs have certificates.** If an instance is well formed and some resolution costs at
most `b` at cutoff `.finite r`, then `costB r i b S L` holds for a sublist `S` of the singular
adjacency list and a list `L` of `4 n` labels that are at most `4 n`, where `n` is the number of
families. -/
theorem exists_costB (hi : WellFormed layout i) {b : ℕ}
    (h : ∃ choose, resolutionCost (.finite r) i choose ≤ (b : ℤ)) :
    ∃ S L : _, List.Sublist S i.2.1 ∧ (L.length = 4 * i.1.length ∧ ∀ x ∈ L, x ≤ 4 * i.1.length) ∧
      costB r i b S L = true := by
  classical
  obtain ⟨choose, hc⟩ := h
  have ha := hi.2.1
  have hb' : IsAdjacencyList (2 * (2 * familyCount i)) i.2.2 := by
    rw [← four_mul_familyCount]; exact hi.2.2.1
  let S := i.2.1.filter fun e => if h : e.1 < 2 * familyCount i ∧ e.2 < 2 * familyCount i then
    choose s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else false
  have hS (u v : Fin (2 * familyCount i)) (he : (u.val, v.val) ∈ i.2.1) :
      choose s(u, v) = decide ((u.val, v.val) ∈ S) := by
    simp only [S, List.mem_filter, he, true_and, u.isLt, v.isLt, and_self, dite_true, Fin.eta,
      Bool.decide_eq_true]
  have hres := edgeGraph_resList ha choose hS
  have hv1 := validPairs_resList ha S
  have hv2 := validPairs_of_adjacencyList hb'
  obtain ⟨c, hlt, hcl, hsum⟩ := exists_label (r := r) (A := edgeGraph _ (resList i.2.1 S))
    (B := edgeGraph _ i.2.2)
  have hget (v : Fin (2 * (2 * familyCount i))) : (List.ofFn c).getD v.val 0 = c v := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  refine ⟨S, List.ofFn c, List.filter_sublist, ⟨by rw [List.length_ofFn, four_mul_familyCount],
    ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    rw [four_mul_familyCount]; exact (hlt u).le
  · simp only [costB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [closedB_iff hv1, closedB_iff hv2, four_mul_familyCount, labScore_eq hv1 hv2]
    refine ⟨fun u v h => by rw [hget, hget]; exact hcl u v (.inl h),
      fun u v h => by rw [hget, hget]; exact hcl u v (.inr h), ?_⟩
    rw [show (fun v : Fin (2 * (2 * familyCount i)) => (List.ofFn c).getD v.val 0) = c from
      funext hget]
    unfold resolutionCost singular duplicated at hc
    rw [← hres] at hc
    omega

end Correct

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
