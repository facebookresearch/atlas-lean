/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismDefs

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# CLIQUE reduces to induced subgraph isomorphism

`cliqueDec_polyManyOneRed_inducedSubgraphIsomorphism` uses the complete graph of the
requested size as the pattern and converts the original graph to an edge list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

section Helpers

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

/- The triangular counter supplies one true adjacency bit per unordered vertex pair. -/
open Turing TM2Program TM2Embedding in
private def patternBitsProg : CliquePrepare.Lab → TM2.Stmt CliquePrepare.Γ CliquePrepare.Lab Bool
  | .good => xfer .threshold [⟨.matrix, true⟩] .good .bad
  | label =>
    mapS (⟨id, Function.injective_id, fun _ => Equiv.refl _⟩ :
      SEmb CliquePrepare.Γ CliquePrepare.Γ) id (CliquePrepare.prog label)

private def patternBits (x : Bits) : Bits := List.replicate (pairs x.length).length true

open Turing TM2Program TM2Embedding in
private theorem polyPatternBits : IsPolyTime patternBits := by
  let c : Host.Comp := {
    K := CliquePrepare.K
    Γ := CliquePrepare.Γ
    finΓ := fun j => by cases j <;> infer_instance
    L := CliquePrepare.Lab
    prog := patternBitsProg
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  apply Host.isPolyTime_reduction (c := c) (cX := .work) (cO := .matrix)
    (gX := fun _ => EmitSS.U) (start := .triangle true) (done := .bad) (Equiv.refl Bool)
    patternBits (2 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  let n := x.length
  let S := Function.update (fun j : CliquePrepare.K => ([] : List (CliquePrepare.Γ j)))
    .work (x.map fun _ => EmitSS.U)
  obtain ⟨v, T, hr, _, htri, hframe⟩ := CliquePrepare.triangle true n 0 false S
    (by simp [S, n, cnt]) (by rfl) (by rfl)
  let emb : SEmb CliquePrepare.Γ CliquePrepare.Γ :=
    ⟨id, Function.injective_id, fun _ => Equiv.refl _⟩
  have hprog : Embeds emb id CliquePrepare.prog patternBitsProg := by
    intro label
    cases label <;> first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨U, hu, hagree, _⟩ := runLe_embed id hprog (hr.le (le_refl _))
    (S' := S) (by intro j; exact (List.map_id _).symm)
  have hU (j : CliquePrepare.K) : U j = T j := (hagree j).trans (List.map_id _)
  change T .threshold = cnt EmitSS.U (0 + EmitSS.tri n) at htri
  have hcnt : U .threshold = cnt EmitSS.U (EmitSS.tri n) :=
    (hU _).trans (by simpa only [Nat.zero_add] using htri)
  have hnil : U .matrix = [] := by rw [hU, hframe _ (by decide) (by decide)]; rfl
  have hemit := xfer_run (M := patternBitsProg) (self := .good) (next := .bad)
    (ps := [⟨CliquePrepare.K.matrix, true⟩]) rfl (single_nodupKeys _) (by decide)
    EmitSS.U (EmitSS.tri n) v U hcnt
  refine ⟨_, _, (hu.trans (hemit.le (le_refl _))).mono ?_, ?_⟩
  · change (n + 1) ^ 2 + (EmitSS.tri n + 1) ≤ (2 * (Polynomial.X + 1) ^ 2).eval n
    have hbound : EmitSS.tri n ≤ (n + 1) ^ 2 - 1 := by
      rw [← EmitSS.length_pairs_eq_tri, length_pairs]
      have hmul := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hdiv := Nat.div_le_self (n * (n - 1)) 2
      simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    simpa using (show (n + 1) ^ 2 + (EmitSS.tri n + 1) ≤ 2 * (n + 1) ^ 2 by
      have : 0 < (n + 1) ^ 2 := by positivity
      omega)
  · change addU [⟨CliquePrepare.K.matrix, true⟩] (EmitSS.tri n)
      (Function.update U .threshold []) .matrix = _
    rw [addU_single_self, Function.update_of_ne (by decide), hnil, List.append_nil,
      ← EmitSS.length_pairs_eq_tri]
    change patternBits x = List.map id (patternBits x)
    exact (List.map_id _).symm

private def unaryPrefix : Bits → Bits :=
  scan (fun (active b : Bool) => (active && b, if active && b then [true] else []))
    (fun _ => []) true

private theorem unaryPrefix_header (k : ℕ) (r : Bits) :
    unaryPrefix (List.replicate k true ++ false :: r) = List.replicate k true := by
  have stop (s : Bits) :
      scan (fun (active b : Bool) => (active && b, if active && b then [true] else []))
        (fun _ => []) false s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [scan] using ih
  induction k with
  | zero => simpa [unaryPrefix, scan] using stop r
  | succ k ih =>
    change true :: unaryPrefix (List.replicate k true ++ false :: r) = _
    rw [ih]
    rfl

private def completeInput (x : Bits) : Bits :=
  let u := unaryPrefix x
  [false] ++ u ++ [false] ++ patternBits u

private theorem polyCompleteInput : IsPolyTime completeInput := by
  have h : IsPolyTime unaryPrefix := polyScan _ _ _
  exact polyAppend (polyAppend (polyAppend (polyConst [false]) h) (polyConst [false]))
    (h.comp polyPatternBits)

private theorem completeInput_encodeKG (k n : ℕ) (bits : Bits) :
    completeInput (encodeKG k n bits) = encodeKG 0 k (List.replicate (pairs k).length true) := by
  simp [completeInput, encodeKG, unaryPrefix_header, patternBits, List.append_assoc]

private theorem edgesOfBits_complete (k : ℕ) :
    edgesOfBits k (List.replicate (pairs k).length true) = pairs k := by
  unfold edgesOfBits
  generalize pairs k = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simpa [markedEdges, List.replicate_succ] using congrArg (e :: ·) ih

/- Keep the three common fields of the host encoding and replace its last field. -/
private def withPattern (host pattern : Bits) : Bits :=
  delimit (firstFrame host) ++
    (delimit (firstFrame (afterFrame host)) ++
      (delimit (firstFrame (afterFrame (afterFrame host))) ++ firstFrame (afterFrame pattern)))

private def reduce (x : Bits) : Bits :=
  let host := cliqueToDensest x
  if host.isEmpty then [] else withPattern host (cliqueToDensest (completeInput x))

private theorem polyReduce : IsPolyTime reduce := by
  have hh := CliqueReduction.isPolyTime_cliqueToDensest
  have hp := polyCompleteInput.comp hh
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (hh.comp polyIsEmpty) (polyConst [])
    (polyPack (hh.comp hF)
      (polyPack ((hh.comp hA).comp hF)
        (polyPack (((hh.comp hA).comp hA).comp hF) ((hp.comp hA).comp hF))))

private theorem reduce_encodeKG (k n : ℕ) (bits : Bits)
    (h : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) = bitEncode (n, edgesOfBits n bits, k, pairs k) := by
  have hp : cliqueToDensest (completeInput (encodeKG k n bits)) =
      bitEncode (k, pairs k, (0 : ℕ), (0 : ℕ)) := by
    rw [completeInput_encodeKG, cliqueToDensest, decodeKG_encodeKG]
    simp [edgesOfBits_complete]
  unfold reduce
  rw [cliqueToDensest, decodeKG_encodeKG]
  simp only [h, ite_true]
  rw [hp]
  change (if (delimit (bitEncode n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
      (delimit (bitEncode k) ++ bitEncode (k.choose 2)))).isEmpty then [] else
    withPattern (delimit (bitEncode n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
      (delimit (bitEncode k) ++ bitEncode (k.choose 2))))
      (delimit (bitEncode k) ++ (delimit (bitEncode (pairs k)) ++
        (delimit (bitEncode (0 : ℕ)) ++ bitEncode (0 : ℕ))))) = _
  have nonempty (p r : Bits) : (delimit p ++ r).isEmpty = false := by
    cases p <;> rfl
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte, withPattern,
    firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem edges_sublist (n : ℕ) (bits : Bits) : (edgesOfBits n bits).Sublist (pairs n) := by
  unfold edgesOfBits
  generalize pairs n = es
  induction es generalizing bits with
  | nil => simp [markedEdges]
  | cons e es ih =>
    cases bits with
    | nil => simp [markedEdges]
    | cons b bits =>
      cases b
      · simpa [markedEdges] using (ih bits).cons e
      · simpa [markedEdges] using (ih bits).cons_cons e

private theorem wellFormed_of_sublist {n : ℕ} {es : List (ℕ × ℕ)} (h : es.Sublist (pairs n)) :
    es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) := by
  refine ⟨(pairs_nodup n).sublist h, fun ⟨i, j⟩ he => ?_⟩
  obtain ⟨hij, hj⟩ := mem_pairs.mp (h.subset he)
  exact ⟨hij.trans hj, hj, hij.ne, fun hr => hij.not_gt (mem_pairs.mp (h.subset hr)).1⟩

private theorem mem_edges {n i j : ℕ} {bits : Bits} (h : bits.length = (pairs n).length)
    (hij : i < j) (hj : j < n) :
    (i, j) ∈ edgesOfBits n bits ↔ adjBits n bits i j = true := by
  let zs := (pairs n).zip bits
  have keys : zs.map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have lookup (b : Bool) (hb : ((i, j), b) ∈ zs) : adjBits n bits i j = b := by
    rw [adjBits, min_eq_left hij.le, max_eq_right hij.le]
    change (zs.lookup (i, j)).getD false = b
    rw [KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) hb]
    rfl
  change (i, j) ∈ markedEdges (pairs n) bits ↔ _
  simp only [markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, b⟩, he, hb⟩
    cases b with
    | false => cases hb
    | true =>
      change some e = some (i, j) at hb
      obtain rfl := Option.some.inj hb
      exact lookup true he
  · intro ha
    have hm : (i, j) ∈ zs.map Prod.fst := by rw [keys]; exact mem_pairs.mpr ⟨hij, hj⟩
    obtain ⟨⟨e, b⟩, he, rfl : e = (i, j)⟩ := List.mem_map.mp hm
    have : b = true := (lookup b he).symm.trans ha
    subst b
    exact ⟨((i, j), true), he, rfl⟩

private theorem host_adj {n : ℕ} {bits : Bits} (h : bits.length = (pairs n).length)
    (a b : Fin n) :
    (edgeGraph n (edgesOfBits n bits)).Adj a b ↔ (toGraph n bits).Adj a b := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ edgesOfBits n bits ∨
    (b.val, a.val) ∈ edgesOfBits n bits)) ↔ (a ≠ b ∧ adjBits n bits a.val b.val = true)
  refine and_congr_right fun hab => ?_
  rcases lt_or_gt_of_ne (fun he => hab (Fin.ext he)) with hlt | hgt
  · rw [mem_edges h hlt b.isLt, or_iff_left]
    exact fun he => hlt.not_gt (mem_pairs.mp ((edges_sublist n bits).subset he)).1
  · rw [adjBits_comm, mem_edges h hgt a.isLt, or_iff_right]
    exact fun he => hgt.not_gt (mem_pairs.mp ((edges_sublist n bits).subset he)).1

private theorem pattern_adj {k : ℕ} (a b : Fin k) :
    (edgeGraph k (pairs k)).Adj a b ↔ a ≠ b := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ pairs k ∨ (b.val, a.val) ∈ pairs k)) ↔ a ≠ b
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hab | hba
  · exact Or.inl (mem_pairs.mpr ⟨hab, b.isLt⟩)
  · exact Or.inr (mem_pairs.mpr ⟨hba, a.isLt⟩)

private theorem feasible_iff {n k : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length) :
    InducedSubgraphIsomorphismFeasible (n, edgesOfBits n bits, k, pairs k) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨Finset.univ.image f, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb' hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact (host_adj hb _ _).mp ((h i j).mp ((pattern_adj i j).mpr (ne_of_apply_ne f hab)))
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨s, hs⟩
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs.card_eq)).symm
    let f : Fin k → Fin n := fun i => (e i).val
    have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    refine ⟨f, hf, fun a b => ?_⟩
    change (edgeGraph k (pairs k)).Adj a b ↔
      (edgeGraph n (edgesOfBits n bits)).Adj (f a) (f b)
    rw [pattern_adj, host_adj hb]
    exact ⟨fun hab => hs.isClique (e a).property (e b).property (hf.ne hab),
      fun hab => ne_of_apply_ne f hab.ne⟩

private theorem reduce_correct (x : Bits) :
    cliqueDec x = inducedSubgraphIsomorphismDec (reduce x) := by
  have hfalse : inducedSubgraphIsomorphismDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    simpa [cliqueDec, reduce, cliqueToDensest, hx, hfalse] using
      (kgDec_of_decodeKG_eq_none (P := fun _ k G => ∃ s, G.IsNClique k s) hx)
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases h : bits.length = (pairs n).length
    · rw [reduce_encodeKG k n bits h]
      have hw : WellFormed (n, edgesOfBits n bits, k, pairs k) := by
        rcases wellFormed_of_sublist (edges_sublist n bits) with ⟨h₁, h₂⟩
        exact ⟨h₁, h₂, wellFormed_of_sublist (List.Sublist.refl (pairs k))⟩
      simpa [h, inducedSubgraphIsomorphismDec, hw] using (feasible_iff (k := k) h).symm
    · simp [reduce, cliqueToDensest, h, hfalse]

end Helpers

/-- **CLIQUE reduces to INDUCED SUBGRAPH ISOMORPHISM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), INDUCED SUBGRAPH ISOMORPHISM. -/
public theorem cliqueDec_polyManyOneRed_inducedSubgraphIsomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec inducedSubgraphIsomorphismDec
    := by
  exact ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism
