/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumSnpRemovalDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to MINIMUM SNP REMOVAL

This module proves
`MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval.satDec_polyManyOneRed_minimumSnpRemoval`:
SAT has a polynomial-time many-one reduction to MINIMUM SNP REMOVAL.

The reduction first applies the library's polynomial-time reductions from SAT to exact-size
VERTEX-COVER (`Cslib.Complexity.Karp.isToVc ∘ flipKG ∘ reduceClique`), whose output is either the
fixed no-instance `noKG` (`100`) or an encoding `encodeKG k n bits` with `k ≤ n` and
`bits.length = (pairs n).length`. On `noKG` it outputs a fixed infeasible instance on three
columns with `K = 0` whose fragment conflict graph is a triangle. On `encodeKG k n bits` with
`k ≤ n`, it builds the following `m = n` column, bound `K = k` instance (this reduction from
VERTEX-COVER is derived here):

* Row `0` has `0` in every column (`List.replicate n 0`).
* Row `1` has `1` in every column (`List.replicate n 1`).
* For each pair `(i, j)` in `pairs n` whose pair bit in `bits` is `true` (an edge of
  `toGraph n bits` with `i < j < n`), one row has `1` at column `i`, `0` at column `j`, and `2`
  (hole) everywhere else.

If `C ⊆ Fin n` is a vertex cover of size `k`, removing the columns `C` leaves every row with
either no `1` entry (row `0`, and every edge row with `i ∈ C`) or no `0` entry (row `1`, and
every edge row with `i ∉ C`, hence `j ∈ C`), yielding a 2-coloring of the fragment conflict graph.
Conversely, if `k = n` then `Finset.univ` is a vertex cover of size `k`; if `k < n` and removing
at most `k` columns `C` makes the conflict graph bipartite, some column `f ∉ C` survives, so
rows `0` and `1` still conflict at `f`, and any uncovered edge `(i, j)` would form a triangle
with rows `0` and `1`; thus `C` is a vertex cover of size at most `k ≤ n` and extends to one of
size `k`.

Polynomial time: the components are built with `StreamScan.polyScan`, `IsPolyTime.iterate`,
`polyAppend`, `polyDelimit`, `polyIte`, and two short `Bool`-stack `TM2` machines (bit reversal
and quadratic unary padding) proved via `Host.isPolyTime_reduction`, `moveB_run` and `splitB_run`.

Lancia, Bafna, Istrail, Lippert, and Schwartz state Theorem 8 (p. 193) without proof, as following
from Lemma 7 (p. 190) and the NP-hardness of MAXCUT on 3-regular graphs; the construction above
reduces from VERTEX-COVER instead and is derived here.

## References

* [G. Lancia, V. Bafna, S. Istrail, R. Lippert, and R. Schwartz, *SNPs Problems, Complexity, and
  Algorithms* (Section 1.3, pp. 184-185; Lemma 7, p. 190; Theorem 8, p. 193)][lancia2001snps]
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval
  (ConflictAt fragmentConflictGraph)
open Cslib.Complexity.Karp (pairs adjBits toGraph encodeKG noKG reduceClique flipKG isToVc
  vertexCoverDec)
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyHead polyTail polyIte)
open Cslib.Complexity.PolynomialEncoding (splitB splitB_run)
open Cslib.Complexity.DenseSAT.Converter
  (delimit_eq bitEncode_cons bitEncode_eq_flatMap length_bitEncode_list)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Turing Function MetaMathlibExt.TM2Program

/-! ### Part 1: Combinatorial reduction from VERTEX-COVER to MINIMUM SNP REMOVAL -/

/-- The row encoding an edge `(i, j)` (`i < j < n`): `1` at column `i`, `0` at column `j`,
and holes (`2`) elsewhere. -/
private def edgeRow (n i j : ℕ) : List ℕ :=
  List.replicate i 2 ++ 1 :: List.replicate (j - i - 1) 2 ++ 0 :: List.replicate (n - 1 - j) 2

private theorem edgeRow_length {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (edgeRow n i j).length = n := by
  simp [edgeRow]
  omega

private theorem edgeRow_le_two (n i j : ℕ) : ∀ x ∈ edgeRow n i j, x ≤ 2 := by
  intro x hx
  simp only [edgeRow, List.mem_append, List.mem_cons, List.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | rfl | ⟨_, rfl⟩) | rfl | ⟨_, rfl⟩ <;> omega

private theorem edgeRow_getD {n i j : ℕ} (hij : i < j) (t : ℕ) :
    (edgeRow n i j).getD t 2 = if t = i then 1 else if t = j then 0 else 2 := by
  unfold edgeRow
  by_cases h1 : t < i
  · rw [List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]
    simp [show t ≠ i by omega, show t ≠ j by omega]
  · by_cases h2 : t = i
    · subst h2
      rw [List.getD_append _ _ _ _ (by simp),
        List.getD_append_right _ _ _ _ (by simp)]
      simp
    · by_cases h3 : t < j
      · rw [List.getD_append _ _ _ _ (by simp; omega),
          List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
        obtain ⟨d, hd⟩ : ∃ d, t - i = d + 1 := ⟨t - i - 1, by omega⟩
        rw [hd, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_getD_replicate_default_eq]
        simp [h2, show t ≠ j by omega]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_cons]
        by_cases h4 : t = j
        · rw [h4]
          have hsub : j - (i + (j - i - 1 + 1)) = 0 := by omega
          rw [hsub]
          simp [h4 ▸ h2]
        · obtain ⟨d, hd⟩ : ∃ d, t - (i + (j - i - 1 + 1)) = d + 1 :=
            ⟨t - (i + (j - i - 1 + 1)) - 1, by omega⟩
          rw [hd, List.getD_cons_succ, List.getD_eq_getElem?_getD,
            List.getElem?_getD_replicate_default_eq]
          simp [h2, h4]

/-- One row per edge `(i, j)` of `toGraph n bits` (in `pairs n` order). -/
private def edgeRows (n : ℕ) (bits : List Bool) : List (List ℕ) :=
  ((pairs n).zip bits).filterMap fun pb =>
    if pb.2 then some (edgeRow n pb.1.1 pb.1.2) else none

private theorem mem_edgeRows_spec {n : ℕ} {bits : List Bool}
    (hbs : bits.length = (pairs n).length) {r : List ℕ} (hr : r ∈ edgeRows n bits) :
    ∃ i j, i < j ∧ j < n ∧ adjBits n bits i j = true ∧ r = edgeRow n i j := by
  simp only [edgeRows, List.mem_filterMap] at hr
  obtain ⟨pb, hmem, hsome⟩ := hr
  split_ifs at hsome with hb
  · cases hsome
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
    have hidxp : idx < (pairs n).length := by
      simp only [List.length_zip, hbs, min_self] at hidx
      exact hidx
    have hpb1 : pb.1 = (pairs n)[idx] := by
      have := congrArg Prod.fst hget
      simpa [List.getElem_zip] using this.symm
    have hpb2 : pb.2 = bits[idx]'(by omega) := by
      have := congrArg Prod.snd hget
      simpa [List.getElem_zip] using this.symm
    have hp : pb.1 ∈ pairs n := hpb1 ▸ List.getElem_mem hidxp
    obtain ⟨hij, hj⟩ := Cslib.Complexity.Karp.mem_pairs.1 hp
    refine ⟨pb.1.1, pb.1.2, hij, hj, ?_, rfl⟩
    rw [Cslib.Complexity.Karp.adjBits_eq_getElem hbs hij hj]
    have hidxOf : (pairs n).idxOf (pb.1.1, pb.1.2) = idx := by
      rw [show (pb.1.1, pb.1.2) = (pairs n)[idx] from hpb1]
      exact (Cslib.Complexity.Karp.pairs_nodup n).idxOf_getElem idx hidxp
    simp [hidxOf, ← hpb2, hb]

private theorem edgeRow_mem_edgeRows {n : ℕ} {bits : List Bool}
    (hbs : bits.length = (pairs n).length) {i j : ℕ} (hij : i < j) (hj : j < n)
    (hadj : adjBits n bits i j = true) :
    edgeRow n i j ∈ edgeRows n bits := by
  have hp : (i, j) ∈ pairs n := Cslib.Complexity.Karp.mem_pairs.2 ⟨hij, hj⟩
  let idx := (pairs n).idxOf (i, j)
  have hidx : idx < (pairs n).length := List.idxOf_lt_length_of_mem hp
  have hbit : bits[idx]'(by omega) = true := by
    rw [← Cslib.Complexity.Karp.adjBits_eq_getElem hbs hij hj]
    exact hadj
  have hmem : ((i, j), true) ∈ (pairs n).zip bits := by
    refine List.mem_iff_getElem.2 ⟨idx, by simp [hbs, hidx], ?_⟩
    simp [List.getElem_zip, idx, List.getElem_idxOf, hbit]
  simp only [edgeRows, List.mem_filterMap]
  exact ⟨((i, j), true), hmem, by simp⟩

/-- All rows of the constructed MINIMUM SNP REMOVAL instance. -/
private def msrRows (n : ℕ) (bits : List Bool) : List (List ℕ) :=
  List.replicate n 0 :: List.replicate n 1 :: edgeRows n bits

/-- The MINIMUM SNP REMOVAL instance built from `(k, n, bits)`. -/
private def msrInst (k n : ℕ) (bits : List Bool) : MinimumErrorCorrectionInstance :=
  (n, msrRows n bits, k)

/-- Fixed no-instance of MINIMUM SNP REMOVAL: a triangle of three rows on three columns, `K = 0`. -/
private def noMsr : MinimumErrorCorrectionInstance :=
  (3, [[0, 2, 0], [1, 0, 2], [2, 1, 1]], 0)

private theorem msrInst_wellFormed {k n : ℕ} {bits : List Bool}
    (hbs : bits.length = (pairs n).length) : WellFormed (msrInst k n bits) := by
  intro r hr
  simp only [msrInst, msrRows, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · exact ⟨List.length_replicate, fun x hx => by simp [List.mem_replicate.1 hx]⟩
  · exact ⟨List.length_replicate, fun x hx => by simp [List.mem_replicate.1 hx]⟩
  · obtain ⟨i, j, hij, hj, -, rfl⟩ := mem_edgeRows_spec hbs hr
    exact ⟨edgeRow_length hij hj, edgeRow_le_two n i j⟩

private theorem getD_removeCol {n : ℕ} (X : List ℕ) (C : Finset (Fin n)) (hX : X.length = n)
    (c : Fin n) :
    (X.mapIdx fun k x => if k ∈ C.map Fin.valEmbedding then 2 else x).getD c.1 2 =
      if c ∈ C then 2 else X.getD c.1 2 := by
  have hc : c.1 < X.length := hX.symm ▸ c.isLt
  have hm : (c.1 ∈ C.map Fin.valEmbedding) ↔ c ∈ C := by
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    exact ⟨fun ⟨a, ha, h⟩ => (Fin.ext h) ▸ ha, fun hc => ⟨c, hc, rfl⟩⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_mapIdx,
    List.getD_eq_getElem _ _ hc]
  by_cases h : c ∈ C <;> simp [h, hm]

private theorem msrInst_feasible_iff {k n : ℕ} {bits : List Bool}
    (hkn : k ≤ n) (hbs : bits.length = (pairs n).length) :
    MinimumSnpRemovalFeasible (msrInst k n bits) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  rw [MinimumSnpRemovalFeasible]
  dsimp only [msrInst]
  constructor
  · rintro ⟨C, hCk, ⟨col⟩⟩
    by_cases hlt : k < n
    · have hCne : C ≠ Finset.univ := by
        intro h
        have := h ▸ hCk
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      have hex : ∃ f : Fin n, f ∉ C := by
        by_contra h
        push Not at h
        exact hCne (Finset.eq_univ_iff_forall.2 h)
      obtain ⟨f, hfC⟩ := hex
      let M := removeColumns (n, msrRows n bits, k) C
      have hlen : M.2.1.length = (msrRows n bits).length := by
        simp [M, removeColumns]
      have hlen2 : 2 ≤ M.2.1.length := by simp [hlen, msrRows]
      let r0 : Fin M.2.1.length := ⟨0, by omega⟩
      let r1 : Fin M.2.1.length := ⟨1, by omega⟩
      have h01 : (fragmentConflictGraph M).Adj r0 r1 := by
        refine ⟨by simp [r0, r1], Or.inl ⟨f, Or.inl ⟨?_, ?_⟩⟩⟩
        · change ((List.replicate n 0).mapIdx _).getD f.1 2 = 0
          rw [getD_removeCol _ C List.length_replicate f]
          simp [hfC, f.isLt]
        · change ((List.replicate n 1).mapIdx _).getD f.1 2 = 1
          rw [getD_removeCol _ C List.length_replicate f]
          simp [hfC, f.isLt]
      have hcol01 : col r0 ≠ col r1 := col.valid h01
      have hcov : (toGraph n bits).IsVertexCover (C : Set (Fin n)) := by
        intro u v huv
        have hstep : ∀ (a b : Fin n), a.1 < b.1 → (toGraph n bits).Adj a b → a ∈ C ∨ b ∈ C := by
          intro a b hab hadj
          by_contra hnot
          push Not at hnot
          obtain ⟨haC, hbC⟩ := hnot
          have hmem : edgeRow n a.1 b.1 ∈ edgeRows n bits :=
            edgeRow_mem_edgeRows hbs hab b.isLt hadj.2
          have hmemM : edgeRow n a.1 b.1 ∈ msrRows n bits :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmemM
          let re : Fin M.2.1.length := ⟨idx, hlen.symm ▸ hidx⟩
          have hre_get : ∀ c : Fin n, (M.2.1.get re).getD c.1 2 =
              if c ∈ C then 2 else (edgeRow n a.1 b.1).getD c.1 2 := by
            intro c
            have hrow : M.2.1.get re = (edgeRow n a.1 b.1).mapIdx fun col x =>
                if col ∈ C.map Fin.valEmbedding then 2 else x := by
              simp only [M, removeColumns, re, List.get_eq_getElem, List.getElem_map, hget]
            rw [hrow, getD_removeCol _ C (edgeRow_length hab b.isLt) c]
          have h0e : (fragmentConflictGraph M).Adj r0 re := by
            have hca : ConflictAt (M.2.1.get r0) (M.2.1.get re) a.1 := by
              refine Or.inl ⟨?_, ?_⟩
              · change ((List.replicate n 0).mapIdx _).getD a.1 2 = 0
                rw [getD_removeCol _ C List.length_replicate a]
                simp [haC, a.isLt]
              · rw [hre_get a, ite_eq_right haC, edgeRow_getD hab]
                simp
            refine ⟨?_, Or.inl ⟨a, hca⟩⟩
            intro heq
            rw [heq] at hca
            rcases hca with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
          have he1 : (fragmentConflictGraph M).Adj re r1 := by
            have hca : ConflictAt (M.2.1.get re) (M.2.1.get r1) b.1 := by
              refine Or.inl ⟨?_, ?_⟩
              · rw [hre_get b, ite_eq_right hbC, edgeRow_getD hab]
                simp [Nat.ne_of_gt hab]
              · change ((List.replicate n 1).mapIdx _).getD b.1 2 = 1
                rw [getD_removeCol _ C List.length_replicate b]
                simp [hbC, b.isLt]
            refine ⟨?_, Or.inl ⟨b, hca⟩⟩
            intro heq
            rw [heq] at hca
            rcases hca with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
          have h1 := col.valid h0e
          have h2 := col.valid he1
          have c0 := (col r0).isLt
          have c1 := (col r1).isLt
          have ce := (col re).isLt
          have hne01 : (col r0).1 ≠ (col r1).1 := fun h => hcol01 (Fin.ext h)
          have hne0e : (col r0).1 ≠ (col re).1 := fun h => h1 (Fin.ext h)
          have hnee1 : (col re).1 ≠ (col r1).1 := fun h => h2 (Fin.ext h)
          omega
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt' | hgt'
        · exact hstep u v hlt' huv
        · exact (hstep v u hgt' huv.symm).symm
      obtain ⟨s, hCs, hscard⟩ := Finset.exists_superset_card_eq (s := C) (n := k) hCk
        (by simpa using hkn)
      refine ⟨s, hscard, fun u v huv => ?_⟩
      rcases hcov huv with hu | hv
      · exact Or.inl (hCs hu)
      · exact Or.inr (hCs hv)
    · have hk : k = n := by omega
      exact ⟨Finset.univ, by simp [hk], fun u _ _ => Or.inl (Finset.mem_univ u)⟩
  · rintro ⟨s, hscard, hcov⟩
    refine ⟨s, hscard.le, ?_⟩
    let M := removeColumns (n, msrRows n bits, k) s
    have hno01 : ∀ r : Fin M.2.1.length,
        (∀ c : Fin n, (M.2.1.get r).getD c.1 2 ≠ 1) ∨
        (∀ c : Fin n, (M.2.1.get r).getD c.1 2 ≠ 0) := by
      intro r
      let X := (msrRows n bits).get ⟨r.1, by simpa [M, removeColumns] using r.isLt⟩
      have hrmem : X ∈ msrRows n bits := List.get_mem _ _
      have hMr : M.2.1.get r = X.mapIdx fun col x =>
          if col ∈ s.map Fin.valEmbedding then 2 else x := by
        rw [List.get_eq_getElem]
        simp only [M, removeColumns, X, List.get_eq_getElem, List.getElem_map]
      simp only [msrRows, List.mem_cons] at hrmem
      rcases hrmem with hX | hX | hX
      · left
        intro c
        rw [hMr, hX, getD_removeCol _ s List.length_replicate c]
        split_ifs <;> simp [c.isLt]
      · right
        intro c
        rw [hMr, hX, getD_removeCol _ s List.length_replicate c]
        split_ifs <;> simp [c.isLt]
      · obtain ⟨i, j, hij, hj, hadj, hXeq⟩ := mem_edgeRows_spec hbs hX
        have hedge : (toGraph n bits).Adj ⟨i, by omega⟩ ⟨j, hj⟩ :=
          ⟨fun h => Nat.ne_of_lt hij (congrArg Fin.val h), hadj⟩
        rcases hcov hedge with hi | hj'
        · left
          intro c
          rw [hMr, hXeq, getD_removeCol _ s (edgeRow_length hij hj) c]
          split_ifs with hc
          · omega
          · rw [edgeRow_getD hij]
            have hne : c.1 ≠ i := fun h => hc ((Fin.ext h : c = ⟨i, by omega⟩) ▸ hi)
            split_ifs <;> omega
        · right
          intro c
          rw [hMr, hXeq, getD_removeCol _ s (edgeRow_length hij hj) c]
          split_ifs with hc
          · omega
          · rw [edgeRow_getD hij]
            have hne : c.1 ≠ j := fun h => hc ((Fin.ext h : c = ⟨j, hj⟩) ▸ hj')
            split_ifs <;> omega
    refine ⟨SimpleGraph.Coloring.mk
      (fun r => if ∀ c : Fin n, (M.2.1.get r).getD c.1 2 ≠ 1 then 0 else 1) ?_⟩
    intro a b hab heq
    rcases hab.2 with ⟨c, hca⟩ | ⟨c, hca⟩
    · rcases hno01 a with ha0 | ha1 <;> rcases hno01 b with hb0 | hb1
      · rcases hca with ⟨_, hB⟩ | ⟨hA, _⟩
        · exact hb0 c hB
        · exact ha0 c hA
      · have : (if ∀ c : Fin n, (M.2.1.get a).getD c.1 2 ≠ 1 then (0 : Fin 2) else 1) = 0 :=
          ite_eq_left ha0
        rw [this] at heq
        split_ifs at heq with hb'
        · rcases hca with ⟨_, hB⟩ | ⟨hA, _⟩
          · exact hb' c hB
          · exact ha0 c hA
        · exact absurd heq (by decide)
      · have : (if ∀ c : Fin n, (M.2.1.get b).getD c.1 2 ≠ 1 then (0 : Fin 2) else 1) = 0 :=
          ite_eq_left hb0
        rw [this] at heq
        split_ifs at heq with ha'
        · rcases hca with ⟨_, hB⟩ | ⟨hA, _⟩
          · exact hb0 c hB
          · exact ha' c hA
        · exact absurd heq (by decide)
      · rcases hca with ⟨hA, _⟩ | ⟨_, hB⟩
        · exact ha1 c hA
        · exact hb1 c hB
    · rcases hno01 a with ha0 | ha1 <;> rcases hno01 b with hb0 | hb1
      · rcases hca with ⟨_, hA⟩ | ⟨hB, _⟩
        · exact ha0 c hA
        · exact hb0 c hB
      · have : (if ∀ c : Fin n, (M.2.1.get a).getD c.1 2 ≠ 1 then (0 : Fin 2) else 1) = 0 :=
          ite_eq_left ha0
        rw [this] at heq
        split_ifs at heq with hb'
        · rcases hca with ⟨_, hA⟩ | ⟨hB, _⟩
          · exact ha0 c hA
          · exact hb' c hB
        · exact absurd heq (by decide)
      · have : (if ∀ c : Fin n, (M.2.1.get b).getD c.1 2 ≠ 1 then (0 : Fin 2) else 1) = 0 :=
          ite_eq_left hb0
        rw [this] at heq
        split_ifs at heq with ha'
        · rcases hca with ⟨_, hA⟩ | ⟨hB, _⟩
          · exact ha' c hA
          · exact hb0 c hB
        · exact absurd heq (by decide)
      · rcases hca with ⟨hB, _⟩ | ⟨_, hA⟩
        · exact hb1 c hB
        · exact ha1 c hA

private theorem noMsr_not_feasible : ¬ MinimumSnpRemovalFeasible noMsr := by
  rintro ⟨C, hC, ⟨col⟩⟩
  have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hC)
  subst hCe
  have h01 : (fragmentConflictGraph (removeColumns noMsr ∅)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨0, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have h12 : (fragmentConflictGraph (removeColumns noMsr ∅)).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨1, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have h02 : (fragmentConflictGraph (removeColumns noMsr ∅)).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨2, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have c01 : (col ⟨0, by decide⟩).1 ≠ (col ⟨1, by decide⟩).1 :=
    fun h => col.valid h01 (Fin.ext h)
  have c12 : (col ⟨1, by decide⟩).1 ≠ (col ⟨2, by decide⟩).1 :=
    fun h => col.valid h12 (Fin.ext h)
  have c02 : (col ⟨0, by decide⟩).1 ≠ (col ⟨2, by decide⟩).1 :=
    fun h => col.valid h02 (Fin.ext h)
  have h0 := (col ⟨0, by decide⟩).isLt
  have h1 := (col ⟨1, by decide⟩).isLt
  have h2 := (col ⟨2, by decide⟩).isLt
  omega

/-! ### Part 2: Bit-reversal and quadratic unary-padding machines -/

private theorem isPolyTime_rev : IsPolyTime (List.reverse : List Bool → List Bool) := by
  let prog : Bool → TM2.Stmt (fun _ : Fin 2 => Bool) Bool Bool
    | false => moveB 0 1 some id false true
    | true => .halt
  let comp : Cslib.Complexity.Host.Comp := {
    K := Fin 2, Γ := fun _ => Bool, L := Bool, prog := prog,
    ks := [0, 1], ks_nodup := by decide, mem_ks := by decide }
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 1)
    (gX := id) (start := false) (done := true) (Equiv.refl Bool) List.reverse
    (Polynomial.X + 1) rfl fun x => ?_
  obtain ⟨v, S, hr, _, ho, _⟩ := moveB_run (M := prog) (a := (0 : Fin 2)) (b := 1)
    (d := some) (g := id) (self := false) (next := true) rfl (by decide) x x [] false
    (update (fun _ => []) 0 (x.map id)) (by simp) (by simp [IsBitBlock]) rfl
  refine ⟨v, S, hr.le (by simp), ?_⟩
  simpa [comp] using ho

private inductive PadLab | copy | pushX | sep | loop | inner1 | inner2 | done
  deriving DecidableEq

private instance instFintypePadLab : Fintype PadLab where
  elems := ⟨↑[PadLab.copy, .pushX, .sep, .loop, .inner1, .inner2, .done], by decide⟩
  complete x := by cases x <;> decide

private def padProg : PadLab → TM2.Stmt (fun _ : Fin 4 => Bool) PadLab Bool
  | .copy => splitB 0 1 2 some id id .copy .pushX
  | .pushX => splitB 2 0 3 some id id .pushX .sep
  | .sep => .push 3 (fun _ => false) (.goto fun _ => .loop)
  | .loop => .pop 1 (fun _ o => o.isSome)
      (.branch id (.goto fun _ => .inner1) (.goto fun _ => .done))
  | .inner1 => splitB 0 2 3 some id (fun _ => true) .inner1 .inner2
  | .inner2 => moveB 2 0 some id .inner2 .loop
  | .done => .halt

private def quadPad (x : List Bool) : List Bool :=
  List.replicate (x.length * x.length) true ++ false :: x

private theorem pad_loop_run (x : List Bool) :
    ∀ (c out : List Bool) (v : Bool) (S : Fin 4 → List Bool),
      S 0 = x → S 1 = c → S 2 = [] → S 3 = out →
      ∃ v' S', Run padProg (c.length * (2 * x.length + 3) + 1) ⟨some .loop, v, S⟩
        ⟨some .done, v', S'⟩ ∧ S' 3 = List.replicate (c.length * x.length) true ++ out := by
  intro c
  induction c with
  | nil =>
    intro out v S _ h1 _ h3
    refine ⟨false, S, ?_, by simpa using h3⟩
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    apply Run.single
    have hu : update S 1 [] = S := by rw [← h1, update_eq_self]
    simp [padProg, TM2.stepAux, h1, hu]
  | cons b cs ih =>
    intro out v S h0 h1 h2 h3
    let T0 := update S 1 cs
    have r0 : Run padProg 1 ⟨some .loop, v, S⟩ ⟨some .inner1, true, T0⟩ := by
      apply Run.single
      simp [padProg, TM2.stepAux, h1, T0]
    obtain ⟨S1, r1, h10, h12, h13, h1k⟩ := splitB_run (M := padProg)
      (a := (0 : Fin 4)) (b := 2) (c := 3) (d := some) (gb := id) (gc := fun _ => true)
      (self := .inner1) (next := .inner2) rfl (by decide) (by decide) (by decide)
      id (fun _ => rfl) x [] true T0 rfl (by simp [T0, h0])
    have h12' : S1 2 = x.reverse := by simpa [T0, h2] using h12
    have h13' : S1 3 = List.replicate x.length true ++ out := by
      have hm : (x.map fun _ => true).reverse = List.replicate x.length true := by
        rw [List.map_const', List.reverse_replicate]
      simpa [T0, h3, hm] using h13
    have h11 : S1 1 = cs := by
      rw [h1k 1 (by decide) (by decide) (by decide)]
      simp [T0]
    obtain ⟨v2, S2, r2, h22, h20, h2k⟩ := moveB_run (M := padProg)
      (a := (2 : Fin 4)) (b := 0) (d := some) (g := id) (self := .inner2) (next := .loop)
      rfl (by decide) x.reverse x.reverse [] false S1 (by simpa using h12')
      (by simp [IsBitBlock]) rfl
    have h20' : S2 0 = x := by simpa [h10] using h20
    have h21 : S2 1 = cs := (h2k 1 (by decide) (by decide)).trans h11
    have h23 : S2 3 = List.replicate x.length true ++ out :=
      (h2k 3 (by decide) (by decide)).trans h13'
    obtain ⟨v', S', r3, h3'⟩ := ih (List.replicate x.length true ++ out) v2 S2 h20' h21 h22 h23
    refine ⟨v', S', ((r0.trans r1).trans (r2.trans r3)).of_eq ?_, ?_⟩
    · simp only [List.length_cons, List.length_reverse]
      ring
    · rw [h3', ← List.append_assoc, ← List.replicate_add]
      congr 2
      simp [Nat.succ_mul, Nat.add_comm]

private theorem isPolyTime_quadPad : IsPolyTime quadPad := by
  let comp : Cslib.Complexity.Host.Comp := {
    K := Fin 4, Γ := fun _ => Bool, L := PadLab, prog := padProg,
    ks := [0, 1, 2, 3], ks_nodup := by decide, mem_ks := by decide }
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 3)
    (gX := id) (start := .copy) (done := .done) (Equiv.refl Bool) quadPad
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 4)
    rfl fun x => ?_
  let S0 : Fin 4 → List Bool := update (fun _ => []) 0 (x.map id)
  obtain ⟨S1, r1, h10, h11, h12, h1k⟩ := splitB_run (M := padProg)
    (a := (0 : Fin 4)) (b := 1) (c := 2) (d := some) (gb := id) (gc := id)
    (self := .copy) (next := .pushX) rfl (by decide) (by decide) (by decide)
    id (fun _ => rfl) x [] false S0 rfl (by simp [S0])
  have h11' : S1 1 = x.reverse := by simpa [S0] using h11
  have h12' : S1 2 = x.reverse := by simpa [S0] using h12
  have h13 : S1 3 = [] := (h1k 3 (by decide) (by decide) (by decide)).trans (by simp [S0])
  obtain ⟨S2, r2, h22, h20, h23, h2k⟩ := splitB_run (M := padProg)
    (a := (2 : Fin 4)) (b := 0) (c := 3) (d := some) (gb := id) (gc := id)
    (self := .pushX) (next := .sep) rfl (by decide) (by decide) (by decide)
    id (fun _ => rfl) x.reverse [] false S1 rfl (by simpa using h12')
  have h20' : S2 0 = x := by simpa [h10] using h20
  have h23' : S2 3 = x := by simpa [h13] using h23
  have h21 : S2 1 = x.reverse := (h2k 1 (by decide) (by decide) (by decide)).trans h11'
  let S3 := update S2 3 (false :: S2 3)
  have r3 : Run padProg 1 ⟨some .sep, false, S2⟩ ⟨some .loop, false, S3⟩ := by
    apply Run.single
    simp [padProg, TM2.stepAux, S3]
  obtain ⟨v', S', r4, h4'⟩ := pad_loop_run x x.reverse (false :: x) false S3
    (by simp [S3, h20']) (by simp [S3, h21]) (by simp [S3, h22]) (by simp [S3, h23'])
  refine ⟨v', S', ((r1.trans r2).trans (r3.trans r4)).le ?_, ?_⟩
  · simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring_nf
    omega
  · simpa [comp, quadPad] using h4'

/-! ### Part 3: Unary-to-binary conversion via iterated finite-state scan -/

private inductive IncQ | start | drop | carry | copy
  deriving DecidableEq

private instance instFintypeIncQ : Fintype IncQ where
  elems := ⟨↑[IncQ.start, .drop, .carry, .copy], by decide⟩
  complete x := by cases x <;> decide

private def incStep : IncQ → Bool → IncQ × List Bool
  | .start, true => (.drop, [])
  | .start, false => (.copy, [false])
  | .drop, true => (.drop, [true])
  | .drop, false => (.carry, [false])
  | .carry, true => (.carry, [false])
  | .carry, false => (.copy, [true])
  | .copy, b => (.copy, [b])

private def incFin : IncQ → List Bool
  | .carry => [true]
  | _ => []

private def incScan : List Bool → List Bool := scan incStep incFin .start

private theorem incScan_copy (l : List Bool) : scan incStep incFin .copy l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem incScan_carry (l : List Bool) :
    scan incStep incFin .carry l = Cslib.Complexity.ClosestBinarySucc.incBits l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [scan, incStep, Cslib.Complexity.ClosestBinarySucc.incBits, incScan_copy]
    · simp [scan, incStep, Cslib.Complexity.ClosestBinarySucc.incBits, ih]

private theorem incScan_drop (r : ℕ) (p : List Bool) :
    scan incStep incFin .drop (List.replicate r true ++ false :: p) =
      List.replicate r true ++ false :: Cslib.Complexity.ClosestBinarySucc.incBits p := by
  induction r with
  | zero => simp [scan, incStep, incScan_carry]
  | succ r ih => simp [List.replicate_succ, scan, incStep, ih]

private theorem incScan_succ (r m : ℕ) :
    incScan (List.replicate (r + 1) true ++ false :: Computability.encodeNat m) =
      List.replicate r true ++ false :: Computability.encodeNat (m + 1) := by
  simp only [incScan, List.replicate_succ, List.cons_append, scan, incStep, List.nil_append,
    incScan_drop, Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]

private theorem incScan_zero (p : List Bool) : incScan (false :: p) = false :: p := by
  simp [incScan, scan, incStep, incScan_copy]

private theorem incScan_iterate (t r m : ℕ) :
    incScan^[t] (List.replicate r true ++ false :: Computability.encodeNat m) =
      List.replicate (r - t) true ++ false :: Computability.encodeNat (m + min t r) := by
  induction t generalizing r m with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, incScan_zero, Nat.zero_sub, Nat.min_zero,
        Nat.add_zero]
      simpa using ih 0 m
    | succ r =>
      rw [incScan_succ, ih]
      have hsub : r - t = r + 1 - (t + 1) := by omega
      have hmin : m + 1 + min t r = m + min (t + 1) (r + 1) := by
        by_cases htr : t ≤ r
        · rw [Nat.min_eq_left htr, Nat.min_eq_left (by omega : t + 1 ≤ r + 1)]
          omega
        · rw [Nat.min_eq_right (by omega : r ≤ t), Nat.min_eq_right (by omega : r + 1 ≤ t + 1)]
          omega
      rw [hsub, hmin]

private def incPot : IncQ → ℕ
  | .start => 0
  | .drop => 1
  | .carry => 1
  | .copy => 0

private theorem incScan_length_aux (q : IncQ) (l : List Bool) :
    (scan incStep incFin q l).length ≤ l.length + incPot q := by
  induction l generalizing q with
  | nil => cases q <;> decide
  | cons b l ih =>
    have h1 := ih (incStep q b).1
    have h2 : (incStep q b).2.length + incPot (incStep q b).1 ≤ incPot q + 1 := by
      cases q <;> cases b <;> decide
    simp only [scan, List.length_append, List.length_cons]
    omega

private theorem incScan_length_le (l : List Bool) : (incScan l).length ≤ l.length :=
  incScan_length_aux .start l

private def unaryToBin (u : List Bool) : List Bool :=
  (incScan^[(bitEncode (u ++ [false])).length + 1] (u ++ [false])).tail

private theorem isPolyTime_unaryToBin : IsPolyTime unaryToBin := by
  have hinit : IsPolyTime fun u : List Bool => u ++ [false] :=
    polyAppend (polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () |> fun h => by
      have hid : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = id := by
        funext x; induction x with | nil => rfl | cons b x ih => simp [scan, ih]
      rwa [hid] at h) (polyConst [false])
  have hstep : IsPolyTime incScan := polyScan incStep incFin .start
  have hiter : IsPolyTime fun s : List Bool => incScan^[(bitEncode s).length + 1] s :=
    hstep.iterate 0 fun s => by
      rw [length_bitEncode_list, length_bitEncode_list]
      have := incScan_length_le s
      omega
  exact (hinit.comp hiter).comp polyTail

private theorem unaryToBin_replicate (m : ℕ) :
    unaryToBin (List.replicate m true) = Computability.encodeNat m := by
  unfold unaryToBin
  have h0 : List.replicate m true ++ [false] =
      List.replicate m true ++ false :: Computability.encodeNat 0 := by
    simp [MetaMathlibExt.TM2Recursive.encodeNat_zero]
  rw [h0, incScan_iterate]
  have hlen : m ≤ (bitEncode (List.replicate m true ++ false :: Computability.encodeNat 0)).length +
      1 := by
    rw [length_bitEncode_list]
    simp
    omega
  rw [Nat.sub_eq_zero_of_le hlen, Nat.min_eq_right hlen, Nat.zero_add]
  rfl

/-! ### Part 4: Moving the trailing two state bits to the front -/

private inductive S2Q
  | r0 | r1 (a : Bool) | b0 (a b : Bool) | b1 (a b c : Bool) | b2 (a b c d : Bool)
  deriving DecidableEq, Fintype

private def s2Step : S2Q → Bool → S2Q × List Bool
  | .r0, a => (.r1 a, [])
  | .r1 a, b => (.b0 a b, [])
  | .b0 a b, c => (.b1 a b c, [])
  | .b1 a b c, d => (.b2 a b c d, [])
  | .b2 a b c d, e => (.b2 a b d e, [c])

private def s2Fin : S2Q → List Bool
  | .b2 a b _ _ => [a, b]
  | _ => []

private def shift2Scan : List Bool → List Bool := scan s2Step s2Fin .r0

private def s2Pot : S2Q → ℕ
  | .r0 => 0
  | .r1 _ => 0
  | .b0 _ _ => 0
  | .b1 _ _ _ => 1
  | .b2 _ _ _ _ => 2

private theorem shift2_length_aux (q : S2Q) (l : List Bool) :
    (scan s2Step s2Fin q l).length ≤ l.length + s2Pot q := by
  induction l generalizing q with
  | nil => cases q <;> simp [scan, s2Fin, s2Pot]
  | cons x l ih =>
    have h1 := ih (s2Step q x).1
    have h2 : (s2Step q x).2.length + s2Pot (s2Step q x).1 ≤ s2Pot q + 1 := by
      cases q <;> simp [s2Step, s2Pot]
    simp only [scan, List.length_append, List.length_cons]
    omega

private theorem shift2_b2 (a b c d p0 p1 : Bool) (xs : List Bool) :
    scan s2Step s2Fin (.b2 a b c d) (xs ++ [p0, p1]) = c :: d :: (xs ++ [a, b]) := by
  induction xs generalizing c d with
  | nil => rfl
  | cons x xs ih => simp [scan, s2Step, ih]

private def moveEnd2ToFront (l : List Bool) : List Bool := (shift2Scan l.reverse).reverse

private theorem isPolyTime_moveEnd2ToFront : IsPolyTime moveEnd2ToFront :=
  (isPolyTime_rev.comp (polyScan s2Step s2Fin .r0)).comp isPolyTime_rev

private theorem moveEnd2ToFront_length_le (l : List Bool) :
    (moveEnd2ToFront l).length ≤ l.length := by
  simpa [moveEnd2ToFront, shift2Scan, s2Pot] using shift2_length_aux .r0 l.reverse

private theorem moveEnd2ToFront_eq (p1 p0 q1 q0 : Bool) (body : List Bool) :
    moveEnd2ToFront ([p1, p0] ++ body ++ [q1, q0]) = [q1, q0] ++ body := by
  unfold moveEnd2ToFront shift2Scan
  have hrev : ([p1, p0] ++ body ++ [q1, q0]).reverse =
      q0 :: q1 :: (body.reverse ++ [p0, p1]) := by
    simp [List.append_assoc]
  rw [hrev]
  simp only [scan, s2Step, List.nil_append]
  have hbody : scan s2Step s2Fin (.b0 q0 q1) (body.reverse ++ [p0, p1]) =
      body.reverse ++ [q0, q1] := by
    rcases body.reverse with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · rfl
    · rfl
    · simp [scan, s2Step, shift2_b2]
  rw [hbody]
  simp

/-! ### Part 5: Iterated finite-state emitter for the edge rows -/

private def w0 : List Bool := [true, false]
private def w1 : List Bool := [true, true, true, true, true, false]
private def w2 : List Bool := [true, true, true, false, true, true, true, true, true, false]

private theorem delimit_bitEncode_entry :
    (delimit (Computability.encodeNat 0)).flatMap (fun c => [true, c]) = w0 ∧
    (delimit (Computability.encodeNat 1)).flatMap (fun c => [true, c]) = w1 ∧
    (delimit (Computability.encodeNat 2)).flatMap (fun c => [true, c]) = w2 := by
  decide

private theorem delimit_bitEncode_replicate_zero (n : ℕ) :
    delimit (bitEncode (List.replicate n (0 : ℕ))) = (List.replicate n w0).flatten ++ [false] := by
  rw [delimit_eq, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_replicate]
  simp only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, delimit_bitEncode_entry.1]

private theorem delimit_bitEncode_replicate_one (n : ℕ) :
    delimit (bitEncode (List.replicate n (1 : ℕ))) = (List.replicate n w1).flatten ++ [false] := by
  rw [delimit_eq, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_replicate]
  simp only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, delimit_bitEncode_entry.2.1]

private theorem delimit_bitEncode_edgeRow (n i j : ℕ) :
    delimit (bitEncode (edgeRow n i j)) =
      (List.replicate i w2).flatten ++ w1 ++
        (List.replicate (j - i - 1) w2).flatten ++ w0 ++
        (List.replicate (n - 1 - j) w2).flatten ++ [false] := by
  rw [delimit_eq, bitEncode_eq_flatMap, List.flatMap_assoc, edgeRow]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_replicate,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, delimit_bitEncode_entry.1,
    delimit_bitEncode_entry.2.1, delimit_bitEncode_entry.2.2, List.append_assoc]

private def phaseBits : Fin 4 → List Bool
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]
  | 3 => [true, true]

private def ofPhase : Bool → Bool → Fin 4
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private def appBits : Fin 5 → List Bool
  | 0 => []
  | 1 => w2
  | 2 => w1
  | 3 => w0
  | 4 => [false]

private def slot (a b : ℕ) : List Bool :=
  List.replicate a true ++ false :: List.replicate b true ++ [false]

private structure ESt where
  bits : List Bool
  phase : Fin 4
  mRem : ℕ
  mDone : ℕ
  rRem : ℕ
  rDone : ℕ
  lRem : ℕ
  lDone : ℕ
  out : List Bool

private def encESt (pad : ℕ) (s : ESt) : List Bool :=
  phaseBits s.phase ++ List.replicate pad true ++ false :: delimit s.bits ++
    slot s.mRem s.mDone ++ slot s.rRem s.rDone ++ slot s.lRem s.lDone ++ s.out

private inductive EMode | adv0 | adv3 | decL | decM | decR
  deriving DecidableEq

private instance instFintypeEMode : Fintype EMode where
  elems := ⟨↑[EMode.adv0, .adv3, .decL, .decM, .decR], by decide⟩
  complete x := by cases x <;> decide

private inductive BQ
  | p0 | p1 (b : Bool) | padS (p : Fin 4) | bit0 (p : Fin 4) | bit1 (p : Fin 4)
  | bitsM (m : EMode) | bitsP (m : EMode)
  | skip (k : Fin 5) (p : Fin 3) | decMove (p : Fin 3)
  | a0_m0 | a0_m1 | a0_m2 | a0_r1 | a0_z1 | a0_r0 | a0_rz1 | a0_rz2 | a0_l1
  | a3_s0 | a3_m0 | a3_m1 | a3_r0s | a3_r1 | a3_l0s | a3_l1
  | a3_z1 | a3_r0 | a3_rz1 | a3_l0s2 | a3_l1_inc
  | cp (nextP : Fin 4) (app : Fin 5)
  deriving DecidableEq, Fintype

private def slotsStart : EMode → BQ
  | .adv0 => .a0_m0
  | .adv3 => .a3_s0
  | .decL => .skip 4 0
  | .decM => .skip 0 1
  | .decR => .skip 2 2

private def zeroNextP : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3

private def zeroApp : Fin 3 → Fin 5
  | 0 => 2
  | 1 => 3
  | 2 => 4

private def bstep : BQ → Bool → BQ × List Bool
  | .p0, b => (.p1 b, [b])
  | .p1 b1, b2 => (.padS (ofPhase b1 b2), [b2])
  | .padS p, true => (.padS p, [true])
  | .padS p, false => (.bit0 p, [false])
  | .bit0 p, false => (.cp p 0, [false])
  | .bit0 p, true => (.bit1 p, [])
  | .bit1 p, b =>
    if p = 0 ∧ b = false then (.bitsM .adv0, [])
    else if p = 3 then (.bitsM .adv3, [])
    else
      let m : EMode := if p = 0 then .decL else if p = 1 then .decM else .decR
      (.bitsM m, [true, b])
  | .bitsM m, true => (.bitsP m, [true])
  | .bitsM m, false => (slotsStart m, [false])
  | .bitsP m, b => (.bitsM m, [b])
  | .skip k p, b =>
    match k with
    | ⟨0, _⟩ =>
      if b then (.decMove p, [])
      else (.cp (zeroNextP p) (zeroApp p), [false])
    | ⟨k' + 1, hk⟩ =>
      if b then (.skip ⟨k' + 1, hk⟩ p, [true])
      else (.skip ⟨k', by omega⟩ p, [false])
  | .decMove p, true => (.decMove p, [true])
  | .decMove p, false => (.cp p.castSucc 1, [false, true])
  | .a0_m0, true => (.a0_m1, [])
  | .a0_m0, false => (.a0_z1, [])
  | .a0_m1, true => (.a0_m1, [true])
  | .a0_m1, false => (.a0_m2, [false])
  | .a0_m2, b => (.a0_r1, [b])
  | .a0_r1, true => (.a0_r1, [true])
  | .a0_r1, false => (.cp 0 0, [true, false])
  | .a0_z1, _ => (.a0_r0, [])
  | .a0_r0, true => (.a0_rz1, [])
  | .a0_r0, false => (.cp 0 0, [false, false, false])
  | .a0_rz1, true => (.a0_rz1, [true])
  | .a0_rz1, false => (.a0_rz2, [false])
  | .a0_rz2, _ => (.a0_l1, [false, false, false])
  | .a0_l1, true => (.a0_l1, [true])
  | .a0_l1, false => (.cp 0 0, [true, false])
  | .a3_s0, _ => (.a3_m0, [])
  | .a3_m0, true => (.a3_m1, [])
  | .a3_m0, false => (.a3_z1, [])
  | .a3_m1, true => (.a3_m1, [true])
  | .a3_m1, false => (.a3_r0s, [false, false])
  | .a3_r0s, _ => (.a3_r1, [])
  | .a3_r1, true => (.a3_r1, [true])
  | .a3_r1, false => (.a3_l0s, [true, false, false])
  | .a3_l0s, _ => (.a3_l1, [])
  | .a3_l1, true => (.a3_l1, [true])
  | .a3_l1, false => (.cp 0 0, [false, false])
  | .a3_z1, _ => (.a3_r0, [])
  | .a3_r0, true => (.a3_rz1, [])
  | .a3_r0, false => (.a3_l0s, [false, false, false, false])
  | .a3_rz1, true => (.a3_rz1, [true])
  | .a3_rz1, false => (.a3_l0s2, [false, false, false, false])
  | .a3_l0s2, _ => (.a3_l1_inc, [])
  | .a3_l1_inc, true => (.a3_l1_inc, [true])
  | .a3_l1_inc, false => (.cp 0 0, [true, false, false])
  | .cp nextP app, b => (.cp nextP app, [b])

private def bfin : BQ → List Bool
  | .cp nextP app => appBits app ++ phaseBits nextP
  | _ => []

private def bodyScan : List Bool → List Bool := scan bstep bfin .p0

private def edgeStep (l : List Bool) : List Bool := moveEnd2ToFront (bodyScan l)

private def bpot : BQ → ℕ
  | .p0 | .p1 _ | .padS _ | .bit0 _ | .skip _ _ | .cp _ _ => 12
  | .bit1 _ | .decMove _ => 13
  | .bitsM .adv0 | .bitsP .adv0 | .bitsM .adv3 | .bitsP .adv3 => 14
  | .bitsM _ | .bitsP _ => 12
  | .a0_m0 | .a3_s0 | .a3_l0s => 14
  | .a0_m1 | .a0_m2 | .a0_r1 | .a0_z1 | .a0_l1
  | .a3_m0 | .a3_r0s | .a3_l1 | .a3_l0s2 => 15
  | .a0_r0 | .a3_m1 | .a3_r1 | .a3_z1 | .a3_l1_inc => 16
  | .a0_rz1 | .a0_rz2 | .a3_r0 => 17
  | .a3_rz1 => 18

private theorem bpot_fin : ∀ q : BQ, (bfin q).length ≤ bpot q := by
  decide

private theorem bpot_step :
    ∀ q : BQ, ∀ b : Bool, (bstep q b).2.length + bpot (bstep q b).1 ≤ bpot q + 1 := by
  decide

private theorem bodyScan_length_aux (q : BQ) (l : List Bool) :
    (scan bstep bfin q l).length ≤ l.length + bpot q := by
  induction l generalizing q with
  | nil => simpa [scan] using bpot_fin q
  | cons b l ih =>
    have h1 := ih (bstep q b).1
    have h2 := bpot_step q b
    simp only [scan, List.length_append, List.length_cons]
    omega

private theorem edgeStep_length_le (l : List Bool) : (edgeStep l).length ≤ l.length + 12 :=
  (moveEnd2ToFront_length_le _).trans (bodyScan_length_aux .p0 l)

private theorem isPolyTime_edgeStep : IsPolyTime edgeStep :=
  (polyScan bstep bfin .p0).comp isPolyTime_moveEnd2ToFront

/-! Step-by-step action of `bodyScan` and `edgeStep` on `encESt`. -/

private theorem scan_cp (nextP : Fin 4) (app : Fin 5) (l : List Bool) :
    scan bstep bfin (.cp nextP app) l = l ++ appBits app ++ phaseBits nextP := by
  induction l with
  | nil => simp [scan, bfin]
  | cons b l ih => simp [scan, bstep, ih, List.append_assoc]

private theorem scan_pad (p : Fin 4) (pad : ℕ) (r : List Bool) :
    scan bstep bfin (.padS p) (List.replicate pad true ++ false :: r) =
      List.replicate pad true ++ false :: scan bstep bfin (.bit0 p) r := by
  induction pad with
  | zero => rfl
  | succ pad ih => simp [List.replicate_succ, scan, bstep, ih]

private theorem scan_phase_pad (p : Fin 4) (pad : ℕ) (r : List Bool) :
    bodyScan (phaseBits p ++ List.replicate pad true ++ false :: r) =
      phaseBits p ++ List.replicate pad true ++ false :: scan bstep bfin (.bit0 p) r := by
  fin_cases p <;> simp [bodyScan, phaseBits, scan, bstep, ofPhase, scan_pad]

private theorem scan_bitsM (m : EMode) (bs r : List Bool) :
    scan bstep bfin (.bitsM m) (delimit bs ++ r) =
      delimit bs ++ scan bstep bfin (slotsStart m) r := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [delimit, scan, bstep, ih]

private theorem scan_rep_true {q : BQ} (hq : bstep q true = (q, [true])) (k : ℕ) (r : List Bool) :
    scan bstep bfin q (List.replicate k true ++ r) =
      List.replicate k true ++ scan bstep bfin q r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, scan, hq, ih]

private theorem scan_skip_slot (k : ℕ) (hk : k + 2 < 5) (p : Fin 3) (a b : ℕ) (r : List Bool) :
    scan bstep bfin (.skip ⟨k + 2, hk⟩ p) (slot a b ++ r) =
      slot a b ++ scan bstep bfin (.skip ⟨k, by omega⟩ p) r := by
  unfold slot
  simp only [List.append_assoc, List.cons_append]
  rw [scan_rep_true (by simp [bstep]) a]
  simp only [scan, bstep, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
  rw [scan_rep_true (by simp [bstep]) b]
  simp only [scan, bstep, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.nil_append]

private theorem scan_skip2 (p : Fin 3) (a b : ℕ) (r : List Bool) :
    scan bstep bfin (.skip 2 p) (slot a b ++ r) = slot a b ++ scan bstep bfin (.skip 0 p) r :=
  scan_skip_slot 0 (by decide) p a b r

private theorem scan_skip4 (p : Fin 3) (a b : ℕ) (r : List Bool) :
    scan bstep bfin (.skip 4 p) (slot a b ++ r) = slot a b ++ scan bstep bfin (.skip 2 p) r :=
  scan_skip_slot 2 (by decide) p a b r

private theorem scan_dec_pos (p : Fin 3) (a b : ℕ) (r : List Bool) :
    scan bstep bfin (.skip 0 p) (slot (a + 1) b ++ r) =
      slot a (b + 1) ++ r ++ w2 ++ phaseBits p.castSucc := by
  unfold slot
  simp only [List.replicate_succ, List.cons_append, List.append_assoc, scan, bstep, ↓reduceIte,
    List.nil_append]
  rw [scan_rep_true (by rfl) a]
  simp only [scan, bstep, scan_cp, appBits, List.append_assoc, List.cons_append, List.nil_append]

private theorem scan_dec_zero (p : Fin 3) (b : ℕ) (r : List Bool) :
    scan bstep bfin (.skip 0 p) (slot 0 b ++ r) =
      slot 0 b ++ r ++ appBits (zeroApp p) ++ phaseBits (zeroNextP p) := by
  unfold slot
  simp only [List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc, scan, bstep,
    Bool.false_eq_true, ↓reduceIte, scan_cp]

private def advTriple : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | m + 1, r, l => (m, r + 1, l)
  | 0, r + 1, l => (r, 0, l + 1)
  | 0, 0, l => (0, 0, l)

private theorem scan_adv0 (m r l : ℕ) (out : List Bool) :
    scan bstep bfin .a0_m0 (slot m 0 ++ slot r 0 ++ slot l 0 ++ out) =
      let t := advTriple m r l
      slot t.1 0 ++ slot t.2.1 0 ++ slot t.2.2 0 ++ out ++ phaseBits 0 := by
  have hrep (k : ℕ) (t : List Bool) :
      List.replicate k true ++ true :: t = true :: List.replicate k true ++ t := by
    rw [← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
  cases m with
  | succ m =>
    unfold slot advTriple
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
      List.append_assoc, scan, bstep]
    rw [scan_rep_true (by rfl) m]
    simp only [scan, bstep, List.singleton_append]
    rw [scan_rep_true (by rfl) r]
    simp only [scan, bstep, scan_cp, appBits, List.nil_append, List.append_assoc, List.cons_append]
    simpa [List.append_assoc] using congrArg
      (fun x => List.replicate m true ++ false :: false :: x) (hrep r _)
  | zero =>
    cases r with
    | succ r =>
      unfold slot advTriple
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.append_assoc, scan, bstep]
      rw [scan_rep_true (by rfl) r]
      simp only [scan, bstep, List.cons_append]
      rw [scan_rep_true (by rfl) l]
      simp only [scan, bstep, scan_cp, appBits, List.nil_append, List.append_assoc,
        List.cons_append]
      simpa [List.append_assoc] using congrArg
        (fun x => List.replicate r true ++ false :: false :: false :: false :: x)
        (hrep l _)
    | zero =>
      unfold slot advTriple
      simp [scan, bstep, scan_cp, appBits, List.append_assoc]

private theorem scan_adv3 (m r l : ℕ) (out : List Bool) :
    scan bstep bfin .a3_s0 (slot 0 m ++ slot 0 r ++ slot 0 l ++ out) =
      let t := advTriple m r l
      slot t.1 0 ++ slot t.2.1 0 ++ slot t.2.2 0 ++ out ++ phaseBits 0 := by
  have hrep (k : ℕ) (t : List Bool) :
      List.replicate k true ++ true :: t = true :: List.replicate k true ++ t := by
    rw [← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
  cases m with
  | succ m =>
    unfold slot advTriple
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
      List.append_assoc, scan, bstep]
    rw [scan_rep_true (by rfl) m]
    simp only [scan, bstep, List.cons_append]
    rw [scan_rep_true (by rfl) r]
    simp only [scan, bstep, List.cons_append]
    rw [scan_rep_true (by rfl) l]
    simp only [scan, bstep, scan_cp, appBits, List.nil_append, List.append_assoc, List.cons_append]
    simpa [List.append_assoc] using congrArg
      (fun x => List.replicate m true ++ false :: false :: x) (hrep r _)
  | zero =>
    cases r with
    | succ r =>
      unfold slot advTriple
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.append_assoc, scan, bstep]
      rw [scan_rep_true (by rfl) r]
      simp only [scan, bstep, List.cons_append]
      rw [scan_rep_true (by rfl) l]
      simp only [scan, bstep, scan_cp, appBits, List.nil_append, List.append_assoc,
        List.cons_append]
      simpa [List.append_assoc] using congrArg
        (fun x => List.replicate r true ++ false :: false :: false :: false :: x)
        (hrep l _)
    | zero =>
      unfold slot advTriple
      simp only [List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc,
        scan, bstep]
      rw [scan_rep_true (by rfl) l]
      simp [scan, bstep, scan_cp, appBits]

private theorem finish_edgeStep (p q : Fin 4) (body : List Bool) :
    moveEnd2ToFront (phaseBits p ++ body ++ phaseBits q) = phaseBits q ++ body := by
  fin_cases p <;> fin_cases q <;> exact moveEnd2ToFront_eq _ _ _ _ body

private theorem edgeStep_nil (pad : ℕ) (s : ESt) (h : s.bits = []) :
    edgeStep (encESt pad s) = encESt pad s := by
  unfold edgeStep encESt
  rw [h]
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits s.phase), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, scan_cp, appBits, List.nil_append,
    List.append_nil]
  rw [show phaseBits s.phase ++ List.replicate pad true ++
      false :: false :: (slot s.mRem s.mDone ++ (slot s.rRem s.rDone ++
        (slot s.lRem s.lDone ++ s.out)) ++ phaseBits s.phase) =
      phaseBits s.phase ++ (List.replicate pad true ++ false :: false ::
        (slot s.mRem s.mDone ++ (slot s.rRem s.rDone ++ (slot s.lRem s.lDone ++ s.out)))) ++
      phaseBits s.phase by simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_false (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨false :: rest, 0, m, 0, r, 0, l, 0, out⟩) =
      let t := advTriple m r l
      encESt pad ⟨rest, 0, t.1, 0, t.2.1, 0, t.2.2, 0, out⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 0), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, and_self, ↓reduceIte, List.nil_append]
  rw [scan_bitsM, slotsStart]
  have hslot : slot m 0 ++ (slot r 0 ++ (slot l 0 ++ out)) =
      slot m 0 ++ slot r 0 ++ slot l 0 ++ out := by simp [List.append_assoc]
  rw [hslot, scan_adv0]
  dsimp only
  rw [show phaseBits 0 ++ List.replicate pad true ++ false :: (delimit rest ++
        (slot (advTriple m r l).1 0 ++ slot (advTriple m r l).2.1 0 ++
          slot (advTriple m r l).2.2 0 ++ out ++ phaseBits 0)) =
      phaseBits 0 ++ (List.replicate pad true ++ false :: (delimit rest ++
        (slot (advTriple m r l).1 0 ++ slot (advTriple m r l).2.1 0 ++
          slot (advTriple m r l).2.2 0 ++ out))) ++ phaseBits 0 by simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decL_step (pad m r a b : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 0, m, 0, r, 0, a + 1, b, out⟩) =
      encESt pad ⟨true :: rest, 0, m, 0, r, 0, a, b + 1, out ++ w2⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 0), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Bool.true_eq_false, and_false, ↓reduceIte,
    Fin.reduceEq, List.nil_append]
  rw [scan_bitsM, slotsStart]
  rw [scan_skip4, scan_skip2, scan_dec_pos]
  rw [show phaseBits 0 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++ (slot m 0 ++ (slot r 0 ++
        (slot a (b + 1) ++ out ++ w2 ++ phaseBits (0 : Fin 3).castSucc))))) =
      phaseBits 0 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++ (slot m 0 ++ (slot r 0 ++
          (slot a (b + 1) ++ out ++ w2)))))) ++ phaseBits 0 by
    simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decL_zero (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 0, m, 0, r, 0, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 1, m, 0, r, 0, 0, l, out ++ w1⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 0), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Bool.true_eq_false, and_false, ↓reduceIte,
    Fin.reduceEq, List.nil_append]
  rw [scan_bitsM, slotsStart]
  rw [scan_skip4, scan_skip2, scan_dec_zero]
  rw [show phaseBits 0 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++ (slot m 0 ++ (slot r 0 ++
        (slot 0 l ++ out ++ appBits (zeroApp 0) ++ phaseBits (zeroNextP 0)))))) =
      phaseBits 0 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++ (slot m 0 ++ (slot r 0 ++
          (slot 0 l ++ out ++ w1)))))) ++ phaseBits 1 by
    simp [zeroApp, zeroNextP, appBits, List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decM_step (pad a b r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 1, a + 1, b, r, 0, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 1, a, b + 1, r, 0, 0, l, out ++ w2⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 1), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Fin.reduceEq, false_and, ↓reduceIte,
    List.nil_append]
  rw [scan_bitsM, slotsStart, scan_dec_pos]
  rw [show phaseBits 1 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++
        (slot a (b + 1) ++ (slot r 0 ++ (slot 0 l ++ out)) ++ w2 ++
          phaseBits (1 : Fin 3).castSucc))) =
      phaseBits 1 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++
          (slot a (b + 1) ++ (slot r 0 ++ (slot 0 l ++ out)) ++ w2)))) ++ phaseBits 1 by
    simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decM_zero (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 1, 0, m, r, 0, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 2, 0, m, r, 0, 0, l, out ++ w0⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 1), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Fin.reduceEq, false_and, ↓reduceIte,
    List.nil_append]
  rw [scan_bitsM, slotsStart, scan_dec_zero]
  rw [show phaseBits 1 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++
        (slot 0 m ++ (slot r 0 ++ (slot 0 l ++ out)) ++ appBits (zeroApp 1) ++
          phaseBits (zeroNextP 1)))) =
      phaseBits 1 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++
          (slot 0 m ++ (slot r 0 ++ (slot 0 l ++ out)) ++ w0)))) ++ phaseBits 2 by
    simp [zeroApp, zeroNextP, appBits, List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decR_step (pad m a b l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 2, 0, m, a + 1, b, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 2, 0, m, a, b + 1, 0, l, out ++ w2⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 2), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Fin.reduceEq, false_and, ↓reduceIte,
    List.nil_append]
  rw [scan_bitsM, slotsStart, scan_skip2, scan_dec_pos]
  rw [show phaseBits 2 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++ (slot 0 m ++
        (slot a (b + 1) ++ (slot 0 l ++ out) ++ w2 ++ phaseBits (2 : Fin 3).castSucc)))) =
      phaseBits 2 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++ (slot 0 m ++
          (slot a (b + 1) ++ (slot 0 l ++ out) ++ w2))))) ++ phaseBits 2 by
    simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_decR_zero (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 2, 0, m, 0, r, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 3, 0, m, 0, r, 0, l, out ++ [false]⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 2), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Fin.reduceEq, false_and, ↓reduceIte,
    List.nil_append]
  rw [scan_bitsM, slotsStart, scan_skip2, scan_dec_zero]
  rw [show phaseBits 2 ++ List.replicate pad true ++ false ::
      (true :: true :: (delimit rest ++ (slot 0 m ++
        (slot 0 r ++ (slot 0 l ++ out) ++ appBits (zeroApp 2) ++ phaseBits (zeroNextP 2))))) =
      phaseBits 2 ++ (List.replicate pad true ++ false ::
        (true :: true :: (delimit rest ++ (slot 0 m ++
          (slot 0 r ++ (slot 0 l ++ out) ++ [false]))))) ++ phaseBits 3 by
    simp [zeroApp, zeroNextP, appBits, List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem edgeStep_adv3 (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep (encESt pad ⟨true :: rest, 3, 0, m, 0, r, 0, l, out⟩) =
      let t := advTriple m r l
      encESt pad ⟨rest, 0, t.1, 0, t.2.1, 0, t.2.2, 0, out⟩ := by
  unfold edgeStep encESt
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc (phaseBits 3), scan_phase_pad]
  simp only [delimit, List.cons_append, scan, bstep, Fin.reduceEq, false_and, ↓reduceIte,
    List.nil_append]
  rw [scan_bitsM, slotsStart]
  have hslot : slot 0 m ++ (slot 0 r ++ (slot 0 l ++ out)) =
      slot 0 m ++ slot 0 r ++ slot 0 l ++ out := by simp [List.append_assoc]
  rw [hslot, scan_adv3]
  dsimp only
  rw [show phaseBits 3 ++ List.replicate pad true ++ false :: (delimit rest ++
        (slot (advTriple m r l).1 0 ++ slot (advTriple m r l).2.1 0 ++
          slot (advTriple m r l).2.2 0 ++ out ++ phaseBits 0)) =
      phaseBits 3 ++ (List.replicate pad true ++ false :: (delimit rest ++
        (slot (advTriple m r l).1 0 ++ slot (advTriple m r l).2.1 0 ++
          slot (advTriple m r l).2.2 0 ++ out))) ++ phaseBits 0 by simp [List.append_assoc]]
  rw [finish_edgeStep]
  simp [List.append_assoc]

private theorem iter_decL (pad m r : ℕ) (rest : List Bool) :
    ∀ a b out, edgeStep^[a] (encESt pad ⟨true :: rest, 0, m, 0, r, 0, a, b, out⟩) =
      encESt pad ⟨true :: rest, 0, m, 0, r, 0, 0, b + a, out ++ (List.replicate a w2).flatten⟩
  | 0, b, out => by simp
  | a + 1, b, out => by
    rw [Function.iterate_succ_apply, edgeStep_decL_step, iter_decL pad m r rest a (b + 1)]
    congr 2
    · omega
    · simp [List.replicate_succ, List.append_assoc]

private theorem iter_decM (pad r l : ℕ) (rest : List Bool) :
    ∀ a b out, edgeStep^[a] (encESt pad ⟨true :: rest, 1, a, b, r, 0, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 1, 0, b + a, r, 0, 0, l, out ++ (List.replicate a w2).flatten⟩
  | 0, b, out => by simp
  | a + 1, b, out => by
    rw [Function.iterate_succ_apply, edgeStep_decM_step, iter_decM pad r l rest a (b + 1)]
    congr 2
    · omega
    · simp [List.replicate_succ, List.append_assoc]

private theorem iter_decR (pad m l : ℕ) (rest : List Bool) :
    ∀ a b out, edgeStep^[a] (encESt pad ⟨true :: rest, 2, 0, m, a, b, 0, l, out⟩) =
      encESt pad ⟨true :: rest, 2, 0, m, 0, b + a, 0, l, out ++ (List.replicate a w2).flatten⟩
  | 0, b, out => by simp
  | a + 1, b, out => by
    rw [Function.iterate_succ_apply, edgeStep_decR_step, iter_decR pad m l rest a (b + 1)]
    congr 2
    · omega
    · simp [List.replicate_succ, List.append_assoc]

private theorem edgeStep_one_true (pad m r l : ℕ) (rest out : List Bool) :
    edgeStep^[l + m + r + 4] (encESt pad ⟨true :: rest, 0, m, 0, r, 0, l, 0, out⟩) =
      let t := advTriple m r l
      encESt pad ⟨rest, 0, t.1, 0, t.2.1, 0, t.2.2, 0,
        out ++ delimit (bitEncode (edgeRow (l + m + r + 2) l (l + m + 1)))⟩ := by
  have hsplit : l + m + r + 4 = 1 + (1 + (r + (1 + (m + (1 + l))))) := by omega
  rw [hsplit]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  rw [iter_decL, Nat.zero_add, edgeStep_decL_zero, iter_decM, Nat.zero_add, edgeStep_decM_zero,
    iter_decR, Nat.zero_add, edgeStep_decR_zero, edgeStep_adv3]
  dsimp only
  congr 2
  rw [delimit_bitEncode_edgeRow]
  have h1 : l + m + 1 - l - 1 = m := by omega
  have h2 : l + m + r + 2 - 1 - (l + m + 1) = r := by omega
  rw [h1, h2]
  simp [List.append_assoc]

/-! Relating the `(m, r, l)` walk to `pairs n`. -/

private def walkPairs : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | fuel + 1, m, r, l =>
    let t := advTriple m r l
    (l, l + m + 1) :: walkPairs fuel t.1 t.2.1 t.2.2

private theorem edgeStep_walk (pad : ℕ) :
    ∀ (bits : List Bool) (m r l T : ℕ) (out : List Bool),
      (l + m + r + 4) * bits.length ≤ T →
      ∃ m' r' l',
        edgeStep^[T] (encESt pad ⟨bits, 0, m, 0, r, 0, l, 0, out⟩) =
          encESt pad ⟨[], 0, m', 0, r', 0, l', 0,
            out ++ bitEncode (((walkPairs bits.length m r l).zip bits).filterMap fun pb =>
              if pb.2 then some (edgeRow (l + m + r + 2) pb.1.1 pb.1.2) else none)⟩ := by
  intro bits
  induction bits with
  | nil =>
    intro m r l T out _
    refine ⟨m, r, l, ?_⟩
    rw [Function.iterate_fixed (edgeStep_nil pad _ rfl)]
    simp [walkPairs, bitEncode_eq_flatMap]
  | cons b rest ih =>
    intro m r l T out hT
    have hsum : (advTriple m r l).2.2 + (advTriple m r l).1 + (advTriple m r l).2.1 =
        l + m + r := by
      cases m with
      | succ m => simp [advTriple]; omega
      | zero =>
        cases r with
        | succ r => simp [advTriple]; omega
        | zero => simp [advTriple]
    cases b with
    | false =>
      have hT1 : 1 ≤ T := by simp only [List.length_cons, Nat.mul_succ] at hT; omega
      have hT' : ((advTriple m r l).2.2 + (advTriple m r l).1 + (advTriple m r l).2.1 + 4) *
          rest.length ≤ T - 1 := by
        rw [hsum]
        simp only [List.length_cons, Nat.mul_succ] at hT
        omega
      rw [show T = (T - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
        edgeStep_false]
      obtain ⟨m', r', l', hih⟩ := ih (advTriple m r l).1 (advTriple m r l).2.1
        (advTriple m r l).2.2 (T - 1) out hT'
      refine ⟨m', r', l', ?_⟩
      simpa [walkPairs, hsum] using hih
    | true =>
      have hstep : l + m + r + 4 ≤ T := by
        simp only [List.length_cons, Nat.mul_succ] at hT
        omega
      have hT' : ((advTriple m r l).2.2 + (advTriple m r l).1 + (advTriple m r l).2.1 + 4) *
          rest.length ≤ T - (l + m + r + 4) := by
        rw [hsum]
        simp only [List.length_cons, Nat.mul_succ] at hT
        omega
      rw [show T = (T - (l + m + r + 4)) + (l + m + r + 4) by omega,
        Function.iterate_add_apply, edgeStep_one_true]
      obtain ⟨m', r', l', hih⟩ := ih (advTriple m r l).1 (advTriple m r l).2.1
        (advTriple m r l).2.2 (T - (l + m + r + 4))
        (out ++ delimit (bitEncode (edgeRow (l + m + r + 2) l (l + m + 1)))) hT'
      refine ⟨m', r', l', ?_⟩
      rw [hih]
      simp only [List.length_cons, walkPairs, List.zip_cons_cons, List.filterMap_cons, ↓reduceIte,
        bitEncode_cons, hsum, List.append_assoc]

private theorem walkPairs_shift (fuel m r l : ℕ) :
    walkPairs fuel m r (l + 1) = (walkPairs fuel m r l).map fun p => (p.1 + 1, p.2 + 1) := by
  induction fuel generalizing m r l with
  | zero => rfl
  | succ fuel ih =>
    simp only [walkPairs, List.map_cons]
    congr 1
    · congr 1
      omega
    · cases m with
      | succ m => simpa [advTriple] using ih m (r + 1) l
      | zero =>
        cases r with
        | succ r => simpa [advTriple] using ih r 0 (l + 1)
        | zero => simpa [advTriple] using ih 0 0 l

private theorem walkPairs_row (m : ℕ) :
    ∀ r l rest,
      walkPairs (m + 1 + rest) m r l =
        ((List.range (m + 1)).reverse.map fun j => (l, l + j + 1)) ++
          match m + r with
          | 0 => walkPairs rest 0 0 l
          | k + 1 => walkPairs rest k 0 (l + 1) := by
  induction m with
  | zero =>
    intro r l rest
    cases r with
    | zero => simp [walkPairs, advTriple, Nat.add_comm]
    | succ r => simp [walkPairs, advTriple, Nat.add_comm]
  | succ m ih =>
    intro r l rest
    have hstep : m + 1 + 1 + rest = (m + 1 + rest) + 1 := by omega
    rw [hstep, walkPairs]
    dsimp only [advTriple]
    rw [ih (r + 1) l rest]
    have hr : m + (r + 1) = m + 1 + r := by omega
    rw [hr]
    conv_rhs => rw [List.range_succ (n := m + 1), List.reverse_append, List.map_append]
    simp

private theorem walkPairs_eq_pairs (n : ℕ) (hn : 2 ≤ n) :
    walkPairs (pairs n).length (n - 2) 0 0 = pairs n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlen : (pairs (d + 3)).length = (d + 1) + 1 + (pairs (d + 2)).length := by
      have h := Cslib.Complexity.Karp.length_pairs_succ (d + 2)
      change (pairs (d + 3)).length = (pairs (d + 2)).length + (d + 2) at h
      omega
    have ih' : walkPairs (pairs (d + 2)).length d 0 0 = pairs (d + 2) := by
      simpa using ih (by omega)
    rw [show d + 1 + 2 = d + 3 by omega, hlen, show d + 3 - 2 = d + 1 by omega,
      walkPairs_row (d + 1) 0 0 (pairs (d + 2)).length]
    simp only [Nat.zero_add]
    rw [walkPairs_shift, ih']
    exact (Cslib.Complexity.Karp.KGVerify.pairs_succ (d + 2)).symm

/-! ### Part 6: Assembly of the polynomial-time reduction -/

private def extractK : List Bool → List Bool :=
  scan (fun q b => if q then (true, []) else if b then (false, [true]) else (true, []))
    (fun _ => []) false

private def extractN : List Bool → List Bool :=
  scan (fun (q : Fin 3) b =>
    match q with
    | 0 => (if b then 0 else 1, [])
    | 1 => if b then (1, [true]) else (2, [])
    | 2 => (2, [])) (fun _ => []) 0

private def extractBits : List Bool → List Bool :=
  scan (fun (q : Fin 3) b =>
    match q with
    | 0 => (if b then 0 else 1, [])
    | 1 => (if b then 1 else 2, [])
    | 2 => (2, [b])) (fun _ => []) 0

private theorem extractK_unary (m : ℕ) (rest : List Bool) :
    extractK (List.replicate m true ++ false :: rest) = List.replicate m true := by
  let st : Bool → Bool → Bool × List Bool :=
    fun q b => if q then (true, []) else if b then (false, [true]) else (true, [])
  have h1 : ∀ r, scan st (fun _ => []) true r = [] := by
    intro r; induction r with | nil => rfl | cons b r ih => simp [scan, st, ih]
  unfold extractK
  change scan st (fun _ => []) false _ = _
  induction m with
  | zero => simp [scan, st, h1]
  | succ m ih => simp [List.replicate_succ, scan, st, ih]

private theorem extractN_encodeKG (k n : ℕ) (bits : List Bool) :
    extractN (encodeKG k n bits) = List.replicate n true := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b =>
    match q with
    | 0 => (if b then 0 else 1, [])
    | 1 => if b then (1, [true]) else (2, [])
    | 2 => (2, [])
  have h2 : ∀ r, scan st (fun _ => []) 2 r = [] := by
    intro r; induction r with | nil => rfl | cons b r ih => simp [scan, st, ih]
  have h1 : ∀ n r, scan st (fun _ => []) 1 (List.replicate n true ++ false :: r) =
      List.replicate n true := by
    intro n r; induction n with
    | zero => simp [scan, st, h2]
    | succ n ih => simp [List.replicate_succ, scan, st, ih]
  unfold extractN encodeKG
  change scan st (fun _ => []) 0
    (List.replicate k true ++ false :: (List.replicate n true ++ false :: bits)) = _
  induction k with
  | zero => simpa [scan, st] using h1 n bits
  | succ k ih => simp [List.replicate_succ, scan, st, ih]

private theorem extractBits_encodeKG (k n : ℕ) (bits : List Bool) :
    extractBits (encodeKG k n bits) = bits := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b =>
    match q with
    | 0 => (if b then 0 else 1, [])
    | 1 => (if b then 1 else 2, [])
    | 2 => (2, [b])
  have h2 : ∀ r, scan st (fun _ => []) 2 r = r := by
    intro r; induction r with | nil => rfl | cons b r ih => simp [scan, st, ih]
  have h1 : ∀ n r, scan st (fun _ => []) 1 (List.replicate n true ++ false :: r) = r := by
    intro n r; induction n with
    | zero => simp [scan, st, h2]
    | succ n ih => simp [List.replicate_succ, scan, st, ih]
  unfold extractBits encodeKG
  change scan st (fun _ => []) 0
    (List.replicate k true ++ false :: (List.replicate n true ++ false :: bits)) = _
  induction k with
  | zero => simpa [scan, st] using h1 n bits
  | succ k ih => simp [List.replicate_succ, scan, st, ih]

private def emitRow0 : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), w0)) (fun _ => [false]) ()

private def emitRow1 : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), w1)) (fun _ => [false]) ()

private theorem emitRow0_replicate (n : ℕ) :
    emitRow0 (List.replicate n true) = delimit (bitEncode (List.replicate n (0 : ℕ))) := by
  rw [delimit_bitEncode_replicate_zero]
  unfold emitRow0
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, ih, List.append_assoc]

private theorem emitRow1_replicate (n : ℕ) :
    emitRow1 (List.replicate n true) = delimit (bitEncode (List.replicate n (1 : ℕ))) := by
  rw [delimit_bitEncode_replicate_one]
  unfold emitRow1
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, ih, List.append_assoc]

private def drop2Slots : List Bool → List Bool :=
  scan (fun (q : Fin 3) b =>
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (2, [b])) (fun _ => [false, false, false, false, false, false]) 0

private theorem drop2Slots_replicate (n : ℕ) :
    drop2Slots (List.replicate n true) = slot (n - 2) 0 ++ slot 0 0 ++ slot 0 0 := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b =>
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (2, [b])
  have h2 : ∀ m, scan st (fun _ => [false, false, false, false, false, false]) 2
      (List.replicate m true) = slot m 0 ++ slot 0 0 ++ slot 0 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, scan, st, ih, slot]
  unfold drop2Slots
  change scan st _ 0 (List.replicate n true) = _
  rcases n with _ | _ | n
  · rfl
  · rfl
  · simpa [List.replicate_succ, scan, st] using h2 n

private def initEdge (x : List Bool) : List Bool :=
  ([false, false] ++ extractK (quadPad x) ++ [false] ++ delimit (extractBits x)) ++
    drop2Slots (extractN x)

private theorem isPolyTime_initEdge : IsPolyTime initEdge := by
  have hk : IsPolyTime extractK := polyScan _ _ _
  have hn : IsPolyTime extractN := polyScan _ _ _
  have hb : IsPolyTime extractBits := polyScan _ _ _
  have hd : IsPolyTime drop2Slots := polyScan _ _ _
  have h1 : IsPolyTime fun x => [false, false] ++ extractK (quadPad x) :=
    polyAppend (polyConst [false, false]) (isPolyTime_quadPad.comp hk)
  have h2 : IsPolyTime fun x => ([false, false] ++ extractK (quadPad x)) ++ [false] :=
    polyAppend h1 (polyConst [false])
  have h3 : IsPolyTime fun x =>
      (([false, false] ++ extractK (quadPad x)) ++ [false]) ++ delimit (extractBits x) :=
    polyAppend h2 (hb.comp polyDelimit)
  exact polyAppend h3 (hn.comp hd)

private def extractOut : List Bool → List Bool :=
  scan (fun (q : Fin 11) b =>
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | ⟨k + 2, hk⟩ =>
      if hlt : k + 2 < 10 then
        (if b then ⟨k + 2, hk⟩ else ⟨k + 3, by omega⟩, [])
      else (10, [b])) (fun _ => []) 0

private theorem extractOut_encESt (pad m1 m2 r1 r2 l1 l2 : ℕ) (p : Fin 4) (out : List Bool) :
    extractOut (encESt pad ⟨[], p, m1, m2, r1, r2, l1, l2, out⟩) = out := by
  let st : Fin 11 → Bool → Fin 11 × List Bool := fun q b =>
    match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | ⟨k + 2, hk⟩ =>
      if hlt : k + 2 < 10 then
        (if b then ⟨k + 2, hk⟩ else ⟨k + 3, by omega⟩, [])
      else (10, [b])
  have h10 : ∀ l, scan st (fun _ => []) 10 l = l := by
    intro l; induction l with | nil => rfl | cons b l ih => simp [scan, st, ih]
  have hskip : ∀ (k : ℕ) (hk : k + 2 < 10) (u : ℕ) (r : List Bool),
      scan st (fun _ => []) ⟨k + 2, by omega⟩ (List.replicate u true ++ false :: r) =
        scan st (fun _ => []) ⟨k + 3, by omega⟩ r := by
    intro k hk u r
    induction u with
    | zero => simp [scan, st, hk]
    | succ u ih => simp [List.replicate_succ, scan, st, hk, ih]
  have hslot : ∀ (k : ℕ) (hk : k + 3 < 10) (a b : ℕ) (r : List Bool),
      scan st (fun _ => []) ⟨k + 2, by omega⟩ (slot a b ++ r) =
        scan st (fun _ => []) ⟨k + 4, by omega⟩ r := by
    intro k hk a b r
    unfold slot
    simp only [List.append_assoc, List.cons_append]
    rw [hskip k (by omega) a, hskip (k + 1) (by omega) b]
    rfl
  unfold extractOut encESt
  change scan st (fun _ => []) 0 _ = out
  have hp : ∀ r, scan st (fun _ => []) 0 (phaseBits p ++ r) =
      scan st (fun _ => []) ⟨0 + 2, by decide⟩ r := by
    intro r; fin_cases p <;> rfl
  simp only [List.append_assoc, List.cons_append]
  rw [hp, hskip 0 (by decide)]
  simp only [delimit, List.cons_append, List.nil_append]
  have hdel : scan st (fun _ => []) ⟨0 + 3, by decide⟩ (false :: (slot m1 m2 ++ (slot r1 r2 ++
      (slot l1 l2 ++ out)))) =
      scan st (fun _ => []) ⟨2 + 2, by decide⟩
        (slot m1 m2 ++ (slot r1 r2 ++ (slot l1 l2 ++ out))) :=
    hskip 1 (by decide) 0 _
  rw [hdel, hslot 2 (by decide), hslot 4 (by decide), hslot 6 (by decide)]
  exact h10 out

private def emitEdges (x : List Bool) : List Bool :=
  extractOut (edgeStep^[(bitEncode (initEdge x)).length + 1] (initEdge x))

private theorem isPolyTime_emitEdges : IsPolyTime emitEdges := by
  have hiter : IsPolyTime fun s : List Bool => edgeStep^[(bitEncode s).length + 1] s :=
    isPolyTime_edgeStep.iterate 36 fun s => by
      rw [length_bitEncode_list, length_bitEncode_list]
      have := edgeStep_length_le s
      omega
  exact (isPolyTime_initEdge.comp hiter).comp (polyScan _ _ _)

private def isNoKG : List Bool → Bool :=
  fun x => (scan (fun (q : Fin 5) b =>
    match q with
    | 0 => (if b then 1 else 4, [])
    | 1 => (if b then 4 else 2, [])
    | 2 => (if b then 4 else 3, [])
    | 3 => (4, [])
    | 4 => (4, [])) (fun q => [decide (q = 3)]) 0 x).headD false

private theorem isNoKG_eq (x : List Bool) : isNoKG x = decide (x = noKG) := by
  let st : Fin 5 → Bool → Fin 5 × List Bool := fun q b =>
    match q with
    | 0 => (if b then 1 else 4, [])
    | 1 => (if b then 4 else 2, [])
    | 2 => (if b then 4 else 3, [])
    | 3 => (4, [])
    | 4 => (4, [])
  have h4 : ∀ r, scan st (fun q => [decide (q = 3)]) 4 r = [false] := by
    intro r; induction r with | nil => rfl | cons b r ih => simp [scan, st, ih]
  unfold isNoKG noKG encodeKG
  change (scan st (fun q => [decide (q = 3)]) 0 x).headD false = decide (x = [true, false, false])
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> simp [scan, st, h4]

private def reduceValid (x : List Bool) : List Bool :=
  delimit (unaryToBin (extractN x)) ++
    delimit (emitRow0 (extractN x) ++ emitRow1 (extractN x) ++ emitEdges x) ++
    unaryToBin (extractK x)

private def reduceVC (x : List Bool) : List Bool :=
  if isNoKG x then bitEncode noMsr else reduceValid x

private theorem isPolyTime_reduceVC : IsPolyTime reduceVC := by
  have hk : IsPolyTime extractK := polyScan _ _ _
  have hn : IsPolyTime extractN := polyScan _ _ _
  have hr0 : IsPolyTime emitRow0 := polyScan _ _ _
  have hr1 : IsPolyTime emitRow1 := polyScan _ _ _
  have hrows : IsPolyTime fun x => emitRow0 (extractN x) ++ emitRow1 (extractN x) ++ emitEdges x :=
    polyAppend (polyAppend (hn.comp hr0) (hn.comp hr1)) isPolyTime_emitEdges
  have hval : IsPolyTime reduceValid :=
    polyAppend
      (polyAppend ((hn.comp isPolyTime_unaryToBin).comp polyDelimit) (hrows.comp polyDelimit))
      (hk.comp isPolyTime_unaryToBin)
  exact polyIte (polyHead (polyScan _ _ _)) (polyConst (bitEncode noMsr)) hval

private theorem initEdge_encodeKG (k n : ℕ) (bits : List Bool) :
    initEdge (encodeKG k n bits) =
      encESt ((encodeKG k n bits).length * (encodeKG k n bits).length)
        ⟨bits, 0, n - 2, 0, 0, 0, 0, 0, []⟩ := by
  unfold initEdge encESt quadPad
  rw [extractK_unary, extractBits_encodeKG, extractN_encodeKG, drop2Slots_replicate]
  simp [phaseBits, List.append_assoc]

private theorem emitEdges_encodeKG (k n : ℕ) (bits : List Bool)
    (hbs : bits.length = (pairs n).length) :
    emitEdges (encodeKG k n bits) = bitEncode (edgeRows n bits) := by
  unfold emitEdges
  rw [initEdge_encodeKG]
  set pad := (encodeKG k n bits).length * (encodeKG k n bits).length
  by_cases hn : 2 ≤ n
  · have hsum : 0 + (n - 2) + 0 + 2 = n := by omega
    have hL : n + 2 + bits.length ≤ (encodeKG k n bits).length := by
      simp [encodeKG]; omega
    have hbound : (0 + (n - 2) + 0 + 4) * bits.length ≤
        (bitEncode (encESt pad ⟨bits, 0, n - 2, 0, 0, 0, 0, 0, []⟩)).length + 1 := by
      rw [length_bitEncode_list, show 0 + (n - 2) + 0 + 4 = n + 2 by omega]
      have hpad : pad ≤ (encESt pad ⟨bits, 0, n - 2, 0, 0, 0, 0, 0, []⟩).length := by
        simp [encESt]; omega
      have hmul : (n + 2) * bits.length ≤ pad := by
        have h1 : (n + 2) * bits.length ≤ (n + 2 + bits.length) * (n + 2 + bits.length) := by
          nlinarith
        exact h1.trans (Nat.mul_le_mul hL hL)
      omega
    obtain ⟨m', r', l', hwalk⟩ := edgeStep_walk pad bits (n - 2) 0 0
      ((bitEncode (encESt pad ⟨bits, 0, n - 2, 0, 0, 0, 0, 0, []⟩)).length + 1) [] hbound
    rw [hwalk, extractOut_encESt, List.nil_append, hbs, walkPairs_eq_pairs n hn, hsum]
    rfl
  · have hp0 : (pairs n).length = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hbnil : bits = [] := List.eq_nil_of_length_eq_zero (hbs.trans hp0)
    subst hbnil
    rw [Function.iterate_fixed (edgeStep_nil pad _ rfl), extractOut_encESt]
    have hpnil : pairs n = [] := List.eq_nil_of_length_eq_zero hp0
    simp [edgeRows, hpnil, bitEncode_eq_flatMap]

private theorem reduceValid_encodeKG (k n : ℕ) (bits : List Bool)
    (hbs : bits.length = (pairs n).length) :
    reduceValid (encodeKG k n bits) = bitEncode (msrInst k n bits) := by
  unfold reduceValid msrInst msrRows
  rw [extractN_encodeKG, encodeKG, extractK_unary, ← encodeKG, unaryToBin_replicate,
    unaryToBin_replicate, emitRow0_replicate, emitRow1_replicate,
    emitEdges_encodeKG k n bits hbs]
  change delimit (bitEncode n) ++
      delimit (delimit (bitEncode (List.replicate n 0)) ++
        delimit (bitEncode (List.replicate n 1)) ++ bitEncode (edgeRows n bits)) ++
      bitEncode k =
    delimit (bitEncode n) ++
      (delimit (bitEncode (List.replicate n 0 :: List.replicate n 1 :: edgeRows n bits)) ++
        bitEncode k)
  simp [bitEncode_cons, List.append_assoc]

private theorem vcMap_valid (x : List Bool) :
    isToVc (flipKG (reduceClique x)) = noKG ∨
      ∃ k n bits, isToVc (flipKG (reduceClique x)) = encodeKG k n bits ∧
        k ≤ n ∧ bits.length = (pairs n).length := by
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    left
    decide
  | some φ =>
    simp only [Cslib.Complexity.Karp.toClique, flipKG, Cslib.Complexity.Karp.decodeKG_encodeKG,
      isToVc]
    split_ifs with hle
    · right
      exact ⟨_, _, _, rfl, Nat.sub_le _ _, by simp [Cslib.Complexity.Karp.cliqueBits]⟩
    · left
      rfl

/-- **SAT reduces to MINIMUM SNP REMOVAL.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Lancia, Bafna, Istrail, Lippert, and Schwartz (2001),
Theorem 8. -/
public theorem satDec_polyManyOneRed_minimumSnpRemoval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumSnpRemovalDec := by
  classical
  refine ⟨reduceVC ∘ isToVc ∘ flipKG ∘ reduceClique,
    ((Cslib.Complexity.Karp.isPolyTime_reduceClique.comp
      Cslib.Complexity.Karp.isPolyTime_flipKG).comp
      Cslib.Complexity.Karp.isPolyTime_isToVc).comp isPolyTime_reduceVC, fun x => ?_⟩
  have hvc : Cslib.CookLevin.satDec x = vertexCoverDec (isToVc (flipKG (reduceClique x))) := by
    rw [Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique,
      Cslib.Complexity.Karp.cliqueDec_eq_indSetDec_flipKG,
      Cslib.Complexity.Karp.indSetDec_eq_vertexCoverDec_isToVc]
  rw [hvc, Function.comp_apply, Function.comp_apply, Function.comp_apply]
  rcases vcMap_valid x with hno | ⟨k, n, bits, heq, hkn, hbs⟩
  · rw [hno, Cslib.Complexity.Karp.vertexCoverDec_noKG, reduceVC, isNoKG_eq, decide_eq_true rfl]
    simp only [↓reduceIte, minimumSnpRemovalDec, bitDecode_bitEncode]
    exact (decide_eq_false
      (fun h : WellFormed noMsr ∧ MinimumSnpRemovalFeasible noMsr => noMsr_not_feasible h.2)).symm
  · rw [heq]
    have hne : encodeKG k n bits ≠ noKG := by
      intro h
      obtain ⟨hk, hn, -⟩ := Cslib.Complexity.Karp.encodeKG_inj h
      omega
    simp only [reduceVC, isNoKG_eq, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    rw [reduceValid_encodeKG k n bits hbs, Bool.eq_iff_iff, vertexCoverDec,
      Cslib.Complexity.Karp.kgDec_encodeKG_eq_true, and_iff_right hbs]
    delta minimumSnpRemovalDec
    simp only [bitDecode_bitEncode, decide_eq_true_eq, and_iff_right (msrInst_wellFormed hbs)]
    exact (msrInst_feasible_iff hkn hbs).symm

end MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval
