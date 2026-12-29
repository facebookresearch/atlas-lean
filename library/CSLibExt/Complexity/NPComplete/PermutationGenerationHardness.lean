/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PermutationGenerationDefs

import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction
import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.BinaryNatEncoding

/-!
# SAT reduces to PERMUTATION GENERATION

This module proves `satDec_polyManyOneRed_permutationGeneration` in
`MetaMathlibExt.Complexity.NPComplete.PermutationGeneration`: SAT has a polynomial-time many-one
reduction to PERMUTATION GENERATION, also called the word problem for products of symmetric groups
(WPPSG).

The reduction composes the repository's polynomial-time reduction from SAT to 3-COLOR
(`Cslib.Complexity.Karp.reduceCol`, which maps undecodable inputs to the non-3-colorable complete
graph `K₄`) with a reduction from loopless 3-COLOR instances `(n, es)` to PERMUTATION GENERATION:

* The 3-COLOR-to-subdivided-DAG grid construction in
  `CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction` is derived here
  (replacing the 3-SAT-to-directed-disjoint-connecting-paths step cited by Garey, Johnson, Miller,
  and Papadimitriou).
* The subdivided-DAG-to-WPPSG construction in the same helper module follows Garey, Johnson, Miller,
  and Papadimitriou (§3, Theorem 2, pp. 222-224): one subset `{x} ∪ preds x` per non-source vertex
  `x` in topological order, followed by a final cleanup subset `{0, ..., q - K - 1}` over all
  non-sinks, with target permutation shifting sources `i < K` to sinks `q - K + i` and non-sources
  `i ≥ K` to `i - K`.
* The polynomial-time map on bit strings runs two register-machine programs built with
  `CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM` to emit the target
  permutation and subset family in unary-number form, then converts every unary number in parallel
  to its canonical binary encoding via `ClosestBinarySucc.incBits`.

## References

* [M. R. Garey, D. S. Johnson, G. L. Miller, and C. H. Papadimitriou, *The complexity of coloring
  circular arcs and chords* (§3, Theorem 2, pp. 222-224)][garey1980circular]
* [H. U. Simon, *The Word Problem for Products of Symmetric Groups*
  (§3.1, Theorem 3.1(1), p. 4)][simon2025wppsg]
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [MS6] PERMUTATION GENERATION
  (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal

private def permProg : List Instr :=
  [ .addTo rN rBase 1 1,
    .addTo rM rBase 3 2, .addTo rBase rK 1 3,
    .addTo rN rX2 6 4, .addConst rX2 12 5,
    .addTo rM rW 1 6, .decOrJump rW 8 7,
    .addTo rX2 rBase 1 6, .addTo rN rBase 3 9,
    .addTo rBase rX1 1 10, .decOrJump rK 14 11,
    .copyOut rX1 [true] 12, .emitLit [false] 13,
    .addConst rX1 1 10, .clear rX1 15,
    .decOrJump rBase 19 16, .copyOut rX1 [true] 17,
    .emitLit [false] 18, .addConst rX1 1 15,
    .halt ]

private theorem permProg_runs (n : ℕ) (es : List (ℕ × ℕ)) :
    ∃ t ≤ 10 * (colBSink n es.length + colK n es.length + 10) ^ 2,
      ∃ regs, Runs permProg t (initRM (encodeE n es))
        (mkState 19 regs (rawTuple (gjmpPerm (colK n es.length) (colBSink n es.length)))) := by
  set m := es.length
  set K := colK n m
  set bs := colBSink n m
  -- Straight-line setup 0..5.
  let regs0 := initRegs (encodeE n es)
  have h0n : regs0 rN = List.replicate n true := unN_encodeE n es
  have h0m : regs0 rM = List.replicate m true := unM_encodeE n es
  have h0d : regs0 rDone = [] := rfl
  have h0b : regs0 rBase = List.replicate 0 true := rfl
  have h0k : regs0 rK = List.replicate 0 true := rfl
  have h0x2 : regs0 rX2 = List.replicate 0 true := rfl
  have h0w : regs0 rW = List.replicate 0 true := rfl
  have h0x1 : regs0 rX1 = List.replicate 0 true := rfl
  have r0 := runs_addTo (prog := permProg) (p := 0) (by decide) rfl (by decide) (by decide)
    (by decide) regs0 h0n h0b h0d []
  set regs1 := Function.update regs0 rBase (List.replicate (0 + 1 * n) true)
  have r1 := runs_addTo (prog := permProg) (p := 1) (by decide) rfl (by decide) (by decide)
    (by decide) regs1 (a := m) (b := 0 + 1 * n)
    (by simp [regs1, h0m, show rM ≠ rBase by decide])
    (by simp [regs1]) (by simp [regs1, h0d, show rDone ≠ rBase by decide]) []
  set regs2 := Function.update regs1 rBase (List.replicate (0 + 1 * n + 3 * m) true)
  have h2b : regs2 rBase = List.replicate K true := by
    simp [regs2, K, colK]
  have r2 := runs_addTo (prog := permProg) (p := 2) (by decide) rfl (by decide) (by decide)
    (by decide) regs2 (a := K) (b := 0) h2b
    (by simp [regs2, regs1, h0k, show rK ≠ rBase by decide])
    (by simp [regs2, regs1, h0d, show rDone ≠ rBase by decide]) []
  set regs3 := Function.update regs2 rK (List.replicate (0 + 1 * K) true)
  have r3 := runs_addTo (prog := permProg) (p := 3) (by decide) rfl (by decide) (by decide)
    (by decide) regs3 (a := n) (b := 0)
    (by simp [regs3, regs2, regs1, h0n, show rN ≠ rK by decide, show rN ≠ rBase by decide])
    (by simp [regs3, regs2, regs1, h0x2, show rX2 ≠ rK by decide, show rX2 ≠ rBase by decide])
    (by simp [regs3, regs2, regs1, h0d, show rDone ≠ rK by decide, show rDone ≠ rBase by decide]) []
  set regs4 := Function.update regs3 rX2 (List.replicate (0 + 6 * n) true)
  have r4 := runs_addConst (prog := permProg) (p := 4) (by decide) rfl regs4 []
  set regs5 := Function.update regs4 rX2 (List.replicate 12 true ++ regs4 rX2)
  have h5x2 : regs5 rX2 = List.replicate (layerSz n) true := by
    simp only [regs5, regs4, Function.update_self, ← List.replicate_add]
    congr 1; unfold layerSz; omega
  have r5 := runs_addTo (prog := permProg) (p := 5) (by decide) rfl (by decide) (by decide)
    (by decide) regs5 (a := m) (b := 0)
    (by simp [regs5, regs4, regs3, regs2, regs1, h0m,
      show rM ≠ rX2 by decide, show rM ≠ rK by decide, show rM ≠ rBase by decide])
    (by simp [regs5, regs4, regs3, regs2, regs1, h0w,
      show rW ≠ rX2 by decide, show rW ≠ rK by decide, show rW ≠ rBase by decide])
    (by simp [regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rX2 by decide, show rDone ≠ rK by decide, show rDone ≠ rBase by decide]) []
  set regs6 := Function.update regs5 rW (List.replicate (0 + 1 * m) true)
  -- Loop 6..7: add `layerSz n` to `rBase` `m` times.
  have hloop1 : ∀ (cnt cur : ℕ) (rg : Reg → List Bool),
      rg rW = List.replicate cnt true → rg rBase = List.replicate cur true →
      rg rX2 = List.replicate (layerSz n) true → rg rDone = [] →
      Runs permProg (cnt * (layerSz n + 2) + 1) (mkState 6 rg [])
        (mkState 8 (Function.update (Function.update rg rW []) rBase
          (List.replicate (cur + cnt * layerSz n) true)) []) := by
    intro cnt
    induction cnt with
    | zero =>
      intro cur rg hw hb hx hd
      have h := runs_decOrJump_zero (prog := permProg) (p := 6) (by decide) rfl rg
        (by simpa using hw) []
      have heq : Function.update (Function.update rg rW []) rBase
          (List.replicate (cur + 0 * layerSz n) true) = rg := by
        funext i
        by_cases h1 : i = rBase
        · subst h1; simp [hb]
        · by_cases h2 : i = rW
          · subst h2; simp [h1, hw]
          · simp [h1, h2]
      rw [heq]; simpa using h
    | succ cnt ih =>
      intro cur rg hw hb hx hd
      have h1 := runs_decOrJump_succ (prog := permProg) (p := 6) (by decide) rfl rg
        (b := true) (tl := List.replicate cnt true) (by simpa [List.replicate_succ] using hw) []
      set rg1 := Function.update rg rW (List.replicate cnt true)
      have h2 := runs_addTo (prog := permProg) (p := 7) (by decide) rfl (by decide) (by decide)
        (by decide) rg1 (a := layerSz n) (b := cur)
        (by simp [rg1, hx, show rX2 ≠ rW by decide])
        (by simp [rg1, hb, show rBase ≠ rW by decide])
        (by simp [rg1, hd, show rDone ≠ rW by decide]) []
      set rg2 := Function.update rg1 rBase (List.replicate (cur + 1 * layerSz n) true)
      have h3 := ih (cur + layerSz n) rg2 (by simp [rg2, rg1, show rW ≠ rBase by decide])
        (by simp [rg2])
        (by simp [rg2, rg1, hx, show rX2 ≠ rBase by decide, show rX2 ≠ rW by decide])
        (by simp [rg2, rg1, hd, show rDone ≠ rBase by decide, show rDone ≠ rW by decide])
      have hreg : Function.update (Function.update rg2 rW []) rBase
          (List.replicate (cur + layerSz n + cnt * layerSz n) true) =
          Function.update (Function.update rg rW []) rBase
            (List.replicate (cur + (cnt + 1) * layerSz n) true) := by
        funext i
        by_cases hi1 : i = rBase
        · subst hi1; simp [Nat.succ_mul]; omega
        · by_cases hi2 : i = rW
          · subst hi2; simp [hi1]
          · simp [rg2, rg1, hi1, hi2]
      rw [hreg] at h3
      have htot := (h1.trans h2).trans h3
      have hsteps : 1 + (layerSz n + 1) + (cnt * (layerSz n + 2) + 1) =
          (cnt + 1) * (layerSz n + 2) + 1 := by rw [Nat.succ_mul]; omega
      rwa [hsteps] at htot
  have r6 := hloop1 m K regs6 (by simp [regs6])
    (by simp [regs6, regs5, regs4, regs3, h2b, show rBase ≠ rW by decide,
      show rBase ≠ rX2 by decide, show rBase ≠ rK by decide])
    (by simp [regs6, h5x2, show rX2 ≠ rW by decide])
    (by simp [regs6, regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rW by decide, show rDone ≠ rX2 by decide,
      show rDone ≠ rK by decide, show rDone ≠ rBase by decide])
  set regs8 := Function.update (Function.update regs6 rW []) rBase
    (List.replicate (K + m * layerSz n) true)
  have r8 := runs_addTo (prog := permProg) (p := 8) (by decide) rfl (by decide) (by decide)
    (by decide) regs8 (a := n) (b := K + m * layerSz n)
    (by simp [regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0n,
      show rN ≠ rBase by decide, show rN ≠ rW by decide, show rN ≠ rX2 by decide,
      show rN ≠ rK by decide])
    (by simp [regs8])
    (by simp [regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rBase by decide, show rDone ≠ rW by decide, show rDone ≠ rX2 by decide,
      show rDone ≠ rK by decide]) []
  set regs9 := Function.update regs8 rBase (List.replicate (K + m * layerSz n + 3 * n) true)
  have h9b : regs9 rBase = List.replicate bs true := by simp [regs9, bs, colBSink, colBEnd, K]
  have r9 := runs_addTo (prog := permProg) (p := 9) (by decide) rfl (by decide) (by decide)
    (by decide) regs9 (a := bs) (b := 0) h9b
    (by simp [regs9, regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0x1,
      show rX1 ≠ rBase by decide, show rX1 ≠ rW by decide, show rX1 ≠ rX2 by decide,
      show rX1 ≠ rK by decide])
    (by simp [regs9, regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rBase by decide, show rDone ≠ rW by decide, show rDone ≠ rX2 by decide,
      show rDone ≠ rK by decide]) []
  set regs10 := Function.update regs9 rX1 (List.replicate (0 + 1 * bs) true)
  -- Generic range-emitting loop helper for 10..13 and 15..18!
  have hrangeLoop : ∀ {p0 p1 p2 p3 pExit : ℕ} {rCnt : Reg}
      (hp0 : p0 < permProg.length) (hp1 : p1 < permProg.length)
      (hp2 : p2 < permProg.length) (hp3 : p3 < permProg.length)
      (h0i : permProg[p0] = .decOrJump rCnt pExit p1)
      (h1i : permProg[p1] = .copyOut rX1 [true] p2)
      (h2i : permProg[p2] = .emitLit [false] p3)
      (h3i : permProg[p3] = .addConst rX1 1 p0)
      (hne1 : rCnt ≠ rX1) (hne2 : rCnt ≠ rDone)
      (len start : ℕ) (rg : Reg → List Bool) (o : List Bool),
      rg rCnt = List.replicate len true → rg rX1 = List.replicate start true → rg rDone = [] →
      ∃ t ≤ len * (start + len + 4) + 1,
        Runs permProg t (mkState p0 rg o)
          (mkState pExit (Function.update (Function.update rg rCnt []) rX1
            (List.replicate (start + len) true)) (o ++ rawTuple (List.range' start len))) := by
    intro p0 p1 p2 p3 pExit rCnt hp0 hp1 hp2 hp3 h0i h1i h2i h3i hne1 hne2 len
    induction len with
    | zero =>
      intro start rg o hc hx hd
      refine ⟨1, by omega, ?_⟩
      have h := runs_decOrJump_zero hp0 h0i rg (by simpa using hc) o
      have hreg : Function.update (Function.update rg rCnt []) rX1
          (List.replicate (start + 0) true) = rg := by
        funext i
        by_cases h1 : i = rX1
        · subst h1; simp [hx]
        · by_cases h2 : i = rCnt
          · subst h2; simp [h1, hc]
          · simp [h1, h2]
      rw [hreg]; simpa [rawTuple] using h
    | succ len ih =>
      intro start rg o hc hx hd
      have s1 := runs_decOrJump_succ hp0 h0i rg (b := true) (tl := List.replicate len true)
        (by simpa [List.replicate_succ] using hc) o
      set rg1 := Function.update rg rCnt (List.replicate len true)
      have s2 := runs_copyOut hp1 h1i (by decide) rg1 (a := start)
        (by simp [rg1, hx, Ne.symm hne1]) (by simp [rg1, hd, Ne.symm hne2]) o
      rw [List.flatten_replicate_singleton] at s2
      have s3 := runs_emitLit hp2 h2i rg1 (o ++ List.replicate start true)
      have s4 := runs_addConst hp3 h3i rg1 (o ++ List.replicate start true ++ [false])
      set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
      have hrg2x : rg2 rX1 = List.replicate (start + 1) true := by
        simp [rg2, rg1, hx, Ne.symm hne1, List.replicate_succ]
      obtain ⟨t', ht', s5⟩ := ih (start + 1) rg2 (o ++ List.replicate start true ++ [false])
        (by simp [rg2, rg1, hne1]) hrg2x
        (by simp [rg2, rg1, hd, Ne.symm hne2, show rDone ≠ rX1 by decide])
      have hreg : Function.update (Function.update rg2 rCnt []) rX1
          (List.replicate (start + 1 + len) true) =
          Function.update (Function.update rg rCnt []) rX1
            (List.replicate (start + (len + 1)) true) := by
        funext i
        by_cases h1 : i = rX1
        · subst h1; simp [show start + 1 + len = start + (len + 1) by omega]
        · by_cases h2 : i = rCnt
          · subst h2; simp [h1]
          · simp [rg2, rg1, h1, h2]
      rw [hreg] at s5
      have hout : o ++ List.replicate start true ++ [false] ++
          rawTuple (List.range' (start + 1) len) =
          o ++ rawTuple (List.range' start (len + 1)) := by
        simp [List.range'_succ, rawTuple, List.append_assoc]
      rw [hout] at s5
      refine ⟨1 + (start + 1) + 1 + 1 + t', ?_, (((s1.trans s2).trans s3).trans s4).trans s5⟩
      have : len * (start + 1 + len + 4) ≤ len * (start + (len + 1) + 4) := by
        apply Nat.mul_le_mul_left; omega
      rw [Nat.succ_mul]; omega
  obtain ⟨t1, ht1, r10⟩ := hrangeLoop (p0 := 10) (p1 := 11) (p2 := 12) (p3 := 13) (pExit := 14)
    (rCnt := rK) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (by decide) (by decide) K bs regs10 []
    (by simp [regs10, regs9, regs8, regs6, regs5, regs4, regs3,
      show rK ≠ rX1 by decide, show rK ≠ rBase by decide, show rK ≠ rW by decide,
      show rK ≠ rX2 by decide])
    (by simp [regs10])
    (by simp [regs10, regs9, regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rX1 by decide, show rDone ≠ rBase by decide, show rDone ≠ rW by decide,
      show rDone ≠ rX2 by decide, show rDone ≠ rK by decide])
  set regs14 := Function.update (Function.update regs10 rK []) rX1 (List.replicate (bs + K) true)
  have r14 := runs_clear (prog := permProg) (p := 14) (by decide) rfl regs14
    ([] ++ rawTuple (List.range' bs K))
  set regs15 := Function.update regs14 rX1 []
  obtain ⟨t2, ht2, r15⟩ := hrangeLoop (p0 := 15) (p1 := 16) (p2 := 17) (p3 := 18) (pExit := 19)
    (rCnt := rBase) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (by decide) (by decide) bs 0 regs15 ([] ++ rawTuple (List.range' bs K))
    (by simp [regs15, regs14, regs10, h9b, show rBase ≠ rX1 by decide, show rBase ≠ rK by decide])
    (by simp [regs15])
    (by simp [regs15, regs14, regs10, regs9, regs8, regs6, regs5, regs4, regs3, regs2, regs1, h0d,
      show rDone ≠ rX1 by decide, show rDone ≠ rK by decide, show rDone ≠ rBase by decide,
      show rDone ≠ rW by decide, show rDone ≠ rX2 by decide])
  have hall := ((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans
    r8).trans r9).trans ((r10.trans r14).trans r15)
  have hout : [] ++ rawTuple (List.range' bs K) ++ rawTuple (List.range' 0 bs) =
      rawTuple (gjmpPerm K bs) := by
    simp [gjmpPerm, rawTuple, List.range_eq_range']
  rw [hout] at hall
  refine ⟨_, ?_, _, hall⟩
  have h1 : n ≤ bs + K := by simp [bs, K, colBSink, colBEnd, colK]; omega
  have h2 : m ≤ bs + K := by simp [bs, K, colBSink, colBEnd, colK]; omega
  have h3 : m * layerSz n ≤ bs := by simp [bs, colBSink, colBEnd]; omega
  have h4 : K * (bs + K + 4) ≤ (bs + K + 10) ^ 2 := by nlinarith
  have h5 : bs * (bs + 4) ≤ (bs + K + 10) ^ 2 := by nlinarith
  have h6 : m * (layerSz n + 2) ≤ (bs + K + 10) ^ 2 := by
    have : m * (layerSz n + 2) = m * layerSz n + 2 * m := by ring
    nlinarith
  nlinarith

-- Formatting helpers for `rawLists`.
private def u1 : List Bool := List.replicate 2 true
private def sep : List Bool := [true, false]
private def endS : List Bool := [true, false, false]

private theorem rawLists_append (xs ys : List (List ℕ)) :
    rawLists (xs ++ ys) = rawLists xs ++ rawLists ys := by
  simp [rawLists]

private theorem delimit_rawTuple_elem (a : ℕ) (r : List Bool) :
    delimit (List.replicate a true ++ false :: r) =
      List.replicate (2 * a) true ++ sep ++ delimit r := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    change [true, true] ++ delimit (List.replicate a true ++ false :: r) = _
    rw [ih, show 2 * (a + 1) = (2 * a + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp [List.append_assoc]

private theorem rawLists_pair (a b : ℕ) :
    rawLists [[a, b]] =
      List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ endS := by
  simp only [rawLists, List.map_singleton, List.flatten_singleton, rawTuple, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [delimit_rawTuple_elem, delimit_rawTuple_elem]
  simp [delimit, endS, sep, List.append_assoc]

private theorem rawLists_triple (a b c : ℕ) :
    rawLists [[a, b, c]] =
      List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
      List.replicate (2 * c) true ++ endS := by
  simp only [rawLists, List.map_singleton, List.flatten_singleton, rawTuple, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [delimit_rawTuple_elem, delimit_rawTuple_elem, delimit_rawTuple_elem]
  simp [delimit, endS, sep, List.append_assoc]

private theorem rawLists_quad (a b c d : ℕ) :
    rawLists [[a, b, c, d]] =
      List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
      List.replicate (2 * c) true ++ sep ++ List.replicate (2 * d) true ++ endS := by
  simp only [rawLists, List.map_singleton, List.flatten_singleton, rawTuple, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [delimit_rawTuple_elem, delimit_rawTuple_elem, delimit_rawTuple_elem, delimit_rawTuple_elem]
  simp [delimit, endS, sep, List.append_assoc]

private theorem rawLists_single_range (len start : ℕ) :
    delimit (rawTuple (List.range' start len)) =
      ((List.range' start len).flatMap fun a =>
        List.replicate (2 * a) true ++ sep) ++ [false] := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    rw [List.range'_succ, rawTuple, List.flatMap_cons, List.flatMap_cons, List.append_assoc]
    change delimit (List.replicate start true ++ false ::
      rawTuple (List.range' (start + 1) len)) = _
    rw [delimit_rawTuple_elem, ih]
    simp [List.append_assoc]

-- Decomposition of `gjmpSubsets` into the exact blocks emitted by `subsetsProg`.
private def subA (n m k : ℕ) : List (List ℕ) :=
  (List.range 3).flatMap fun r => (List.range n).map fun v =>
    [vA n m k r v, if k = 0 then sVtx v else vG n m (k - 1) r v]

private def subB1 (n m k : ℕ) : List (List ℕ) :=
  (List.range 3).map fun r => [vB1 n m k r, sEdge n m r k]

private def subB2 (n m k : ℕ) : List (List ℕ) :=
  (List.range 3).map fun r => [vB2 n m k r, sEdge n m r k]

private def subG (n m k u v : ℕ) : List (List ℕ) :=
  (List.range 3).flatMap fun r => (List.range n).map fun w =>
    vG n m k r w ::
      if w = u then [vA n m k r w, vB1 n m k r]
      else if w = v then [vA n m k r w, vB2 n m k r]
      else [vA n m k r w]

private def subD1 (n m k u : ℕ) : List (List ℕ) :=
  (List.range 3).map fun r => [vD1 n m k r, vG n m k r u]

private def subD2 (n m k v : ℕ) : List (List ℕ) :=
  (List.range 3).map fun r => [vD2 n m k r, vG n m k r v]

private def layerSubsets (n m k u v : ℕ) : List (List ℕ) :=
  subA n m k ++ subB1 n m k ++ subB2 n m k ++ subG n m k u v ++ subD1 n m k u ++ subD2 n m k v

private def subE (n m : ℕ) : List (List ℕ) :=
  (List.range 3).flatMap fun r => (List.range n).map fun v => [vE n m r v, vG n m (m - 1) r v]

private def subTV (n m : ℕ) : List (List ℕ) :=
  (List.range n).map fun v => [tVtx n m v, vE n m 0 v, vE n m 1 v, vE n m 2 v]

private def subTE (n m : ℕ) : List (List ℕ) :=
  (List.range 3).flatMap fun r => (List.range m).map fun k =>
    [tEdge n m r k, vD1 n m k r, vD2 n m k r]

private theorem range'_mul_split (s a b : ℕ) :
    List.range' s (a * b) = (List.range a).flatMap fun i => List.range' (s + i * b) b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, ← List.range'_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, Nat.one_mul]

private theorem gjmpSubsets_colPreds_eq {n : ℕ} {es : List (ℕ × ℕ)} :
    gjmpSubsets (colK n es.length) (colBSink n es.length) (colPreds n es) =
      ((List.range es.length).flatMap fun k =>
        layerSubsets n es.length k (es.getD k (0, 0)).1 (es.getD k (0, 0)).2) ++
      subE n es.length ++ subTV n es.length ++ subTE n es.length ++
      [List.range (colBSink n es.length)] := by
  set m := es.length
  unfold gjmpSubsets
  congr 1
  have h1 : colBSink n m = m * layerSz n + (3 * n + (n + 3 * m)) := by
    simp [colBSink, colBEnd, colK]; omega
  rw [h1, ← List.range'_append, ← List.range'_append, ← List.range'_append,
    List.map_append, List.map_append, List.map_append]
  simp only [Nat.one_mul]
  have hlayers : (List.range' (colK n m) (m * layerSz n)).map (fun x => x :: colPreds n es x) =
      (List.range m).flatMap fun k =>
        layerSubsets n m k (es.getD k (0, 0)).1 (es.getD k (0, 0)).2 := by
    rw [range'_mul_split, List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    have hL : layerSz n = 3 * n + (3 + (3 + (3 * n + (3 + 3)))) := by unfold layerSz; omega
    change (List.range' (layerBase n m k) (layerSz n)).map _ = _
    rw [hL, ← List.range'_append, ← List.range'_append, ← List.range'_append, ← List.range'_append,
      ← List.range'_append, List.map_append, List.map_append, List.map_append, List.map_append,
      List.map_append]
    simp only [layerSubsets, List.append_assoc, Nat.one_mul]
    congr 1
    · rw [range'_mul_split, List.map_flatMap]
      refine List.flatMap_congr fun r hr => ?_
      rw [List.mem_range] at hr
      rw [List.range'_eq_map_range, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      rw [List.mem_range] at hv
      change vA n m k r v :: colPreds n es (vA n m k r v) = _
      rw [colPreds_vA hk hr hv]
      split_ifs <;> rfl
    · congr 1
      · rw [List.range'_eq_map_range, List.map_map]
        refine List.map_congr_left fun r hr => ?_
        rw [List.mem_range] at hr
        change vB1 n m k r :: colPreds n es (vB1 n m k r) = _
        rw [colPreds_vB1 hk hr]
      · congr 1
        · rw [List.range'_eq_map_range, List.map_map]
          refine List.map_congr_left fun r hr => ?_
          rw [List.mem_range] at hr
          change vB2 n m k r :: colPreds n es (vB2 n m k r) = _
          rw [colPreds_vB2 hk hr]
        · congr 1
          · rw [range'_mul_split, List.map_flatMap]
            refine List.flatMap_congr fun r hr => ?_
            rw [List.mem_range] at hr
            rw [List.range'_eq_map_range, List.map_map]
            refine List.map_congr_left fun w hw => ?_
            rw [List.mem_range] at hw
            have hidx : layerBase n m k + 3 * n + 3 + 3 + r * n + w = vG n m k r w := by
              unfold vG; omega
            change (layerBase n m k + 3 * n + 3 + 3 + r * n + w) ::
              colPreds n es (layerBase n m k + 3 * n + 3 + 3 + r * n + w) = _
            rw [hidx, colPreds_vG hk hr hw]
          · congr 1
            · rw [List.range'_eq_map_range, List.map_map]
              refine List.map_congr_left fun r hr => ?_
              rw [List.mem_range] at hr
              have hidx : layerBase n m k + 3 * n + 3 + 3 + 3 * n + r = vD1 n m k r := by
                unfold vD1; omega
              change (layerBase n m k + 3 * n + 3 + 3 + 3 * n + r) ::
                colPreds n es (layerBase n m k + 3 * n + 3 + 3 + 3 * n + r) = _
              rw [hidx, colPreds_vD1 hk hr]
            · rw [List.range'_eq_map_range, List.map_map]
              refine List.map_congr_left fun r hr => ?_
              rw [List.mem_range] at hr
              have hidx : layerBase n m k + 3 * n + 3 + 3 + 3 * n + 3 + r = vD2 n m k r := by
                unfold vD2; omega
              change (layerBase n m k + 3 * n + 3 + 3 + 3 * n + 3 + r) ::
                colPreds n es (layerBase n m k + 3 * n + 3 + 3 + 3 * n + 3 + r) = _
              rw [hidx, colPreds_vD2 hk hr]
  have hE : (List.range' (colK n m + m * layerSz n) (3 * n)).map (fun x => x :: colPreds n es x) =
      subE n m := by
    change (List.range' (colBEnd n m) (3 * n)).map _ = _
    rw [range'_mul_split, List.map_flatMap]
    refine List.flatMap_congr fun r hr => ?_
    rw [List.mem_range] at hr
    rw [List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    rw [List.mem_range] at hv
    change vE n m r v :: colPreds n es (vE n m r v) = _
    rw [colPreds_vE hr hv]
  have hTV : (List.range' (colK n m + m * layerSz n + 3 * n) n).map
      (fun x => x :: colPreds n es x) = subTV n m := by
    change (List.range' (colBSink n m) n).map _ = _
    rw [List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    rw [List.mem_range] at hv
    change tVtx n m v :: colPreds n es (tVtx n m v) = _
    rw [colPreds_tVtx hv]
  have hTE : (List.range' (colK n m + m * layerSz n + 3 * n + n) (3 * m)).map
      (fun x => x :: colPreds n es x) = subTE n m := by
    change (List.range' (colBSink n m + n) (3 * m)).map _ = _
    rw [range'_mul_split, List.map_flatMap]
    refine List.flatMap_congr fun r hr => ?_
    rw [List.mem_range] at hr
    rw [List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    change tEdge n m r k :: colPreds n es (tEdge n m r k) = _
    rw [colPreds_tEdge hr hk]
  rw [hlayers, hE, hTV, hTE]
  simp only [List.append_assoc]

-- Program 2: emit `rawLists (gjmpSubsets (colK n m) (colBSink n m) (colPreds n es))`,
-- split into 4 short chunks so indexed lookup stays shallow.
private def subsetsP1 : List Instr :=
  [ -- 0..1: rBase := K = n + 3 * m
    .addTo rN rBase 1 1, .addTo rM rBase 3 2,
    -- 2..6: edge loop header, read (u, v) from rEs
    .brZero rEs 101 3, .clear rU 4,
    .readUnary rU 5, .clear rV 6,
    .readUnary rV 7,
    -- 7..23: subA
    .clear rX1 8, .addTo rBase rX1 1 9,
    .clear rX2 10, .addTo rPrevG rX2 1 11,
    .clear rCol 12, .addConst rCol 3 13,
    .decOrJump rCol 24 14, .addTo rN rW 1 15,
    .decOrJump rW 22 16, .copyOut rX1 u1 17,
    .emitLit sep 18, .copyOut rX2 u1 19,
    .emitLit endS 20, .addConst rX1 1 21,
    .addConst rX2 1 15, .brZero rK 23 13,
    .clear rX2 13,
    -- 24..34: subB1
    .clear rX2 25, .addTo rN rX2 1 26,
    .addTo rK rX2 1 27, .addConst rCol 3 28,
    .decOrJump rCol 35 29, .copyOut rX1 u1 30,
    .emitLit sep 31, .copyOut rX2 u1 32,
    .emitLit endS 33, .addConst rX1 1 34,
    .addTo rM rX2 1 28,
    -- 35..45: subB2
    .clear rX2 36, .addTo rN rX2 1 37,
    .addTo rK rX2 1 38, .addConst rCol 3 39,
    .decOrJump rCol 46 40, .copyOut rX1 u1 41,
    .emitLit sep 42, .copyOut rX2 u1 43,
    .emitLit endS 44, .addConst rX1 1 45,
    .addTo rM rX2 1 39 ]

private def subsetsP2 : List Instr :=
  [ -- 46..75: subG
    .clear rPrevG 47, .addTo rX1 rPrevG 1 48,
    .clear rX2 49, .addTo rBase rX2 1 50,
    .addTo rN rBase 3 51, .addConst rCol 3 52,
    .decOrJump rCol 76 53, .addTo rN rW 1 54,
    .clear rDu 55, .addTo rU rDu 1 56,
    .addConst rDu 1 57, .clear rDv 58,
    .addTo rV rDv 1 59, .addConst rDv 1 60,
    .decOrJump rW 75 61, .copyOut rX1 u1 62,
    .emitLit sep 63, .copyOut rX2 u1 64,
    .brOne rDu 65 67, .emitLit sep 66,
    .copyOut rBase u1 70, .brOne rDv 68 70,
    .emitLit (sep ++ u1 ++ u1 ++ u1) 69, .copyOut rBase u1 70,
    .emitLit endS 71, .addConst rX1 1 72,
    .addConst rX2 1 73, .decOrJump rDu 74 74,
    .decOrJump rDv 60 60, .addConst rBase 1 52,
    -- 76..86: subD1
    .clear rX2 77, .addTo rPrevG rX2 1 78,
    .addTo rU rX2 1 79, .addConst rCol 3 80,
    .decOrJump rCol 87 81, .copyOut rX1 u1 82,
    .emitLit sep 83, .copyOut rX2 u1 84,
    .emitLit endS 85, .addConst rX1 1 86,
    .addTo rN rX2 1 80,
    -- 87..97: subD2
    .clear rX2 88, .addTo rPrevG rX2 1 89,
    .addTo rV rX2 1 90, .addConst rCol 3 91,
    .decOrJump rCol 98 92, .copyOut rX1 u1 93,
    .emitLit sep 94, .copyOut rX2 u1 95,
    .emitLit endS 96, .addConst rX1 1 97,
    .addTo rN rX2 1 91,
    -- 98..100: update rBase := rX1, rK += 1, loop to 2
    .clear rBase 99, .addTo rX1 rBase 1 100,
    .addConst rK 1 2 ]

private def subsetsP3 : List Instr :=
  [ -- 101..112: subE
    .clear rX1 102, .addTo rBase rX1 1 103,
    .clear rX2 104, .addTo rPrevG rX2 1 105,
    .addTo rN rW 3 106, .decOrJump rW 113 107,
    .copyOut rX1 u1 108, .emitLit sep 109,
    .copyOut rX2 u1 110, .emitLit endS 111,
    .addConst rX1 1 112, .addConst rX2 1 106,
    -- 113..138: subTV
    .clear rPrevG 114, .addTo rBase rPrevG 1 115,
    .clear rBase 116, .addTo rX1 rBase 1 117,
    .clear rX2 118, .addTo rPrevG rX2 1 119,
    .clear rDu 120, .addTo rPrevG rDu 1 121,
    .addTo rN rDu 1 122, .clear rDv 123,
    .addTo rPrevG rDv 1 124, .addTo rN rDv 2 125,
    .addTo rN rW 1 126, .decOrJump rW 139 127,
    .copyOut rX1 u1 128, .emitLit sep 129,
    .copyOut rX2 u1 130, .emitLit sep 131,
    .copyOut rDu u1 132, .emitLit sep 133,
    .copyOut rDv u1 134, .emitLit endS 135,
    .addConst rX1 1 136, .addConst rX2 1 137,
    .addConst rDu 1 138, .addConst rDv 1 126 ]

private def subsetsP4 : List Instr :=
  [ -- 139..158: subTE
    .clear rDu 140, .addTo rN rDu 7 141,
    .addTo rM rDu 3 142, .addConst rDu 6 143,
    .addConst rCol 3 144, .decOrJump rCol 159 145,
    .clear rX2 146, .addTo rDu rX2 1 147,
    .addTo rM rW 1 148, .decOrJump rW 158 149,
    .copyOut rX1 u1 150, .emitLit sep 151,
    .copyOut rX2 u1 152, .emitLit (sep ++ u1 ++ u1 ++ u1) 153,
    .copyOut rX2 u1 154, .emitLit endS 155,
    .addConst rX1 1 156, .addTo rN rX2 6 157,
    .addConst rX2 12 148, .addConst rDu 1 144,
    -- 159..166: X_clean
    .clear rX1 160, .addTo rBase rW 1 161,
    .decOrJump rW 165 162, .copyOut rX1 u1 163,
    .emitLit sep 164, .addConst rX1 1 161,
    .emitLit [false] 166, .halt ]

private def subsetsProg : List Instr :=
  subsetsP1 ++ subsetsP2 ++ subsetsP3 ++ subsetsP4

private theorem subsetsP1_len : subsetsP1.length = 46 := rfl
private theorem subsetsP2_len : subsetsP2.length = 55 := rfl
private theorem subsetsP3_len : subsetsP3.length = 38 := rfl
private theorem subsetsP4_len : subsetsP4.length = 28 := rfl

private theorem subsetsProg_len : subsetsProg.length = 167 := by
  simp [subsetsProg, subsetsP1_len, subsetsP2_len, subsetsP3_len, subsetsP4_len]

private theorem subsetsProg_lt {p : ℕ} (hp : p < 167) : p < subsetsProg.length := by
  rw [subsetsProg_len]; exact hp

private theorem subsetsProg_get1 {p : ℕ} (hp : p < 46) :
    subsetsProg[p]'(subsetsProg_lt (by omega)) =
      subsetsP1[p]'(by rw [subsetsP1_len]; exact hp) := by
  simp only [subsetsProg, List.append_assoc]
  rw [List.getElem_append_left (by rw [subsetsP1_len]; exact hp)]

private theorem subsetsProg_get2 {p : ℕ} (h1 : 46 ≤ p) (h2 : p < 101) :
    subsetsProg[p]'(subsetsProg_lt (by omega)) =
      subsetsP2[p - 46]'(by rw [subsetsP2_len]; omega) := by
  simp only [subsetsProg, List.append_assoc]
  rw [List.getElem_append_right (by rw [subsetsP1_len]; omega),
    List.getElem_append_left (by rw [subsetsP1_len, subsetsP2_len]; omega)]
  simp [subsetsP1_len]

private theorem subsetsProg_get3 {p : ℕ} (h1 : 101 ≤ p) (h2 : p < 139) :
    subsetsProg[p]'(subsetsProg_lt (by omega)) =
      subsetsP3[p - 101]'(by rw [subsetsP3_len]; omega) := by
  simp only [subsetsProg, List.append_assoc]
  rw [List.getElem_append_right (by rw [subsetsP1_len]; omega),
    List.getElem_append_right (by rw [subsetsP1_len, subsetsP2_len]; omega),
    List.getElem_append_left (by rw [subsetsP1_len, subsetsP2_len, subsetsP3_len]; omega)]
  simp [subsetsP1_len, subsetsP2_len, Nat.sub_sub]

private theorem subsetsProg_get4 {p : ℕ} (h1 : 139 ≤ p) (h2 : p < 167) :
    subsetsProg[p]'(subsetsProg_lt (by omega)) =
      subsetsP4[p - 139]'(by rw [subsetsP4_len]; omega) := by
  simp only [subsetsProg, List.append_assoc]
  rw [List.getElem_append_right (by rw [subsetsP1_len]; omega),
    List.getElem_append_right (by rw [subsetsP1_len, subsetsP2_len]; omega),
    List.getElem_append_right (by rw [subsetsP1_len, subsetsP2_len, subsetsP3_len]; omega)]
  simp [subsetsP1_len, subsetsP2_len, subsetsP3_len, Nat.sub_sub]

private theorem sp_get {p : ℕ} {ins : Instr} (hp : p < 167)
    (h : (if h1 : p < 46 then subsetsP1[p]'(by rw [subsetsP1_len]; exact h1)
      else if h2 : p < 101 then subsetsP2[p - 46]'(by rw [subsetsP2_len]; omega)
      else if h3 : p < 139 then subsetsP3[p - 101]'(by rw [subsetsP3_len]; omega)
      else subsetsP4[p - 139]'(by rw [subsetsP4_len]; omega)) = ins) :
    subsetsProg[p]'(subsetsProg_lt hp) = ins := by
  by_cases h1 : p < 46
  · rw [subsetsProg_get1 h1]; simpa [h1] using h
  · by_cases h2 : p < 101
    · rw [subsetsProg_get2 (by omega) h2]; simpa [h1, h2] using h
    · by_cases h3 : p < 139
      · rw [subsetsProg_get3 (by omega) h3]; simpa [h1, h2, h3] using h
      · rw [subsetsProg_get4 (by omega) hp]; simpa [h1, h2, h3] using h

attribute [irreducible] subsetsProg

-- Reusable pair-loop simulation lemmas for `subsetsProg`.
private theorem run_pairLoop_const {p0 p1 p2 p3 p4 p5 p6 pExit : ℕ} {rCnt : Reg}
    (hp0 : p0 < subsetsProg.length) (hp1 : p1 < subsetsProg.length)
    (hp2 : p2 < subsetsProg.length) (hp3 : p3 < subsetsProg.length)
    (hp4 : p4 < subsetsProg.length) (hp5 : p5 < subsetsProg.length)
    (hp6 : p6 < subsetsProg.length)
    (h0i : subsetsProg[p0] = .decOrJump rCnt pExit p1)
    (h1i : subsetsProg[p1] = .copyOut rX1 u1 p2)
    (h2i : subsetsProg[p2] = .emitLit sep p3)
    (h3i : subsetsProg[p3] = .copyOut rX2 u1 p4)
    (h4i : subsetsProg[p4] = .emitLit endS p5)
    (h5i : subsetsProg[p5] = .addConst rX1 1 p6)
    (h6i : subsetsProg[p6] = .addConst rX2 1 p0)
    (hn1 : rCnt ≠ rX1) (hn2 : rCnt ≠ rX2) (hn3 : rCnt ≠ rDone)
    (len a b : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hc : rg rCnt = List.replicate len true) (ha : rg rX1 = List.replicate a true)
    (hb : rg rX2 = List.replicate b true) (hd : rg rDone = []) :
    ∃ t ≤ len * (a + b + 2 * len + 7) + 1,
      Runs subsetsProg t (mkState p0 rg o)
        (mkState pExit (Function.update (Function.update (Function.update rg rCnt [])
          rX1 (List.replicate (a + len) true)) rX2 (List.replicate (b + len) true))
          (o ++ rawLists ((List.range len).map fun i => [a + i, b + i]))) := by
  induction len generalizing a b rg o with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have h := runs_decOrJump_zero hp0 h0i rg (by simpa using hc) o
    have hreg : Function.update (Function.update (Function.update rg rCnt [])
        rX1 (List.replicate (a + 0) true)) rX2 (List.replicate (b + 0) true) = rg := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [hb]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, ha]
        · by_cases h3 : i = rCnt
          · subst h3; simp [h1, h2, hc]
          · simp [h1, h2, h3]
    rw [hreg]; simpa [rawLists] using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ hp0 h0i rg (b := true) (tl := List.replicate len true)
      (by simpa [List.replicate_succ] using hc) o
    set rg1 := Function.update rg rCnt (List.replicate len true)
    have s2 := runs_copyOut hp1 h1i (by decide) rg1 (a := a)
      (by simp [rg1, ha, Ne.symm hn1]) (by simp [rg1, hd, Ne.symm hn3]) o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit hp2 h2i rg1 (o ++ List.replicate (2 * a) true)
    have s4 := runs_copyOut hp3 h3i (by decide) rg1 (a := b)
      (by simp [rg1, hb, Ne.symm hn2]) (by simp [rg1, hd, Ne.symm hn3])
      (o ++ List.replicate (2 * a) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s4
    have s5 := runs_emitLit hp4 h4i rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true)
    set o1 := o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ endS
    have s6 := runs_addConst hp5 h5i rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    have s7 := runs_addConst hp6 h6i rg2 o1
    set rg3 := Function.update rg2 rX2 (List.replicate 1 true ++ rg2 rX2)
    have hrg3c : rg3 rCnt = List.replicate len true := by simp [rg3, rg2, rg1, hn1, hn2]
    have hrg3x1 : rg3 rX1 = List.replicate (a + 1) true := by
      simp [rg3, rg2, rg1, ha, Ne.symm hn1, show rX1 ≠ rX2 by decide, List.replicate_succ]
    have hrg3x2 : rg3 rX2 = List.replicate (b + 1) true := by
      simp [rg3, rg2, rg1, hb, Ne.symm hn2, show rX2 ≠ rX1 by decide, List.replicate_succ]
    have hrg3d : rg3 rDone = [] := by
      simp [rg3, rg2, rg1, hd, Ne.symm hn3, show rDone ≠ rX1 by decide, show rDone ≠ rX2 by decide]
    obtain ⟨t', ht', s8⟩ := ih (a + 1) (b + 1) rg3 o1 hrg3c hrg3x1 hrg3x2 hrg3d
    have hreg : Function.update (Function.update (Function.update rg3 rCnt [])
        rX1 (List.replicate (a + 1 + len) true)) rX2 (List.replicate (b + 1 + len) true) =
        Function.update (Function.update (Function.update rg rCnt [])
          rX1 (List.replicate (a + (len + 1)) true)) rX2 (List.replicate (b + (len + 1)) true) := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [show b + 1 + len = b + (len + 1) by omega]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, show a + 1 + len = a + (len + 1) by omega]
        · by_cases h3 : i = rCnt
          · subst h3; simp [h1, h2]
          · simp [rg3, rg2, rg1, h1, h2, h3]
    rw [hreg] at s8
    have hout : o1 ++ rawLists ((List.range len).map fun i => [a + 1 + i, b + 1 + i]) =
        o ++ rawLists ((List.range (len + 1)).map fun i => [a + i, b + i]) := by
      have ho1 : o1 = o ++ rawLists [[a, b]] := by simp [o1, rawLists_pair, List.append_assoc]
      rw [ho1, List.append_assoc, ← rawLists_append, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 2
      simp only [List.singleton_append]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, show a + 1 + i = a + (i + 1) by omega,
        show b + 1 + i = b + (i + 1) by omega]
    rw [hout] at s8
    refine ⟨1 + (a + 1) + 1 + (b + 1) + 1 + 1 + 1 + t', ?_,
      ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8⟩
    have : len * (a + 1 + (b + 1) + 2 * len + 7) ≤ len * (a + b + 2 * (len + 1) + 7) := by
      apply Nat.mul_le_mul_left; omega
    rw [Nat.succ_mul]; omega

private theorem run_pairLoop_step {p0 p1 p2 p3 p4 p5 p6 pExit : ℕ} {rCnt rStep : Reg}
    (hp0 : p0 < subsetsProg.length) (hp1 : p1 < subsetsProg.length)
    (hp2 : p2 < subsetsProg.length) (hp3 : p3 < subsetsProg.length)
    (hp4 : p4 < subsetsProg.length) (hp5 : p5 < subsetsProg.length)
    (hp6 : p6 < subsetsProg.length)
    (h0i : subsetsProg[p0] = .decOrJump rCnt pExit p1)
    (h1i : subsetsProg[p1] = .copyOut rX1 u1 p2)
    (h2i : subsetsProg[p2] = .emitLit sep p3)
    (h3i : subsetsProg[p3] = .copyOut rX2 u1 p4)
    (h4i : subsetsProg[p4] = .emitLit endS p5)
    (h5i : subsetsProg[p5] = .addConst rX1 1 p6)
    (h6i : subsetsProg[p6] = .addTo rStep rX2 1 p0)
    (hn1 : rCnt ≠ rX1) (hn2 : rCnt ≠ rX2) (hn3 : rCnt ≠ rDone) (hn4 : rStep ≠ rCnt)
    (hn5 : rStep ≠ rX1) (hn6 : rStep ≠ rX2) (hn7 : rStep ≠ rDone)
    (len a b st : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hc : rg rCnt = List.replicate len true) (ha : rg rX1 = List.replicate a true)
    (hb : rg rX2 = List.replicate b true) (hs : rg rStep = List.replicate st true)
    (hd : rg rDone = []) :
    ∃ t ≤ len * (a + b + len * (st + 1) + st + 7) + 1,
      Runs subsetsProg t (mkState p0 rg o)
        (mkState pExit (Function.update (Function.update (Function.update rg rCnt [])
          rX1 (List.replicate (a + len) true)) rX2 (List.replicate (b + len * st) true))
          (o ++ rawLists ((List.range len).map fun i => [a + i, b + i * st]))) := by
  induction len generalizing a b rg o with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have h := runs_decOrJump_zero hp0 h0i rg (by simpa using hc) o
    have hreg : Function.update (Function.update (Function.update rg rCnt [])
        rX1 (List.replicate (a + 0) true)) rX2 (List.replicate (b + 0 * st) true) = rg := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [hb]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, ha]
        · by_cases h3 : i = rCnt
          · subst h3; simp [h1, h2, hc]
          · simp [h1, h2, h3]
    rw [hreg]; simpa [rawLists] using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ hp0 h0i rg (b := true) (tl := List.replicate len true)
      (by simpa [List.replicate_succ] using hc) o
    set rg1 := Function.update rg rCnt (List.replicate len true)
    have s2 := runs_copyOut hp1 h1i (by decide) rg1 (a := a)
      (by simp [rg1, ha, Ne.symm hn1]) (by simp [rg1, hd, Ne.symm hn3]) o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit hp2 h2i rg1 (o ++ List.replicate (2 * a) true)
    have s4 := runs_copyOut hp3 h3i (by decide) rg1 (a := b)
      (by simp [rg1, hb, Ne.symm hn2]) (by simp [rg1, hd, Ne.symm hn3])
      (o ++ List.replicate (2 * a) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s4
    have s5 := runs_emitLit hp4 h4i rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true)
    set o1 := o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ endS
    have s6 := runs_addConst hp5 h5i rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    have s7 := runs_addTo hp6 h6i hn7 (by decide) hn6 rg2 (a := st) (b := b)
      (by simp [rg2, rg1, hs, hn4, hn5])
      (by simp [rg2, rg1, hb, Ne.symm hn2, show rX2 ≠ rX1 by decide])
      (by simp [rg2, rg1, hd, Ne.symm hn3, show rDone ≠ rX1 by decide]) o1
    set rg3 := Function.update rg2 rX2 (List.replicate (b + 1 * st) true)
    have hrg3c : rg3 rCnt = List.replicate len true := by simp [rg3, rg2, rg1, hn1, hn2]
    have hrg3x1 : rg3 rX1 = List.replicate (a + 1) true := by
      simp [rg3, rg2, rg1, ha, Ne.symm hn1, show rX1 ≠ rX2 by decide, List.replicate_succ]
    have hrg3x2 : rg3 rX2 = List.replicate (b + st) true := by simp [rg3]
    have hrg3s : rg3 rStep = List.replicate st true := by simp [rg3, rg2, rg1, hs, hn4, hn5, hn6]
    have hrg3d : rg3 rDone = [] := by
      simp [rg3, rg2, rg1, hd, Ne.symm hn3, show rDone ≠ rX1 by decide, show rDone ≠ rX2 by decide]
    obtain ⟨t', ht', s8⟩ := ih (a + 1) (b + st) rg3 o1 hrg3c hrg3x1 hrg3x2 hrg3s hrg3d
    have hreg : Function.update (Function.update (Function.update rg3 rCnt [])
        rX1 (List.replicate (a + 1 + len) true)) rX2 (List.replicate (b + st + len * st) true) =
        Function.update (Function.update (Function.update rg rCnt [])
          rX1 (List.replicate (a + (len + 1)) true))
          rX2 (List.replicate (b + (len + 1) * st) true) := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [show b + st + len * st = b + (len + 1) * st by rw [Nat.succ_mul]; omega]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, show a + 1 + len = a + (len + 1) by omega]
        · by_cases h3 : i = rCnt
          · subst h3; simp [h1, h2]
          · simp [rg3, rg2, rg1, h1, h2, h3]
    rw [hreg] at s8
    have hout : o1 ++ rawLists ((List.range len).map fun i => [a + 1 + i, b + st + i * st]) =
        o ++ rawLists ((List.range (len + 1)).map fun i => [a + i, b + i * st]) := by
      have ho1 : o1 = o ++ rawLists [[a, b]] := by simp [o1, rawLists_pair, List.append_assoc]
      rw [ho1, List.append_assoc, ← rawLists_append, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 2
      simp only [List.singleton_append, Nat.add_zero, Nat.zero_mul]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, show a + 1 + i = a + (i + 1) by omega,
        show b + st + i * st = b + (i + 1) * st by rw [Nat.succ_mul]; omega]
    rw [hout] at s8
    refine ⟨1 + (a + 1) + 1 + (b + 1) + 1 + 1 + (st + 1) + t', ?_,
      ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8⟩
    have hmul : len * (a + 1 + (b + st) + len * (st + 1) + st + 7) ≤
        len * (a + b + (len + 1) * (st + 1) + st + 7) := by
      apply Nat.mul_le_mul_left
      rw [Nat.succ_mul]; omega
    have hle1 : a + b + st + 7 ≤ a + b + (len + 1) * (st + 1) + st + 7 := by omega
    rw [Nat.succ_mul]; omega

-- Inner loop of `subG` (pc = 60..74).
private theorem run_subGInner (len a b base du dv : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hw : rg rW = List.replicate len true) (ha : rg rX1 = List.replicate a true)
    (hb : rg rX2 = List.replicate b true) (hbase : rg rBase = List.replicate base true)
    (hdu : rg rDu = List.replicate du true) (hdv : rg rDv = List.replicate dv true)
    (hd : rg rDone = []) :
    ∃ t ≤ len * (a + b + base + 2 * len + 12) + 1,
      ∃ du' dv', Runs subsetsProg t (mkState 60 rg o)
        (mkState 75 (Function.update (Function.update (Function.update (Function.update
          (Function.update rg rW []) rX1 (List.replicate (a + len) true))
          rX2 (List.replicate (b + len) true)) rDu (List.replicate du' true))
          rDv (List.replicate dv' true))
          (o ++ rawLists ((List.range len).map fun i =>
            (a + i) :: if i + 1 = du then [b + i, base]
              else if i + 1 = dv then [b + i, base + 3] else [b + i]))) := by
  induction len generalizing a b du dv rg o with
  | zero =>
    refine ⟨1, by omega, du, dv, ?_⟩
    have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 60) (by omega) rfl)
      rg (by simpa using hw) o
    have hreg : Function.update (Function.update (Function.update (Function.update
        (Function.update rg rW []) rX1 (List.replicate (a + 0) true))
        rX2 (List.replicate (b + 0) true)) rDu (List.replicate du true))
        rDv (List.replicate dv true) = rg := by
      funext i
      by_cases h1 : i = rDv
      · subst h1; simp [hdv]
      · by_cases h2 : i = rDu
        · subst h2; simp [h1, hdu]
        · by_cases h3 : i = rX2
          · subst h3; simp [h1, h2, hb]
          · by_cases h4 : i = rX1
            · subst h4; simp [h1, h2, h3, ha]
            · by_cases h5 : i = rW
              · subst h5; simp [h1, h2, h3, h4, hw]
              · simp [h1, h2, h3, h4, h5]
    rw [hreg]; simpa [rawLists] using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 60) (by omega) rfl)
      rg (b := true) (tl := List.replicate len true) (by simpa [List.replicate_succ] using hw) o
    set rg1 := Function.update rg rW (List.replicate len true)
    have s2 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 61) (by omega) rfl)
      (by decide) rg1 (a := a) (by simp [rg1, ha, show rX1 ≠ rW by decide])
      (by simp [rg1, hd, show rDone ≠ rW by decide]) o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 62) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true)
    have s4 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 63) (by omega) rfl)
      (by decide) rg1 (a := b) (by simp [rg1, hb, show rX2 ≠ rW by decide])
      (by simp [rg1, hd, show rDone ≠ rW by decide]) (o ++ List.replicate (2 * a) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s4
    set o0 := o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true
    have hrg1base : rg1 rBase = List.replicate base true := by
      simp [rg1, hbase, show rBase ≠ rW by decide]
    have hrg1du : rg1 rDu = List.replicate du true := by simp [rg1, hdu, show rDu ≠ rW by decide]
    have hrg1dv : rg1 rDv = List.replicate dv true := by simp [rg1, hdv, show rDv ≠ rW by decide]
    have hrg1d : rg1 rDone = [] := by simp [rg1, hd, show rDone ≠ rW by decide]
    have hbr : ∃ tbr ≤ base + 4, Runs subsetsProg tbr (mkState 64 rg1 o0)
        (mkState 70 rg1 (o0 ++ (if 1 = du then sep ++ List.replicate (2 * base) true
          else if 1 = dv then sep ++ List.replicate (2 * (base + 3)) true else []))) := by
      have b1 := runs_brOne (subsetsProg_lt (by omega)) (sp_get (p := 64) (by omega) rfl) rg1 o0
      by_cases h1 : du = 1
      · have hcond : rg1 rDu = [true] ∨ rg1 rDu = [false] := Or.inl (by simp [hrg1du, h1])
        simp only [hcond, ite_true] at b1
        have b2 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 65) (by omega) rfl) rg1 o0
        have b3 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 66) (by omega) rfl)
          (by decide) rg1 (a := base) hrg1base hrg1d (o0 ++ sep)
        rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at b3
        refine ⟨1 + 1 + (base + 1), by omega, ?_⟩
        simp only [h1, ite_true]
        exact ((b1.trans b2).trans b3).eq_target
          (congrArg (mkState 70 rg1) (List.append_assoc o0 sep _))
      · have hcond : ¬(rg1 rDu = [true] ∨ rg1 rDu = [false]) := by
          rw [hrg1du]; rintro (h | h) <;>
            have := congrArg List.length h <;> simp at this <;> omega
        simp only [hcond, ite_false] at b1
        have b2 := runs_brOne (subsetsProg_lt (by omega)) (sp_get (p := 67) (by omega) rfl) rg1 o0
        by_cases h2 : dv = 1
        · have hcond2 : rg1 rDv = [true] ∨ rg1 rDv = [false] := Or.inl (by simp [hrg1dv, h2])
          simp only [hcond2, ite_true] at b2
          have b3 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 68) (by omega) rfl)
            rg1 o0
          have b4 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 69) (by omega) rfl)
            (by decide) rg1 (a := base) hrg1base hrg1d (o0 ++ (sep ++ u1 ++ u1 ++ u1))
          rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at b4
          have h3rep : o0 ++ (sep ++ List.replicate 2 true ++ List.replicate 2 true ++
              List.replicate 2 true) ++ List.replicate (2 * base) true =
              o0 ++ (sep ++ List.replicate (2 * (base + 3)) true) := by
            have h6 : sep ++ List.replicate 2 true ++ List.replicate 2 true ++
                List.replicate 2 true = sep ++ List.replicate 6 true := rfl
            rw [h6, List.append_assoc o0 (sep ++ List.replicate 6 true),
              List.append_assoc sep (List.replicate 6 true), ← List.replicate_add]
            exact congrArg (fun l => o0 ++ (sep ++ l))
              (congrArg (List.replicate · true) (by omega))
          rw [h3rep] at b4
          refine ⟨1 + 1 + 1 + (base + 1), by omega, ?_⟩
          split_ifs with h1' h2'
          · exact absurd h1'.symm h1
          · exact ((b1.trans b2).trans b3).trans b4
          · exact absurd h2.symm h2'
        · have hcond2 : ¬(rg1 rDv = [true] ∨ rg1 rDv = [false]) := by
            rw [hrg1dv]; rintro (h | h) <;>
              have := congrArg List.length h <;> simp at this <;> omega
          simp only [hcond2, ite_false] at b2
          refine ⟨1 + 1, by omega, ?_⟩
          simp only [Ne.symm h1, Ne.symm h2, ite_false, List.append_nil]
          exact b1.trans b2
    obtain ⟨tbr, htbr, sbr⟩ := hbr
    set o1 := o0 ++ (if 1 = du then sep ++ List.replicate (2 * base) true
      else if 1 = dv then sep ++ List.replicate (2 * (base + 3)) true else []) ++ endS
    have s5 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 70) (by omega) rfl) rg1
      (o0 ++ (if 1 = du then sep ++ List.replicate (2 * base) true
        else if 1 = dv then sep ++ List.replicate (2 * (base + 3)) true else []))
    have s6 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 71) (by omega) rfl) rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    have s7 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 72) (by omega) rfl) rg2 o1
    set rg3 := Function.update rg2 rX2 (List.replicate 1 true ++ rg2 rX2)
    have hrg3du : rg3 rDu = List.replicate du true := by
      simp [rg3, rg2, hrg1du, show rDu ≠ rX2 by decide, show rDu ≠ rX1 by decide]
    have hdecU : Runs subsetsProg 1 (mkState 73 rg3 o1)
        (mkState 74 (Function.update rg3 rDu (List.replicate (du - 1) true)) o1) := by
      cases du with
      | zero =>
        have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 73) (by omega) rfl)
          rg3 (by simpa using hrg3du) o1
        have heq : Function.update rg3 rDu (List.replicate 0 true) = rg3 := by
          funext i; by_cases hi : i = rDu
          · subst hi; simp [hrg3du]
          · simp [hi]
        rwa [heq]
      | succ d =>
        simpa using runs_decOrJump_succ (subsetsProg_lt (by omega))
          (sp_get (p := 73) (by omega) rfl) rg3 (b := true) (tl := List.replicate d true)
          (by simpa [List.replicate_succ] using hrg3du) o1
    set rg4 := Function.update rg3 rDu (List.replicate (du - 1) true)
    have hrg4dv : rg4 rDv = List.replicate dv true := by
      simp [rg4, rg3, rg2, hrg1dv, show rDv ≠ rDu by decide, show rDv ≠ rX2 by decide,
        show rDv ≠ rX1 by decide]
    have hdecV : Runs subsetsProg 1 (mkState 74 rg4 o1)
        (mkState 60 (Function.update rg4 rDv (List.replicate (dv - 1) true)) o1) := by
      cases dv with
      | zero =>
        have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 74) (by omega) rfl)
          rg4 (by simpa using hrg4dv) o1
        have heq : Function.update rg4 rDv (List.replicate 0 true) = rg4 := by
          funext i; by_cases hi : i = rDv
          · subst hi; simp [hrg4dv]
          · simp [hi]
        rwa [heq]
      | succ d =>
        simpa using runs_decOrJump_succ (subsetsProg_lt (by omega))
          (sp_get (p := 74) (by omega) rfl) rg4 (b := true) (tl := List.replicate d true)
          (by simpa [List.replicate_succ] using hrg4dv) o1
    set rg5 := Function.update rg4 rDv (List.replicate (dv - 1) true)
    obtain ⟨t', ht', du', dv', srec⟩ := ih (a + 1) (b + 1) (du - 1) (dv - 1) rg5 o1
      (by simp [rg5, rg4, rg3, rg2, rg1, show rW ≠ rDv by decide, show rW ≠ rDu by decide,
        show rW ≠ rX2 by decide, show rW ≠ rX1 by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, ha, List.replicate_succ, show rX1 ≠ rDv by decide,
        show rX1 ≠ rDu by decide, show rX1 ≠ rX2 by decide, show rX1 ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, hb, List.replicate_succ, show rX2 ≠ rDv by decide,
        show rX2 ≠ rDu by decide, show rX2 ≠ rX1 by decide, show rX2 ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, hrg1base, show rBase ≠ rDv by decide,
        show rBase ≠ rDu by decide,
        show rBase ≠ rX2 by decide, show rBase ≠ rX1 by decide])
      (by simp [rg5, rg4, show rDu ≠ rDv by decide]) (by simp [rg5])
      (by simp [rg5, rg4, rg3, rg2, hrg1d, show rDone ≠ rDv by decide, show rDone ≠ rDu by decide,
        show rDone ≠ rX2 by decide, show rDone ≠ rX1 by decide])
    have hreg : Function.update (Function.update (Function.update (Function.update
        (Function.update rg5 rW []) rX1 (List.replicate (a + 1 + len) true))
        rX2 (List.replicate (b + 1 + len) true)) rDu (List.replicate du' true))
        rDv (List.replicate dv' true) =
        Function.update (Function.update (Function.update (Function.update
          (Function.update rg rW []) rX1 (List.replicate (a + (len + 1)) true))
          rX2 (List.replicate (b + (len + 1)) true)) rDu (List.replicate du' true))
          rDv (List.replicate dv' true) := by
      funext i
      by_cases h1 : i = rDv
      · subst h1; simp
      · by_cases h2 : i = rDu
        · subst h2; simp [h1]
        · by_cases h3 : i = rX2
          · subst h3; simp [h1, h2, show b + 1 + len = b + (len + 1) by omega]
          · by_cases h4 : i = rX1
            · subst h4; simp [h1, h2, h3, show a + 1 + len = a + (len + 1) by omega]
            · by_cases h5 : i = rW
              · subst h5; simp [h1, h2, h3, h4]
              · simp [rg5, rg4, rg3, rg2, rg1, h1, h2, h3, h4, h5]
    rw [hreg] at srec
    have ho1 : o1 = o ++ rawLists [a :: if 1 = du then [b, base]
        else if 1 = dv then [b, base + 3] else [b]] := by
      unfold o1 o0
      split_ifs with h1 h2
      · rw [rawLists_triple]; simp [List.append_assoc]
      · rw [rawLists_triple]; simp [List.append_assoc]
      · rw [rawLists_pair]; simp [List.append_assoc]
    have hout : o1 ++ rawLists ((List.range len).map fun i =>
        (a + 1 + i) :: if i + 1 = du - 1 then [b + 1 + i, base]
          else if i + 1 = dv - 1 then [b + 1 + i, base + 3] else [b + 1 + i]) =
        o ++ rawLists ((List.range (len + 1)).map fun i =>
          (a + i) :: if i + 1 = du then [b + i, base]
            else if i + 1 = dv then [b + i, base + 3] else [b + i]) := by
      rw [ho1, List.append_assoc, ← rawLists_append, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 2
      simp only [List.singleton_append, Nat.add_zero, Nat.zero_add]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      have hiu : (i + 1 = du - 1) ↔ (i + 1 + 1 = du) := by omega
      have hiv : (i + 1 = dv - 1) ↔ (i + 1 + 1 = dv) := by omega
      simp only [hiu, hiv, show a + 1 + i = a + (i + 1) by omega,
        show b + 1 + i = b + (i + 1) by omega]
    rw [hout] at srec
    refine ⟨1 + (a + 1) + 1 + (b + 1) + tbr + 1 + 1 + 1 + 1 + 1 + t', ?_, du', dv',
      ((((((((((s1.trans s2).trans s3).trans s4).trans sbr).trans s5).trans s6).trans s7).trans
        hdecU).trans hdecV).trans srec)⟩
    have : len * (a + 1 + (b + 1) + base + 2 * len + 12) ≤
        len * (a + b + base + 2 * (len + 1) + 12) := by
      apply Nat.mul_le_mul_left; omega
    rw [Nat.succ_mul]; omega

-- Loop for `subTV` (pc = 126..138).
private theorem run_subTVLoop (len a b c d : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hw : rg rW = List.replicate len true) (ha : rg rX1 = List.replicate a true)
    (hb : rg rX2 = List.replicate b true) (hc : rg rDu = List.replicate c true)
    (hd' : rg rDv = List.replicate d true) (hd : rg rDone = []) :
    ∃ t ≤ len * (a + b + c + d + 4 * len + 13) + 1,
      Runs subsetsProg t (mkState 126 rg o)
        (mkState 139 (Function.update (Function.update (Function.update (Function.update
          (Function.update rg rW []) rX1 (List.replicate (a + len) true))
          rX2 (List.replicate (b + len) true)) rDu (List.replicate (c + len) true))
          rDv (List.replicate (d + len) true))
          (o ++ rawLists ((List.range len).map fun i => [a + i, b + i, c + i, d + i]))) := by
  induction len generalizing a b c d rg o with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 126) (by omega) rfl)
      rg (by simpa using hw) o
    have hreg : Function.update (Function.update (Function.update (Function.update
        (Function.update rg rW []) rX1 (List.replicate (a + 0) true))
        rX2 (List.replicate (b + 0) true)) rDu (List.replicate (c + 0) true))
        rDv (List.replicate (d + 0) true) = rg := by
      funext i
      by_cases h1 : i = rDv
      · subst h1; simp [hd']
      · by_cases h2 : i = rDu
        · subst h2; simp [h1, hc]
        · by_cases h3 : i = rX2
          · subst h3; simp [h1, h2, hb]
          · by_cases h4 : i = rX1
            · subst h4; simp [h1, h2, h3, ha]
            · by_cases h5 : i = rW
              · subst h5; simp [h1, h2, h3, h4, hw]
              · simp [h1, h2, h3, h4, h5]
    rw [hreg]; simpa [rawLists] using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 126) (by omega) rfl)
      rg (b := true) (tl := List.replicate len true) (by simpa [List.replicate_succ] using hw) o
    set rg1 := Function.update rg rW (List.replicate len true)
    have hrg1d : rg1 rDone = [] := by simp [rg1, hd, show rDone ≠ rW by decide]
    have s2 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 127) (by omega) rfl)
      (by decide) rg1 (a := a) (by simp [rg1, ha, show rX1 ≠ rW by decide]) hrg1d o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 128) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true)
    have s4 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 129) (by omega) rfl)
      (by decide) rg1 (a := b) (by simp [rg1, hb, show rX2 ≠ rW by decide]) hrg1d
      (o ++ List.replicate (2 * a) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s4
    have s5 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 130) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true)
    have s6 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 131) (by omega) rfl)
      (by decide) rg1 (a := c) (by simp [rg1, hc, show rDu ≠ rW by decide]) hrg1d
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s6
    have s7 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 132) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
        List.replicate (2 * c) true)
    have s8 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 133) (by omega) rfl)
      (by decide) rg1 (a := d) (by simp [rg1, hd', show rDv ≠ rW by decide]) hrg1d
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
        List.replicate (2 * c) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s8
    have s9 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 134) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
        List.replicate (2 * c) true ++ sep ++ List.replicate (2 * d) true)
    set o1 := o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++ sep ++
      List.replicate (2 * c) true ++ sep ++ List.replicate (2 * d) true ++ endS
    have s10 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 135) (by omega) rfl) rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    have s11 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 136) (by omega) rfl) rg2 o1
    set rg3 := Function.update rg2 rX2 (List.replicate 1 true ++ rg2 rX2)
    have s12 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 137) (by omega) rfl) rg3 o1
    set rg4 := Function.update rg3 rDu (List.replicate 1 true ++ rg3 rDu)
    have s13 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 138) (by omega) rfl) rg4 o1
    set rg5 := Function.update rg4 rDv (List.replicate 1 true ++ rg4 rDv)
    obtain ⟨t', ht', srec⟩ := ih (a + 1) (b + 1) (c + 1) (d + 1) rg5 o1
      (by simp [rg5, rg4, rg3, rg2, rg1, show rW ≠ rDv by decide, show rW ≠ rDu by decide,
        show rW ≠ rX2 by decide, show rW ≠ rX1 by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, ha, List.replicate_succ, show rX1 ≠ rDv by decide,
        show rX1 ≠ rDu by decide, show rX1 ≠ rX2 by decide, show rX1 ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, hb, List.replicate_succ, show rX2 ≠ rDv by decide,
        show rX2 ≠ rDu by decide, show rX2 ≠ rX1 by decide, show rX2 ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, hc, List.replicate_succ, show rDu ≠ rDv by decide,
        show rDu ≠ rX2 by decide, show rDu ≠ rX1 by decide, show rDu ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, rg1, hd', List.replicate_succ, show rDv ≠ rDu by decide,
        show rDv ≠ rX2 by decide, show rDv ≠ rX1 by decide, show rDv ≠ rW by decide])
      (by simp [rg5, rg4, rg3, rg2, hrg1d, show rDone ≠ rDv by decide, show rDone ≠ rDu by decide,
        show rDone ≠ rX2 by decide, show rDone ≠ rX1 by decide])
    have hreg : Function.update (Function.update (Function.update (Function.update
        (Function.update rg5 rW []) rX1 (List.replicate (a + 1 + len) true))
        rX2 (List.replicate (b + 1 + len) true)) rDu (List.replicate (c + 1 + len) true))
        rDv (List.replicate (d + 1 + len) true) =
        Function.update (Function.update (Function.update (Function.update
          (Function.update rg rW []) rX1 (List.replicate (a + (len + 1)) true))
          rX2 (List.replicate (b + (len + 1)) true)) rDu (List.replicate (c + (len + 1)) true))
          rDv (List.replicate (d + (len + 1)) true) := by
      funext i
      by_cases h1 : i = rDv
      · subst h1; simp [show d + 1 + len = d + (len + 1) by omega]
      · by_cases h2 : i = rDu
        · subst h2; simp [h1, show c + 1 + len = c + (len + 1) by omega]
        · by_cases h3 : i = rX2
          · subst h3; simp [h1, h2, show b + 1 + len = b + (len + 1) by omega]
          · by_cases h4 : i = rX1
            · subst h4; simp [h1, h2, h3, show a + 1 + len = a + (len + 1) by omega]
            · by_cases h5 : i = rW
              · subst h5; simp [h1, h2, h3, h4]
              · simp [rg5, rg4, rg3, rg2, rg1, h1, h2, h3, h4, h5]
    rw [hreg] at srec
    have hout : o1 ++ rawLists ((List.range len).map fun i =>
        [a + 1 + i, b + 1 + i, c + 1 + i, d + 1 + i]) =
        o ++ rawLists ((List.range (len + 1)).map fun i => [a + i, b + i, c + i, d + i]) := by
      have ho1 : o1 = o ++ rawLists [[a, b, c, d]] := by simp [o1, rawLists_quad, List.append_assoc]
      rw [ho1, List.append_assoc, ← rawLists_append, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 2
      simp only [List.singleton_append]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, show a + 1 + i = a + (i + 1) by omega,
        show b + 1 + i = b + (i + 1) by omega, show c + 1 + i = c + (i + 1) by omega,
        show d + 1 + i = d + (i + 1) by omega]
    rw [hout] at srec
    refine ⟨1 + (a + 1) + 1 + (b + 1) + 1 + (c + 1) + 1 + (d + 1) + 1 + 1 + 1 + 1 + 1 + t', ?_,
      ((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
        s9).trans s10).trans s11).trans s12).trans s13).trans srec⟩
    have : len * (a + 1 + (b + 1) + (c + 1) + (d + 1) + 4 * len + 13) ≤
        len * (a + b + c + d + 4 * (len + 1) + 13) := by
      apply Nat.mul_le_mul_left; omega
    rw [Nat.succ_mul]; omega

-- Inner `k` loop of `subTE` (pc = 148..157).
private theorem run_subTELoop (n len a b : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hn : rg rN = List.replicate n true) (hw : rg rW = List.replicate len true)
    (ha : rg rX1 = List.replicate a true) (hb : rg rX2 = List.replicate b true)
    (hd : rg rDone = []) :
    ∃ t ≤ len * (a + 2 * b + 3 * len * layerSz n + n + 10) + 1,
      Runs subsetsProg t (mkState 148 rg o)
        (mkState 158 (Function.update (Function.update (Function.update rg rW [])
          rX1 (List.replicate (a + len) true))
          rX2 (List.replicate (b + len * layerSz n) true))
          (o ++ rawLists ((List.range len).map fun k =>
            [a + k, b + k * layerSz n, b + k * layerSz n + 3]))) := by
  induction len generalizing a b rg o with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 148) (by omega) rfl)
      rg (by simpa using hw) o
    have hreg : Function.update (Function.update (Function.update rg rW [])
        rX1 (List.replicate (a + 0) true)) rX2 (List.replicate (b + 0 * layerSz n) true) = rg := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [hb]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, ha]
        · by_cases h3 : i = rW
          · subst h3; simp [h1, h2, hw]
          · simp [h1, h2, h3]
    rw [hreg]; simpa [rawLists] using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 148) (by omega) rfl)
      rg (b := true) (tl := List.replicate len true) (by simpa [List.replicate_succ] using hw) o
    set rg1 := Function.update rg rW (List.replicate len true)
    have hrg1d : rg1 rDone = [] := by simp [rg1, hd, show rDone ≠ rW by decide]
    have hrg1b : rg1 rX2 = List.replicate b true := by simp [rg1, hb, show rX2 ≠ rW by decide]
    have s2 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 149) (by omega) rfl)
      (by decide) rg1 (a := a) (by simp [rg1, ha, show rX1 ≠ rW by decide]) hrg1d o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 150) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true)
    have s4 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 151) (by omega) rfl)
      (by decide) rg1 (a := b) hrg1b hrg1d (o ++ List.replicate (2 * a) true ++ sep)
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s4
    have s5 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 152) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true)
    have s6 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 153) (by omega) rfl)
      (by decide) rg1 (a := b) hrg1b hrg1d
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++
        (sep ++ u1 ++ u1 ++ u1))
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s6
    have s7 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 154) (by omega) rfl) rg1
      (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++
        (sep ++ u1 ++ u1 ++ u1) ++ List.replicate (2 * b) true)
    set o1 := o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true ++
      (sep ++ u1 ++ u1 ++ u1) ++ List.replicate (2 * b) true ++ endS
    have s8 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 155) (by omega) rfl) rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    have s9 := runs_addTo (subsetsProg_lt (by omega)) (sp_get (p := 156) (by omega) rfl)
      (by decide) (by decide) (by decide) rg2 (a := n) (b := b)
      (by simp [rg2, rg1, hn, show rN ≠ rX1 by decide, show rN ≠ rW by decide])
      (by simp [rg2, hrg1b, show rX2 ≠ rX1 by decide])
      (by simp [rg2, hrg1d, show rDone ≠ rX1 by decide]) o1
    set rg3 := Function.update rg2 rX2 (List.replicate (b + 6 * n) true)
    have s10 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 157) (by omega) rfl) rg3 o1
    set rg4 := Function.update rg3 rX2 (List.replicate 12 true ++ rg3 rX2)
    have hrg4b : rg4 rX2 = List.replicate (b + layerSz n) true := by
      simp only [rg4, rg3, Function.update_self, ← List.replicate_add]
      exact congrArg (List.replicate · true) (by unfold layerSz; omega)
    obtain ⟨t', ht', srec⟩ := ih (a + 1) (b + layerSz n) rg4 o1
      (by simp [rg4, rg3, rg2, rg1, hn, show rN ≠ rX2 by decide, show rN ≠ rX1 by decide,
        show rN ≠ rW by decide])
      (by simp [rg4, rg3, rg2, rg1, show rW ≠ rX2 by decide, show rW ≠ rX1 by decide])
      (by simp [rg4, rg3, rg2, rg1, ha, List.replicate_succ, show rX1 ≠ rX2 by decide,
        show rX1 ≠ rW by decide])
      hrg4b
      (by simp [rg4, rg3, rg2, hrg1d, show rDone ≠ rX2 by decide, show rDone ≠ rX1 by decide])
    have hreg : Function.update (Function.update (Function.update rg4 rW [])
        rX1 (List.replicate (a + 1 + len) true))
        rX2 (List.replicate (b + layerSz n + len * layerSz n) true) =
        Function.update (Function.update (Function.update rg rW [])
          rX1 (List.replicate (a + (len + 1)) true))
          rX2 (List.replicate (b + (len + 1) * layerSz n) true) := by
      funext i
      by_cases h1 : i = rX2
      · subst h1; simp [show b + layerSz n + len * layerSz n = b + (len + 1) * layerSz n by
          rw [Nat.succ_mul]; omega]
      · by_cases h2 : i = rX1
        · subst h2; simp [h1, show a + 1 + len = a + (len + 1) by omega]
        · by_cases h3 : i = rW
          · subst h3; simp [h1, h2]
          · simp [rg4, rg3, rg2, rg1, h1, h2, h3]
    rw [hreg] at srec
    have ho1 : o1 = o ++ rawLists [[a, b, b + 3]] := by
      have h6 : sep ++ u1 ++ u1 ++ u1 = sep ++ List.replicate 6 true := rfl
      have hrep : (sep ++ u1 ++ u1 ++ u1) ++ List.replicate (2 * b) true =
          sep ++ List.replicate (2 * (b + 3)) true := by
        rw [h6, List.append_assoc, ← List.replicate_add]
        exact congrArg (sep ++ List.replicate · true) (by omega)
      simp only [o1, rawLists_triple]
      rw [List.append_assoc (o ++ List.replicate (2 * a) true ++ sep ++ List.replicate (2 * b) true)
        (sep ++ u1 ++ u1 ++ u1), hrep]
      simp [List.append_assoc]
    have hout : o1 ++ rawLists ((List.range len).map fun k =>
        [a + 1 + k, b + layerSz n + k * layerSz n, b + layerSz n + k * layerSz n + 3]) =
        o ++ rawLists ((List.range (len + 1)).map fun k =>
          [a + k, b + k * layerSz n, b + k * layerSz n + 3]) := by
      rw [ho1, List.append_assoc, ← rawLists_append, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 2
      simp only [List.singleton_append, Nat.add_zero, Nat.zero_mul]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply]
      have hmul : b + layerSz n + k * layerSz n = b + (k + 1) * layerSz n := by
        rw [Nat.succ_mul]; omega
      simp [hmul, show a + 1 + k = a + (k + 1) by omega]
    rw [hout] at srec
    refine ⟨1 + (a + 1) + 1 + (b + 1) + 1 + (b + 1) + 1 + 1 + (n + 1) + 1 + t', ?_,
      (((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
        s9).trans s10).trans srec⟩
    have hmul : len * (a + 1 + 2 * (b + layerSz n) + 3 * len * layerSz n + n + 10) ≤
        len * (a + 2 * b + 3 * (len + 1) * layerSz n + n + 10) := by
      apply Nat.mul_le_mul_left
      have hlin : 3 * (len + 1) * layerSz n = 3 * len * layerSz n + 3 * layerSz n := by ring
      have : layerSz n ≥ 12 := by unfold layerSz; omega
      omega
    have hstep : 1 + (a + 1) + 1 + (b + 1) + 1 + (b + 1) + 1 + 1 + (n + 1) + 1 ≤
        a + 2 * b + 3 * (len + 1) * layerSz n + n + 10 := by
      have : layerSz n ≥ 12 := by unfold layerSz; omega
      omega
    rw [Nat.succ_mul]; omega

-- Loop for `X_clean` (pc = 161..164).
private theorem run_cleanLoop (len start : ℕ) (rg : Reg → List Bool) (o : List Bool)
    (hw : rg rW = List.replicate len true) (ha : rg rX1 = List.replicate start true)
    (hd : rg rDone = []) :
    ∃ t ≤ len * (start + len + 4) + 1,
      Runs subsetsProg t (mkState 161 rg o)
        (mkState 165 (Function.update (Function.update rg rW [])
          rX1 (List.replicate (start + len) true))
          (o ++ ((List.range' start len).flatMap fun a =>
            List.replicate (2 * a) true ++ sep))) := by
  induction len generalizing start rg o with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    have h := runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 161) (by omega) rfl)
      rg (by simpa using hw) o
    have hreg : Function.update (Function.update rg rW [])
        rX1 (List.replicate (start + 0) true) = rg := by
      funext i
      by_cases h1 : i = rX1
      · subst h1; simp [ha]
      · by_cases h2 : i = rW
        · subst h2; simp [h1, hw]
        · simp [h1, h2]
    rw [hreg]; simpa using h
  | succ len ih =>
    have s1 := runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 161) (by omega) rfl)
      rg (b := true) (tl := List.replicate len true) (by simpa [List.replicate_succ] using hw) o
    set rg1 := Function.update rg rW (List.replicate len true)
    have s2 := runs_copyOut (subsetsProg_lt (by omega)) (sp_get (p := 162) (by omega) rfl)
      (by decide) rg1 (a := start) (by simp [rg1, ha, show rX1 ≠ rW by decide])
      (by simp [rg1, hd, show rDone ≠ rW by decide]) o
    rw [u1, List.flatten_replicate_replicate, Nat.mul_comm _ 2] at s2
    have s3 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 163) (by omega) rfl) rg1
      (o ++ List.replicate (2 * start) true)
    set o1 := o ++ List.replicate (2 * start) true ++ sep
    have s4 := runs_addConst (subsetsProg_lt (by omega)) (sp_get (p := 164) (by omega) rfl) rg1 o1
    set rg2 := Function.update rg1 rX1 (List.replicate 1 true ++ rg1 rX1)
    obtain ⟨t', ht', srec⟩ := ih (start + 1) rg2 o1
      (by simp [rg2, rg1, show rW ≠ rX1 by decide])
      (by simp [rg2, rg1, ha, List.replicate_succ, show rX1 ≠ rW by decide])
      (by simp [rg2, rg1, hd, show rDone ≠ rX1 by decide, show rDone ≠ rW by decide])
    have hreg : Function.update (Function.update rg2 rW [])
        rX1 (List.replicate (start + 1 + len) true) =
        Function.update (Function.update rg rW [])
          rX1 (List.replicate (start + (len + 1)) true) := by
      funext i
      by_cases h1 : i = rX1
      · subst h1; simp [show start + 1 + len = start + (len + 1) by omega]
      · by_cases h2 : i = rW
        · subst h2; simp [h1]
        · simp [rg2, rg1, h1, h2]
    rw [hreg] at srec
    have hout : o1 ++ ((List.range' (start + 1) len).flatMap fun a =>
        List.replicate (2 * a) true ++ sep) =
        o ++ ((List.range' start (len + 1)).flatMap fun a =>
          List.replicate (2 * a) true ++ sep) := by
      simp [o1, List.range'_succ, List.append_assoc]
    rw [hout] at srec
    refine ⟨1 + (start + 1) + 1 + 1 + t', ?_, (((s1.trans s2).trans s3).trans s4).trans srec⟩
    have : len * (start + 1 + len + 4) ≤ len * (start + (len + 1) + 4) := by
      apply Nat.mul_le_mul_left; omega
    rw [Nat.succ_mul]; omega

private def mkRegs (n m k base prevG u v w x1 x2 du dv col : ℕ) (es : List Bool) :
    Reg → List Bool
  | 0 => List.replicate n true
  | 1 => List.replicate m true
  | 2 => List.replicate k true
  | 3 => List.replicate base true
  | 4 => List.replicate prevG true
  | 5 => List.replicate u true
  | 6 => List.replicate v true
  | 7 => List.replicate w true
  | 8 => List.replicate x1 true
  | 9 => List.replicate x2 true
  | 10 => List.replicate du true
  | 11 => List.replicate dv true
  | 12 => List.replicate col true
  | 13 => []
  | 14 => es

private theorem sp_addTo {p next mult : ℕ} {src dst : Reg} {a b c : ℕ}
    {regs regs' : Reg → List Bool} {out : List Bool}
    (hp : p < 167) (hi : subsetsProg[p]'(subsetsProg_lt hp) = .addTo src dst mult next)
    (h1 : src ≠ rDone) (h2 : dst ≠ rDone) (h3 : src ≠ dst)
    (hs : regs src = List.replicate a true) (hb : regs dst = List.replicate b true)
    (hd : regs rDone = [])
    (heq : Function.update regs dst (List.replicate c true) = regs')
    (hc : b + mult * a = c) :
    Runs subsetsProg (a + 1) (mkState p regs out) (mkState next regs' out) :=
  (hc ▸ heq) ▸ runs_addTo (subsetsProg_lt hp) hi h1 h2 h3 regs hs hb hd out

private theorem sp_addConst {p next c : ℕ} {dst : Reg} {b d : ℕ}
    {regs regs' : Reg → List Bool} {out : List Bool}
    (hp : p < 167) (hi : subsetsProg[p]'(subsetsProg_lt hp) = .addConst dst c next)
    (hb : regs dst = List.replicate b true)
    (heq : Function.update regs dst (List.replicate d true) = regs')
    (hd : c + b = d) :
    Runs subsetsProg 1 (mkState p regs out) (mkState next regs' out) := by
  have h := runs_addConst (subsetsProg_lt hp) hi regs out
  rwa [hb, ← List.replicate_add, hd, heq] at h

private theorem run_oneLayer_A (n m k u v prevG u0 v0 x10 x20 du0 dv0 : ℕ)
    (rest o : List Bool)
    (hprev : if k = 0 then prevG = 0 else prevG = layerBase n m (k - 1) + 3 * n + 6) :
    let base := layerBase n m k
    ∃ t ≤ 20 * (n + 1) * (layerBase n m (k + 1) + u + v + n + m + 20),
      Runs subsetsProg t
        (mkState 2 (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: rest))) o)
        (mkState 24 (mkRegs n m k base prevG u v 0 (base + 3 * n)
          (if k = 0 then 0 else prevG + 3 * n) du0 dv0 0 rest)
          (o ++ rawLists (subA n m k))) := by
  intro base
  set es0 := List.replicate u true ++ false :: (List.replicate v true ++ false :: rest)
  have hes0_ne : es0.isEmpty = false := by cases u <;> rfl
  -- 2..6: read u, v
  have p2 : Runs subsetsProg 1
      (mkState 2 (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0 es0) o)
      (mkState 3 (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0 es0) o) := by
    have h := runs_brZero (subsetsProg_lt (by omega)) (sp_get (p := 2) (by omega) rfl)
      (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0 es0) o
    simpa [mkRegs, rEs, hes0_ne] using h
  have p3 : Runs subsetsProg 1
      (mkState 3 (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0 es0) o)
      (mkState 4 (mkRegs n m k base prevG 0 v0 0 x10 x20 du0 dv0 0 es0) o) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 3) (by omega) rfl)
      (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0 es0) o using 2
    funext i; fin_cases i <;> rfl
  have p4 : Runs subsetsProg (u + 1)
      (mkState 4 (mkRegs n m k base prevG 0 v0 0 x10 x20 du0 dv0 0 es0) o)
      (mkState 5 (mkRegs n m k base prevG u v0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) o) := by
    convert runs_readUnary (subsetsProg_lt (by omega)) (sp_get (p := 4) (by omega) rfl)
      (by decide) (mkRegs n m k base prevG 0 v0 0 x10 x20 du0 dv0 0 es0) rfl rfl o using 2
    funext i; fin_cases i <;> rfl
  have p5 : Runs subsetsProg 1
      (mkState 5 (mkRegs n m k base prevG u v0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) o)
      (mkState 6 (mkRegs n m k base prevG u 0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) o) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 5) (by omega) rfl)
      (mkRegs n m k base prevG u v0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) o using 2
    funext i; fin_cases i <;> rfl
  have p6 : Runs subsetsProg (v + 1)
      (mkState 6 (mkRegs n m k base prevG u 0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) o)
      (mkState 7 (mkRegs n m k base prevG u v 0 x10 x20 du0 dv0 0 rest) o) := by
    convert runs_readUnary (subsetsProg_lt (by omega)) (sp_get (p := 6) (by omega) rfl)
      (by decide) (mkRegs n m k base prevG u 0 0 x10 x20 du0 dv0 0
        (List.replicate v true ++ false :: rest)) rfl rfl o using 2
    funext i; fin_cases i <;> rfl
  -- 7..12: init subA
  have p7 : Runs subsetsProg 1 (mkState 7 (mkRegs n m k base prevG u v 0 x10 x20 du0 dv0 0 rest) o)
      (mkState 8 (mkRegs n m k base prevG u v 0 0 x20 du0 dv0 0 rest) o) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 7) (by omega) rfl) _ o using 2
    funext i; fin_cases i <;> rfl
  -- Fix `convert runs_addTo` calls in `run_oneLayer` & `subsetsProg_runs` using `sp_addTo`.
  have p8 : Runs subsetsProg (base + 1)
      (mkState 8 (mkRegs n m k base prevG u v 0 0 x20 du0 dv0 0 rest) o)
      (mkState 9 (mkRegs n m k base prevG u v 0 base x20 du0 dv0 0 rest) o) :=
    sp_addTo (by omega) (sp_get (p := 8) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p9 : Runs subsetsProg 1
      (mkState 9 (mkRegs n m k base prevG u v 0 base x20 du0 dv0 0 rest) o)
      (mkState 10 (mkRegs n m k base prevG u v 0 base 0 du0 dv0 0 rest) o) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 9) (by omega) rfl) _ o using 2
    funext i; fin_cases i <;> rfl
  have p10 : Runs subsetsProg (prevG + 1)
      (mkState 10 (mkRegs n m k base prevG u v 0 base 0 du0 dv0 0 rest) o)
      (mkState 11 (mkRegs n m k base prevG u v 0 base prevG du0 dv0 0 rest) o) :=
    sp_addTo (by omega) (sp_get (p := 10) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p11 : Runs subsetsProg 1
      (mkState 11 (mkRegs n m k base prevG u v 0 base prevG du0 dv0 0 rest) o)
      (mkState 12 (mkRegs n m k base prevG u v 0 base prevG du0 dv0 0 rest) o) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 11) (by omega) rfl) _ o using 2
    funext i; fin_cases i <;> rfl
  have p12 : Runs subsetsProg 1
      (mkState 12 (mkRegs n m k base prevG u v 0 base prevG du0 dv0 0 rest) o)
      (mkState 13 (mkRegs n m k base prevG u v 0 base prevG du0 dv0 3 rest) o) :=
    sp_addConst (d := 3) (by omega) (sp_get (p := 12) (by omega) rfl) rfl
      (by funext i; fin_cases i <;> rfl) (by omega)
  -- Helper for one color `r` of subA (pc = 13 → 13).
  have hSubA_step : ∀ (c r : ℕ) (o' : List Bool),
      ∃ t ≤ n * (base + r * n + (if k = 0 then 0 else prevG + r * n) + 2 * n + 7) + n + 6,
        Runs subsetsProg t
          (mkState 13 (mkRegs n m k base prevG u v 0 (base + r * n)
            (if k = 0 then 0 else prevG + r * n) du0 dv0 (c + 1) rest) o')
          (mkState 13 (mkRegs n m k base prevG u v 0 (base + (r + 1) * n)
            (if k = 0 then 0 else prevG + (r + 1) * n) du0 dv0 c rest)
            (o' ++ rawLists ((List.range n).map fun v' =>
              [vA n m k r v', if k = 0 then sVtx v' else vG n m (k - 1) r v']))) := by
    intro c r o'
    set a0 := base + r * n
    set b0 := if k = 0 then 0 else prevG + r * n
    have q1 : Runs subsetsProg 1
        (mkState 13 (mkRegs n m k base prevG u v 0 a0 b0 du0 dv0 (c + 1) rest) o')
        (mkState 14 (mkRegs n m k base prevG u v 0 a0 b0 du0 dv0 c rest) o') := by
      convert runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 13) (by omega) rfl)
        (mkRegs n m k base prevG u v 0 a0 b0 du0 dv0 (c + 1) rest) (b := true)
        (tl := List.replicate c true) (by simp [mkRegs, rCol, List.replicate_succ]) o' using 2
      funext i; fin_cases i <;> rfl
    have q2 : Runs subsetsProg (n + 1)
        (mkState 14 (mkRegs n m k base prevG u v 0 a0 b0 du0 dv0 c rest) o')
        (mkState 15 (mkRegs n m k base prevG u v n a0 b0 du0 dv0 c rest) o') :=
      sp_addTo (by omega) (sp_get (p := 14) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    obtain ⟨tL, htL, q3⟩ := run_pairLoop_const (p0 := 15) (p1 := 16) (p2 := 17) (p3 := 18)
      (p4 := 19) (p5 := 20) (p6 := 21) (pExit := 22) (rCnt := rW)
      (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
      (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
      (subsetsProg_lt (by omega))
      (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
      (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
      (sp_get (by omega) rfl) (by decide) (by decide) (by decide) n a0 b0
      (mkRegs n m k base prevG u v n a0 b0 du0 dv0 c rest) o' rfl rfl rfl rfl
    have hq3_reg : Function.update (Function.update (Function.update
        (mkRegs n m k base prevG u v n a0 b0 du0 dv0 c rest) rW [])
        rX1 (List.replicate (a0 + n) true)) rX2 (List.replicate (b0 + n) true) =
        mkRegs n m k base prevG u v 0 (base + (r + 1) * n) (b0 + n) du0 dv0 c rest := by
      rw [show a0 + n = base + (r + 1) * n by simp [a0, Nat.succ_mul, Nat.add_assoc]]
      funext i; fin_cases i <;> rfl
    rw [hq3_reg] at q3
    have hq3_out : ((List.range n).map fun i => [a0 + i, b0 + i]) =
        (List.range n).map fun v' =>
          [vA n m k r v', if k = 0 then sVtx v' else vG n m (k - 1) r v'] := by
      refine List.map_congr_left fun v' _ => ?_
      have h1 : a0 + v' = vA n m k r v' := by simp [a0, base, vA]
      have h2 : b0 + v' = if k = 0 then sVtx v' else vG n m (k - 1) r v' := by
        split_ifs at hprev ⊢ with hk
        · simp [b0, hk, sVtx]
        · simp [b0, hk, hprev, vG]
      rw [h1, h2]
    rw [hq3_out] at q3
    set o'' := o' ++ rawLists ((List.range n).map fun v' =>
      [vA n m k r v', if k = 0 then sVtx v' else vG n m (k - 1) r v'])
    have q4 : ∃ t4 ≤ 2, Runs subsetsProg t4
        (mkState 22 (mkRegs n m k base prevG u v 0 (base + (r + 1) * n) (b0 + n)
          du0 dv0 c rest) o'')
        (mkState 13 (mkRegs n m k base prevG u v 0 (base + (r + 1) * n)
          (if k = 0 then 0 else prevG + (r + 1) * n) du0 dv0 c rest) o'') := by
      have b22 := runs_brZero (subsetsProg_lt (by omega)) (sp_get (p := 22) (by omega) rfl)
        (mkRegs n m k base prevG u v 0 (base + (r + 1) * n) (b0 + n) du0 dv0 c rest) o''
      by_cases hk : k = 0
      · subst hk
        simp only [mkRegs, rK, List.replicate_zero, List.isEmpty_nil, ite_true] at b22 ⊢
        have b23 : Runs subsetsProg 1
            (mkState 23 (mkRegs n m 0 base prevG u v 0 (base + (r + 1) * n) (b0 + n)
              du0 dv0 c rest) o'')
            (mkState 13 (mkRegs n m 0 base prevG u v 0 (base + (r + 1) * n) 0
              du0 dv0 c rest) o'') := by
          convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 23) (by omega) rfl)
            _ o'' using 2
          funext i; fin_cases i <;> rfl
        exact ⟨1 + 1, by omega, b22.trans b23⟩
      · have hne : (List.replicate k true).isEmpty = false := by cases k <;> simp_all
        simp only [mkRegs, rK, hne, Bool.false_eq_true, ite_false] at b22
        refine ⟨1, by omega, ?_⟩
        have hb : b0 + n = prevG + (r + 1) * n := by simp [b0, hk, Nat.succ_mul]; omega
        simp only [hk, ite_false]
        exact b22.eq_target (by simp only [hb])
    obtain ⟨t4, ht4, q4'⟩ := q4
    exact ⟨1 + (n + 1) + tL + t4, by omega, ((q1.trans q2).trans q3).trans q4'⟩
  -- Run subA for r = 0, 1, 2 and exit at pc = 13 -> 24.
  have hprev0 : prevG = if k = 0 then 0 else prevG + 0 * n := by
    split_ifs at hprev ⊢ <;> omega
  set oA0 := o ++ rawLists ((List.range n).map fun v' =>
    [vA n m k 0 v', if k = 0 then sVtx v' else vG n m (k - 1) 0 v'])
  set oA1 := oA0 ++ rawLists ((List.range n).map fun v' =>
    [vA n m k 1 v', if k = 0 then sVtx v' else vG n m (k - 1) 1 v'])
  set oA2 := oA1 ++ rawLists ((List.range n).map fun v' =>
    [vA n m k 2 v', if k = 0 then sVtx v' else vG n m (k - 1) 2 v'])
  obtain ⟨ta0, hta0, sA0⟩ := hSubA_step 2 0 o
  obtain ⟨ta1, hta1, sA1⟩ := hSubA_step 1 1 oA0
  obtain ⟨ta2, hta2, sA2⟩ := hSubA_step 0 2 oA1
  have sA_exit : Runs subsetsProg 1
      (mkState 13 (mkRegs n m k base prevG u v 0 (base + 3 * n)
        (if k = 0 then 0 else prevG + 3 * n) du0 dv0 0 rest) oA2)
      (mkState 24 (mkRegs n m k base prevG u v 0 (base + 3 * n)
        (if k = 0 then 0 else prevG + 3 * n) du0 dv0 0 rest) oA2) :=
    runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 13) (by omega) rfl) _ rfl oA2
  have hsubA_out : oA2 = o ++ rawLists (subA n m k) := by
    simp only [oA2, oA1, oA0, subA, show List.range 3 = [0, 1, 2] by decide, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rawLists_append, List.append_assoc]
  rw [show base + 0 * n = base by omega, ← hprev0] at sA0
  have sA := ((sA0.trans sA1).trans sA2).trans sA_exit
  rw [hsubA_out] at sA
  have h1 := ((((p2.trans p3).trans p4).trans p5).trans p6).trans
    ((((((p7.trans p8).trans p9).trans p10).trans p11).trans p12).trans sA)
  refine ⟨_, ?_, h1⟩
  set B := layerBase n m (k + 1)
  have hB1 : base + 6 * n + 12 = B := by simp [B, base, layerBase, layerSz, Nat.succ_mul]; omega
  have hprev_le : prevG ≤ B := by
    split_ifs at hprev with hk
    · omega
    · have : layerBase n m (k - 1) ≤ base := by
        simp only [base, layerBase]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      omega
  have hta : ta0 + ta1 + ta2 ≤ 15 * (n + 1) * (B + n + 20) := by
    have h0 : base + 0 * n + (if k = 0 then 0 else prevG + 0 * n) + 2 * n + 7 ≤
        2 * B + 2 * n + 7 := by split_ifs <;> omega
    have h1 : base + 1 * n + (if k = 0 then 0 else prevG + 1 * n) + 2 * n + 7 ≤
        2 * B + 2 * n + 7 := by split_ifs <;> omega
    have h2 : base + 2 * n + (if k = 0 then 0 else prevG + 2 * n) + 2 * n + 7 ≤
        2 * B + 2 * n + 7 := by split_ifs <;> omega
    nlinarith
  nlinarith

private theorem run_oneLayer_B (n m k u v prevG du0 dv0 : ℕ) (rest oA : List Bool) :
    let base := layerBase n m k
    ∃ t ≤ 20 * (n + 1) * (layerBase n m (k + 1) + u + v + n + m + 20),
      Runs subsetsProg t
        (mkState 24 (mkRegs n m k base prevG u v 0 (base + 3 * n)
          (if k = 0 then 0 else prevG + 3 * n) du0 dv0 0 rest) oA)
        (mkState 46 (mkRegs n m k base prevG u v 0 (base + 3 * n + 6) (n + k + 3 * m)
          du0 dv0 0 rest)
          (oA ++ rawLists (subB1 n m k ++ subB2 n m k))) := by
  intro base
  -- 24..34: subB1
  have p24 : Runs subsetsProg 1
      (mkState 24 (mkRegs n m k base prevG u v 0 (base + 3 * n)
        (if k = 0 then 0 else prevG + 3 * n) du0 dv0 0 rest) oA)
      (mkState 25 (mkRegs n m k base prevG u v 0 (base + 3 * n) 0 du0 dv0 0 rest) oA) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 24) (by omega) rfl) _ oA using 2
    funext i; fin_cases i <;> rfl
  have p25 : Runs subsetsProg (n + 1)
      (mkState 25 (mkRegs n m k base prevG u v 0 (base + 3 * n) 0 du0 dv0 0 rest) oA)
      (mkState 26 (mkRegs n m k base prevG u v 0 (base + 3 * n) n du0 dv0 0 rest) oA) :=
    sp_addTo (by omega) (sp_get (p := 25) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p26 : Runs subsetsProg (k + 1)
      (mkState 26 (mkRegs n m k base prevG u v 0 (base + 3 * n) n du0 dv0 0 rest) oA)
      (mkState 27 (mkRegs n m k base prevG u v 0 (base + 3 * n) (n + k) du0 dv0 0 rest) oA) :=
    sp_addTo (by omega) (sp_get (p := 26) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p27 : Runs subsetsProg 1
      (mkState 27 (mkRegs n m k base prevG u v 0 (base + 3 * n) (n + k) du0 dv0 0 rest) oA)
      (mkState 28 (mkRegs n m k base prevG u v 0 (base + 3 * n) (n + k) du0 dv0 3 rest) oA) :=
    sp_addConst (d := 3) (by omega) (sp_get (p := 27) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨tb1, htb1, sB1⟩ := run_pairLoop_step (p0 := 28) (p1 := 29) (p2 := 30) (p3 := 31)
    (p4 := 32) (p5 := 33) (p6 := 34) (pExit := 35) (rCnt := rCol) (rStep := rM)
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega))
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 3 (base + 3 * n) (n + k) m
    (mkRegs n m k base prevG u v 0 (base + 3 * n) (n + k) du0 dv0 3 rest) oA rfl rfl rfl rfl rfl
  have hb1_reg : Function.update (Function.update (Function.update
      (mkRegs n m k base prevG u v 0 (base + 3 * n) (n + k) du0 dv0 3 rest) rCol [])
      rX1 (List.replicate (base + 3 * n + 3) true)) rX2 (List.replicate (n + k + 3 * m) true) =
      mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k + 3 * m) du0 dv0 0 rest := by
    funext i; fin_cases i <;> rfl
  rw [hb1_reg] at sB1
  have hb1_out : ((List.range 3).map fun i => [base + 3 * n + i, n + k + i * m]) = subB1 n m k := by
    refine List.map_congr_left fun r _ => ?_; simp [vB1, sEdge, base]; omega
  rw [hb1_out] at sB1
  set oB1 := oA ++ rawLists (subB1 n m k)
  -- 35..45: subB2
  have p35 : Runs subsetsProg 1
      (mkState 35 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k + 3 * m)
        du0 dv0 0 rest) oB1)
      (mkState 36 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) 0 du0 dv0 0 rest) oB1) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 35) (by omega) rfl) _ oB1 using 2
    funext i; fin_cases i <;> rfl
  have p36 : Runs subsetsProg (n + 1)
      (mkState 36 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) 0 du0 dv0 0 rest) oB1)
      (mkState 37 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) n du0 dv0 0 rest) oB1) :=
    sp_addTo (by omega) (sp_get (p := 36) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p37 : Runs subsetsProg (k + 1)
      (mkState 37 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) n du0 dv0 0 rest) oB1)
      (mkState 38 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k) du0 dv0 0 rest) oB1) :=
    sp_addTo (by omega) (sp_get (p := 37) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p38 : Runs subsetsProg 1
      (mkState 38 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k) du0 dv0 0 rest) oB1)
      (mkState 39 (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k) du0 dv0 3 rest) oB1) :=
    sp_addConst (d := 3) (by omega) (sp_get (p := 38) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨tb2, htb2, sB2⟩ := run_pairLoop_step (p0 := 39) (p1 := 40) (p2 := 41) (p3 := 42)
    (p4 := 43) (p5 := 44) (p6 := 45) (pExit := 46) (rCnt := rCol) (rStep := rM)
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega))
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 3 (base + 3 * n + 3) (n + k) m
    (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k) du0 dv0 3 rest) oB1
    rfl rfl rfl rfl rfl
  have hb2_reg : Function.update (Function.update (Function.update
      (mkRegs n m k base prevG u v 0 (base + 3 * n + 3) (n + k) du0 dv0 3 rest) rCol [])
      rX1 (List.replicate (base + 3 * n + 3 + 3) true)) rX2 (List.replicate (n + k + 3 * m) true) =
      mkRegs n m k base prevG u v 0 (base + 3 * n + 6) (n + k + 3 * m) du0 dv0 0 rest := by
    rw [show base + 3 * n + 3 + 3 = base + 3 * n + 6 by omega]
    funext i; fin_cases i <;> rfl
  rw [hb2_reg] at sB2
  have hb2_out : ((List.range 3).map fun i => [base + 3 * n + 3 + i, n + k + i * m]) =
      subB2 n m k := by
    refine List.map_congr_left fun r _ => ?_; simp [vB2, sEdge, base]; omega
  rw [hb2_out] at sB2
  set oB2 := oB1 ++ rawLists (subB2 n m k)
  have h2 := ((((p24.trans p25).trans p26).trans p27).trans sB1).trans
    ((((p35.trans p36).trans p37).trans p38).trans sB2)
  have hout : oB2 = oA ++ rawLists (subB1 n m k ++ subB2 n m k) := by
    simp only [oB2, oB1, rawLists_append, List.append_assoc]
  rw [hout] at h2
  refine ⟨_, ?_, h2⟩
  set B := layerBase n m (k + 1)
  have hB1 : base + 6 * n + 12 = B := by simp [B, base, layerBase, layerSz, Nat.succ_mul]; omega
  have hk_le : k ≤ B := by
    have : k * 12 ≤ k * layerSz n := Nat.mul_le_mul_left _ (by unfold layerSz; omega)
    have : k * layerSz n ≤ base := by simp [base, layerBase]
    omega
  have hmB : 3 * m ≤ B := by simp only [B, layerBase, colK]; omega
  have hge : 20 * (B + u + v + n + m + 20) ≤ 20 * (n + 1) * (B + u + v + n + m + 20) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem run_oneLayer_G (n m k u v prevG du0 dv0 : ℕ) (rest oB2 : List Bool) :
    let base := layerBase n m k
    ∃ t ≤ 25 * (n + 1) * (layerBase n m (k + 1) + u + v + n + m + 20),
      ∃ du3 dv3,
      Runs subsetsProg t
        (mkState 46 (mkRegs n m k base prevG u v 0 (base + 3 * n + 6) (n + k + 3 * m)
          du0 dv0 0 rest) oB2)
        (mkState 76 (mkRegs n m k (base + 3 * n + 3) (base + 3 * n + 6) u v 0
          (base + 3 * n + 6 + 3 * n) (base + 3 * n) du3 dv3 0 rest)
          (oB2 ++ rawLists (subG n m k u v))) := by
  intro base
  -- 46..75: subG
  set nextG := base + 3 * n + 6
  have p46 : Runs subsetsProg 1
      (mkState 46 (mkRegs n m k base prevG u v 0 nextG (n + k + 3 * m) du0 dv0 0 rest) oB2)
      (mkState 47 (mkRegs n m k base 0 u v 0 nextG (n + k + 3 * m) du0 dv0 0 rest) oB2) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 46) (by omega) rfl) _ oB2 using 2
    funext i; fin_cases i <;> rfl
  have p47 : Runs subsetsProg (nextG + 1)
      (mkState 47 (mkRegs n m k base 0 u v 0 nextG (n + k + 3 * m) du0 dv0 0 rest) oB2)
      (mkState 48 (mkRegs n m k base nextG u v 0 nextG (n + k + 3 * m) du0 dv0 0 rest) oB2) :=
    sp_addTo (c := nextG) (by omega) (sp_get (p := 47) (by omega) rfl) (by decide) (by decide)
      (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p48 : Runs subsetsProg 1
      (mkState 48 (mkRegs n m k base nextG u v 0 nextG (n + k + 3 * m) du0 dv0 0 rest) oB2)
      (mkState 49 (mkRegs n m k base nextG u v 0 nextG 0 du0 dv0 0 rest) oB2) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 48) (by omega) rfl) _ oB2 using 2
    funext i; fin_cases i <;> rfl
  have p49 : Runs subsetsProg (base + 1)
      (mkState 49 (mkRegs n m k base nextG u v 0 nextG 0 du0 dv0 0 rest) oB2)
      (mkState 50 (mkRegs n m k base nextG u v 0 nextG base du0 dv0 0 rest) oB2) :=
    sp_addTo (by omega) (sp_get (p := 49) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p50 : Runs subsetsProg (n + 1)
      (mkState 50 (mkRegs n m k base nextG u v 0 nextG base du0 dv0 0 rest) oB2)
      (mkState 51 (mkRegs n m k (base + 3 * n) nextG u v 0 nextG base du0 dv0 0 rest) oB2) :=
    sp_addTo (by omega) (sp_get (p := 50) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p51 : Runs subsetsProg 1
      (mkState 51 (mkRegs n m k (base + 3 * n) nextG u v 0 nextG base du0 dv0 0 rest) oB2)
      (mkState 52 (mkRegs n m k (base + 3 * n) nextG u v 0 nextG base du0 dv0 3 rest) oB2) :=
    sp_addConst (d := 3) (by omega) (sp_get (p := 51) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  -- Helper for one color `r` of subG (pc = 52 -> 52).
  have hSubG_step : ∀ (c r du_in dv_in : ℕ) (o' : List Bool),
      ∃ t ≤ n * (nextG + r * n + (base + r * n) + (base + 3 * n + r) + 2 * n + 12) + n + u + v + 12,
        ∃ du1 dv1, Runs subsetsProg t
          (mkState 52 (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + r * n)
            (base + r * n) du_in dv_in (c + 1) rest) o')
          (mkState 52 (mkRegs n m k (base + 3 * n + (r + 1)) nextG u v 0 (nextG + (r + 1) * n)
            (base + (r + 1) * n) du1 dv1 c rest)
            (o' ++ rawLists ((List.range n).map fun w =>
              vG n m k r w :: if w = u then [vA n m k r w, vB1 n m k r]
                else if w = v then [vA n m k r w, vB2 n m k r] else [vA n m k r w]))) := by
    intro c r du_in dv_in o'
    have g1 : Runs subsetsProg 1
        (mkState 52 (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + r * n)
          (base + r * n) du_in dv_in (c + 1) rest) o')
        (mkState 53 (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + r * n)
          (base + r * n) du_in dv_in c rest) o') := by
      convert runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 52) (by omega) rfl)
        (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + r * n)
          (base + r * n) du_in dv_in (c + 1) rest) (b := true) (tl := List.replicate c true)
        (by simp [mkRegs, rCol, List.replicate_succ]) o' using 2
      funext i; fin_cases i <;> rfl
    have g2 : Runs subsetsProg (n + 1)
        (mkState 53 (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + r * n)
          (base + r * n) du_in dv_in c rest) o')
        (mkState 54 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) du_in dv_in c rest) o') :=
      sp_addTo (by omega) (sp_get (p := 53) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    have g3 : Runs subsetsProg 1
        (mkState 54 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) du_in dv_in c rest) o')
        (mkState 55 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) 0 dv_in c rest) o') := by
      convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 54) (by omega) rfl) _ o' using 2
      funext i; fin_cases i <;> rfl
    have g4 : Runs subsetsProg (u + 1)
        (mkState 55 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) 0 dv_in c rest) o')
        (mkState 56 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) u dv_in c rest) o') :=
      sp_addTo (by omega) (sp_get (p := 55) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    have g5 : Runs subsetsProg 1
        (mkState 56 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) u dv_in c rest) o')
        (mkState 57 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) dv_in c rest) o') :=
      sp_addConst (d := u + 1) (by omega) (sp_get (p := 56) (by omega) rfl) rfl
      (by funext i; fin_cases i <;> rfl) (by omega)
    have g6 : Runs subsetsProg 1
        (mkState 57 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) dv_in c rest) o')
        (mkState 58 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) 0 c rest) o') := by
      convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 57) (by omega) rfl) _ o' using 2
      funext i; fin_cases i <;> rfl
    have g7 : Runs subsetsProg (v + 1)
        (mkState 58 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) 0 c rest) o')
        (mkState 59 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) v c rest) o') :=
      sp_addTo (by omega) (sp_get (p := 58) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    have g8 : Runs subsetsProg 1
        (mkState 59 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) v c rest) o')
        (mkState 60 (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) (v + 1) c rest) o') :=
      sp_addConst (d := v + 1) (by omega) (sp_get (p := 59) (by omega) rfl) rfl
      (by funext i; fin_cases i <;> rfl) (by omega)
    obtain ⟨tG, htG, du1, dv1, g9⟩ := run_subGInner n (nextG + r * n) (base + r * n)
      (base + 3 * n + r) (u + 1) (v + 1)
      (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
        (base + r * n) (u + 1) (v + 1) c rest) o' rfl rfl rfl rfl rfl rfl rfl
    have hg9_reg : Function.update (Function.update (Function.update (Function.update
        (Function.update (mkRegs n m k (base + 3 * n + r) nextG u v n (nextG + r * n)
          (base + r * n) (u + 1) (v + 1) c rest) rW [])
        rX1 (List.replicate (nextG + r * n + n) true))
        rX2 (List.replicate (base + r * n + n) true))
        rDu (List.replicate du1 true)) rDv (List.replicate dv1 true) =
        mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + (r + 1) * n)
          (base + (r + 1) * n) du1 dv1 c rest := by
      rw [show nextG + r * n + n = nextG + (r + 1) * n by simp [Nat.succ_mul, Nat.add_assoc],
        show base + r * n + n = base + (r + 1) * n by simp [Nat.succ_mul, Nat.add_assoc]]
      funext i; fin_cases i <;> rfl
    rw [hg9_reg] at g9
    have hg9_out : ((List.range n).map fun i =>
        (nextG + r * n + i) :: if i + 1 = u + 1 then [base + r * n + i, base + 3 * n + r]
          else if i + 1 = v + 1 then [base + r * n + i, base + 3 * n + r + 3]
          else [base + r * n + i]) =
        (List.range n).map fun w =>
          vG n m k r w :: if w = u then [vA n m k r w, vB1 n m k r]
            else if w = v then [vA n m k r w, vB2 n m k r] else [vA n m k r w] := by
      refine List.map_congr_left fun w _ => ?_
      have h1 : nextG + r * n + w = vG n m k r w := by simp only [nextG, base, vG]
      have h2 : base + r * n + w = vA n m k r w := by simp only [base, vA]
      have h3 : base + 3 * n + r = vB1 n m k r := by simp only [base, vB1]
      have h4 : base + 3 * n + r + 3 = vB2 n m k r := by simp only [base, vB2]; omega
      rw [h1, h2, h4, h3]
      simp only [show (w + 1 = u + 1) ↔ (w = u) by omega,
        show (w + 1 = v + 1) ↔ (w = v) by omega]
    rw [hg9_out] at g9
    have g10 : Runs subsetsProg 1
        (mkState 75 (mkRegs n m k (base + 3 * n + r) nextG u v 0 (nextG + (r + 1) * n)
          (base + (r + 1) * n) du1 dv1 c rest)
          (o' ++ rawLists ((List.range n).map fun w =>
            vG n m k r w :: if w = u then [vA n m k r w, vB1 n m k r]
              else if w = v then [vA n m k r w, vB2 n m k r] else [vA n m k r w])))
        (mkState 52 (mkRegs n m k (base + 3 * n + (r + 1)) nextG u v 0 (nextG + (r + 1) * n)
          (base + (r + 1) * n) du1 dv1 c rest)
          (o' ++ rawLists ((List.range n).map fun w =>
            vG n m k r w :: if w = u then [vA n m k r w, vB1 n m k r]
              else if w = v then [vA n m k r w, vB2 n m k r] else [vA n m k r w]))) :=
      sp_addConst (d := base + 3 * n + (r + 1)) (by omega) (sp_get (p := 75) (by omega) rfl) rfl
        (by funext i; fin_cases i <;> rfl) (by omega)
    exact ⟨1 + (n + 1) + 1 + (u + 1) + 1 + 1 + (v + 1) + 1 + tG + 1, by omega, du1, dv1,
      ((((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).trans
        g9).trans g10⟩
  set oG0 := oB2 ++ rawLists ((List.range n).map fun w =>
    vG n m k 0 w :: if w = u then [vA n m k 0 w, vB1 n m k 0]
      else if w = v then [vA n m k 0 w, vB2 n m k 0] else [vA n m k 0 w])
  set oG1 := oG0 ++ rawLists ((List.range n).map fun w =>
    vG n m k 1 w :: if w = u then [vA n m k 1 w, vB1 n m k 1]
      else if w = v then [vA n m k 1 w, vB2 n m k 1] else [vA n m k 1 w])
  set oG2 := oG1 ++ rawLists ((List.range n).map fun w =>
    vG n m k 2 w :: if w = u then [vA n m k 2 w, vB1 n m k 2]
      else if w = v then [vA n m k 2 w, vB2 n m k 2] else [vA n m k 2 w])
  obtain ⟨tg0, htg0, du1, dv1, sG0⟩ := hSubG_step 2 0 du0 dv0 oB2
  obtain ⟨tg1, htg1, du2, dv2, sG1⟩ := hSubG_step 1 1 du1 dv1 oG0
  obtain ⟨tg2, htg2, du3, dv3, sG2⟩ := hSubG_step 0 2 du2 dv2 oG1
  have sG_exit : Runs subsetsProg 1
      (mkState 52 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n)
        (base + 3 * n) du3 dv3 0 rest) oG2)
      (mkState 76 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n)
        (base + 3 * n) du3 dv3 0 rest) oG2) :=
    runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 52) (by omega) rfl) _ rfl oG2
  have hsubG_out : oG2 = oB2 ++ rawLists (subG n m k u v) := by
    simp only [oG2, oG1, oG0, subG, show List.range 3 = [0, 1, 2] by decide, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rawLists_append, List.append_assoc]
  rw [show base + 3 * n + 0 = base + 3 * n by omega,
    show nextG + 0 * n = nextG by omega, show base + 0 * n = base by omega] at sG0
  have sG := ((sG0.trans sG1).trans sG2).trans sG_exit
  rw [hsubG_out] at sG
  have hG := (((((p46.trans p47).trans p48).trans p49).trans p50).trans p51).trans sG
  refine ⟨_, ?_, du3, dv3, hG⟩
  set B := layerBase n m (k + 1)
  have hB1 : base + 6 * n + 12 = B := by simp [B, base, layerBase, layerSz, Nat.succ_mul]; omega
  have hB2 : nextG ≤ B := by omega
  have htg : tg0 + tg1 + tg2 ≤ 20 * (n + 1) * (B + u + v + n + 20) := by nlinarith
  nlinarith

private theorem run_oneLayer_D (n m k u v du3 dv3 : ℕ) (rest oG : List Bool) :
    let base := layerBase n m k
    ∃ t ≤ 20 * (n + 1) * (layerBase n m (k + 1) + u + v + n + m + 20),
      ∃ x2',
      Runs subsetsProg t
        (mkState 76 (mkRegs n m k (base + 3 * n + 3) (base + 3 * n + 6) u v 0
          (base + 3 * n + 6 + 3 * n) (base + 3 * n) du3 dv3 0 rest) oG)
        (mkState 2 (mkRegs n m (k + 1) (layerBase n m (k + 1)) (base + 3 * n + 6) u v 0
          (layerBase n m (k + 1)) x2' du3 dv3 0 rest)
          (oG ++ rawLists (subD1 n m k u ++ subD2 n m k v))) := by
  intro base
  set nextG := base + 3 * n + 6
  -- 76..86: subD1
  have p76 : Runs subsetsProg 1
      (mkState 76 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (base + 3 * n)
        du3 dv3 0 rest) oG)
      (mkState 77 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) 0 du3 dv3 0 rest)
        oG) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 76) (by omega) rfl) _ oG using 2
    funext i; fin_cases i <;> rfl
  have p77 : Runs subsetsProg (nextG + 1)
      (mkState 77 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) 0 du3 dv3 0 rest)
        oG)
      (mkState 78 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) nextG du3 dv3 0
        rest) oG) :=
    sp_addTo (c := nextG) (by omega) (sp_get (p := 77) (by omega) rfl) (by decide) (by decide)
      (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p78 : Runs subsetsProg (u + 1)
      (mkState 78 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) nextG du3 dv3 0
        rest) oG)
      (mkState 79 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (nextG + u) du3 dv3
        0 rest) oG) :=
    sp_addTo (by omega) (sp_get (p := 78) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p79 : Runs subsetsProg 1
      (mkState 79 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (nextG + u) du3 dv3
        0 rest) oG)
      (mkState 80 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (nextG + u) du3 dv3
        3 rest) oG) := sp_addConst (d := 3) (by omega) (sp_get (p := 79) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨td1, htd1, sD1⟩ := run_pairLoop_step (p0 := 80) (p1 := 81) (p2 := 82) (p3 := 83)
    (p4 := 84) (p5 := 85) (p6 := 86) (pExit := 87) (rCnt := rCol) (rStep := rN)
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega))
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 3 (nextG + 3 * n) (nextG + u) n
    (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (nextG + u) du3 dv3 3 rest) oG
    rfl rfl rfl rfl rfl
  have hd1_reg : Function.update (Function.update (Function.update
      (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n) (nextG + u) du3 dv3 3 rest)
      rCol []) rX1 (List.replicate (nextG + 3 * n + 3) true))
      rX2 (List.replicate (nextG + u + 3 * n) true) =
      mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + u + 3 * n)
        du3 dv3 0 rest := by
    funext i; fin_cases i <;> rfl
  rw [hd1_reg] at sD1
  have hd1_out : ((List.range 3).map fun i => [nextG + 3 * n + i, nextG + u + i * n]) =
      subD1 n m k u := by
    refine List.map_congr_left fun r _ => ?_; simp [vD1, vG, nextG, base]; omega
  rw [hd1_out] at sD1
  set oD1 := oG ++ rawLists (subD1 n m k u)
  -- 87..97: subD2
  have p87 : Runs subsetsProg 1
      (mkState 87 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3)
        (nextG + u + 3 * n) du3 dv3 0 rest) oD1)
      (mkState 88 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) 0 du3 dv3 0
        rest) oD1) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 87) (by omega) rfl) _ oD1 using 2
    funext i; fin_cases i <;> rfl
  have p88 : Runs subsetsProg (nextG + 1)
      (mkState 88 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) 0 du3 dv3 0
        rest) oD1)
      (mkState 89 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) nextG du3 dv3
        0 rest) oD1) :=
    sp_addTo (c := nextG) (by omega) (sp_get (p := 88) (by omega) rfl) (by decide) (by decide)
      (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p89 : Runs subsetsProg (v + 1)
      (mkState 89 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) nextG du3 dv3
        0 rest) oD1)
      (mkState 90 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + v)
        du3 dv3 0 rest) oD1) :=
    sp_addTo (by omega) (sp_get (p := 89) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p90 : Runs subsetsProg 1
      (mkState 90 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + v)
        du3 dv3 0 rest) oD1)
      (mkState 91 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + v)
        du3 dv3 3 rest) oD1) :=
    sp_addConst (d := 3) (by omega) (sp_get (p := 90) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨td2, htd2, sD2⟩ := run_pairLoop_step (p0 := 91) (p1 := 92) (p2 := 93) (p3 := 94)
    (p4 := 95) (p5 := 96) (p6 := 97) (pExit := 98) (rCnt := rCol) (rStep := rN)
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega))
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) 3 (nextG + 3 * n + 3) (nextG + v) n
    (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + v) du3 dv3 3 rest)
    oD1 rfl rfl rfl rfl rfl
  have hnextBase : nextG + 3 * n + 3 + 3 = layerBase n m (k + 1) := by
    simp [nextG, base, layerBase, layerSz, Nat.succ_mul]; omega
  have hd2_reg : Function.update (Function.update (Function.update
      (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (nextG + 3 * n + 3) (nextG + v) du3 dv3 3 rest)
      rCol []) rX1 (List.replicate (nextG + 3 * n + 3 + 3) true))
      rX2 (List.replicate (nextG + v + 3 * n) true) =
      mkRegs n m k (base + 3 * n + 3) nextG u v 0 (layerBase n m (k + 1)) (nextG + v + 3 * n)
        du3 dv3 0 rest := by
    rw [hnextBase]; funext i; fin_cases i <;> rfl
  rw [hd2_reg] at sD2
  have hd2_out : ((List.range 3).map fun i => [nextG + 3 * n + 3 + i, nextG + v + i * n]) =
      subD2 n m k v := by
    refine List.map_congr_left fun r _ => ?_; simp [vD2, vG, nextG, base]; omega
  rw [hd2_out] at sD2
  set oD2 := oD1 ++ rawLists (subD2 n m k v)
  -- 98..100: update rBase := rX1, rK += 1, loop to 2
  have p98 : Runs subsetsProg 1
      (mkState 98 (mkRegs n m k (base + 3 * n + 3) nextG u v 0 (layerBase n m (k + 1))
        (nextG + v + 3 * n) du3 dv3 0 rest) oD2)
      (mkState 99 (mkRegs n m k 0 nextG u v 0 (layerBase n m (k + 1)) (nextG + v + 3 * n)
        du3 dv3 0 rest) oD2) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 98) (by omega) rfl) _ oD2 using 2
    funext i; fin_cases i <;> rfl
  have p99 : Runs subsetsProg (layerBase n m (k + 1) + 1)
      (mkState 99 (mkRegs n m k 0 nextG u v 0 (layerBase n m (k + 1)) (nextG + v + 3 * n)
        du3 dv3 0 rest) oD2)
      (mkState 100 (mkRegs n m k (layerBase n m (k + 1)) nextG u v 0 (layerBase n m (k + 1))
        (nextG + v + 3 * n) du3 dv3 0 rest) oD2) :=
    sp_addTo (c := layerBase n m (k + 1)) (by omega) (sp_get (p := 99) (by omega) rfl)
      (by decide) (by decide) (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p100 : Runs subsetsProg 1
      (mkState 100 (mkRegs n m k (layerBase n m (k + 1)) nextG u v 0 (layerBase n m (k + 1))
        (nextG + v + 3 * n) du3 dv3 0 rest) oD2)
      (mkState 2 (mkRegs n m (k + 1) (layerBase n m (k + 1)) nextG u v 0 (layerBase n m (k + 1))
        (nextG + v + 3 * n) du3 dv3 0 rest) oD2) :=
    sp_addConst (d := k + 1) (by omega) (sp_get (p := 100) (by omega) rfl) rfl
      (by funext i; fin_cases i <;> rfl) (by omega)
  have hall := ((((p76.trans p77).trans p78).trans p79).trans sD1).trans
    (((((p87.trans p88).trans p89).trans p90).trans sD2).trans ((p98.trans p99).trans p100))
  have hout : oD2 = oG ++ rawLists (subD1 n m k u ++ subD2 n m k v) := by
    simp only [oD2, oD1, rawLists_append, List.append_assoc]
  rw [hout] at hall
  refine ⟨_, ?_, nextG + v + 3 * n, hall⟩
  set B := layerBase n m (k + 1)
  have hB1 : base + 6 * n + 12 = B := by simp [B, base, layerBase, layerSz, Nat.succ_mul]; omega
  have hB2 : nextG ≤ B := by omega
  nlinarith

private theorem run_oneLayer (n m k u v prevG u0 v0 x10 x20 du0 dv0 : ℕ)
    (rest o : List Bool)
    (hprev : if k = 0 then prevG = 0 else prevG = layerBase n m (k - 1) + 3 * n + 6) :
    let base := layerBase n m k
    ∃ t ≤ 85 * (n + 1) * (layerBase n m (k + 1) + u + v + n + m + 20),
      ∃ x2' du' dv',
      Runs subsetsProg t
        (mkState 2 (mkRegs n m k base prevG u0 v0 0 x10 x20 du0 dv0 0
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: rest))) o)
        (mkState 2 (mkRegs n m (k + 1) (layerBase n m (k + 1)) (base + 3 * n + 6) u v 0
          (layerBase n m (k + 1)) x2' du' dv' 0 rest)
          (o ++ rawLists (layerSubsets n m k u v))) := by
  obtain ⟨tA, htA, sA⟩ := run_oneLayer_A n m k u v prevG u0 v0 x10 x20 du0 dv0 rest o hprev
  obtain ⟨tB, htB, sB⟩ := run_oneLayer_B n m k u v prevG du0 dv0 rest (o ++ rawLists (subA n m k))
  obtain ⟨tG, htG, du3, dv3, sG⟩ := run_oneLayer_G n m k u v prevG du0 dv0 rest
    (o ++ rawLists (subA n m k) ++ rawLists (subB1 n m k ++ subB2 n m k))
  obtain ⟨tD, htD, x2', sD⟩ := run_oneLayer_D n m k u v du3 dv3 rest
    (o ++ rawLists (subA n m k) ++ rawLists (subB1 n m k ++ subB2 n m k) ++
      rawLists (subG n m k u v))
  have hout : o ++ rawLists (subA n m k) ++ rawLists (subB1 n m k ++ subB2 n m k) ++
      rawLists (subG n m k u v) ++ rawLists (subD1 n m k u ++ subD2 n m k v) =
      o ++ rawLists (layerSubsets n m k u v) := by
    simp only [layerSubsets, rawLists_append, List.append_assoc]
  rw [hout] at sD
  exact ⟨tA + tB + tG + tD, by nlinarith, x2', du3, dv3, ((sA.trans sB).trans sG).trans sD⟩

private theorem run_postETV (n m u1 v1 x1_1 x2_1 du1 dv1 : ℕ) (hm : 0 < m) (oL : List Bool) :
    let K := colK n m
    let bE := colBEnd n m
    let bs := colBSink n m
    let lastG := layerBase n m (m - 1) + 3 * n + 6
    ∃ t ≤ 80 * (bs + K + 20) ^ 2,
      Runs subsetsProg t
        (mkState 101 (mkRegs n m m bE lastG u1 v1 0 x1_1 x2_1 du1 dv1 0 []) oL)
        (mkState 139 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (bE + n + n)
          (bE + 2 * n + n) 0 []) (oL ++ rawLists (subE n m) ++ rawLists (subTV n m))) := by
  intro K bE bs lastG
  have hlastG_eq : lastG = layerBase n m (m - 1) + 3 * n + 6 := rfl
  -- 101..112: subE
  have p101 : Runs subsetsProg 1
      (mkState 101 (mkRegs n m m bE lastG u1 v1 0 x1_1 x2_1 du1 dv1 0 []) oL)
      (mkState 102 (mkRegs n m m bE lastG u1 v1 0 0 x2_1 du1 dv1 0 []) oL) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 101) (by omega) rfl) _ oL using 2
    funext i; fin_cases i <;> rfl
  have p102 : Runs subsetsProg (bE + 1)
      (mkState 102 (mkRegs n m m bE lastG u1 v1 0 0 x2_1 du1 dv1 0 []) oL)
      (mkState 103 (mkRegs n m m bE lastG u1 v1 0 bE x2_1 du1 dv1 0 []) oL) :=
    sp_addTo (c := bE) (by omega) (sp_get (p := 102) (by omega) rfl) (by decide) (by decide)
      (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p103 : Runs subsetsProg 1
      (mkState 103 (mkRegs n m m bE lastG u1 v1 0 bE x2_1 du1 dv1 0 []) oL)
      (mkState 104 (mkRegs n m m bE lastG u1 v1 0 bE 0 du1 dv1 0 []) oL) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 103) (by omega) rfl) _ oL using 2
    funext i; fin_cases i <;> rfl
  have p104 : Runs subsetsProg (lastG + 1)
      (mkState 104 (mkRegs n m m bE lastG u1 v1 0 bE 0 du1 dv1 0 []) oL)
      (mkState 105 (mkRegs n m m bE lastG u1 v1 0 bE lastG du1 dv1 0 []) oL) :=
    sp_addTo (c := lastG) (by omega) (sp_get (p := 104) (by omega) rfl) (by decide) (by decide)
      (by decide) rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p105 : Runs subsetsProg (n + 1)
      (mkState 105 (mkRegs n m m bE lastG u1 v1 0 bE lastG du1 dv1 0 []) oL)
      (mkState 106 (mkRegs n m m bE lastG u1 v1 (3 * n) bE lastG du1 dv1 0 []) oL) :=
    sp_addTo (by omega) (sp_get (p := 105) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨tE, htE, sE⟩ := run_pairLoop_const (p0 := 106) (p1 := 107) (p2 := 108) (p3 := 109)
    (p4 := 110) (p5 := 111) (p6 := 112) (pExit := 113) (rCnt := rW)
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega)) (subsetsProg_lt (by omega))
    (subsetsProg_lt (by omega))
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (sp_get (by omega) rfl) (sp_get (by omega) rfl)
    (sp_get (by omega) rfl) (by decide) (by decide) (by decide) (3 * n) bE lastG
    (mkRegs n m m bE lastG u1 v1 (3 * n) bE lastG du1 dv1 0 []) oL rfl rfl rfl rfl
  have hE_reg : Function.update (Function.update (Function.update
      (mkRegs n m m bE lastG u1 v1 (3 * n) bE lastG du1 dv1 0 []) rW [])
      rX1 (List.replicate (bE + 3 * n) true)) rX2 (List.replicate (lastG + 3 * n) true) =
      mkRegs n m m bE lastG u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 [] := by
    funext i; fin_cases i <;> rfl
  rw [hE_reg] at sE
  have hE_out : ((List.range (3 * n)).map fun i => [bE + i, lastG + i]) = subE n m := by
    have hsplit : List.range (3 * n) =
        (List.range 3).flatMap fun r => (List.range n).map fun v => r * n + v := by
      have := range'_mul_split 0 3 n
      rw [← List.range_eq_range'] at this
      rw [this]
      refine List.flatMap_congr fun r _ => ?_
      rw [Nat.zero_add, List.range'_eq_map_range]
    rw [hsplit, List.map_flatMap]
    refine List.flatMap_congr fun r _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, vE, vG, bE, hlastG_eq,
      show colBEnd n m + (r * n + v) = colBEnd n m + r * n + v by omega,
      show layerBase n m (m - 1) + 3 * n + 6 + (r * n + v) =
        layerBase n m (m - 1) + 3 * n + 6 + r * n + v by omega]
  rw [hE_out] at sE
  set oE := oL ++ rawLists (subE n m)
  -- 113..138: subTV
  have p113 : Runs subsetsProg 1
      (mkState 113 (mkRegs n m m bE lastG u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE)
      (mkState 114 (mkRegs n m m bE 0 u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 113) (by omega) rfl) _ oE using 2
    funext i; fin_cases i <;> rfl
  have p114 : Runs subsetsProg (bE + 1)
      (mkState 114 (mkRegs n m m bE 0 u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE)
      (mkState 115 (mkRegs n m m bE bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 114) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p115 : Runs subsetsProg 1
      (mkState 115 (mkRegs n m m bE bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE)
      (mkState 116 (mkRegs n m m 0 bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 115) (by omega) rfl) _ oE using 2
    funext i; fin_cases i <;> rfl
  have p116 : Runs subsetsProg (bs + 1)
      (mkState 116 (mkRegs n m m 0 bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE)
      (mkState 117 (mkRegs n m m bs bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 116) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p117 : Runs subsetsProg 1
      (mkState 117 (mkRegs n m m bs bE u1 v1 0 bs (lastG + 3 * n) du1 dv1 0 []) oE)
      (mkState 118 (mkRegs n m m bs bE u1 v1 0 bs 0 du1 dv1 0 []) oE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 117) (by omega) rfl) _ oE using 2
    funext i; fin_cases i <;> rfl
  have p118 : Runs subsetsProg (bE + 1)
      (mkState 118 (mkRegs n m m bs bE u1 v1 0 bs 0 du1 dv1 0 []) oE)
      (mkState 119 (mkRegs n m m bs bE u1 v1 0 bs bE du1 dv1 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 118) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p119 : Runs subsetsProg 1
      (mkState 119 (mkRegs n m m bs bE u1 v1 0 bs bE du1 dv1 0 []) oE)
      (mkState 120 (mkRegs n m m bs bE u1 v1 0 bs bE 0 dv1 0 []) oE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 119) (by omega) rfl) _ oE using 2
    funext i; fin_cases i <;> rfl
  have p120 : Runs subsetsProg (bE + 1)
      (mkState 120 (mkRegs n m m bs bE u1 v1 0 bs bE 0 dv1 0 []) oE)
      (mkState 121 (mkRegs n m m bs bE u1 v1 0 bs bE bE dv1 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 120) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p121 : Runs subsetsProg (n + 1)
      (mkState 121 (mkRegs n m m bs bE u1 v1 0 bs bE bE dv1 0 []) oE)
      (mkState 122 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) dv1 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 121) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p122 : Runs subsetsProg 1
      (mkState 122 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) dv1 0 []) oE)
      (mkState 123 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) 0 0 []) oE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 122) (by omega) rfl) _ oE using 2
    funext i; fin_cases i <;> rfl
  have p123 : Runs subsetsProg (bE + 1)
      (mkState 123 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) 0 0 []) oE)
      (mkState 124 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) bE 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 123) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p124 : Runs subsetsProg (n + 1)
      (mkState 124 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) bE 0 []) oE)
      (mkState 125 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) (bE + 2 * n) 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 124) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p125 : Runs subsetsProg (n + 1)
      (mkState 125 (mkRegs n m m bs bE u1 v1 0 bs bE (bE + n) (bE + 2 * n) 0 []) oE)
      (mkState 126 (mkRegs n m m bs bE u1 v1 n bs bE (bE + n) (bE + 2 * n) 0 []) oE) :=
    sp_addTo (by omega) (sp_get (p := 125) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨tTV, htTV, sTV⟩ := run_subTVLoop n bs bE (bE + n) (bE + 2 * n)
    (mkRegs n m m bs bE u1 v1 n bs bE (bE + n) (bE + 2 * n) 0 []) oE rfl rfl rfl rfl rfl rfl
  have hTV_reg : Function.update (Function.update (Function.update (Function.update
      (Function.update (mkRegs n m m bs bE u1 v1 n bs bE (bE + n) (bE + 2 * n) 0 []) rW [])
      rX1 (List.replicate (bs + n) true)) rX2 (List.replicate (bE + n) true))
      rDu (List.replicate (bE + n + n) true)) rDv (List.replicate (bE + 2 * n + n) true) =
      mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (bE + n + n) (bE + 2 * n + n) 0 [] := by
    funext i; fin_cases i <;> rfl
  rw [hTV_reg] at sTV
  have hTV_out : ((List.range n).map fun i => [bs + i, bE + i, bE + n + i, bE + 2 * n + i]) =
      subTV n m := by
    refine List.map_congr_left fun v _ => ?_; simp [tVtx, vE, bs, bE]
  rw [hTV_out] at sTV
  have hB := (((((p101.trans p102).trans p103).trans p104).trans p105).trans sE).trans
    ((((((((((((p113.trans p114).trans p115).trans p116).trans p117).trans p118).trans p119).trans
      p120).trans p121).trans p122).trans p123).trans p124).trans (p125.trans sTV))
  refine ⟨_, ?_, hB⟩
  set Q := bs + K + 20
  have hnQ : n ≤ Q := by simp only [Q, K, colK]; omega
  have hbEQ : bE ≤ bs := by simp only [bs, colBSink]; omega
  have hlast_le : lastG ≤ bs := by
    have h2 : layerBase n m (m - 1) + layerSz n = bE := by
      simp only [layerBase, bE, colBEnd]
      have hmul : (m - 1) * layerSz n + layerSz n = m * layerSz n := by
        rw [← Nat.succ_mul, show (m - 1).succ = m by omega]
      omega
    have hL : layerSz n = 6 * n + 12 := rfl
    simp only [lastG]
    omega
  have hQge : 20 ≤ Q := by simp only [Q]; omega
  have hQsq : Q ≤ Q ^ 2 := by nlinarith
  have htE' : tE ≤ 30 * Q ^ 2 := by
    have h1 : bE + lastG + 2 * (3 * n) + 7 ≤ 9 * Q := by omega
    have h2 : 3 * n * (bE + lastG + 2 * (3 * n) + 7) ≤ 3 * Q * (9 * Q) :=
      Nat.mul_le_mul (by omega) h1
    nlinarith
  have htTV' : tTV ≤ 30 * Q ^ 2 := by
    have h1 : bs + bE + (bE + n) + (bE + 2 * n) + 4 * n + 13 ≤ 12 * Q := by omega
    have h2 : n * (bs + bE + (bE + n) + (bE + 2 * n) + 4 * n + 13) ≤ Q * (12 * Q) :=
      Nat.mul_le_mul hnQ h1
    nlinarith
  omega

private theorem run_postTE (n m u1 v1 : ℕ) (hm : 0 < m) (oTV : List Bool) :
    let K := colK n m
    let bE := colBEnd n m
    let bs := colBSink n m
    ∃ t ≤ 85 * (bs + K + 20) ^ 2,
      ∃ x2e3, Runs subsetsProg t
        (mkState 139 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (bE + n + n)
          (bE + 2 * n + n) 0 []) oTV)
        (mkState 159 (mkRegs n m m bs bE u1 v1 0 (bs + n + 3 * m) x2e3 (K + 6 * n + 6 + 3)
          (bE + 2 * n + n) 0 []) (oTV ++ rawLists (subTE n m))) := by
  intro K bE bs
  -- 139..158: subTE
  have p139 : Runs subsetsProg 1
      (mkState 139 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (bE + n + n)
        (bE + 2 * n + n) 0 []) oTV)
      (mkState 140 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) 0 (bE + 2 * n + n) 0 []) oTV) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 139) (by omega) rfl) _ oTV using 2
    funext i; fin_cases i <;> rfl
  have p140 : Runs subsetsProg (n + 1)
      (mkState 140 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) 0 (bE + 2 * n + n) 0 []) oTV)
      (mkState 141 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (7 * n) (bE + 2 * n + n) 0 [])
        oTV) :=
    sp_addTo (by omega) (sp_get (p := 140) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p141 : Runs subsetsProg (m + 1)
      (mkState 141 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (7 * n) (bE + 2 * n + n) 0 [])
        oTV)
      (mkState 142 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (7 * n + 3 * m) (bE + 2 * n + n)
        0 []) oTV) :=
    sp_addTo (by omega) (sp_get (p := 141) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  set d1_0 := K + 6 * n + 6
  have p142 : Runs subsetsProg 1
      (mkState 142 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) (7 * n + 3 * m) (bE + 2 * n + n)
        0 []) oTV)
      (mkState 143 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) d1_0 (bE + 2 * n + n) 0 [])
        oTV) :=
    sp_addConst (d := d1_0) (by omega) (sp_get (p := 142) (by omega) rfl) rfl
      (by funext i; fin_cases i <;> rfl) (by simp [d1_0, K, colK]; omega)
  have p143 : Runs subsetsProg 1
      (mkState 143 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) d1_0 (bE + 2 * n + n) 0 []) oTV)
      (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n) (bE + n) d1_0 (bE + 2 * n + n) 3 [])
        oTV) := sp_addConst (d := 3) (by omega) (sp_get (p := 143) (by omega) rfl) rfl
    (by funext i; fin_cases i <;> rfl) (by omega)
  have hSubTE_step : ∀ (c r x2_in : ℕ) (o' : List Bool),
      ∃ t ≤ m * ((bs + n + r * m) + 2 * (d1_0 + r) + 3 * m * layerSz n + n + 10) +
          (d1_0 + r) + m + 6,
        ∃ x2_out, Runs subsetsProg t
          (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) x2_in (d1_0 + r)
            (bE + 2 * n + n) (c + 1) []) o')
          (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n + (r + 1) * m) x2_out
            (d1_0 + (r + 1)) (bE + 2 * n + n) c [])
            (o' ++ rawLists ((List.range m).map fun k =>
              [tEdge n m r k, vD1 n m k r, vD2 n m k r]))) := by
    intro c r x2_in o'
    have e1 : Runs subsetsProg 1
        (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) x2_in (d1_0 + r)
          (bE + 2 * n + n) (c + 1) []) o')
        (mkState 145 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) x2_in (d1_0 + r)
          (bE + 2 * n + n) c []) o') := by
      convert runs_decOrJump_succ (subsetsProg_lt (by omega)) (sp_get (p := 144) (by omega) rfl)
        (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) x2_in (d1_0 + r)
          (bE + 2 * n + n) (c + 1) []) (b := true) (tl := List.replicate c true)
        (by simp [mkRegs, rCol, List.replicate_succ]) o' using 2
      funext i; fin_cases i <;> rfl
    have e2 : Runs subsetsProg 1
        (mkState 145 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) x2_in (d1_0 + r)
          (bE + 2 * n + n) c []) o')
        (mkState 146 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) 0 (d1_0 + r)
          (bE + 2 * n + n) c []) o') := by
      convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 145) (by omega) rfl) _ o' using 2
      funext i; fin_cases i <;> rfl
    have e3 : Runs subsetsProg (d1_0 + r + 1)
        (mkState 146 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) 0 (d1_0 + r)
          (bE + 2 * n + n) c []) o')
        (mkState 147 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) (d1_0 + r) (d1_0 + r)
          (bE + 2 * n + n) c []) o') :=
      sp_addTo (by omega) (sp_get (p := 146) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    have e4 : Runs subsetsProg (m + 1)
        (mkState 147 (mkRegs n m m bs bE u1 v1 0 (bs + n + r * m) (d1_0 + r) (d1_0 + r)
          (bE + 2 * n + n) c []) o')
        (mkState 148 (mkRegs n m m bs bE u1 v1 m (bs + n + r * m) (d1_0 + r) (d1_0 + r)
          (bE + 2 * n + n) c []) o') :=
      sp_addTo (by omega) (sp_get (p := 147) (by omega) rfl) (by decide) (by decide) (by decide)
        rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
    obtain ⟨tK, htK, e5⟩ := run_subTELoop n m (bs + n + r * m) (d1_0 + r)
      (mkRegs n m m bs bE u1 v1 m (bs + n + r * m) (d1_0 + r) (d1_0 + r) (bE + 2 * n + n) c [])
      o' rfl rfl rfl rfl rfl
    have he5_reg : Function.update (Function.update (Function.update
        (mkRegs n m m bs bE u1 v1 m (bs + n + r * m) (d1_0 + r) (d1_0 + r)
          (bE + 2 * n + n) c []) rW [])
        rX1 (List.replicate (bs + n + r * m + m) true))
        rX2 (List.replicate (d1_0 + r + m * layerSz n) true) =
        mkRegs n m m bs bE u1 v1 0 (bs + n + (r + 1) * m) (d1_0 + r + m * layerSz n)
          (d1_0 + r) (bE + 2 * n + n) c [] := by
      rw [show bs + n + r * m + m = bs + n + (r + 1) * m by simp [Nat.succ_mul, Nat.add_assoc]]
      funext i; fin_cases i <;> rfl
    rw [he5_reg] at e5
    have he5_out : ((List.range m).map fun k =>
        [bs + n + r * m + k, d1_0 + r + k * layerSz n, d1_0 + r + k * layerSz n + 3]) =
        (List.range m).map fun k => [tEdge n m r k, vD1 n m k r, vD2 n m k r] := by
      refine List.map_congr_left fun k _ => ?_
      simp [tEdge, vD1, vD2, layerBase, bs, d1_0, K]; omega
    rw [he5_out] at e5
    have e6 : Runs subsetsProg 1
        (mkState 158 (mkRegs n m m bs bE u1 v1 0 (bs + n + (r + 1) * m) (d1_0 + r + m * layerSz n)
          (d1_0 + r) (bE + 2 * n + n) c [])
          (o' ++ rawLists ((List.range m).map fun k =>
            [tEdge n m r k, vD1 n m k r, vD2 n m k r])))
        (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n + (r + 1) * m) (d1_0 + r + m * layerSz n)
          (d1_0 + (r + 1)) (bE + 2 * n + n) c [])
          (o' ++ rawLists ((List.range m).map fun k =>
            [tEdge n m r k, vD1 n m k r, vD2 n m k r]))) :=
      sp_addConst (d := d1_0 + (r + 1)) (by omega) (sp_get (p := 158) (by omega) rfl) rfl
        (by funext i; fin_cases i <;> rfl) (by omega)
    exact ⟨1 + 1 + (d1_0 + r + 1) + (m + 1) + tK + 1, by omega, d1_0 + r + m * layerSz n,
      ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6⟩
  set oTE0 := oTV ++ rawLists
    ((List.range m).map fun k => [tEdge n m 0 k, vD1 n m k 0, vD2 n m k 0])
  set oTE1 := oTE0 ++ rawLists
    ((List.range m).map fun k => [tEdge n m 1 k, vD1 n m k 1, vD2 n m k 1])
  set oTE2 := oTE1 ++ rawLists
    ((List.range m).map fun k => [tEdge n m 2 k, vD1 n m k 2, vD2 n m k 2])
  obtain ⟨te0, hte0, x2e1, sTE0⟩ := hSubTE_step 2 0 (bE + n) oTV
  obtain ⟨te1, hte1, x2e2, sTE1⟩ := hSubTE_step 1 1 x2e1 oTE0
  obtain ⟨te2, hte2, x2e3, sTE2⟩ := hSubTE_step 0 2 x2e2 oTE1
  have sTE_exit : Runs subsetsProg 1
      (mkState 144 (mkRegs n m m bs bE u1 v1 0 (bs + n + 3 * m) x2e3 (d1_0 + 3)
        (bE + 2 * n + n) 0 []) oTE2)
      (mkState 159 (mkRegs n m m bs bE u1 v1 0 (bs + n + 3 * m) x2e3 (d1_0 + 3)
        (bE + 2 * n + n) 0 []) oTE2) :=
    runs_decOrJump_zero (subsetsProg_lt (by omega)) (sp_get (p := 144) (by omega) rfl) _ rfl oTE2
  have hTE_out : oTE2 = oTV ++ rawLists (subTE n m) := by
    simp only [oTE2, oTE1, oTE0, subTE, show List.range 3 = [0, 1, 2] by decide, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rawLists_append, List.append_assoc]
  rw [show bs + n + 0 * m = bs + n by omega, show d1_0 + 0 = d1_0 by omega] at sTE0
  have sTE := ((sTE0.trans sTE1).trans sTE2).trans sTE_exit
  rw [hTE_out] at sTE
  have hTE := ((((p139.trans p140).trans p141).trans p142).trans p143).trans sTE
  refine ⟨_, ?_, x2e3, hTE⟩
  set Q := bs + K + 20
  have hnQ : n ≤ Q := by simp only [Q, K, colK]; omega
  have hmQ : m ≤ Q := by simp only [Q, K, colK]; omega
  have hbEQ : bE ≤ bs := by simp only [bs, colBSink]; omega
  have hml : m * layerSz n ≤ bE := by simp only [bE, colBEnd]; omega
  have h3ml : 3 * m * layerSz n = 3 * (m * layerSz n) := by ring
  have hd1_le : d1_0 ≤ bs := by
    have h1 : layerSz n ≤ m * layerSz n := Nat.le_mul_of_pos_left _ hm
    have hL : layerSz n = 6 * n + 12 := rfl
    simp only [d1_0, bs, colBSink, colBEnd, K, colK] at h1 ⊢; omega
  have hQge : 20 ≤ Q := by simp only [Q]; omega
  have hQsq : Q ≤ Q ^ 2 := by nlinarith
  have hte' : te0 + te1 + te2 ≤ 80 * Q ^ 2 := by
    have hb0 : bs + n + 0 * m + 2 * (d1_0 + 0) + 3 * m * layerSz n + n + 10 ≤ 12 * Q := by omega
    have hb1 : bs + n + 1 * m + 2 * (d1_0 + 1) + 3 * m * layerSz n + n + 10 ≤ 12 * Q := by omega
    have hb2 : bs + n + 2 * m + 2 * (d1_0 + 2) + 3 * m * layerSz n + n + 10 ≤ 12 * Q := by omega
    have h0 := Nat.mul_le_mul hmQ hb0
    have h1 := Nat.mul_le_mul hmQ hb1
    have h2 := Nat.mul_le_mul hmQ hb2
    nlinarith
  omega

private theorem run_postClean (n m u1 v1 x2e3 : ℕ) (oTE : List Bool) :
    let K := colK n m
    let bE := colBEnd n m
    let bs := colBSink n m
    ∃ t ≤ 15 * (bs + K + 20) ^ 2,
      ∃ regs, Runs subsetsProg t
        (mkState 159 (mkRegs n m m bs bE u1 v1 0 (bs + n + 3 * m) x2e3 (K + 6 * n + 6 + 3)
          (bE + 2 * n + n) 0 []) oTE)
        (mkState 166 regs (oTE ++ rawLists [List.range bs])) := by
  intro K bE bs
  set d1_0 := K + 6 * n + 6
  -- 159..166: X_clean
  have p159 : Runs subsetsProg 1
      (mkState 159 (mkRegs n m m bs bE u1 v1 0 (bs + n + 3 * m) x2e3 (d1_0 + 3)
        (bE + 2 * n + n) 0 []) oTE)
      (mkState 160 (mkRegs n m m bs bE u1 v1 0 0 x2e3 (d1_0 + 3) (bE + 2 * n + n) 0 []) oTE) := by
    convert runs_clear (subsetsProg_lt (by omega)) (sp_get (p := 159) (by omega) rfl) _ oTE using 2
    funext i; fin_cases i <;> rfl
  have p160 : Runs subsetsProg (bs + 1)
      (mkState 160 (mkRegs n m m bs bE u1 v1 0 0 x2e3 (d1_0 + 3) (bE + 2 * n + n) 0 []) oTE)
      (mkState 161 (mkRegs n m m bs bE u1 v1 bs 0 x2e3 (d1_0 + 3) (bE + 2 * n + n) 0 []) oTE) :=
    sp_addTo (by omega) (sp_get (p := 160) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  obtain ⟨tC, htC, sC⟩ := run_cleanLoop bs 0
    (mkRegs n m m bs bE u1 v1 bs 0 x2e3 (d1_0 + 3) (bE + 2 * n + n) 0 []) oTE rfl rfl rfl
  have p165 := runs_emitLit (subsetsProg_lt (by omega)) (sp_get (p := 165) (by omega) rfl)
    (Function.update (Function.update
      (mkRegs n m m bs bE u1 v1 bs 0 x2e3 (d1_0 + 3) (bE + 2 * n + n) 0 []) rW [])
      rX1 (List.replicate (0 + bs) true))
    (oTE ++ ((List.range' 0 bs).flatMap fun a => List.replicate (2 * a) true ++ sep))
  have hclean_out :
      oTE ++ ((List.range' 0 bs).flatMap fun a => List.replicate (2 * a) true ++ sep) ++ [false] =
      oTE ++ rawLists [List.range bs] := by
    rw [List.append_assoc, ← rawLists_single_range, ← List.range_eq_range']
    simp [rawLists]
  rw [hclean_out] at p165
  refine ⟨_, ?_, _, ((p159.trans p160).trans sC).trans p165⟩
  set Q := bs + K + 20
  have hQge : 20 ≤ Q := by simp only [Q]; omega
  have hQsq : Q ≤ Q ^ 2 := by nlinarith
  have htC' : tC ≤ 10 * Q ^ 2 := by
    have h1 : 0 + bs + 4 ≤ 2 * Q := by omega
    have h2 := Nat.mul_le_mul (show bs ≤ Q by omega) h1
    nlinarith
  omega

private theorem subsetsProg_runs (n : ℕ) (es : List (ℕ × ℕ)) (hm : 0 < es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∃ t ≤ 500 * (colBSink n es.length + colK n es.length + 20) ^ 2,
      ∃ regs, Runs subsetsProg t (initRM (encodeE n es))
        (mkState 166 regs (rawLists (gjmpSubsets (colK n es.length) (colBSink n es.length)
          (colPreds n es)))) := by
  set m := es.length
  set K := colK n m
  set bE := colBEnd n m
  set bs := colBSink n m
  have hinit : initRegs (encodeE n es) = mkRegs n m 0 0 0 0 0 0 0 0 0 0 0 (edgeBits es) := by
    funext i; fin_cases i
    · exact unN_encodeE n es
    · exact unM_encodeE n es
    all_goals try rfl
    · exact unTail_encodeE n es
  have p0 : Runs subsetsProg (n + 1) (initRM (encodeE n es))
      (mkState 1 (mkRegs n m 0 n 0 0 0 0 0 0 0 0 0 (edgeBits es)) []) := by
    unfold initRM; rw [hinit]
    exact sp_addTo (by omega) (sp_get (p := 0) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by omega)
  have p1 : Runs subsetsProg (m + 1)
      (mkState 1 (mkRegs n m 0 n 0 0 0 0 0 0 0 0 0 (edgeBits es)) [])
      (mkState 2 (mkRegs n m 0 K 0 0 0 0 0 0 0 0 0 (edgeBits es)) []) :=
    sp_addTo (by omega) (sp_get (p := 1) (by omega) rfl) (by decide) (by decide) (by decide)
      rfl rfl rfl (by funext i; fin_cases i <;> rfl) (by simp [K, colK])
  have hloop : ∀ (k : ℕ) (es_rem : List (ℕ × ℕ)) (prevG u0 v0 x10 x20 du0 dv0 : ℕ) (o : List Bool),
      k + es_rem.length = m → (∀ i < es_rem.length, es_rem.getD i (0, 0) = es.getD (k + i) (0, 0)) →
      (∀ e ∈ es_rem, e.1 < n ∧ e.2 < n) →
      (if k = 0 then prevG = 0 else prevG = layerBase n m (k - 1) + 3 * n + 6) →
      ∃ t ≤ es_rem.length * (85 * (n + 1) * (bE + 3 * n + m + 20)),
        ∃ prevG' u' v' x1' x2' du' dv',
          (if k + es_rem.length = 0 then prevG' = 0
            else prevG' = layerBase n m (k + es_rem.length - 1) + 3 * n + 6) ∧
          Runs subsetsProg t
            (mkState 2 (mkRegs n m k (layerBase n m k) prevG u0 v0 0 x10 x20 du0 dv0 0
              (edgeBits es_rem)) o)
            (mkState 2 (mkRegs n m (k + es_rem.length) (layerBase n m (k + es_rem.length))
              prevG' u' v' 0 x1' x2' du' dv' 0 [])
              (o ++ rawLists ((List.range es_rem.length).flatMap fun i =>
                layerSubsets n m (k + i) (es.getD (k + i) (0, 0)).1
                  (es.getD (k + i) (0, 0)).2))) := by
    intro k es_rem
    induction es_rem generalizing k with
    | nil =>
      intro prevG u0 v0 x10 x20 du0 dv0 o _ _ _ hprev
      exact ⟨0, by omega, prevG, u0, v0, x10, x20, du0, dv0, by simpa using hprev, by
        simpa [edgeBits, rawLists] using Runs.refl⟩
    | cons e rest ih =>
      intro prevG u0 v0 x10 x20 du0 dv0 o hkm hget hlt hprev
      have he_eq : e = es.getD k (0, 0) := by simpa using hget 0 (by simp)
      have he_lt := hlt e (List.mem_cons_self)
      have hx : edgeBits (e :: rest) =
          List.replicate e.1 true ++ false ::
            (List.replicate e.2 true ++ false :: edgeBits rest) := by
        simp [edgeBits, List.append_assoc]
      obtain ⟨t1, ht1, x2', du', dv', s1⟩ := run_oneLayer n m k e.1 e.2 prevG u0 v0 x10 x20 du0 dv0
        (edgeBits rest) o hprev
      rw [← hx] at s1
      obtain ⟨t2, ht2, prevG', u', v', x1', x2'', du'', dv'', hprev', s2⟩ := ih (k + 1)
        (layerBase n m k + 3 * n + 6) e.1 e.2 (layerBase n m (k + 1)) x2' du' dv'
        (o ++ rawLists (layerSubsets n m k e.1 e.2))
        (by simp at hkm; omega)
        (fun i hi => by
          have := hget (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        (fun e' he' => hlt e' (List.mem_cons_of_mem _ he')) (by simp)
      have hk1 : k + 1 + rest.length = k + (e :: rest).length := by simp; omega
      have hout : o ++ rawLists (layerSubsets n m k e.1 e.2) ++
          rawLists ((List.range rest.length).flatMap fun i =>
            layerSubsets n m (k + 1 + i) (es.getD (k + 1 + i) (0, 0)).1
              (es.getD (k + 1 + i) (0, 0)).2) =
          o ++ rawLists ((List.range (e :: rest).length).flatMap fun i =>
            layerSubsets n m (k + i) (es.getD (k + i) (0, 0)).1
              (es.getD (k + i) (0, 0)).2) := by
        rw [List.append_assoc, ← rawLists_append, List.length_cons, List.range_succ_eq_map,
          List.flatMap_cons, List.flatMap_map, he_eq]
        congr 2; congr 1
        refine List.flatMap_congr fun i _ => ?_
        simp [Nat.add_assoc, Nat.add_comm 1 i]
      rw [hk1] at hprev' s2
      rw [hout] at s2
      refine ⟨t1 + t2, ?_, prevG', u', v', x1', x2'', du'', dv'', hprev', s1.trans s2⟩
      have hlb : layerBase n m (k + 1) ≤ bE := by
        simp only [bE, colBEnd, layerBase]
        have : k + 1 ≤ m := by simp at hkm; omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
      have ht1' : t1 ≤ 85 * (n + 1) * (bE + 3 * n + m + 20) := by
        have : layerBase n m (k + 1) + e.1 + e.2 + n + m + 20 ≤ bE + 3 * n + m + 20 := by omega
        exact ht1.trans (Nat.mul_le_mul_left _ this)
      rw [List.length_cons, Nat.succ_mul]; omega
  obtain ⟨tL, htL, lastG, u1, v1, x1_1, x2_1, du1, dv1, hlastG, sL⟩ := hloop 0 es 0 0 0 0 0 0 0 []
    (by simp [m]) (fun i _ => by simp) hes (by simp)
  have hlastG_eq : lastG = layerBase n m (m - 1) + 3 * n + 6 := by
    have hm0 : m ≠ 0 := by omega
    simp only [Nat.zero_add, m, hm0, ite_false] at hlastG
    exact hlastG
  simp only [Nat.zero_add, layerBase, Nat.zero_mul, Nat.add_zero] at sL
  rw [show K + m * layerSz n = bE from rfl, hlastG_eq] at sL
  set oL := [] ++ rawLists ((List.range m).flatMap fun k =>
    layerSubsets n m k (es.getD k (0, 0)).1 (es.getD k (0, 0)).2)
  have p2_exit : Runs subsetsProg 1
      (mkState 2 (mkRegs n m m bE (layerBase n m (m - 1) + 3 * n + 6)
        u1 v1 0 x1_1 x2_1 du1 dv1 0 []) oL)
      (mkState 101 (mkRegs n m m bE (layerBase n m (m - 1) + 3 * n + 6)
        u1 v1 0 x1_1 x2_1 du1 dv1 0 []) oL) := by
    have h := runs_brZero (subsetsProg_lt (by omega)) (sp_get (p := 2) (by omega) rfl)
      (mkRegs n m m bE (layerBase n m (m - 1) + 3 * n + 6) u1 v1 0 x1_1 x2_1 du1 dv1 0 []) oL
    simpa [mkRegs, rEs] using h
  obtain ⟨tETV, htETV, sETV⟩ := run_postETV n m u1 v1 x1_1 x2_1 du1 dv1 hm oL
  obtain ⟨tTE, htTE, x2e3, sTE⟩ := run_postTE n m u1 v1 hm
    (oL ++ rawLists (subE n m) ++ rawLists (subTV n m))
  obtain ⟨tCl, htCl, regs, sCl⟩ := run_postClean n m u1 v1 x2e3
    (oL ++ rawLists (subE n m) ++ rawLists (subTV n m) ++ rawLists (subTE n m))
  have hall := ((((((p0.trans p1).trans sL).trans p2_exit).trans sETV).trans sTE).trans sCl)
  have hout : oL ++ rawLists (subE n m) ++ rawLists (subTV n m) ++ rawLists (subTE n m) ++
      rawLists [List.range bs] = rawLists (gjmpSubsets K bs (colPreds n es)) := by
    simp only [oL, K, bs, m, List.nil_append]
    rw [gjmpSubsets_colPreds_eq]
    simp only [rawLists_append, List.append_assoc]
  rw [hout] at hall
  refine ⟨_, ?_, regs, hall⟩
  set Q := bs + K + 20
  have hnQ : n ≤ Q := by simp only [Q, K, colK]; omega
  have hmQ : m ≤ Q := by simp only [Q, K, colK]; omega
  have hbEQ : bE ≤ bs := by simp only [bs, colBSink]; omega
  have hml : m * layerSz n ≤ bE := by simp only [bE, colBEnd]; omega
  have hmn : m * (n + 1) ≤ bs := by
    have h1 : 6 * (m * n) + 12 * m = m * layerSz n := by unfold layerSz; ring
    have h2 : m * (n + 1) = m * n + m := by ring
    omega
  have hQge : 20 ≤ Q := by simp only [Q]; omega
  have hQsq : Q ≤ Q ^ 2 := by nlinarith
  have htL' : tL ≤ 300 * Q ^ 2 := by
    have h1 : bE + 3 * n + m + 20 ≤ 3 * Q := by simp only [Q, K, colK]; omega
    have h2 : m * (85 * (n + 1) * (bE + 3 * n + m + 20)) =
        85 * (m * (n + 1)) * (bE + 3 * n + m + 20) := by ring
    have h3 : (m * (n + 1)) * (bE + 3 * n + m + 20) ≤ bs * (3 * Q) :=
      Nat.mul_le_mul hmn h1
    have h4 : bs * (3 * Q) ≤ 3 * Q ^ 2 := by
      have : bs ≤ Q := by simp only [Q]; omega
      nlinarith
    nlinarith
  omega

/-! ### Polynomial-time reduction and main theorem -/

private theorem encodeE_length_bounds (n : ℕ) (es : List (ℕ × ℕ)) :
    n ≤ (encodeE n es).length ∧ es.length ≤ (encodeE n es).length := by
  have he : ∀ l : List (ℕ × ℕ), l.length ≤ (edgeBits l).length := by
    intro l
    induction l with
    | nil => simp [edgeBits]
    | cons e l ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  rw [encodeE_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  have := he es
  omega

private noncomputable def permFuelPoly : Polynomial ℕ := Polynomial.C 10000 * (Polynomial.X + 1) ^ 4
private noncomputable def subsFuelPoly : Polynomial ℕ :=
  Polynomial.C 500000 * (Polynomial.X + 1) ^ 4

private noncomputable def emitRawPerm (x : List Bool) : List Bool :=
  readOut ((rmStep permProg)^[(bitEncode
    (delimit (List.replicate (permFuelPoly.eval x.length) false) ++ initRM x)).length + 1]
    (initRM x))

private noncomputable def emitRawSubs (x : List Bool) : List Bool :=
  readOut ((rmStep subsetsProg)^[(bitEncode
    (delimit (List.replicate (subsFuelPoly.eval x.length) false) ++ initRM x)).length + 1]
    (initRM x))

private noncomputable def colToPermGen (x : List Bool) : List Bool :=
  delimit (uListToBin (emitRawPerm x)) ++ uListsToBin (emitRawSubs x)

private theorem poly_emitRawPerm : IsPolyTime emitRawPerm :=
  polyIter permFuelPoly (progBoundAux 0 permProg) poly_initRM (poly_rmStep permProg)
    poly_readOut (rmStep_length_le permProg)

private theorem poly_emitRawSubs : IsPolyTime emitRawSubs := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ s, (rmStep subsetsProg s).length ≤ s.length + c :=
    ⟨progBoundAux 0 subsetsProg, rmStep_length_le subsetsProg⟩
  exact polyIter subsFuelPoly c poly_initRM (poly_rmStep subsetsProg) poly_readOut hc

private theorem poly_colToPermGen : IsPolyTime colToPermGen := by
  have hf : ∀ (f g : List Bool → List Bool), IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun x => delimit (uListToBin (f x)) ++ uListsToBin (g x)) := fun _ _ hf hg =>
    polyPack (hf.comp poly_uListToBin) (hg.comp poly_uListsToBin)
  exact hf emitRawPerm emitRawSubs poly_emitRawPerm poly_emitRawSubs

private theorem colToPermGen_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (hm : 0 < es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    colToPermGen (encodeE n es) = bitEncode (colInst n es) := by
  set x := encodeE n es
  have ⟨hn, hmL⟩ := encodeE_length_bounds n es
  have hQ : colBSink n es.length + colK n es.length + 20 ≤ 30 * (x.length + 1) ^ 2 := by
    simp only [colBSink, colBEnd, colK, layerSz]
    have hmul : es.length * n ≤ (x.length + 1) ^ 2 := by nlinarith
    nlinarith
  have hperm : emitRawPerm x = rawTuple (gjmpPerm (colK n es.length) (colBSink n es.length)) := by
    obtain ⟨t, ht, regs, hrun⟩ := permProg_runs n es
    have hle : t ≤ permFuelPoly.eval x.length := by
      have hp : permFuelPoly.eval x.length = 10000 * (x.length + 1) ^ 4 := by
        simp [permFuelPoly]
      rw [hp]
      have hsq : (colBSink n es.length + colK n es.length + 10) ^ 2 ≤
          (30 * (x.length + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : (30 * (x.length + 1) ^ 2) ^ 2 = 900 * (x.length + 1) ^ 4 := by ring
      omega
    have hfix : rmStep permProg (mkState 19 regs
        (rawTuple (gjmpPerm (colK n es.length) (colBSink n es.length)))) =
        mkState 19 regs (rawTuple (gjmpPerm (colK n es.length) (colBSink n es.length))) :=
      runs_halt (prog := permProg) (p := 19) (by decide) rfl _ _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle.trans (fuel_steps_le permFuelPoly initRM x))
    have heq : (rmStep permProg)^[(bitEncode
        (delimit (List.replicate (permFuelPoly.eval x.length) false) ++ initRM x)).length + 1]
        (initRM x) =
        mkState 19 regs (rawTuple (gjmpPerm (colK n es.length) (colBSink n es.length))) := by
      rw [hd, Nat.add_comm, Function.iterate_add_apply, hrun, Function.iterate_fixed hfix]
    unfold emitRawPerm
    rw [heq, readOut_mkState]
  have hsubs : emitRawSubs x =
      rawLists (gjmpSubsets (colK n es.length) (colBSink n es.length) (colPreds n es)) := by
    obtain ⟨t, ht, regs, hrun⟩ := subsetsProg_runs n es hm hes
    have hle : t ≤ subsFuelPoly.eval x.length := by
      have hp : subsFuelPoly.eval x.length = 500000 * (x.length + 1) ^ 4 := by
        simp [subsFuelPoly]
      rw [hp]
      have hsq : (colBSink n es.length + colK n es.length + 20) ^ 2 ≤
          (30 * (x.length + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hQ 2
      have : (30 * (x.length + 1) ^ 2) ^ 2 = 900 * (x.length + 1) ^ 4 := by ring
      omega
    have hfix : rmStep subsetsProg (mkState 166 regs
        (rawLists (gjmpSubsets (colK n es.length) (colBSink n es.length) (colPreds n es)))) =
        mkState 166 regs
          (rawLists (gjmpSubsets (colK n es.length) (colBSink n es.length) (colPreds n es))) :=
      runs_halt (subsetsProg_lt (by omega)) (sp_get (p := 166) (by omega) rfl) _ _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle.trans (fuel_steps_le subsFuelPoly initRM x))
    have heq : (rmStep subsetsProg)^[(bitEncode
        (delimit (List.replicate (subsFuelPoly.eval x.length) false) ++ initRM x)).length + 1]
        (initRM x) =
        mkState 166 regs
          (rawLists (gjmpSubsets (colK n es.length) (colBSink n es.length) (colPreds n es))) := by
      rw [hd, Nat.add_comm, Function.iterate_add_apply, hrun, Function.iterate_fixed hfix]
    unfold emitRawSubs
    rw [heq, readOut_mkState]
  unfold colToPermGen
  rw [hperm, hsubs, uListToBin_eq, uListsToBin_eq]
  rfl

private theorem reduceCol_good (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 0 < n ∧ 0 < es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by omega, by simp, ?_⟩
    decide
  | some φ =>
    have hg := colGood_colSt φ
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, by have := hg.three_le; omega, ?_, ?_⟩
    · have : (0, 1) ∈ (colSt φ).em.reverse := List.mem_reverse.2 hg.palette.1
      exact List.length_pos_of_mem this
    · intro e he; exact hg.em_lt e (List.mem_reverse.1 he)

/-- **SAT reduces to PERMUTATION GENERATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey, Johnson, Miller and Papadimitriou (1980), as stated in
H. U. Simon, *The Word Problem for Products of Symmetric Groups*, arXiv:2506.13655, §3.1, Theorem
3.1(1) and reference [2]. -/
public theorem satDec_polyManyOneRed_permutationGeneration :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec permutationGenerationDec := by
  classical
  refine ⟨colToPermGen ∘ reduceCol, isPolyTime_reduceCol.comp poly_colToPermGen, fun x => ?_⟩
  obtain ⟨n, es, hred, hn, hm, hes⟩ := reduceCol_good x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hred,
    colToPermGen_encodeE n es hm (fun e he => ⟨(hes e he).1, (hes e he).2.1⟩)]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hes]
  unfold permutationGenerationDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode
    (α := PermutationGenerationInstance), decide_eq_true_eq]
  have hwf := colInst_wellFormed (n := n) (es := es) hn hm hes
  have hfeas := colInst_feasible_iff (n := n) (es := es) hn hm hes
  exact ⟨fun ⟨_, hc⟩ => ⟨hwf, hfeas.2 hc⟩,
    fun ⟨_, hf⟩ => ⟨fun e he => ⟨(hes e he).1, (hes e he).2.1⟩, hfeas.1 hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
