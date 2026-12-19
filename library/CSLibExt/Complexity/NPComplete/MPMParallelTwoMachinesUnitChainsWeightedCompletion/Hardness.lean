/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-hardness of `PMPM2|chains; p_i=1|Σw_iC_i`

This module proves `satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion`,
establishing a canonical polynomial-time many-one reduction from `Cslib.CookLevin.satDec` to
`mpmParallelTwoMachinesUnitChainsWeightedCompletionDec`.

The proof composes the repository's SAT-to-3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`)
with the three-stage combinatorial reduction (`Internal.Reduction`, `Internal.ThreeDMToFourBin`,
`Internal.ColorToFourBin`: loopless 3-COLOR to 3-dimensional matching, to exact 4-bin packing, to
`PMPM2|chains; p_i=1|Σw_iC_i`) and a polynomial-time bitstring encoder built from finite-state
streaming scans and the multi-stack `TM2` primitives in `Internal.PolyComponents`. This
construction is derived here and is not claimed to follow the literature proofs cited for the
problem's NP-hardness:
V. G. Timkovsky (1998) (not read; unverified), V. G. Timkovsky (2003) (not read; unverified),
P. Brucker and S. Knust's classification (not read; unverified), and P. Brucker (2007), Chapter 10
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

open Computability
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Internal

-- ============================================================================
-- Unary size extractors and polynomial-time arithmetic combinators
-- ============================================================================

private def uNStep (st b : Bool) : Bool × List Bool :=
  if st then if b then (true, [true]) else (false, []) else (false, [])

private def uN : List Bool → List Bool := scan uNStep (fun _ => []) true

private def uMStep (st : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if st = 0 then if b then (0, []) else (1, [])
  else if st = 1 then if b then (1, []) else (2, [])
  else if b then (2, []) else (1, [true])

private def uM : List Bool → List Bool := scan uMStep (fun _ => []) 0

private theorem uN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    uN (encodeE n es) = List.replicate n true := by
  have hF : ∀ r, scan uNStep (fun _ => []) false r = [] := fun r => by
    induction r with | nil => rfl | cons b _ ih => cases b <;> simpa [scan, uNStep] using ih
  have hT : ∀ k r, scan uNStep (fun _ => []) true (List.replicate k true ++ false :: r) =
      List.replicate k true := fun k r => by
    induction k with
    | zero => simpa [scan, uNStep] using hF r
    | succ k ih => simpa [List.replicate_succ, scan, uNStep] using ih
  exact hT n (edgeBits es)

private theorem uM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    uM (encodeE n es) = List.replicate es.length true := by
  have h0 : ∀ k r, scan uMStep (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      scan uMStep (fun _ => []) 1 r := fun k r => by
    induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ, scan, uMStep] using ih
  have h1 : ∀ k r, scan uMStep (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      scan uMStep (fun _ => []) 2 r := fun k r => by
    induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ, scan, uMStep] using ih
  have h2 : ∀ k r, scan uMStep (fun _ => []) 2 (List.replicate k true ++ false :: r) =
      true :: scan uMStep (fun _ => []) 1 r := fun k r => by
    induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ, scan, uMStep] using ih
  have he : ∀ l : List (ℕ × ℕ), scan uMStep (fun _ => []) 1 (edgeBits l) =
      List.replicate l.length true := fun l => by
    induction l with
    | nil => rfl
    | cons uv l ih =>
      have heb : edgeBits (uv :: l) =
          List.replicate uv.1 true ++ false ::
            (List.replicate uv.2 true ++ false :: edgeBits l) := by
        simp [edgeBits, List.append_assoc]
      rw [heb, h1, h2, ih, List.length_cons, List.replicate_succ]
  exact (h0 n (edgeBits es)).trans (he es)

private theorem polyConstBits (w : List Bool) : IsPolyTime (fun _ : List Bool => w) := by
  have h := polyScan (fun () _ => ((), ([] : List Bool))) (fun () => w) ()
  have heq : scan (fun () _ => ((), ([] : List Bool))) (fun () => w) () = fun _ => w :=
    funext fun x => by induction x with | nil => rfl | cons _ _ ih => simpa [scan] using ih
  rwa [heq] at h

private theorem polyScale (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (k * (f x).length) true) := by
  have hsc := polyScan (fun () _ => ((), List.replicate k true)) (fun () => []) ()
  have hfeq : ∀ l : List Bool, scan (fun () _ => ((), List.replicate k true)) (fun () => []) () l =
      List.replicate (k * l.length) true := fun l => by
    induction l with
    | nil => simp [scan]
    | cons _ l ih =>
      simp only [scan, ih, List.length_cons, Nat.mul_succ, List.replicate_add, Nat.add_comm]
  have h := hf.comp hsc
  rwa [show scan (fun () _ => ((), List.replicate k true)) (fun () => []) () ∘ f =
    fun x => List.replicate (k * (f x).length) true from funext fun x => hfeq (f x)] at h

private theorem polyNorm {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (f x).length true) := by
  have h := polyScale 1 hf
  have heq : (fun x => List.replicate (1 * (f x).length) true) =
      fun x => List.replicate (f x).length true := funext fun x => by simp
  rwa [heq] at h

private theorem polyPred {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate ((f x).length - 1) true) := by
  let st : Bool → Bool → Bool × List Bool :=
    fun first _ => if first then (false, []) else (false, [true])
  have hsc := polyScan st (fun _ => []) true
  have hF : ∀ l : List Bool, scan st (fun _ => []) false l =
      List.replicate l.length true := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [scan, st, ih, List.replicate_succ]
  have hT : ∀ l : List Bool, scan st (fun _ => []) true l =
      List.replicate (l.length - 1) true := fun l => by
    cases l with | nil => rfl | cons _ l => simpa [scan, st] using hF l
  have h := hf.comp hsc
  rwa [show scan st (fun _ => []) true ∘ f =
    fun x => List.replicate ((f x).length - 1) true from funext fun x => hT (f x)] at h

-- Top-level unary size functions of `x` (avoiding deep nested `let` chains in proofs).
private def uNM (x : List Bool) : List Bool := List.replicate ((uN x).length * (uM x).length) true
private def uN1 (x : List Bool) : List Bool := uN x ++ [true]
private def uN1M (x : List Bool) : List Bool := List.replicate ((uN1 x).length * (uM x).length) true
private def uQ (x : List Bool) : List Bool := List.replicate (4 * (uNM x).length) true ++ uM x
private def uCut (x : List Bool) : List Bool := List.replicate (3 * (uNM x).length) true
private def uP (x : List Bool) : List Bool :=
  List.replicate (9 * (uNM x).length) true ++ List.replicate (3 * (uM x).length) true
private def uR (x : List Bool) : List Bool := List.replicate (4 * (uQ x).length) true
private def uC2 (x : List Bool) : List Bool := List.replicate (9 * (uR x).length) true
private def uC3 (x : List Bool) : List Bool := List.replicate ((uC2 x).length * (uR x).length) true
private def uC4 (x : List Bool) : List Bool := List.replicate ((uC3 x).length * (uR x).length) true
private def uQ1 (x : List Bool) : List Bool := List.replicate ((uQ x).length - 1) true
private def uC29 (x : List Bool) : List Bool := uC2 x ++ List.replicate 9 true
private def uC329 (x : List Bool) : List Bool := uC3 x ++ uC29 x
private def uB (x : List Bool) : List Bool :=
  List.replicate (85 * (uC4 x).length) true ++
    List.replicate ((uQ1 x).length * (uC329 x).length) true ++ List.replicate 5 true
private def uB8 (x : List Bool) : List Bool := uB x ++ List.replicate 8 true
private def uT (x : List Bool) : List Bool := List.replicate ((uP x).length * (uB8 x).length) true
private def uPT (x : List Bool) : List Bool := List.replicate ((uP x).length * (uT x).length) true
private def uW (x : List Bool) : List Bool := List.replicate (4 * (uPT x).length) true ++ [true]
private def uW1 (x : List Bool) : List Bool := uW x ++ [true]
private def uT1 (x : List Bool) : List Bool := uT x ++ [true]
private def uTT1 (x : List Bool) : List Bool := List.replicate ((uT x).length * (uT1 x).length) true
private def uP1 (x : List Bool) : List Bool := List.replicate ((uP x).length - 1) true
private def uPP1 (x : List Bool) : List Bool := List.replicate ((uP x).length * (uP1 x).length) true
private def uB8PP1 (x : List Bool) : List Bool :=
  List.replicate ((uB8 x).length * (uPP1 x).length) true
private def u4B26 (x : List Bool) : List Bool :=
  List.replicate (4 * (uB x).length) true ++ List.replicate 26 true
private def uK (x : List Bool) : List Bool :=
  List.replicate ((uW x).length * (uTT1 x).length) true ++
    List.replicate (2 * (uB8PP1 x).length) true ++
    List.replicate ((uP x).length * (u4B26 x).length) true

private theorem poly_uN : IsPolyTime uN := polyScan uNStep (fun _ => []) true
private theorem poly_uM : IsPolyTime uM := polyScan uMStep (fun _ => []) 0
private theorem poly_uNM : IsPolyTime uNM := polyUnaryMul poly_uN poly_uM
private theorem poly_uN1 : IsPolyTime uN1 := polyAppend poly_uN (polyConstBits [true])
private theorem poly_uN1M : IsPolyTime uN1M := polyUnaryMul poly_uN1 poly_uM
private theorem poly_uQ : IsPolyTime uQ := polyAppend (polyScale 4 poly_uNM) poly_uM
private theorem poly_uCut : IsPolyTime uCut := polyScale 3 poly_uNM
private theorem poly_uP : IsPolyTime uP :=
  polyAppend (polyScale 9 poly_uNM) (polyScale 3 poly_uM)
private theorem poly_uR : IsPolyTime uR := polyScale 4 poly_uQ
private theorem poly_uC2 : IsPolyTime uC2 := polyScale 9 poly_uR
private theorem poly_uC3 : IsPolyTime uC3 := polyUnaryMul poly_uC2 poly_uR
private theorem poly_uC4 : IsPolyTime uC4 := polyUnaryMul poly_uC3 poly_uR
private theorem poly_uQ1 : IsPolyTime uQ1 := polyPred poly_uQ
private theorem poly_uC29 : IsPolyTime uC29 :=
  polyAppend poly_uC2 (polyConstBits (List.replicate 9 true))
private theorem poly_uC329 : IsPolyTime uC329 := polyAppend poly_uC3 poly_uC29
private theorem poly_uB : IsPolyTime uB :=
  polyAppend (polyAppend (polyScale 85 poly_uC4) (polyUnaryMul poly_uQ1 poly_uC329))
    (polyConstBits (List.replicate 5 true))
private theorem poly_uB8 : IsPolyTime uB8 :=
  polyAppend poly_uB (polyConstBits (List.replicate 8 true))
private theorem poly_uT : IsPolyTime uT := polyUnaryMul poly_uP poly_uB8
private theorem poly_uPT : IsPolyTime uPT := polyUnaryMul poly_uP poly_uT
private theorem poly_uW : IsPolyTime uW :=
  polyAppend (polyScale 4 poly_uPT) (polyConstBits [true])
private theorem poly_uW1 : IsPolyTime uW1 := polyAppend poly_uW (polyConstBits [true])
private theorem poly_uT1 : IsPolyTime uT1 := polyAppend poly_uT (polyConstBits [true])
private theorem poly_uTT1 : IsPolyTime uTT1 := polyUnaryMul poly_uT poly_uT1
private theorem poly_uP1 : IsPolyTime uP1 := polyPred poly_uP
private theorem poly_uPP1 : IsPolyTime uPP1 := polyUnaryMul poly_uP poly_uP1
private theorem poly_uB8PP1 : IsPolyTime uB8PP1 := polyUnaryMul poly_uB8 poly_uPP1
private theorem poly_u4B26 : IsPolyTime u4B26 :=
  polyAppend (polyScale 4 poly_uB) (polyConstBits (List.replicate 26 true))
private theorem poly_uK : IsPolyTime uK :=
  polyAppend (polyAppend (polyUnaryMul poly_uW poly_uTT1) (polyScale 2 poly_uB8PP1))
    (polyUnaryMul poly_uP poly_u4B26)

-- ============================================================================
-- Unary item stream evaluators (`X/Y/Z`, `free/pass/absorb`, `port`)
-- ============================================================================

private def itemsStream (as : List ℕ) : List Bool :=
  as.flatMap fun a => List.replicate a true ++ [false]

private theorem subst4Eval_rep_tokT (b1 b2 b3 b4 : List Bool) (k : ℕ) (r : List Bool) :
    subst4Eval b1 b2 b3 b4 ((List.replicate k tokT).flatten ++ r) =
      List.replicate k true ++ subst4Eval b1 b2 b3 b4 r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, subst4Eval_tokT, ih,
      List.cons_append]

private theorem subst4Eval_rep_tok2 (b1 b2 b3 b4 : List Bool) (k : ℕ) (r : List Bool) :
    subst4Eval b1 b2 b3 b4 ((List.replicate k tok2).flatten ++ r) =
      (List.replicate k b2).flatten ++ subst4Eval b1 b2 b3 b4 r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, subst4Eval_tok2, ih]

private theorem subst4Eval_rep_tok3 (b1 b2 b3 b4 : List Bool) (k : ℕ) (r : List Bool) :
    subst4Eval b1 b2 b3 b4 ((List.replicate k tok3).flatten ++ r) =
      (List.replicate k b3).flatten ++ subst4Eval b1 b2 b3 b4 r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, subst4Eval_tok3, ih]

private theorem subst4Eval_rep_tok4 (b1 b2 b3 b4 : List Bool) (k : ℕ) (r : List Bool) :
    subst4Eval b1 b2 b3 b4 ((List.replicate k tok4).flatten ++ r) =
      (List.replicate k b4).flatten ++ subst4Eval b1 b2 b3 b4 r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, subst4Eval_tok4, ih]

-- Generic scan + `Subst4` evaluator for `xItems`, `yItems`, `zItems`.
private def xyzStep (triple : Bool) (d0R d0D : ℕ) (s : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if b then (s, tok2)
  else
    let d0 := if s = 0 then d0R else d0D
    let s' : Fin 3 := if s = 0 then 1 else if s = 1 then (if triple then 2 else 0) else 0
    (s', tok1 ++ (List.replicate d0 tokT).flatten ++ tokF)

private theorem xyzEval_descRuns (triple : Bool) (d0R d0D bBase bStep : ℕ) (cnt : ℕ) :
    subst4Eval (List.replicate bBase true) (List.replicate bStep true) [] []
      (scan (xyzStep triple d0R d0D) (fun _ => []) 0 (descRuns triple cnt)) =
      itemsStream ((List.range cnt).flatMap fun i =>
        let v := bBase + (cnt - 1 - i) * bStep
        if triple then [v + d0R, v + d0D, v + d0D] else [v + d0R, v + d0D]) := by
  have hRun : ∀ (s : Fin 3) (k : ℕ) (r : List Bool),
      scan (xyzStep triple d0R d0D) (fun _ => []) s (List.replicate k true ++ false :: r) =
        (List.replicate k tok2).flatten ++
        tok1 ++ (List.replicate (if s = 0 then d0R else d0D) tokT).flatten ++ tokF ++
        scan (xyzStep triple d0R d0D) (fun _ => [])
          (if s = 0 then 1 else if s = 1 then (if triple then 2 else 0) else 0) r := by
    intro s k r; induction k with
    | zero => simp [scan, xyzStep, List.append_assoc]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, xyzStep, ↓reduceIte,
        List.flatten_cons, List.append_assoc, ih]
  have hOne : ∀ (k d0 : ℕ) (r : List Bool),
      subst4Eval (List.replicate bBase true) (List.replicate bStep true) [] []
        ((List.replicate k tok2).flatten ++
          (tok1 ++ ((List.replicate d0 tokT).flatten ++ (tokF ++ r)))) =
        List.replicate (bBase + k * bStep + d0) true ++
          false :: subst4Eval (List.replicate bBase true) (List.replicate bStep true) [] [] r := by
    intro k d0 r
    rw [subst4Eval_rep_tok2]
    change (List.replicate k (List.replicate bStep true)).flatten ++
      (List.replicate bBase true ++ subst4Eval (List.replicate bBase true)
        (List.replicate bStep true) [] [] ((List.replicate d0 tokT).flatten ++ (tokF ++ r))) = _
    rw [List.flatten_replicate_replicate, subst4Eval_rep_tokT]
    change List.replicate (k * bStep) true ++ (List.replicate bBase true ++
      (List.replicate d0 true ++ false :: subst4Eval (List.replicate bBase true)
        (List.replicate bStep true) [] [] r)) = _
    simp only [← List.append_assoc, ← List.replicate_add]
    congr 2; omega
  induction cnt with
  | zero => simp [descRuns, scan, subst4Eval_nil, itemsStream]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, itemsStream,
      List.flatMap_append]
    change _ = itemsStream _ ++ itemsStream _
    have hshift : ((List.range k).flatMap fun i =>
        let v := bBase + (k + 1 - 1 - (i + 1)) * bStep
        if triple then [v + d0R, v + d0D, v + d0D] else [v + d0R, v + d0D]) =
        (List.range k).flatMap fun i =>
          let v := bBase + (k - 1 - i) * bStep
          if triple then [v + d0R, v + d0D, v + d0D] else [v + d0R, v + d0D] := by
      apply List.flatMap_congr; intro i _; simp only [show k + 1 - 1 - (i + 1) = k - 1 - i by omega]
    dsimp only [Function.comp_def]
    rw [hshift, ← ih]
    cases triple with
    | false =>
      simp only [descRuns, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [hRun 0 k _]
      simp only [↓reduceIte]
      rw [hRun 1 k _]
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, List.append_assoc]
      rw [hOne k d0R, hOne k d0D]
      simp [itemsStream, List.append_assoc]
    | true =>
      simp only [descRuns, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rw [hRun 0 k _]
      simp only [↓reduceIte]
      rw [hRun 1 k _]
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
      rw [hRun 2 k _]
      simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        List.append_assoc]
      rw [hOne k d0R, hOne k d0D, hOne k d0D]
      simp [itemsStream, List.append_assoc]

private theorem xyzSplit_eq (q cut b0 step d0R d0D : ℕ) (hcut : cut ≤ q) :
    itemsStream ((List.range cut).flatMap fun i =>
      let v := b0 + (q - cut) * step + (cut - 1 - i) * step
      [v + d0R, v + d0D]) ++
    itemsStream ((List.range (q - cut)).flatMap fun i =>
      let v := b0 + (q - cut - 1 - i) * step
      [v + d0R, v + d0D, v + d0D]) =
    itemsStream ((List.range q).flatMap fun i =>
      let v := b0 + (q - 1 - i) * step
      if i < cut then [v + d0R, v + d0D] else [v + d0R, v + d0D, v + d0D]) := by
  simp only [itemsStream, ← List.flatMap_append]
  congr 1
  have hrg : List.range q = List.range cut ++ (List.range (q - cut)).map (cut + ·) := by
    conv_lhs => rw [show q = cut + (q - cut) by omega, List.range_add]
  rw [hrg, List.flatMap_append, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr; intro i hi
    have hlt : i < cut := List.mem_range.1 hi
    have hv : b0 + (q - cut) * step + (cut - 1 - i) * step = b0 + (q - 1 - i) * step := by
      have : (q - cut) + (cut - 1 - i) = q - 1 - i := by omega
      rw [Nat.add_assoc, ← Nat.add_mul, this]
    simp [hlt, hv]
  · apply List.flatMap_congr; intro i _
    have hlt : ¬ cut + i < cut := by omega
    have hv : q - cut - 1 - i = q - 1 - (cut + i) := by omega
    simp [hlt, hv]

-- Generic scan + `Subst4` evaluator on `gridVE`.
private def gridStep (s : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if b then (s, if s = 0 then tok2 else if s = 1 then tok3 else tok4)
  else if s = 2 then (0, tok1 ++ tokF) else (if s = 0 then 1 else 2, [])

private theorem gridEval_gridVE (c1 c2 c3 c4 A B : ℕ) :
    subst4Eval (List.replicate c1 true) (List.replicate c2 true)
      (List.replicate c3 true) (List.replicate c4 true)
      (scan gridStep (fun _ => []) 0 (gridVE A B)) =
      itemsStream ((List.range A).flatMap fun v => (List.range B).map fun e =>
        c1 + v * c2 + e * c3 + ((e + 1) % B) * c4) := by
  have hRep : ∀ (s : Fin 3) (k : ℕ) (r : List Bool),
      scan gridStep (fun _ => []) s (List.replicate k true ++ false :: r) =
        (List.replicate k (if s = 0 then tok2 else if s = 1 then tok3 else tok4)).flatten ++
        (if s = 2 then tok1 ++ tokF else []) ++
        scan gridStep (fun _ => [])
          (if s = 2 then 0 else if s = 0 then 1 else 2) r := by
    intro s k r; induction k with
    | zero => fin_cases s <;> rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, gridStep, ↓reduceIte,
        List.flatten_cons, List.append_assoc, ih]
  have hRec : ∀ (v e n : ℕ) (r : List Bool),
      subst4Eval (List.replicate c1 true) (List.replicate c2 true)
        (List.replicate c3 true) (List.replicate c4 true)
        (scan gridStep (fun _ => []) 0
          (List.replicate v true ++ false :: (List.replicate e true ++ false ::
            (List.replicate n true ++ false :: r)))) =
        List.replicate (c1 + v * c2 + e * c3 + n * c4) true ++ false ::
          subst4Eval (List.replicate c1 true) (List.replicate c2 true)
            (List.replicate c3 true) (List.replicate c4 true)
            (scan gridStep (fun _ => []) 0 r) := by
    intro v e n r
    rw [hRep 0 v]
    simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, List.append_nil]
    rw [hRep 1 e]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      List.append_nil]
    rw [hRep 2 n]
    simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      List.append_assoc]
    rw [subst4Eval_rep_tok2, subst4Eval_rep_tok3, subst4Eval_rep_tok4,
      List.flatten_replicate_replicate, List.flatten_replicate_replicate,
      List.flatten_replicate_replicate]
    change List.replicate (v * c2) true ++ (List.replicate (e * c3) true ++
      (List.replicate (n * c4) true ++ (List.replicate c1 true ++
        false :: subst4Eval (List.replicate c1 true) (List.replicate c2 true)
          (List.replicate c3 true) (List.replicate c4 true) (scan gridStep (fun _ => []) 0 r)))) = _
    simp only [← List.append_assoc, ← List.replicate_add]
    congr 2; omega
  have hFlat : ∀ (l : List (ℕ × ℕ × ℕ)) (r : List Bool),
      subst4Eval (List.replicate c1 true) (List.replicate c2 true)
        (List.replicate c3 true) (List.replicate c4 true)
        (scan gridStep (fun _ => []) 0
          ((l.flatMap fun t => List.replicate t.1 true ++ false ::
            (List.replicate t.2.1 true ++ false :: (List.replicate t.2.2 true ++ [false]))) ++ r)) =
        itemsStream (l.map fun t => c1 + t.1 * c2 + t.2.1 * c3 + t.2.2 * c4) ++
          subst4Eval (List.replicate c1 true) (List.replicate c2 true)
            (List.replicate c3 true) (List.replicate c4 true)
            (scan gridStep (fun _ => []) 0 r) := by
    intro l r; induction l with
    | nil => simp [itemsStream]
    | cons t l ih =>
      have hl : itemsStream ((t :: l).map fun t => c1 + t.1 * c2 + t.2.1 * c3 + t.2.2 * c4) =
          List.replicate (c1 + t.1 * c2 + t.2.1 * c3 + t.2.2 * c4) true ++ false ::
            itemsStream (l.map fun t => c1 + t.1 * c2 + t.2.1 * c3 + t.2.2 * c4) := by
        simp [itemsStream]
      rw [hl]
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [hRec, ih]
  let pairs := (List.range A).flatMap fun v => (List.range B).map fun e => (v, e, (e + 1) % B)
  have hG : gridVE A B = pairs.flatMap fun t =>
      List.replicate t.1 true ++ false ::
        (List.replicate t.2.1 true ++ false :: (List.replicate t.2.2 true ++ [false])) := by
    simp only [gridVE, gridVERow, pairs, List.flatMap_assoc, List.flatMap_map, List.append_assoc,
      List.cons_append]
  have hM : pairs.map (fun t => c1 + t.1 * c2 + t.2.1 * c3 + t.2.2 * c4) =
      (List.range A).flatMap fun v => (List.range B).map fun e =>
        c1 + v * c2 + e * c3 + ((e + 1) % B) * c4 := by
    simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def]
  have h := hFlat pairs []
  simp only [List.append_nil, scan, subst4Eval_nil, hM, ← hG] at h
  exact h

-- Generic scan + `Subst4` evaluator on `portGridFn (encodeE n es)`.
private def portStep (c : Fin 3) (s : Fin 6) (b : Bool) : Fin 6 × List Bool :=
  match s.1 with
  | 0 => if b then (0, tok2) else (1, [])
  | 1 => if b then (1, tok3) else (2, [])
  | 2 => if b then (3, []) else (5, [])
  | 3 => if b then (4, []) else (5, (List.replicate 9 tokT).flatten)
  | 4 => if b then (4, []) else
      (5, (List.replicate (3 - c.1) tok4).flatten ++ (List.replicate (9 * c.1) tokT).flatten)
  | _ => if b then (5, tok4) else (0, tok1 ++ tokF)

private theorem portEval_encodeE (c : Fin 3) (n : ℕ) (es : List (ℕ × ℕ)) :
    let m := es.length
    let q := (4 * n + 1) * m
    let R := 4 * q
    let C2 := 9 * R
    let C3 := 9 * R ^ 2
    let C4 := 9 * R ^ 3
    let c1 := 64 * C4 + 3 * n * m * (C2 + 9) + c.1 * (C3 + C2) + 1
    let c2 := 3 * C3
    let c3 := 3 * n * C3 + (n + 1) * (C2 + 9)
    let c4 := C2 + 9
    subst4Eval (List.replicate c1 true) (List.replicate c2 true)
      (List.replicate c3 true) (List.replicate c4 true)
      (scan (portStep c) (fun _ => []) 0 (portGridFn (encodeE n es))) =
      itemsStream (tItems q (portTriples n es c.1)) := by
  intro m q R C2 C3 C4 c1 c2 c3 c4
  have hS0 : ∀ k r, scan (portStep c) (fun _ => []) 0 (List.replicate k true ++ false :: r) =
      (List.replicate k tok2).flatten ++ scan (portStep c) (fun _ => []) 1 r := fun k r => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, portStep, ih, List.append_assoc]
  have hS1 : ∀ k r, scan (portStep c) (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      (List.replicate k tok3).flatten ++ scan (portStep c) (fun _ => []) 2 r := fun k r => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, portStep, ih, List.append_assoc]
  have hS5 : ∀ k r, scan (portStep c) (fun _ => []) 5 (List.replicate k true ++ false :: r) =
      (List.replicate k tok4).flatten ++ tok1 ++ tokF ++
        scan (portStep c) (fun _ => []) 0 r := fun k r => by
    induction k with
    | zero => simp [scan, portStep, List.append_assoc]
    | succ k ih => simp [List.replicate_succ, scan, portStep, ih, List.append_assoc]
  have hRec : ∀ (v e u w : ℕ) (r : List Bool),
      subst4Eval (List.replicate c1 true) (List.replicate c2 true)
        (List.replicate c3 true) (List.replicate c4 true)
        (scan (portStep c) (fun _ => []) 0 (portRecord v e u w ++ r)) =
        List.replicate (binVal q 64
          (3 * (e * n + v) + c.1)
          (if v = u then 3 * n * m + e * (n + 1) + c.1
           else if v = w then 3 * n * m + e * (n + 1) + c.1
           else 3 * n * m + e * (n + 1) + 3 + dummyRank u w v)
          (if v = u then 3 * n * m + e * (n + 1)
           else if v = w then 3 * n * m + e * (n + 1) + 1
           else 3 * n * m + e * (n + 1) + 3 + dummyRank u w v) 1) true ++
        false :: subst4Eval (List.replicate c1 true) (List.replicate c2 true)
          (List.replicate c3 true) (List.replicate c4 true)
          (scan (portStep c) (fun _ => []) 0 r) := by
    intro v e u w r
    unfold portRecord
    by_cases hvu : v = u
    · simp only [hvu, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      rw [hS0, hS1]
      change subst4Eval (List.replicate c1 true) (List.replicate c2 true)
        (List.replicate c3 true) (List.replicate c4 true)
        ((List.replicate u tok2).flatten ++ ((List.replicate e tok3).flatten ++
          scan (portStep c) (fun _ => []) 5 (false :: r))) = _
      rw [show (false :: r) = List.replicate 0 true ++ false :: r from rfl, hS5]
      simp only [List.replicate_zero, List.flatten_nil, List.nil_append, List.append_assoc]
      rw [subst4Eval_rep_tok2, subst4Eval_rep_tok3, List.flatten_replicate_replicate,
        List.flatten_replicate_replicate]
      change List.replicate (u * c2) true ++ (List.replicate (e * c3) true ++
        (List.replicate c1 true ++ false :: subst4Eval _ _ _ _ _)) = _
      simp only [← List.append_assoc, ← List.replicate_add]
      congr 2; unfold binVal; dsimp only [c1, c2, c3, C2, C3, C4, R]; ring
    · by_cases hvw : v = w
      · simp only [hvu, ← hvw, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        rw [hS0, hS1]
        change subst4Eval (List.replicate c1 true) (List.replicate c2 true)
          (List.replicate c3 true) (List.replicate c4 true)
          ((List.replicate v tok2).flatten ++ ((List.replicate e tok3).flatten ++
            ((List.replicate 9 tokT).flatten ++
              scan (portStep c) (fun _ => []) 5 (false :: r)))) = _
        rw [show (false :: r) = List.replicate 0 true ++ false :: r from rfl, hS5]
        simp only [List.replicate_zero, List.flatten_nil, List.nil_append, List.append_assoc]
        rw [subst4Eval_rep_tok2, subst4Eval_rep_tok3, subst4Eval_rep_tokT,
          List.flatten_replicate_replicate, List.flatten_replicate_replicate]
        change List.replicate (v * c2) true ++ (List.replicate (e * c3) true ++
          (List.replicate 9 true ++ (List.replicate c1 true ++
            false :: subst4Eval _ _ _ _ _))) = _
        simp only [← List.append_assoc, ← List.replicate_add]
        congr 2; unfold binVal; dsimp only [c1, c2, c3, C2, C3, C4, R]; ring
      · simp only [hvu, hvw, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        rw [hS0, hS1]
        change subst4Eval (List.replicate c1 true) (List.replicate c2 true)
          (List.replicate c3 true) (List.replicate c4 true)
          ((List.replicate v tok2).flatten ++ ((List.replicate e tok3).flatten ++
            (((List.replicate (3 - c.1) tok4).flatten ++ (List.replicate (9 * c.1) tokT).flatten) ++
              scan (portStep c) (fun _ => []) 5
                (List.replicate (dummyRank u w v) true ++ false :: r)))) = _
        rw [hS5]
        simp only [List.append_assoc]
        rw [subst4Eval_rep_tok2, subst4Eval_rep_tok3, subst4Eval_rep_tok4, subst4Eval_rep_tokT,
          subst4Eval_rep_tok4, List.flatten_replicate_replicate, List.flatten_replicate_replicate,
          List.flatten_replicate_replicate, List.flatten_replicate_replicate]
        change List.replicate (v * c2) true ++ (List.replicate (e * c3) true ++
          (List.replicate ((3 - c.1) * c4) true ++ (List.replicate (9 * c.1) true ++
            (List.replicate (dummyRank u w v * c4) true ++ (List.replicate c1 true ++
              false :: subst4Eval _ _ _ _ _))))) = _
        simp only [← List.append_assoc, ← List.replicate_add]
        congr 2
        have hc3 : c.1 ≤ 3 := by omega
        unfold binVal; dsimp only [c1, c2, c3, c4, C2, C3, C4, R]
        zify [hc3]; ring
  rw [portGridFn_encodeE]
  have hFlat : ∀ (l : List (ℕ × ℕ)) (r : List Bool),
      subst4Eval (List.replicate c1 true) (List.replicate c2 true)
        (List.replicate c3 true) (List.replicate c4 true)
        (scan (portStep c) (fun _ => []) 0
          ((l.flatMap fun p => let uv := es.getD p.2 (0, 0); portRecord p.1 p.2 uv.1 uv.2) ++ r)) =
        itemsStream (tItems q (l.map fun p =>
          let uv := es.getD p.2 (0, 0)
          if p.1 = uv.1 then
            (3 * n * m + p.2 * (n + 1), 3 * n * m + p.2 * (n + 1) + c.1, 3 * (p.2 * n + p.1) + c.1)
          else if p.1 = uv.2 then
            (3 * n * m + p.2 * (n + 1) + 1, 3 * n * m + p.2 * (n + 1) + c.1,
              3 * (p.2 * n + p.1) + c.1)
          else
            let d := dummyRank uv.1 uv.2 p.1
            (3 * n * m + p.2 * (n + 1) + 3 + d, 3 * n * m + p.2 * (n + 1) + 3 + d,
              3 * (p.2 * n + p.1) + c.1))) ++
          subst4Eval (List.replicate c1 true) (List.replicate c2 true)
            (List.replicate c3 true) (List.replicate c4 true)
            (scan (portStep c) (fun _ => []) 0 r) := by
    intro l r; induction l with
    | nil => simp [itemsStream, tItems]
    | cons p l ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [hRec, ih]
      let t :=
        let uv := es.getD p.2 (0, 0)
        if p.1 = uv.1 then
          (3 * n * m + p.2 * (n + 1), 3 * n * m + p.2 * (n + 1) + c.1, 3 * (p.2 * n + p.1) + c.1)
        else if p.1 = uv.2 then
          (3 * n * m + p.2 * (n + 1) + 1, 3 * n * m + p.2 * (n + 1) + c.1,
            3 * (p.2 * n + p.1) + c.1)
        else
          let d := dummyRank uv.1 uv.2 p.1
          (3 * n * m + p.2 * (n + 1) + 3 + d, 3 * n * m + p.2 * (n + 1) + 3 + d,
            3 * (p.2 * n + p.1) + c.1)
      have hhd : ∀ rest : List (ℕ × ℕ × ℕ), itemsStream (tItems q (t :: rest)) =
          List.replicate (binVal q 64 t.2.2 t.2.1 t.1 1) true ++
            false :: itemsStream (tItems q rest) := fun rest => by
        simp [itemsStream, tItems]
      rw [List.map_cons, hhd]
      by_cases h1 : p.1 = (es.getD p.2 (0, 0)).1
      · simp only [t, h1, ↓reduceIte, List.append_assoc, List.cons_append]
      · by_cases h2 : p.1 = (es.getD p.2 (0, 0)).2
        · simp only [t, h1, ← h2, ↓reduceIte, List.append_assoc, List.cons_append]
        · simp only [t, h1, h2, ↓reduceIte, List.append_assoc, List.cons_append]
  let pairs := (List.range n).flatMap fun v => (List.range m).map fun e => (v, e)
  have h1 : ((List.range n).flatMap fun v => (List.range m).flatMap fun e =>
      let uv := es.getD e (0, 0); portRecord v e uv.1 uv.2) =
      pairs.flatMap fun p => let uv := es.getD p.2 (0, 0); portRecord p.1 p.2 uv.1 uv.2 := by
    simp only [pairs, List.flatMap_assoc, List.flatMap_map]
  have h2 : portTriples n es c.1 = pairs.map fun p =>
      let uv := es.getD p.2 (0, 0)
      if p.1 = uv.1 then
        (3 * n * m + p.2 * (n + 1), 3 * n * m + p.2 * (n + 1) + c.1, 3 * (p.2 * n + p.1) + c.1)
      else if p.1 = uv.2 then
        (3 * n * m + p.2 * (n + 1) + 1, 3 * n * m + p.2 * (n + 1) + c.1,
          3 * (p.2 * n + p.1) + c.1)
      else
        let d := dummyRank uv.1 uv.2 p.1
        (3 * n * m + p.2 * (n + 1) + 3 + d, 3 * n * m + p.2 * (n + 1) + 3 + d,
          3 * (p.2 * n + p.1) + c.1) := by
    simp only [portTriples, m, pairs, List.map_flatMap, List.map_map, Function.comp_def]
  have h := hFlat pairs []
  simp only [List.append_nil, scan, subst4Eval_nil] at h
  rw [h1, h2]; exact h

-- Streaming passes from `itemsStream as` to jobs, arc mask, and weights.
private def j1b : List Bool := delimit (bitEncode job1)
private def j2b : List Bool := delimit (bitEncode job2)

private def itemJobStep (start b : Bool) : Bool × List Bool :=
  if start then if b then (false, j1b ++ j2b) else (true, j1b ++ j1b)
  else if b then (false, j2b) else (true, j1b)

private def itemMaskStep (_ : Unit) (b : Bool) : Unit × List Bool :=
  if b then ((), [true]) else ((), [true, false])

private def itemWtStep (_ : Unit) (b : Bool) : Unit × List Bool :=
  if b then ((), tok1) else ((), tok1 ++ tok2)

private theorem scan_itemJobStep (as : List ℕ) :
    scan itemJobStep (fun _ => []) true (itemsStream as) = bitEncode (itemJobs as) := by
  have hRepF : ∀ k r, scan itemJobStep (fun _ => []) false (List.replicate k true ++ false :: r) =
      (List.replicate k j2b).flatten ++ j1b ++
        scan itemJobStep (fun _ => []) true r := fun k r => by
    induction k with
    | zero => simp [scan, itemJobStep]
    | succ k ih => simp [List.replicate_succ, scan, itemJobStep, ih, List.append_assoc]
  have hOne : ∀ a r, scan itemJobStep (fun _ => []) true (List.replicate a true ++ false :: r) =
      bitEncode (itemJobChain a) ++ scan itemJobStep (fun _ => []) true r := by
    intro a r; cases a with
    | zero =>
      simp [scan, itemJobStep, itemJobChain, bitEncode, BitstringEncoding.toEncoding, j1b]
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, scan, itemJobStep, ↓reduceIte, hRepF]
      have hbc : bitEncode (itemJobChain (k + 1)) =
          j1b ++ j2b ++ (List.replicate k j2b).flatten ++ j1b := by
        simp [itemJobChain, List.replicate_succ, bitEncode, BitstringEncoding.toEncoding,
          j1b, j2b, List.append_assoc]
      rw [hbc]; simp [List.append_assoc]
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h1 : itemsStream (a :: as) = List.replicate a true ++ false :: itemsStream as := by
      simp [itemsStream]
    rw [h1, hOne, ih]
    simp [itemJobs, bitEncode, BitstringEncoding.toEncoding]

private theorem scan_itemMaskStep (as : List ℕ) :
    scan itemMaskStep (fun _ => []) () (itemsStream as) = itemMask as := by
  have hOne : ∀ a r, scan itemMaskStep (fun _ => []) () (List.replicate a true ++ false :: r) =
      List.replicate (a + 1) true ++ false :: scan itemMaskStep (fun _ => []) () r := by
    intro a r; induction a with
    | zero => rfl
    | succ a ih => simp [List.replicate_succ, scan, itemMaskStep, ih]
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h1 : itemsStream (a :: as) = List.replicate a true ++ false :: itemsStream as := by
      simp [itemsStream]
    rw [h1, hOne, ih]
    simp [itemMask]

private theorem scan_itemWtStep (wb w1b : List Bool) (as : List ℕ) :
    subst4Eval wb w1b [] [] (scan itemWtStep (fun _ => []) () (itemsStream as)) =
      (as.flatMap fun a => (List.replicate (a + 1) wb).flatten ++ w1b) := by
  have hOne : ∀ a r, scan itemWtStep (fun _ => []) () (List.replicate a true ++ false :: r) =
      (List.replicate (a + 1) tok1).flatten ++ tok2 ++
        scan itemWtStep (fun _ => []) () r := by
    intro a r; induction a with
    | zero => simp [scan, itemWtStep, List.append_assoc]
    | succ a ih =>
      simp only [List.replicate_succ, List.cons_append, scan, itemWtStep, ↓reduceIte,
        List.flatten_cons, List.append_assoc, ih]
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h1 : itemsStream (a :: as) = List.replicate a true ++ false :: itemsStream as := by
      simp [itemsStream]
    rw [h1, hOne, List.append_assoc, subst4Eval_flatMap_tok1]
    change (List.replicate (a + 1) wb).flatten ++
      (w1b ++ subst4Eval wb w1b [] [] (scan itemWtStep (fun _ => []) () (itemsStream as))) = _
    rw [ih]; simp [List.append_assoc]

-- ============================================================================
-- Top-level item-stream and instance encoder definitions
-- ============================================================================

private def mkXYZ (b0 step : List Bool → List Bool) (d0R d0D : ℕ) (x : List Bool) : List Bool :=
  subst4Eval
    (List.replicate ((b0 x).length + (uN1M x).length * (step x).length) true)
    (List.replicate (step x).length true) [] []
    (scan (xyzStep false d0R d0D) (fun _ => []) 0 (descRuns false (uCut x).length)) ++
  subst4Eval (List.replicate (b0 x).length true) (List.replicate (step x).length true) [] []
    (scan (xyzStep true d0R d0D) (fun _ => []) 0 (descRuns true (uN1M x).length))

private theorem poly_mkXYZ {b0 step : List Bool → List Bool} (hb0 : IsPolyTime b0)
    (hs : IsPolyTime step) (d0R d0D : ℕ) : IsPolyTime (mkXYZ b0 step d0R d0D) := by
  have hBase : IsPolyTime (fun x =>
      List.replicate ((b0 x).length + (uN1M x).length * (step x).length) true) := by
    have h := polyNorm (polyAppend hb0 (polyUnaryMul poly_uN1M hs))
    have heq : (fun x => List.replicate
        (b0 x ++ List.replicate ((uN1M x).length * (step x).length) true).length true) =
        fun x => List.replicate ((b0 x).length + (uN1M x).length * (step x).length) true :=
      funext fun x => by simp
    rwa [heq] at h
  exact polyAppend
    (polySubst4 ((poly_uCut.comp (isPolyTime_descRuns false)).comp
      (polyScan (xyzStep false d0R d0D) (fun _ => []) 0))
      hBase (polyNorm hs) (polyConstBits []) (polyConstBits []))
    (polySubst4 ((poly_uN1M.comp (isPolyTime_descRuns true)).comp
      (polyScan (xyzStep true d0R d0D) (fun _ => []) 0))
      (polyNorm hb0) (polyNorm hs) (polyConstBits []) (polyConstBits []))

private def sX : List Bool → List Bool := mkXYZ uC4 (fun _ => List.replicate 9 true) 2 1
private def sY : List Bool → List Bool :=
  mkXYZ (fun x => List.replicate (4 * (uC4 x).length) true) uC2 2 1
private def sZ : List Bool → List Bool :=
  mkXYZ (fun x => List.replicate (16 * (uC4 x).length) true) uC3 0 2

private def mkGrid (fA fB b1 b2 b3 b4 : List Bool → List Bool) (x : List Bool) : List Bool :=
  subst4Eval (List.replicate (b1 x).length true) (List.replicate (b2 x).length true)
    (List.replicate (b3 x).length true) (List.replicate (b4 x).length true)
    (scan gridStep (fun _ => []) 0 (gridVE (fA x).length (fB x).length))

private theorem poly_mkGrid {fA fB b1 b2 b3 b4 : List Bool → List Bool}
    (hA : IsPolyTime fA) (hB : IsPolyTime fB) (h1 : IsPolyTime b1) (h2 : IsPolyTime b2)
    (h3 : IsPolyTime b3) (h4 : IsPolyTime b4) : IsPolyTime (mkGrid fA fB b1 b2 b3 b4) :=
  polySubst4 ((polyGridVE hA hB).comp (polyScan gridStep (fun _ => []) 0))
    (polyNorm h1) (polyNorm h2) (polyNorm h3) (polyNorm h4)

private def u64C4 (x : List Bool) : List Bool := List.replicate (64 * (uC4 x).length) true
private def u3nmC3 (x : List Bool) : List Bool :=
  List.replicate ((uCut x).length * (uC3 x).length) true
private def u3nmC29 (x : List Bool) : List Bool :=
  List.replicate ((uCut x).length * (uC29 x).length) true

private def sFree (c : ℕ) : List Bool → List Bool :=
  mkGrid (fun _ => [true]) uM
    (fun x => u64C4 x ++ List.replicate ((uCut x ++ uN x).length * (uC3 x).length) true ++
      List.replicate ((uCut x ++ List.replicate c true).length * (uC2 x).length) true ++
      List.replicate (9 * (uCut x ++ List.replicate 2 true).length) true ++ [true])
    (fun _ => []) (fun x => List.replicate ((uN1 x).length * (uC329 x).length) true) (fun _ => [])

private def sPass (c : ℕ) : List Bool → List Bool :=
  mkGrid uN uM
    (fun x => u64C4 x ++ u3nmC3 x ++ List.replicate (c * (uC29 x).length) true ++ [true])
    (fun x => uC3 x ++ List.replicate (3 * (uC29 x).length) true)
    (fun x => List.replicate ((uN1 x).length * (uC3 x).length) true ++
      List.replicate (3 * (List.replicate ((uN x).length * (uC29 x).length) true).length) true)
    (fun _ => [])

private def sAbs (c : ℕ) : List Bool → List Bool :=
  mkGrid uN uM
    (fun x => u64C4 x ++ List.replicate (c * (uC329 x).length) true ++ [true])
    (fun x => List.replicate (3 * (uC329 x).length) true)
    (fun x => List.replicate (3 * (List.replicate ((uN x).length *
      (uC3 x ++ List.replicate 9 true).length) true).length) true)
    (fun x =>
      List.replicate (3 * (List.replicate ((uN x).length * (uC2 x).length) true).length) true)

private def sPort (c : Fin 3) (x : List Bool) : List Bool :=
  subst4Eval
    (List.replicate (u64C4 x ++ u3nmC29 x ++
      List.replicate (c.1 * (uC3 x ++ uC2 x).length) true ++ [true]).length true)
    (List.replicate (3 * (uC3 x).length) true)
    (List.replicate (List.replicate (3 *
        (List.replicate ((uN x).length * (uC3 x).length) true).length) true ++
      List.replicate ((uN1 x).length * (uC29 x).length) true).length true)
    (List.replicate (uC29 x).length true)
    (scan (portStep c) (fun _ => []) 0 (portGridFn x))

private def sItems (x : List Bool) : List Bool :=
  sX x ++ sY x ++ sZ x ++
  ((sFree 0 x ++ sFree 1 x ++ sFree 2 x) ++
   (sPass 0 x ++ sPass 1 x ++ sPass 2 x) ++
   (sAbs 0 x ++ sAbs 1 x ++ sAbs 2 x) ++
   (sPort 0 x ++ sPort 1 x ++ sPort 2 x))

private def encSkelPeriod (x : List Bool) : List Bool :=
  (List.replicate 4 j2b).flatten ++ (List.replicate (uB x).length j1b).flatten ++
    (List.replicate 4 j2b).flatten

private def encJobs (x : List Bool) : List Bool :=
  (List.replicate (uP x).length (encSkelPeriod x)).flatten ++
    scan itemJobStep (fun _ => []) true (sItems x)

private def encK : List Bool → List Bool :=
  (fun xs : List Bool => encodeNat xs.length) ∘ uK

private def encArcs : List Bool → List Bool :=
  (fun bs : List Bool => bitEncode (arcsFrom 0 bs)) ∘
    (fun x => List.replicate ((uT x).length - 1) true ++ [false] ++
      scan itemMaskStep (fun _ => []) () (sItems x))

private def encWb : List Bool → List Bool :=
  delimit ∘ ((fun xs : List Bool => encodeNat xs.length) ∘ uW)

private def encW1b : List Bool → List Bool :=
  delimit ∘ ((fun xs : List Bool => encodeNat xs.length) ∘ uW1)

private def wtTmpl : List Bool → List Bool := scan itemWtStep (fun _ => []) () ∘ sItems

private def encWeights (x : List Bool) : List Bool :=
  (List.replicate (uT x).length (encWb x)).flatten ++
    subst4Eval (encWb x) (encW1b x) [] [] (wtTmpl x)

private def encJobsK (x : List Bool) : List Bool := delimit (encJobs x) ++ encK x
private def encCore (x : List Bool) : List Bool := delimit (encodeNat 2) ++ encJobsK x
private def encPreWt (x : List Bool) : List Bool := delimit (encCore x) ++ encArcs x
private def encColorToMPM (x : List Bool) : List Bool := delimit (encPreWt x) ++ encWeights x

private theorem isPolyTime_sItems : IsPolyTime sItems := by
  have h64 : IsPolyTime u64C4 := polyScale 64 poly_uC4
  have h3nm3 : IsPolyTime u3nmC3 := polyUnaryMul poly_uCut poly_uC3
  have h3nm29 : IsPolyTime u3nmC29 := polyUnaryMul poly_uCut poly_uC29
  have hsX : IsPolyTime sX := poly_mkXYZ poly_uC4 (polyConstBits (List.replicate 9 true)) 2 1
  have hsY : IsPolyTime sY := poly_mkXYZ (polyScale 4 poly_uC4) poly_uC2 2 1
  have hsZ : IsPolyTime sZ := poly_mkXYZ (polyScale 16 poly_uC4) poly_uC3 0 2
  have hsFree : ∀ c, IsPolyTime (sFree c) := fun c =>
    poly_mkGrid (polyConstBits [true]) poly_uM
      (polyAppend (polyAppend (polyAppend (polyAppend h64
        (polyUnaryMul (polyAppend poly_uCut poly_uN) poly_uC3))
        (polyUnaryMul (polyAppend poly_uCut (polyConstBits (List.replicate c true))) poly_uC2))
        (polyScale 9 (polyAppend poly_uCut (polyConstBits (List.replicate 2 true)))))
        (polyConstBits [true]))
      (polyConstBits []) (polyUnaryMul poly_uN1 poly_uC329) (polyConstBits [])
  have hsPass : ∀ c, IsPolyTime (sPass c) := fun c =>
    poly_mkGrid poly_uN poly_uM
      (polyAppend (polyAppend (polyAppend h64 h3nm3) (polyScale c poly_uC29))
        (polyConstBits [true]))
      (polyAppend poly_uC3 (polyScale 3 poly_uC29))
      (polyAppend (polyUnaryMul poly_uN1 poly_uC3) (polyScale 3 (polyUnaryMul poly_uN poly_uC29)))
      (polyConstBits [])
  have hsAbs : ∀ c, IsPolyTime (sAbs c) := fun c =>
    poly_mkGrid poly_uN poly_uM
      (polyAppend (polyAppend h64 (polyScale c poly_uC329)) (polyConstBits [true]))
      (polyScale 3 poly_uC329)
      (polyScale 3 (polyUnaryMul poly_uN (polyAppend poly_uC3
        (polyConstBits (List.replicate 9 true)))))
      (polyScale 3 (polyUnaryMul poly_uN poly_uC2))
  have hsPort : ∀ c : Fin 3, IsPolyTime (sPort c) := fun c =>
    polySubst4 (isPolyTime_portGridFn.comp (polyScan (portStep c) (fun _ => []) 0))
      (polyNorm (polyAppend (polyAppend (polyAppend h64 h3nm29)
        (polyScale c.1 (polyAppend poly_uC3 poly_uC2))) (polyConstBits [true])))
      (polyScale 3 poly_uC3)
      (polyNorm (polyAppend (polyScale 3 (polyUnaryMul poly_uN poly_uC3))
        (polyUnaryMul poly_uN1 poly_uC29)))
      (polyNorm poly_uC29)
  exact polyAppend (polyAppend (polyAppend hsX hsY) hsZ)
    (polyAppend (polyAppend (polyAppend
      (polyAppend (polyAppend (hsFree 0) (hsFree 1)) (hsFree 2))
      (polyAppend (polyAppend (hsPass 0) (hsPass 1)) (hsPass 2)))
      (polyAppend (polyAppend (hsAbs 0) (hsAbs 1)) (hsAbs 2)))
      (polyAppend (polyAppend (hsPort 0) (hsPort 1)) (hsPort 2)))

private theorem isPolyTime_encColorToMPM : IsPolyTime encColorToMPM := by
  have hencSP : IsPolyTime encSkelPeriod :=
    polyAppend (polyAppend (polyConstBits (List.replicate 4 j2b).flatten)
      (polyRepeatBlock poly_uB (polyConstBits j1b)))
      (polyConstBits (List.replicate 4 j2b).flatten)
  have hencJobs : IsPolyTime encJobs :=
    polyAppend (polyRepeatBlock poly_uP hencSP)
      (isPolyTime_sItems.comp (polyScan itemJobStep (fun _ => []) true))
  have hencK : IsPolyTime encK := poly_uK.comp isPolyTime_unaryToBin
  have hencArcs : IsPolyTime encArcs :=
    (polyAppend (polyAppend (polyPred poly_uT) (polyConstBits [false]))
      (isPolyTime_sItems.comp (polyScan itemMaskStep (fun _ => []) ()))).comp isPolyTime_maskToArcs
  have hencWb : IsPolyTime encWb := (poly_uW.comp isPolyTime_unaryToBin).comp polyDelimit
  have hencW1b : IsPolyTime encW1b := (poly_uW1.comp isPolyTime_unaryToBin).comp polyDelimit
  have hwtTmpl : IsPolyTime wtTmpl :=
    isPolyTime_sItems.comp (polyScan itemWtStep (fun _ => []) ())
  have hencWeights : IsPolyTime encWeights :=
    polyAppend (polyRepeatBlock poly_uT hencWb)
      (polySubst4 hwtTmpl hencWb hencW1b (polyConstBits []) (polyConstBits []))
  have hencJK : IsPolyTime encJobsK := polyAppend (hencJobs.comp polyDelimit) hencK
  have hencCore : IsPolyTime encCore :=
    polyAppend (polyConstBits (delimit (encodeNat 2))) hencJK
  have hencPreWt : IsPolyTime encPreWt := polyAppend (hencCore.comp polyDelimit) hencArcs
  exact polyAppend (hencPreWt.comp polyDelimit) hencWeights

private theorem encColorToMPM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    encColorToMPM (encodeE n es) = bitEncode (colorToMPM n es) := by
  let x := encodeE n es
  let m := es.length
  let q := (4 * n + 1) * m
  let cut := 3 * n * m
  let p := (9 * n + 3) * m
  let R := 4 * q
  let C2 := 9 * R
  let C3 := 9 * R ^ 2
  let C4 := 9 * R ^ 3
  let B := binTarget q
  let T := p * (B + 8)
  let W := mpmW p B
  have hLN : (uN x).length = n := by simp [x, uN_encodeE]
  have hLM : (uM x).length = m := by simp [x, m, uM_encodeE]
  have hLNM : (uNM x).length = n * m := by simp [uNM, hLN, hLM]
  have hLN1 : (uN1 x).length = n + 1 := by simp [uN1, hLN]
  have hLN1M : (uN1M x).length = (n + 1) * m := by simp [uN1M, hLN1, hLM]
  have hLQ : (uQ x).length = q := by simp [uQ, hLNM, hLM, q]; ring
  have hLCut : (uCut x).length = cut := by simp [uCut, hLNM, cut]; ring
  have hLP : (uP x).length = p := by simp [uP, hLNM, hLM, p]; ring
  have hLR : (uR x).length = R := by simp [uR, hLQ, R]
  have hLC2 : (uC2 x).length = C2 := by simp [uC2, hLR, C2]
  have hLC3 : (uC3 x).length = C3 := by simp [uC3, hLC2, hLR, C3, C2]; ring
  have hLC4 : (uC4 x).length = C4 := by simp [uC4, hLC3, hLR, C4, C3]; ring
  have hLQ1 : (uQ1 x).length = q - 1 := by simp [uQ1, hLQ]
  have hLC29 : (uC29 x).length = C2 + 9 := by simp [uC29, hLC2]
  have hLC329 : (uC329 x).length = C3 + C2 + 9 := by simp [uC329, hLC3, hLC29]; ring
  have hLB : (uB x).length = B := by
    simp only [uB, List.length_append, List.length_replicate, hLC4, hLQ1, hLC329, B, binTarget,
      binVal, C4, C3, C2, R]
    ring
  have hLB8 : (uB8 x).length = B + 8 := by simp [uB8, hLB]
  have hLT : (uT x).length = T := by simp [uT, hLP, hLB8, T]
  have hLPT : (uPT x).length = p * T := by simp [uPT, hLP, hLT]
  have hLW : (uW x).length = W := by simp [uW, hLPT, W, mpmW, T]; ring
  have hLW1 : (uW1 x).length = W + 1 := by simp [uW1, hLW]
  have hLTT1 : (uTT1 x).length = T * (T + 1) := by simp [uTT1, uT1, hLT]
  have hLPP1 : (uPP1 x).length = p * (p - 1) := by simp [uPP1, uP1, hLP]
  have hLB8PP1 : (uB8PP1 x).length = (B + 8) * (p * (p - 1)) := by simp [uB8PP1, hLB8, hLPP1]
  have hL4B26 : (u4B26 x).length = 4 * B + 26 := by simp [u4B26, hLB]
  have hLK : (uK x).length = mpmK p B := by
    simp only [uK, List.length_append, List.length_replicate, hLW, hLTT1, hLB8PP1, hLP, hL4B26,
      mpmK, mpmKstar, W, T]
    ring
  have hcutq : cut ≤ q := by
    change 3 * n * m ≤ (4 * n + 1) * m
    rw [show 3 * n * m = (3 * n) * m by ring]
    exact Nat.mul_le_mul_right m (by omega)
  have hqsub : q - cut = (n + 1) * m := by
    have : q = cut + (n + 1) * m := by dsimp only [cut, q]; ring
    omega
  have hL64 : (u64C4 x).length = 64 * C4 := by simp [u64C4, hLC4]
  have hL3nm3 : (u3nmC3 x).length = cut * C3 := by simp [u3nmC3, hLCut, hLC3]
  have hL3nm29 : (u3nmC29 x).length = cut * (C2 + 9) := by simp [u3nmC29, hLCut, hLC29]
  have hsX_eq : sX x = itemsStream (xItems q cut) := by
    dsimp only [sX, mkXYZ]
    simp only [List.length_replicate, hLC4, hLN1M, hLCut, ← hqsub]
    rw [xyzEval_descRuns false 2 1 (C4 + (q - cut) * 9) 9 cut,
      xyzEval_descRuns true 2 1 C4 9 (q - cut)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [xyzSplit_eq q cut C4 9 2 1 hcutq]
    apply congrArg itemsStream
    unfold xItems; apply List.flatMap_congr; intro i _
    unfold binVal; dsimp only [C4, R]
    split_ifs <;> simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have hsY_eq : sY x = itemsStream (yItems q cut) := by
    dsimp only [sY, mkXYZ]
    simp only [List.length_replicate, hLC4, hLN1M, hLC2, hLCut, ← hqsub]
    rw [xyzEval_descRuns false 2 1 (4 * C4 + (q - cut) * C2) C2 cut,
      xyzEval_descRuns true 2 1 (4 * C4) C2 (q - cut)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [xyzSplit_eq q cut (4 * C4) C2 2 1 hcutq]
    apply congrArg itemsStream
    unfold yItems; apply List.flatMap_congr; intro i _
    unfold binVal; dsimp only [C4, C2, R]
    split_ifs <;> simp only [Nat.zero_mul, Nat.add_zero]
  have hsZ_eq : sZ x = itemsStream (zItems q cut) := by
    dsimp only [sZ, mkXYZ]
    simp only [List.length_replicate, hLC4, hLN1M, hLC3, hLCut, ← hqsub]
    rw [xyzEval_descRuns false 0 2 (16 * C4 + (q - cut) * C3) C3 cut,
      xyzEval_descRuns true 0 2 (16 * C4) C3 (q - cut)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [xyzSplit_eq q cut (16 * C4) C3 0 2 hcutq]
    apply congrArg itemsStream
    unfold zItems; apply List.flatMap_congr; intro i _
    unfold binVal; dsimp only [C4, C3, R]
    split_ifs <;> simp only [Nat.zero_mul, Nat.add_zero]
  have hsFree_eq : ∀ c, sFree c x = itemsStream (tItems q (freeTriples n m c)) := fun c => by
    dsimp only [sFree, mkGrid]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.zero_add, hLM, hL64, hLCut, hLN, hLC3, hLC2, hLN1, hLC329]
    rw [gridEval_gridVE]
    apply congrArg itemsStream
    simp only [List.range_one, List.flatMap_singleton, tItems, freeTriples, List.map_map]
    apply List.map_congr_left; intro e _
    simp only [Function.comp_def, binVal, cut, C4, C3, C2, R]; ring
  have hsPass_eq : ∀ c, sPass c x = itemsStream (tItems q (passTriples n m c)) := fun c => by
    dsimp only [sPass, mkGrid]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.zero_add, hLN, hLM, hL64, hL3nm3, hLC3, hLC29, hLN1]
    rw [gridEval_gridVE]
    apply congrArg itemsStream
    simp only [tItems, passTriples, List.map_flatMap, List.map_map]
    apply List.flatMap_congr; intro v _
    apply List.map_congr_left; intro e _
    simp only [Function.comp_def, binVal, cut, C4, C3, C2, R]; ring
  have hsAbs_eq : ∀ c, sAbs c x = itemsStream (tItems q (absorbTriples n m c)) := fun c => by
    dsimp only [sAbs, mkGrid]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.zero_add, hLN, hLM, hL64, hLC329, hLC3, hLC2]
    rw [gridEval_gridVE]
    apply congrArg itemsStream
    simp only [tItems, absorbTriples, List.map_flatMap, List.map_map]
    apply List.flatMap_congr; intro v _
    apply List.map_congr_left; intro e _
    simp only [Function.comp_def, binVal, C4, C3, C2, R]; ring
  have hsPort_eq : ∀ c : Fin 3, sPort c x = itemsStream (tItems q (portTriples n es c.1)) :=
    fun c => by
      dsimp only [sPort]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        Nat.zero_add, hL64, hL3nm29, hLC29, hLC3, hLC2, hLN, hLN1]
      have h2 : 3 * (n * C3) + (n + 1) * (C2 + 9) = 3 * n * C3 + (n + 1) * (C2 + 9) := by ring
      rw [h2]
      exact portEval_encodeE c n es
  have hsItems_eq : sItems x = itemsStream (colorItems n es) := by
    dsimp only [sItems]
    rw [hsX_eq, hsY_eq, hsZ_eq, hsFree_eq 0, hsFree_eq 1, hsFree_eq 2,
      hsPass_eq 0, hsPass_eq 1, hsPass_eq 2, hsAbs_eq 0, hsAbs_eq 1, hsAbs_eq 2,
      hsPort_eq 0, hsPort_eq 1, hsPort_eq 2]
    simp only [colorItems, fourBinItems, colorTriples, tItems, itemsStream, List.map_append,
      List.flatMap_append, List.append_assoc, q, cut, m]
    rfl
  have hencSP_eq : encSkelPeriod x = bitEncode (skelPeriod B) := by
    simp [encSkelPeriod, hLB, skelPeriod, bitEncode, BitstringEncoding.toEncoding, j1b, j2b]
  have hencJobs_eq : encJobs x = bitEncode (allJobs p B (colorItems n es)) := by
    simp only [encJobs, hLP, hencSP_eq, hsItems_eq, scan_itemJobStep, allJobs, skelJobs]
    simp only [bitEncode, BitstringEncoding.toEncoding, List.map_append, List.flatten_append]
    apply congrArg (· ++ ((List.map bitEncode (itemJobs (colorItems n es))).map delimit).flatten)
    induction p with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.flatten_append, ih]
  have hencK_eq : encK x = bitEncode (mpmK p B) := by
    simp only [encK, Function.comp_apply, hLK, BinaryNatEncoding.bitEncode_nat]
  have hencArcs_eq : encArcs x = bitEncode (allArcs p B (colorItems n es)) := by
    simp [encArcs, hLT, hsItems_eq, scan_itemMaskStep, allArcs, arcMask, skelMask, T,
      List.append_assoc]
  have hencWeights_eq : encWeights x = bitEncode (allWeights p B (colorItems n es)) := by
    simp only [encWeights, wtTmpl, encWb, encW1b, Function.comp_apply, hLT, hLW, hLW1, hsItems_eq,
      scan_itemWtStep, allWeights]
    simp only [bitEncode, BitstringEncoding.toEncoding, List.map_append, List.flatten_append,
      List.map_replicate, T, W]
    apply congrArg ((List.replicate (p * (B + 8)) (delimit (encodeNat (mpmW p B)))).flatten ++ ·)
    induction (colorItems n es) with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_replicate, List.map_cons,
        List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc, ih]
      rfl
  dsimp only [encColorToMPM, encPreWt, encCore, encJobsK]
  rw [hencJobs_eq, hencK_eq, hencArcs_eq, hencWeights_eq, ← BinaryNatEncoding.bitEncode_nat 2]
  rfl

-- ============================================================================
-- Main NP-hardness theorem
-- ============================================================================

private theorem reduceCol_good (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have hg := colGood_colSt φ
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, hg.three_le, ?_, ?_⟩
    · have hmem : (0, 1) ∈ (colSt φ).em.reverse := List.mem_reverse.2 hg.palette.1
      have hne : (colSt φ).em.reverse ≠ [] := List.ne_nil_of_mem hmem
      exact Nat.pos_of_ne_zero (List.length_pos_iff.2 hne).ne'
    · intro e he
      exact hg.em_lt e (List.mem_reverse.1 he)
  · refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by omega, by simp, ?_⟩
    decide

/-- **SAT reduces to `PMPM2|chains; p_i=1|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), via the case `μᵢ = {M₁, M₂}`, and
Timkovsky (1998), as recorded in Brucker and Knust's classification; Brucker (2007), Chapter 10.
-/
public theorem satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmParallelTwoMachinesUnitChainsWeightedCompletionDec := by
  refine ⟨encColorToMPM ∘ reduceCol,
    isPolyTime_reduceCol.comp isPolyTime_encColorToMPM, fun x => ?_⟩
  obtain ⟨n, es, hred, hn, hm, he⟩ := reduceCol_good x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hred, encColorToMPM_encodeE,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  have hwf : WellFormed (colorToMPM n es) := colorToMPM_wellFormed n es hn hm he
  have hiff : (edgeGraph n es).Colorable 3 ↔
      MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (colorToMPM n es) :=
    colorToMPM_feasible_iff n es hn hm he
  exact ⟨fun ⟨_, hc⟩ => ⟨hwf, hiff.1 hc⟩,
    fun ⟨_, hf⟩ => ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, hiff.2 hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
