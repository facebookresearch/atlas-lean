/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs

import CSLibExt.Complexity.NPComplete.GraphSquareRoot.Internal.Construction
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to GRAPH SQUARE ROOT

This module proves
`MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot.satDec_polyManyOneRed_graphSquareRoot`:
SAT has a polynomial-time many-one reduction to GRAPH SQUARE ROOT.

The reduction composes the library's SAT-to-3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`)
with a polynomial-time reduction from 3-COLOR to GRAPH SQUARE ROOT, derived here from the tail
gadget of Motwani and Sudan and the set-splitting construction of Farzad, Lau, Le, and Tuy
(and Nguyen). The combinatorial construction `Internal.target` and its correctness equivalence
`Internal.feasible_target_iff` live in
`CSLibExt.Complexity.NPComplete.GraphSquareRoot.Internal.Construction`.

The edge list of `Internal.target n es` is emitted as a concatenation of regular
arithmetic-progression lists and per-edge incidence lists, computed in polynomial time by
finite-state scans (`Cslib.Complexity.PolynomialEncoding.StreamScan`) and two multi-stack
transducers built on `Cslib.Complexity.PolynomialEncoding.UnaryNat`.

## References

* [R. Motwani and M. Sudan, *Computing Roots of Graphs is Hard* (Theorem 2, p. 3; Lemma 4, pp.
6–7)][motwani1994roots]
  (published in *Discrete Applied Mathematics* 54 (1994), 81–88,
  doi:10.1016/0166-218X(94)00023-9, not read; unverified).
* [B. Farzad, L. C. Lau, V. B. Le, and N. N. Tuy, *Computing Graph Roots Without Short Cycles*
(Section 4, pp. 405–406)][farzad2009shortcycles].
* [N. T. Nguyen, *Graph Powers: Hardness Results, Good Characterizations and Efficient Algorithms*
(Section 5.1, pp. 43–47)][nguyen2009powers].
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

open Cslib.Complexity.Karp Internal

/-! ### Polynomial-time transducers for `target n es` -/

section Transducers

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private theorem eq_replicate_true_of_readUnaryLength_none :
    ∀ {x : List Bool}, readUnaryLength x = none → x = List.replicate x.length true
  | [], _ => rfl
  | false :: _, h => by simp [readUnaryLength] at h
  | true :: x, h => by
    have hx : readUnaryLength x = none := by
      unfold readUnaryLength at h
      cases h' : readUnaryLength x with
      | none => rfl
      | some p => simp [h'] at h
    rw [List.length_cons, List.replicate_succ, ← eq_replicate_true_of_readUnaryLength_none hx]

private def dOne (b : Bool) : Option Bool := if b then some true else none

private theorem isBitBlock_dOne (k : ℕ) :
    IsBitBlock dOne (List.replicate k true) (List.replicate k true) := by simp [IsBitBlock, dOne]

private theorem pairBits_length_le (a b : ℕ) :
    (delimit (bitEncode (a, b))).length ≤ 4 * a + 2 * b + 11 := by
  have ha := EmitSS.encodeNat_length_le a
  have hb := EmitSS.encodeNat_length_le b
  have hdel : ∀ l : List Bool, (delimit l).length = 2 * l.length + 1 := fun l => by
    induction l with
    | nil => rfl
    | cons _ l ih => simp [delimit, ih]; omega
  change (delimit (delimit (Computability.encodeNat a) ++ Computability.encodeNat b)).length ≤ _
  rw [hdel, List.length_append, hdel]
  omega

private theorem bitEncode_pair_eq (a b : ℕ) :
    bitEncode (a, b) = delimit (Computability.encodeNat a) ++ Computability.encodeNat b := rfl

private theorem bitEncode_append_list {α : Type*} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by simp [bitEncode_eq_flatMap]

private theorem bitEncode_list_length_le (L : List (ℕ × ℕ)) (B : ℕ)
    (hB : ∀ e ∈ L, e.1 ≤ B ∧ e.2 ≤ B) :
    (bitEncode L).length ≤ L.length * (6 * B + 11) := by
  induction L with
  | nil => simp [bitEncode_eq_flatMap]
  | cons e L ih =>
    rcases e with ⟨a, b⟩
    rw [bitEncode_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := pairBits_length_le a b
    have h2 := hB (a, b) (by simp)
    have h3 := ih (fun e' he' => hB e' (List.mem_cons_of_mem _ he'))
    omega

/-! #### Finite-state unary parameter extractors from `encodeE n es` -/

private def linUnaryStep (a b c : ℕ) : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true  => (0, List.replicate a true)
  | 0, false => (1, List.replicate c true)
  | 1, true  => (1, [])
  | 1, false => (2, [])
  | 2, true  => (2, [])
  | 2, false => (1, List.replicate b true)

private def linUnary (a b c : ℕ) : List Bool → List Bool :=
  scan (linUnaryStep a b c) (fun _ => [false]) 0

private theorem isPolyTime_linUnary (a b c : ℕ) : IsPolyTime (linUnary a b c) :=
  polyScan _ _ _

private theorem scan_linUnary_edgeBits (a b c : ℕ) (es : List (ℕ × ℕ)) :
    scan (linUnaryStep a b c) (fun _ => [false]) 1 (edgeBits es) =
      List.replicate (b * es.length) true ++ [false] := by
  have hones (q : Fin 3) (hq : q = 1 ∨ q = 2) (k : ℕ) (r : List Bool) :
      scan (linUnaryStep a b c) (fun _ => [false]) q (List.replicate k true ++ r) =
        scan (linUnaryStep a b c) (fun _ => [false]) q r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases hq with rfl | rfl <;> simp [List.replicate_succ, scan, linUnaryStep, ih]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits]
    rw [he, hones 1 (Or.inl rfl), scan, linUnaryStep, List.nil_append,
      hones 2 (Or.inr rfl), scan, linUnaryStep, ih]
    simp only [List.length_cons, ← List.append_assoc, List.replicate_append_replicate, Nat.mul_succ]
    congr 2; omega

private theorem linUnary_encodeE (a b c n : ℕ) (es : List (ℕ × ℕ)) :
    linUnary a b c (encodeE n es) =
      List.replicate (a * n + b * es.length + c) true ++ [false] := by
  rw [encodeE_eq]
  have hpref : ∀ k r, scan (linUnaryStep a b c) (fun _ => [false]) 0 (List.replicate k true ++ r) =
      List.replicate (a * k) true ++ scan (linUnaryStep a b c) (fun _ => [false]) 0 r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, linUnaryStep, ih,
        ← List.append_assoc, List.replicate_append_replicate, Nat.mul_succ]
      congr 2; omega
  unfold linUnary
  rw [hpref, scan, linUnaryStep, scan_linUnary_edgeBits]
  simp only [← List.append_assoc, List.replicate_append_replicate]
  congr 2; omega

private def projUnaryStep (useSnd : Bool) (mul : ℕ) : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true  => (0, [])
  | 0, false => (1, [])
  | 1, true  => (1, if useSnd then [] else List.replicate mul true)
  | 1, false => (2, if useSnd then [] else [false])
  | 2, true  => (2, if useSnd then List.replicate mul true else [])
  | 2, false => (1, if useSnd then [false] else [])

private def projUnary (useSnd : Bool) (mul : ℕ) : List Bool → List Bool :=
  scan (projUnaryStep useSnd mul) (fun _ => []) 0

private theorem isPolyTime_projUnary (useSnd : Bool) (mul : ℕ) :
    IsPolyTime (projUnary useSnd mul) :=
  polyScan _ _ _

private theorem projUnary_encodeE (useSnd : Bool) (mul n : ℕ) (es : List (ℕ × ℕ)) :
    projUnary useSnd mul (encodeE n es) =
      es.flatMap fun e =>
        List.replicate (mul * (if useSnd then e.2 else e.1)) true ++ [false] := by
  have hskip (k : ℕ) (r : List Bool) :
      scan (projUnaryStep useSnd mul) (fun _ => []) 0 (List.replicate k true ++ r) =
        scan (projUnaryStep useSnd mul) (fun _ => []) 0 r := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, projUnaryStep, ih]
  have hones1 (k : ℕ) (r : List Bool) :
      scan (projUnaryStep useSnd mul) (fun _ => []) 1 (List.replicate k true ++ r) =
        (if useSnd then [] else List.replicate (mul * k) true) ++
          scan (projUnaryStep useSnd mul) (fun _ => []) 1 r := by
    induction k with
    | zero => cases useSnd <;> simp
    | succ k ih =>
      cases useSnd <;>
        simp [List.replicate_succ, scan, projUnaryStep, ih, ← List.append_assoc,
          List.replicate_append_replicate, Nat.mul_succ, Nat.add_comm]
  have hones2 (k : ℕ) (r : List Bool) :
      scan (projUnaryStep useSnd mul) (fun _ => []) 2 (List.replicate k true ++ r) =
        (if useSnd then List.replicate (mul * k) true else []) ++
          scan (projUnaryStep useSnd mul) (fun _ => []) 2 r := by
    induction k with
    | zero => cases useSnd <;> simp
    | succ k ih =>
      cases useSnd <;>
        simp [List.replicate_succ, scan, projUnaryStep, ih, ← List.append_assoc,
          List.replicate_append_replicate, Nat.mul_succ, Nat.add_comm]
  have hedges : ∀ es : List (ℕ × ℕ), scan (projUnaryStep useSnd mul) (fun _ => []) 1 (edgeBits es) =
        es.flatMap fun e =>
          List.replicate (mul * (if useSnd then e.2 else e.1)) true ++ [false] := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he : edgeBits (e :: es) =
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) :=
            by
        simp [edgeBits]
      rw [he, hones1, scan, projUnaryStep, hones2, scan, projUnaryStep, ih]
      cases useSnd <;> simp [List.append_assoc]
  unfold projUnary
  rw [encodeE_eq, hskip, scan, projUnaryStep, List.nil_append, hedges]

/-! #### Machine 1: `GridTM` for rectangular, triangular and diagonal edge lists -/

private inductive GridMode | rect | tri | diag
  deriving DecidableEq

private inductive GridOwn | inp | a | b | c0 | d0 | c | d | tmp | acc
  deriving DecidableEq

private instance : Fintype GridOwn where
  elems := ⟨↑[GridOwn.inp, .a, .b, .c0, .d0, .c, .d, .tmp, .acc], by decide⟩
  complete x := by cases x <;> decide

private abbrev GridK := EmitSS.K ⊕ GridOwn

@[reducible] private def GridΓ : GridK → Type
  | .inl k => EmitSS.Γ k
  | .inr _ => Bool

private instance instFintypeGridΓ : ∀ k : GridK, Fintype (GridΓ k)
  | .inl k => by cases k <;> infer_instance
  | .inr _ => inferInstanceAs (Fintype Bool)

private inductive GridLab
  | rdA | popA | rdB | popB | rdC | popC | rdD | popD
  | outer | ic1 | ic2 | bumpC | id1 | id2 | inner
  | cpC1 | cpC2 | unC (l : UnaryNat.Lab)
  | cpA1 | cpA2 | unA (l : UnaryNat.Lab)
  | fr | incC | clrC | incA | fin | done
  deriving DecidableEq

private def gridLabEquiv : GridLab ≃ Fin 25 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab where
  toFun
    | .rdA => .inl 0 | .popA => .inl 1 | .rdB => .inl 2 | .popB => .inl 3
    | .rdC => .inl 4 | .popC => .inl 5 | .rdD => .inl 6 | .popD => .inl 7
    | .outer => .inl 8 | .ic1 => .inl 9 | .ic2 => .inl 10 | .bumpC => .inl 11
    | .id1 => .inl 12 | .id2 => .inl 13 | .inner => .inl 14 | .cpC1 => .inl 15
    | .cpC2 => .inl 16 | .cpA1 => .inl 17 | .cpA2 => .inl 18 | .fr => .inl 19
    | .incC => .inl 20 | .clrC => .inl 21 | .incA => .inl 22 | .fin => .inl 23
    | .done => .inl 24
    | .unC l => .inr (.inl l)
    | .unA l => .inr (.inr l)
  invFun
    | .inl ⟨0, _⟩ => .rdA | .inl ⟨1, _⟩ => .popA | .inl ⟨2, _⟩ => .rdB | .inl ⟨3, _⟩ => .popB
    | .inl ⟨4, _⟩ => .rdC | .inl ⟨5, _⟩ => .popC | .inl ⟨6, _⟩ => .rdD | .inl ⟨7, _⟩ => .popD
    | .inl ⟨8, _⟩ => .outer | .inl ⟨9, _⟩ => .ic1 | .inl ⟨10, _⟩ => .ic2 | .inl ⟨11, _⟩ => .bumpC
    | .inl ⟨12, _⟩ => .id1 | .inl ⟨13, _⟩ => .id2 | .inl ⟨14, _⟩ => .inner | .inl ⟨15, _⟩ => .cpC1
    | .inl ⟨16, _⟩ => .cpC2 | .inl ⟨17, _⟩ => .cpA1 | .inl ⟨18, _⟩ => .cpA2 | .inl ⟨19, _⟩ => .fr
    | .inl ⟨20, _⟩ => .incC | .inl ⟨21, _⟩ => .clrC | .inl ⟨22, _⟩ => .incA | .inl ⟨23, _⟩ => .fin
    | .inl ⟨24, _⟩ => .done
    | .inl ⟨_, _⟩ => .done
    | .inr (.inl l) => .unC l
    | .inr (.inr l) => .unA l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | l | l
    · interval_cases k <;> rfl
    · rfl
    · rfl

private instance : Fintype GridLab := Fintype.ofEquiv _ gridLabEquiv.symm

private def gridEmb : SEmb EmitSS.Γ GridΓ where
  e := Sum.inl
  inj _ _ h := Sum.inl.inj h
  ι _ := Equiv.refl _

private def gridUnCLabel (l : UnaryNat.Lab) : GridLab := if l = .done then .cpA1 else .unC l
private def gridUnALabel (l : UnaryNat.Lab) : GridLab := if l = .done then .fr else .unA l

private def gridProg (mode : GridMode) (s₁ s₂ : ℕ) : GridLab → TM2.Stmt GridΓ GridLab Bool
  | .rdA => moveB (.inr .inp) (.inr .a) dOne (fun _ => true) .rdA .popA
  | .popA => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdB) (.goto fun _ => .fin)
  | .rdB => moveB (.inr .inp) (.inr .b) dOne (fun _ => true) .rdB .popB
  | .popB => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdC) (.goto fun _ => .fin)
  | .rdC => moveB (.inr .inp) (.inr (if mode = .diag then .c else .c0))
      dOne (fun _ => true) .rdC .popC
  | .popC => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdD) (.goto fun _ => .fin)
  | .rdD => moveB (.inr .inp) (.inr .d0) dOne (fun _ => true) .rdD .popD
  | .popD => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .outer) (.goto fun _ => .fin)
  | .outer => .pop (.inr .b) (fun _ o => o.isSome) <|
      .branch id
        (match mode with
          | .diag => .push (.inr .d) (fun _ => true) (.goto fun _ => .inner)
          | .rect | .tri => .goto fun _ => .ic1)
        (.goto fun _ => .fin)
  | .ic1 => moveB (.inr (if mode = .rect then .c0 else .a)) (.inr .tmp) some id .ic1 .ic2
  | .ic2 => splitB (.inr .tmp) (.inr (if mode = .rect then .c0 else .a)) (.inr .c)
      some id id .ic2 (if mode = .tri then .bumpC else .id1)
  | .bumpC => emitR (.inr .c) (List.replicate s₁ true) .id1
  | .id1 => moveB (.inr (if mode = .rect then .d0 else .b)) (.inr .tmp) some id .id1 .id2
  | .id2 => splitB (.inr .tmp) (.inr (if mode = .rect then .d0 else .b)) (.inr .d)
      some id id .id2 .inner
  | .inner => .pop (.inr .d) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cpC1)
        (.goto fun _ => if mode = .diag then .incA else .clrC)
  | .cpC1 => moveB (.inr .c) (.inr .tmp) some id .cpC1 .cpC2
  | .cpC2 => splitB (.inr .tmp) (.inr .c) (.inl .A) some id (fun _ => EmitSS.U)
      .cpC2 (.unC (.emit .hv))
  | .unC l => mapS gridEmb gridUnCLabel (UnaryNat.prog false l)
  | .cpA1 => moveB (.inr .a) (.inr .tmp) some id .cpA1 .cpA2
  | .cpA2 => splitB (.inr .tmp) (.inr .a) (.inl .A) some id (fun _ => EmitSS.U)
      .cpA2 (.unA (.emit .hv))
  | .unA l => mapS gridEmb gridUnALabel (UnaryNat.prog true l)
  | .fr => emitFrame (.inl .O) (.inr .acc) some id .fr .incC
  | .incC => emitR (.inr .c) (List.replicate s₂ true) .inner
  | .clrC => .pop (.inr .c) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .clrC) (.goto fun _ => .incA)
  | .incA => emitR (.inr .a) (List.replicate s₁ true) .outer
  | .fin => moveB (.inr .acc) (.inl .O) some id .fin .done
  | .done => .halt

private def gridCfg (x : List Bool) (a b c0 d0 c d : ℕ) (o acc : List Bool) :
    ∀ k : GridK, List (GridΓ k)
  | .inl .O => o | .inl _ => []
  | .inr .inp => x | .inr .a => List.replicate a true | .inr .b => List.replicate b true
  | .inr .c0 => List.replicate c0 true | .inr .d0 => List.replicate d0 true
  | .inr .c => List.replicate c true | .inr .d => List.replicate d true
  | .inr .tmp => [] | .inr .acc => acc

private theorem gridCfg_ss (x o acc : List Bool) (a b c0 d0 c d : ℕ) (k : EmitSS.K)
    (hk : k ≠ .O) : gridCfg x a b c0 d0 c d o acc (.inl k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private theorem grid_embeds_unC (mode : GridMode) (s₁ s₂ : ℕ) :
    Embeds gridEmb gridUnCLabel (UnaryNat.prog false) (gridProg mode s₁ s₂) := fun l => by
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [gridUnCLabel, h, gridProg])

private theorem grid_embeds_unA (mode : GridMode) (s₁ s₂ : ℕ) :
    Embeds gridEmb gridUnALabel (UnaryNat.prog true) (gridProg mode s₁ s₂) := fun l => by
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [gridUnALabel, h, gridProg])

private theorem grid_pair_run (mode : GridMode) (s₁ s₂ : ℕ) (x acc : List Bool)
    (a b c0 d0 c d : ℕ) (w : Bool) :
    ∃ w', RunLe (gridProg mode s₁ s₂) (720 * (a + c) + 700)
      ⟨some .cpC1, w, gridCfg x a b c0 d0 c d [] acc⟩
      ⟨some .inner, w', gridCfg x a b c0 d0 (c + s₂) d []
        ((delimit (bitEncode (a, c))).reverse ++ acc)⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := gridProg mode s₁ s₂) (self := GridLab.cpC1)
    (next := .cpC2) (a := Sum.inr .c) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
    (List.replicate c true) (List.replicate c true) [] w (gridCfg x a b c0 d0 c d [] acc)
    (by simp [gridCfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := gridProg mode s₁ s₂) (self :=
    GridLab.cpC2)
    (next := .unC (.emit .hv)) (a := Sum.inr .tmp) (b := .inr .c) (c := .inl .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
    (List.replicate c true) [] w₁ S₁ rfl (by simpa [gridCfg] using h1b)
  let Si₁ : ∀ k, List (EmitSS.Γ k) := fun k => S₂ (.inl k)
  have hA₁ : Si₁ .A = cnt EmitSS.U c := by
    simp [Si₁, h2c, h1f (.inl .A) (by decide) (by decide), gridCfg, cnt]
  have hss₁ : ∀ k : EmitSS.K, k ≠ .A → Si₁ k = [] := fun k hk => by
    have := h2f (.inl k) (by simp) (by simp) (by simpa using hk)
    rw [h1f (.inl k) (by simp) (by simp)] at this
    cases k <;> simpa [Si₁, gridCfg] using this
  obtain ⟨w₂, U₁, r₃, hUO₁, hUA₁, hUH₁, hUT₁, hUX₁, hUf₁⟩ :=
    UnaryNat.run_raw c [] false Si₁ hA₁ (hss₁ .H (by decide)) (hss₁ .T (by decide))
      (hss₁ .O (by decide)) (hss₁ .X (by decide))
  obtain ⟨S₃, r₃', h3a, h3f⟩ := runLe_embed gridUnCLabel (grid_embeds_unC mode s₁ s₂) r₃
    (fun k => by change S₂ (.inl k) = (Si₁ k).map id; simp [Si₁])
  have hS₃ : S₃ = gridCfg x a b c0 d0 c d (Computability.encodeNat c) acc := by
    funext k; rcases k with k | q
    · have hk : S₃ (.inl k) = U₁ k := by
        have := h3a k; change S₃ (.inl k) = (U₁ k).map id at this; simpa using this
      rw [hk]
      cases k with
      | O => simpa [gridCfg] using hUO₁
      | A => simpa [gridCfg] using hUA₁
      | H => simpa [gridCfg] using hUH₁
      | T => simpa [gridCfg] using hUT₁
      | X => simpa [gridCfg] using hUX₁
      | _ =>
        rw [hUf₁ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hss₁ _ (by decide)]; rfl
    · rw [h3f (.inr q) (fun _ => by simp [gridEmb])]
      cases q with
      | tmp => exact h2a
      | c => rw [h2b, h1a]; simp [gridCfg]
      | _ => rw [h2f _ (by decide) (by decide) (by decide), h1f _ (by decide) (by decide)]; rfl
  rw [show gridUnCLabel (.emit .hv) = .unC (.emit .hv) from rfl,
    show gridUnCLabel .done = .cpA1 from rfl, hS₃] at r₃'
  obtain ⟨w₃, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := gridProg mode s₁ s₂) (self := GridLab.cpA1)
    (next := .cpA2) (a := Sum.inr .a) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
    (List.replicate a true) (List.replicate a true) [] w₂
    (gridCfg x a b c0 d0 c d (Computability.encodeNat c) acc) (by simp [gridCfg]) (by simp
      [IsBitBlock]) rfl
  obtain ⟨S₅, r₅, h5a, h5b, h5c, h5f⟩ := splitB_run (M := gridProg mode s₁ s₂) (self :=
    GridLab.cpA2)
    (next := .unA (.emit .hv)) (a := Sum.inr .tmp) (b := .inr .a) (c := .inl .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
    (List.replicate a true) [] w₃ S₄ rfl (by simpa [gridCfg] using h4b)
  let Si₂ : ∀ k, List (EmitSS.Γ k) := fun k => S₅ (.inl k)
  have hA₂ : Si₂ .A = cnt EmitSS.U a := by
    simp [Si₂, h5c, h4f (.inl .A) (by decide) (by decide), gridCfg, cnt]
  have hss₂ : ∀ k : EmitSS.K, k ≠ .A → k ≠ .O → Si₂ k = [] := fun k hk1 hk2 => by
    have := h5f (.inl k) (by simp) (by simp) (by simpa using hk1)
    rw [h4f (.inl k) (by simp) (by simp)] at this
    rw [show Si₂ k = S₅ (.inl k) from rfl, this];
      exact gridCfg_ss x (Computability.encodeNat c) acc a b c0 d0 c d k hk2
  have hO₂ : Si₂ .O = Computability.encodeNat c := by
    have := h5f (.inl .O) (by decide) (by decide) (by decide)
    rw [h4f (.inl .O) (by decide) (by decide)] at this
    simpa [Si₂, gridCfg] using this
  obtain ⟨U₂, r₆, hUO₂, hUA₂, hUH₂, hUT₂, hUf₂⟩ :=
    UnaryNat.run_framed a (Computability.encodeNat c) false Si₂ hA₂
      (hss₂ .H (by decide) (by decide)) (hss₂ .T (by decide) (by decide)) hO₂
  obtain ⟨S₆, r₆', h6a, h6f⟩ := runLe_embed gridUnALabel (grid_embeds_unA mode s₁ s₂) r₆
    (fun k => by change S₅ (.inl k) = (Si₂ k).map id; simp [Si₂])
  have hS₆ : S₆ = gridCfg x a b c0 d0 c d (bitEncode (a, c)) acc := by
    funext k; rcases k with k | q
    · have hk : S₆ (.inl k) = U₂ k := by
        have := h6a k; change S₆ (.inl k) = (U₂ k).map id at this; simpa using this
      rw [hk]
      cases k with
      | O => simpa [gridCfg, bitEncode_pair_eq] using hUO₂
      | A => simpa [gridCfg] using hUA₂
      | H => simpa [gridCfg] using hUH₂
      | T => simpa [gridCfg] using hUT₂
      | _ =>
        rw [hUf₂ _ (by decide) (by decide) (by decide) (by decide),
          hss₂ _ (by decide) (by decide)]; rfl
    · rw [h6f (.inr q) (fun _ => by simp [gridEmb])]
      cases q with
      | tmp => exact h5a
      | a => rw [h5b, h4a]; simp [gridCfg]
      | _ => rw [h5f _ (by decide) (by decide) (by decide), h4f _ (by decide) (by decide)]; rfl
  rw [show gridUnALabel (.emit .hv) = .unA (.emit .hv) from rfl,
    show gridUnALabel .done = .fr from rfl, hS₆] at r₆'
  obtain ⟨S₇, r₇, h7a, h7b, h7f⟩ := emitFrame_run (M := gridProg mode s₁ s₂) (self := GridLab.fr)
    (next := .incC) (a := Sum.inl .O) (b := .inr .acc) (d := some) (g := id) rfl (by decide)
    id (fun _ => rfl) (bitEncode (a, c)) [] false
    (gridCfg x a b c0 d0 c d (bitEncode (a, c)) acc) rfl (by simp [gridCfg])
  have hS₇ : S₇ = gridCfg x a b c0 d0 c d [] ((delimit (bitEncode (a, c))).reverse ++ acc) := by
    funext k; rcases k with k | q
    · cases k with
      | O => exact h7a
      | _ => rw [h7f _ (by decide) (by decide)]; rfl
    · cases q with
      | acc => simpa [gridCfg] using h7b
      | _ => rw [h7f _ (by decide) (by decide)]; rfl
  rw [hS₇] at r₇
  have r₈ := emitR_run (M := gridProg mode s₁ s₂) (self := GridLab.incC) (next := .inner)
    (k := Sum.inr .c) (ys := List.replicate s₂ true) rfl false
    (gridCfg x a b c0 d0 c d [] ((delimit (bitEncode (a, c))).reverse ++ acc))
  have hS₈ : update (gridCfg x a b c0 d0 c d [] ((delimit (bitEncode (a, c))).reverse ++ acc))
      (.inr .c) (List.replicate s₂ true ++
        gridCfg x a b c0 d0 c d [] ((delimit (bitEncode (a, c))).reverse ++ acc) (.inr .c)) =
      gridCfg x a b c0 d0 (c + s₂) d [] ((delimit (bitEncode (a, c))).reverse ++ acc) := by
    funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q with
      | c => rw [update_self]; simp [gridCfg, List.replicate_append_replicate, Nat.add_comm]
      | _ => rw [update_of_ne (by decide)]; rfl
  rw [hS₈] at r₈
  have hlen : (bitEncode (a, c)).length ≤ 2 * a + c + 5 := by
    have := pairBits_length_le a c
    have hdel : (delimit (bitEncode (a, c))).length = 2 * (bitEncode (a, c)).length + 1 := by
      induction bitEncode (a, c) with
      | nil => rfl
      | cons _ l ih => simp [delimit, ih]; omega
    omega
  refine ⟨false, (((((((r₁.trans r₂).le le_rfl).trans r₃').trans ((r₄.trans r₅).le le_rfl)).trans
    r₆').trans ((r₇.trans r₈).le le_rfl)).mono ?_)⟩
  simp only [List.length_replicate]
  omega

private theorem grid_inner_run (mode : GridMode) (s₁ s₂ : ℕ) (x : List Bool)
    (a b c0 d0 : ℕ) : ∀ (d c : ℕ) (acc : List Bool) (w : Bool), ∃ w', RunLe (gridProg mode s₁ s₂)
        (d * (720 * (a + c + s₂ * d) + 705) + 1)
      ⟨some .inner, w, gridCfg x a b c0 d0 c d [] acc⟩
      ⟨some (if mode = .diag then .incA else .clrC), w', gridCfg x a b c0 d0 (c + s₂ * d) 0 []
          ((bitEncode ((List.range d).map fun j => (a, c + s₂ * j))).reverse ++ acc)⟩
  | 0, c, acc, w => by
    have hnil : (bitEncode ((List.range 0).map fun j => (a, c + s₂ * j))).reverse ++ acc = acc := by
      simp [bitEncode_eq_flatMap]
    rw [hnil, Nat.mul_zero, Nat.add_zero]
    have hup : update (gridCfg x a b c0 d0 c 0 [] acc) (.inr .d) [] = gridCfg x a b c0 d0 c 0 []
      acc := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]
      · cases q <;> simp [gridCfg]
    have r0 : Run (gridProg mode s₁ s₂) 1 ⟨some .inner, w, gridCfg x a b c0 d0 c 0 [] acc⟩
        ⟨some (if mode = .diag then .incA else .clrC), false, gridCfg x a b c0 d0 c 0 [] acc⟩ := by
      apply Run.single
      simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_zero, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
    exact ⟨false, r0.le (by omega)⟩
  | d + 1, c, acc, w => by
    have hup : update (gridCfg x a b c0 d0 c (d + 1) [] acc) (.inr .d)
        (List.replicate d true) = gridCfg x a b c0 d0 c d [] acc := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]; cases k <;> rfl
      · cases q <;> simp [gridCfg]
    have r₀ : Run (gridProg mode s₁ s₂) 1
        ⟨some .inner, w, gridCfg x a b c0 d0 c (d + 1) [] acc⟩
        ⟨some .cpC1, true, gridCfg x a b c0 d0 c d [] acc⟩ := by
      apply Run.single
      simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_succ, List.head?_cons,
        Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true, hup]
    obtain ⟨w₁, r₁⟩ := grid_pair_run mode s₁ s₂ x acc a b c0 d0 c d true
    obtain ⟨w₂, r₂⟩ := grid_inner_run mode s₁ s₂ x a b c0 d0 d (c + s₂)
      ((delimit (bitEncode (a, c))).reverse ++ acc) w₁
    have hmap : ((List.range (d + 1)).map fun j => (a, c + s₂ * j)) =
        (a, c) :: ((List.range d).map fun j => (a, (c + s₂) + s₂ * j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.mul_zero, Nat.add_zero, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro j _
      exact Prod.ext rfl (by rw [Nat.mul_succ]; omega)
    have hacc : (bitEncode ((List.range d).map fun j => (a, c + s₂ + s₂ * j))).reverse ++
        ((delimit (bitEncode (a, c))).reverse ++ acc) =
        (bitEncode ((List.range (d + 1)).map fun j => (a, c + s₂ * j))).reverse ++ acc := by
      rw [hmap, bitEncode_cons, List.reverse_append, List.append_assoc]
    have hc : c + s₂ + s₂ * d = c + s₂ * (d + 1) := by rw [Nat.mul_succ]; omega
    rw [hc, hacc] at r₂
    refine ⟨w₂, ((r₀.le le_rfl).trans (r₁.trans r₂)).mono ?_⟩
    have hs2 : s₂ * (d + 1) = s₂ * d + s₂ := Nat.mul_succ s₂ d
    have hle : d * (720 * (a + (c + s₂) + s₂ * d) + 705) ≤
        d * (720 * (a + c + s₂ * (d + 1)) + 705) := Nat.mul_le_mul_left _ (by omega)
    have hle2 : 720 * (a + c) + 700 + 1 ≤ 720 * (a + c + s₂ * (d + 1)) + 705 := by omega
    have hsucc : (d + 1) * (720 * (a + c + s₂ * (d + 1)) + 705) =
        d * (720 * (a + c + s₂ * (d + 1)) + 705) + (720 * (a + c + s₂ * (d + 1)) + 705) :=
      Nat.succ_mul _ _
    omega

private theorem grid_clrC_run (mode : GridMode) (s₁ s₂ : ℕ) (x acc : List Bool)
    (a b c0 d0 : ℕ) : ∀ (c : ℕ) (w : Bool), Run (gridProg mode s₁ s₂) (c + 1)
      ⟨some .clrC, w, gridCfg x a b c0 d0 c 0 [] acc⟩
      ⟨some .incA, false, gridCfg x a b c0 d0 0 0 [] acc⟩
  | 0, w => by
    apply Run.single
    have hup : update (gridCfg x a b c0 d0 0 0 [] acc) (.inr .c) [] = gridCfg x a b c0 d0 0 0 []
      acc := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]
      · cases q <;> simp [gridCfg]
    simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_zero, List.head?_nil,
      Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
  | c + 1, w => by
    have hup : update (gridCfg x a b c0 d0 (c + 1) 0 [] acc) (.inr .c)
        (List.replicate c true) = gridCfg x a b c0 d0 c 0 [] acc := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]; cases k <;> rfl
      · cases q <;> simp [gridCfg]
    have h1 : TM2.step (gridProg mode s₁ s₂)
        ⟨some .clrC, w, gridCfg x a b c0 d0 (c + 1) 0 [] acc⟩ =
        some ⟨some .clrC, true, gridCfg x a b c0 d0 c 0 [] acc⟩ := by
      simp only [TM2.step, gridProg, TM2.stepAux, gridCfg, List.replicate_succ, List.head?_cons,
        Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true, hup]
    exact Run.head h1 (grid_clrC_run mode s₁ s₂ x acc a b c0 d0 c true)

private theorem grid_incA_run (mode : GridMode) (s₁ s₂ : ℕ) (x acc : List Bool)
    (a b c0 d0 c : ℕ) (w : Bool) :
    Run (gridProg mode s₁ s₂) 1
      ⟨some .incA, w, gridCfg x a b c0 d0 c 0 [] acc⟩
      ⟨some .outer, w, gridCfg x (a + s₁) b c0 d0 c 0 [] acc⟩ := by
  have r := emitR_run (M := gridProg mode s₁ s₂) (self := GridLab.incA) (next := .outer)
    (k := Sum.inr .a) (ys := List.replicate s₁ true) rfl w (gridCfg x a b c0 d0 c 0 [] acc)
  have hup : update (gridCfg x a b c0 d0 c 0 [] acc) (.inr .a)
      (List.replicate s₁ true ++ gridCfg x a b c0 d0 c 0 [] acc (.inr .a)) =
      gridCfg x (a + s₁) b c0 d0 c 0 [] acc := by
    funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q with
      | a => rw [update_self]; simp [gridCfg, List.replicate_append_replicate, Nat.add_comm]
      | _ => rw [update_of_ne (by decide)]; rfl
  rwa [hup] at r

private def gridList (mode : GridMode) (s₁ s₂ a b c0 d0 c : ℕ) : List (ℕ × ℕ) :=
  match mode with
  | .rect => rectList s₁ s₂ a b c0 d0
  | .tri  => triList s₁ a b
  | .diag => diagList s₁ s₂ a c b

private theorem grid_outer_run (mode : GridMode) (s₁ s₂ : ℕ) (x : List Bool)
    (hmode : mode = .tri → s₂ = s₁) (c0 d0 : ℕ) :
    ∀ (b a c : ℕ) (_ : mode ≠ .diag → c = 0) (acc : List Bool) (w : Bool),
    ∃ w' a' c', RunLe (gridProg mode s₁ s₂)
        (b * ((d0 + b + 1) * (720 * (2 * (a + s₁ * b) + c + c0 + s₂ * (d0 + b)) + 720) +
          2 * (a + s₁ * b + c0 + d0 + b) + 20) + 1)
      ⟨some .outer, w, gridCfg x a b c0 d0 c 0 [] acc⟩
      ⟨some .fin, w', gridCfg x a' 0 c0 d0 c' 0 []
        ((bitEncode (gridList mode s₁ s₂ a b c0 d0 c)).reverse ++ acc)⟩
  | 0, a, c, _, acc, w => by
    have hnil : (bitEncode (gridList mode s₁ s₂ a 0 c0 d0 c)).reverse ++ acc = acc := by
      cases mode <;> simp [gridList, rectList, triList, diagList, bitEncode_eq_flatMap]
    rw [hnil]
    have hup : update (gridCfg x a 0 c0 d0 c 0 [] acc) (.inr .b) [] = gridCfg x a 0 c0 d0 c 0 []
      acc := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp)]
      · cases q <;> simp [gridCfg]
    have r0 : Run (gridProg mode s₁ s₂) 1 ⟨some .outer, w, gridCfg x a 0 c0 d0 c 0 [] acc⟩
        ⟨some .fin, false, gridCfg x a 0 c0 d0 c 0 [] acc⟩ := by
      apply Run.single
      simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_zero, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
    exact ⟨false, a, c, r0.le (by omega)⟩
  | b + 1, a, c, hc0, acc, w => by
    have hMstep : ∀ (c₁ : ℕ) (row : List (ℕ × ℕ)) (T : ℕ), (∃ w₁, RunLe (gridProg mode s₁ s₂) T
          ⟨some .outer, w, gridCfg x a (b + 1) c0 d0 c 0 [] acc⟩
          ⟨some .outer, w₁, gridCfg x (a + s₁) b c0 d0 c₁ 0 []
            ((bitEncode row).reverse ++ acc)⟩) →
        (mode ≠ .diag → c₁ = 0) →
        gridList mode s₁ s₂ a (b + 1) c0 d0 c =
          row ++ gridList mode s₁ s₂ (a + s₁) b c0 d0 c₁ →
        T + b * ((d0 + b + 1) * (720 * (2 * (a + s₁ + s₁ * b) + c₁ + c0 + s₂ * (d0 + b)) + 720) +
            2 * (a + s₁ + s₁ * b + c0 + d0 + b) + 20) + 1 ≤
          (b + 1) * ((d0 + (b + 1) + 1) *
            (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) +
            2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) + 1 →
        ∃ w' a' c', RunLe (gridProg mode s₁ s₂)
            ((b + 1) * ((d0 + (b + 1) + 1) *
              (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) +
              2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) + 1)
          ⟨some .outer, w, gridCfg x a (b + 1) c0 d0 c 0 [] acc⟩
          ⟨some .fin, w', gridCfg x a' 0 c0 d0 c' 0 []
            ((bitEncode (gridList mode s₁ s₂ a (b + 1) c0 d0 c)).reverse ++ acc)⟩ := by
      intro c₁ row T ⟨w₁, r₁⟩ hc1 hlist hB
      obtain ⟨w', a', c', r₂⟩ := grid_outer_run mode s₁ s₂ x hmode c0 d0 b (a + s₁) c₁ hc1
        ((bitEncode row).reverse ++ acc) w₁
      rw [hlist, bitEncode_append_list, List.reverse_append, List.append_assoc]
      exact ⟨w', a', c', (r₁.trans r₂).mono (by omega)⟩
    cases mode with
    | diag =>
      have hup : update (update (gridCfg x a (b + 1) c0 d0 c 0 [] acc)
          (.inr .b) (List.replicate b true)) (.inr .d) [true] =
          gridCfg x a b c0 d0 c 1 [] acc := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp), update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [gridCfg]
      have r0 : Run (gridProg .diag s₁ s₂) 1
          ⟨some .outer, w, gridCfg x a (b + 1) c0 d0 c 0 [] acc⟩
          ⟨some .inner, true, gridCfg x a b c0 d0 c 1 [] acc⟩ := by
        apply Run.single
        have hd0 : update (gridCfg x a (b + 1) c0 d0 c 0 [] acc) (.inr .b) (List.replicate b true)
            (.inr .d) = [] := by rw [update_of_ne (by decide)]; rfl
        simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true, hd0, hup]
      obtain ⟨w₁, r₁⟩ := grid_inner_run .diag s₁ s₂ x a b c0 d0 1 c acc true
      simp only [↓reduceIte, Nat.one_mul, Nat.mul_one, List.range_one, List.map_cons, List.map_nil,
        Nat.mul_zero, Nat.add_zero] at r₁
      have r₂ := grid_incA_run .diag s₁ s₂ x
        ((bitEncode [(a, c)]).reverse ++ acc) a b c0 d0 (c + s₂) w₁
      apply hMstep (c + s₂) [(a, c)] _ ⟨w₁, ((r0.le le_rfl).trans (r₁.trans (r₂.le le_rfl)))⟩
        (fun h => absurd rfl h)
      · simp only [gridList, diagList, List.range_succ_eq_map, List.map_cons, List.map_map,
          Nat.mul_zero, Nat.add_zero, Function.comp_def, List.singleton_append]
        congr 1
        apply List.map_congr_left
        intro j _
        exact Prod.ext (by rw [Nat.succ_eq_add_one]; ring) (by rw [Nat.succ_eq_add_one]; ring)
      · have h1 : a + s₁ + s₁ * b = a + s₁ * (b + 1) := by ring
        have h2 : c + s₂ + c0 + s₂ * (d0 + b) = c + c0 + s₂ * (d0 + (b + 1)) := by ring
        have hlin : a + c + s₂ ≤ 2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1)) := by
          have : s₂ ≤ s₂ * (d0 + (b + 1)) := Nat.le_mul_of_pos_right s₂ (by omega)
          omega
        have h3 : 1 + (720 * (a + c + s₂) + 705 + 1) + 1 ≤
            (d0 + (b + 1) + 1) *
              (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) +
              2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20 := by
          have hm : 720 * (a + c + s₂) + 720 ≤
              (d0 + (b + 1) + 1) *
                (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul (show 1 ≤ d0 + (b + 1) + 1 by omega)
              (show 720 * (a + c + s₂) + 720 ≤ _ by omega)
          have hle1 : 1 + (720 * (a + c + s₂) + 705 + 1 + 1) ≤ 720 * (a + c + s₂) + 720 := by
            clear * -; omega
          exact le_trans hle1 (le_trans hm (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        have h4 : b * ((d0 + b + 1) *
            (720 * (2 * (a + s₁ + s₁ * b) + (c + s₂) + c0 + s₂ * (d0 + b)) + 720) +
            2 * (a + s₁ + s₁ * b + c0 + d0 + b) + 20) ≤
            b * ((d0 + (b + 1) + 1) *
              (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) +
              2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) := by
          apply Nat.mul_le_mul_left
          have hm : (d0 + b + 1) *
              (720 * (2 * (a + s₁ + s₁ * b) + (c + s₂) + c0 + s₂ * (d0 + b)) + 720) ≤
              (d0 + (b + 1) + 1) *
                (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) :=
            Nat.mul_le_mul (by omega) (by linarith)
          linarith
        have hsucc := Nat.succ_mul b ((d0 + (b + 1) + 1) *
          (720 * (2 * (a + s₁ * (b + 1)) + c + c0 + s₂ * (d0 + (b + 1))) + 720) +
          2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20)
        linarith
    | rect =>
      obtain rfl : c = 0 := hc0 (by decide)
      have hup : update (gridCfg x a (b + 1) c0 d0 0 0 [] acc) (.inr .b)
          (List.replicate b true) = gridCfg x a b c0 d0 0 0 [] acc := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [gridCfg]
      have r0 : Run (gridProg .rect s₁ s₂) 1
          ⟨some .outer, w, gridCfg x a (b + 1) c0 d0 0 0 [] acc⟩
          ⟨some .ic1, true, gridCfg x a b c0 d0 0 0 [] acc⟩ := by
        apply Run.single
        simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true, hup]
      obtain ⟨w₁, S₁, r1, h1a, h1b, h1f⟩ := moveB_run (M := gridProg .rect s₁ s₂) (self :=
        GridLab.ic1)
        (next := .ic2) (a := Sum.inr .c0) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
        (List.replicate c0 true) (List.replicate c0 true) [] true (gridCfg x a b c0 d0 0 0 [] acc)
        (by simp [gridCfg]) (by simp [IsBitBlock]) rfl
      obtain ⟨S₂, r2, h2a, h2b, h2c, h2f⟩ := splitB_run (M := gridProg .rect s₁ s₂) (self :=
        GridLab.ic2)
        (next := .id1) (a := Sum.inr .tmp) (b := .inr .c0) (c := .inr .c) (d := some)
        (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
        (List.replicate c0 true) [] w₁ S₁ rfl (by simpa [gridCfg] using h1b)
      have hS₂ : S₂ = gridCfg x a b c0 d0 c0 0 [] acc := by
        funext k; rcases k with k | q
        · rw [h2f (.inl k) (by simp) (by simp) (by simp), h1f (.inl k) (by simp) (by simp)];
          cases k <;> rfl
        · cases q with
          | tmp => exact h2a
          | c0 => rw [h2b, h1a]; simp [gridCfg]
          | c => rw [h2c, h1f (.inr .c) (by decide) (by decide)]; simp [gridCfg]
          | _ => rw [h2f _ (by decide) (by decide) (by decide), h1f _ (by decide) (by decide)]; rfl
      rw [hS₂] at r2
      obtain ⟨w₂, S₃, r3, h3a, h3b, h3f⟩ := moveB_run (M := gridProg .rect s₁ s₂) (self :=
        GridLab.id1)
        (next := .id2) (a := Sum.inr .d0) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
        (List.replicate d0 true) (List.replicate d0 true) [] false (gridCfg x a b c0 d0 c0 0 [] acc)
        (by simp [gridCfg]) (by simp [IsBitBlock]) rfl
      obtain ⟨S₄, r4, h4a, h4b, h4c, h4f⟩ := splitB_run (M := gridProg .rect s₁ s₂) (self :=
        GridLab.id2)
        (next := .inner) (a := Sum.inr .tmp) (b := .inr .d0) (c := .inr .d) (d := some)
        (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
        (List.replicate d0 true) [] w₂ S₃ rfl (by simpa [gridCfg] using h3b)
      have hS₄ : S₄ = gridCfg x a b c0 d0 c0 d0 [] acc := by
        funext k; rcases k with k | q
        · rw [h4f (.inl k) (by simp) (by simp) (by simp), h3f (.inl k) (by simp) (by simp)];
          cases k <;> rfl
        · cases q with
          | tmp => exact h4a
          | d0 => rw [h4b, h3a]; simp [gridCfg]
          | d => rw [h4c, h3f (.inr .d) (by decide) (by decide)]; simp [gridCfg]
          | _ => rw [h4f _ (by decide) (by decide) (by decide), h3f _ (by decide) (by decide)]; rfl
      rw [hS₄] at r4
      obtain ⟨w₃, r5⟩ := grid_inner_run .rect s₁ s₂ x a b c0 d0 d0 c0 acc false
      simp only [reduceCtorEq, ↓reduceIte] at r5
      let row := (List.range d0).map fun j => (a, c0 + s₂ * j)
      have r6 := grid_clrC_run .rect s₁ s₂ x ((bitEncode row).reverse ++ acc) a b c0 d0 (c0 +
        s₂ * d0) w₃
      have r7 := grid_incA_run .rect s₁ s₂ x ((bitEncode row).reverse ++ acc) a b c0 d0 0 false
      have rbody : RunLe (gridProg .rect s₁ s₂) _ _ _ :=
        (((((r0.trans r1).trans r2).trans (r3.trans r4)).le le_rfl).trans r5).trans
          ((r6.trans r7).le le_rfl)
      apply hMstep 0 row _ ⟨false, rbody⟩ (fun _ => rfl)
      · simp only [gridList, rectList, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          Nat.mul_zero, Nat.add_zero, row]
        congr 1
        apply List.flatMap_congr
        intro i _
        apply List.map_congr_left
        intro j _
        exact Prod.ext (by rw [Nat.succ_eq_add_one]; ring) rfl
      · simp only [List.length_replicate, Nat.add_zero]
        have h1 : a + s₁ + s₁ * b = a + s₁ * (b + 1) := by ring
        have h2 : s₂ * (d0 + b) ≤ s₂ * (d0 + (b + 1)) := Nat.mul_le_mul_left _ (by omega)
        have h3 : s₂ * d0 ≤ s₂ * (d0 + (b + 1)) := Nat.mul_le_mul_left _ (by omega)
        let Q := 720 * (2 * (a + s₁ * (b + 1)) + c0 + s₂ * (d0 + (b + 1))) + 720
        have hinner : d0 * (720 * (a + c0 + s₂ * d0) + 705) + (c0 + s₂ * d0) + 10 ≤
            (d0 + (b + 1) + 1) * Q := by
          have hm1 : d0 * (720 * (a + c0 + s₂ * d0) + 705) ≤ d0 * Q :=
            Nat.mul_le_mul_left _ (by dsimp [Q]; omega)
          have hm2 : c0 + s₂ * d0 + 10 ≤ Q := by dsimp [Q]; omega
          have hm3 : (d0 + 1) * Q ≤ (d0 + (b + 1) + 1) * Q := Nat.mul_le_mul_right _ (by omega)
          have hadd : (d0 + 1) * Q = d0 * Q + Q := by ring
          linarith
        have hrest : b * ((d0 + b + 1) *
            (720 * (2 * (a + s₁ + s₁ * b) + c0 + s₂ * (d0 + b)) + 720) +
            2 * (a + s₁ + s₁ * b + c0 + d0 + b) + 20) ≤
            b * ((d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) := by
          apply Nat.mul_le_mul_left
          have hm : (d0 + b + 1) * (720 * (2 * (a + s₁ + s₁ * b) + c0 + s₂ * (d0 + b)) + 720) ≤
              (d0 + (b + 1) + 1) * Q := Nat.mul_le_mul (by omega) (by dsimp [Q]; linarith)
          linarith
        have hT : 1 + (c0 + 1) + (c0 + 1) + ((d0 + 1) + (d0 + 1)) +
            (d0 * (720 * (a + c0 + s₂ * d0) + 705) + 1) + (c0 + s₂ * d0 + 1 + 1) ≤
            (d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20 := by
          have h2 : 1 + (c0 + 1) + (c0 + 1) + ((d0 + 1) + (d0 + 1)) + 1 + 1 + 1 ≤
              2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20 := by omega
          calc _ = (d0 * (720 * (a + c0 + s₂ * d0) + 705) + (c0 + s₂ * d0)) +
                  (1 + (c0 + 1) + (c0 + 1) + ((d0 + 1) + (d0 + 1)) + 1 + 1 + 1) := by ring
            _ ≤ (d0 + (b + 1) + 1) * Q + (2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) :=
                  Nat.add_le_add (le_trans (Nat.le_add_right _ 10) hinner) h2
            _ = _ := by ring
        set R := (d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20
        have hsucc : (b + 1) * R = R + b * R := by rw [Nat.succ_mul, Nat.add_comm]
        change _ + _ + 1 ≤ (b + 1) * R + 1
        rw [hsucc]
        exact Nat.add_le_add_right (Nat.add_le_add hT hrest) 1
    | tri =>
      obtain rfl : c = 0 := hc0 (by decide)
      have hs2 : s₂ = s₁ := hmode rfl
      subst s₂
      have hup : update (gridCfg x a (b + 1) c0 d0 0 0 [] acc) (.inr .b)
          (List.replicate b true) = gridCfg x a b c0 d0 0 0 [] acc := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q <;> simp [gridCfg]
      have r0 : Run (gridProg .tri s₁ s₁) 1
          ⟨some .outer, w, gridCfg x a (b + 1) c0 d0 0 0 [] acc⟩
          ⟨some .ic1, true, gridCfg x a b c0 d0 0 0 [] acc⟩ := by
        apply Run.single
        simp only [gridProg, TM2.stepAux, gridCfg, List.replicate_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true, hup]
      obtain ⟨w₁, S₁, r1, h1a, h1b, h1f⟩ := moveB_run (M := gridProg .tri s₁ s₁) (self :=
        GridLab.ic1)
        (next := .ic2) (a := Sum.inr .a) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
        (List.replicate a true) (List.replicate a true) [] true (gridCfg x a b c0 d0 0 0 [] acc)
        (by simp [gridCfg]) (by simp [IsBitBlock]) rfl
      obtain ⟨S₂, r2, h2a, h2b, h2c, h2f⟩ := splitB_run (M := gridProg .tri s₁ s₁) (self :=
        GridLab.ic2)
        (next := .bumpC) (a := Sum.inr .tmp) (b := .inr .a) (c := .inr .c) (d := some)
        (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
        (List.replicate a true) [] w₁ S₁ rfl (by simpa [gridCfg] using h1b)
      have hS₂ : S₂ = gridCfg x a b c0 d0 a 0 [] acc := by
        funext k; rcases k with k | q
        · rw [h2f (.inl k) (by simp) (by simp) (by simp), h1f (.inl k) (by simp) (by simp)];
          cases k <;> rfl
        · cases q with
          | tmp => exact h2a
          | a => rw [h2b, h1a]; simp [gridCfg]
          | c => rw [h2c, h1f (.inr .c) (by decide) (by decide)]; simp [gridCfg]
          | _ => rw [h2f _ (by decide) (by decide) (by decide), h1f _ (by decide) (by decide)]; rfl
      rw [hS₂] at r2
      have r2b := emitR_run (M := gridProg .tri s₁ s₁) (self := GridLab.bumpC) (next := .id1)
        (k := Sum.inr .c) (ys := List.replicate s₁ true) rfl false (gridCfg x a b c0 d0 a 0 [] acc)
      have hS2b : update (gridCfg x a b c0 d0 a 0 [] acc) (.inr .c)
          (List.replicate s₁ true ++ gridCfg x a b c0 d0 a 0 [] acc (.inr .c)) =
          gridCfg x a b c0 d0 (a + s₁) 0 [] acc := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp)]; cases k <;> rfl
        · cases q with
          | c => rw [update_self]; simp [gridCfg, List.replicate_append_replicate, Nat.add_comm]
          | _ => rw [update_of_ne (by decide)]; rfl
      rw [hS2b] at r2b
      obtain ⟨w₂, S₃, r3, h3a, h3b, h3f⟩ := moveB_run (M := gridProg .tri s₁ s₁) (self :=
        GridLab.id1)
        (next := .id2) (a := Sum.inr .b) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
        (List.replicate b true) (List.replicate b true) [] false (gridCfg x a b c0 d0 (a +
          s₁) 0 [] acc)
        (by simp [gridCfg]) (by simp [IsBitBlock]) rfl
      obtain ⟨S₄, r4, h4a, h4b, h4c, h4f⟩ := splitB_run (M := gridProg .tri s₁ s₁) (self :=
        GridLab.id2)
        (next := .inner) (a := Sum.inr .tmp) (b := .inr .b) (c := .inr .d) (d := some)
        (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
        (List.replicate b true) [] w₂ S₃ rfl (by simpa [gridCfg] using h3b)
      have hS₄ : S₄ = gridCfg x a b c0 d0 (a + s₁) b [] acc := by
        funext k; rcases k with k | q
        · rw [h4f (.inl k) (by simp) (by simp) (by simp), h3f (.inl k) (by simp) (by simp)];
          cases k <;> rfl
        · cases q with
          | tmp => exact h4a
          | b => rw [h4b, h3a]; simp [gridCfg]
          | d => rw [h4c, h3f (.inr .d) (by decide) (by decide)]; simp [gridCfg]
          | _ => rw [h4f _ (by decide) (by decide) (by decide), h3f _ (by decide) (by decide)]; rfl
      rw [hS₄] at r4
      obtain ⟨w₃, r5⟩ := grid_inner_run .tri s₁ s₁ x a b c0 d0 b (a + s₁) acc false
      simp only [reduceCtorEq, ↓reduceIte] at r5
      let row := (List.range b).map fun j => (a, (a + s₁) + s₁ * j)
      have r6 := grid_clrC_run .tri s₁ s₁ x ((bitEncode row).reverse ++ acc) a b c0 d0
        (a + s₁ + s₁ * b) w₃
      have r7 := grid_incA_run .tri s₁ s₁ x ((bitEncode row).reverse ++ acc) a b c0 d0 0 false
      have rbody : RunLe (gridProg .tri s₁ s₁) _ _ _ :=
        ((((((r0.trans r1).trans r2).trans r2b).trans (r3.trans r4)).le le_rfl).trans r5).trans
          ((r6.trans r7).le le_rfl)
      apply hMstep 0 row _ ⟨false, rbody⟩ (fun _ => rfl)
      · simp only [gridList, triList, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, row]
        congr 1
        · apply List.map_congr_left
          intro j _
          exact Prod.ext rfl (by rw [Nat.mul_add, Nat.mul_one]; omega)
        · apply List.flatMap_congr
          intro i _
          have hsub : b - i.succ = b - 1 - i := by omega
          rw [hsub]
          apply List.map_congr_left
          intro d _
          ext <;> (dsimp only; rw [Nat.succ_eq_add_one]; ring)
      · simp only [List.length_replicate, Nat.add_zero]
        have h1 : a + s₁ + s₁ * b = a + s₁ * (b + 1) := by ring
        have h2 : s₁ * (d0 + b) ≤ s₁ * (d0 + (b + 1)) := Nat.mul_le_mul_left _ (by omega)
        let Q := 720 * (2 * (a + s₁ * (b + 1)) + c0 + s₁ * (d0 + (b + 1))) + 720
        have hinner : b * (720 * (a + (a + s₁) + s₁ * b) + 705) + (a + s₁ + s₁ * b) + 10 ≤
            (d0 + (b + 1) + 1) * Q := by
          have hm1 : b * (720 * (a + (a + s₁) + s₁ * b) + 705) ≤ b * Q :=
            Nat.mul_le_mul_left _ (by dsimp [Q]; omega)
          have hm2 : a + s₁ + s₁ * b + 10 ≤ Q := by dsimp [Q]; omega
          have hm3 : (b + 1) * Q ≤ (d0 + (b + 1) + 1) * Q := Nat.mul_le_mul_right _ (by omega)
          have hadd : (b + 1) * Q = b * Q + Q := by ring
          linarith
        have hrest : b * ((d0 + b + 1) *
            (720 * (2 * (a + s₁ + s₁ * b) + c0 + s₁ * (d0 + b)) + 720) +
            2 * (a + s₁ + s₁ * b + c0 + d0 + b) + 20) ≤
            b * ((d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) := by
          apply Nat.mul_le_mul_left
          have hm : (d0 + b + 1) * (720 * (2 * (a + s₁ + s₁ * b) + c0 + s₁ * (d0 + b)) + 720) ≤
              (d0 + (b + 1) + 1) * Q := Nat.mul_le_mul (by omega) (by dsimp [Q]; linarith)
          linarith
        have hT : 1 + (a + 1) + (a + 1) + 1 + ((b + 1) + (b + 1)) +
            (b * (720 * (a + (a + s₁) + s₁ * b) + 705) + 1) + (a + s₁ + s₁ * b + 1 + 1) ≤
            (d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20 := by
          have h2 : 1 + (a + 1) + (a + 1) + 1 + ((b + 1) + (b + 1)) + 1 + 1 + 1 ≤
              2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20 := by omega
          calc _ = (b * (720 * (a + (a + s₁) + s₁ * b) + 705) + (a + s₁ + s₁ * b)) +
                  (1 + (a + 1) + (a + 1) + 1 + ((b + 1) + (b + 1)) + 1 + 1 + 1) := by ring
            _ ≤ (d0 + (b + 1) + 1) * Q + (2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20) :=
                  Nat.add_le_add (le_trans (Nat.le_add_right _ 10) hinner) h2
            _ = _ := by ring
        set R := (d0 + (b + 1) + 1) * Q + 2 * (a + s₁ * (b + 1) + c0 + d0 + (b + 1)) + 20
        have hsucc : (b + 1) * R = R + b * R := by rw [Nat.succ_mul, Nat.add_comm]
        change _ + _ + 1 ≤ (b + 1) * R + 1
        rw [hsucc]
        exact Nat.add_le_add_right (Nat.add_le_add hT hrest) 1

private def gridOut (mode : GridMode) (s₁ s₂ : ℕ) (x : List Bool) : List Bool :=
  match readUnaryLength x with
  | none => []
  | some (A, r₁) => match readUnaryLength r₁ with
    | none => []
    | some (B, r₂) => match readUnaryLength r₂ with
      | none => []
      | some (C, r₃) => match readUnaryLength r₃ with
        | none => []
        | some (D, _) => bitEncode (gridList mode s₁ s₂ A B C D C)

private theorem gridList_length_le (mode : GridMode) (s₁ s₂ A B C D : ℕ) :
    (gridList mode s₁ s₂ A B C D C).length ≤ B * (D + B + 1) ∧
    ∀ e ∈ gridList mode s₁ s₂ A B C D C, e.1 ≤ A + s₁ * B ∧ e.2 ≤ A + C + (s₁ + s₂) * (D + B) := by
  cases mode with
  | diag =>
    refine ⟨by simp [gridList, diagList]; nlinarith, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_diagList.1 he
    exact ⟨by have := Nat.mul_le_mul_left s₁ (show i ≤ B by omega); omega,
      by have := Nat.mul_le_mul (show s₂ ≤ s₁ + s₂ by omega) (show i ≤ D + B by omega); omega⟩
  | rect =>
    refine ⟨?_, fun e he => ?_⟩
    · simp only [gridList, rectList, List.length_flatMap, List.length_map, List.length_range,
        List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectList.1 he
      exact ⟨by have := Nat.mul_le_mul_left s₁ (show i ≤ B by omega); omega,
        by have := Nat.mul_le_mul (show s₂ ≤ s₁ + s₂ by omega) (show j ≤ D + B by omega); omega⟩
  | tri =>
    refine ⟨?_, fun e he => ?_⟩
    · simp only [gridList, triList, List.length_flatMap, List.length_map, List.length_range]
      have hsum : ((List.range B).map fun i => B - 1 - i).sum ≤ B * B := by
        have hle : ∀ x ∈ (List.range B).map fun i => B - 1 - i, x ≤ B := fun x hx => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; omega
        simpa [smul_eq_mul] using List.sum_le_length_nsmul _ B hle
      nlinarith
    · obtain ⟨i, j, hij, hj, rfl⟩ := mem_triList.1 he
      exact ⟨by have := Nat.mul_le_mul_left s₁ (show i ≤ B by omega); omega,
        by have := Nat.mul_le_mul (show s₁ ≤ s₁ + s₂ by omega) (show j ≤ D + B by omega); omega⟩

private theorem grid_read_one {mode : GridMode} {s₁ s₂ : ℕ} {rdL popL okL : GridLab}
    {dst : GridOwn}
    (hrd : gridProg mode s₁ s₂ rdL = moveB (.inr .inp) (.inr dst) dOne (fun _ => true) rdL popL)
    (hpop : gridProg mode s₁ s₂ popL =
      .pop (.inr .inp) (fun _ o => o.isSome)
        (.branch id (.goto fun _ => okL) (.goto fun _ => .fin)))
    (hdst : dst ≠ .inp) (hdstA : dst ≠ .acc) (x : List Bool)
    (S : ∀ k : GridK, List (GridΓ k)) (w : Bool)
    (hx : S (.inr .inp) = x) (hd : S (.inr dst) = []) :
    match readUnaryLength x with
    | none =>
        ∃ w' S', Run (gridProg mode s₁ s₂) (x.length + 2) ⟨some rdL, w, S⟩ ⟨some .fin, w', S'⟩ ∧
          S' (.inr .acc) = S (.inr .acc) ∧ S' (.inl .O) = S (.inl .O)
    | some (k, r) =>
        ∃ w' S', Run (gridProg mode s₁ s₂) (k + 2) ⟨some rdL, w, S⟩ ⟨some okL, w', S'⟩ ∧
          S' (.inr .inp) = r ∧ S' (.inr dst) = List.replicate k true ∧
          ∀ q, q ≠ .inr .inp → q ≠ .inr dst → S' q = S q := by
  cases hru : readUnaryLength x with
  | none =>
    have hxeq := eq_replicate_true_of_readUnaryLength_none hru
    obtain ⟨w₁, S₁, r₁, h1i, _, h1f⟩ := moveB_run hrd (by simpa using hdst.symm)
      (List.replicate x.length true) (List.replicate x.length true) [] w S
      (by rw [hx, List.append_nil]; exact hxeq) (isBitBlock_dOne _) rfl
    have hup : update S₁ (.inr .inp) [] = S₁ := by
      funext k; by_cases h : k = .inr .inp
      · subst h; rw [update_self, h1i]
      · rw [update_of_ne h]
    have r₂ : Run (gridProg mode s₁ s₂) 1 ⟨some popL, w₁, S₁⟩ ⟨some .fin, false, S₁⟩ := by
      apply Run.single; simp only [hpop, TM2.stepAux, h1i, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
    exact ⟨false, S₁, (r₁.trans r₂).of_eq (by simp),
      h1f (.inr .acc) (by decide) (by simpa using hdstA.symm), h1f (.inl .O) (by decide) (by simp)⟩
  | some p =>
    obtain ⟨k, r⟩ := p
    have hxeq := (readUnaryLength_eq_some_iff x k r).1 hru
    obtain ⟨w₁, S₁, r₁, h1i, h1d, h1f⟩ := moveB_run hrd (by simpa using hdst.symm)
      (List.replicate k true) (List.replicate k true) (false :: r) w S
      (by rw [hx]; exact hxeq) (isBitBlock_dOne _) rfl
    have r₂ : Run (gridProg mode s₁ s₂) 1 ⟨some popL, w₁, S₁⟩
        ⟨some okL, true, update S₁ (.inr .inp) r⟩ := by
      apply Run.single; simp only [hpop, TM2.stepAux, h1i, List.head?_cons,
        Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true]
    refine ⟨true, update S₁ (.inr .inp) r, (r₁.trans r₂).of_eq (by simp), by simp, ?_, ?_⟩
    · rw [update_of_ne (by simpa using hdst), h1d, hd]; simp
    · intro q hq1 hq2; rw [update_of_ne hq1, h1f q hq1 hq2]

private theorem isPolyTime_gridOut (mode : GridMode) (s₁ s₂ : ℕ)
    (hmode : mode = .tri → s₂ = s₁) : IsPolyTime (gridOut mode s₁ s₂) := by
  let comp : Host.Comp := {
    K := GridK, Γ := GridΓ, L := GridLab, prog := gridProg mode s₁ s₂,
    ks := Finset.univ.toList, ks_nodup := Finset.nodup_toList _, mem_ks := fun _ => by simp }
  let C := 2000 * (s₁ + s₂ + 2)
  apply Host.isPolyTime_reduction (c := comp) (cX := Sum.inr .inp) (cO := Sum.inl .O)
    (gX := id) (start := .rdA) (done := .done) (Equiv.refl Bool) (gridOut mode s₁ s₂)
    (Polynomial.C C * (Polynomial.X + 1) ^ 3) rfl
  intro x
  have hinit : update (β := fun k : GridK => List (GridΓ k)) (fun _ => []) (.inr .inp) (x.map id) =
      gridCfg x 0 0 0 0 0 0 [] [] := by
    funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q <;> simp [gridCfg]
  rw [hinit]
  have hfin : ∀ (S : ∀ k : GridK, List (GridΓ k)) (acc : List Bool) (w : Bool),
      S (.inr .acc) = acc → S (.inl .O) = [] →
      ∃ w' S', Run (gridProg mode s₁ s₂) (acc.length + 1) ⟨some .fin, w, S⟩ ⟨some .done, w', S'⟩ ∧
        S' (.inl .O) = acc.reverse := fun S acc w hacc hO => by
    obtain ⟨w', S', r, _, ho, _⟩ := moveB_run (M := gridProg mode s₁ s₂) (self := GridLab.fin)
      (next := .done) (a := Sum.inr .acc) (b := .inl .O) (d := some) (g := id) rfl (by decide)
      acc acc [] w S (by simpa using hacc) (by simp [IsBitBlock]) rfl
    exact ⟨w', S', r, by simpa [hO] using ho⟩
  have hC1 : x.length + 10 ≤ C * (x.length + 1) ^ 3 := by
    have hpow : x.length + 1 ≤ (x.length + 1) ^ 3 := Nat.le_self_pow (by decide) _
    have hCge : 4000 ≤ C := by dsimp [C]; omega
    have : 4000 * (x.length + 1) ≤ C * (x.length + 1) ^ 3 := Nat.mul_le_mul hCge hpow
    omega
  have stepA := grid_read_one (mode := mode) (s₁ := s₁) (s₂ := s₂) (rdL := .rdA) (popL := .popA)
    (okL := .rdB) (dst := .a) rfl rfl (by decide) (by decide) x (gridCfg x 0 0 0 0 0 0 [] []) false
    rfl rfl
  unfold gridOut
  cases hA : readUnaryLength x with
  | none =>
    rw [hA] at stepA; obtain ⟨w₁, S₁, r₁, hacc, hO⟩ := stepA
    obtain ⟨w₂, S₂, r₂, ho⟩ := hfin S₁ [] w₁ hacc hO
    refine ⟨w₂, S₂, ((r₁.trans r₂).le ?_), by simpa using ho⟩
    simp only [List.length_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
  | some pA =>
    rcases pA with ⟨A, r₁⟩; rw [hA] at stepA; obtain ⟨w₁, S₁, runA, h1i, h1a, h1f⟩ := stepA
    have hr1 : A + 1 + r₁.length = x.length := by
      have := congrArg List.length ((readUnaryLength_eq_some_iff x A r₁).1 hA); simp at this; omega
    have hS₁ : S₁ = gridCfg r₁ A 0 0 0 0 0 [] [] := by
      funext k; rcases k with k | q
      · rw [h1f (.inl k) (by simp) (by simp)]; cases k <;> rfl
      · cases q with
        | inp => exact h1i | a => exact h1a | _ => rw [h1f _ (by decide) (by decide)]; rfl
    rw [hS₁] at runA
    have stepB := grid_read_one (mode := mode) (s₁ := s₁) (s₂ := s₂) (rdL := .rdB) (popL := .popB)
      (okL := .rdC) (dst := .b) rfl rfl (by decide) (by decide) r₁ (gridCfg r₁ A 0 0 0 0 0 [] [])
      w₁ rfl rfl
    cases hB : readUnaryLength r₁ with
    | none =>
      rw [hB] at stepB; obtain ⟨w₂, S₂, runB, hacc, hO⟩ := stepB
      obtain ⟨w₃, S₃, r₃, ho⟩ := hfin S₂ [] w₂ hacc hO
      refine ⟨w₃, S₃, (((runA.trans runB).trans r₃).le ?_), by simpa [hB] using ho⟩
      simp only [List.length_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
    | some pB =>
      rcases pB with ⟨B, r₂⟩; rw [hB] at stepB; obtain ⟨w₂, S₂, runB, h2i, h2b, h2f⟩ := stepB
      have hr2 : B + 1 + r₂.length = r₁.length := by
        have := congrArg List.length ((readUnaryLength_eq_some_iff r₁ B r₂).1 hB); simp at this;
          omega
      have hS₂ : S₂ = gridCfg r₂ A B 0 0 0 0 [] [] := by
        funext k; rcases k with k | q
        · rw [h2f (.inl k) (by simp) (by simp)]; cases k <;> rfl
        · cases q with
          | inp => exact h2i | b => exact h2b | _ => rw [h2f _ (by decide) (by decide)]; rfl
      rw [hS₂] at runB
      have stepC := grid_read_one (mode := mode) (s₁ := s₁) (s₂ := s₂) (rdL := .rdC) (popL := .popC)
        (okL := .rdD) (dst := if mode = .diag then .c else .c0) rfl rfl
        (by cases mode <;> decide) (by cases mode <;> decide) r₂
        (gridCfg r₂ A B 0 0 0 0 [] []) w₂ rfl (by cases mode <;> rfl)
      cases hC : readUnaryLength r₂ with
      | none =>
        rw [hC] at stepC; obtain ⟨w₃, S₃, runC, hacc, hO⟩ := stepC
        obtain ⟨w₄, S₄, r₄, ho⟩ := hfin S₃ [] w₃ hacc hO
        refine ⟨w₄, S₄, ((((runA.trans runB).trans runC).trans r₄).le ?_),
          by simpa [hB, hC] using ho⟩
        simp only [List.length_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
      | some pC =>
        rcases pC with ⟨C₀, r₃⟩; rw [hC] at stepC; obtain ⟨w₃, S₃, runC, h3i, h3c, h3f⟩ := stepC
        have hr3 : C₀ + 1 + r₃.length = r₂.length := by
          have := congrArg List.length ((readUnaryLength_eq_some_iff r₂ C₀ r₃).1 hC);
            simp at this; omega
        let c0Val := if mode = .diag then 0 else C₀
        let cVal := if mode = .diag then C₀ else 0
        have hS₃ : S₃ = gridCfg r₃ A B c0Val 0 cVal 0 [] [] := by
          funext k; rcases k with k | q
          · rw [h3f (.inl k) (by simp) (by simp)]; cases k <;> rfl
          · cases q with
            | inp => exact h3i
            | c0 => cases mode <;> first | exact h3c | (rw [h3f _ (by decide) (by decide)]; rfl)
            | c => cases mode <;> first | exact h3c | (rw [h3f _ (by decide) (by decide)]; rfl)
            | _ => rw [h3f _ (by decide) (by cases mode <;> decide)]; rfl
        rw [hS₃] at runC
        have stepD := grid_read_one (mode := mode) (s₁ := s₁) (s₂ := s₂) (rdL := .rdD) (popL :=
          .popD)
          (okL := .outer) (dst := .d0) rfl rfl (by decide) (by decide) r₃
          (gridCfg r₃ A B c0Val 0 cVal 0 [] []) w₃ rfl rfl
        cases hD : readUnaryLength r₃ with
        | none =>
          rw [hD] at stepD; obtain ⟨w₄, S₄, runD, hacc, hO⟩ := stepD
          obtain ⟨w₅, S₅, r₅, ho⟩ := hfin S₄ [] w₄ hacc hO
          refine ⟨w₅, S₅, (((((runA.trans runB).trans runC).trans runD).trans r₅).le ?_),
            by simpa [hB, hC, hD] using ho⟩
          simp only [List.length_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
        | some pD =>
          rcases pD with ⟨D, r₄⟩; rw [hD] at stepD; obtain ⟨w₄, S₄, runD, h4i, h4d, h4f⟩ := stepD
          have hr4 : D + 1 + r₄.length = r₃.length := by
            have := congrArg List.length ((readUnaryLength_eq_some_iff r₃ D r₄).1 hD);
              simp at this; omega
          have hS₄ : S₄ = gridCfg r₄ A B c0Val D cVal 0 [] [] := by
            funext k; rcases k with k | q
            · rw [h4f (.inl k) (by simp) (by simp)]; cases k <;> rfl
            · cases q with
              | inp => exact h4i | d0 => exact h4d | _ => rw [h4f _ (by decide) (by decide)]; rfl
          rw [hS₄] at runD
          obtain ⟨w₅, a', c', runO⟩ := grid_outer_run mode s₁ s₂ r₄ hmode c0Val D B A cVal
            (by intro h; simp [cVal, h]) [] w₄
          have hgl : gridList mode s₁ s₂ A B c0Val D cVal = gridList mode s₁ s₂ A B C₀ D C₀ := by
            cases mode <;> simp [gridList, c0Val, cVal]
          rw [hgl, List.append_nil] at runO
          obtain ⟨w₆, S₆, runF, ho⟩ := hfin
            (gridCfg r₄ a' 0 c0Val D c' 0 [] (bitEncode (gridList mode s₁ s₂ A B C₀ D C₀)).reverse)
            (bitEncode (gridList mode s₁ s₂ A B C₀ D C₀)).reverse w₅ rfl rfl
          refine ⟨w₆, S₆, (((((runA.trans runB).trans (runC.trans runD)).le le_rfl).trans
            runO).trans (runF.le le_rfl)).mono ?_,
            by
              rw [show (⇑(Equiv.refl Bool).symm : Bool → Bool) = id from rfl, List.map_id]
              simpa [hB, hC, hD] using ho⟩
          have hsum : A + B + C₀ + D ≤ x.length := by omega
          have hc0le : c0Val ≤ C₀ := by dsimp [c0Val]; split_ifs <;> omega
          have hcle : cVal ≤ C₀ := by dsimp [cVal]; split_ifs <;> omega
          obtain ⟨hllen, hlval⟩ := gridList_length_le mode s₁ s₂ A B C₀ D
          have hblen := bitEncode_list_length_le (gridList mode s₁ s₂ A B C₀ D C₀)
            (A + C₀ + (s₁ + s₂) * (D + B)) (fun e he => by
              have := hlval e he
              have : s₁ * B ≤ (s₁ + s₂) * (D + B) := Nat.mul_le_mul (by omega) (by omega)
              omega)
          simp only [List.length_reverse, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          set N := x.length
          have hDB1 : D + B + 1 ≤ N + 1 := by omega
          have hs1B : s₁ * B ≤ s₁ * (N + 1) := Nat.mul_le_mul_left _ (by omega)
          have hs2DB : s₂ * (D + B) ≤ s₂ * (N + 1) := Nat.mul_le_mul_left _ (by omega)
          have hinner1 : 2 * (A + s₁ * B) + cVal + c0Val + s₂ * (D + B) ≤
              (2 * s₁ + s₂ + 2) * (N + 1) := by
            have heq : (2 * s₁ + s₂ + 2) * (N + 1) = 2 * (s₁ * (N + 1)) + s₂ * (N + 1) + 2 * (N +
              1) := by ring
            omega
          have hinner2 : 720 * (2 * (A + s₁ * B) + cVal + c0Val + s₂ * (D + B)) + 720 ≤
              (1440 * s₁ + 720 * s₂ + 2160) * (N + 1) := by
            have heq : (1440 * s₁ + 720 * s₂ + 2160) * (N + 1) =
                720 * ((2 * s₁ + s₂ + 2) * (N + 1)) + 720 * (N + 1) := by ring
            omega
          have houter1 : B * ((D + B + 1) *
              (720 * (2 * (A + s₁ * B) + cVal + c0Val + s₂ * (D + B)) + 720) +
              2 * (A + s₁ * B + c0Val + D + B) + 20) ≤
              (1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 3 := by
            have hlin : 2 * (A + s₁ * B + c0Val + D + B) + 20 ≤ (2 * s₁ + 24) * (N + 1) := by
              have heq : (2 * s₁ + 24) * (N + 1) = 2 * (s₁ * (N + 1)) + 24 * (N + 1) := by ring
              omega
            have hprod1 : (D + B + 1) *
                (720 * (2 * (A + s₁ * B) + cVal + c0Val + s₂ * (D + B)) + 720) ≤
                (1440 * s₁ + 720 * s₂ + 2160) * (N + 1) ^ 2 := by
              calc _ ≤ (N + 1) * ((1440 * s₁ + 720 * s₂ + 2160) * (N + 1)) :=
                    Nat.mul_le_mul hDB1 hinner2
                _ = (1440 * s₁ + 720 * s₂ + 2160) * (N + 1) ^ 2 := by ring
            have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) _
            have hlin2 : (2 * s₁ + 24) * (N + 1) ≤ (2 * s₁ + 24) * (N + 1) ^ 2 :=
              Nat.mul_le_mul_left _ hsq
            have hbr : (D + B + 1) *
                (720 * (2 * (A + s₁ * B) + cVal + c0Val + s₂ * (D + B)) + 720) +
                2 * (A + s₁ * B + c0Val + D + B) + 20 ≤
                (1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 2 := by
              have hcoef : (1440 * s₁ + 720 * s₂ + 2160) * (N + 1) ^ 2 +
                  (2 * s₁ + 24) * (N + 1) ^ 2 ≤ (1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 2 := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
              omega
            calc _ ≤ (N + 1) * ((1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 2) :=
                  Nat.mul_le_mul (by omega) hbr
              _ = (1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 3 := by ring
          have hblen2 : (bitEncode (gridList mode s₁ s₂ A B C₀ D C₀)).length ≤
              (6 * s₁ + 6 * s₂ + 20) * (N + 1) ^ 3 := by
            have h1 : (gridList mode s₁ s₂ A B C₀ D C₀).length ≤ (N + 1) ^ 2 := by
              calc _ ≤ B * (D + B + 1) := hllen
                _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) hDB1
                _ = (N + 1) ^ 2 := by ring
            have h2 : 6 * (A + C₀ + (s₁ + s₂) * (D + B)) + 11 ≤
                (6 * s₁ + 6 * s₂ + 20) * (N + 1) := by
              have h12 : (s₁ + s₂) * (D + B) ≤ (s₁ + s₂) * (N + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have heq : (6 * s₁ + 6 * s₂ + 20) * (N + 1) =
                  6 * ((s₁ + s₂) * (N + 1)) + 20 * (N + 1) := by ring
              omega
            calc _ ≤ (gridList mode s₁ s₂ A B C₀ D C₀).length *
                  (6 * (A + C₀ + (s₁ + s₂) * (D + B)) + 11) := hblen
              _ ≤ (N + 1) ^ 2 * ((6 * s₁ + 6 * s₂ + 20) * (N + 1)) := Nat.mul_le_mul h1 h2
              _ = (6 * s₁ + 6 * s₂ + 20) * (N + 1) ^ 3 := by ring
          have hN3 : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) _
          have h100 : 100 * (N + 1) ≤ 100 * (N + 1) ^ 3 := Nat.mul_le_mul_left _ hN3
          have htotC : (1500 * s₁ + 800 * s₂ + 2300) * (N + 1) ^ 3 +
              (6 * s₁ + 6 * s₂ + 20) * (N + 1) ^ 3 + 100 * (N + 1) ^ 3 ≤ C * (N + 1) ^ 3 := by
            rw [← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by dsimp [C]; omega)
          omega

/-! #### Machine 2: `StepPairTM` for per-edge incidence lists -/

private inductive StepOwn | inp | base | c | u | tmp | acc
  deriving DecidableEq

private instance : Fintype StepOwn where
  elems := ⟨↑[StepOwn.inp, .base, .c, .u, .tmp, .acc], by decide⟩
  complete x := by cases x <;> decide

private abbrev StepK := EmitSS.K ⊕ StepOwn

@[reducible] private def StepΓ : StepK → Type
  | .inl k => EmitSS.Γ k
  | .inr _ => Bool

private instance instFintypeStepΓ : ∀ k : StepK, Fintype (StepΓ k)
  | .inl k => by cases k <;> infer_instance
  | .inr _ => inferInstanceAs (Fintype Bool)

private inductive StepLab
  | rdB | popB | rdC | popC | top | rdU | popU | addB1 | addB2
  | cpC1 | cpC2 | unC (l : UnaryNat.Lab)
  | cpU | unU (l : UnaryNat.Lab)
  | fr | incC | fin | done
  deriving DecidableEq

private def stepLabEquiv : StepLab ≃ Fin 16 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab where
  toFun
    | .rdB => .inl 0 | .popB => .inl 1 | .rdC => .inl 2 | .popC => .inl 3
    | .top => .inl 4 | .rdU => .inl 5 | .popU => .inl 6 | .addB1 => .inl 7
    | .addB2 => .inl 8 | .cpC1 => .inl 9 | .cpC2 => .inl 10 | .cpU => .inl 11
    | .fr => .inl 12 | .incC => .inl 13 | .fin => .inl 14 | .done => .inl 15
    | .unC l => .inr (.inl l) | .unU l => .inr (.inr l)
  invFun
    | .inl ⟨0, _⟩ => .rdB | .inl ⟨1, _⟩ => .popB | .inl ⟨2, _⟩ => .rdC | .inl ⟨3, _⟩ => .popC
    | .inl ⟨4, _⟩ => .top | .inl ⟨5, _⟩ => .rdU | .inl ⟨6, _⟩ => .popU | .inl ⟨7, _⟩ => .addB1
    | .inl ⟨8, _⟩ => .addB2 | .inl ⟨9, _⟩ => .cpC1 | .inl ⟨10, _⟩ => .cpC2 | .inl ⟨11, _⟩ => .cpU
    | .inl ⟨12, _⟩ => .fr | .inl ⟨13, _⟩ => .incC | .inl ⟨14, _⟩ => .fin | .inl ⟨15, _⟩ => .done
    | .inl ⟨_, _⟩ => .done
    | .inr (.inl l) => .unC l | .inr (.inr l) => .unU l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | l | l
    · interval_cases k <;> rfl
    · rfl
    · rfl

private instance : Fintype StepLab := Fintype.ofEquiv _ stepLabEquiv.symm

private def stepEmb : SEmb EmitSS.Γ StepΓ where
  e := Sum.inl
  inj _ _ h := Sum.inl.inj h
  ι _ := Equiv.refl _

private def stepUnCLabel (l : UnaryNat.Lab) : StepLab := if l = .done then .cpU else .unC l
private def stepUnULabel (l : UnaryNat.Lab) : StepLab := if l = .done then .fr else .unU l

private def stepProg : StepLab → TM2.Stmt StepΓ StepLab Bool
  | .rdB => moveB (.inr .inp) (.inr .base) dOne (fun _ => true) .rdB .popB
  | .popB => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdC) (.goto fun _ => .fin)
  | .rdC => moveB (.inr .inp) (.inr .c) dOne (fun _ => true) .rdC .popC
  | .popC => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .top) (.goto fun _ => .fin)
  | .top => .peek (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdU) (.goto fun _ => .fin)
  | .rdU => moveB (.inr .inp) (.inr .u) dOne (fun _ => true) .rdU .popU
  | .popU => .pop (.inr .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .addB1) (.goto fun _ => .fin)
  | .addB1 => moveB (.inr .base) (.inr .tmp) some id .addB1 .addB2
  | .addB2 => splitB (.inr .tmp) (.inr .base) (.inr .u) some id id .addB2 .cpC1
  | .cpC1 => moveB (.inr .c) (.inr .tmp) some id .cpC1 .cpC2
  | .cpC2 => splitB (.inr .tmp) (.inr .c) (.inl .A) some id (fun _ => EmitSS.U)
      .cpC2 (.unC (.emit .hv))
  | .unC l => mapS stepEmb stepUnCLabel (UnaryNat.prog false l)
  | .cpU => moveB (.inr .u) (.inl .A) some (fun _ => EmitSS.U) .cpU (.unU (.emit .hv))
  | .unU l => mapS stepEmb stepUnULabel (UnaryNat.prog true l)
  | .fr => emitFrame (.inl .O) (.inr .acc) some id .fr .incC
  | .incC => emitR (.inr .c) (List.replicate 12 true) .top
  | .fin => moveB (.inr .acc) (.inl .O) some id .fin .done
  | .done => .halt

private def stepCfg (x : List Bool) (base c u : ℕ) (o acc : List Bool) :
    ∀ k : StepK, List (StepΓ k)
  | .inl .O => o | .inl _ => []
  | .inr .inp => x | .inr .base => List.replicate base true
  | .inr .c => List.replicate c true | .inr .u => List.replicate u true
  | .inr .tmp => [] | .inr .acc => acc

private theorem stepCfg_ss (x o acc : List Bool) (base c u : ℕ) (k : EmitSS.K)
    (hk : k ≠ .O) : stepCfg x base c u o acc (.inl k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private theorem step_embeds_unC :
    Embeds stepEmb stepUnCLabel (UnaryNat.prog false) stepProg := fun l => by
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [stepUnCLabel, h, stepProg])

private theorem step_embeds_unU :
    Embeds stepEmb stepUnULabel (UnaryNat.prog true) stepProg := fun l => by
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · exact Or.inl (by simp [stepUnULabel, h, stepProg])

private theorem step_emit_run (x acc : List Bool) (base c v : ℕ) (w : Bool) :
    ∃ w', RunLe stepProg (720 * (base + v + c) + 720)
      ⟨some .addB1, w, stepCfg x base c v [] acc⟩
      ⟨some .top, w', stepCfg x base (c + 12) 0 []
        ((delimit (bitEncode (base + v, c))).reverse ++ acc)⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := stepProg) (self := StepLab.addB1)
    (next := .addB2) (a := Sum.inr .base) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
    (List.replicate base true) (List.replicate base true) [] w (stepCfg x base c v [] acc)
    (by simp [stepCfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := stepProg) (self := StepLab.addB2)
    (next := .cpC1) (a := Sum.inr .tmp) (b := .inr .base) (c := .inr .u) (d := some)
    (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
    (List.replicate base true) [] w₁ S₁ rfl (by simpa [stepCfg] using h1b)
  have hS₂ : S₂ = stepCfg x base c (base + v) [] acc := by
    funext k; rcases k with k | q
    · rw [h2f (.inl k) (by simp) (by simp) (by simp), h1f (.inl k) (by simp) (by simp)];
      cases k <;> rfl
    · cases q with
      | tmp => exact h2a
      | base => rw [h2b, h1a]; simp [stepCfg]
      | u =>
        rw [h2c, h1f (.inr .u) (by decide) (by decide)]
        simp [stepCfg, List.replicate_append_replicate]
      | _ => rw [h2f _ (by decide) (by decide) (by decide), h1f _ (by decide) (by decide)]; rfl
  rw [hS₂] at r₂
  obtain ⟨w₂, S₃, r₃, h3a, h3b, h3f⟩ := moveB_run (M := stepProg) (self := StepLab.cpC1)
    (next := .cpC2) (a := Sum.inr .c) (b := .inr .tmp) (d := some) (g := id) rfl (by decide)
    (List.replicate c true) (List.replicate c true) [] false (stepCfg x base c (base + v) [] acc)
    (by simp [stepCfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₄, r₄, h4a, h4b, h4c, h4f⟩ := splitB_run (M := stepProg) (self := StepLab.cpC2)
    (next := .unC (.emit .hv)) (a := Sum.inr .tmp) (b := .inr .c) (c := .inl .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
    (List.replicate c true) [] w₂ S₃ rfl (by simpa [stepCfg] using h3b)
  let Si₁ : ∀ k, List (EmitSS.Γ k) := fun k => S₄ (.inl k)
  have hA₁ : Si₁ .A = cnt EmitSS.U c := by
    simp [Si₁, h4c, h3f (.inl .A) (by decide) (by decide), stepCfg, cnt]
  have hss₁ : ∀ k : EmitSS.K, k ≠ .A → Si₁ k = [] := fun k hk => by
    have := h4f (.inl k) (by simp) (by simp) (by simpa using hk)
    rw [h3f (.inl k) (by simp) (by simp)] at this
    cases k <;> simpa [Si₁, stepCfg] using this
  obtain ⟨w₃, U₁, r₅, hUO₁, hUA₁, hUH₁, hUT₁, hUX₁, hUf₁⟩ :=
    UnaryNat.run_raw c [] false Si₁ hA₁ (hss₁ .H (by decide)) (hss₁ .T (by decide))
      (hss₁ .O (by decide)) (hss₁ .X (by decide))
  obtain ⟨S₅, r₅', h5a, h5f⟩ := runLe_embed stepUnCLabel step_embeds_unC r₅
    (fun k => by change S₄ (.inl k) = (Si₁ k).map id; simp [Si₁])
  have hS₅ : S₅ = stepCfg x base c (base + v) (Computability.encodeNat c) acc := by
    funext k; rcases k with k | q
    · have hk : S₅ (.inl k) = U₁ k := by
        have := h5a k; change S₅ (.inl k) = (U₁ k).map id at this; simpa using this
      rw [hk]
      cases k with
      | O => simpa [stepCfg] using hUO₁
      | A => simpa [stepCfg] using hUA₁
      | H => simpa [stepCfg] using hUH₁
      | T => simpa [stepCfg] using hUT₁
      | X => simpa [stepCfg] using hUX₁
      | _ =>
        rw [hUf₁ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hss₁ _ (by decide)]; rfl
    · rw [h5f (.inr q) (fun _ => by simp [stepEmb])]
      cases q with
      | tmp => exact h4a
      | c => rw [h4b, h3a]; simp [stepCfg]
      | _ => rw [h4f _ (by decide) (by decide) (by decide), h3f _ (by decide) (by decide)]; rfl
  rw [show stepUnCLabel (.emit .hv) = .unC (.emit .hv) from rfl,
    show stepUnCLabel .done = .cpU from rfl, hS₅] at r₅'
  obtain ⟨w₄, S₆, r₆, h6a, h6b, h6f⟩ := moveB_run (M := stepProg) (self := StepLab.cpU)
    (next := .unU (.emit .hv)) (a := Sum.inr .u) (b := .inl .A) (d := some)
    (g := fun _ => EmitSS.U) rfl (by decide) (List.replicate (base + v) true)
    (List.replicate (base + v) true) [] w₃
    (stepCfg x base c (base + v) (Computability.encodeNat c) acc) (by simp [stepCfg]) (by simp
      [IsBitBlock]) rfl
  let Si₂ : ∀ k, List (EmitSS.Γ k) := fun k => S₆ (.inl k)
  have hA₂ : Si₂ .A = cnt EmitSS.U (base + v) := by simp [Si₂, h6b, stepCfg, cnt]
  have hss₂ : ∀ k : EmitSS.K, k ≠ .A → k ≠ .O → Si₂ k = [] := fun k hk1 hk2 => by
    rw [show Si₂ k = S₆ (.inl k) from rfl, h6f (.inl k) (by simp) (by simpa using hk1)]
    exact stepCfg_ss x (Computability.encodeNat c) acc base c (base + v) k hk2
  have hO₂ : Si₂ .O = Computability.encodeNat c := by
    simpa [Si₂, stepCfg] using h6f (.inl .O) (by decide) (by decide)
  obtain ⟨U₂, r₇, hUO₂, hUA₂, hUH₂, hUT₂, hUf₂⟩ :=
    UnaryNat.run_framed (base + v) (Computability.encodeNat c) w₄ Si₂ hA₂
      (hss₂ .H (by decide) (by decide)) (hss₂ .T (by decide) (by decide)) hO₂
  obtain ⟨S₇, r₇', h7a, h7f⟩ := runLe_embed stepUnULabel step_embeds_unU r₇
    (fun k => by change S₆ (.inl k) = (Si₂ k).map id; simp [Si₂])
  have hS₇ : S₇ = stepCfg x base c 0 (bitEncode (base + v, c)) acc := by
    funext k; rcases k with k | q
    · have hk : S₇ (.inl k) = U₂ k := by
        have := h7a k; change S₇ (.inl k) = (U₂ k).map id at this; simpa using this
      rw [hk]
      cases k with
      | O => simpa [stepCfg, bitEncode_pair_eq] using hUO₂
      | A => simpa [stepCfg] using hUA₂
      | H => simpa [stepCfg] using hUH₂
      | T => simpa [stepCfg] using hUT₂
      | _ =>
        rw [hUf₂ _ (by decide) (by decide) (by decide) (by decide),
          hss₂ _ (by decide) (by decide)]; rfl
    · rw [h7f (.inr q) (fun _ => by simp [stepEmb])]
      cases q with
      | u => exact h6a
      | _ => rw [h6f _ (by decide) (by decide)]; rfl
  rw [show stepUnULabel (.emit .hv) = .unU (.emit .hv) from rfl,
    show stepUnULabel .done = .fr from rfl, hS₇] at r₇'
  obtain ⟨S₈, r₈, h8a, h8b, h8f⟩ := emitFrame_run (M := stepProg) (self := StepLab.fr)
    (next := .incC) (a := Sum.inl .O) (b := .inr .acc) (d := some) (g := id) rfl (by decide)
    id (fun _ => rfl) (bitEncode (base + v, c)) [] false
    (stepCfg x base c 0 (bitEncode (base + v, c)) acc) rfl (by simp [stepCfg])
  have hS₈ : S₈ = stepCfg x base c 0 [] ((delimit (bitEncode (base + v, c))).reverse ++ acc) := by
    funext k; rcases k with k | q
    · cases k with
      | O => exact h8a
      | _ => rw [h8f _ (by decide) (by decide)]; rfl
    · cases q with
      | acc => simpa [stepCfg] using h8b
      | _ => rw [h8f _ (by decide) (by decide)]; rfl
  rw [hS₈] at r₈
  have r₉ := emitR_run (M := stepProg) (self := StepLab.incC) (next := .top)
    (k := Sum.inr .c) (ys := List.replicate 12 true) rfl false
    (stepCfg x base c 0 [] ((delimit (bitEncode (base + v, c))).reverse ++ acc))
  have hS₉ : update (stepCfg x base c 0 [] ((delimit (bitEncode (base + v, c))).reverse ++ acc))
      (.inr .c) (List.replicate 12 true ++
        stepCfg x base c 0 [] ((delimit (bitEncode (base + v, c))).reverse ++ acc) (.inr .c)) =
      stepCfg x base (c + 12) 0 [] ((delimit (bitEncode (base + v, c))).reverse ++ acc) := by
    funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q with
      | c => rw [update_self]; simp only [stepCfg, List.replicate_append_replicate]; congr 1; omega
      | _ => rw [update_of_ne (by decide)]; rfl
  rw [hS₉] at r₉
  have hlen : (bitEncode (base + v, c)).length ≤ 2 * (base + v) + c + 5 := by
    have := pairBits_length_le (base + v) c
    have hdel : (delimit (bitEncode (base + v, c))).length =
        2 * (bitEncode (base + v, c)).length + 1 := by
      induction bitEncode (base + v, c) with
      | nil => rfl
      | cons _ l ih => simp [delimit, ih]; omega
    omega
  refine ⟨false, ((((((((r₁.trans r₂).trans (r₃.trans r₄)).le le_rfl).trans r₅').trans
    (r₆.le le_rfl)).trans r₇').trans ((r₈.trans r₉).le le_rfl)).mono ?_)⟩
  simp only [List.length_replicate]
  have : (delimit (bitEncode (base + v, c))).length = 2 * (bitEncode (base + v, c)).length + 1 := by
    induction bitEncode (base + v, c) with
    | nil => rfl
    | cons _ l ih => simp [delimit, ih]; omega
  omega

private def stepLoopOut (base c : ℕ) (x : List Bool) : List (ℕ × ℕ) :=
  match h : readUnaryLength x with
  | none => []
  | some (v, r) =>
    have : r.length < x.length := length_lt_of_readUnaryLength h
    (base + v, c) :: stepLoopOut base (c + 12) r
termination_by x.length

private theorem stepLoopOut_eq_nil {base c : ℕ} {x : List Bool}
    (h : readUnaryLength x = none) : stepLoopOut base c x = [] := by
  unfold stepLoopOut; split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

private theorem stepLoopOut_eq_cons {base c v : ℕ} {x r : List Bool}
    (h : readUnaryLength x = some (v, r)) :
    stepLoopOut base c x = (base + v, c) :: stepLoopOut base (c + 12) r := by
  conv_lhs => unfold stepLoopOut
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i v' r' h'; rw [h] at h'; cases h'; rfl

private theorem stepLoopOut_bounds (base c : ℕ) (x : List Bool) :
    (stepLoopOut base c x).length ≤ x.length ∧
    ∀ e ∈ stepLoopOut base c x, e.1 ≤ base + x.length ∧ e.2 ≤ c + 12 * x.length := by
  induction hx : x.length using Nat.strong_induction_on generalizing x c with
  | ind k ih =>
    cases hru : readUnaryLength x with
    | none => simp [stepLoopOut_eq_nil hru]
    | some p =>
      obtain ⟨v, r⟩ := p
      rw [stepLoopOut_eq_cons hru]
      have hlen : v + 1 + r.length = x.length := by
        have := congrArg List.length ((readUnaryLength_eq_some_iff x v r).1 hru); simp at this;
          omega
      obtain ⟨hl, hb⟩ := ih r.length (by omega) (c + 12) r rfl
      refine ⟨by simp; omega, fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · dsimp only; omega
      · have := hb e he; omega

private theorem step_loop_run (base : ℕ) (x : List Bool) :
    ∀ (c : ℕ) (acc : List Bool) (w : Bool),
    ∃ w' S', RunLe stepProg (x.length * (720 * (base + x.length + c + 12 * x.length) + 730) + 5)
      ⟨some .top, w, stepCfg x base c 0 [] acc⟩ ⟨some .fin, w', S'⟩ ∧
      S' (.inr .acc) = (bitEncode (stepLoopOut base c x)).reverse ++ acc ∧
      S' (.inl .O) = [] := by
  induction hx : x.length using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    intro c acc w
    cases x with
    | nil =>
      have r0 : Run stepProg 1 ⟨some .top, w, stepCfg [] base c 0 [] acc⟩
          ⟨some .fin, false, stepCfg [] base c 0 [] acc⟩ := by
        apply Run.single
        simp [stepProg, TM2.stepAux, stepCfg]
      refine ⟨false, _, r0.le (by omega), ?_, rfl⟩
      rw [stepLoopOut_eq_nil rfl]; simp [bitEncode_eq_flatMap, stepCfg]
    | cons b xs =>
      have r0 : Run stepProg 1 ⟨some .top, w, stepCfg (b :: xs) base c 0 [] acc⟩
          ⟨some .rdU, true, stepCfg (b :: xs) base c 0 [] acc⟩ := by
        apply Run.single
        simp only [stepProg, TM2.stepAux, stepCfg, List.head?_cons, Option.isSome_some,
          id_eq, Bool.cond_true]
      cases hru : readUnaryLength (b :: xs) with
      | none =>
        have hxeq := eq_replicate_true_of_readUnaryLength_none hru
        obtain ⟨w₁, S₁, r₁, h1i, _, h1f⟩ := moveB_run (M := stepProg) (self := StepLab.rdU)
          (next := .popU) (a := Sum.inr .inp) (b := .inr .u) (d := dOne) (g := fun _ => true)
          rfl (by decide) (List.replicate (b :: xs).length true)
          (List.replicate (b :: xs).length true) [] true (stepCfg (b :: xs) base c 0 [] acc)
          (by simp only [stepCfg, List.append_nil]; exact hxeq) (isBitBlock_dOne _) rfl
        have hup : update S₁ (.inr .inp) [] = S₁ := by
          funext k; by_cases h : k = .inr .inp
          · subst h; rw [update_self, h1i]
          · rw [update_of_ne h]
        have r₂ : Run stepProg 1 ⟨some .popU, w₁, S₁⟩ ⟨some .fin, false, S₁⟩ := by
          apply Run.single; simp only [stepProg, TM2.stepAux, h1i, List.head?_nil,
            Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
        refine ⟨false, S₁, ((r0.trans (r₁.trans r₂)).le ?_), ?_,
          h1f (.inl .O) (by decide) (by decide)⟩
        · subst hx
          simp only [List.length_replicate, List.length_cons]
          have hm : 720 * (base + (xs.length + 1) + c + 12 * (xs.length + 1)) + 730 ≤
              (xs.length + 1) * (720 * (base + (xs.length + 1) + c + 12 * (xs.length + 1)) +
                730) := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (show 1 ≤ xs.length + 1 by omega)
          have hbase : 1 + ((xs.length + 1 + 1) + 1) ≤
              720 * (base + (xs.length + 1) + c + 12 * (xs.length + 1)) + 730 + 5 := by
            clear * -; omega
          exact le_trans hbase (Nat.add_le_add_right hm 5)
        · rw [h1f (.inr .acc) (by decide) (by decide)]
          rw [stepLoopOut_eq_nil hru]; simp [bitEncode_eq_flatMap, stepCfg]
      | some p =>
        obtain ⟨v, r⟩ := p
        have hxeq := (readUnaryLength_eq_some_iff (b :: xs) v r).1 hru
        have hlen : v + 1 + r.length = (b :: xs).length := by
          have := congrArg List.length hxeq; simp only [List.length_cons, List.length_append,
            List.length_replicate] at this ⊢; omega
        obtain ⟨w₁, S₁, r₁, h1i, h1u, h1f⟩ := moveB_run (M := stepProg) (self := StepLab.rdU)
          (next := .popU) (a := Sum.inr .inp) (b := .inr .u) (d := dOne) (g := fun _ => true)
          rfl (by decide) (List.replicate v true) (List.replicate v true) (false :: r) true
          (stepCfg (b :: xs) base c 0 [] acc) (by simpa [stepCfg] using hxeq)
          (isBitBlock_dOne _) rfl
        have r₂ : Run stepProg 1 ⟨some .popU, w₁, S₁⟩
            ⟨some .addB1, true, update S₁ (.inr .inp) r⟩ := by
          apply Run.single; simp only [stepProg, TM2.stepAux, h1i, List.head?_cons,
            Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true]
        have hS₂ : update S₁ (.inr .inp) r = stepCfg r base c v [] acc := by
          funext k; rcases k with k | q
          · rw [update_of_ne (by simp), h1f (.inl k) (by simp) (by simp)]; cases k <;> rfl
          · cases q with
            | inp => simp [stepCfg]
            | u => rw [update_of_ne (by decide), h1u]; simp [stepCfg]
            | _ => rw [update_of_ne (by decide), h1f _ (by decide) (by decide)]; rfl
        rw [hS₂] at r₂
        obtain ⟨w₂, r₃⟩ := step_emit_run r acc base c v true
        obtain ⟨w₃, S', r₄, hacc, hO⟩ := ih r.length (by omega) r rfl (c + 12)
          ((delimit (bitEncode (base + v, c))).reverse ++ acc) w₂
        refine ⟨w₃, S', ((((r0.trans (r₁.trans r₂)).le le_rfl).trans r₃).trans r₄).mono ?_, ?_, hO⟩
        · subst hx
          simp only [List.length_replicate, List.length_cons] at hlen ⊢
          let Q := 720 * (base + (xs.length + 1) + c + 12 * (xs.length + 1)) + 730
          have hm1 : r.length * (720 * (base + r.length + (c + 12) + 12 * r.length) + 730) ≤
              r.length * Q := Nat.mul_le_mul_left _ (by dsimp [Q]; omega)
          have hm2 : Q + r.length * Q ≤ (xs.length + 1) * Q := by
            have hadd : (1 + r.length) * Q = Q + r.length * Q := by ring
            rw [← hadd]; exact Nat.mul_le_mul_right _ (by omega)
          have hstep : 1 + ((v + 1) + 1) + (720 * (base + v + c) + 720) ≤ Q := by dsimp [Q]; omega
          have heq : 1 + ((v + 1) + 1) + (720 * (base + v + c) + 720) +
                (r.length * (720 * (base + r.length + (c + 12) + 12 * r.length) + 730) + 5) =
              (1 + ((v + 1) + 1) + (720 * (base + v + c) + 720)) +
                r.length * (720 * (base + r.length + (c + 12) + 12 * r.length) + 730) + 5 := by
            clear * -; ring
          exact le_trans (le_of_eq heq) (le_trans (Nat.add_le_add_right (Nat.add_le_add hstep hm1)
            5)
            (Nat.add_le_add_right hm2 5))
        · rw [hacc]
          rw [stepLoopOut_eq_cons hru, bitEncode_cons, List.reverse_append, List.append_assoc]

private def stepOut (x : List Bool) : List Bool :=
  match readUnaryLength x with
  | none => []
  | some (base, r₁) => match readUnaryLength r₁ with
    | none => []
    | some (c0, r₂) => bitEncode (stepLoopOut base c0 r₂)

private theorem isPolyTime_stepOut : IsPolyTime stepOut := by
  let comp : Host.Comp := {
    K := StepK, Γ := StepΓ, L := StepLab, prog := stepProg,
    ks := Finset.univ.toList, ks_nodup := Finset.nodup_toList _, mem_ks := fun _ => by simp }
  apply Host.isPolyTime_reduction (c := comp) (cX := Sum.inr .inp) (cO := Sum.inl .O)
    (gX := id) (start := .rdB) (done := .done) (Equiv.refl Bool) stepOut
    (Polynomial.C 20000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hinit : update (β := fun k : StepK => List (StepΓ k)) (fun _ => []) (.inr .inp) (x.map id) =
      stepCfg x 0 0 0 [] [] := by
    funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q <;> simp [stepCfg]
  rw [hinit]
  have hfin : ∀ (S : ∀ k : StepK, List (StepΓ k)) (acc : List Bool) (w : Bool),
      S (.inr .acc) = acc → S (.inl .O) = [] →
      ∃ w' S', Run stepProg (acc.length + 1) ⟨some .fin, w, S⟩ ⟨some .done, w', S'⟩ ∧
        S' (.inl .O) = acc.reverse := fun S acc w hacc hO => by
    obtain ⟨w', S', r, _, ho, _⟩ := moveB_run (M := stepProg) (self := StepLab.fin)
      (next := .done) (a := Sum.inr .acc) (b := .inl .O) (d := some) (g := id) rfl (by decide)
      acc acc [] w S (by simpa using hacc) (by simp [IsBitBlock]) rfl
    exact ⟨w', S', r, by simpa [hO] using ho⟩
  unfold stepOut
  cases hB : readUnaryLength x with
  | none =>
    have hxeq := eq_replicate_true_of_readUnaryLength_none hB
    obtain ⟨w₁, S₁, r₁, h1i, _, h1f⟩ := moveB_run (M := stepProg) (self := StepLab.rdB)
      (next := .popB) (a := Sum.inr .inp) (b := .inr .base) (d := dOne) (g := fun _ => true)
      rfl (by decide) (List.replicate x.length true) (List.replicate x.length true) [] false
      (stepCfg x 0 0 0 [] [])
      (by simp only [stepCfg, List.append_nil]; exact hxeq) (isBitBlock_dOne _) rfl
    have hup : update S₁ (.inr .inp) [] = S₁ := by
      funext k; by_cases h : k = .inr .inp
      · subst h; rw [update_self, h1i]
      · rw [update_of_ne h]
    have r₂ : Run stepProg 1 ⟨some .popB, w₁, S₁⟩ ⟨some .fin, false, S₁⟩ := by
      apply Run.single; simp only [stepProg, TM2.stepAux, h1i, List.head?_nil,
        Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
    obtain ⟨w₃, S₃, r₃, ho⟩ := hfin S₁ [] false (h1f (.inr .acc) (by decide) (by decide))
      (h1f (.inl .O) (by decide) (by decide))
    refine ⟨w₃, S₃, ((r₁.trans (r₂.trans r₃)).le ?_), by simpa using ho⟩
    simp only [List.length_replicate, List.length_nil, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  | some pB =>
    rcases pB with ⟨base, r₁⟩
    have hxeq := (readUnaryLength_eq_some_iff x base r₁).1 hB
    have hr1 : base + 1 + r₁.length = x.length := by
      have := congrArg List.length hxeq; simp at this; omega
    obtain ⟨w₁, S₁, runB1, h1i, h1b, h1f⟩ := moveB_run (M := stepProg) (self := StepLab.rdB)
      (next := .popB) (a := Sum.inr .inp) (b := .inr .base) (d := dOne) (g := fun _ => true)
      rfl (by decide) (List.replicate base true) (List.replicate base true) (false :: r₁) false
      (stepCfg x 0 0 0 [] []) (by simpa [stepCfg] using hxeq) (isBitBlock_dOne _) rfl
    have runB2 : Run stepProg 1 ⟨some .popB, w₁, S₁⟩
        ⟨some .rdC, true, update S₁ (.inr .inp) r₁⟩ := by
      apply Run.single; simp only [stepProg, TM2.stepAux, h1i, List.head?_cons,
        Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true]
    have hS₁ : update S₁ (.inr .inp) r₁ = stepCfg r₁ base 0 0 [] [] := by
      funext k; rcases k with k | q
      · rw [update_of_ne (by simp), h1f (.inl k) (by simp) (by simp)]; cases k <;> rfl
      · cases q with
        | inp => simp [stepCfg]
        | base => rw [update_of_ne (by decide), h1b]; simp [stepCfg]
        | _ => rw [update_of_ne (by decide), h1f _ (by decide) (by decide)]; rfl
    rw [hS₁] at runB2
    cases hC : readUnaryLength r₁ with
    | none =>
      have hr1eq := eq_replicate_true_of_readUnaryLength_none hC
      obtain ⟨w₂, S₂, r₂, h2i, _, h2f⟩ := moveB_run (M := stepProg) (self := StepLab.rdC)
        (next := .popC) (a := Sum.inr .inp) (b := .inr .c) (d := dOne) (g := fun _ => true)
        rfl (by decide) (List.replicate r₁.length true) (List.replicate r₁.length true) [] true
        (stepCfg r₁ base 0 0 [] [])
        (by simp only [stepCfg, List.append_nil]; exact hr1eq) (isBitBlock_dOne _) rfl
      have hup : update S₂ (.inr .inp) [] = S₂ := by
        funext k; by_cases h : k = .inr .inp
        · subst h; rw [update_self, h2i]
        · rw [update_of_ne h]
      have r₃ : Run stepProg 1 ⟨some .popC, w₂, S₂⟩ ⟨some .fin, false, S₂⟩ := by
        apply Run.single; simp only [stepProg, TM2.stepAux, h2i, List.head?_nil,
          Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, hup]
      obtain ⟨w₄, S₄, r₄, ho⟩ := hfin S₂ [] false (h2f (.inr .acc) (by decide) (by decide))
        (h2f (.inl .O) (by decide) (by decide))
      refine ⟨w₄, S₄, ((((runB1.trans runB2).trans (r₂.trans r₃)).trans r₄).le ?_),
        by simpa [hC] using ho⟩
      simp only [List.length_replicate, List.length_nil, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    | some pC =>
      rcases pC with ⟨c0, r₂⟩
      have hr1eq := (readUnaryLength_eq_some_iff r₁ c0 r₂).1 hC
      have hr2 : c0 + 1 + r₂.length = r₁.length := by
        have := congrArg List.length hr1eq; simp at this; omega
      obtain ⟨w₂, S₂, runC1, h2i, h2c, h2f⟩ := moveB_run (M := stepProg) (self := StepLab.rdC)
        (next := .popC) (a := Sum.inr .inp) (b := .inr .c) (d := dOne) (g := fun _ => true)
        rfl (by decide) (List.replicate c0 true) (List.replicate c0 true) (false :: r₂) true
        (stepCfg r₁ base 0 0 [] []) (by simpa [stepCfg] using hr1eq) (isBitBlock_dOne _) rfl
      have runC2 : Run stepProg 1 ⟨some .popC, w₂, S₂⟩
          ⟨some .top, true, update S₂ (.inr .inp) r₂⟩ := by
        apply Run.single; simp only [stepProg, TM2.stepAux, h2i, List.head?_cons,
          Option.isSome_some, List.tail_cons, id_eq, Bool.cond_true]
      have hS₂ : update S₂ (.inr .inp) r₂ = stepCfg r₂ base c0 0 [] [] := by
        funext k; rcases k with k | q
        · rw [update_of_ne (by simp), h2f (.inl k) (by simp) (by simp)]; cases k <;> rfl
        · cases q with
          | inp => simp [stepCfg]
          | c => rw [update_of_ne (by decide), h2c]; simp [stepCfg]
          | _ => rw [update_of_ne (by decide), h2f _ (by decide) (by decide)]; rfl
      rw [hS₂] at runC2
      obtain ⟨w₃, S₃, runL, hacc, hO⟩ := step_loop_run base r₂ c0 [] true
      rw [List.append_nil] at hacc
      obtain ⟨w₄, S₄, runF, ho⟩ := hfin S₃ (bitEncode (stepLoopOut base c0 r₂)).reverse w₃ hacc hO
      refine ⟨w₄, S₄, (((((runB1.trans runB2).trans (runC1.trans runC2)).le le_rfl).trans
        runL).trans (runF.le le_rfl)).mono ?_,
        by
          rw [show (⇑(Equiv.refl Bool).symm : Bool → Bool) = id from rfl, List.map_id]
          simpa [hC] using ho⟩
      obtain ⟨hl, hb⟩ := stepLoopOut_bounds base c0 r₂
      have hblen := bitEncode_list_length_le (stepLoopOut base c0 r₂) (base + c0 + 12 * r₂.length)
        (fun e he => by have := hb e he; omega)
      simp only [List.length_replicate, List.length_reverse, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hsum : base + c0 + r₂.length ≤ x.length := by omega
      have hblen2 : (bitEncode (stepLoopOut base c0 r₂)).length ≤
          x.length * (78 * x.length + 11) := by
        calc _ ≤ (stepLoopOut base c0 r₂).length * (6 * (base + c0 + 12 * r₂.length) + 11) := hblen
          _ ≤ x.length * (78 * x.length + 11) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith

private theorem stepLoopOut_cons (base c v : ℕ) (r : List Bool) :
    stepLoopOut base c (List.replicate v true ++ false :: r) =
      (base + v, c) :: stepLoopOut base (c + 12) r :=
  stepLoopOut_eq_cons (readUnaryLength_replicate v r)

private theorem stepLoopOut_proj (useSnd : Bool) (mul base c0 : ℕ) (es : List (ℕ × ℕ)) :
    stepLoopOut base c0 (es.flatMap fun e =>
        List.replicate (mul * (if useSnd then e.2 else e.1)) true ++ [false]) =
      es.zipIdx.map fun p =>
        (base + mul * (if useSnd then p.1.2 else p.1.1), c0 + 12 * p.2) := by
  induction es generalizing c0 with
  | nil => simp [stepLoopOut, readUnaryLength]
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append, stepLoopOut_cons,
      ih (c0 + 12), List.zipIdx_cons, List.map_cons, Nat.mul_zero, Nat.add_zero]
    congr 1
    rw [List.zipIdx_succ, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def, Prod.mk.injEq, true_and]
    omega

/-! #### Assembling `reduceG` from the 23 buckets and `numVerts` -/

private def gridCall (mode : GridMode) (s₁ s₂ : ℕ)
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : ℕ) (x : List Bool) : List Bool :=
  gridOut mode s₁ s₂
    (linUnary a₁ b₁ c₁ x ++ linUnary a₂ b₂ c₂ x ++ linUnary a₃ b₃ c₃ x ++ linUnary a₄ b₄ c₄ x)

private theorem isPolyTime_gridCall (mode : GridMode) (s₁ s₂ : ℕ)
    (hmode : mode = .tri → s₂ = s₁)
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : ℕ) :
    IsPolyTime (gridCall mode s₁ s₂ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄) :=
  ((polyAppend (polyAppend (polyAppend (isPolyTime_linUnary a₁ b₁ c₁) (isPolyTime_linUnary a₂ b₂
    c₂))
    (isPolyTime_linUnary a₃ b₃ c₃)) (isPolyTime_linUnary a₄ b₄ c₄)).comp
    (isPolyTime_gridOut mode s₁ s₂ hmode))

private theorem gridCall_encodeE (mode : GridMode) (s₁ s₂ : ℕ)
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ n : ℕ) (es : List (ℕ × ℕ)) :
    gridCall mode s₁ s₂ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ (encodeE n es) =
      bitEncode (gridList mode s₁ s₂
        (a₁ * n + b₁ * es.length + c₁) (a₂ * n + b₂ * es.length + c₂)
        (a₃ * n + b₃ * es.length + c₃) (a₄ * n + b₄ * es.length + c₄)
        (a₃ * n + b₃ * es.length + c₃)) := by
  simp only [gridCall, gridOut, linUnary_encodeE, List.append_assoc, List.cons_append,
    List.nil_append, readUnaryLength_replicate]

private def stepCall (useSnd : Bool) (mul addN off1 off2 : ℕ) (x : List Bool) : List Bool :=
  stepOut (linUnary addN 0 off1 x ++ linUnary 7 0 (8 + off2) x ++ projUnary useSnd mul x)

private theorem isPolyTime_stepCall (useSnd : Bool) (mul addN off1 off2 : ℕ) :
    IsPolyTime (stepCall useSnd mul addN off1 off2) :=
  (polyAppend (polyAppend (isPolyTime_linUnary addN 0 off1) (isPolyTime_linUnary 7 0 (8 + off2)))
    (isPolyTime_projUnary useSnd mul)).comp isPolyTime_stepOut

private theorem stepCall_encodeE (useSnd : Bool) (mul addN off1 off2 n : ℕ) (es : List (ℕ × ℕ)) :
    stepCall useSnd mul addN off1 off2 (encodeE n es) =
      bitEncode (esEdgeList useSnd mul addN off1 off2 n es) := by
  simp only [stepCall, stepOut, linUnary_encodeE, projUnary_encodeE, Nat.zero_mul, Nat.add_zero,
    List.append_assoc, List.cons_append, List.nil_append, readUnaryLength_replicate,
    stepLoopOut_proj]
  congr 1
  unfold esEdgeList
  apply List.map_congr_left
  intro p _
  exact Prod.ext (by omega) (by omega)

private def numVertsCall (x : List Bool) : List Bool :=
  delimit (field true false (field true false
    (gridCall .diag 0 0 7 12 8 0 0 1 0 0 0 0 0 0 x)))

private theorem isPolyTime_numVertsCall : IsPolyTime numVertsCall :=
  ((((isPolyTime_gridCall .diag 0 0 (by decide) 7 12 8 0 0 1 0 0 0 0 0 0).comp
    (polyField true false)).comp (polyField true false)).comp polyDelimit)

private theorem numVertsCall_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    numVertsCall (encodeE n es) = delimit (Computability.encodeNat (numVerts n es)) := by
  unfold numVertsCall
  rw [gridCall_encodeE]
  have hL : gridList .diag 0 0 (7 * n + 12 * es.length + 8) (0 * n + 0 * es.length + 1)
      (0 * n + 0 * es.length + 0) (0 * n + 0 * es.length + 0) (0 * n + 0 * es.length + 0) =
      [(numVerts n es, 0)] := by
    simp only [gridList, diagList, numVerts, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
      List.range_one, List.map_cons, List.map_nil]
    congr 2; omega
  rw [hL]
  change delimit (field true false (field true false
    (delimit (delimit (Computability.encodeNat (numVerts n es)) ++ Computability.encodeNat 0) ++
      []))) = _
  rw [field_delimit]
  simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]
  rw [field_delimit]
  simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]

private def reduceG (x : List Bool) : List Bool :=
  numVertsCall x ++
  gridCall .rect 1 1 0 0 0 0 0 2 0 0 2 3 0 2 x ++
  gridCall .tri  1 1 0 0 2 3 0 2 0 0 0 0 0 0 x ++
  gridCall .rect 1 4 0 0 0 3 0 4 3 0 4 1 3 1 x ++
  gridCall .diag 4 4 3 0 4 1 3 1 3 0 5 0 0 0 x ++
  gridCall .diag 4 4 3 0 4 1 3 1 3 0 6 0 0 0 x ++
  gridCall .diag 4 4 3 0 5 1 3 1 3 0 6 0 0 0 x ++
  gridCall .diag 4 4 3 0 5 1 3 1 3 0 7 0 0 0 x ++
  gridCall .diag 4 4 3 0 6 1 3 1 3 0 7 0 0 0 x ++
  gridCall .rect 1 1 0 0 2 0 0 2 3 0 5 0 0 1 x ++
  gridCall .rect 1 4 0 0 3 0 0 1 3 0 9 1 0 0 x ++
  gridCall .diag 3 4 0 0 4 1 0 0 3 0 9 0 0 0 x ++
  gridCall .diag 3 4 0 0 5 1 0 0 3 0 9 0 0 0 x ++
  gridCall .diag 3 4 0 0 6 1 0 0 3 0 9 0 0 0 x ++
  gridCall .rect 1 4 0 0 2 0 0 1 7 0 9 0 3 0 x ++
  stepCall false 3 0 4 1 x ++ stepCall true 3 0 4 1 x ++
  stepCall false 3 0 5 5 x ++ stepCall true 3 0 5 5 x ++
  stepCall false 3 0 6 9 x ++ stepCall true 3 0 6 9 x ++
  gridCall .rect 1 4 3 0 4 0 0 1 3 0 8 1 3 0 x ++
  gridCall .tri  4 4 3 0 8 1 0 0 0 0 0 0 0 0 x ++
  gridCall .tri  4 4 7 0 8 0 3 0 0 0 0 0 0 0 x ++
  stepCall false 4 3 8 0 x ++ stepCall true 4 3 8 0 x ++
  stepCall false 4 3 8 4 x ++ stepCall true 4 3 8 4 x ++
  stepCall false 4 3 8 8 x ++ stepCall true 4 3 8 8 x

private theorem isPolyTime_reduceG : IsPolyTime reduceG := by
  unfold reduceG
  repeat apply polyAppend
  all_goals first
    | exact isPolyTime_numVertsCall
    | exact isPolyTime_gridCall _ _ _ (by decide) ..
    | exact isPolyTime_stepCall ..

private theorem reduceG_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceG (encodeE n es) = bitEncode (target n es) := by
  have hT : bitEncode (target n es) =
      delimit (Computability.encodeNat (numVerts n es)) ++ bitEncode (targetEdges n es) := rfl
  rw [hT]
  unfold reduceG
  simp only [numVertsCall_encodeE, gridCall_encodeE, stepCall_encodeE,
    targetEdges, targetBuckets, List.flatten_cons, List.flatten_nil, List.append_nil,
    bitEncode_append_list, gridList, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  simp only [List.append_assoc]
  have h1 : n + 3 * es.length + 1 = 1 + n + 3 * es.length := by omega
  have h2 : 3 * n + 4 + 1 = 3 * n + 5 := by omega
  have h3 : 3 * n + 4 + 2 = 3 * n + 6 := by omega
  have h4 : 3 * n + 4 + 3 = 3 * n + 7 := by omega
  have h5 : 3 * n + 4 + 4 = 3 * n + 8 := by omega
  have h6 : 3 * n + 4 + 5 = 3 * n + 9 := by omega
  rw [h1, h2, h3, h4, h5, h6]

private theorem reduceCol_wf (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  cases decodeCNF x with
  | some φ =>
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, fun e he => ?_⟩
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, ?_⟩
    decide

end Transducers

/-- **SAT reduces to GRAPH SQUARE ROOT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Motwani and Sudan (1994). -/
public theorem satDec_polyManyOneRed_graphSquareRoot :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphSquareRootDec := by
  refine ⟨reduceG ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_reduceG, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hb⟩ := reduceCol_wf x
  rw [hx, reduceG_encodeE]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  classical
  delta graphSquareRootDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  have hb2 : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  simp only [wellFormed_target hb, true_and, feasible_target_iff hb]
  exact and_iff_right hb2

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
