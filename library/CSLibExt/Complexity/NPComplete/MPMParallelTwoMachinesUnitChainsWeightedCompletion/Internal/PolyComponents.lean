/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin

import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time bitstring primitives for `PMPM2|chains; p_i=1|Σw_iC_i`

Internal polynomial-time multi-stack `TM2` components used by the encoder in `Hardness.lean`:
four-block prefix-free template substitution (`subst4Eval`, `polySubst4`, `polyRepeatBlock`,
`polyUnaryMul`), unary-to-binary conversion (`isPolyTime_unaryToBin`, reusing
`PolynomialEncoding.UnaryNat`), arc bitmask encoding (`isPolyTime_maskToArcs`), descending unary
run expansion (`descRuns`), rectangular vertex-edge grids (`gridVE`), and edge-comparing port
grids (`portGridFn`). The five new machine constructions and proofs are derived here on top of the
repository's `TM2` host and stack libraries.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
namespace Internal

open Turing Function Computability
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Program
open Cslib.CookLevin
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

-- Generic `Bool`-stack TM2 step helpers
-- ============================================================================

-- Frame-preserving variant of `FramedCNF.Block.run_none` on `Bool` stacks.
private theorem blockRead_none_frame {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {a b : K} {self good bad : Λ}
    (hM : M self = FramedCNF.Block.read a b some id self good bad) (hab : a ≠ b) :
    ∀ (input : List Bool) (v : Bool) (S : K → List Bool),
      S a = input → undelimit input = none →
      ∃ v' S', RunLe M (input.length + 1) ⟨some self, v, S⟩ ⟨some bad, v', S'⟩ ∧
        ∀ k, k ≠ a → k ≠ b → S' k = S k
  | [], v, S, hS, _ =>
    ⟨false, S, (Run.single (by
      simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS])).le (by simp),
      fun _ _ _ => rfl⟩
  | false :: _, _, _, _, hn => by simp [undelimit] at hn
  | [true], v, S, hS, _ =>
    ⟨false, update S a [], (Run.single (by
      simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS])).le (by simp),
      fun k hka _ => by simp [hka]⟩
  | true :: c :: input, v, S, hS, hn => by
    let S₁ := update (update S a input) b (c :: S b)
    have r₁ : Run M 1 ⟨some self, v, S⟩ ⟨some self, c, S₁⟩ := by
      apply Run.single
      simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS, S₁, hab.symm]
    have hn' : undelimit input = none := by simpa [undelimit] using hn
    obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame hM hab input c S₁ (by simp [S₁, hab]) hn'
    refine ⟨v', S', ((r₁.le le_rfl).trans hr).mono (by simp; omega), fun k hka hkb => ?_⟩
    rw [hfr k hka hkb]; simp [S₁, hka, hkb]

private theorem moveB_up {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {a b : K} {self next : Λ}
    (hM : M self = moveB a b some id self next) (hab : a ≠ b)
    (v : Bool) (S : K → List Bool) :
    ∃ v', Run M ((S a).length + 1) ⟨some self, v, S⟩
      ⟨some next, v', update (update S a []) b ((S a).reverse ++ S b)⟩ := by
  obtain ⟨v', S', hr, ha, hb, hfr⟩ := moveB_run hM hab (S a) (S a) [] v S
    (by simp) rfl rfl
  have hS' : S' = update (update S a []) b ((S a).reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa using hb
    · by_cases hka : k = a
      · subst hka; simpa [hkb] using ha
      · simpa [hka, hkb] using hfr k hka hkb
  exact ⟨v', hS' ▸ hr⟩

private theorem copyB_up {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {a b t : K} {gb : Bool → Bool} {first second next : Λ}
    (h1 : M first = moveB a t some id first second)
    (h2 : M second = splitB t a b some id gb second next)
    (hat : a ≠ t) (hbt : b ≠ t) (hab : a ≠ b)
    (v : Bool) (S : K → List Bool) (ht : S t = []) :
    Run M (2 * (S a).length + 2) ⟨some first, v, S⟩
      ⟨some next, false, update S b ((S a).map gb ++ S b)⟩ := by
  obtain ⟨S', hr, ha, htn, hb, hfr⟩ := copyB_run h1 h2 hab hat hbt (fun _ => rfl) (fun _ => rfl)
    (S a) [] v S (by simp) rfl (by rw [ht]; rfl)
  have hS' : S' = update S b ((S a).map gb ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa using hb
    · by_cases hka : k = a
      · subst hka; simpa [hkb] using ha
      · by_cases hkt : k = t
        · subst hkt; simpa [hkb, ht] using htn
        · simpa [hkb] using hfr k hka hkb hkt
  exact hS' ▸ hr

private theorem blockDelimit_up {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {a b : K} {self good bad : Λ}
    (hM : M self = FramedCNF.Block.read a b some id self good bad) (hab : a ≠ b)
    (payload tail : List Bool) (v : Bool) (S : K → List Bool)
    (hS : S a = delimit payload ++ tail) :
    Run M (payload.length + 1) ⟨some self, v, S⟩
      ⟨some good, false, update (update S a tail) b (payload.reverse ++ S b)⟩ := by
  obtain ⟨S', hr, ha, hb, hfr⟩ := FramedCNF.Block.run_delimit hM hab id (fun _ => rfl)
    payload tail v S (by simpa using hS)
  have hS' : S' = update (update S a tail) b (payload.reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa using hb
    · by_cases hka : k = a
      · subst hka; simpa [hkb] using ha
      · simpa [hka, hkb] using hfr k hka hkb
  exact hS' ▸ hr

private theorem push_step {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {b : K} {c : Bool} {self next : Λ}
    (hM : M self = .push b (fun _ => c) (.goto fun _ => next))
    (v : Bool) (S : K → List Bool) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S b (c :: S b)⟩ :=
  Run.single (by simp [hM, TM2.stepAux])

-- Generic comparison of two unary stacks `a` and `b` using empty scratch `t`,
-- preserving `a`, emptying `b` and `t`, and branching to `onEq`, `onLt`, or `onGt`.
private theorem cmpLoop_run {K Λ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}
    {a b t : K} {self dr rsEq rsLt rsGt onEq onLt onGt : Λ}
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hCmp : M self =
      .peek a (fun _ o => o.isNone) (.branch id
        (.peek b (fun _ o => o.isNone) (.branch id
          (.goto fun _ => rsEq) (.goto fun _ => dr)))
        (.pop a (fun _ _ => false) (.push t (fun _ => true)
          (.peek b (fun _ o => o.isNone) (.branch id
            (.goto fun _ => rsGt)
            (.pop b (fun _ _ => false) (.goto fun _ => self))))))))
    (hDr : M dr = cleanS [b] dr rsLt)
    (hEq : M rsEq = moveB t a some id rsEq onEq)
    (hLt : M rsLt = moveB t a some id rsLt onLt)
    (hGt : M rsGt = moveB t a some id rsGt onGt) :
    ∀ (vc u tc : ℕ) (v : Bool) (S : K → List Bool),
      S a = List.replicate vc true → S b = List.replicate u true → S t = List.replicate tc true →
      ∃ v' target,
        target = (if vc = u then onEq else if vc < u then onLt else onGt) ∧
        RunLe M (2 * (vc + tc) + u + 4) ⟨some self, v, S⟩
          ⟨some target, v',
            update (update (update S b []) t []) a (List.replicate (vc + tc) true)⟩ := by
  intro vc
  induction vc with
  | zero =>
    intro u tc v S ha hb ht
    cases u with
    | zero =>
      have s1 : Run M 1 ⟨some self, v, S⟩ ⟨some rsEq, true, S⟩ :=
        Run.single (by simp [hCmp, TM2.stepAux, ha, hb])
      obtain ⟨v', hm⟩ := moveB_up hEq hat.symm true S
      have hS' : update (update S t []) a ((S t).reverse ++ S a) =
          update (update (update S b []) t []) a (List.replicate (0 + tc) true) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp [ha, ht, List.reverse_replicate]
        · by_cases hkt : k = t
          · subst hkt; simp [hka]
          · by_cases hkb : k = b
            · subst hkb; simp [hka, hkt, hb]
            · simp [hka, hkt, hkb]
      rw [hS', ht, List.length_replicate] at hm
      exact ⟨v', onEq, rfl, (s1.trans hm).le (by omega)⟩
    | succ u =>
      have s1 : Run M 1 ⟨some self, v, S⟩ ⟨some dr, false, S⟩ :=
        Run.single (by simp [hCmp, TM2.stepAux, ha, hb, List.replicate_succ])
      have hcl := clean_run hDr (List.nodup_singleton b) (u + 1) false S (by
        intro k hk; simp only [List.mem_singleton] at hk; subst hk; simp [hb])
      let S1 := update S b []
      have hS1 : (fun k => if k ∈ [b] then [] else S k) = S1 := by
        funext k; by_cases hkb : k = b <;> simp [S1, hkb]
      rw [hS1] at hcl
      obtain ⟨v', hm⟩ := moveB_up hLt hat.symm false S1
      have hS' : update (update S1 t []) a ((S1 t).reverse ++ S1 a) =
          update (update (update S b []) t []) a (List.replicate (0 + tc) true) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp [S1, hab, hbt.symm, ha, ht, List.reverse_replicate]
        · by_cases hkt : k = t
          · subst hkt; simp [hka]
          · by_cases hkb : k = b
            · subst hkb; simp [S1, hka, hkt]
            · simp [S1, hka, hkt, hkb]
      have hS1t : (S1 t).length = tc := by simp [S1, hbt.symm, ht]
      rw [hS', hS1t] at hm
      exact ⟨v', onLt, by simp, (((s1.le le_rfl).trans hcl).trans (hm.le le_rfl)).mono (by
        simp; omega)⟩
  | succ vc ih =>
    intro u tc v S ha hb ht
    cases u with
    | zero =>
      let S1 := update (update S a (List.replicate vc true)) t (List.replicate (tc + 1) true)
      have s1 : Run M 1 ⟨some self, v, S⟩ ⟨some rsGt, true, S1⟩ := by
        apply Run.single
        have : update (update S a (List.replicate vc true)) t (true :: List.replicate tc true) =
            S1 := by simp [S1, List.replicate_succ]
        simp [hCmp, TM2.stepAux, ha, hb, ht, hat.symm, hab.symm, hbt, List.replicate_succ, this]
      obtain ⟨v', hm⟩ := moveB_up hGt hat.symm true S1
      have hS' : update (update S1 t []) a ((S1 t).reverse ++ S1 a) =
          update (update (update S b []) t []) a (List.replicate (vc + 1 + tc) true) := by
        funext k
        by_cases hka : k = a
        · subst hka
          simp only [update_self, S1, update_of_ne hat, List.reverse_replicate,
            ← List.replicate_add]
          congr 1; omega
        · by_cases hkt : k = t
          · subst hkt; simp [hka]
          · by_cases hkb : k = b
            · subst hkb; simp [S1, hka, hkt, hb]
            · simp [S1, hka, hkt, hkb]
      have hS1t : (S1 t).length = tc + 1 := by simp [S1]
      rw [hS', hS1t] at hm
      exact ⟨v', onGt, by simp, (s1.trans hm).le (by omega)⟩
    | succ u =>
      let S1 := update (update (update S a (List.replicate vc true)) t
        (List.replicate (tc + 1) true)) b (List.replicate u true)
      have s1 : Run M 1 ⟨some self, v, S⟩ ⟨some self, false, S1⟩ := by
        apply Run.single
        have : update (update (update S a (List.replicate vc true)) t
            (true :: List.replicate tc true)) b (List.replicate u true) = S1 := by
          simp [S1, List.replicate_succ]
        simp [hCmp, TM2.stepAux, ha, hb, ht, hat.symm, hab.symm, hbt, List.replicate_succ, this]
      obtain ⟨v', target, htar, hr⟩ := ih u (tc + 1) false S1
        (by simp [S1, hab, hat]) (by simp [S1]) (by simp [S1, hbt.symm])
      have hS' : update (update (update S1 b []) t []) a (List.replicate (vc + (tc + 1)) true) =
          update (update (update S b []) t []) a (List.replicate (vc + 1 + tc) true) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp only [update_self]; congr 1; omega
        · by_cases hkt : k = t
          · subst hkt; simp [hka]
          · by_cases hkb : k = b
            · subst hkb; simp [hka, hkt]
            · simp [S1, hka, hkt, hkb]
      have htar' : (if vc = u then onEq else if vc < u then onLt else onGt) =
          (if vc + 1 = u + 1 then onEq else if vc + 1 < u + 1 then onLt else onGt) := by
        by_cases h1 : vc = u
        · subst h1; simp
        · by_cases h2 : vc < u <;> simp [h1, h2, show (vc + 1 < u + 1) ↔ (vc < u) by omega]
      rw [hS'] at hr
      exact ⟨v', target, htar.trans htar', ((s1.le le_rfl).trans hr).mono (by omega)⟩

-- ============================================================================
-- Component 1: 4-block prefix-free template substitution (`Subst4`)
-- ============================================================================

@[expose] def tokF : List Bool := [false]
@[expose] def tokT : List Bool := [true, false]
@[expose] def tok1 : List Bool := [true, true, false, false]
@[expose] def tok2 : List Bool := [true, true, false, true]
@[expose] def tok3 : List Bool := [true, true, true, false]
@[expose] def tok4 : List Bool := [true, true, true, true]

@[expose] def subst4Eval (b1 b2 b3 b4 : List Bool) : List Bool → List Bool
  | [] => []
  | false :: r => false :: subst4Eval b1 b2 b3 b4 r
  | true :: [] => []
  | true :: false :: r => true :: subst4Eval b1 b2 b3 b4 r
  | true :: true :: [] => []
  | true :: true :: [_] => []
  | true :: true :: false :: false :: r => b1 ++ subst4Eval b1 b2 b3 b4 r
  | true :: true :: false :: true :: r => b2 ++ subst4Eval b1 b2 b3 b4 r
  | true :: true :: true :: false :: r => b3 ++ subst4Eval b1 b2 b3 b4 r
  | true :: true :: true :: true :: r => b4 ++ subst4Eval b1 b2 b3 b4 r

private def subst4Fn (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (tmpl, r1) =>
    match undelimit r1 with
    | none => []
    | some (b1, r2) =>
      match undelimit r2 with
      | none => []
      | some (b2, r3) =>
        match undelimit r3 with
        | none => []
        | some (b3, b4) => subst4Eval b1 b2 b3 b4 tmpl

private theorem subst4Eval_length_le (b1 b2 b3 b4 : List Bool) (M : ℕ)
    (h1 : b1.length ≤ M) (h2 : b2.length ≤ M) (h3 : b3.length ≤ M) (h4 : b4.length ≤ M)
    (t : List Bool) :
    (subst4Eval b1 b2 b3 b4 t).length ≤ t.length * (M + 1) := by
  induction t using subst4Eval.induct with
  | case1 | case3 | case5 | case6 _ => simp [subst4Eval]
  | case2 r ih | case4 r ih =>
    simp only [subst4Eval, List.length_cons, Nat.succ_mul] at ih ⊢; omega
  | case7 r ih | case8 r ih | case9 r ih | case10 r ih =>
    simp only [subst4Eval, List.length_append, List.length_cons, Nat.succ_mul] at ih ⊢; omega

private inductive SubstK
  | inp | tmpl | b1 | b2 | b3 | b4 | tmp | revOut | out
  deriving DecidableEq

private instance instFintypeSubstK : Fintype SubstK :=
  Fintype.ofList [.inp, .tmpl, .b1, .b2, .b3, .b4, .tmp, .revOut, .out]
    (by intro k; cases k <;> decide)

private inductive SubstLab
  | rT | mT | r1 | r2 | r3 | m4
  | loop | after1 | after11 | after110 | after111
  | c1a | c1b | c2a | c2b | c3a | c3b | c4a | c4b
  | rev | done
  deriving DecidableEq

private instance instFintypeSubstLab : Fintype SubstLab :=
  Fintype.ofList [.rT, .mT, .r1, .r2, .r3, .m4, .loop, .after1, .after11, .after110, .after111,
    .c1a, .c1b, .c2a, .c2b, .c3a, .c3b, .c4a, .c4b, .rev, .done]
    (by intro l; cases l <;> decide)

private def substProg : SubstLab → TM2.Stmt (fun _ : SubstK => Bool) SubstLab Bool
  | .rT => FramedCNF.Block.read .inp .tmp some id .rT .mT .done
  | .mT => moveB .tmp .tmpl some id .mT .r1
  | .r1 => FramedCNF.Block.read .inp .b1 some id .r1 .r2 .done
  | .r2 => FramedCNF.Block.read .inp .b2 some id .r2 .r3 .done
  | .r3 => FramedCNF.Block.read .inp .b3 some id .r3 .m4 .done
  | .m4 => moveB .inp .b4 some id .m4 .loop
  | .loop =>
      .peek .tmpl (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .tmpl (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .after1)
          (.push .revOut (fun _ => false) <| .goto fun _ => .loop)
  | .after1 =>
      .peek .tmpl (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .tmpl (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .after11)
          (.push .revOut (fun _ => true) <| .goto fun _ => .loop)
  | .after11 =>
      .peek .tmpl (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .tmpl (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .after111) (.goto fun _ => .after110)
  | .after110 =>
      .peek .tmpl (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .tmpl (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .c2a) (.goto fun _ => .c1a)
  | .after111 =>
      .peek .tmpl (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .tmpl (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .c4a) (.goto fun _ => .c3a)
  | .c1a => moveB .b1 .tmp some id .c1a .c1b
  | .c1b => splitB .tmp .b1 .revOut some id id .c1b .loop
  | .c2a => moveB .b2 .tmp some id .c2a .c2b
  | .c2b => splitB .tmp .b2 .revOut some id id .c2b .loop
  | .c3a => moveB .b3 .tmp some id .c3a .c3b
  | .c3b => splitB .tmp .b3 .revOut some id id .c3b .loop
  | .c4a => moveB .b4 .tmp some id .c4a .c4b
  | .c4b => splitB .tmp .b4 .revOut some id id .c4b .loop
  | .rev => moveB .revOut .out some id .rev .done
  | .done => .halt

private def substSt (inp tmpl b1 b2 b3 b4 tmp revOut out : List Bool) : SubstK → List Bool
  | .inp => inp | .tmpl => tmpl | .b1 => b1 | .b2 => b2 | .b3 => b3 | .b4 => b4
  | .tmp => tmp | .revOut => revOut | .out => out

private theorem substCopy_run (k : SubstK) (cA cB : SubstLab) (d1 d2 : Bool)
    (hk : k ≠ .tmp ∧ .revOut ≠ SubstK.tmp ∧ k ≠ .revOut)
    (hA : substProg cA = moveB k .tmp some id cA cB)
    (hB : substProg cB = splitB .tmp k .revOut some id id cB .loop)
    (hL : (d1 = false ∧ d2 = false ∧ cA = .c1a) ∨ (d1 = false ∧ d2 = true ∧ cA = .c2a) ∨
      (d1 = true ∧ d2 = false ∧ cA = .c3a) ∨ (d1 = true ∧ d2 = true ∧ cA = .c4a))
    (S : SubstK → List Bool) (r : List Bool) (v : Bool)
    (hT : S .tmpl = true :: true :: d1 :: d2 :: r) (hTmp : S .tmp = [])
    (hkt : k ≠ .tmpl) :
    Run substProg (2 * (S k).length + 6) ⟨some .loop, v, S⟩
      ⟨some .loop, false, update (update S .tmpl r) .revOut (S k ++ S .revOut)⟩ := by
  have s1 : Run substProg 1 ⟨some .loop, v, S⟩
      ⟨some .after1, true, update S .tmpl (true :: d1 :: d2 :: r)⟩ :=
    Run.single (by simp [substProg, TM2.stepAux, hT])
  have s2 : Run substProg 1 ⟨some .after1, true, update S .tmpl (true :: d1 :: d2 :: r)⟩
      ⟨some .after11, true, update S .tmpl (d1 :: d2 :: r)⟩ :=
    Run.single (by simp [substProg, TM2.stepAux])
  have s34 : Run substProg 2 ⟨some .after11, true, update S .tmpl (d1 :: d2 :: r)⟩
      ⟨some cA, d2, update S .tmpl r⟩ := by
    rcases hL with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have s3 : Run substProg 1 ⟨some .after11, true, update S .tmpl (false :: false :: r)⟩
          ⟨some .after110, false, update S .tmpl (false :: r)⟩ :=
        Run.single (by simp [substProg, TM2.stepAux])
      have s4 : Run substProg 1 ⟨some .after110, false, update S .tmpl (false :: r)⟩
          ⟨some .c1a, false, update S .tmpl r⟩ := Run.single (by simp [substProg, TM2.stepAux])
      exact s3.trans s4
    · have s3 : Run substProg 1 ⟨some .after11, true, update S .tmpl (false :: true :: r)⟩
          ⟨some .after110, false, update S .tmpl (true :: r)⟩ :=
        Run.single (by simp [substProg, TM2.stepAux])
      have s4 : Run substProg 1 ⟨some .after110, false, update S .tmpl (true :: r)⟩
          ⟨some .c2a, true, update S .tmpl r⟩ := Run.single (by simp [substProg, TM2.stepAux])
      exact s3.trans s4
    · have s3 : Run substProg 1 ⟨some .after11, true, update S .tmpl (true :: false :: r)⟩
          ⟨some .after111, true, update S .tmpl (false :: r)⟩ :=
        Run.single (by simp [substProg, TM2.stepAux])
      have s4 : Run substProg 1 ⟨some .after111, true, update S .tmpl (false :: r)⟩
          ⟨some .c3a, false, update S .tmpl r⟩ := Run.single (by simp [substProg, TM2.stepAux])
      exact s3.trans s4
    · have s3 : Run substProg 1 ⟨some .after11, true, update S .tmpl (true :: true :: r)⟩
          ⟨some .after111, true, update S .tmpl (true :: r)⟩ :=
        Run.single (by simp [substProg, TM2.stepAux])
      have s4 : Run substProg 1 ⟨some .after111, true, update S .tmpl (true :: r)⟩
          ⟨some .c4a, true, update S .tmpl r⟩ := Run.single (by simp [substProg, TM2.stepAux])
      exact s3.trans s4
  have hcp := copyB_up hA hB hk.1 hk.2.1 hk.2.2 d2 (update S .tmpl r) (by simp [hTmp])
  simp only [update_of_ne hkt, update_of_ne (show SubstK.revOut ≠ .tmpl by decide),
    List.map_id] at hcp
  exact (((s1.trans s2).trans s34).trans hcp).of_eq (by omega)

private theorem substLoop_run (b1 b2 b3 b4 : List Bool) (M : ℕ)
    (h1 : b1.length ≤ M) (h2 : b2.length ≤ M) (h3 : b3.length ≤ M) (h4 : b4.length ≤ M)
    (t : List Bool) :
    ∀ (acc : List Bool) (v : Bool),
      ∃ v', RunLe substProg (t.length * (2 * M + 6) + 1)
        ⟨some .loop, v, substSt [] t b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .rev, v',
          substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse []
            ((subst4Eval b1 b2 b3 b4 t).reverse ++ acc) []⟩ := by
  have hUpT : ∀ t t' acc,
      update (substSt [] t b1.reverse b2.reverse b3.reverse b4.reverse [] acc [])
      .tmpl t' = substSt [] t' b1.reverse b2.reverse b3.reverse b4.reverse [] acc [] := by
    intro t t' acc; funext k; cases k <;> rfl
  have hUpR : ∀ t acc acc',
      update (substSt [] t b1.reverse b2.reverse b3.reverse b4.reverse [] acc []) .revOut acc' =
      substSt [] t b1.reverse b2.reverse b3.reverse b4.reverse [] acc' [] := by
    intro t acc acc'; funext k; cases k <;> rfl
  induction t using subst4Eval.induct with
  | case1 =>
    intro acc v
    exact ⟨true, (Run.single (by simp [substProg, TM2.stepAux, substSt, subst4Eval])).le (by simp)⟩
  | case2 r ih =>
    intro acc v
    have hs : Run substProg 1
        ⟨some .loop, v,
          substSt [] (false :: r) b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .loop, false, substSt [] r b1.reverse b2.reverse b3.reverse b4.reverse []
          (false :: acc) []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT, hUpR])
    obtain ⟨v', hr⟩ := ih (false :: acc) false
    have hrun : RunLe substProg ((false :: r).length * (2 * M + 6) + 1) _ _ :=
      ((hs.le le_rfl).trans hr).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using hrun⟩
  | case3 =>
    intro acc v
    have h1s : Run substProg 1
        ⟨some .loop, v, substSt [] [true] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after1, true, substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    have h2s : Run substProg 1
        ⟨some .after1, true, substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .rev, true, substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt])
    exact ⟨true, (h1s.trans h2s).le (by simp)⟩
  | case4 r ih =>
    intro acc v
    have h1s : Run substProg 1
        ⟨some .loop, v, substSt [] (true :: false :: r)
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after1, true, substSt [] (false :: r)
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    have h2s : Run substProg 1
        ⟨some .after1, true, substSt [] (false :: r)
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .loop, false, substSt [] r b1.reverse b2.reverse b3.reverse b4.reverse []
          (true :: acc) []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT, hUpR])
    obtain ⟨v', hr⟩ := ih (true :: acc) false
    have hrun : RunLe substProg ((true :: false :: r).length * (2 * M + 6) + 1) _ _ :=
      (((h1s.trans h2s).le le_rfl).trans hr).mono (by
        simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using hrun⟩
  | case5 =>
    intro acc v
    have h1s : Run substProg 1
        ⟨some .loop, v, substSt [] [true, true]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after1, true, substSt [] [true]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    have h2s : Run substProg 1
        ⟨some .after1, true, substSt [] [true]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after11, true, substSt [] []
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    have h3s : Run substProg 1
        ⟨some .after11, true, substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .rev, true, substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt])
    exact ⟨true, ((h1s.trans h2s).trans h3s).le (by simp)⟩
  | case6 c =>
    intro acc v
    have h1s : Run substProg 1
        ⟨some .loop, v, substSt [] [true, true, c]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after1, true, substSt [] [true, c]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    have h2s : Run substProg 1
        ⟨some .after1, true, substSt [] [true, c]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
        ⟨some .after11, true, substSt [] [c]
          b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
      Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
    cases c with
    | false =>
      have h3s : Run substProg 1
          ⟨some .after11, true, substSt [] [false]
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
          ⟨some .after110, false, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
        Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
      have h4s : Run substProg 1
          ⟨some .after110, false, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
          ⟨some .rev, true, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
        Run.single (by simp [substProg, TM2.stepAux, substSt])
      exact ⟨true, (((h1s.trans h2s).trans h3s).trans h4s).le (by simp)⟩
    | true =>
      have h3s : Run substProg 1
          ⟨some .after11, true, substSt [] [true]
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
          ⟨some .after111, true, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
        Run.single (by simp [substProg, TM2.stepAux, substSt, hUpT])
      have h4s : Run substProg 1
          ⟨some .after111, true, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩
          ⟨some .rev, true, substSt [] []
            b1.reverse b2.reverse b3.reverse b4.reverse [] acc []⟩ :=
        Run.single (by simp [substProg, TM2.stepAux, substSt])
      exact ⟨true, (((h1s.trans h2s).trans h3s).trans h4s).le (by simp)⟩
  | case7 r ih =>
    intro acc v
    have hc := substCopy_run .b1 .c1a .c1b false false (by decide) rfl rfl (by simp)
      (substSt [] (true :: true :: false :: false :: r)
        b1.reverse b2.reverse b3.reverse b4.reverse [] acc []) r v rfl rfl (by decide)
    simp only [hUpT, hUpR, substSt, List.length_reverse] at hc
    obtain ⟨v', hr⟩ := ih (b1.reverse ++ acc) false
    have hrun :
        RunLe substProg ((true :: true :: false :: false :: r).length * (2 * M + 6) + 1) _ _ :=
      ((hc.le le_rfl).trans hr).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_append, List.append_assoc] using hrun⟩
  | case8 r ih =>
    intro acc v
    have hc := substCopy_run .b2 .c2a .c2b false true (by decide) rfl rfl (by simp)
      (substSt [] (true :: true :: false :: true :: r)
        b1.reverse b2.reverse b3.reverse b4.reverse [] acc []) r v rfl rfl (by decide)
    simp only [hUpT, hUpR, substSt, List.length_reverse] at hc
    obtain ⟨v', hr⟩ := ih (b2.reverse ++ acc) false
    have hrun :
        RunLe substProg ((true :: true :: false :: true :: r).length * (2 * M + 6) + 1) _ _ :=
      ((hc.le le_rfl).trans hr).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_append, List.append_assoc] using hrun⟩
  | case9 r ih =>
    intro acc v
    have hc := substCopy_run .b3 .c3a .c3b true false (by decide) rfl rfl (by simp)
      (substSt [] (true :: true :: true :: false :: r)
        b1.reverse b2.reverse b3.reverse b4.reverse [] acc []) r v rfl rfl (by decide)
    simp only [hUpT, hUpR, substSt, List.length_reverse] at hc
    obtain ⟨v', hr⟩ := ih (b3.reverse ++ acc) false
    have hrun :
        RunLe substProg ((true :: true :: true :: false :: r).length * (2 * M + 6) + 1) _ _ :=
      ((hc.le le_rfl).trans hr).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_append, List.append_assoc] using hrun⟩
  | case10 r ih =>
    intro acc v
    have hc := substCopy_run .b4 .c4a .c4b true true (by decide) rfl rfl (by simp)
      (substSt [] (true :: true :: true :: true :: r)
        b1.reverse b2.reverse b3.reverse b4.reverse [] acc []) r v rfl rfl (by decide)
    simp only [hUpT, hUpR, substSt, List.length_reverse] at hc
    obtain ⟨v', hr⟩ := ih (b4.reverse ++ acc) false
    have hrun :
        RunLe substProg ((true :: true :: true :: true :: r).length * (2 * M + 6) + 1) _ _ :=
      ((hc.le le_rfl).trans hr).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨v', by simpa only [subst4Eval, List.reverse_append, List.append_assoc] using hrun⟩

private theorem isPolyTime_subst4Fn : IsPolyTime subst4Fn := by
  let comp : Host.Comp := {
    K := SubstK, Γ := fun _ => Bool, L := SubstLab, prog := substProg,
    ks := [.inp, .tmpl, .b1, .b2, .b3, .b4, .tmp, .revOut, .out],
    ks_nodup := by decide, mem_ks := fun k => by cases k <;> decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out)
    (gX := id) (start := .rT) (done := .done) (Equiv.refl Bool) subst4Fn
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hinit : update (fun _ : SubstK => ([] : List Bool)) .inp (x.map id) =
      substSt x [] [] [] [] [] [] [] [] := by funext k; cases k <;> simp [substSt]
  rw [hinit]
  have hpoly : (Polynomial.C 12 * (Polynomial.X + 1) ^ 2).eval x.length =
      12 * (x.length + 1) ^ 2 := by simp
  rw [hpoly]
  cases hu0 : undelimit x with
  | none =>
    obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame (M := substProg) (a := SubstK.inp)
      (b := .tmp) (self := .rT) (good := .mT) (bad := .done) rfl (by decide) x false
      (substSt x [] [] [] [] [] [] [] []) rfl hu0
    exact ⟨v', S', hr.mono (by nlinarith), by
      simp [subst4Fn, hu0, hfr .out (by decide) (by decide), substSt]⟩
  | some p0 =>
    obtain ⟨tmpl, r1⟩ := p0
    have hx0 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu0
    have hlen0 : x.length = 2 * tmpl.length + 1 + r1.length := by
      rw [hx0, List.length_append, length_delimit]
    have hr0 := blockDelimit_up (M := substProg) (a := SubstK.inp) (b := .tmp)
      (self := .rT) (good := .mT) (bad := .done) rfl (by decide) tmpl r1 false
      (substSt x [] [] [] [] [] [] [] []) hx0
    have hS1 : update (update (substSt x [] [] [] [] [] [] [] []) .inp r1) .tmp
        (tmpl.reverse ++ []) = substSt r1 [] [] [] [] [] tmpl.reverse [] [] := by
      funext k; cases k <;> simp [substSt]
    simp only [substSt] at hr0; rw [hS1] at hr0
    obtain ⟨v1, hmT⟩ := moveB_up (M := substProg) (a := SubstK.tmp) (b := .tmpl)
      (self := .mT) (next := .r1) rfl (by decide) false
      (substSt r1 [] [] [] [] [] tmpl.reverse [] [])
    have hS2 : update (update (substSt r1 [] [] [] [] [] tmpl.reverse [] []) .tmp []) .tmpl
        (tmpl.reverse.reverse ++ []) = substSt r1 tmpl [] [] [] [] [] [] [] := by
      funext k; cases k <;> simp [substSt]
    simp only [substSt, List.length_reverse] at hmT
    rw [hS2] at hmT
    have hrun0 := hr0.trans hmT
    cases hu1 : undelimit r1 with
    | none =>
      obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame (M := substProg) (a := SubstK.inp)
        (b := .b1) (self := .r1) (good := .r2) (bad := .done) rfl (by decide) r1 v1
        (substSt r1 tmpl [] [] [] [] [] [] []) rfl hu1
      exact ⟨v', S', ((hrun0.le le_rfl).trans hr).mono (by nlinarith),
        by simp [subst4Fn, hu0, hu1, hfr .out (by decide) (by decide), substSt]⟩
    | some p1 =>
      obtain ⟨b1, r2⟩ := p1
      have hx1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu1
      have hlen1 : r1.length = 2 * b1.length + 1 + r2.length := by
        rw [hx1, List.length_append, length_delimit]
      have hr1 := blockDelimit_up (M := substProg) (a := SubstK.inp) (b := .b1)
        (self := .r1) (good := .r2) (bad := .done) rfl (by decide) b1 r2 v1
        (substSt r1 tmpl [] [] [] [] [] [] []) hx1
      have hS3 : update (update (substSt r1 tmpl [] [] [] [] [] [] []) .inp r2) .b1
          (b1.reverse ++ []) = substSt r2 tmpl b1.reverse [] [] [] [] [] [] := by
        funext k; cases k <;> simp [substSt]
      simp only [substSt] at hr1; rw [hS3] at hr1
      have hrun1 := hrun0.trans hr1
      cases hu2 : undelimit r2 with
      | none =>
        obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame (M := substProg) (a := SubstK.inp)
          (b := .b2) (self := .r2) (good := .r3) (bad := .done) rfl (by decide) r2 false
          (substSt r2 tmpl b1.reverse [] [] [] [] [] []) rfl hu2
        exact ⟨v', S', ((hrun1.le le_rfl).trans hr).mono (by nlinarith),
          by simp [subst4Fn, hu0, hu1, hu2, hfr .out (by decide) (by decide), substSt]⟩
      | some p2 =>
        obtain ⟨b2, r3⟩ := p2
        have hx2 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu2
        have hlen2 : r2.length = 2 * b2.length + 1 + r3.length := by
          rw [hx2, List.length_append, length_delimit]
        have hr2 := blockDelimit_up (M := substProg) (a := SubstK.inp) (b := .b2)
          (self := .r2) (good := .r3) (bad := .done) rfl (by decide) b2 r3 false
          (substSt r2 tmpl b1.reverse [] [] [] [] [] []) hx2
        have hS4 : update (update (substSt r2 tmpl b1.reverse [] [] [] [] [] []) .inp r3) .b2
            (b2.reverse ++ []) = substSt r3 tmpl b1.reverse b2.reverse [] [] [] [] [] := by
          funext k; cases k <;> simp [substSt]
        simp only [substSt] at hr2; rw [hS4] at hr2
        have hrun2 := hrun1.trans hr2
        cases hu3 : undelimit r3 with
        | none =>
          obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame (M := substProg) (a := SubstK.inp)
            (b := .b3) (self := .r3) (good := .m4) (bad := .done) rfl (by decide) r3 false
            (substSt r3 tmpl b1.reverse b2.reverse [] [] [] [] []) rfl hu3
          exact ⟨v', S', ((hrun2.le le_rfl).trans hr).mono (by nlinarith),
            by simp [subst4Fn, hu0, hu1, hu2, hu3, hfr .out (by decide) (by decide), substSt]⟩
        | some p3 =>
          obtain ⟨b3, b4⟩ := p3
          have hx3 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu3
          have hlen3 : r3.length = 2 * b3.length + 1 + b4.length := by
            rw [hx3, List.length_append, length_delimit]
          have hr3 := blockDelimit_up (M := substProg) (a := SubstK.inp) (b := .b3)
            (self := .r3) (good := .m4) (bad := .done) rfl (by decide) b3 b4 false
            (substSt r3 tmpl b1.reverse b2.reverse [] [] [] [] []) hx3
          have hS5 : update (update (substSt r3 tmpl b1.reverse b2.reverse [] [] [] [] [])
              .inp b4) .b3 (b3.reverse ++ []) =
              substSt b4 tmpl b1.reverse b2.reverse b3.reverse [] [] [] [] := by
            funext k; cases k <;> simp [substSt]
          simp only [substSt] at hr3; rw [hS5] at hr3
          obtain ⟨v2, hm4⟩ := moveB_up (M := substProg) (a := SubstK.inp) (b := .b4)
            (self := .m4) (next := .loop) rfl (by decide) false
            (substSt b4 tmpl b1.reverse b2.reverse b3.reverse [] [] [] [])
          have hS6 : update (update (substSt b4 tmpl b1.reverse b2.reverse b3.reverse [] [] [] [])
              .inp []) .b4 (b4.reverse ++ []) =
              substSt [] tmpl b1.reverse b2.reverse b3.reverse b4.reverse [] [] [] := by
            funext k; cases k <;> simp [substSt]
          simp only [substSt] at hm4; rw [hS6] at hm4
          obtain ⟨v3, hlp⟩ := substLoop_run b1 b2 b3 b4 x.length (by omega) (by omega) (by omega)
            (by omega) tmpl [] v2
          simp only [List.append_nil] at hlp
          let res := subst4Eval b1 b2 b3 b4 tmpl
          obtain ⟨v4, hrev⟩ := moveB_up (M := substProg) (a := SubstK.revOut) (b := .out)
            (self := .rev) (next := .done) rfl (by decide) v3
            (substSt [] [] b1.reverse b2.reverse b3.reverse b4.reverse [] res.reverse [])
          simp only [substSt, List.length_reverse] at hrev
          have hreslen := subst4Eval_length_le b1 b2 b3 b4 x.length
            (by omega) (by omega) (by omega) (by omega) tmpl
          refine ⟨v4, _, (((((hrun2.trans hr3).trans hm4).le le_rfl).trans hlp).trans
            (hrev.le le_rfl)).mono (by nlinarith), ?_⟩
          simp [subst4Fn, hu0, hu1, hu2, hu3, res, Equiv.refl]

theorem polySubst4 {ft f1 f2 f3 f4 : List Bool → List Bool}
    (hft : IsPolyTime ft) (hf1 : IsPolyTime f1) (hf2 : IsPolyTime f2)
    (hf3 : IsPolyTime f3) (hf4 : IsPolyTime f4) :
    IsPolyTime (fun x => subst4Eval (f1 x) (f2 x) (f3 x) (f4 x) (ft x)) := by
  have hpack : IsPolyTime (fun x => delimit (ft x) ++ delimit (f1 x) ++
      delimit (f2 x) ++ delimit (f3 x) ++ f4 x) :=
    polyAppend (polyAppend (polyAppend (polyAppend (hft.comp polyDelimit) (hf1.comp polyDelimit))
      (hf2.comp polyDelimit)) (hf3.comp polyDelimit)) hf4
  have hcomp := hpack.comp isPolyTime_subst4Fn
  have heq : subst4Fn ∘ (fun x => delimit (ft x) ++ delimit (f1 x) ++
      delimit (f2 x) ++ delimit (f3 x) ++ f4 x) =
      fun x => subst4Eval (f1 x) (f2 x) (f3 x) (f4 x) (ft x) := by
    funext x; simp only [Function.comp_apply, subst4Fn, List.append_assoc, undelimit_delimit]
  rwa [heq] at hcomp

theorem subst4Eval_nil (b1 b2 b3 b4 : List Bool) : subst4Eval b1 b2 b3 b4 [] = [] := rfl

theorem subst4Eval_tokT (b1 b2 b3 b4 r : List Bool) :
    subst4Eval b1 b2 b3 b4 (tokT ++ r) = true :: subst4Eval b1 b2 b3 b4 r := rfl

theorem subst4Eval_tok2 (b1 b2 b3 b4 r : List Bool) :
    subst4Eval b1 b2 b3 b4 (tok2 ++ r) = b2 ++ subst4Eval b1 b2 b3 b4 r := rfl

theorem subst4Eval_tok3 (b1 b2 b3 b4 r : List Bool) :
    subst4Eval b1 b2 b3 b4 (tok3 ++ r) = b3 ++ subst4Eval b1 b2 b3 b4 r := rfl

theorem subst4Eval_tok4 (b1 b2 b3 b4 r : List Bool) :
    subst4Eval b1 b2 b3 b4 (tok4 ++ r) = b4 ++ subst4Eval b1 b2 b3 b4 r := rfl

theorem subst4Eval_flatMap_tok1 (b1 b2 b3 b4 : List Bool) (n : ℕ) (r : List Bool) :
    subst4Eval b1 b2 b3 b4 ((List.replicate n tok1).flatten ++ r) =
      (List.replicate n b1).flatten ++ subst4Eval b1 b2 b3 b4 r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    change b1 ++ subst4Eval b1 b2 b3 b4 ((List.replicate n tok1).flatten ++ r) = _
    rw [ih]

theorem polyRepeatBlock {fn fb : List Bool → List Bool}
    (hn : IsPolyTime fn) (hb : IsPolyTime fb) :
    IsPolyTime (fun x => (List.replicate (fn x).length (fb x)).flatten) := by
  have htmpl : IsPolyTime (fun x => (List.replicate (fn x).length tok1).flatten) := by
    have hsc := polyScan (fun () _ => ((), tok1)) (fun () => []) ()
    have hfeq : ∀ l : List Bool, scan (fun () _ => ((), tok1)) (fun () => []) () l =
        (List.replicate l.length tok1).flatten := fun l => by
      induction l with | nil => rfl | cons _ _ ih => simp [scan, ih, List.replicate_succ]
    have h := hn.comp hsc
    rwa [show scan (fun () _ => ((), tok1)) (fun () => []) () ∘ fn =
      fun x => (List.replicate (fn x).length tok1).flatten from funext fun x => hfeq (fn x)] at h
  have hnil : IsPolyTime (fun _ : List Bool => ([] : List Bool)) := by
    have hsc := polyScan (fun () _ => ((), ([] : List Bool))) (fun () => []) ()
    have heq : scan (fun () _ => ((), ([] : List Bool))) (fun () => []) () = fun _ => [] :=
      funext fun x => by induction x with | nil => rfl | cons _ _ ih => simpa [scan] using ih
    rwa [heq] at hsc
  have h := polySubst4 htmpl hb hnil hnil hnil
  have heq : (fun x => subst4Eval (fb x) [] [] [] (List.replicate (fn x).length tok1).flatten) =
      fun x => (List.replicate (fn x).length (fb x)).flatten := funext fun x => by
    simpa [subst4Eval] using subst4Eval_flatMap_tok1 (fb x) [] [] [] (fn x).length []
  rwa [heq] at h

theorem polyUnaryMul {fa fb : List Bool → List Bool}
    (ha : IsPolyTime fa) (hb : IsPolyTime fb) :
    IsPolyTime (fun x => List.replicate ((fa x).length * (fb x).length) true) := by
  have hto1 : IsPolyTime (fun x => List.replicate (fb x).length true) := by
    have hsc := polyScan (fun () _ => ((), [true])) (fun () => []) ()
    have hfeq : ∀ l : List Bool, scan (fun () _ => ((), [true])) (fun () => []) () l =
        List.replicate l.length true := fun l => by
      induction l with | nil => rfl | cons _ _ ih => simp [scan, ih, List.replicate_succ]
    have h := hb.comp hsc
    rwa [show scan (fun () _ => ((), [true])) (fun () => []) () ∘ fb =
      fun x => List.replicate (fb x).length true from funext fun x => hfeq (fb x)] at h
  have h := polyRepeatBlock ha hto1
  have heq : (fun x => (List.replicate (fa x).length (List.replicate (fb x).length true)).flatten) =
      fun x => List.replicate ((fa x).length * (fb x).length) true :=
    funext fun x => List.flatten_replicate_replicate
  rwa [heq] at h

-- ============================================================================
-- Component 2: Unary length to canonical binary `encodeNat` (via `UnaryNat`)
-- ============================================================================

theorem isPolyTime_unaryToBin :
    IsPolyTime (fun xs : List Bool => encodeNat xs.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- ============================================================================
-- Component 3: Arc bitmask to canonical encoded arc list (`MaskToArcs`)
-- ============================================================================

private inductive ArcK | inp | cur | buf | tmp | revOut | out | scratch deriving DecidableEq

private instance instFintypeArcK : Fintype ArcK :=
  Fintype.ofList [.inp, .cur, .buf, .tmp, .revOut, .out, .scratch]
    (by intro k; cases k <;> decide)

private inductive ArcLab
  | loop | incF | incFBack
  | cp1a | cp1b | fr1 | incT | incTBack | cp2a | cp2b | mv1 | mv2 | fr2
  | rev | done
  deriving DecidableEq

private instance instFintypeArcLab : Fintype ArcLab :=
  Fintype.ofList [.loop, .incF, .incFBack, .cp1a, .cp1b, .fr1, .incT, .incTBack,
    .cp2a, .cp2b, .mv1, .mv2, .fr2, .rev, .done]
    (by intro l; cases l <;> decide)

private def arcProg : ArcLab → TM2.Stmt (fun _ : ArcK => Bool) ArcLab Bool
  | .loop =>
      .peek .inp (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .inp (fun _ o => o.getD false) <| .branch id
          (.goto fun _ => .cp1a) (.goto fun _ => .incF)
  | .incF => ClosestBinarySucc.carry .cur .scratch .incF .incFBack
  | .incFBack => moveB .scratch .cur some id .incFBack .loop
  | .cp1a => moveB .cur .scratch some id .cp1a .cp1b
  | .cp1b => splitB .scratch .cur .buf some id id .cp1b .fr1
  | .fr1 => emitFrame .buf .tmp some id .fr1 .incT
  | .incT => ClosestBinarySucc.carry .cur .scratch .incT .incTBack
  | .incTBack => moveB .scratch .cur some id .incTBack .cp2a
  | .cp2a => moveB .cur .scratch some id .cp2a .cp2b
  | .cp2b => splitB .scratch .cur .buf some id id .cp2b .mv1
  | .mv1 => moveB .buf .tmp some id .mv1 .mv2
  | .mv2 => moveB .tmp .buf some id .mv2 .fr2
  | .fr2 => emitFrame .buf .revOut some id .fr2 .loop
  | .rev => moveB .revOut .out some id .rev .done
  | .done => .halt

private def arcSt (inp : List Bool) (j : ℕ) (buf tmp revOut out : List Bool) : ArcK → List Bool
  | .inp => inp | .cur => encodeNat j | .buf => buf | .tmp => tmp
  | .revOut => revOut | .out => out | .scratch => []

private theorem bitEncode_arcsFrom_cons_true (j : ℕ) (bs : List Bool) :
    bitEncode (arcsFrom j (true :: bs)) =
      delimit (delimit (encodeNat j) ++ encodeNat (j + 1)) ++ bitEncode (arcsFrom (j + 1) bs) := by
  simp only [arcsFrom, ↓reduceIte]; rfl

private theorem bitEncode_arcsFrom_length_le (B : ℕ) (bs : List Bool) :
    ∀ j : ℕ, j + bs.length ≤ B → (bitEncode (arcsFrom j bs)).length ≤ bs.length * (6 * B + 5) := by
  induction bs with
  | nil => intro j _; simp [arcsFrom, bitEncode, BitstringEncoding.toEncoding]
  | cons b bs ih =>
    intro j hB
    have h1 := ih (j + 1) (by simp at hB; omega)
    cases b with
    | false =>
      simp only [arcsFrom, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_mul]
      nlinarith
    | true =>
      rw [bitEncode_arcsFrom_cons_true, List.length_append, length_delimit, List.length_append,
        length_delimit, BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
      have hs1 : j.size ≤ B := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by simp at hB; omega)
      have hs2 : (j + 1).size ≤ B :=
        (Nat.size_le.2 Nat.lt_two_pow_self).trans (by simp at hB; omega)
      simp only [List.length_cons, Nat.succ_mul]; nlinarith

private theorem arcLoop_run (B : ℕ) (bs : List Bool) :
    ∀ (j : ℕ) (acc : List Bool) (v : Bool), j + bs.length ≤ B →
      ∃ v', RunLe arcProg (bs.length * (16 * B + 20) + 1)
        ⟨some .loop, v, arcSt bs j [] [] acc []⟩
        ⟨some .rev, v', arcSt [] (j + bs.length) [] []
          ((bitEncode (arcsFrom j bs)).reverse ++ acc) []⟩ := by
  induction bs with
  | nil =>
    intro j acc v _
    exact ⟨true, (Run.single (by
      simp [arcProg, TM2.stepAux, arcSt, arcsFrom, bitEncode, BitstringEncoding.toEncoding])).le
      (by simp)⟩
  | cons b bs ih =>
    intro j acc v hB
    have hs1 : j.size ≤ B := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by simp at hB; omega)
    have hs2 : (j + 1).size ≤ B := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by simp at hB; omega)
    cases b with
    | false =>
      have s0 : Run arcProg 1 ⟨some .loop, v, arcSt (false :: bs) j [] [] acc []⟩
          ⟨some .incF, false, arcSt bs j [] [] acc []⟩ := by
        apply Run.single
        have he : update (arcSt (false :: bs) j [] [] acc []) .inp bs =
            arcSt bs j [] [] acc [] := by funext k; cases k <;> rfl
        simpa [arcProg, TM2.stepAux, arcSt] using congrArg (TM2.Cfg.mk (some ArcLab.incF) false) he
      obtain ⟨w, hinc⟩ := ClosestBinarySucc.run_encodeNat (M := arcProg) (a := ArcK.cur)
        (t := .scratch) (self := .incF) (back := .incFBack) (next := .loop) rfl rfl (by decide)
        (arcSt bs j [] [] acc []) false rfl j rfl
      have he : update (arcSt bs j [] [] acc []) .cur (encodeNat (j + 1)) =
          arcSt bs (j + 1) [] [] acc [] := by funext k; cases k <;> rfl
      rw [he] at hinc
      obtain ⟨v', htail⟩ := ih (j + 1) acc w (by simp at hB; omega)
      rw [show j + 1 + bs.length = j + (false :: bs).length by simp; omega] at htail
      exact ⟨v', (((s0.le le_rfl).trans hinc).trans htail).mono (by
        simp only [List.length_cons, Nat.succ_mul]; omega)⟩
    | true =>
      have s0 : Run arcProg 1 ⟨some .loop, v, arcSt (true :: bs) j [] [] acc []⟩
          ⟨some .cp1a, true, arcSt bs j [] [] acc []⟩ := by
        apply Run.single
        have he : update (arcSt (true :: bs) j [] [] acc []) .inp bs =
            arcSt bs j [] [] acc [] := by funext k; cases k <;> rfl
        simpa [arcProg, TM2.stepAux, arcSt] using congrArg (TM2.Cfg.mk (some ArcLab.cp1a) true) he
      have hcp1 := copyB_up (M := arcProg) (a := ArcK.cur) (b := .buf) (t := .scratch) (gb := id)
        (first := .cp1a) (second := .cp1b) (next := .fr1)
        rfl rfl (by decide) (by decide) (by decide)
        true (arcSt bs j [] [] acc []) rfl
      have hS1 : update (arcSt bs j [] [] acc []) .buf ((encodeNat j).map id ++ []) =
          arcSt bs j (encodeNat j) [] acc [] := by funext k; cases k <;> simp [arcSt]
      simp only [arcSt] at hcp1; rw [hS1] at hcp1
      obtain ⟨S2, hfr1r, hb2, ht2, hfk2⟩ := emitFrame_run (M := arcProg)
        (a := ArcK.buf) (b := .tmp) (d := some) (g := id) (self := .fr1) (next := .incT)
        rfl (by decide) id (fun _ => rfl) (encodeNat j) [] false
        (arcSt bs j (encodeNat j) [] acc []) rfl (by simp [arcSt])
      have hS2 : S2 = arcSt bs j [] (delimit (encodeNat j)).reverse acc [] := by
        funext k; cases k with
        | buf => exact hb2 | tmp => simpa [arcSt] using ht2
        | _ => exact hfk2 _ (by decide) (by decide)
      rw [hS2] at hfr1r
      obtain ⟨w1, hinc⟩ := ClosestBinarySucc.run_encodeNat (M := arcProg) (a := ArcK.cur)
        (t := .scratch) (self := .incT) (back := .incTBack) (next := .cp2a) rfl rfl (by decide)
        (arcSt bs j [] (delimit (encodeNat j)).reverse acc []) false rfl j rfl
      have hS3 : update (arcSt bs j [] (delimit (encodeNat j)).reverse acc []) .cur
          (encodeNat (j + 1)) = arcSt bs (j + 1) [] (delimit (encodeNat j)).reverse acc [] := by
        funext k; cases k <;> rfl
      rw [hS3] at hinc
      have hcp2 := copyB_up (M := arcProg) (a := ArcK.cur) (b := .buf) (t := .scratch) (gb := id)
        (first := .cp2a) (second := .cp2b) (next := .mv1)
        rfl rfl (by decide) (by decide) (by decide)
        w1 (arcSt bs (j + 1) [] (delimit (encodeNat j)).reverse acc []) rfl
      have hS4 : update (arcSt bs (j + 1) [] (delimit (encodeNat j)).reverse acc []) .buf
          ((encodeNat (j + 1)).map id ++ []) =
          arcSt bs (j + 1) (encodeNat (j + 1)) (delimit (encodeNat j)).reverse acc [] := by
        funext k; cases k <;> simp [arcSt]
      simp only [arcSt] at hcp2; rw [hS4] at hcp2
      let pairBits := delimit (encodeNat j) ++ encodeNat (j + 1)
      obtain ⟨w2, hmv1⟩ := moveB_up (M := arcProg) (a := ArcK.buf) (b := .tmp)
        (self := .mv1) (next := .mv2) rfl (by decide) false
        (arcSt bs (j + 1) (encodeNat (j + 1)) (delimit (encodeNat j)).reverse acc [])
      have hS5 : update (update (arcSt bs (j + 1) (encodeNat (j + 1))
          (delimit (encodeNat j)).reverse acc []) .buf []) .tmp
          ((encodeNat (j + 1)).reverse ++ (delimit (encodeNat j)).reverse) =
          arcSt bs (j + 1) [] pairBits.reverse acc [] := by
        funext k; cases k <;> simp [arcSt, pairBits, List.reverse_append]
      simp only [arcSt] at hmv1; rw [hS5] at hmv1
      obtain ⟨w3, hmv2⟩ := moveB_up (M := arcProg) (a := ArcK.tmp) (b := .buf)
        (self := .mv2) (next := .fr2) rfl (by decide) w2
        (arcSt bs (j + 1) [] pairBits.reverse acc [])
      have hS6 : update (update (arcSt bs (j + 1) [] pairBits.reverse acc []) .tmp []) .buf
          (pairBits.reverse.reverse ++ []) = arcSt bs (j + 1) pairBits [] acc [] := by
        funext k; cases k <;> simp [arcSt]
      simp only [arcSt, List.length_reverse] at hmv2; rw [hS6] at hmv2
      obtain ⟨S7, hfr2r, hb7, hro7, hfk7⟩ := emitFrame_run (M := arcProg)
        (a := ArcK.buf) (b := .revOut) (d := some) (g := id) (self := .fr2) (next := .loop)
        rfl (by decide) id (fun _ => rfl) pairBits [] w3
        (arcSt bs (j + 1) pairBits [] acc []) rfl (by simp [arcSt])
      have hS7 : S7 = arcSt bs (j + 1) [] [] ((delimit pairBits).reverse ++ acc) [] := by
        funext k; cases k with
        | buf => exact hb7 | revOut => simpa [arcSt] using hro7
        | _ => exact hfk7 _ (by decide) (by decide)
      rw [hS7] at hfr2r
      obtain ⟨v', htail⟩ :=
        ih (j + 1) ((delimit pairBits).reverse ++ acc) false (by simp at hB; omega)
      have hstep' : RunLe arcProg ((true :: bs).length * (16 * B + 20) + 1) _ _ :=
        ((((((s0.trans hcp1).trans hfr1r).le le_rfl).trans hinc).trans
          ((((hcp2.trans hmv1).trans hmv2).trans hfr2r).le le_rfl)).trans htail).mono (by
            simp only [pairBits, List.length_append, length_delimit,
              BinaryNatEncoding.length_encodeNat, List.length_cons, Nat.succ_mul]; omega)
      have heq1 : j + 1 + bs.length = j + (true :: bs).length := by simp; omega
      have heq2 : (bitEncode (arcsFrom (j + 1) bs)).reverse ++ ((delimit pairBits).reverse ++ acc) =
          (bitEncode (arcsFrom j (true :: bs))).reverse ++ acc := by
        simp only [bitEncode_arcsFrom_cons_true, pairBits, List.reverse_append, List.append_assoc]
      rw [heq1, heq2] at hstep'
      exact ⟨v', hstep'⟩

theorem isPolyTime_maskToArcs :
    IsPolyTime (fun bs : List Bool => bitEncode (arcsFrom 0 bs)) := by
  let comp : Host.Comp := {
    K := ArcK, Γ := fun _ => Bool, L := ArcLab, prog := arcProg,
    ks := [.inp, .cur, .buf, .tmp, .revOut, .out, .scratch],
    ks_nodup := by decide, mem_ks := fun k => by cases k <;> decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out)
    (gX := id) (start := .loop) (done := .done) (Equiv.refl Bool)
    (fun bs : List Bool => bitEncode (arcsFrom 0 bs))
    (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) rfl
  intro bs
  have hinit : update (fun _ : ArcK => ([] : List Bool)) .inp (bs.map id) =
      arcSt bs 0 [] [] [] [] := by funext k; cases k <;> simp [arcSt, encodeNat, encodeNum]
  rw [hinit]
  obtain ⟨v1, hlp⟩ := arcLoop_run bs.length bs 0 [] false (by omega)
  simp only [List.append_nil, Nat.zero_add] at hlp
  let res := bitEncode (arcsFrom 0 bs)
  obtain ⟨v2, hrev⟩ := moveB_up (M := arcProg) (a := ArcK.revOut) (b := .out)
    (self := .rev) (next := .done) rfl (by decide) v1 (arcSt [] bs.length [] [] res.reverse [])
  simp only [arcSt, List.length_reverse] at hrev
  have hreslen := bitEncode_arcsFrom_length_le bs.length bs 0 (by omega)
  refine ⟨v2, _, (hlp.trans (hrev.le le_rfl)).mono (by simp; nlinarith), ?_⟩
  simp [res, Equiv.refl]

-- ============================================================================
-- Component 4: Descending unary runs with multiplicity 2 or 3 (`DescRange`)
-- ============================================================================

@[expose] def descRuns (triple : Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let run := List.replicate k true ++ [false]
    (if triple then run ++ run ++ run else run ++ run) ++ descRuns triple k

private theorem descRuns_length_le (triple : Bool) (k : ℕ) :
    (descRuns triple k).length ≤ 3 * k * (k + 1) := by
  induction k with
  | zero => simp [descRuns]
  | succ k ih =>
    cases triple <;> (simp only [descRuns, Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] at ih ⊢; nlinarith)

private inductive DescK | cur | scratch | revOut | out deriving DecidableEq

private instance instFintypeDescK : Fintype DescK :=
  Fintype.ofList [.cur, .scratch, .revOut, .out] (by intro k; cases k <;> decide)

private inductive DescLab
  | loop | c1a | c1b | p1 | c2a | c2b | p2 | c3a | c3b | p3 | rev | done
  deriving DecidableEq

private instance instFintypeDescLab : Fintype DescLab :=
  Fintype.ofList [.loop, .c1a, .c1b, .p1, .c2a, .c2b, .p2, .c3a, .c3b, .p3, .rev, .done]
    (by intro l; cases l <;> decide)

private def descProg (triple : Bool) : DescLab → TM2.Stmt (fun _ : DescK => Bool) DescLab Bool
  | .loop =>
      .peek .cur (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .cur (fun _ _ => false) (.goto fun _ => .c1a)
  | .c1a => moveB .cur .scratch some id .c1a .c1b
  | .c1b => splitB .scratch .cur .revOut some id (fun _ => true) .c1b .p1
  | .p1 => .push .revOut (fun _ => false) (.goto fun _ => .c2a)
  | .c2a => moveB .cur .scratch some id .c2a .c2b
  | .c2b => splitB .scratch .cur .revOut some id (fun _ => true) .c2b .p2
  | .p2 => .push .revOut (fun _ => false) (.goto fun _ => if triple then .c3a else .loop)
  | .c3a => moveB .cur .scratch some id .c3a .c3b
  | .c3b => splitB .scratch .cur .revOut some id (fun _ => true) .c3b .p3
  | .p3 => .push .revOut (fun _ => false) (.goto fun _ => .loop)
  | .rev => moveB .revOut .out some id .rev .done
  | .done => .halt

private def descSt (cur revOut out : List Bool) : DescK → List Bool
  | .cur => cur | .scratch => [] | .revOut => revOut | .out => out

private theorem descCopyPush_run (triple : Bool) (cA cB pL next : DescLab)
    (hA : descProg triple cA = moveB .cur .scratch some id cA cB)
    (hB : descProg triple cB = splitB .scratch .cur .revOut some id (fun _ => true) cB pL)
    (hP : descProg triple pL = .push .revOut (fun _ => false) (.goto fun _ => next))
    (cur acc : List Bool) (v : Bool) :
    Run (descProg triple) (2 * cur.length + 3) ⟨some cA, v, descSt cur acc []⟩
      ⟨some next, false,
        descSt cur ((List.replicate cur.length true ++ [false]).reverse ++ acc) []⟩ := by
  have hcp := copyB_up hA hB (by decide) (by decide) (by decide) v (descSt cur acc []) rfl
  have hp := push_step hP false (update (descSt cur acc []) .revOut
    (cur.map (fun _ => true) ++ acc))
  have hSt : update (update (descSt cur acc []) .revOut (cur.map (fun _ => true) ++ acc)) .revOut
      (false :: (cur.map (fun _ => true) ++ acc)) =
      descSt cur ((List.replicate cur.length true ++ [false]).reverse ++ acc) [] := by
    funext k; cases k <;>
      simp [descSt, List.map_const', List.reverse_append, List.reverse_replicate]
  simp only [descSt, update_self] at hcp hp
  rw [hSt] at hp
  exact (hcp.trans hp).of_eq (by omega)

private theorem descLoop_run (triple : Bool) (B : ℕ) (xs : List Bool) :
    ∀ (acc : List Bool) (v : Bool), xs.length ≤ B →
      ∃ v', RunLe (descProg triple) (xs.length * (6 * B + 12) + 1)
        ⟨some .loop, v, descSt xs acc []⟩
        ⟨some .rev, v', descSt [] ((descRuns triple xs.length).reverse ++ acc) []⟩ := by
  induction xs with
  | nil =>
    intro acc v _
    exact ⟨true, (Run.single (by simp [descProg, TM2.stepAux, descSt, descRuns])).le (by simp)⟩
  | cons b xs ih =>
    intro acc v hB
    have s0 : Run (descProg triple) 1 ⟨some .loop, v, descSt (b :: xs) acc []⟩
        ⟨some .c1a, false, descSt xs acc []⟩ := by
      apply Run.single
      have he : update (descSt (b :: xs) acc []) .cur xs = descSt xs acc [] := by
        funext k; cases k <;> rfl
      simpa [descProg, TM2.stepAux, descSt] using congrArg (TM2.Cfg.mk (some DescLab.c1a) false) he
    let run := List.replicate xs.length true ++ [false]
    have h1 := descCopyPush_run triple .c1a .c1b .p1 .c2a rfl rfl rfl xs acc false
    cases triple with
    | false =>
      have h2 := descCopyPush_run false .c2a .c2b .p2 .loop rfl rfl rfl xs
        (run.reverse ++ acc) false
      obtain ⟨v', htail⟩ := ih (run.reverse ++ (run.reverse ++ acc)) false (by simp at hB; omega)
      have hrun : RunLe (descProg false) ((b :: xs).length * (6 * B + 12) + 1) _ _ :=
        (((s0.trans h1).trans h2).le le_rfl |>.trans htail).mono (by
          simp only [List.length_cons, Nat.succ_mul] at hB ⊢; omega)
      exact ⟨v', by simpa only [descRuns, Bool.false_eq_true, ↓reduceIte, run, List.length_cons,
        List.reverse_append, List.append_assoc] using hrun⟩
    | true =>
      have h2 := descCopyPush_run true .c2a .c2b .p2 .c3a rfl rfl rfl xs (run.reverse ++ acc) false
      have h3 := descCopyPush_run true .c3a .c3b .p3 .loop rfl rfl rfl xs
        (run.reverse ++ (run.reverse ++ acc)) false
      obtain ⟨v', htail⟩ := ih (run.reverse ++ (run.reverse ++ (run.reverse ++ acc))) false
        (by simp at hB; omega)
      have hrun : RunLe (descProg true) ((b :: xs).length * (6 * B + 12) + 1) _ _ :=
        ((((s0.trans h1).trans h2).trans h3).le le_rfl |>.trans htail).mono (by
          simp only [List.length_cons, Nat.succ_mul] at hB ⊢; omega)
      exact ⟨v', by simpa only [descRuns, ↓reduceIte, run, List.length_cons,
        List.reverse_append, List.append_assoc] using hrun⟩

theorem isPolyTime_descRuns (triple : Bool) :
    IsPolyTime (fun xs : List Bool => descRuns triple xs.length) := by
  let comp : Host.Comp := {
    K := DescK, Γ := fun _ => Bool, L := DescLab, prog := descProg triple,
    ks := [.cur, .scratch, .revOut, .out], ks_nodup := by decide,
    mem_ks := fun k => by cases k <;> decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := .cur) (cO := .out)
    (gX := id) (start := .loop) (done := .done) (Equiv.refl Bool)
    (fun xs : List Bool => descRuns triple xs.length)
    (Polynomial.C 15 * (Polynomial.X + 1) ^ 2) rfl
  intro xs
  have hinit : update (fun _ : DescK => ([] : List Bool)) .cur (xs.map id) =
      descSt xs [] [] := by funext k; cases k <;> simp [descSt]
  rw [hinit]
  obtain ⟨v1, hlp⟩ := descLoop_run triple xs.length xs [] false le_rfl
  simp only [List.append_nil] at hlp
  let res := descRuns triple xs.length
  obtain ⟨v2, hrev⟩ := moveB_up (M := descProg triple) (a := DescK.revOut) (b := .out)
    (self := .rev) (next := .done) rfl (by decide) v1 (descSt [] res.reverse [])
  simp only [descSt, List.length_reverse] at hrev
  have hreslen := descRuns_length_le triple xs.length
  refine ⟨v2, _, (hlp.trans (hrev.le le_rfl)).mono (by simp; nlinarith), ?_⟩
  simp [res, Equiv.refl]

-- ============================================================================
-- Component 5: Rectangular `(v, e, (e + 1) % m)` unary grid (`GridVE`)
-- ============================================================================

@[expose] def gridVERow (v m : ℕ) : List Bool :=
  (List.range m).flatMap fun e =>
    List.replicate v true ++ false ::
    List.replicate e true ++ false ::
    List.replicate ((e + 1) % m) true ++ [false]

@[expose] def gridVE (n m : ℕ) : List Bool :=
  (List.range n).flatMap fun v => gridVERow v m

private def gridVEFn (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (ns, ms) => gridVE ns.length ms.length

private def gridVEInner (v e : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    List.replicate v true ++ false ::
    List.replicate e true ++ false ::
    List.replicate (if k = 0 then 0 else e + 1) true ++ false ::
    gridVEInner v (e + 1) k

private theorem gridVEInner_eq (v m : ℕ) :
    ∀ k e : ℕ, e + k = m →
      gridVEInner v e k = ((List.range k).map (e + ·)).flatMap fun j =>
        List.replicate v true ++ false ::
        List.replicate j true ++ false ::
        List.replicate ((j + 1) % m) true ++ [false] := by
  intro k; induction k with
  | zero => intro e _; simp [gridVEInner]
  | succ k ih =>
    intro e he
    have hmod : (e + 1) % m = if k = 0 then 0 else e + 1 := by
      split_ifs with hk
      · subst hk; rw [← he, Nat.add_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hrange : (List.range (k + 1)).map (e + ·) = e :: (List.range k).map ((e + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; omega
    rw [hrange, List.flatMap_cons, gridVEInner, ih (e + 1) (by omega), hmod]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem gridVEInner_zero (v m : ℕ) : gridVEInner v 0 m = gridVERow v m := by
  rw [gridVEInner_eq v m m 0 (Nat.zero_add m)]; simp [gridVERow]

private theorem gridVE_length_le (n m : ℕ) :
    (gridVE n m).length ≤ n * m * (n + 2 * m + 3) := by
  have hrow : ∀ v < n, (gridVERow v m).length ≤ m * (n + 2 * m + 3) := fun v hv => by
    have haux : ∀ k ≤ m, ((List.range k).flatMap fun e =>
        List.replicate v true ++ false :: List.replicate e true ++ false ::
        List.replicate ((e + 1) % m) true ++ [false]).length ≤ k * (n + 2 * m + 3) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have h1 := ih (by omega)
        have hmod : (k + 1) % m ≤ m := Nat.le_of_lt (Nat.mod_lt _ (by omega))
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        nlinarith
    exact haux m le_rfl
  have haux : ∀ k ≤ n, ((List.range k).flatMap fun v => gridVERow v m).length ≤
      k * m * (n + 2 * m + 3) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      have h1 := ih (by omega); have h2 := hrow k (by omega); nlinarith
  exact haux n le_rfl

private inductive GridK | inp | vRem | vCnt | eRem | eCnt | tmp | revOut | out
  deriving DecidableEq

private instance instFintypeGridK : Fintype GridK :=
  Fintype.ofList [.inp, .vRem, .vCnt, .eRem, .eCnt, .tmp, .revOut, .out]
    (by intro k; cases k <;> decide)

private inductive GridLab
  | rN | mM | vLoop | eLoop
  | cpV1 | cpV2 | pV | cpE1 | cpE2 | pE | chkLast | cpN1 | cpN2 | pN1 | pN | incE
  | rstE | incV | rev | done
  deriving DecidableEq

private instance instFintypeGridLab : Fintype GridLab :=
  Fintype.ofList [.rN, .mM, .vLoop, .eLoop, .cpV1, .cpV2, .pV, .cpE1, .cpE2, .pE,
    .chkLast, .cpN1, .cpN2, .pN1, .pN, .incE, .rstE, .incV, .rev, .done]
    (by intro l; cases l <;> decide)

private def gridProg : GridLab → TM2.Stmt (fun _ : GridK => Bool) GridLab Bool
  | .rN => FramedCNF.Block.read .inp .vRem some id .rN .mM .done
  | .mM => moveB .inp .eRem some id .mM .vLoop
  | .vLoop =>
      .peek .vRem (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .vRem (fun _ _ => false) (.goto fun _ => .eLoop)
  | .eLoop =>
      .peek .eRem (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rstE) <|
        .pop .eRem (fun _ _ => false) (.goto fun _ => .cpV1)
  | .cpV1 => moveB .vCnt .tmp some id .cpV1 .cpV2
  | .cpV2 => splitB .tmp .vCnt .revOut some id (fun _ => true) .cpV2 .pV
  | .pV => .push .revOut (fun _ => false) (.goto fun _ => .cpE1)
  | .cpE1 => moveB .eCnt .tmp some id .cpE1 .cpE2
  | .cpE2 => splitB .tmp .eCnt .revOut some id (fun _ => true) .cpE2 .pE
  | .pE => .push .revOut (fun _ => false) (.goto fun _ => .chkLast)
  | .chkLast =>
      .peek .eRem (fun _ o => o.isNone) <| .branch id (.goto fun _ => .pN) (.goto fun _ => .cpN1)
  | .cpN1 => moveB .eCnt .tmp some id .cpN1 .cpN2
  | .cpN2 => splitB .tmp .eCnt .revOut some id (fun _ => true) .cpN2 .pN1
  | .pN1 => .push .revOut (fun _ => true) (.goto fun _ => .pN)
  | .pN => .push .revOut (fun _ => false) (.goto fun _ => .incE)
  | .incE => .push .eCnt (fun _ => true) (.goto fun _ => .eLoop)
  | .rstE => moveB .eCnt .eRem some id .rstE .incV
  | .incV => .push .vCnt (fun _ => true) (.goto fun _ => .vLoop)
  | .rev => moveB .revOut .out some id .rev .done
  | .done => .halt

private def gridSt (inp vRem vCnt eRem eCnt revOut out : List Bool) : GridK → List Bool
  | .inp => inp | .vRem => vRem | .vCnt => vCnt | .eRem => eRem | .eCnt => eCnt
  | .tmp => [] | .revOut => revOut | .out => out

private theorem gridELoop_run (B : ℕ) (vRem vCnt : List Bool) (eRem : List Bool) :
    ∀ (eCnt acc : List Bool) (v : Bool), vCnt.length ≤ B → eCnt.length + eRem.length ≤ B →
      ∃ v' eCnt', eCnt'.length = eCnt.length + eRem.length ∧
        RunLe gridProg (eRem.length * (6 * B + 15) + 1)
          ⟨some .eLoop, v, gridSt [] vRem vCnt eRem eCnt acc []⟩
          ⟨some .rstE, v', gridSt [] vRem vCnt [] eCnt'
            ((gridVEInner vCnt.length eCnt.length eRem.length).reverse ++ acc) []⟩ := by
  have hUpR : ∀ er ec a a', update (gridSt [] vRem vCnt er ec a []) .revOut a' =
      gridSt [] vRem vCnt er ec a' [] := by intro er ec a a'; funext k; cases k <;> rfl
  induction eRem with
  | nil =>
    intro eCnt acc v _ _
    exact ⟨true, eCnt, by simp, (Run.single (by
      simp [gridProg, TM2.stepAux, gridSt, gridVEInner])).le (by simp)⟩
  | cons b eRem ih =>
    intro eCnt acc v hvB heB
    have s0 : Run gridProg 1 ⟨some .eLoop, v, gridSt [] vRem vCnt (b :: eRem) eCnt acc []⟩
        ⟨some .cpV1, false, gridSt [] vRem vCnt eRem eCnt acc []⟩ := by
      apply Run.single
      have he : update (gridSt [] vRem vCnt (b :: eRem) eCnt acc []) .eRem eRem =
          gridSt [] vRem vCnt eRem eCnt acc [] := by funext k; cases k <;> rfl
      simpa [gridProg, TM2.stepAux, gridSt] using congrArg (TM2.Cfg.mk (some GridLab.cpV1) false) he
    have hcpV := copyB_up (M := gridProg) (a := GridK.vCnt) (b := .revOut) (t := .tmp)
      (gb := fun _ => true) (first := .cpV1) (second := .cpV2) (next := .pV)
      rfl rfl (by decide) (by decide) (by decide) false (gridSt [] vRem vCnt eRem eCnt acc []) rfl
    simp only [gridSt, List.map_const', hUpR] at hcpV
    let acc1 := false :: (List.replicate vCnt.length true ++ acc)
    have spV := push_step (M := gridProg) (b := GridK.revOut) (c := false) (self := .pV)
      (next := .cpE1) rfl false
      (gridSt [] vRem vCnt eRem eCnt (List.replicate vCnt.length true ++ acc) [])
    simp only [gridSt, hUpR] at spV
    have hcpE := copyB_up (M := gridProg) (a := GridK.eCnt) (b := .revOut) (t := .tmp)
      (gb := fun _ => true) (first := .cpE1) (second := .cpE2) (next := .pE)
      rfl rfl (by decide) (by decide) (by decide) false (gridSt [] vRem vCnt eRem eCnt acc1 []) rfl
    simp only [gridSt, List.map_const', hUpR] at hcpE
    let acc2 := false :: (List.replicate eCnt.length true ++ acc1)
    have spE := push_step (M := gridProg) (b := GridK.revOut) (c := false) (self := .pE)
      (next := .chkLast) rfl false
      (gridSt [] vRem vCnt eRem eCnt (List.replicate eCnt.length true ++ acc1) [])
    simp only [gridSt, hUpR] at spE
    let nxt := if eRem.length = 0 then 0 else eCnt.length + 1
    let acc3 := List.replicate nxt true ++ acc2
    have hchk : ∃ w, RunLe gridProg (2 * eCnt.length + 5)
        ⟨some .chkLast, false, gridSt [] vRem vCnt eRem eCnt acc2 []⟩
        ⟨some .pN, w, gridSt [] vRem vCnt eRem eCnt acc3 []⟩ := by
      cases eRem with
      | nil =>
        exact ⟨true, (Run.single (by
          simp [gridProg, TM2.stepAux, gridSt, acc3, nxt])).le (by omega)⟩
      | cons c cs =>
        have sc : Run gridProg 1 ⟨some .chkLast, false, gridSt [] vRem vCnt (c :: cs) eCnt acc2 []⟩
            ⟨some .cpN1, false, gridSt [] vRem vCnt (c :: cs) eCnt acc2 []⟩ :=
          Run.single (by simp [gridProg, TM2.stepAux, gridSt])
        have hcpN := copyB_up (M := gridProg) (a := GridK.eCnt) (b := .revOut) (t := .tmp)
          (gb := fun _ => true) (first := .cpN1) (second := .cpN2) (next := .pN1)
          rfl rfl (by decide) (by decide) (by decide) false
          (gridSt [] vRem vCnt (c :: cs) eCnt acc2 []) rfl
        simp only [gridSt, List.map_const', hUpR] at hcpN
        have sp1 := push_step (M := gridProg) (b := GridK.revOut) (c := true) (self := .pN1)
          (next := .pN) rfl false
          (gridSt [] vRem vCnt (c :: cs) eCnt (List.replicate eCnt.length true ++ acc2) [])
        have hacc3 : true :: (List.replicate eCnt.length true ++ acc2) = acc3 := by
          simp [acc3, nxt, List.replicate_succ]
        simp only [gridSt, hUpR, hacc3] at sp1
        exact ⟨false, ((sc.trans hcpN).trans sp1).le (by omega)⟩
    obtain ⟨w, hchk⟩ := hchk
    let acc4 := false :: acc3
    have spN := push_step (M := gridProg) (b := GridK.revOut) (c := false) (self := .pN)
      (next := .incE) rfl w (gridSt [] vRem vCnt eRem eCnt acc3 [])
    simp only [gridSt, hUpR] at spN
    have sincE := push_step (M := gridProg) (b := GridK.eCnt) (c := true) (self := .incE)
      (next := .eLoop) rfl w (gridSt [] vRem vCnt eRem eCnt acc4 [])
    have hUpE : update (gridSt [] vRem vCnt eRem eCnt acc4 []) .eCnt (true :: eCnt) =
        gridSt [] vRem vCnt eRem (true :: eCnt) acc4 [] := by funext k; cases k <;> rfl
    simp only [gridSt, hUpE] at sincE
    obtain ⟨v', eCnt', hlen', htail⟩ := ih (true :: eCnt) acc4 w hvB (by simp at heB ⊢; omega)
    have hpre := (((s0.trans hcpV).trans spV).trans hcpE).trans spE
    have hrun : RunLe gridProg ((b :: eRem).length * (6 * B + 15) + 1) _ _ :=
      (((hpre.le le_rfl).trans hchk).trans ((spN.trans sincE).le le_rfl) |>.trans htail).mono (by
        simp only [List.length_cons, Nat.succ_mul] at heB ⊢; nlinarith)
    have hacc4 : (gridVEInner vCnt.length (true :: eCnt).length eRem.length).reverse ++ acc4 =
        (gridVEInner vCnt.length eCnt.length (b :: eRem).length).reverse ++ acc := by
      simp only [gridVEInner, List.length_cons, acc4, acc3, acc2, acc1, nxt,
        List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hacc4] at hrun
    exact ⟨v', eCnt', by simp at hlen' ⊢; omega, hrun⟩

private theorem gridVLoop_run (B m : ℕ) (vRem : List Bool) :
    ∀ (vCnt eRem acc : List Bool) (v : Bool),
      vCnt.length + vRem.length ≤ B → eRem.length = m → m ≤ B →
      ∃ v' vCnt' eRem',
        RunLe gridProg (vRem.length * (m * (6 * B + 15) + B + 5) + 1)
          ⟨some .vLoop, v, gridSt [] vRem vCnt eRem [] acc []⟩
          ⟨some .rev, v', gridSt [] [] vCnt' eRem' []
            ((((List.range vRem.length).map (vCnt.length + ·)).flatMap fun j =>
              gridVERow j m).reverse ++ acc) []⟩ := by
  induction vRem with
  | nil =>
    intro vCnt eRem acc v _ _ _
    exact ⟨true, vCnt, eRem, (Run.single (by simp [gridProg, TM2.stepAux, gridSt])).le (by simp)⟩
  | cons b vRem ih =>
    intro vCnt eRem acc v hvB hm hmB
    have s0 : Run gridProg 1 ⟨some .vLoop, v, gridSt [] (b :: vRem) vCnt eRem [] acc []⟩
        ⟨some .eLoop, false, gridSt [] vRem vCnt eRem [] acc []⟩ := by
      apply Run.single
      have he : update (gridSt [] (b :: vRem) vCnt eRem [] acc []) .vRem vRem =
          gridSt [] vRem vCnt eRem [] acc [] := by funext k; cases k <;> rfl
      simpa [gridProg, TM2.stepAux, gridSt] using
        congrArg (TM2.Cfg.mk (some GridLab.eLoop) false) he
    obtain ⟨w1, eCnt', heCnt', hel⟩ := gridELoop_run B vRem vCnt eRem [] acc false
      (by simp at hvB; omega) (by simp [hm, hmB])
    simp only [List.length_nil, hm, gridVEInner_zero, Nat.zero_add] at hel heCnt'
    obtain ⟨w2, hrst⟩ := moveB_up (M := gridProg) (a := GridK.eCnt) (b := .eRem)
      (self := .rstE) (next := .incV) rfl (by decide) w1
      (gridSt [] vRem vCnt [] eCnt' ((gridVERow vCnt.length m).reverse ++ acc) [])
    have hS1 : update (update (gridSt [] vRem vCnt [] eCnt'
        ((gridVERow vCnt.length m).reverse ++ acc) []) .eCnt []) .eRem (eCnt'.reverse ++ []) =
        gridSt [] vRem vCnt eCnt'.reverse [] ((gridVERow vCnt.length m).reverse ++ acc) [] := by
      funext k; cases k <;> simp [gridSt]
    simp only [gridSt] at hrst; rw [hS1] at hrst
    have sincV := push_step (M := gridProg) (b := GridK.vCnt) (c := true) (self := .incV)
      (next := .vLoop) rfl w2
      (gridSt [] vRem vCnt eCnt'.reverse [] ((gridVERow vCnt.length m).reverse ++ acc) [])
    have hUpV : update (gridSt [] vRem vCnt eCnt'.reverse []
        ((gridVERow vCnt.length m).reverse ++ acc) []) .vCnt (true :: vCnt) =
        gridSt [] vRem (true :: vCnt) eCnt'.reverse []
        ((gridVERow vCnt.length m).reverse ++ acc) [] := by funext k; cases k <;> rfl
    simp only [gridSt, hUpV] at sincV
    obtain ⟨v', vCnt', eRem', htail⟩ := ih (true :: vCnt) eCnt'.reverse
      ((gridVERow vCnt.length m).reverse ++ acc) w2 (by simp at hvB ⊢; omega)
      (by simp [heCnt']) hmB
    have hrun : RunLe gridProg ((b :: vRem).length * (m * (6 * B + 15) + B + 5) + 1) _ _ :=
      ((((s0.le le_rfl).trans hel).trans ((hrst.trans sincV).le le_rfl)).trans htail).mono (by
        simp only [List.length_cons, Nat.succ_mul] at heCnt' ⊢; nlinarith)
    have hrange : ((List.range (b :: vRem).length).map (vCnt.length + ·)).flatMap
        (fun j => gridVERow j m) =
        gridVERow vCnt.length m ++
          ((List.range vRem.length).map ((true :: vCnt).length + ·)).flatMap
            (fun j => gridVERow j m) := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.flatMap_cons, Nat.add_zero]
      congr 2; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; simp; omega
    have hacc : (((List.range vRem.length).map ((true :: vCnt).length + ·)).flatMap
        (fun j => gridVERow j m)).reverse ++ ((gridVERow vCnt.length m).reverse ++ acc) =
        (((List.range (b :: vRem).length).map (vCnt.length + ·)).flatMap
          (fun j => gridVERow j m)).reverse ++ acc := by
      rw [hrange, List.reverse_append, List.append_assoc]
    rw [hacc] at hrun
    exact ⟨v', vCnt', eRem', hrun⟩

private theorem isPolyTime_gridVEFn : IsPolyTime gridVEFn := by
  let comp : Host.Comp := {
    K := GridK, Γ := fun _ => Bool, L := GridLab, prog := gridProg,
    ks := [.inp, .vRem, .vCnt, .eRem, .eCnt, .tmp, .revOut, .out],
    ks_nodup := by decide, mem_ks := fun k => by cases k <;> decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out)
    (gX := id) (start := .rN) (done := .done) (Equiv.refl Bool) gridVEFn
    (Polynomial.C 30 * (Polynomial.X + 1) ^ 3) rfl
  intro x
  have hinit : update (fun _ : GridK => ([] : List Bool)) .inp (x.map id) =
      gridSt x [] [] [] [] [] [] := by funext k; cases k <;> simp [gridSt]
  rw [hinit]
  have hpoly : (Polynomial.C 30 * (Polynomial.X + 1) ^ 3).eval x.length =
      30 * (x.length + 1) ^ 3 := by simp
  rw [hpoly]
  cases hu : undelimit x with
  | none =>
    obtain ⟨v', S', hr, hfr⟩ := blockRead_none_frame (M := gridProg) (a := GridK.inp)
      (b := .vRem) (self := .rN) (good := .mM) (bad := .done) rfl (by decide) x false
      (gridSt x [] [] [] [] [] []) rfl hu
    exact ⟨v', S', hr.mono (by nlinarith [sq_nonneg x.length]),
      by simp [gridVEFn, hu, hfr .out (by decide) (by decide), gridSt]⟩
  | some p =>
    obtain ⟨ns, ms⟩ := p
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    have hlen : x.length = 2 * ns.length + 1 + ms.length := by
      rw [hx, List.length_append, length_delimit]
    have hrN := blockDelimit_up (M := gridProg) (a := GridK.inp) (b := .vRem)
      (self := .rN) (good := .mM) (bad := .done) rfl (by decide) ns ms false
      (gridSt x [] [] [] [] [] []) hx
    have hS1 : update (update (gridSt x [] [] [] [] [] []) .inp ms) .vRem (ns.reverse ++ []) =
        gridSt ms ns.reverse [] [] [] [] [] := by funext k; cases k <;> simp [gridSt]
    simp only [gridSt] at hrN; rw [hS1] at hrN
    obtain ⟨w1, hmM⟩ := moveB_up (M := gridProg) (a := GridK.inp) (b := .eRem)
      (self := .mM) (next := .vLoop) rfl (by decide) false (gridSt ms ns.reverse [] [] [] [] [])
    have hS2 : update (update (gridSt ms ns.reverse [] [] [] [] []) .inp []) .eRem
        (ms.reverse ++ []) = gridSt [] ns.reverse [] ms.reverse [] [] [] := by
      funext k; cases k <;> simp [gridSt]
    simp only [gridSt] at hmM; rw [hS2] at hmM
    obtain ⟨w2, vCnt', eRem', hvl⟩ := gridVLoop_run x.length ms.length ns.reverse
      [] ms.reverse [] w1 (by simp; omega) (by simp) (by omega)
    simp only [List.length_nil, List.length_reverse, Nat.zero_add, List.map_id',
      List.append_nil] at hvl
    let res := gridVE ns.length ms.length
    obtain ⟨w3, hrev⟩ := moveB_up (M := gridProg) (a := GridK.revOut) (b := .out)
      (self := .rev) (next := .done) rfl (by decide) w2
      (gridSt [] [] vCnt' eRem' [] res.reverse [])
    simp only [gridSt, List.length_reverse] at hrev
    have hreslen := gridVE_length_le ns.length ms.length
    have hnsle : ns.length ≤ x.length := by omega
    have hmsle : ms.length ≤ x.length := by omega
    have h1 : ns.length * (ms.length * (6 * x.length + 15) + x.length + 5) ≤
        x.length * (x.length * (6 * x.length + 15) + x.length + 5) :=
      Nat.mul_le_mul hnsle (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ hmsle) _) _)
    have h2 : ns.length * ms.length * (ns.length + 2 * ms.length + 3) ≤
        x.length * x.length * (3 * x.length + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul hnsle hmsle) (by omega)
    refine ⟨w3, _, (((hrN.trans hmM).le le_rfl |>.trans hvl).trans (hrev.le le_rfl)).mono
      (by nlinarith), ?_⟩
    simp [gridVEFn, hu, res, Equiv.refl]

theorem polyGridVE {fn fm : List Bool → List Bool}
    (hn : IsPolyTime fn) (hm : IsPolyTime fm) :
    IsPolyTime (fun x => gridVE (fn x).length (fm x).length) := by
  have hpack := polyAppend (hn.comp polyDelimit) hm
  have hcomp := hpack.comp isPolyTime_gridVEFn
  have heq : gridVEFn ∘ (fun x => (delimit ∘ fn) x ++ fm x) =
      fun x => gridVE (fn x).length (fm x).length := by
    funext x; simp [Function.comp_apply, gridVEFn]
  rwa [heq] at hcomp

-- ============================================================================
-- Component 6: Edge-comparing port grid on `encodeE n es` (`PortGrid`)
-- ============================================================================

@[expose] def portRecord (v e u w : ℕ) : List Bool :=
  let (tag, d) :=
    if v = u then (0, 0) else if v = w then (1, 0) else (2, dummyRank u w v)
  List.replicate v true ++ false ::
  List.replicate e true ++ false ::
  List.replicate tag true ++ false ::
  List.replicate d true ++ [false]

private def portRowAux (v e : ℕ) : List Bool → List Bool
  | [] => []
  | b :: r =>
    match h1 : readUnaryLength (b :: r) with
    | none => []
    | some (u, r1) =>
      match h2 : readUnaryLength r1 with
      | none => []
      | some (w, r2) =>
        have : r2.length < (b :: r).length :=
          (length_lt_of_readUnaryLength h2).trans (length_lt_of_readUnaryLength h1)
        portRecord v e u w ++ portRowAux v (e + 1) r2
termination_by xs => xs.length
decreasing_by exact this

def portGridFn (x : List Bool) : List Bool :=
  match readUnaryLength x with
  | none => []
  | some (n, eb) => (List.range n).flatMap fun v => portRowAux v 0 eb

private theorem portRowAux_cons_none (v e : ℕ) (b : Bool) (r : List Bool)
    (h1 : readUnaryLength (b :: r) = none) : portRowAux v e (b :: r) = [] := by
  rw [portRowAux]; split
  · rfl
  · rename_i u r1 heq; rw [h1] at heq; cases heq

private theorem portRowAux_cons_some_none (v e : ℕ) (b : Bool) (r : List Bool)
    (u : ℕ) (r1 : List Bool) (h1 : readUnaryLength (b :: r) = some (u, r1))
    (h2 : readUnaryLength r1 = none) : portRowAux v e (b :: r) = [] := by
  rw [portRowAux]; split
  · simp_all
  · rename_i u' r1' heq
    rw [h1] at heq; cases heq
    split
    · rfl
    · simp_all

private theorem portRowAux_cons_some_some (v e : ℕ) (b : Bool) (r : List Bool)
    (u : ℕ) (r1 : List Bool) (w : ℕ) (r2 : List Bool)
    (h1 : readUnaryLength (b :: r) = some (u, r1)) (h2 : readUnaryLength r1 = some (w, r2)) :
    portRowAux v e (b :: r) = portRecord v e u w ++ portRowAux v (e + 1) r2 := by
  rw [portRowAux]; split
  · simp_all
  · rename_i u' r1' heq
    rw [h1] at heq; cases heq
    split
    · simp_all
    · rename_i w' r2' heq2; rw [h2] at heq2; cases heq2; rfl

private theorem portRowAux_edgeBits (v : ℕ) (es : List (ℕ × ℕ)) :
    ∀ e : ℕ, portRowAux v e (edgeBits es) =
      (List.range es.length).flatMap fun k =>
        let uv := es.getD k (0, 0)
        portRecord v (e + k) uv.1 uv.2 := by
  induction es with
  | nil => intro e; simp [edgeBits, portRowAux]
  | cons uv es ih =>
    intro e
    have heb : edgeBits (uv :: es) =
        List.replicate uv.1 true ++ false ::
        (List.replicate uv.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    have hne : edgeBits (uv :: es) ≠ [] := by
      rw [heb]; cases uv.1 <;> simp [List.replicate_succ]
    cases hx : edgeBits (uv :: es) with
    | nil => exact absurd hx hne
    | cons b r =>
      have h1 : readUnaryLength (b :: r) =
          some (uv.1, List.replicate uv.2 true ++ false :: edgeBits es) := by
        rw [← hx, heb, readUnaryLength_replicate]
      have h2 : readUnaryLength (List.replicate uv.2 true ++ false :: edgeBits es) =
          some (uv.2, edgeBits es) := readUnaryLength_replicate uv.2 (edgeBits es)
      rw [portRowAux_cons_some_some _ _ _ _ _ _ _ _ h1 h2,
        ih (e + 1), List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      simp only [List.getD_cons_zero, Nat.add_zero]
      congr 1; apply List.flatMap_congr; intro k _
      simp only [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k]

theorem portGridFn_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    portGridFn (encodeE n es) =
      (List.range n).flatMap fun v =>
        (List.range es.length).flatMap fun e =>
          let uv := es.getD e (0, 0)
          portRecord v e uv.1 uv.2 := by
  have he : encodeE n es = List.replicate n true ++ false :: edgeBits es := rfl
  simp only [portGridFn, he, readUnaryLength_replicate]
  apply List.flatMap_congr; intro v _
  simpa using portRowAux_edgeBits v es 0

private theorem portRowAux_length_le (v B : ℕ) (hv : v ≤ B) :
    ∀ (eb : List Bool) (e : ℕ), e + eb.length ≤ B →
      (portRowAux v e eb).length ≤ eb.length * (3 * B + 6) := by
  intro eb e
  induction e, eb using portRowAux.induct with
  | case1 e => intro _; simp [portRowAux]
  | case2 e b r h1 => intro _; rw [portRowAux_cons_none _ _ _ _ h1]; simp
  | case3 e b r u r1 h1 h2 => intro _; rw [portRowAux_cons_some_none _ _ _ _ _ _ h1 h2]; simp
  | case4 e b r u r1 h1 w r2 h2 _ ih =>
    intro hB
    have l1 := congrArg List.length ((readUnaryLength_eq_some_iff _ _ _).1 h1)
    have l2 := congrArg List.length ((readUnaryLength_eq_some_iff _ _ _).1 h2)
    simp only [List.length_append, List.length_replicate, List.length_cons] at l1 l2
    rw [portRowAux_cons_some_some _ _ _ _ _ _ _ _ h1 h2, List.length_append]
    have heB : e ≤ B := by simp only [List.length_cons] at hB; omega
    have hrec : (portRecord v e u w).length ≤ 3 * B + 6 := by
      unfold portRecord dummyRank
      split_ifs <;> (simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]; omega)
    have htail := ih (by simp only [List.length_cons] at hB; omega)
    have hstep : r2.length + 1 ≤ (b :: r).length := by simp only [List.length_cons]; omega
    nlinarith

private inductive PortK
  | inp | vRem | vCnt | edgesBak | eCnt | uBuf | wBuf | vTmp | revOut | out
  deriving DecidableEq

private instance instFintypePortK : Fintype PortK :=
  Fintype.ofList [.inp, .vRem, .vCnt, .edgesBak, .eCnt, .uBuf, .wBuf, .vTmp, .revOut, .out]
    (by intro k; cases k <;> decide)

private inductive PortLab
  | readN | vLoop | eLoop | readU | readW
  | cmpU | drU | rsU (c : Fin 3) | drW0
  | cmpW (uLt : Bool) | drW (uLt : Bool) | rsW (m : Fin 5)
  | emV1 (m : Fin 5) | emV2 (m : Fin 5) | emVp (m : Fin 5)
  | emE1 (m : Fin 5) | emE2 (m : Fin 5) | emEp (m : Fin 5)
  | emTag (m : Fin 5)
  | emD1 (m : Fin 5) | emD2 (m : Fin 5) | emDp1 (m : Fin 5) | emDp2 (m : Fin 5) | emDf
  | incE | clnRow | rstEd | incV | rev | done
  deriving DecidableEq

private instance instFintypePortLab : Fintype PortLab :=
  Fintype.ofList ([.readN, .vLoop, .eLoop, .readU, .readW, .cmpU, .drU, .drW0,
      .incE, .clnRow, .rstEd, .incV, .rev, .done, .emDf] ++
    ([0, 1, 2] : List (Fin 3)).map .rsU ++
    ([false, true] : List Bool).map .cmpW ++
    ([false, true] : List Bool).map .drW ++
    ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap fun m =>
      [.rsW m, .emV1 m, .emV2 m, .emVp m, .emE1 m, .emE2 m, .emEp m,
       .emTag m, .emD1 m, .emD2 m, .emDp1 m, .emDp2 m])
    (by
      intro l; cases l with
      | rsU c => fin_cases c <;> decide
      | cmpW b | drW b => cases b <;> decide
      | rsW m | emV1 m | emV2 m | emVp m | emE1 m | emE2 m | emEp m
      | emTag m | emD1 m | emD2 m | emDp1 m | emDp2 m => fin_cases m <;> decide
      | _ => decide)

private def popTrueStmt (k : PortK) (next : PortLab) :
    TM2.Stmt (fun _ : PortK => Bool) PortLab Bool :=
  .peek k (fun _ o => o == some true) <| .branch id
    (.pop k (fun _ _ => false) (.goto fun _ => next)) (.goto fun _ => next)

private def portProg : PortLab → TM2.Stmt (fun _ : PortK => Bool) PortLab Bool
  | .readN =>
      .peek .inp (fun _ o => o.isNone) <| .branch id (.goto fun _ => .done) <|
        .pop .inp (fun _ o => o.getD false) <| .branch id
          (.push .vRem (fun _ => true) (.goto fun _ => .readN)) (.goto fun _ => .vLoop)
  | .vLoop =>
      .peek .vRem (fun _ o => o.isNone) <| .branch id (.goto fun _ => .rev) <|
        .pop .vRem (fun _ _ => false) (.goto fun _ => .eLoop)
  | .eLoop =>
      .peek .inp (fun _ o => o.isNone) <|
        .branch id (.goto fun _ => .clnRow) (.goto fun _ => .readU)
  | .readU =>
      .peek .inp (fun _ o => o.isNone) <| .branch id (.goto fun _ => .clnRow) <|
        .pop .inp (fun _ o => o.getD false) <| .branch id
          (.push .edgesBak (fun _ => true) <| .push .uBuf (fun _ => true) <| .goto fun _ => .readU)
          (.push .edgesBak (fun _ => false) <| .goto fun _ => .readW)
  | .readW =>
      .peek .inp (fun _ o => o.isNone) <| .branch id (.goto fun _ => .clnRow) <|
        .pop .inp (fun _ o => o.getD false) <| .branch id
          (.push .edgesBak (fun _ => true) <| .push .wBuf (fun _ => true) <| .goto fun _ => .readW)
          (.push .edgesBak (fun _ => false) <| .goto fun _ => .cmpU)
  | .cmpU =>
      .peek .vCnt (fun _ o => o.isNone) <| .branch id
        (.peek .uBuf (fun _ o => o.isNone) <| .branch id
          (.goto fun _ => .rsU 0) (.goto fun _ => .drU))
        (.pop .vCnt (fun _ _ => false) <| .push .vTmp (fun _ => true) <|
          .peek .uBuf (fun _ o => o.isNone) <| .branch id
            (.goto fun _ => .rsU 2) (.pop .uBuf (fun _ _ => false) (.goto fun _ => .cmpU)))
  | .drU => cleanS [.uBuf] .drU (.rsU 1)
  | .rsU c => moveB .vTmp .vCnt some id (.rsU c)
      (match c with | 0 => .drW0 | 1 => .cmpW false | 2 => .cmpW true)
  | .drW0 => cleanS [.wBuf] .drW0 (.emV1 0)
  | .cmpW uLt =>
      .peek .vCnt (fun _ o => o.isNone) <| .branch id
        (.peek .wBuf (fun _ o => o.isNone) <| .branch id
          (.goto fun _ => .rsW 1) (.goto fun _ => .drW uLt))
        (.pop .vCnt (fun _ _ => false) <| .push .vTmp (fun _ => true) <|
          .peek .wBuf (fun _ o => o.isNone) <| .branch id
            (.goto fun _ => .rsW (if uLt then 4 else 3))
            (.pop .wBuf (fun _ _ => false) (.goto fun _ => .cmpW uLt)))
  | .drW uLt => cleanS [.wBuf] (.drW uLt) (.rsW (if uLt then 3 else 2))
  | .rsW m => moveB .vTmp .vCnt some id (.rsW m) (.emV1 m)
  | .emV1 m => moveB .vCnt .vTmp some id (.emV1 m) (.emV2 m)
  | .emV2 m => splitB .vTmp .vCnt .revOut some id (fun _ => true) (.emV2 m) (.emVp m)
  | .emVp m => .push .revOut (fun _ => false) (.goto fun _ => .emE1 m)
  | .emE1 m => moveB .eCnt .vTmp some id (.emE1 m) (.emE2 m)
  | .emE2 m => splitB .vTmp .eCnt .revOut some id (fun _ => true) (.emE2 m) (.emEp m)
  | .emEp m => .push .revOut (fun _ => false) (.goto fun _ => .emTag m)
  | .emTag m =>
      match m with
      | 0 => .push .revOut (fun _ => false) (.goto fun _ => .emDf)
      | 1 => .push .revOut (fun _ => true) <| .push .revOut (fun _ => false) <|
          .goto fun _ => .emDf
      | _ => .push .revOut (fun _ => true) <| .push .revOut (fun _ => true) <|
          .push .revOut (fun _ => false) <| .goto fun _ => .emD1 m
  | .emD1 m => moveB .vCnt .vTmp some id (.emD1 m) (.emD2 m)
  | .emD2 m => splitB .vTmp .vCnt .revOut some id (fun _ => true) (.emD2 m) (.emDp1 m)
  | .emDp1 m =>
      if m = 3 ∨ m = 4 then popTrueStmt .revOut (.emDp2 m) else .goto fun _ => .emDf
  | .emDp2 m =>
      if m = 4 then popTrueStmt .revOut .emDf else .goto fun _ => .emDf
  | .emDf => .push .revOut (fun _ => false) (.goto fun _ => .incE)
  | .incE => .push .eCnt (fun _ => true) (.goto fun _ => .eLoop)
  | .clnRow => cleanS [.eCnt, .uBuf, .wBuf, .vTmp] .clnRow .rstEd
  | .rstEd => moveB .edgesBak .inp some id .rstEd .incV
  | .incV => .push .vCnt (fun _ => true) (.goto fun _ => .vLoop)
  | .rev => moveB .revOut .out some id .rev .done
  | .done => .halt

private def portSt (inp vRem vCnt edgesBak eCnt uBuf wBuf vTmp revOut out : List Bool) :
    PortK → List Bool
  | .inp => inp | .vRem => vRem | .vCnt => vCnt | .edgesBak => edgesBak | .eCnt => eCnt
  | .uBuf => uBuf | .wBuf => wBuf | .vTmp => vTmp | .revOut => revOut | .out => out

-- Generic unary reader with backup stack for `.readU` and `.readW`.
private theorem portReadBak_some (dst : PortK) (self next : PortLab)
    (h1 : dst ≠ .inp ∧ dst ≠ .edgesBak)
    (hM : portProg self =
      .peek .inp (fun _ o => o.isNone) (.branch id (.goto fun _ => .clnRow)
        (.pop .inp (fun _ o => o.getD false) (.branch id
          (.push .edgesBak (fun _ => true) (.push dst (fun _ => true) (.goto fun _ => self)))
          (.push .edgesBak (fun _ => false) (.goto fun _ => next)))))) :
    ∀ (u : ℕ) (r : List Bool) (v : Bool) (S : PortK → List Bool),
      S .inp = List.replicate u true ++ false :: r →
      Run portProg (u + 1) ⟨some self, v, S⟩
        ⟨some next, false,
          update (update (update S .inp r) .edgesBak
            (false :: (List.replicate u true ++ S .edgesBak))) dst
            (List.replicate u true ++ S dst)⟩ := by
  intro u; induction u with
  | zero =>
    intro r v S hS
    apply Run.single
    have hE : update (update (update S .inp r) .edgesBak (false :: S .edgesBak)) dst (S dst) =
        update (update S .inp r) .edgesBak (false :: S .edgesBak) := by
      funext k; by_cases hkd : k = dst
      · subst hkd; simp [h1.1, h1.2]
      · simp [hkd]
    simp [hM, TM2.stepAux, hS, hE]
  | succ u ih =>
    intro r v S hS
    let S1 := update (update (update S .inp (List.replicate u true ++ false :: r))
      .edgesBak (true :: S .edgesBak)) dst (true :: S dst)
    have s1 : Run portProg 1 ⟨some self, v, S⟩ ⟨some self, true, S1⟩ := by
      apply Run.single
      simp [hM, TM2.stepAux, hS, S1, List.replicate_succ, show PortK.edgesBak ≠ .inp by decide,
        h1.1, h1.2]
    have hr := ih r true S1 (by simp [S1, h1.1.symm, show PortK.inp ≠ .edgesBak by decide])
    have hEnd : update (update (update S1 .inp r) .edgesBak
        (false :: (List.replicate u true ++ S1 .edgesBak))) dst
        (List.replicate u true ++ S1 dst) =
        update (update (update S .inp r) .edgesBak
          (false :: (List.replicate (u + 1) true ++ S .edgesBak))) dst
          (List.replicate (u + 1) true ++ S dst) := by
      funext k
      have hrep : ∀ xs : List Bool,
          List.replicate u true ++ true :: xs = List.replicate (u + 1) true ++ xs := fun xs => by
        rw [List.replicate_add]; simp
      by_cases hkd : k = dst
      · subst hkd; simp [S1, hrep]
      · by_cases hkb : k = .edgesBak
        · subst hkb; simp [S1, h1.2.symm, hrep]
        · by_cases hki : k = .inp
          · subst hki; simp [S1, hkd, hkb]
          · simp [S1, hkd, hkb, hki]
    rw [hEnd] at hr
    exact (s1.trans hr).of_eq (by omega)

private theorem portReadBak_none (dst : PortK) (self next : PortLab)
    (h1 : dst ≠ .inp ∧ dst ≠ .edgesBak)
    (hM : portProg self =
      .peek .inp (fun _ o => o.isNone) (.branch id (.goto fun _ => .clnRow)
        (.pop .inp (fun _ o => o.getD false) (.branch id
          (.push .edgesBak (fun _ => true) (.push dst (fun _ => true) (.goto fun _ => self)))
          (.push .edgesBak (fun _ => false) (.goto fun _ => next)))))) :
    ∀ (inp : List Bool) (v : Bool) (S : PortK → List Bool),
      S .inp = inp → readUnaryLength inp = none →
      ∃ dAcc, dAcc.length ≤ (S dst).length + inp.length ∧
        RunLe portProg (inp.length + 1) ⟨some self, v, S⟩
          ⟨some .clnRow, true,
            update (update (update S .inp []) .edgesBak
              (inp.reverse ++ S .edgesBak)) dst dAcc⟩ := by
  intro inp; induction inp with
  | nil =>
    intro v S hS _
    refine ⟨S dst, by simp, (Run.single ?_).le (by simp)⟩
    have hE : update (update (update S .inp []) .edgesBak (S .edgesBak)) dst (S dst) = S := by
      funext k
      by_cases hkd : k = dst
      · subst hkd; simp
      · by_cases hkb : k = .edgesBak
        · subst hkb; simp [hkd]
        · by_cases hki : k = .inp
          · subst hki; simp [hkd, hkb, hS]
          · simp [hkd, hkb, hki]
    simp [hM, TM2.stepAux, hS, hE]
  | cons b inp ih =>
    intro v S hS hn
    cases b with
    | false => simp [readUnaryLength] at hn
    | true =>
      have hn' : readUnaryLength inp = none := by simpa [readUnaryLength] using hn
      let S1 := update (update (update S .inp inp) .edgesBak (true :: S .edgesBak)) dst
        (true :: S dst)
      have s1 : Run portProg 1 ⟨some self, v, S⟩ ⟨some self, true, S1⟩ := by
        apply Run.single
        simp [hM, TM2.stepAux, hS, S1, show PortK.edgesBak ≠ .inp by decide, h1.1, h1.2]
      obtain ⟨dAcc, hlen, hr⟩ := ih true S1
        (by simp [S1, h1.1.symm, show PortK.inp ≠ .edgesBak by decide]) hn'
      have hEnd : update (update (update S1 .inp []) .edgesBak (inp.reverse ++ S1 .edgesBak)) dst
          dAcc = update (update (update S .inp []) .edgesBak ((true :: inp).reverse ++ S .edgesBak))
            dst dAcc := by
        funext k
        by_cases hkd : k = dst
        · subst hkd; simp
        · by_cases hkb : k = .edgesBak
          · subst hkb; simp [S1, h1.2.symm, List.reverse_cons, List.append_assoc]
          · by_cases hki : k = .inp
            · subst hki; simp [hkd, hkb]
            · simp [S1, hkd, hkb, hki]
      rw [hEnd] at hr
      exact ⟨dAcc, by simp [S1] at hlen ⊢; omega,
        ((s1.le le_rfl).trans hr).mono (by simp; omega)⟩

private theorem portEmit_run (m : Fin 5) (inp vRem eBak acc : List Bool) (vc ec : ℕ) (v : Bool) :
    let tag : ℕ := if m = 0 then 0 else if m = 1 then 1 else 2
    let d : ℕ :=
      if m = 0 ∨ m = 1 then 0 else if m = 2 then vc else if m = 3 then vc - 1 else vc - 2
    let recBits := List.replicate vc true ++ false :: List.replicate ec true ++ false ::
      List.replicate tag true ++ false :: List.replicate d true ++ [false]
    ∃ v', RunLe portProg (4 * vc + 2 * ec + 15)
      ⟨some (.emV1 m), v, portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
        [] [] [] acc []⟩
      ⟨some .eLoop, v', portSt inp vRem (List.replicate vc true) eBak (List.replicate (ec + 1) true)
        [] [] [] (recBits.reverse ++ acc) []⟩ := by
  intro tag d recBits
  have hUpR : ∀ a a', update (portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
      [] [] [] a []) .revOut a' =
      portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true) [] [] [] a' [] := by
    intro a a'; funext k; cases k <;> rfl
  have hcpV := copyB_up (M := portProg) (a := PortK.vCnt) (b := .revOut) (t := .vTmp)
    (gb := fun _ => true) (first := .emV1 m) (second := .emV2 m) (next := .emVp m)
    rfl rfl (by decide) (by decide) (by decide) v
    (portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true) [] [] [] acc []) rfl
  simp only [portSt, List.map_const', List.length_replicate, hUpR] at hcpV
  let a1 := false :: (List.replicate vc true ++ acc)
  have spV := push_step (M := portProg) (b := PortK.revOut) (c := false) (self := .emVp m)
    (next := .emE1 m) rfl false (portSt inp vRem (List.replicate vc true) eBak
      (List.replicate ec true) [] [] [] (List.replicate vc true ++ acc) [])
  simp only [portSt, hUpR] at spV
  have hcpE := copyB_up (M := portProg) (a := PortK.eCnt) (b := .revOut) (t := .vTmp)
    (gb := fun _ => true) (first := .emE1 m) (second := .emE2 m) (next := .emEp m)
    rfl rfl (by decide) (by decide) (by decide) false
    (portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true) [] [] [] a1 []) rfl
  simp only [portSt, List.map_const', List.length_replicate, hUpR] at hcpE
  let a2 := false :: (List.replicate ec true ++ a1)
  have spE := push_step (M := portProg) (b := PortK.revOut) (c := false) (self := .emEp m)
    (next := .emTag m) rfl false (portSt inp vRem (List.replicate vc true) eBak
      (List.replicate ec true) [] [] [] (List.replicate ec true ++ a1) [])
  simp only [portSt, hUpR] at spE
  let a3 := false :: (List.replicate tag true ++ a2)
  let a4 := List.replicate d true ++ a3
  have hPopTrue : ∀ (l next : PortLab) (n : ℕ) (w : Bool),
      portProg l = popTrueStmt .revOut next →
      Run portProg 1
        ⟨some l, w, portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
          [] [] [] (List.replicate n true ++ a3) []⟩
        ⟨some next, false, portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
          [] [] [] (List.replicate (n - 1) true ++ a3) []⟩ := by
    intro l next n w hL
    cases n with
    | zero => exact Run.single (by simp [hL, popTrueStmt, TM2.stepAux, portSt, a3])
    | succ k => exact Run.single (by
        simp [hL, popTrueStmt, TM2.stepAux, portSt, List.replicate_succ, hUpR])
  have hDge2 : ∀ (m' : Fin 5), m' = 2 ∨ m' = 3 ∨ m' = 4 →
      Run portProg (2 * vc + 3)
        ⟨some (.emTag m'), false, portSt inp vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] a2 []⟩
        ⟨some (.emDp1 m'), false, portSt inp vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] []
          (List.replicate vc true ++ false :: (List.replicate 2 true ++ a2)) []⟩ := by
    intro m' hm'
    have st0 : Run portProg 1
        ⟨some (.emTag m'), false, portSt inp vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] a2 []⟩
        ⟨some (.emD1 m'), false, portSt inp vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] (false :: (List.replicate 2 true ++ a2)) []⟩ := by
      rcases hm' with rfl | rfl | rfl <;>
        exact Run.single (by simp [portProg, TM2.stepAux, portSt, hUpR])
    have hcpD := copyB_up (M := portProg) (a := PortK.vCnt) (b := .revOut) (t := .vTmp)
      (gb := fun _ => true) (first := .emD1 m') (second := .emD2 m') (next := .emDp1 m')
      rfl rfl (by decide) (by decide) (by decide) false
      (portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
        [] [] [] (false :: (List.replicate 2 true ++ a2)) []) rfl
    simp only [portSt, List.map_const', List.length_replicate, hUpR] at hcpD
    exact (st0.trans hcpD).of_eq (by omega)
  have htagD : ∃ w, RunLe portProg (2 * vc + 6)
      ⟨some (.emTag m), false, portSt inp vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] a2 []⟩
      ⟨some .emDf, w, portSt inp vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] a4 []⟩ := by
    fin_cases m
    · exact ⟨false, (Run.single (by
        simp [portProg, TM2.stepAux, portSt, hUpR, a4, a3, tag, d])).le (by omega)⟩
    · exact ⟨false, (Run.single (by
        simp [portProg, TM2.stepAux, portSt, hUpR, a4, a3, tag, d])).le (by omega)⟩
    · have h0 := hDge2 2 (Or.inl rfl)
      have ha4 : List.replicate vc true ++ false :: (List.replicate 2 true ++ a2) = a4 := by
        simp [a4, a3, tag, d]
      rw [ha4] at h0
      have s1 : Run portProg 1
          ⟨some (.emDp1 2), false, portSt inp vRem (List.replicate vc true) eBak
            (List.replicate ec true) [] [] [] a4 []⟩
          ⟨some .emDf, false, portSt inp vRem (List.replicate vc true) eBak
            (List.replicate ec true) [] [] [] a4 []⟩ :=
        Run.single (by simp [portProg, TM2.stepAux])
      exact ⟨false, (h0.trans s1).le (by omega)⟩
    · have h0 := hDge2 3 (Or.inr (Or.inl rfl))
      have ha3 : false :: (List.replicate 2 true ++ a2) = a3 := by simp [a3, tag]
      have hd1 : d = vc - 1 := by simp [d]
      rw [ha3] at h0
      have s1 := hPopTrue (.emDp1 3) (.emDp2 3) vc false (by simp [portProg])
      have s2 : Run portProg 1
          ⟨some (.emDp2 3), false, portSt inp vRem (List.replicate vc true) eBak
            (List.replicate ec true) [] [] [] (List.replicate (vc - 1) true ++ a3) []⟩
          ⟨some .emDf, false, portSt inp vRem (List.replicate vc true) eBak
            (List.replicate ec true) [] [] [] a4 []⟩ := by
        rw [show a4 = List.replicate (vc - 1) true ++ a3 from by simp [a4, hd1]]
        exact Run.single (by simp [portProg, TM2.stepAux])
      exact ⟨false, ((h0.trans s1).trans s2).le (by omega)⟩
    · have h0 := hDge2 4 (Or.inr (Or.inr rfl))
      have ha3 : false :: (List.replicate 2 true ++ a2) = a3 := by simp [a3, tag]
      have hd2 : d = vc - 1 - 1 := by simp [d]; omega
      rw [ha3] at h0
      have s1 := hPopTrue (.emDp1 4) (.emDp2 4) vc false (by simp [portProg])
      have s2 := hPopTrue (.emDp2 4) .emDf (vc - 1) false (by simp [portProg])
      rw [← hd2] at s2
      exact ⟨false, ((h0.trans s1).trans s2).le (by omega)⟩
  obtain ⟨w, htagD⟩ := htagD
  let a5 := false :: a4
  have spf := push_step (M := portProg) (b := PortK.revOut) (c := false) (self := .emDf)
    (next := .incE) rfl w (portSt inp vRem (List.replicate vc true) eBak
      (List.replicate ec true) [] [] [] a4 [])
  simp only [portSt, hUpR] at spf
  have sinc := push_step (M := portProg) (b := PortK.eCnt) (c := true) (self := .incE)
    (next := .eLoop) rfl w (portSt inp vRem (List.replicate vc true) eBak
      (List.replicate ec true) [] [] [] a5 [])
  have hUpE : update (portSt inp vRem (List.replicate vc true) eBak (List.replicate ec true)
      [] [] [] a5 []) .eCnt (true :: List.replicate ec true) =
      portSt inp vRem (List.replicate vc true) eBak (List.replicate (ec + 1) true)
        [] [] [] a5 [] := by funext k; cases k <;> simp [portSt, List.replicate_succ]
  simp only [portSt, hUpE] at sinc
  have ha5 : a5 = recBits.reverse ++ acc := by
    dsimp only [a5, a4, a3, a2, a1, recBits]
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hpre := ((hcpV.trans spV).trans hcpE).trans spE
  have hpost := spf.trans sinc
  rw [ha5] at hpost
  exact ⟨w, (((hpre.le le_rfl).trans htagD).trans (hpost.le le_rfl)).mono (by omega)⟩

private theorem portELoop_run (B : ℕ) (vRem : List Bool) (vc : ℕ) (hvc : vc ≤ B) :
    ∀ (inp eBak : List Bool) (ec : ℕ) (acc : List Bool) (v : Bool),
      ec + inp.length ≤ B →
      ∃ v' eCnt' uBuf' wBuf',
        eCnt'.length ≤ B ∧ uBuf'.length ≤ B ∧ wBuf'.length ≤ B ∧
        RunLe portProg (inp.length * (12 * B + 35) + 2)
          ⟨some .eLoop, v, portSt inp vRem (List.replicate vc true) eBak
            (List.replicate ec true) [] [] [] acc []⟩
          ⟨some .clnRow, v', portSt [] vRem (List.replicate vc true) (inp.reverse ++ eBak)
            eCnt' uBuf' wBuf' [] ((portRowAux vc ec inp).reverse ++ acc) []⟩ := by
  intro inp eBak ec
  induction ec, inp using portRowAux.induct generalizing eBak with
  | case1 ec =>
    intro acc v hB
    exact ⟨true, List.replicate ec true, [], [], by simp at hB ⊢; omega, by simp, by simp,
      (Run.single (by simp [portProg, TM2.stepAux, portSt, portRowAux])).le (by simp)⟩
  | case2 ec b r h1 =>
    intro acc v hB
    have s0 : Run portProg 1
        ⟨some .eLoop, v, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩
        ⟨some .readU, false, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩ :=
      Run.single (by simp [portProg, TM2.stepAux, portSt])
    obtain ⟨uAcc', huLen, hru⟩ := portReadBak_none .uBuf .readU .readW (by decide) rfl
      (b :: r) false (portSt (b :: r) vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] acc []) rfl h1
    have hSt : update (update (update (portSt (b :: r) vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] acc []) .inp []) .edgesBak ((b :: r).reverse ++ eBak))
        .uBuf uAcc' =
        portSt [] vRem (List.replicate vc true) ((b :: r).reverse ++ eBak)
          (List.replicate ec true) uAcc' [] [] acc [] := by funext k; cases k <;> rfl
    simp only [portSt] at hru huLen; rw [hSt] at hru
    refine ⟨true, List.replicate ec true, uAcc', [], by simp at hB ⊢; omega,
      by simp at huLen hB ⊢; omega, by simp, ?_⟩
    have hrun : RunLe portProg ((b :: r).length * (12 * B + 35) + 2) _ _ :=
      ((s0.le le_rfl).trans hru).mono (by simp only [List.length_cons, Nat.succ_mul]; nlinarith)
    rw [portRowAux_cons_none _ _ _ _ h1]; simpa using hrun
  | case3 ec b r u r1 h1 h2 =>
    intro acc v hB
    have e1 := (readUnaryLength_eq_some_iff _ _ _).1 h1
    have l1 : (b :: r).length = u + 1 + r1.length := by
      rw [e1, List.length_append, List.length_replicate, List.length_cons]; omega
    have s0 : Run portProg 1
        ⟨some .eLoop, v, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩
        ⟨some .readU, false, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩ :=
      Run.single (by simp [portProg, TM2.stepAux, portSt])
    have hru := portReadBak_some .uBuf .readU .readW (by decide) rfl u r1 false
      (portSt (b :: r) vRem (List.replicate vc true) eBak (List.replicate ec true) [] [] [] acc [])
      e1
    let eBakU := false :: (List.replicate u true ++ eBak)
    have hSu : update (update (update (portSt (b :: r) vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] acc []) .inp r1) .edgesBak eBakU) .uBuf
        (List.replicate u true ++ []) =
        portSt r1 vRem (List.replicate vc true) eBakU (List.replicate ec true)
          (List.replicate u true) [] [] acc [] := by funext k; cases k <;> simp [portSt]
    simp only [portSt] at hru; rw [hSu] at hru
    obtain ⟨wAcc', hwLen, hrw⟩ := portReadBak_none .wBuf .readW .cmpU (by decide) rfl
      r1 false (portSt r1 vRem (List.replicate vc true) eBakU (List.replicate ec true)
        (List.replicate u true) [] [] acc []) rfl h2
    have hrev : r1.reverse ++ eBakU = (b :: r).reverse ++ eBak := by
      simp [eBakU, e1, List.reverse_append, List.reverse_replicate, List.append_assoc]
    have hSw : update (update (update (portSt r1 vRem (List.replicate vc true) eBakU
        (List.replicate ec true) (List.replicate u true) [] [] acc []) .inp []) .edgesBak
        (r1.reverse ++ eBakU)) .wBuf wAcc' =
        portSt [] vRem (List.replicate vc true) ((b :: r).reverse ++ eBak)
          (List.replicate ec true) (List.replicate u true) wAcc' [] acc [] := by
      funext k; cases k <;> simp [portSt, hrev]
    simp only [portSt] at hrw hwLen; rw [hSw] at hrw
    refine ⟨true, List.replicate ec true, List.replicate u true, wAcc',
      by simp at hB ⊢; omega, by simp; omega, by simp at hwLen ⊢; omega, ?_⟩
    have hrun : RunLe portProg ((b :: r).length * (12 * B + 35) + 2) _ _ :=
      (((s0.trans hru).le le_rfl).trans hrw).mono (by
        simp only [List.length_cons, Nat.succ_mul] at l1 ⊢; nlinarith)
    rw [portRowAux_cons_some_none _ _ _ _ _ _ h1 h2]; simpa using hrun
  | case4 ec b r u r1 h1 w r2 h2 _ ih =>
    intro acc v hB
    have e1 := (readUnaryLength_eq_some_iff _ _ _).1 h1
    have e2 := (readUnaryLength_eq_some_iff _ _ _).1 h2
    have l1 : (b :: r).length = u + 1 + r1.length := by
      rw [e1, List.length_append, List.length_replicate, List.length_cons]; omega
    have l2 : r1.length = w + 1 + r2.length := by
      rw [e2, List.length_append, List.length_replicate, List.length_cons]; omega
    have s0 : Run portProg 1
        ⟨some .eLoop, v, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩
        ⟨some .readU, false, portSt (b :: r) vRem (List.replicate vc true) eBak
          (List.replicate ec true) [] [] [] acc []⟩ :=
      Run.single (by simp [portProg, TM2.stepAux, portSt])
    have hru := portReadBak_some .uBuf .readU .readW (by decide) rfl u r1 false
      (portSt (b :: r) vRem (List.replicate vc true) eBak (List.replicate ec true) [] [] [] acc [])
      e1
    let eBakU := false :: (List.replicate u true ++ eBak)
    have hSu : update (update (update (portSt (b :: r) vRem (List.replicate vc true) eBak
        (List.replicate ec true) [] [] [] acc []) .inp r1) .edgesBak eBakU) .uBuf
        (List.replicate u true ++ []) =
        portSt r1 vRem (List.replicate vc true) eBakU (List.replicate ec true)
          (List.replicate u true) [] [] acc [] := by funext k; cases k <;> simp [portSt]
    simp only [portSt] at hru; rw [hSu] at hru
    have hrw := portReadBak_some .wBuf .readW .cmpU (by decide) rfl w r2 false
      (portSt r1 vRem (List.replicate vc true) eBakU (List.replicate ec true)
        (List.replicate u true) [] [] acc []) e2
    let eBak1 := false :: (List.replicate w true ++ eBakU)
    have hSw : update (update (update (portSt r1 vRem (List.replicate vc true) eBakU
        (List.replicate ec true) (List.replicate u true) [] [] acc []) .inp r2) .edgesBak eBak1)
        .wBuf (List.replicate w true ++ []) =
        portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
          (List.replicate u true) (List.replicate w true) [] acc [] := by
      funext k; cases k <;> simp [portSt]
    simp only [portSt] at hrw; rw [hSw] at hrw
    obtain ⟨v1, target, htar, hcu⟩ := cmpLoop_run (M := portProg) (a := PortK.vCnt) (b := .uBuf)
      (t := .vTmp) (self := .cmpU) (dr := .drU) (rsEq := .rsU 0) (rsLt := .rsU 1)
      (rsGt := .rsU 2) (onEq := .drW0) (onLt := .cmpW false) (onGt := .cmpW true)
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl vc u 0 false
      (portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
        (List.replicate u true) (List.replicate w true) [] acc []) rfl rfl rfl
    have hScu : update (update (update (portSt r2 vRem (List.replicate vc true) eBak1
        (List.replicate ec true) (List.replicate u true) (List.replicate w true) [] acc [])
        .uBuf []) .vTmp []) .vCnt (List.replicate (vc + 0) true) =
        portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
          [] (List.replicate w true) [] acc [] := by funext k; cases k <;> simp [portSt]
    rw [hScu, Nat.add_zero] at hcu
    have hstepEmit : ∃ v2, RunLe portProg (6 * vc + w + 2 * ec + 25)
        ⟨some target, v1, portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
          [] (List.replicate w true) [] acc []⟩
        ⟨some .eLoop, v2, portSt r2 vRem (List.replicate vc true) eBak1
          (List.replicate (ec + 1) true) [] [] [] ((portRecord vc ec u w).reverse ++ acc) []⟩ := by
      by_cases hvu : vc = u
      · simp only [hvu, ↓reduceIte] at htar; subst htar
        have hcw := clean_run (M := portProg) (ks := [PortK.wBuf]) (self := .drW0)
          (next := .emV1 0) rfl (by decide) w v1
          (portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
            [] (List.replicate w true) [] acc [])
          (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; simp [portSt])
        have hst0 : (fun k => if k ∈ [PortK.wBuf] then [] else
            portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
              [] (List.replicate w true) [] acc [] k) =
            portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
              [] [] [] acc [] := by funext k; cases k <;> rfl
        rw [hst0] at hcw
        obtain ⟨v2, hem⟩ := portEmit_run 0 r2 vRem eBak1 acc vc ec false
        have hrec : portRecord vc ec u w =
            List.replicate vc true ++ false :: List.replicate ec true ++ false ::
            List.replicate (if (0 : Fin 5) = 0 then 0 else if (0 : Fin 5) = 1 then 1 else 2) true ++
            false :: List.replicate (if (0 : Fin 5) = 0 ∨ (0 : Fin 5) = 1 then 0
              else if (0 : Fin 5) = 2 then vc else if (0 : Fin 5) = 3 then vc - 1
              else vc - 2) true ++ [false] := by simp [portRecord, hvu]
        rw [← hrec] at hem
        exact ⟨v2, (hcw.trans hem).mono (by omega)⟩
      · simp only [hvu, ↓reduceIte] at htar
        have hCmpW : ∀ (uLt : Bool), (uLt = true ↔ u < vc) →
            ∃ v2, RunLe portProg (6 * vc + w + 2 * ec + 25)
              ⟨some (.cmpW uLt), v1, portSt r2 vRem (List.replicate vc true) eBak1
                (List.replicate ec true) [] (List.replicate w true) [] acc []⟩
              ⟨some .eLoop, v2, portSt r2 vRem (List.replicate vc true) eBak1
                (List.replicate (ec + 1) true) [] [] []
                ((portRecord vc ec u w).reverse ++ acc) []⟩ := by
          intro uLt huLt
          let mLt : Fin 5 := if uLt then 3 else 2
          let mGt : Fin 5 := if uLt then 4 else 3
          obtain ⟨v2, targetW, htw, hcw⟩ := cmpLoop_run (M := portProg) (a := PortK.vCnt)
            (b := .wBuf) (t := .vTmp) (self := .cmpW uLt) (dr := .drW uLt) (rsEq := .rsW 1)
            (rsLt := .rsW mLt) (rsGt := .rsW mGt)
            (onEq := .emV1 1) (onLt := .emV1 mLt) (onGt := .emV1 mGt)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl vc w 0 v1
            (portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
              [] (List.replicate w true) [] acc []) rfl rfl rfl
          have hScw : update (update (update (portSt r2 vRem (List.replicate vc true) eBak1
              (List.replicate ec true) [] (List.replicate w true) [] acc [])
              .wBuf []) .vTmp []) .vCnt (List.replicate (vc + 0) true) =
              portSt r2 vRem (List.replicate vc true) eBak1 (List.replicate ec true)
                [] [] [] acc [] := by funext k; cases k <;> simp [portSt]
          rw [hScw, Nat.add_zero] at hcw
          let m : Fin 5 := if vc = w then 1 else if vc < w then mLt else mGt
          have htw' : targetW = .emV1 m := by
            rw [htw]; dsimp only [m]; split_ifs <;> rfl
          rw [htw'] at hcw
          obtain ⟨v3, hem⟩ := portEmit_run m r2 vRem eBak1 acc vc ec v2
          have hrec : portRecord vc ec u w =
              List.replicate vc true ++ false :: List.replicate ec true ++ false ::
              List.replicate (if m = 0 then 0 else if m = 1 then 1 else 2) true ++ false ::
              List.replicate (if m = 0 ∨ m = 1 then 0 else if m = 2 then vc else
                if m = 3 then vc - 1 else vc - 2) true ++ [false] := by
            unfold portRecord dummyRank
            cases uLt with
            | false =>
              have hnu : ¬ u < vc := by
                intro h; have := huLt.2 h; cases this
              by_cases hvw : vc = w
              · have hm1 : m = 1 := by simp [m, hvw]
                rw [hm1]; simp [hvu, ← hvw]
              · by_cases hvwlt : vc < w
                · have hnw : ¬ w < vc := by omega
                  have hm2 : m = 2 := by simp [m, mLt, hvw, hvwlt]
                  rw [hm2]; simp [hvu, hvw, hnu, hnw]
                · have hgw : w < vc := by omega
                  have hm3 : m = 3 := by simp [m, mGt, hvw, hvwlt]
                  rw [hm3]; simp [hvu, hvw, hnu, hgw]
            | true =>
              have hgu : u < vc := huLt.1 rfl
              by_cases hvw : vc = w
              · have hm1 : m = 1 := by simp [m, hvw]
                rw [hm1]; simp [hvu, ← hvw]
              · by_cases hvwlt : vc < w
                · have hnw : ¬ w < vc := by omega
                  have hm3 : m = 3 := by simp [m, mLt, hvw, hvwlt]
                  rw [hm3]; simp [hvu, hvw, hgu, hnw]
                · have hgw : w < vc := by omega
                  have hm4 : m = 4 := by simp [m, mGt, hvw, hvwlt]
                  rw [hm4]; simp [hvu, hvw, hgu, hgw]; rfl
          rw [← hrec] at hem
          exact ⟨v3, (hcw.trans hem).mono (by omega)⟩
        by_cases hvult : vc < u
        · simp only [hvult, ↓reduceIte] at htar; subst htar; exact hCmpW false (by simp; omega)
        · simp only [hvult, ↓reduceIte] at htar; subst htar; exact hCmpW true (by simp; omega)
    obtain ⟨v2, hstepEmit⟩ := hstepEmit
    obtain ⟨v', eCnt', uBuf', wBuf', heL, huL, hwL, htail⟩ := ih eBak1
      ((portRecord vc ec u w).reverse ++ acc) v2 (by omega)
    have hrev : r2.reverse ++ eBak1 = (b :: r).reverse ++ eBak := by
      simp only [eBak1, eBakU, e1, e2, List.reverse_append, List.reverse_cons,
        List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append]
    have hacc : (portRowAux vc (ec + 1) r2).reverse ++ ((portRecord vc ec u w).reverse ++ acc) =
        (portRowAux vc ec (b :: r)).reverse ++ acc := by
      rw [portRowAux_cons_some_some _ _ _ _ _ _ _ _ h1 h2, List.reverse_append, List.append_assoc]
    rw [hrev, hacc] at htail
    have hfull' : RunLe portProg ((b :: r).length * (12 * B + 35) + 2) _ _ :=
      (((((s0.trans hru).trans hrw).le le_rfl |>.trans hcu).trans hstepEmit).trans htail).mono (by
        have h1e : u + 1 + (w + 1) + (2 * vc + u + 4) + (6 * vc + w + 2 * ec + 25) ≤
            (u + w + 2) * (12 * B + 35) := by
          have : u ≤ B := by omega
          have : w ≤ B := by omega
          have : ec ≤ B := by omega
          nlinarith
        have h2e : (b :: r).length = u + w + 2 + r2.length := by omega
        rw [h2e, Nat.add_mul]; nlinarith)
    exact ⟨v', eCnt', uBuf', wBuf', heL, huL, hwL, hfull'⟩

private theorem portVLoop_run (B : ℕ) (eb : List Bool) (heb : eb.length ≤ B) (vRem : List Bool) :
    ∀ (vc : ℕ) (acc : List Bool) (v : Bool), vc + vRem.length ≤ B →
      ∃ v' vc',
        RunLe portProg (vRem.length * (B * (12 * B + 35) + 5 * B + 12) + 1)
          ⟨some .vLoop, v, portSt eb vRem (List.replicate vc true) [] [] [] [] [] acc []⟩
          ⟨some .rev, v', portSt eb [] (List.replicate vc' true) [] [] [] [] []
            ((((List.range vRem.length).map (vc + ·)).flatMap fun j =>
              portRowAux j 0 eb).reverse ++ acc) []⟩ := by
  induction vRem with
  | nil =>
    intro vc acc v _
    exact ⟨true, vc, (Run.single (by simp [portProg, TM2.stepAux, portSt])).le (by simp)⟩
  | cons b vRem ih =>
    intro vc acc v hvB
    have s0 : Run portProg 1
        ⟨some .vLoop, v, portSt eb (b :: vRem) (List.replicate vc true) [] [] [] [] [] acc []⟩
        ⟨some .eLoop, false, portSt eb vRem (List.replicate vc true) [] [] [] [] [] acc []⟩ := by
      apply Run.single
      have he : update (portSt eb (b :: vRem) (List.replicate vc true) [] [] [] [] [] acc [])
          .vRem vRem = portSt eb vRem (List.replicate vc true) [] [] [] [] [] acc [] := by
        funext k; cases k <;> rfl
      simpa [portProg, TM2.stepAux, portSt] using
        congrArg (TM2.Cfg.mk (some PortLab.eLoop) false) he
    obtain ⟨w1, eCnt', uBuf', wBuf', heL, huL, hwL, hel⟩ := portELoop_run B vRem vc
      (by simp at hvB; omega) eb [] 0 acc false (by omega)
    simp only [List.append_nil] at hel
    have hcl := clean_run (M := portProg) (ks := [PortK.eCnt, .uBuf, .wBuf, .vTmp])
      (self := .clnRow) (next := .rstEd) rfl (by decide) B w1
      (portSt [] vRem (List.replicate vc true) eb.reverse eCnt' uBuf' wBuf' []
        ((portRowAux vc 0 eb).reverse ++ acc) [])
      (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> simp [portSt, heL, huL, hwL])
    have hclSt : (fun k => if k ∈ [PortK.eCnt, .uBuf, .wBuf, .vTmp] then [] else
        portSt [] vRem (List.replicate vc true) eb.reverse eCnt' uBuf' wBuf' []
          ((portRowAux vc 0 eb).reverse ++ acc) [] k) =
        portSt [] vRem (List.replicate vc true) eb.reverse [] [] [] []
          ((portRowAux vc 0 eb).reverse ++ acc) [] := by funext k; cases k <;> rfl
    rw [hclSt] at hcl
    obtain ⟨w2, hrst⟩ := moveB_up (M := portProg) (a := PortK.edgesBak) (b := .inp)
      (self := .rstEd) (next := .incV) rfl (by decide) false
      (portSt [] vRem (List.replicate vc true) eb.reverse [] [] [] []
        ((portRowAux vc 0 eb).reverse ++ acc) [])
    have hS1 : update (update (portSt [] vRem (List.replicate vc true) eb.reverse [] [] [] []
        ((portRowAux vc 0 eb).reverse ++ acc) []) .edgesBak []) .inp (eb.reverse.reverse ++ []) =
        portSt eb vRem (List.replicate vc true) [] [] [] [] []
          ((portRowAux vc 0 eb).reverse ++ acc) [] := by funext k; cases k <;> simp [portSt]
    simp only [portSt, List.length_reverse] at hrst; rw [hS1] at hrst
    have sincV := push_step (M := portProg) (b := PortK.vCnt) (c := true) (self := .incV)
      (next := .vLoop) rfl w2 (portSt eb vRem (List.replicate vc true) [] [] [] [] []
        ((portRowAux vc 0 eb).reverse ++ acc) [])
    have hUpV : update (portSt eb vRem (List.replicate vc true) [] [] [] [] []
        ((portRowAux vc 0 eb).reverse ++ acc) []) .vCnt (true :: List.replicate vc true) =
        portSt eb vRem (List.replicate (vc + 1) true) [] [] [] [] []
          ((portRowAux vc 0 eb).reverse ++ acc) [] := by
      funext k; cases k <;> simp [portSt, List.replicate_succ]
    simp only [portSt, hUpV] at sincV
    obtain ⟨v', vc', htail⟩ := ih (vc + 1) ((portRowAux vc 0 eb).reverse ++ acc) w2
      (by simp at hvB; omega)
    have hrange : ((List.range (b :: vRem).length).map (vc + ·)).flatMap
        (fun j => portRowAux j 0 eb) =
        portRowAux vc 0 eb ++
          ((List.range vRem.length).map ((vc + 1) + ·)).flatMap (fun j => portRowAux j 0 eb) := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.flatMap_cons, Nat.add_zero]
      congr 2; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; omega
    have hacc : (((List.range vRem.length).map ((vc + 1) + ·)).flatMap
        (fun j => portRowAux j 0 eb)).reverse ++ ((portRowAux vc 0 eb).reverse ++ acc) =
        (((List.range (b :: vRem).length).map (vc + ·)).flatMap
          (fun j => portRowAux j 0 eb)).reverse ++ acc := by
      rw [hrange, List.reverse_append, List.append_assoc]
    have hfull' : RunLe portProg ((b :: vRem).length * (B * (12 * B + 35) + 5 * B + 12) + 1) _ _ :=
      (((((s0.le le_rfl).trans hel).trans hcl).trans
        ((hrst.trans sincV).le le_rfl)).trans htail).mono (by
          simp only [List.length_cons, Nat.succ_mul]; nlinarith)
    rw [hacc] at hfull'
    exact ⟨v', vc', hfull'⟩

private theorem portReadN_some (n : ℕ) (eb : List Bool) (v : Bool) :
    ∀ (vAcc : List Bool),
      Run portProg (n + 1)
        ⟨some .readN, v, portSt (List.replicate n true ++ false :: eb) vAcc [] [] [] [] [] [] [] []⟩
        ⟨some .vLoop, false,
          portSt eb (List.replicate n true ++ vAcc) [] [] [] [] [] [] [] []⟩ := by
  induction n generalizing v with
  | zero =>
    intro vAcc; apply Run.single
    have he : update (portSt (false :: eb) vAcc [] [] [] [] [] [] [] []) .inp eb =
        portSt eb vAcc [] [] [] [] [] [] [] [] := by funext k; cases k <;> rfl
    simpa [portProg, TM2.stepAux, portSt] using congrArg (TM2.Cfg.mk (some PortLab.vLoop) false) he
  | succ n ih =>
    intro vAcc
    have s1 : Run portProg 1
        ⟨some .readN, v, portSt (true :: (List.replicate n true ++ false :: eb))
          vAcc [] [] [] [] [] [] [] []⟩
        ⟨some .readN, true, portSt (List.replicate n true ++ false :: eb)
          (true :: vAcc) [] [] [] [] [] [] [] []⟩ := by
      apply Run.single
      have he : update (update (portSt (true :: (List.replicate n true ++ false :: eb))
          vAcc [] [] [] [] [] [] [] []) .inp (List.replicate n true ++ false :: eb))
          .vRem (true :: vAcc) =
          portSt (List.replicate n true ++ false :: eb) (true :: vAcc) [] [] [] [] [] [] [] [] := by
        funext k; cases k <;> rfl
      simpa [portProg, TM2.stepAux, portSt] using congrArg (TM2.Cfg.mk (some PortLab.readN) true) he
    have hr := ih true (true :: vAcc)
    have h1 : List.replicate n true ++ true :: vAcc = List.replicate (n + 1) true ++ vAcc := by
      rw [List.replicate_add]; simp
    rw [h1] at hr
    exact (s1.trans hr).of_eq (by omega)

private theorem portReadN_none (x vAcc : List Bool) (v : Bool) (hn : readUnaryLength x = none) :
    ∃ vAcc', RunLe portProg (x.length + 1)
      ⟨some .readN, v, portSt x vAcc [] [] [] [] [] [] [] []⟩
      ⟨some .done, true, portSt [] vAcc' [] [] [] [] [] [] [] []⟩ := by
  induction x generalizing vAcc v with
  | nil => exact ⟨vAcc, (Run.single (by simp [portProg, TM2.stepAux, portSt])).le (by simp)⟩
  | cons b x ih =>
    cases b with
    | false => simp [readUnaryLength] at hn
    | true =>
      have hn' : readUnaryLength x = none := by simpa [readUnaryLength] using hn
      have s1 : Run portProg 1
          ⟨some .readN, v, portSt (true :: x) vAcc [] [] [] [] [] [] [] []⟩
          ⟨some .readN, true, portSt x (true :: vAcc) [] [] [] [] [] [] [] []⟩ := by
        apply Run.single
        have he : update (update (portSt (true :: x) vAcc [] [] [] [] [] [] [] []) .inp x)
            .vRem (true :: vAcc) =
            portSt x (true :: vAcc) [] [] [] [] [] [] [] [] := by funext k; cases k <;> rfl
        simpa [portProg, TM2.stepAux, portSt] using
          congrArg (TM2.Cfg.mk (some PortLab.readN) true) he
      obtain ⟨vAcc', hr⟩ := ih (true :: vAcc) true hn'
      exact ⟨vAcc', ((s1.le le_rfl).trans hr).mono (by simp; omega)⟩

theorem isPolyTime_portGridFn : IsPolyTime portGridFn := by
  let comp : Host.Comp := {
    K := PortK, Γ := fun _ => Bool, L := PortLab, prog := portProg,
    ks := [.inp, .vRem, .vCnt, .edgesBak, .eCnt, .uBuf, .wBuf, .vTmp, .revOut, .out],
    ks_nodup := by decide, mem_ks := fun k => by cases k <;> decide }
  apply Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out)
    (gX := id) (start := .readN) (done := .done) (Equiv.refl Bool) portGridFn
    (Polynomial.C 60 * (Polynomial.X + 1) ^ 3) rfl
  intro x
  have hinit : update (fun _ : PortK => ([] : List Bool)) .inp (x.map id) =
      portSt x [] [] [] [] [] [] [] [] [] := by funext k; cases k <;> simp [portSt]
  rw [hinit]
  have hpoly : (Polynomial.C 60 * (Polynomial.X + 1) ^ 3).eval x.length =
      60 * (x.length + 1) ^ 3 := by simp
  rw [hpoly]
  cases hu : readUnaryLength x with
  | none =>
    obtain ⟨vAcc', hr⟩ := portReadN_none x [] false hu
    exact ⟨true, portSt [] vAcc' [] [] [] [] [] [] [] [],
      hr.mono (by nlinarith [sq_nonneg x.length]), by simp [portGridFn, hu, portSt]⟩
  | some p =>
    obtain ⟨n, eb⟩ := p
    have hx := (readUnaryLength_eq_some_iff _ _ _).1 hu
    have hlen : x.length = n + 1 + eb.length := by
      rw [hx, List.length_append, List.length_replicate, List.length_cons]; omega
    have hrn := portReadN_some n eb false []
    simp only [List.append_nil] at hrn
    rw [← hx] at hrn
    obtain ⟨w1, vc', hvl⟩ := portVLoop_run x.length eb (by omega) (List.replicate n true)
      0 [] false (by simp; omega)
    simp only [List.length_replicate, Nat.zero_add, List.map_id', List.append_nil] at hvl
    let res := (List.range n).flatMap fun v => portRowAux v 0 eb
    obtain ⟨w2, hrev⟩ := moveB_up (M := portProg) (a := PortK.revOut) (b := .out)
      (self := .rev) (next := .done) rfl (by decide) w1
      (portSt eb [] (List.replicate vc' true) [] [] [] [] [] res.reverse [])
    simp only [portSt, List.length_reverse] at hrev
    have hreslen : res.length ≤ n * eb.length * (3 * x.length + 6) := by
      have haux : ∀ k ≤ n, ((List.range k).flatMap fun v => portRowAux v 0 eb).length ≤
          k * eb.length * (3 * x.length + 6) := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
          have h1 := ih (by omega)
          have h2 := portRowAux_length_le k x.length (by omega) eb 0 (by omega)
          nlinarith
      exact haux n le_rfl
    have hnle : n ≤ x.length := by omega
    have heble : eb.length ≤ x.length := by omega
    have h1 : n * (x.length * (12 * x.length + 35) + 5 * x.length + 12) ≤
        x.length * (x.length * (12 * x.length + 35) + 5 * x.length + 12) :=
      Nat.mul_le_mul_right _ hnle
    have h2 : n * eb.length * (3 * x.length + 6) ≤ x.length * x.length * (3 * x.length + 6) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hnle heble)
    refine ⟨w2, _, (((hrn.le le_rfl).trans hvl).trans (hrev.le le_rfl)).mono (by nlinarith), ?_⟩
    simp [portGridFn, hu, res, Equiv.refl]


end Internal
end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
