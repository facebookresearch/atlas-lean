/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes

import CSLibExt.Computability.Complexity.SharpPThresholdPSPACE.Internal.Machine
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# Threshold languages of #P functions are in PSPACE

For every `#P` function `f`, the threshold language `{ (x, k) | k ≤ f x }` (encoded via the
canonical bitstring encoding of `List Bool × ℕ`, rejecting malformed inputs) lies in `PSPACE`.

The direct multi-tape simulation of Mathlib's `FinTM2` verifier inside CSLib's `Turing.MultiTapeTM`
is derived here: given a `#P` witness `(p, R)` with polynomial-time verifier `M`, the machine
constructed in `SharpPThresholdPSPACE.Internal.Machine` parses the input bitstring, evaluates
`m = p(|x|)` onto the witness tape, enumerates all `2^m` witnesses `w` of length `m` in binary
order while simulating `M` on `bitEncode (x, w)` via parallel one-hot stack tapes, increments a
binary counter whenever `M` accepts, and compares `k` against `f(x)` least-significant bit first.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  8 January 2007 (§9.1, p. 172)][arora2007complexity] (counting the accepting certificates of a
  `#P` function in polynomial space).
* L. G. Valiant, "The complexity of enumeration and reliability problems" (1979) (not read;
  unverified); S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 2009,
  Theorem 9.3 (not read; unverified), credited for the threshold-language inclusion `#P ⊆ PSPACE`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Threshold language of a counting function.** For a function $f$ from bitstrings to
natural numbers, the threshold language of $f$ is the decision problem that accepts a bitstring
$y$ exactly when decoding $y$ with the canonical bitstring encoding of pairs of a bitstring and
a natural number succeeds and gives a pair $(x, k)$ with $k \le f(x)$; bitstrings that do not
decode are rejected. -/
@[expose] public noncomputable def thresholdLang (f : List Bool → ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun y =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List Bool × ℕ) y with
  | some (x, k) => decide (k ≤ f x)
  | none => false

section Implementation

noncomputable section

open Turing Computability
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive
open MetaMathlibExt.TM2Composition (eval_mono initList_stk_length_le)
open Cslib.Complexity.FramedCNF
open Cslib.Complexity
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal

/-! ### Section 7: Phase 3a (Loading `bitEncode (x, w)` onto the input stack) -/

private def runWS (T : FinTM2) (D : ℕ) (x kBits wBits cntBits : List Bool)
    (stks : ∀ k : T.K, List (Sym T k)) : WorkState T D where
  xTape := listTape x
  xPos := 0
  kTape := listTape kBits
  kPos := 0
  wTape := listTape wBits
  wPos := 0
  cntTape := listTape cntBits
  cntPos := 0
  ctrTape := fun _ => listTape (List.replicate x.length true)
  ctrPos := fun _ => 0
  stkTape k a := stkTape (stks k) a
  stkPos k := (stks k).length

private theorem afterParse_eq_runWS {T : FinTM2} {D : ℕ} (x kBits wBits : List Bool) :
    { afterParseWS T D x kBits with wTape := listTape wBits } =
      runWS T D x kBits wBits [] (fun _ => []) := by
  refine WorkState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl
  funext k a
  exact (stkTape_nil a).symm

private theorem runWS_inWindow {T : FinTM2} {D S : ℕ} {x kBits wBits cntBits : List Bool}
    {stks : ∀ k : T.K, List (Sym T k)} (h : ∀ k, (stks k).length ≤ S) :
    HeadsInWindow S (runWS T D x kBits wBits cntBits stks) := by
  simp only [HeadsInWindow, window, Finset.mem_Icc, runWS]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    fun _ => ⟨by omega, by omega⟩, fun k => ⟨by omega, by have := h k; omega⟩⟩

private theorem stkTape_pushStk {T : FinTM2} (stks : ∀ k : T.K, List (Sym T k))
    (k₀ : T.K) (a : Sym T k₀) (k : T.K) (b : Sym T k) :
    writeCell (pushStk k₀ a k b).1 (stkTape (stks k) b) (stks k).length =
      stkTape (Function.update stks k₀ (a :: stks k₀) k) b := by
  classical
  by_cases hk : k = k₀
  · subst hk
    simp only [pushStk, ↓reduceDIte, Function.update_self]
    by_cases hba : b = a
    · subst hba; simpa using stkTape_push (stks k) b b
    · simpa [hba] using stkTape_push (stks k) a b
  · simp [pushStk, hk, writeCell]

private theorem stkPos_pushStk {T : FinTM2} (stks : ∀ k : T.K, List (Sym T k))
    (k₀ : T.K) (a : Sym T k₀) (k : T.K) (b : Sym T k) :
    ((stks k).length : ℤ) + (pushStk k₀ a k b).2.cast =
      ((Function.update stks k₀ (a :: stks k₀) k).length : ℤ) := by
  classical
  by_cases hk : k = k₀
  · subst hk
    simp only [pushStk, ↓reduceDIte, Function.update_self, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    split_ifs <;> rfl
  · simp [pushStk, hk]

private theorem push_step {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits cntBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2))
    {stks : ∀ k : M.tm.K, List (Sym M.tm k)} {q q' : Control M.tm p}
    {xp wp : ℤ} {dx dw : SignType} {k₀ : M.tm.K} {a : Sym M.tm k₀}
    (hw0 : HeadsInWindow S { runWS M.tm p.natDegree x kBits wBits cntBits stks with
      xPos := xp, wPos := wp })
    (hw1 : HeadsInWindow S
      { runWS M.tm p.natDegree x kBits wBits cntBits (Function.update stks k₀ (a :: stks k₀)) with
        xPos := xp + dx.cast, wPos := wp + dw.cast })
    (htr : transition M p q
      (view (some q) ip { runWS M.tm p.natDegree x kBits wBits cntBits stks with
        xPos := xp, wPos := wp } []).inputSymbol
      (tapeFn (listTape x xp) (listTape kBits 0) (listTape wBits wp) (listTape cntBits 0)
        (fun _ => listTape (List.replicate x.length true) 0)
        (fun k b => stkTape (stks k) b (stks k).length)) =
      command (some q') (x := (none, dx)) (w := (none, dw)) (stk := pushStk k₀ a)) :
    ReachesInWindow M p S
      (view (some q) ip
        { runWS M.tm p.natDegree x kBits wBits cntBits stks with xPos := xp, wPos := wp } [])
      (view (some q') ip
        { runWS M.tm p.natDegree x kBits wBits cntBits (Function.update stks k₀ (a :: stks k₀)) with
          xPos := xp + dx.cast, wPos := wp + dw.cast } []) := by
  apply ReachesInWindow.single _ hw0 hw1
  rw [step_view]
  dsimp only [runWS] at htr ⊢
  rw [htr]
  exact command_apply_view (moveInputPos_zero _)
    rfl rfl rfl (by simp) rfl rfl rfl (by simp)
    (fun _ => rfl) (fun _ => by simp)
    (stkTape_pushStk stks k₀ a) (stkPos_pushStk stks k₀ a)

private theorem load_input_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits cntBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2))
    (hS : x.length + wBits.length + (bitEncode (x, wBits)).length + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some .loadWSeek) ip (runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => [])) [])
      (view (some (.sim ⟨M.tm.m M.tm.main, mem_allStmts_m M.tm M.tm.main⟩ M.tm.initialState false))
        ip (runWS M.tm p.natDegree x kBits wBits cntBits
          (Function.update (fun _ => []) M.tm.k₀ ((bitEncode (x, wBits)).map (inSym M)))) []) := by
  have hwHelper : ∀ (xp wp : ℤ) (s : List (Sym M.tm M.tm.k₀)),
      -(S : ℤ) ≤ xp → xp ≤ S → -(S : ℤ) ≤ wp → wp ≤ S → s.length ≤ S →
      HeadsInWindow S { runWS M.tm p.natDegree x kBits wBits cntBits
        (Function.update (fun _ => []) M.tm.k₀ s) with xPos := xp, wPos := wp } := by
    intro xp wp s h1 h2 h3 h4 h5
    simp only [HeadsInWindow, window, Finset.mem_Icc, runWS]
    refine ⟨⟨h1, h2⟩, ⟨by omega, by omega⟩, ⟨h3, h4⟩, ⟨by omega, by omega⟩,
      fun _ => ⟨by omega, by omega⟩, fun k => ?_⟩
    by_cases hk : k = M.tm.k₀
    · subst hk; simp; omega
    · simp [Function.update_of_ne hk]
  -- 1. Seek right end of `wBits`:
  have hseekW : ∀ (rem pos : ℕ), wBits.length - pos = rem → pos ≤ wBits.length →
      ReachesInWindow M p S
        (view (some .loadWSeek) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with wPos := pos } [])
        (view (some .loadW0) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            wPos := (wBits.length : ℤ) - 1 } []) := by
    intro rem
    induction rem with
    | zero =>
      intro pos hrem hle
      have hpe : pos = wBits.length := by omega
      subst hpe
      have hw0 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            wPos := wBits.length } := by
        simpa [runWS, Function.update_eq_self_iff] using hwHelper 0 wBits.length []
          (by omega) (by omega) (by omega) (by omega) (by simp)
      have hw1 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            wPos := (wBits.length : ℤ) - 1 } := by
        simpa [runWS, Function.update_eq_self_iff] using hwHelper 0 ((wBits.length : ℤ) - 1) []
          (by omega) (by omega) (by omega) (by omega) (by simp)
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrw : listTape wBits (wBits.length : ℤ) = none := listTape_at_len wBits
      simp only [transition, tapeFn_apply_tW, runWS, hrw]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp; omega) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ih =>
      intro pos hrem hle
      have hw0 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with wPos := pos } := by
        simpa [runWS, Function.update_eq_self_iff] using hwHelper 0 pos []
          (by omega) (by omega) (by omega) (by omega) (by simp)
      have hw1 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            wPos := (pos + 1 : ℕ) } := by
        simpa [runWS, Function.update_eq_self_iff] using hwHelper 0 ((pos + 1 : ℕ) : ℤ) []
          (by omega) (by omega) (by omega) (by omega) (by simp)
      have s0 : ReachesInWindow M p S
          (view (some .loadWSeek) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with wPos := pos } [])
          (view (some .loadWSeek) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
              wPos := (pos + 1 : ℕ) } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrw : listTape wBits (pos : ℤ) = some (wBits[pos]'(by omega)) :=
          (listTape_at_nat wBits pos).trans (List.getElem?_eq_getElem (by omega))
        simp only [transition, tapeFn_apply_tW, runWS, hrw]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (pos + 1) (by omega) (by omega))
  -- 2. Push `(bitEncode wBits)` and the delimiter `false` onto stack `M.tm.k₀`:
  have hlenList : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      change ([true, b, false] ++ bitEncode t).length = 3 * (t.length + 1)
      rw [List.length_append, ih]; simp; omega
  have hlenW : (bitEncode wBits).length = 3 * wBits.length := hlenList wBits
  have hlenPair : (bitEncode (x, wBits)).length = (delimit (bitEncode x)).length +
      (bitEncode wBits).length := List.length_append ..
  have hloadW : ∀ (r : ℕ), r ≤ wBits.length →
      ReachesInWindow M p S
        (view (some .loadW0) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits
            (Function.update (fun _ => []) M.tm.k₀ ((bitEncode (wBits.drop r)).map (inSym M)))
            with wPos := (r : ℤ) - 1 } [])
        (view (some .loadXSeek) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits
            (Function.update (fun _ => []) M.tm.k₀
              ((false :: bitEncode wBits).map (inSym M)))) []) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hw0 := hwHelper 0 ((0 : ℤ) - 1) ((bitEncode wBits).map (inSym M))
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      have hw1 := hwHelper 0 0 ((false :: bitEncode wBits).map (inSym M))
        (by omega) (by omega) (by omega) (by omega)
        (by simp [delimit_bitEncode_listBool] at hlenPair ⊢; omega)
      have hst := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ ((bitEncode wBits).map (inSym M)))
        (q := .loadW0) (q' := .loadXSeek) (xp := 0) (wp := (0 : ℤ) - 1) (dx := 0) (dw := 1)
        (k₀ := M.tm.k₀) (a := inSym M false) hw0
        (by simpa [Function.update_idem, Function.update_self] using hw1)
        (by simp [transition, tapeFn_apply_tW, listTape_at_neg_one])
      simpa [runWS, Function.update_idem, Function.update_self] using hst
    | succ r ih =>
      intro hle
      let b := wBits[r]'(by omega)
      let suf := (bitEncode (wBits.drop (r + 1))).map (inSym M)
      have hdrop : wBits.drop r = b :: wBits.drop (r + 1) := List.drop_eq_getElem_cons (by omega)
      have hlenSuf : suf.length + 3 ≤ (bitEncode wBits).length := by
        have hlenD : (bitEncode (wBits.drop (r + 1))).length = 3 * (wBits.length - (r + 1)) := by
          rw [hlenList, List.length_drop]
        simp only [suf, List.length_map, hlenD]; omega
      have hw0 := hwHelper 0 (((r + 1 : ℕ) : ℤ) - 1) suf
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hw1 := hwHelper 0 (((r + 1 : ℕ) : ℤ) - 1) (inSym M false :: suf)
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      have hw2 := hwHelper 0 (((r + 1 : ℕ) : ℤ) - 1) (inSym M b :: inSym M false :: suf)
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      have hw3 := hwHelper 0 ((r : ℤ) - 1) (inSym M true :: inSym M b :: inSym M false :: suf)
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      have hrw : listTape wBits (r : ℤ) = some b :=
        (listTape_at_nat wBits r).trans (List.getElem?_eq_getElem (by omega))
      have s0 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ suf)
        (q := .loadW0) (q' := .loadW1 b) (xp := 0) (wp := ((r + 1 : ℕ) : ℤ) - 1) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M false) hw0
        (by simpa [Function.update_idem, Function.update_self] using hw1)
        (by simp [transition, tapeFn_apply_tW, hrw])
      have s1 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ (inSym M false :: suf))
        (q := .loadW1 b) (q' := .loadW2) (xp := 0) (wp := ((r + 1 : ℕ) : ℤ) - 1) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M b) hw1
        (by simpa [Function.update_idem, Function.update_self] using hw2)
        (by simp [transition])
      have s2 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ (inSym M b :: inSym M false :: suf))
        (q := .loadW2) (q' := .loadW0) (xp := 0) (wp := ((r + 1 : ℕ) : ℤ) - 1) (dx := 0) (dw := -1)
        (k₀ := M.tm.k₀) (a := inSym M true) hw2
        (by simpa [Function.update_idem, Function.update_self, sub_eq_add_neg] using hw3)
        (by simp [transition])
      have hcons : inSym M true :: inSym M b :: inSym M false :: suf =
          (bitEncode (wBits.drop r)).map (inSym M) := by
        rw [hdrop]; rfl
      simp only [Function.update_idem, Function.update_self, SignType.coe_zero, add_zero,
        SignType.coe_neg, SignType.coe_one] at s0 s1 s2
      have hposEq : (((r + 1 : ℕ) : ℤ) - 1) + -1 = (r : ℤ) - 1 := by omega
      rw [hposEq, hcons] at s2
      exact s0.join (s1.join (s2.join (ih (by omega))))
  -- 3. Seek right end of `x`:
  let sBase := (false :: bitEncode wBits).map (inSym M)
  have hseekX : ∀ (rem pos : ℕ), x.length - pos = rem → pos ≤ x.length →
      ReachesInWindow M p S
        (view (some .loadXSeek) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits
            (Function.update (fun _ => []) M.tm.k₀ sBase) with xPos := pos } [])
        (view (some .loadX0) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits
              (Function.update (fun _ => []) M.tm.k₀ sBase) with
            xPos := (x.length : ℤ) - 1 } []) := by
    intro rem
    induction rem with
    | zero =>
      intro pos hrem hle
      have hpe : pos = x.length := by omega
      subst hpe
      have hw0 := hwHelper x.length 0 sBase (by omega) (by omega) (by omega) (by omega)
        (by simp [sBase, delimit_bitEncode_listBool] at hlenPair ⊢; omega)
      have hw1 := hwHelper ((x.length : ℤ) - 1) 0 sBase (by omega) (by omega) (by omega) (by omega)
        (by simp [sBase, delimit_bitEncode_listBool] at hlenPair ⊢; omega)
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrx : listTape x (x.length : ℤ) = none := listTape_at_len x
      simp only [transition, tapeFn_apply_tX, runWS, hrx]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp; omega) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ih =>
      intro pos hrem hle
      have hw0 := hwHelper pos 0 sBase (by omega) (by omega) (by omega) (by omega)
        (by simp [sBase, delimit_bitEncode_listBool] at hlenPair ⊢; omega)
      have hw1 := hwHelper ((pos + 1 : ℕ) : ℤ) 0 sBase (by omega) (by omega) (by omega) (by omega)
        (by simp [sBase, delimit_bitEncode_listBool] at hlenPair ⊢; omega)
      have s0 : ReachesInWindow M p S
          (view (some .loadXSeek) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits
              (Function.update (fun _ => []) M.tm.k₀ sBase) with xPos := pos } [])
          (view (some .loadXSeek) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits
              (Function.update (fun _ => []) M.tm.k₀ sBase) with xPos := (pos + 1 : ℕ) } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrx : listTape x (pos : ℤ) = some (x[pos]'(by omega)) :=
          (listTape_at_nat x pos).trans (List.getElem?_eq_getElem (by omega))
        simp only [transition, tapeFn_apply_tX, runWS, hrx]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (pos + 1) (by omega) (by omega))
  -- 4. Push `(x.map xBitEnc).flatten` onto stack `M.tm.k₀`:
  have hloadX : ∀ (r : ℕ), r ≤ x.length →
      ReachesInWindow M p S
        (view (some .loadX0) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits
            (Function.update (fun _ => []) M.tm.k₀
              ((((x.drop r).map xBitEnc).flatten ++ false :: bitEncode wBits).map (inSym M)))
            with xPos := (r : ℤ) - 1 } [])
        (view (some (.sim ⟨M.tm.m M.tm.main, mem_allStmts_m M.tm M.tm.main⟩
            M.tm.initialState false))
          ip (runWS M.tm p.natDegree x kBits wBits cntBits
            (Function.update (fun _ => []) M.tm.k₀
              ((bitEncode (x, wBits)).map (inSym M)))) []) := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : (x.map xBitEnc).flatten ++ false :: bitEncode wBits = bitEncode (x, wBits) := by
        change (x.map xBitEnc).flatten ++ ([false] ++ bitEncode wBits) =
          delimit (bitEncode x) ++ bitEncode wBits
        rw [← List.append_assoc, delimit_bitEncode_listBool]
      have hw0 := hwHelper ((0 : ℤ) - 1) 0 ((bitEncode (x, wBits)).map (inSym M))
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      have hw1 := hwHelper 0 0 ((bitEncode (x, wBits)).map (inSym M))
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)
      simp only [List.drop_zero, heq]
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrx : listTape x ((0 : ℤ) - 1) = none := by simpa using listTape_at_neg_one x
      simp only [transition, tapeFn_apply_tX, runWS, hrx]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ r ih =>
      intro hle
      let b := x[r]'(by omega)
      let suf := (((x.drop (r + 1)).map xBitEnc).flatten ++ false :: bitEncode wBits).map (inSym M)
      have hdrop : x.drop r = b :: x.drop (r + 1) := List.drop_eq_getElem_cons (by omega)
      have hlenSuf : suf.length + 6 ≤ (bitEncode (x, wBits)).length := by
        have htotal : (bitEncode (x, wBits)).length =
            6 * x.length + 1 + (bitEncode wBits).length := by
          rw [hlenPair, delimit_bitEncode_listBool, List.length_append, length_flatten_xBitEnc]
          simp
        simp only [suf, List.length_map, List.length_append, length_flatten_xBitEnc,
          List.length_drop, List.length_cons]
        omega
      have hw := fun (l : List (Sym M.tm M.tm.k₀)) (hl : l.length ≤ S) (xp : ℤ)
          (h1 : -(S : ℤ) ≤ xp) (h2 : xp ≤ S) =>
        hwHelper xp 0 l h1 h2 (by omega) (by omega) hl
      have hrx : listTape x (r : ℤ) = some b :=
        (listTape_at_nat x r).trans (List.getElem?_eq_getElem (by omega))
      let xp := (((r + 1 : ℕ) : ℤ) - 1)
      have s0 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ suf)
        (q := .loadX0) (q' := .loadX1 b) (xp := xp) (wp := 0) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M false)
        (hw suf (by omega) xp (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self] using
          hw (inSym M false :: suf) (by simp; omega) xp (by omega) (by omega))
        (by simp [transition, tapeFn_apply_tX, xp, hrx])
      have s1 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ (inSym M false :: suf))
        (q := .loadX1 b) (q' := .loadX2 b) (xp := xp) (wp := 0) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M true)
        (hw (inSym M false :: suf) (by simp; omega) xp (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self] using
          hw (inSym M true :: inSym M false :: suf) (by simp; omega) xp (by omega) (by omega))
        (by simp [transition])
      have s2 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀ (inSym M true :: inSym M false :: suf))
        (q := .loadX2 b) (q' := .loadX3) (xp := xp) (wp := 0) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M b)
        (hw (inSym M true :: inSym M false :: suf) (by simp; omega) xp (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self] using
          (hw (inSym M b :: inSym M true :: inSym M false :: suf) (by simp; omega) xp
            (by omega) (by omega)))
        (by simp [transition])
      have s3 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀
          (inSym M b :: inSym M true :: inSym M false :: suf))
        (q := .loadX3) (q' := .loadX4) (xp := xp) (wp := 0) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M true)
        (hw (inSym M b :: inSym M true :: inSym M false :: suf) (by simp; omega) xp
          (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self] using
          (hw (inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf) (by simp; omega)
            xp (by omega) (by omega)))
        (by simp [transition])
      have s4 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀
          (inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf))
        (q := .loadX4) (q' := .loadX5) (xp := xp) (wp := 0) (dx := 0) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M true)
        (hw (inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf) (by simp; omega)
          xp (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self] using
          (hw (inSym M true :: inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf)
            (by simp; omega) xp (by omega) (by omega)))
        (by simp [transition])
      have s5 := push_step M p ip (x := x) (kBits := kBits) (wBits := wBits) (cntBits := cntBits)
        (stks := Function.update (fun _ => []) M.tm.k₀
          (inSym M true :: inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf))
        (q := .loadX5) (q' := .loadX0) (xp := xp) (wp := 0) (dx := -1) (dw := 0)
        (k₀ := M.tm.k₀) (a := inSym M true)
        (hw (inSym M true :: inSym M true :: inSym M b :: inSym M true :: inSym M false :: suf)
          (by simp; omega) xp (by omega) (by omega))
        (by simpa [Function.update_idem, Function.update_self, sub_eq_add_neg, xp] using
          (hw (inSym M true :: inSym M true :: inSym M true :: inSym M b :: inSym M true ::
            inSym M false :: suf) (by simp; omega) ((r : ℤ) - 1) (by omega) (by omega)))
        (by simp [transition])
      have hcons : inSym M true :: inSym M true :: inSym M true :: inSym M b :: inSym M true ::
          inSym M false :: suf =
          ((((x.drop r).map xBitEnc).flatten ++ false :: bitEncode wBits).map (inSym M)) := by
        rw [hdrop]; rfl
      simp only [Function.update_idem, Function.update_self, SignType.coe_zero, add_zero,
        SignType.coe_neg, SignType.coe_one] at s0 s1 s2 s3 s4 s5
      have hxp : xp + -1 = (r : ℤ) - 1 := by omega
      rw [hxp, hcons] at s5
      exact s0.join (s1.join (s2.join (s3.join (s4.join (s5.join (ih (by omega)))))))
  have h1 := hseekW wBits.length 0 (by simp) (Nat.zero_le _)
  have h2 := hloadW wBits.length le_rfl
  simp only [List.drop_length, show bitEncode ([] : List Bool) = [] from rfl, List.map_nil,
    Function.update_eq_self_iff.mpr rfl] at h2
  have h3 := hseekX x.length 0 (by simp) (Nat.zero_le _)
  have h4 := hloadX x.length le_rfl
  simp only [List.drop_length, List.map_nil, List.flatten_nil, List.nil_append] at h4
  exact h1.join (h2.join (h3.join h4))

/-! ### Section 8: Phase 3b (Simulating the verifier `FinTM2` and reading its output) -/

private def liftStk {T : FinTM2} (S : ∀ k, List (T.Γ k)) (hS : Relevant T S) :
    ∀ k : T.K, List (Sym T k) := fun k =>
  (S k).attachWith (· ∈ (relevant_finite T k).toFinset) fun a ha =>
    (mem_relevant_finset_iff T k a).mpr (hS k a ha)

private theorem liftStk_update_cons {T : FinTM2} (S : ∀ k, List (T.Γ k)) (hS : Relevant T S)
    {k : T.K} {a : T.Γ k} (ha : a ∈ (relevant_finite T k).toFinset)
    (hS' : Relevant T (Function.update S k (a :: S k))) :
    liftStk (Function.update S k (a :: S k)) hS' =
      Function.update (liftStk S hS) k (⟨a, ha⟩ :: liftStk S hS k) := by
  funext k'
  by_cases hk : k' = k
  · subst hk; simp [liftStk]
  · simp [liftStk, Function.update_of_ne hk]

private theorem liftStk_update_tail {T : FinTM2} (S : ∀ k, List (T.Γ k)) (hS : Relevant T S)
    {k : T.K} (hS' : Relevant T (Function.update S k (S k).tail)) :
    liftStk (Function.update S k (S k).tail) hS' =
      Function.update (liftStk S hS) k (liftStk S hS k).tail := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp only [liftStk, Function.update_self]
    have htail : ∀ (l : List (T.Γ k')) (P : T.Γ k' → Prop) (h : ∀ a ∈ l, P a)
        (ht : ∀ a ∈ l.tail, P a), l.tail.attachWith P ht = (l.attachWith P h).tail := by
      intro l P h ht; cases l <;> rfl
    exact htail (S k') _ _ _
  · simp [liftStk, Function.update_of_ne hk]

private theorem sim_stepAux {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits cntBits : List Bool} {S_win : ℕ} (ip : Fin (y.length + 2))
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hq : q ∈ allStmts M.tm) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) (hS : Relevant M.tm S) (H : ℕ),
      (∀ k, (S k).length ≤ H) → H + pushCount q + 1 ≤ S_win →
      let c' := TM2.stepAux q v S
      ∃ (hS' : Relevant M.tm c'.stk), (∀ k, (c'.stk k).length ≤ H + pushCount q) ∧
        match c'.l with
        | some l' =>
          ReachesInWindow M p S_win
            (view (some (.sim ⟨q, hq⟩ v false)) ip
              (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
            (view (some (.sim ⟨M.tm.m l', mem_allStmts_m M.tm l'⟩ c'.var false)) ip
              (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk c'.stk hS')) [])
        | none =>
          ReachesInWindow M p S_win
            (view (some (.sim ⟨q, hq⟩ v false)) ip
              (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
            (view (some .readOut) ip
              { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk c'.stk hS') with
                stkPos := Function.update (fun k => ((c'.stk k).length : ℤ)) M.tm.k₁
                  (((c'.stk M.tm.k₁).length : ℤ) - 1) } []) := by
  induction q with
  | push k f q' ih =>
    intro v S hS H hH hWin
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by classical exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hfv : f v ∈ (relevant_finite M.tm k).toFinset :=
      push_mem_relevant_of_mem_allStmts hq v
    have hS1 : Relevant M.tm (Function.update S k (f v :: S k)) := by
      intro k' z hz
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (mem_relevant_finset_iff M.tm k' _).mp hfv
        · exact hS k' z hz
      · rw [Function.update_of_ne hk] at hz; exact hS k' z hz
    have hH1 : ∀ k', (Function.update S k (f v :: S k) k').length ≤ H + 1 := by
      intro k'
      by_cases hk : k' = k
      · subst hk; simp; have := hH k'; omega
      · rw [Function.update_of_ne hk]; have := hH k'; omega
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    have hw1 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits)
      (stks := Function.update (liftStk S hS) k (⟨f v, hfv⟩ :: liftStk S hS k))
      (fun k' => by
        rw [← liftStk_update_cons S hS hfv hS1]; simp only [liftStk, List.length_attachWith]
        have := hH1 k'; simp [pushCount] at hWin; omega)
    have s0 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.push k f q', hq⟩ v false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
        (view (some (.sim ⟨q', hq'⟩ v false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits
            (liftStk (Function.update S k (f v :: S k)) hS1)) []) := by
      rw [liftStk_update_cons S hS hfv hS1]
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      simp only [transition]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp [runWS]) rfl (by simp [runWS]) rfl (by simp [runWS]) rfl (by simp [runWS])
        (fun _ => rfl) (fun _ => by simp [runWS])
        (stkTape_pushStk (liftStk S hS) k ⟨f v, hfv⟩)
        (stkPos_pushStk (liftStk S hS) k ⟨f v, hfv⟩)
    obtain ⟨hS', hH', hrest⟩ := ih hq' v (Function.update S k (f v :: S k)) hS1 (H + 1) hH1
      (by simp [pushCount] at hWin ⊢; omega)
    refine ⟨hS', fun k' => by have := hH' k'; simp [pushCount]; omega, ?_⟩
    cases hl : (TM2.stepAux (.push k f q') v S).l with
    | some l' =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join hrest
    | none =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join hrest
  | peek k f q' ih =>
    intro v S hS H hH hWin
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by classical exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    let wsMid : WorkState M.tm p.natDegree :=
      { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS) with
        stkPos := Function.update (fun k' => ((liftStk S hS k').length : ℤ)) k
          (((liftStk S hS k).length : ℤ) - 1) }
    have hwMid : HeadsInWindow S_win wsMid := by
      simp only [HeadsInWindow, window, Finset.mem_Icc, wsMid, runWS]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, fun k' => ?_⟩
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, Order.le_sub_one_iff, tsub_le_iff_right]
        simp only [liftStk, List.length_attachWith]; have := hH k'; omega
      · rw [Function.update_of_ne hk]
        simp only [liftStk, List.length_attachWith]; have := hH k'; omega
    have s0 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.peek k f q', hq⟩ v false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
        (view (some (.sim ⟨.peek k f q', hq⟩ v true)) ip wsMid []) := by
      apply ReachesInWindow.single _ hw0 hwMid
      rw [step_view]
      simp only [transition, Bool.false_eq_true, ↓reduceIte]
      refine command_apply_view (moveInputPos_zero _)
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        (fun _ => rfl) (fun _ => by simp [wsMid, runWS])
        (fun k' a => by by_cases hk : k' = k <;> simp [moveStk, hk, writeCell, wsMid, runWS])
        (fun k' a => by
          by_cases hk : k' = k
          · subst hk; simp [moveStk, wsMid, runWS]; omega
          · simp [moveStk, hk, wsMid, runWS])
    have hread : (readSym k fun a => stkTape (liftStk S hS k) a (wsMid.stkPos k)).map Subtype.val =
        (S k).head? := by
      cases hsk : S k with
      | nil =>
        have hlk : liftStk S hS k = [] := by simp [liftStk, hsk]
        have hpos : wsMid.stkPos k = -1 := by simp [wsMid, hlk]
        rw [hlk, hpos, readSym_stkTape_empty]; rfl
      | cons b t =>
        have hbt : b ∈ (relevant_finite M.tm k).toFinset :=
          (mem_relevant_finset_iff M.tm k b).mpr (hS k b (by simp [hsk]))
        have hlk : liftStk S hS k = ⟨b, hbt⟩ ::
            t.attachWith (· ∈ (relevant_finite M.tm k).toFinset)
              (fun a ha => (mem_relevant_finset_iff M.tm k a).mpr
                (hS k a (by simp [hsk, ha]))) := by
          simp [liftStk, hsk]
        have hpos : wsMid.stkPos k = (t.length : ℤ) := by
          simp [wsMid, hlk]
        rw [hlk, hpos]
        have hr := readSym_stkTape_cons ⟨b, hbt⟩
          (t.attachWith (· ∈ (relevant_finite M.tm k).toFinset)
            (fun a ha => (mem_relevant_finset_iff M.tm k a).mpr (hS k a (by simp [hsk, ha]))))
        simp only [List.length_attachWith] at hr
        rw [hr]; rfl
    have s1 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.peek k f q', hq⟩ v true)) ip wsMid [])
        (view (some (.sim ⟨q', hq'⟩ (f v (S k).head?) false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) []) := by
      apply ReachesInWindow.single _ hwMid hw0
      rw [step_view]
      simp only [transition, ↓reduceIte, tapeFn_apply_tStk]
      have hread' : (readSym k fun a => wsMid.stkTape k a (wsMid.stkPos k)).map Subtype.val =
          (S k).head? := hread
      rw [hread']
      refine command_apply_view (moveInputPos_zero _)
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        (fun _ => rfl) (fun _ => by simp [wsMid, runWS])
        (fun k' a => by by_cases hk : k' = k <;> simp [moveStk, hk, writeCell, wsMid, runWS])
        (fun k' a => by
          by_cases hk : k' = k
          · subst hk; simp [moveStk, wsMid, runWS]
          · simp [moveStk, hk, wsMid, runWS])
    obtain ⟨hS', hH', hrest⟩ := ih hq' (f v (S k).head?) S hS H hH (by simpa [pushCount] using hWin)
    refine ⟨hS', hH', ?_⟩
    cases hl : (TM2.stepAux (.peek k f q') v S).l with
    | some l' =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join (s1.join hrest)
    | none =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join (s1.join hrest)
  | pop k f q' ih =>
    intro v S hS H hH hWin
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by classical exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hS1 : Relevant M.tm (Function.update S k (S k).tail) := by
      intro k' z hz
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self] at hz
        exact hS k' z (List.mem_of_mem_tail hz)
      · rw [Function.update_of_ne hk] at hz; exact hS k' z hz
    have hH1 : ∀ k', (Function.update S k (S k).tail k').length ≤ H := by
      intro k'
      by_cases hk : k' = k
      · subst hk; simp; have := hH k'; omega
      · rw [Function.update_of_ne hk]; exact hH k'
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    have hw1 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits)
      (stks := liftStk (Function.update S k (S k).tail) hS1)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH1 k'; omega)
    let wsMid : WorkState M.tm p.natDegree :=
      { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS) with
        stkPos := Function.update (fun k' => ((liftStk S hS k').length : ℤ)) k
          (((liftStk S hS k).length : ℤ) - 1) }
    have hwMid : HeadsInWindow S_win wsMid := by
      simp only [HeadsInWindow, window, Finset.mem_Icc, wsMid, runWS]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, fun k' => ?_⟩
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, Order.le_sub_one_iff, tsub_le_iff_right]
        simp only [liftStk, List.length_attachWith]; have := hH k'; omega
      · rw [Function.update_of_ne hk]
        simp only [liftStk, List.length_attachWith]; have := hH k'; omega
    have s0 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.pop k f q', hq⟩ v false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
        (view (some (.sim ⟨.pop k f q', hq⟩ v true)) ip wsMid []) := by
      apply ReachesInWindow.single _ hw0 hwMid
      rw [step_view]
      simp only [transition, Bool.false_eq_true, ↓reduceIte]
      refine command_apply_view (moveInputPos_zero _)
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
        (fun _ => rfl) (fun _ => by simp [wsMid, runWS])
        (fun k' a => by by_cases hk : k' = k <;> simp [moveStk, hk, writeCell, wsMid, runWS])
        (fun k' a => by
          by_cases hk : k' = k
          · subst hk; simp [moveStk, wsMid, runWS]; omega
          · simp [moveStk, hk, wsMid, runWS])
    have s1 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.pop k f q', hq⟩ v true)) ip wsMid [])
        (view (some (.sim ⟨q', hq'⟩ (f v (S k).head?) false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits
            (liftStk (Function.update S k (S k).tail) hS1)) []) := by
      apply ReachesInWindow.single _ hwMid hw1
      rw [step_view]
      simp only [transition, ↓reduceIte, tapeFn_apply_tStk]
      by_cases hnil : S k = []
      · have hlk : liftStk S hS k = [] := by simp [liftStk, hnil]
        have hr : readSym k (fun a => wsMid.stkTape k a (wsMid.stkPos k)) = none := by
          simp only [wsMid, runWS, Function.update_self, hlk, List.length_nil, Nat.cast_zero,
            zero_sub]
          exact readSym_stkTape_empty k
        rw [hr, liftStk_update_tail S hS hS1]
        have hhd : (S k).head? = none := by simp [hnil]
        rw [hhd]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
          rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
          (fun _ => rfl) (fun _ => by simp [wsMid, runWS])
          (fun k' a => by
            by_cases hk : k' = k
            · subst hk; simp [moveStk, writeCell, wsMid, runWS, hlk]
            · simp [moveStk, hk, writeCell, wsMid, runWS])
          (fun k' a => by
            by_cases hk : k' = k
            · subst hk; simp [moveStk, wsMid, runWS, hlk]
            · simp [moveStk, hk, wsMid, runWS])
      · obtain ⟨b, t, hsk⟩ := List.exists_cons_of_ne_nil hnil
        have hbt : b ∈ (relevant_finite M.tm k).toFinset :=
          (mem_relevant_finset_iff M.tm k b).mpr (hS k b (by simp [hsk]))
        let lt : List (Sym M.tm k) :=
          t.attachWith (· ∈ (relevant_finite M.tm k).toFinset)
            (fun a ha => (mem_relevant_finset_iff M.tm k a).mpr (hS k a (by simp [hsk, ha])))
        have hlk : liftStk S hS k = ⟨b, hbt⟩ :: lt := by simp [liftStk, hsk, lt]
        have hr : readSym k (fun a => wsMid.stkTape k a (wsMid.stkPos k)) = some ⟨b, hbt⟩ := by
          simp only [wsMid, runWS, Function.update_self, hlk, List.length_cons, Nat.cast_add,
            Nat.cast_one, add_sub_cancel_right]
          exact readSym_stkTape_cons ⟨b, hbt⟩ lt
        rw [hr, liftStk_update_tail S hS hS1]
        have hhd : (S k).head? = some b := by simp [hsk]
        rw [hhd]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
          rfl (by simp [wsMid, runWS]) rfl (by simp [wsMid, runWS])
          (fun _ => rfl) (fun _ => by simp [wsMid, runWS])
          (fun k' a => by
            by_cases hk : k' = k
            · subst hk
              simp only [eraseStk, ↓reduceIte, writeCell, wsMid, runWS, hlk,
                Function.update_self, List.tail_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one, add_sub_cancel_right]
              exact stkTape_erase ⟨b, hbt⟩ lt a
            · simp [eraseStk, hk, writeCell, wsMid, runWS])
          (fun k' a => by
            by_cases hk : k' = k
            · subst hk; simp [eraseStk, wsMid, runWS, hlk]
            · simp [eraseStk, hk, wsMid, runWS])
    obtain ⟨hS', hH', hrest⟩ := ih hq' (f v (S k).head?) (Function.update S k (S k).tail) hS1 H hH1
      (by simpa [pushCount] using hWin)
    refine ⟨hS', hH', ?_⟩
    cases hl : (TM2.stepAux (.pop k f q') v S).l with
    | some l' =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join (s1.join hrest)
    | none =>
      simp only [TM2.stepAux] at hl hrest ⊢
      rw [hl] at hrest
      exact s0.join (s1.join hrest)
  | load a q' ih =>
    intro v S hS H hH hWin
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by classical exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    have s0 : ReachesInWindow M p S_win
        (view (some (.sim ⟨.load a q', hq⟩ v false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
        (view (some (.sim ⟨q', hq'⟩ (a v) false)) ip
          (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) []) := by
      apply ReachesInWindow.single _ hw0 hw0
      rw [step_view]; simp only [transition]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    obtain ⟨hS', hH', hrest⟩ := ih hq' (a v) S hS H hH (by simpa [pushCount] using hWin)
    refine ⟨hS', hH', ?_⟩
    cases hl : (TM2.stepAux (.load a q') v S).l with
    | some l' =>
      simp only [TM2.stepAux] at hl hrest ⊢; rw [hl] at hrest; exact s0.join hrest
    | none =>
      simp only [TM2.stepAux] at hl hrest ⊢; rw [hl] at hrest; exact s0.join hrest
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hS H hH hWin
    have hq₁ : q₁ ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by
        classical exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
    have hq₂ : q₂ ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (by
        classical exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    cases hfv : f v with
    | true =>
      have s0 : ReachesInWindow M p S_win
          (view (some (.sim ⟨.branch f q₁ q₂, hq⟩ v false)) ip
            (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
          (view (some (.sim ⟨q₁, hq₁⟩ v false)) ip
            (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) []) := by
        apply ReachesInWindow.single _ hw0 hw0
        rw [step_view]; simp only [transition, hfv, ↓reduceIte]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      obtain ⟨hS', hH', hrest⟩ := ih₁ hq₁ v S hS H hH (by simp [pushCount] at hWin; omega)
      dsimp only [TM2.stepAux]
      rw [hfv]
      dsimp only [cond]
      refine ⟨hS', (fun k' => by simp only [pushCount]; have := hH' k'; omega), ?_⟩
      cases hl : (TM2.stepAux q₁ v S).l with
      | some l' => rw [hl] at hrest; exact s0.join hrest
      | none => rw [hl] at hrest; exact s0.join hrest
    | false =>
      have s0 : ReachesInWindow M p S_win
          (view (some (.sim ⟨.branch f q₁ q₂, hq⟩ v false)) ip
            (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) [])
          (view (some (.sim ⟨q₂, hq₂⟩ v false)) ip
            (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS)) []) := by
        apply ReachesInWindow.single _ hw0 hw0
        rw [step_view]; simp only [transition, hfv, Bool.false_eq_true, ↓reduceIte]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      obtain ⟨hS', hH', hrest⟩ := ih₂ hq₂ v S hS H hH (by simp [pushCount] at hWin; omega)
      dsimp only [TM2.stepAux]
      rw [hfv]
      dsimp only [cond]
      refine ⟨hS', (fun k' => by simp only [pushCount]; have := hH' k'; omega), ?_⟩
      cases hl : (TM2.stepAux q₂ v S).l with
      | some l' => rw [hl] at hrest; exact s0.join hrest
      | none => rw [hl] at hrest; exact s0.join hrest
  | goto f =>
    intro v S hS H hH hWin
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    refine ⟨hS, fun k' => by simp only [TM2.stepAux, pushCount, add_zero]; exact hH k', ?_⟩
    simp only [TM2.stepAux]
    apply ReachesInWindow.single _ hw0 hw0
    rw [step_view]; simp only [transition]
    exact command_apply_view (moveInputPos_zero _)
      rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
      (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
  | halt =>
    intro v S hS H hH hWin
    have hw0 := runWS_inWindow (D := p.natDegree) (S := S_win) (x := x) (kBits := kBits)
      (wBits := wBits) (cntBits := cntBits) (stks := liftStk S hS)
      (fun k' => by simp only [liftStk, List.length_attachWith]; have := hH k'; omega)
    have hw1 : HeadsInWindow S_win
        { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk S hS) with
          stkPos := Function.update (fun k => ((S k).length : ℤ)) M.tm.k₁
            (((S M.tm.k₁).length : ℤ) - 1) } := by
      simp only [HeadsInWindow, window, Finset.mem_Icc, runWS]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, fun k' => ?_⟩
      by_cases hk : k' = M.tm.k₁
      · subst hk; simp; have := hH M.tm.k₁; omega
      · rw [Function.update_of_ne hk]; have := hH k'; omega
    refine ⟨hS, fun k' => by simp only [TM2.stepAux, pushCount, add_zero]; exact hH k', ?_⟩
    simp only [TM2.stepAux]
    apply ReachesInWindow.single _ hw0 hw1
    rw [step_view]; simp only [transition]
    refine command_apply_view (moveInputPos_zero _)
      rfl (by simp [runWS]) rfl (by simp [runWS]) rfl (by simp [runWS]) rfl (by simp [runWS])
      (fun _ => rfl) (fun _ => by simp [runWS])
      (fun k' a => by by_cases hk : k' = M.tm.k₁ <;> simp [moveStk, hk, writeCell, runWS])
      (fun k' a => by
        by_cases hk : k' = M.tm.k₁
        · subst hk; simp [moveStk, runWS, liftStk]; omega
        · simp [moveStk, hk, runWS, liftStk])

private theorem sim_verifier_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits cntBits : List Bool} {S_win : ℕ} (ip : Fin (y.length + 2))
    (hS : (bitEncode (x, wBits)).length +
      maxPush M.tm * M.time.eval (bitEncode (x, wBits)).length + 1 ≤ S_win) :
    ReachesInWindow M p S_win
      (view (some (.sim ⟨M.tm.m M.tm.main, mem_allStmts_m M.tm M.tm.main⟩ M.tm.initialState false))
        ip (runWS M.tm p.natDegree x kBits wBits cntBits
          (Function.update (fun _ => []) M.tm.k₀ ((bitEncode (x, wBits)).map (inSym M)))) [])
      (view (some (if R (x, wBits) then Control.incCount else Control.incW)) ip
        (runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => [])) []) := by
  have hsteps : ∀ (t : ℕ) (c₀ c₁ : M.tm.Cfg) (l₀ : M.tm.Λ)
      (hS₀ : Relevant M.tm c₀.stk) (H : ℕ),
      c₀.l = some l₀ → c₁.l = none →
      (flip bind M.tm.step)^[t] (some c₀) = some c₁ →
      (∀ k, (c₀.stk k).length ≤ H) → H + maxPush M.tm * t + 1 ≤ S_win →
      ∃ hS₁ : Relevant M.tm c₁.stk,
        ReachesInWindow M p S_win
          (view (some (.sim ⟨M.tm.m l₀, mem_allStmts_m M.tm l₀⟩ c₀.var false)) ip
            (runWS M.tm p.natDegree x kBits wBits cntBits (liftStk c₀.stk hS₀)) [])
          (view (some .readOut) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk c₁.stk hS₁) with
              stkPos := Function.update (fun k => ((c₁.stk k).length : ℤ)) M.tm.k₁
                (((c₁.stk M.tm.k₁).length : ℤ) - 1) } []) := by
    intro t
    induction t with
    | zero =>
      intro c₀ c₁ l₀ _ _ hl₀ hl₁ hev _ _
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hev
      rw [hev, hl₁] at hl₀; cases hl₀
    | succ t ih =>
      intro c₀ c₁ l₀ hS₀ H hl₀ hl₁ hev hH hWin
      rw [Function.iterate_succ_apply] at hev
      have hstep0 : flip bind M.tm.step (some c₀) =
          some (TM2.stepAux (M.tm.m l₀) c₀.var c₀.stk) := by
        cases c₀; simp only at hl₀; subst hl₀; rfl
      rw [hstep0] at hev
      have hpm := pushCount_m_le M.tm l₀
      obtain ⟨hS', hH', haux⟩ := sim_stepAux M p (x := x) (kBits := kBits) (wBits := wBits)
        (cntBits := cntBits) (S_win := S_win) ip (M.tm.m l₀) (mem_allStmts_m M.tm l₀)
        c₀.var c₀.stk hS₀ H hH
        (by
          have : maxPush M.tm ≤ maxPush M.tm * (t + 1) :=
            Nat.le_mul_of_pos_right (maxPush M.tm) (Nat.succ_pos t)
          omega)
      let c' : M.tm.Cfg := TM2.stepAux (M.tm.m l₀) c₀.var c₀.stk
      cases hl' : c'.l with
      | none =>
        have ht0 : t = 0 := by
          cases t with
          | zero => rfl
          | succ t' =>
            have hstep1 : flip bind M.tm.step (some c') = none := by
              cases h : c'
              rw [h] at hl'; dsimp at hl'; subst hl'; rfl
            have hiterNone : ∀ k, (flip bind M.tm.step)^[k] none = none := by
              intro k; induction k with
              | zero => rfl
              | succ k ihk =>
                rw [Function.iterate_succ_apply,
                  show flip bind M.tm.step none = none from rfl, ihk]
            have hev' : (flip bind M.tm.step)^[t' + 1] (some c') = some c₁ := hev
            rw [Function.iterate_succ_apply, hstep1, hiterNone] at hev'
            cases hev'
        subst ht0
        have heq : c' = c₁ := Option.some.inj hev
        subst heq
        change match c'.l with | some _ => _ | none => _ at haux
        rw [hl'] at haux
        exact ⟨hS', haux⟩
      | some l' =>
        change match c'.l with | some _ => _ | none => _ at haux
        rw [hl'] at haux
        obtain ⟨hS₁, hrest⟩ := ih c' c₁ l' hS'
          (H + maxPush M.tm) hl' hl₁ hev
          (fun k => by dsimp only [c']; have := hH' k; omega)
          (by rw [Nat.mul_succ] at hWin; omega)
        exact ⟨hS₁, haux.join hrest⟩
  have hout := M.outputsFun (x, wBits)
  let inList := (bitEncode (x, wBits)).map M.inputAlphabet.symm
  let outSym := M.outputAlphabet.symm (R (x, wBits))
  have hS₀ : Relevant M.tm (initList M.tm inList).stk := relevant_initList M.tm inList
  have hH₀ : ∀ k, ((initList M.tm inList).stk k).length ≤ (bitEncode (x, wBits)).length := fun k =>
    (initList_stk_length_le M.tm inList k).trans (by simp [inList])
  have hliftInit : liftStk (initList M.tm inList).stk hS₀ =
      Function.update (fun _ => []) M.tm.k₀ ((bitEncode (x, wBits)).map (inSym M)) := by
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk
      have hmap : ∀ (l : List Bool) (hp : ∀ a ∈ l.map M.inputAlphabet.symm,
            a ∈ (relevant_finite M.tm M.tm.k₀).toFinset),
          (l.map M.inputAlphabet.symm).attachWith _ hp = l.map (inSym M) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons b t iht =>
          intro hp
          simp only [List.map_cons, List.attachWith_cons, List.cons.injEq]
          exact ⟨rfl, iht _⟩
      simp only [liftStk, initList, ↓reduceDIte, Function.update_self, inList]
      exact hmap (bitEncode (x, wBits)) _
    · simp [liftStk, initList, hk]
  have heval : (flip bind M.tm.step)^[hout.steps] (some (initList M.tm inList)) =
      some (haltList M.tm [outSym]) := by
    simpa [inList, outSym, bitEncode, BitstringEncoding.toEncoding] using hout.evals_in_steps
  obtain ⟨hS₁, hrun⟩ := hsteps hout.steps (initList M.tm inList) (haltList M.tm [outSym])
    M.tm.main hS₀ (bitEncode (x, wBits)).length rfl rfl heval hH₀
    (by have := hout.steps_le_m; have : maxPush M.tm * hout.steps ≤
          maxPush M.tm * M.time.eval (bitEncode (x, wBits)).length :=
          Nat.mul_le_mul_left _ this; omega)
  rw [hliftInit] at hrun
  -- Final `readOut` step pops `outSym` from `M.tm.k₁`, leaving all stacks empty at `0`:
  have hOutRel : outSym ∈ (relevant_finite M.tm M.tm.k₁).toFinset :=
    (mem_relevant_finset_iff M.tm M.tm.k₁ outSym).mpr (hS₁ M.tm.k₁ outSym (by simp [haltList]))
  have hliftHalt : liftStk (haltList M.tm [outSym]).stk hS₁ =
      Function.update (fun _ => []) M.tm.k₁ [⟨outSym, hOutRel⟩] := by
    funext k
    by_cases hk : k = M.tm.k₁
    · subst hk; simp [liftStk, haltList]
    · simp [liftStk, haltList, hk]
  have hposZero : Function.update (fun k => (((haltList M.tm [outSym]).stk k).length : ℤ)) M.tm.k₁
      ((((haltList M.tm [outSym]).stk M.tm.k₁).length : ℤ) - 1) = fun _ => 0 := by
    funext k
    by_cases hk : k = M.tm.k₁
    · subst hk; simp [haltList]
    · simp [haltList, hk]
  have hwRead : HeadsInWindow S_win
      { runWS M.tm p.natDegree x kBits wBits cntBits (liftStk (haltList M.tm [outSym]).stk hS₁) with
        stkPos := Function.update (fun k => (((haltList M.tm [outSym]).stk k).length : ℤ))
          M.tm.k₁ ((((haltList M.tm [outSym]).stk M.tm.k₁).length : ℤ) - 1) } := by
    rw [hposZero]
    simp only [HeadsInWindow, window, Finset.mem_Icc, runWS]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  have hwDone := runWS_inWindow (T := M.tm) (D := p.natDegree) (S := S_win) (x := x)
    (kBits := kBits) (wBits := wBits) (cntBits := cntBits) (stks := fun _ => []) (fun _ => by simp)
  have sRead : ReachesInWindow M p S_win
      (view (some .readOut) ip
        { runWS M.tm p.natDegree x kBits wBits cntBits
            (liftStk (haltList M.tm [outSym]).stk hS₁) with
          stkPos := Function.update (fun k => (((haltList M.tm [outSym]).stk k).length : ℤ))
            M.tm.k₁ ((((haltList M.tm [outSym]).stk M.tm.k₁).length : ℤ) - 1) } [])
      (view (some (if R (x, wBits) then Control.incCount else Control.incW)) ip
        (runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => [])) []) := by
    apply ReachesInWindow.single _ hwRead hwDone
    rw [step_view]
    have hread : readSym M.tm.k₁ (fun a =>
        stkTape (liftStk (haltList M.tm [outSym]).stk hS₁ M.tm.k₁)
        a (Function.update (fun k => (((haltList M.tm [outSym]).stk k).length : ℤ)) M.tm.k₁
          ((((haltList M.tm [outSym]).stk M.tm.k₁).length : ℤ) - 1) M.tm.k₁)) =
        some ⟨outSym, hOutRel⟩ := by
      rw [hliftHalt, hposZero]
      simpa using readSym_stkTape_cons ⟨outSym, hOutRel⟩ []
    simp only [transition, tapeFn_apply_tStk, runWS, hread]
    have hmo : M.outputAlphabet outSym = R (x, wBits) := M.outputAlphabet.apply_symm_apply _
    rw [hmo]
    refine command_apply_view (moveInputPos_zero _)
      rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
      (fun _ => rfl) (fun _ => by simp) (fun k' a => ?_) (fun k' a => ?_)
    · rw [hliftHalt, hposZero]
      by_cases hk : k' = M.tm.k₁
      · subst hk
        simp only [eraseStk, ↓reduceIte, writeCell, Function.update_self]
        simpa using stkTape_erase ⟨outSym, hOutRel⟩ [] a
      · simp [eraseStk, hk, writeCell]
    · rw [hposZero]
      by_cases hk : k' = M.tm.k₁ <;> simp [eraseStk, hk]
  exact hrun.join sRead

/-! ### Section 9: Phase 3c (Binary counter, witness loop) and Phase 4 (Comparison) -/

private theorem incCount_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2)) (c : ℕ)
    (hS : c.size + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some .incCount) ip
        (runWS M.tm p.natDegree x kBits wBits (encodeNat c) (fun _ => [])) [])
      (view (some .incW) ip
        (runWS M.tm p.natDegree x kBits wBits (encodeNat (c + 1)) (fun _ => [])) []) := by
  have hwCnt : ∀ (cl : List Bool) (cp : ℤ), -(S : ℤ) ≤ cp → cp ≤ S →
      HeadsInWindow S
        { runWS M.tm p.natDegree x kBits wBits cl (fun _ => []) with cntPos := cp } := by
    intro cl cp h1 h2
    simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨h1, h2⟩,
      fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  -- Walk forward flipping `true`s to `false` until first `false` or `none`, write `true`:
  have hwalk : ∀ (suf pre : List Bool), pre.length + suf.length + 1 ≤ S →
      ∃ pos ≤ (pre ++ ClosestBinarySucc.incBits suf).length,
        ReachesInWindow M p S
          (view (some .incCount) ip
            { runWS M.tm p.natDegree x kBits wBits (pre ++ suf) (fun _ => []) with
              cntPos := pre.length } [])
          (view (some .rewindCount) ip
            { runWS M.tm p.natDegree x kBits wBits (pre ++ ClosestBinarySucc.incBits suf)
                (fun _ => []) with
              cntPos := (pos : ℤ) - 1 } []) := by
    intro suf
    induction suf with
    | nil =>
      intro pre hlen
      have hw0 := hwCnt (pre ++ []) pre.length (by omega) (by simp at hlen; omega)
      have hw1 := hwCnt (pre ++ [true]) ((pre.length : ℤ) - 1) (by omega) (by simp at hlen; omega)
      refine ⟨pre.length, by simp [ClosestBinarySucc.incBits],
        ReachesInWindow.single ?_ hw0 (by simpa [ClosestBinarySucc.incBits] using hw1)⟩
      rw [step_view]
      have hrc : listTape (pre ++ []) (pre.length : ℤ) = none := by simpa using listTape_at_len pre
      simp only [transition, tapeFn_apply_tCnt, runWS, hrc]
      refine command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp)
        (by
          simp only [writeCell, ClosestBinarySucc.incBits, List.append_nil]
          exact listTape_update_append pre true)
        (by simp; omega)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | cons b t ih =>
      intro pre hlen
      cases b with
      | false =>
        have hw0 := hwCnt (pre ++ false :: t) pre.length (by omega) (by simp at hlen; omega)
        have hw1 := hwCnt (pre ++ true :: t) ((pre.length : ℤ) - 1) (by omega)
          (by simp at hlen; omega)
        refine ⟨pre.length, by simp [ClosestBinarySucc.incBits],
          ReachesInWindow.single ?_ hw0 (by simpa [ClosestBinarySucc.incBits] using hw1)⟩
        rw [step_view]
        have hrc : listTape (pre ++ false :: t) (pre.length : ℤ) = some false := by
          simp [listTape_at_nat]
        simp only [transition, tapeFn_apply_tCnt, runWS, hrc]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp)
          (by
            simp only [writeCell, ClosestBinarySucc.incBits]
            exact listTape_update_mid pre t false true)
          (by simp; omega)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      | true =>
        have hw0 := hwCnt (pre ++ true :: t) pre.length (by omega) (by simp at hlen; omega)
        have hw1 := hwCnt ((pre ++ [false]) ++ t) (pre ++ [false]).length
          (by simp; omega) (by simp at hlen ⊢; omega)
        have s0 : ReachesInWindow M p S
            (view (some .incCount) ip
              { runWS M.tm p.natDegree x kBits wBits (pre ++ true :: t) (fun _ => []) with
                cntPos := pre.length } [])
            (view (some .incCount) ip
              { runWS M.tm p.natDegree x kBits wBits ((pre ++ [false]) ++ t) (fun _ => []) with
                cntPos := (pre ++ [false]).length } []) := by
          apply ReachesInWindow.single _ hw0 hw1
          rw [step_view]
          have hrc : listTape (pre ++ true :: t) (pre.length : ℤ) = some true := by
            simp [listTape_at_nat]
          simp only [transition, tapeFn_apply_tCnt, runWS, hrc]
          refine command_apply_view (moveInputPos_zero _)
            rfl (by simp) rfl (by simp) rfl (by simp)
            (by simp only [writeCell, List.append_assoc]
                exact listTape_update_mid pre t true false)
            (by simp)
            (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        obtain ⟨pos, hpos, s1⟩ := ih (pre ++ [false]) (by simp at hlen ⊢; omega)
        exact ⟨pos, by simpa [ClosestBinarySucc.incBits, List.append_assoc] using hpos,
          by simpa [ClosestBinarySucc.incBits, List.append_assoc] using s0.join s1⟩
  have hlenC : (encodeNat c).length = c.size := MetaMathlibExt.BinaryNatEncoding.length_encodeNat c
  have hlenC1 : (encodeNat (c + 1)).length ≤ c.size + 1 := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    have hlt := Nat.lt_size_self c
    rw [Nat.size_le, pow_succ]
    omega
  have hrew : ∀ (pos : ℕ), pos ≤ (encodeNat (c + 1)).length →
      ReachesInWindow M p S
        (view (some .rewindCount) ip
          { runWS M.tm p.natDegree x kBits wBits (encodeNat (c + 1)) (fun _ => []) with
            cntPos := (pos : ℤ) - 1 } [])
        (view (some .incW) ip
          (runWS M.tm p.natDegree x kBits wBits (encodeNat (c + 1)) (fun _ => [])) []) := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hw0 := hwCnt (encodeNat (c + 1)) ((0 : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwCnt (encodeNat (c + 1)) 0 (by omega) (by omega)
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrc : listTape (encodeNat (c + 1)) ((0 : ℤ) - 1) = none := by
        simpa using listTape_at_neg_one _
      simp only [transition, tapeFn_apply_tCnt, runWS, hrc]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ pos ih =>
      intro hle
      have hw0 := hwCnt (encodeNat (c + 1)) (((pos + 1 : ℕ) : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwCnt (encodeNat (c + 1)) ((pos : ℤ) - 1) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .rewindCount) ip
            { runWS M.tm p.natDegree x kBits wBits (encodeNat (c + 1)) (fun _ => []) with
              cntPos := ((pos + 1 : ℕ) : ℤ) - 1 } [])
          (view (some .rewindCount) ip
            { runWS M.tm p.natDegree x kBits wBits (encodeNat (c + 1)) (fun _ => []) with
              cntPos := (pos : ℤ) - 1 } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrc : listTape (encodeNat (c + 1)) (((pos + 1 : ℕ) : ℤ) - 1) =
            some ((encodeNat (c + 1))[pos]'(by omega)) := by
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this]; exact (listTape_at_nat _ pos).trans (List.getElem?_eq_getElem (by omega))
        simp only [transition, tapeFn_apply_tCnt, runWS, hrc]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp; omega)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (by omega))
  obtain ⟨pos, hpos, h1⟩ := hwalk (encodeNat c) [] (by simp [hlenC]; omega)
  simp only [List.nil_append, ClosestBinarySucc.incBits_encodeNat] at hpos h1
  exact h1.join (hrew pos hpos)

private theorem incW_next_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits cntBits : List Bool} {S m n : ℕ} (ip : Fin (y.length + 2))
    (hn : n + 1 < 2 ^ m) (hS : m + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some .incW) ip
        (runWS M.tm p.natDegree x kBits (natToBits m n) cntBits (fun _ => [])) [])
      (view (some .loadWSeek) ip
        (runWS M.tm p.natDegree x kBits (natToBits m (n + 1)) cntBits (fun _ => [])) []) := by
  obtain ⟨k, hkm, hcur, hnxt⟩ := natToBits_succ_split hn
  let suf := (natToBits m n).drop (k + 1)
  have hwW : ∀ (wl : List Bool) (wp : ℤ), -(S : ℤ) ≤ wp → wp ≤ S →
      HeadsInWindow S
        { runWS M.tm p.natDegree x kBits wl cntBits (fun _ => []) with wPos := wp } := by
    intro wl wp h1 h2
    simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨h1, h2⟩, ⟨by omega, by omega⟩,
      fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  have hflip : ∀ (j i : ℕ), i + j = k →
      ReachesInWindow M p S
        (view (some .incW) ip
          { runWS M.tm p.natDegree x kBits
            (List.replicate i false ++ List.replicate j true ++ false :: suf) cntBits (fun _ => [])
            with wPos := i } [])
        (view (some .rewindW) ip
          { runWS M.tm p.natDegree x kBits
            (List.replicate k false ++ true :: suf) cntBits (fun _ => [])
            with wPos := (k : ℤ) - 1 } []) := by
    intro j
    induction j with
    | zero =>
      intro i hij
      have hik : i = k := by omega
      subst hik
      have hw0 := hwW (List.replicate i false ++ false :: suf) i (by omega) (by omega)
      have hw1 := hwW (List.replicate i false ++ true :: suf) ((i : ℤ) - 1) (by omega) (by omega)
      simp only [List.replicate_zero, List.append_nil]
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrw : listTape (List.replicate i false ++ false :: suf) (i : ℤ) = some false := by
        rw [listTape_at_nat, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.sub_self]; rfl
      simp only [transition, tapeFn_apply_tW, runWS, hrw]
      refine command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) ?_ (by simp; omega) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      have := listTape_update_mid (List.replicate i false) suf false true
      simpa [writeCell] using this
    | succ j ih =>
      intro i hij
      have hsplit : List.replicate i false ++ List.replicate (j + 1) true ++ false :: suf =
          List.replicate i false ++ true :: (List.replicate j true ++ false :: suf) := by
        rw [List.replicate_succ, List.append_assoc]; rfl
      have hsplit2 : List.replicate (i + 1) false ++ List.replicate j true ++ false :: suf =
          List.replicate i false ++ false :: (List.replicate j true ++ false :: suf) := by
        rw [List.replicate_succ', List.append_assoc, List.append_assoc]; rfl
      have hw0 := hwW (List.replicate i false ++ List.replicate (j + 1) true ++ false :: suf) i
        (by omega) (by omega)
      have hw1 := hwW (List.replicate (i + 1) false ++ List.replicate j true ++ false :: suf)
        ((i + 1 : ℕ) : ℤ) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .incW) ip
            { runWS M.tm p.natDegree x kBits
              (List.replicate i false ++ List.replicate (j + 1) true ++ false :: suf) cntBits
              (fun _ => []) with wPos := i } [])
          (view (some .incW) ip
            { runWS M.tm p.natDegree x kBits
              (List.replicate (i + 1) false ++ List.replicate j true ++ false :: suf) cntBits
              (fun _ => []) with wPos := (i + 1 : ℕ) } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrw : listTape (List.replicate i false ++ List.replicate (j + 1) true ++ false :: suf)
            (i : ℤ) = some true := by
          rw [hsplit, listTape_at_nat, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self]; rfl
        simp only [transition, tapeFn_apply_tW, runWS, hrw]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) ?_ (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        rw [hsplit, hsplit2]
        simpa [writeCell] using listTape_update_mid (List.replicate i false)
          (List.replicate j true ++ false :: suf) true false
      exact s0.join (ih (i + 1) (by omega))
  have hrew : ∀ (pos : ℕ), pos ≤ k →
      ReachesInWindow M p S
        (view (some .rewindW) ip
          { runWS M.tm p.natDegree x kBits (natToBits m (n + 1)) cntBits (fun _ => []) with
            wPos := (pos : ℤ) - 1 } [])
        (view (some .loadWSeek) ip
          (runWS M.tm p.natDegree x kBits (natToBits m (n + 1)) cntBits (fun _ => [])) []) := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hw0 := hwW (natToBits m (n + 1)) ((0 : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwW (natToBits m (n + 1)) 0 (by omega) (by omega)
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrw : listTape (natToBits m (n + 1)) ((0 : ℤ) - 1) = none := by
        simpa using listTape_at_neg_one _
      simp only [transition, tapeFn_apply_tW, runWS, hrw]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ pos ih =>
      intro hle
      have hw0 := hwW (natToBits m (n + 1)) (((pos + 1 : ℕ) : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwW (natToBits m (n + 1)) ((pos : ℤ) - 1) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .rewindW) ip
            { runWS M.tm p.natDegree x kBits (natToBits m (n + 1)) cntBits (fun _ => []) with
              wPos := ((pos + 1 : ℕ) : ℤ) - 1 } [])
          (view (some .rewindW) ip
            { runWS M.tm p.natDegree x kBits (natToBits m (n + 1)) cntBits (fun _ => []) with
              wPos := (pos : ℤ) - 1 } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrw : listTape (natToBits m (n + 1)) (((pos + 1 : ℕ) : ℤ) - 1) =
            some ((natToBits m (n + 1))[pos]'(by rw [natToBits_length]; omega)) := by
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this]; exact (listTape_at_nat _ pos).trans
            (List.getElem?_eq_getElem (by rw [natToBits_length]; omega))
        simp only [transition, tapeFn_apply_tW, runWS, hrw]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp; omega) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (by omega))
  have h1 := hflip k 0 (Nat.zero_add k)
  simp only [List.replicate_zero, List.nil_append] at h1
  rw [← hcur, ← hnxt] at h1
  exact h1.join (hrew k le_rfl)

private theorem incW_done_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits cntBits : List Bool} {S m : ℕ} (ip : Fin (y.length + 2))
    (hS : m + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some .incW) ip
        (runWS M.tm p.natDegree x kBits (natToBits m (2 ^ m - 1)) cntBits (fun _ => [])) [])
      (view (some (.cmp true)) ip
        { runWS M.tm p.natDegree x kBits (List.replicate m false) cntBits (fun _ => []) with
          wPos := m } []) := by
  rw [natToBits_two_pow_sub_one]
  have hwW : ∀ (wl : List Bool) (wp : ℤ), -(S : ℤ) ≤ wp → wp ≤ S →
      HeadsInWindow S
        { runWS M.tm p.natDegree x kBits wl cntBits (fun _ => []) with wPos := wp } := by
    intro wl wp h1 h2
    simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨h1, h2⟩, ⟨by omega, by omega⟩,
      fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  have hwalk : ∀ (j i : ℕ), i + j = m →
      ReachesInWindow M p S
        (view (some .incW) ip
          { runWS M.tm p.natDegree x kBits
            (List.replicate i false ++ List.replicate j true) cntBits (fun _ => []) with
            wPos := i } [])
        (view (some (.cmp true)) ip
          { runWS M.tm p.natDegree x kBits (List.replicate m false) cntBits (fun _ => []) with
            wPos := m } []) := by
    intro j
    induction j with
    | zero =>
      intro i him
      have hi : i = m := by omega
      subst hi
      have hw0 := hwW (List.replicate i false) i (by omega) (by omega)
      simp only [List.replicate_zero, List.append_nil]
      apply ReachesInWindow.single _ hw0 hw0
      rw [step_view]
      have hrw : listTape (List.replicate i false) (i : ℤ) = none := by
        simpa using listTape_at_len (List.replicate i false)
      simp only [transition, tapeFn_apply_tW, runWS, hrw]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ j ih =>
      intro i him
      have hsplit : List.replicate i false ++ List.replicate (j + 1) true =
          List.replicate i false ++ true :: List.replicate j true := by
        rw [List.replicate_succ]
      have hsplit2 : List.replicate (i + 1) false ++ List.replicate j true =
          List.replicate i false ++ false :: List.replicate j true := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hw0 := hwW (List.replicate i false ++ List.replicate (j + 1) true) i
        (by omega) (by omega)
      have hw1 := hwW (List.replicate (i + 1) false ++ List.replicate j true)
        ((i + 1 : ℕ) : ℤ) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .incW) ip
            { runWS M.tm p.natDegree x kBits
              (List.replicate i false ++ List.replicate (j + 1) true) cntBits (fun _ => []) with
              wPos := i } [])
          (view (some .incW) ip
            { runWS M.tm p.natDegree x kBits
              (List.replicate (i + 1) false ++ List.replicate j true) cntBits (fun _ => []) with
              wPos := (i + 1 : ℕ) } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrw : listTape (List.replicate i false ++ List.replicate (j + 1) true) (i : ℤ) =
            some true := by
          rw [hsplit, listTape_at_nat, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.sub_self]; rfl
        simp only [transition, tapeFn_apply_tW, runWS, hrw]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) ?_ (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        rw [hsplit, hsplit2]
        simpa [writeCell] using listTape_update_mid (List.replicate i false)
          (List.replicate j true) true false
      exact s0.join (ih (i + 1) (by omega))
  have h0 := hwalk m 0 (Nat.zero_add m)
  simp only [List.replicate_zero, List.nil_append, Nat.cast_zero] at h0
  exact h0

private theorem witness_loop_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2))
    (hS : x.length + p.eval x.length + (6 * x.length + 3 * p.eval x.length + 1) +
      maxPush M.tm * M.time.eval (6 * x.length + 3 * p.eval x.length + 1) + 2 ≤ S) :
    let m := p.eval x.length
    let total := ((Finset.range (2 ^ m)).filter fun n => R (x, natToBits m n) = true).card
    ReachesInWindow M p S
      (view (some .loadWSeek) ip
        (runWS M.tm p.natDegree x kBits (List.replicate m false) [] (fun _ => [])) [])
      (view (some (.cmp true)) ip
        { runWS M.tm p.natDegree x kBits (List.replicate m false) (encodeNat total) (fun _ => [])
          with wPos := m } []) := by
  let m := p.eval x.length
  have hbitLen : ∀ n, (bitEncode (x, natToBits m n)).length = 6 * x.length + 3 * m + 1 := by
    intro n
    have hlenW : (bitEncode (natToBits m n)).length = 3 * m := by
      have : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons b t ih =>
          change ([true, b, false] ++ bitEncode t).length = 3 * (t.length + 1)
          rw [List.length_append, ih]; simp; omega
      rw [this, natToBits_length]
    change (delimit (bitEncode x) ++ bitEncode (natToBits m n)).length = _
    rw [List.length_append, delimit_bitEncode_listBool, List.length_append, length_flatten_xBitEnc,
      hlenW]
    simp; omega
  have hloop : ∀ (rem n c : ℕ), 2 ^ m - n = rem → n < 2 ^ m → c ≤ n →
      let cnt := c + ((Finset.Ico n (2 ^ m)).filter fun j => R (x, natToBits m j) = true).card
      ReachesInWindow M p S
        (view (some .loadWSeek) ip
          (runWS M.tm p.natDegree x kBits (natToBits m n) (encodeNat c) (fun _ => [])) [])
        (view (some (.cmp true)) ip
          { runWS M.tm p.natDegree x kBits (List.replicate m false) (encodeNat cnt) (fun _ => [])
            with wPos := m } []) := by
    intro rem
    induction rem with
    | zero => intro n c hrem hn _; omega
    | succ rem ih =>
      intro n c hrem hn hcn
      have hload := load_input_run M p ip (x := x) (kBits := kBits) (wBits := natToBits m n)
        (cntBits := encodeNat c) (S := S)
        (by rw [natToBits_length, hbitLen n]; dsimp only [m]; omega)
      have hsim := sim_verifier_run M p ip (x := x) (kBits := kBits) (wBits := natToBits m n)
        (cntBits := encodeNat c) (S_win := S)
        (by rw [hbitLen n]; dsimp only [m]; omega)
      let c' := if R (x, natToBits m n) then c + 1 else c
      have hinc : ReachesInWindow M p S
          (view (some (if R (x, natToBits m n) then Control.incCount else Control.incW)) ip
            (runWS M.tm p.natDegree x kBits (natToBits m n) (encodeNat c) (fun _ => [])) [])
          (view (some .incW) ip
            (runWS M.tm p.natDegree x kBits (natToBits m n) (encodeNat c') (fun _ => [])) []) := by
        cases hR : R (x, natToBits m n) with
        | true =>
          have hcsz : c.size ≤ m := by
            rw [Nat.size_le]; omega
          simpa [c', hR] using incCount_run M p ip (x := x) (kBits := kBits)
            (wBits := natToBits m n) (S := S) c (by dsimp only [m] at hcsz; omega)
        | false =>
          simpa [c', hR] using ReachesInWindow.refl (M := M) (p := p) (S := S)
            (runWS_inWindow (D := p.natDegree) (S := S) (fun _ => by simp))
      have hstep1 := hload.join (hsim.join hinc)
      by_cases hlast : n + 1 < 2 ^ m
      · have hnext := incW_next_run M p ip (x := x) (kBits := kBits) (cntBits := encodeNat c')
          (S := S) hlast (by dsimp only [m]; omega)
        have hrest := ih (n + 1) c' (by omega) hlast (by dsimp [c']; split_ifs <;> omega)
        have hico : Finset.Ico n (2 ^ m) = insert n (Finset.Ico (n + 1) (2 ^ m)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hcard : c' + ((Finset.Ico (n + 1) (2 ^ m)).filter
              fun j => R (x, natToBits m j) = true).card =
            c + ((Finset.Ico n (2 ^ m)).filter fun j => R (x, natToBits m j) = true).card := by
          rw [hico, Finset.filter_insert]
          cases hR : R (x, natToBits m n) with
          | true =>
            simp only [c', hR, ↓reduceIte, Finset.card_insert_of_notMem
              (show n ∉ (Finset.Ico (n + 1) (2 ^ m)).filter _ by simp)]
            omega
          | false =>
            simp [c', hR]
        rw [hcard] at hrest
        exact hstep1.join (hnext.join hrest)
      · have hneq : n = 2 ^ m - 1 := by omega
        have hdone := incW_done_run M p ip (x := x) (kBits := kBits) (cntBits := encodeNat c')
          (S := S) (m := m) (by dsimp only [m]; omega)
        rw [← hneq] at hdone
        have hico : Finset.Ico n (2 ^ m) = {n} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        have hcard : c' = c + ((Finset.Ico n (2 ^ m)).filter
            fun j => R (x, natToBits m j) = true).card := by
          rw [hico, Finset.filter_singleton]
          cases hR : R (x, natToBits m n) <;> simp [c', hR]
        rw [← hcard]
        exact hstep1.join hdone
  have h0 := hloop (2 ^ m) 0 0 (by simp) (Nat.two_pow_pos m) le_rfl
  rw [natToBits_zero, show encodeNat 0 = [] from rfl, zero_add, Nat.Ico_zero_eq_range] at h0
  exact h0

private theorem cmp_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits wBits cntBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2))
    (wp : ℤ) (hwp1 : -(S : ℤ) ≤ wp) (hwp2 : wp ≤ S)
    (hS : max kBits.length cntBits.length + 1 ≤ S) :
    ∃ ws', ReachesInWindow M p S
      (view (some (.cmp true)) ip
        { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with wPos := wp } [])
      (view none ip ws' [decide (bitsVal kBits ≤ bitsVal cntBits)]) := by
  let N := max kBits.length cntBits.length
  have hloop : ∀ (rem i : ℕ) (le : Bool), N - i = rem → i ≤ N →
      ∃ ws', ReachesInWindow M p S
        (view (some (.cmp le)) ip
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            kPos := i, cntPos := i, wPos := wp } [])
        (view none ip ws' [decide (bitsVal (kBits.drop i) < bitsVal (cntBits.drop i) ∨
          (bitsVal (kBits.drop i) = bitsVal (cntBits.drop i) ∧ le = true))]) := by
    intro rem
    induction rem with
    | zero =>
      intro i le hrem hi
      have hiN : i = N := by omega
      have hkd : kBits.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hcd : cntBits.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hw0 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            kPos := i, cntPos := i, wPos := wp } := by
        simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hwp1, hwp2⟩, ⟨by omega, by omega⟩,
          fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
      refine ⟨_, ReachesInWindow.single ?_ hw0 hw0⟩
      rw [step_view]
      have hrk : listTape kBits (i : ℤ) = none := by
        rw [listTape_at_nat, List.getElem?_eq_none (by omega)]
      have hrc : listTape cntBits (i : ℤ) = none := by
        rw [listTape_at_nat, List.getElem?_eq_none (by omega)]
      simp only [transition, tapeFn_apply_tK, tapeFn_apply_tCnt, runWS, hrk, hrc, hkd, hcd,
        show bitsVal [] = 0 from rfl, lt_self_iff_false, true_and, false_or]
      have hleEq : [le] = [decide (le = true)] := by cases le <;> rfl
      rw [← hleEq]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ih =>
      intro i le hrem hi
      have hilt : i < N := by omega
      have hne : kBits[i]? ≠ none ∨ cntBits[i]? ≠ none := by
        by_cases hk : i < kBits.length
        · left; simp [List.getElem?_eq_getElem hk]
        · right; have hc : i < cntBits.length := by omega
          simp [List.getElem?_eq_getElem hc]
      let ok := kBits[i]?
      let oc := cntBits[i]?
      let bk := ok.getD false
      let bc := oc.getD false
      let le' := if bk == bc then le else bc
      have hw0 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            kPos := i, cntPos := i, wPos := wp } := by
        simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hwp1, hwp2⟩, ⟨by omega, by omega⟩,
          fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
      have hw1 : HeadsInWindow S
          { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
            kPos := (i + 1 : ℕ), cntPos := (i + 1 : ℕ), wPos := wp } := by
        simp only [HeadsInWindow, window, Finset.mem_Icc, runWS, List.length_nil]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hwp1, hwp2⟩, ⟨by omega, by omega⟩,
          fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
      have s0 : ReachesInWindow M p S
          (view (some (.cmp le)) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
              kPos := i, cntPos := i, wPos := wp } [])
          (view (some (.cmp le')) ip
            { runWS M.tm p.natDegree x kBits wBits cntBits (fun _ => []) with
              kPos := (i + 1 : ℕ), cntPos := (i + 1 : ℕ), wPos := wp } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrk : listTape kBits (i : ℤ) = ok := rfl
        have hrc : listTape cntBits (i : ℤ) = oc := rfl
        simp only [transition, tapeFn_apply_tK, tapeFn_apply_tCnt, runWS, hrk, hrc]
        cases hok : ok <;> cases hoc : oc
        · exfalso; rcases hne with h | h <;> exact h (by assumption)
        all_goals
          simp only [le', bk, bc, hok, hoc]
          exact command_apply_view (moveInputPos_zero _)
            rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
            (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      obtain ⟨ws', s1⟩ := ih (i + 1) le' (by omega) (by omega)
      have hhdK : (kBits.drop i).headD false = bk := by
        simp only [bk, ok]; cases h : kBits[i]? with
        | none =>
          have hge : kBits.length ≤ i := List.getElem?_eq_none_iff.mp h
          rw [List.drop_eq_nil_of_le hge]; rfl
        | some b =>
          have hlt : i < kBits.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
          rw [List.drop_eq_getElem_cons hlt]
          rw [List.getElem?_eq_getElem hlt] at h
          simp [Option.some.inj h]
      have hhdC : (cntBits.drop i).headD false = bc := by
        simp only [bc, oc]; cases h : cntBits[i]? with
        | none =>
          have hge : cntBits.length ≤ i := List.getElem?_eq_none_iff.mp h
          rw [List.drop_eq_nil_of_le hge]; rfl
        | some b =>
          have hlt : i < cntBits.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; cases h
          rw [List.drop_eq_getElem_cons hlt]
          rw [List.getElem?_eq_getElem hlt] at h
          simp [Option.some.inj h]
      have htlK : (kBits.drop i).tail = kBits.drop (i + 1) := by
        rw [← List.drop_one, List.drop_drop, Nat.add_comm]
      have htlC : (cntBits.drop i).tail = cntBits.drop (i + 1) := by
        rw [← List.drop_one, List.drop_drop, Nat.add_comm]
      have hstepIff : (bitsVal (kBits.drop (i + 1)) < bitsVal (cntBits.drop (i + 1)) ∨
            (bitsVal (kBits.drop (i + 1)) = bitsVal (cntBits.drop (i + 1)) ∧ le' = true)) ↔
          (bitsVal (kBits.drop i) < bitsVal (cntBits.drop i) ∨
            (bitsVal (kBits.drop i) = bitsVal (cntBits.drop i) ∧ le = true)) := by
        rw [bitsVal_headD_tail (kBits.drop i), bitsVal_headD_tail (cntBits.drop i),
          hhdK, hhdC, htlK, htlC]
        dsimp only [le']
        cases bk <;> cases bc <;> cases le <;> simp <;> omega
      have hdecEq : decide (bitsVal (kBits.drop (i + 1)) < bitsVal (cntBits.drop (i + 1)) ∨
            (bitsVal (kBits.drop (i + 1)) = bitsVal (cntBits.drop (i + 1)) ∧ le' = true)) =
          decide (bitsVal (kBits.drop i) < bitsVal (cntBits.drop i) ∨
            (bitsVal (kBits.drop i) = bitsVal (cntBits.drop i) ∧ le = true)) := by
        simp only [decide_eq_decide]; exact hstepIff
      rw [hdecEq] at s1
      exact ⟨ws', s0.join s1⟩
  obtain ⟨ws', hrun⟩ := hloop N 0 true (by simp) (Nat.zero_le _)
  have hiff : (bitsVal kBits < bitsVal cntBits ∨ (bitsVal kBits = bitsVal cntBits ∧ True)) ↔
      bitsVal kBits ≤ bitsVal cntBits := by simp; omega
  have hdec : decide (bitsVal kBits < bitsVal cntBits ∨
      (bitsVal kBits = bitsVal cntBits ∧ True)) = decide (bitsVal kBits ≤ bitsVal cntBits) := by
    simp only [decide_eq_decide]; exact hiff
  simp only [List.drop_zero, Nat.cast_zero] at hrun
  rw [hdec] at hrun
  exact ⟨ws', hrun⟩

/-! ### Section 10: Space bound and main theorem -/

private def windowBound {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  let m := p.eval n
  let inLen := 6 * n + 3 * m + 1
  n + m + inLen + maxPush M.tm * M.time.eval inLen + 3

private theorem eval_poly_le_pow (q : Polynomial ℕ) :
    ∃ A B : ℕ, ∀ n : ℕ, q.eval n ≤ A * n ^ q.natDegree + B := by
  let C := ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i
  refine ⟨C, C, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  by_cases hn : n = 0
  · subst hn
    have h0 : ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * 0 ^ i ≤ C := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases i with
      | zero => simp
      | succ i => simp
    omega
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    calc ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * n ^ q.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact Nat.pow_le_pow_right h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = C * n ^ q.natDegree := by rw [← Finset.sum_mul]
      _ ≤ C * n ^ q.natDegree + C := Nat.le_add_right _ _

private theorem windowBound_le_pow {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) :
    ∃ d A B : ℕ, ∀ n : ℕ,
      ntapes M.tm p.natDegree * (2 * windowBound M p n + 1) ≤ A * n ^ d + B := by
  let q : Polynomial ℕ :=
    Polynomial.X + p + (Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + 1) +
      Polynomial.C (maxPush M.tm) *
        M.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + 1) + Polynomial.C 3
  have hq : ∀ n, windowBound M p n = q.eval n := by
    intro n
    simp [q, windowBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp]
  obtain ⟨A, B, hAB⟩ := eval_poly_le_pow q
  refine ⟨q.natDegree, ntapes M.tm p.natDegree * (2 * A),
    ntapes M.tm p.natDegree * (2 * B + 1), fun n => ?_⟩
  have hle := hAB n
  rw [← hq n] at hle
  calc ntapes M.tm p.natDegree * (2 * windowBound M p n + 1)
      ≤ ntapes M.tm p.natDegree * (2 * (A * n ^ q.natDegree + B) + 1) := by gcongr
    _ = ntapes M.tm p.natDegree * (2 * A) * n ^ q.natDegree +
        ntapes M.tm p.natDegree * (2 * B + 1) := by ring

private theorem simulate_input {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    (f : List Bool → ℕ)
    (hf : ∀ x, f x = Set.ncard {w : Fin (p.eval x.length) → Bool | R (x, List.ofFn w) = true})
    (y : List Bool) :
    ∃ t, (machine M p).ComputesInTimeAndSpace y [thresholdLang f y]
      t (ntapes M.tm p.natDegree * (2 * windowBound M p y.length + 1)) := by
  let S := windowBound M p y.length
  have hpath : ∃ cfg : SimCfg M.tm p y, cfg.Halted ∧ cfg.output = [thresholdLang f y] ∧
      ReachesInWindow M p S ((machine M p).initCfg y) cfg := by
    cases hdec : bitDecode (α := List Bool × ℕ) y with
    | none =>
      have hout : thresholdLang f y = false := by simp [thresholdLang, hdec]
      obtain ⟨ip, ws, hreach⟩ :=
        parse_reject_invalid M p hdec (S := S) (by dsimp [S, windowBound]; omega)
      exact ⟨view none ip ws [false], rfl, by simp [view, hout], hreach⟩
    | some xk =>
      rcases xk with ⟨x, k⟩
      obtain ⟨rest, hy, rfl⟩ := (bitDecode_pair_listBool_nat_iff y x k).mp hdec
      have hout : thresholdLang f y = decide (decodeNat rest ≤ f x) := by simp [thresholdLang, hdec]
      have hxlen : x.length ≤ y.length := by
        rw [hy, List.length_append, delimit_bitEncode_listBool, List.length_append,
          length_flatten_xBitEnc]
        omega
      have hmle : p.eval x.length ≤ p.eval y.length := eval_mono p hxlen
      have hinle : 6 * x.length + 3 * p.eval x.length + 1 ≤
          6 * y.length + 3 * p.eval y.length + 1 := by omega
      have htmle : M.time.eval (6 * x.length + 3 * p.eval x.length + 1) ≤
          M.time.eval (6 * y.length + 3 * p.eval y.length + 1) := eval_mono M.time hinle
      have hS_y : y.length + 2 ≤ S := by dsimp [S, windowBound]; omega
      have hS_loop : x.length + p.eval x.length + (6 * x.length + 3 * p.eval x.length + 1) +
          maxPush M.tm * M.time.eval (6 * x.length + 3 * p.eval x.length + 1) + 2 ≤ S := by
        have hmul := Nat.mul_le_mul_left (maxPush M.tm) htmle
        dsimp [S, windowBound]; omega
      have h1 := parse_valid_prefix M p x hy (S := S) (by omega)
      obtain ⟨ip, h2⟩ := copyK_and_rewind M p hy hS_y
      have h3 := eval_poly_run M p (x := x) (kBits := normalizeNat rest) ip (S := S)
        (by omega) (by omega)
      rw [afterParse_eq_runWS] at h3
      have h4 := witness_loop_run M p (kBits := normalizeNat rest) ip hS_loop
      let total := ((Finset.range (2 ^ p.eval x.length)).filter
        fun n => R (x, natToBits (p.eval x.length) n) = true).card
      have htot_eq : total = f x := by
        rw [hf x, ncard_witnesses_eq_filter_range]
      have htot_le : total ≤ 2 ^ p.eval x.length := by
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hlenCnt : (encodeNat total).length ≤ p.eval x.length + 1 := by
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
        have := Nat.two_pow_pos (p.eval x.length); omega
      have hlenK : (normalizeNat rest).length ≤ y.length + 1 := by
        have := length_normalizeNat_le rest
        have hr : rest.length ≤ y.length := by rw [hy, List.length_append]; omega
        omega
      obtain ⟨ws', h5⟩ := cmp_run M p ip (x := x) (kBits := normalizeNat rest)
        (wBits := List.replicate (p.eval x.length) false) (cntBits := encodeNat total)
        ((p.eval x.length : ℕ) : ℤ) (by omega) (by omega) (S := S) (by omega)
      have hbitsEq : decide (bitsVal (normalizeNat rest) ≤ bitsVal (encodeNat total)) =
          thresholdLang f y := by
        rw [bitsVal_normalizeNat, bitsVal_encodeNat, htot_eq, hout]
      rw [hbitsEq] at h5
      exact ⟨view none ip ws' [thresholdLang f y], rfl, rfl,
        h1.join (h2.join (h3.join (h4.join h5)))⟩
  obtain ⟨cfg, hhalt, hout, path, hhead, hlast, hwin⟩ := hpath
  exact ⟨path.length, MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨path, hhead, hlast ▸ hhalt, hlast ▸ hout, le_rfl, hwin.space_le⟩⟩

end

end Implementation

/-- **Threshold languages of #P functions are in PSPACE.** For every function $f$ in $\#P$,
the threshold language of $f$, which accepts a bitstring exactly when it decodes, under the
canonical bitstring encoding of pairs, to a pair $(x, k)$ of a bitstring $x$ and a natural
number $k$ with $k \le f(x)$, is in PSPACE.

Source: L. G. Valiant, "The
complexity of enumeration and reliability problems" (1979); S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009, Theorem 9.3 (#P ⊆ PSPACE in the
threshold-language form). -/
public theorem sharpP_threshold_pspace :
    ∀ f ∈ SharpP, thresholdLang f ∈ PSPACE := by
  classical
  rintro f ⟨p, R, ⟨M⟩, hf⟩
  choose runtime hr using fun y => simulate_input M p f hf y
  let time (n : ℕ) := Finset.univ.sup fun v : Fin n → Bool => runtime (List.ofFn v)
  have hmem : langOf (thresholdLang f) ∈ Cslib.Turing.MultiTapeTM.DSPACE
      (fun n => Internal.ntapes M.tm p.natDegree * (2 * windowBound M p n + 1)) := by
    refine ⟨1, 0, time, Internal.ntapes M.tm p.natDegree, Internal.Control M.tm p, inferInstance,
      Internal.machine M p, fun y => ?_⟩
    have hle : runtime y ≤ time y.length := by
      simpa only [List.ofFn_get] using (Finset.le_sup (s := Finset.univ)
        (f := fun v : Fin y.length → Bool => runtime (List.ofFn v)) (Finset.mem_univ y.get))
    obtain ⟨hd, ht, hs⟩ := hr y
    have hind : thresholdLang f y = Turing.MultiTapeTM.indicator (langOf (thresholdLang f)) y := by
      cases h : thresholdLang f y <;> simp [Turing.MultiTapeTM.indicator, langOf, h]
    rw [hind] at hd
    exact ⟨hd, ht.mono hle, by simpa using hs⟩
  obtain ⟨d, A, B, hbound⟩ := windowBound_le_pow M p
  exact Set.mem_iUnion.mpr ⟨d, Cslib.Turing.MultiTapeTM.DSPACE_mono A B hbound hmem⟩

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE
