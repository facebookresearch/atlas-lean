/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Walk
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Correct

/-! # Parsing, validating, and computing unary parameters for MINIMUM BISECTION -/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.Prepare

open Turing Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp Cslib.CookLevin
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.MinBisection.Internal.Correct

/- Stacks holding the raw input, reversed adjacency bits, and all unary reduction parameters. -/
inductive K
  | input | matrix | sizeK | n | origSize | pairSize | remR | boundK
  | mC | mD | loD | twoM | work | aux | t1 | t2
  deriving DecidableEq

instance instFintypeK : Fintype K := Fintype.ofList
  [.input, .matrix, .sizeK, .n, .origSize, .pairSize, .remR, .boundK,
    .mC, .mD, .loD, .twoM, .work, .aux, .t1, .t2]
  (by intro k; cases k <;> decide)

/- Raw bit stacks and unary counter stacks. -/
@[reducible] def Γ : K → Type
  | .input | .matrix => Bool
  | _ => Sym

/- Ten sequential unary counter additions forming `mC`, `mD`, `loD`, and `twoM`. -/
inductive CopyStep
  | bToC | nToC | kToC | bToD | nToD | rToD | nToLoD | cToLoD | loDTo2M | dTo2M
  deriving DecidableEq

instance instFintypeCopyStep : Fintype CopyStep := Fintype.ofList
  [.bToC, .nToC, .kToC, .bToD, .nToD, .rToD, .nToLoD, .cToLoD, .loDTo2M, .dTo2M]
  (by intro s; cases s <;> decide)

def copySrc : CopyStep → K
  | .bToC | .bToD => .origSize
  | .nToC | .nToD | .nToLoD => .n
  | .kToC => .sizeK
  | .rToD => .remR
  | .cToLoD => .mC
  | .loDTo2M => .loD
  | .dTo2M => .mD

def copyDst : CopyStep → K
  | .bToC | .nToC | .kToC => .mC
  | .bToD | .nToD | .rToD => .mD
  | .nToLoD | .cToLoD => .loD
  | .loDTo2M | .dTo2M => .twoM

@[reducible] def copySrcU (s : CopyStep) : Γ (copySrc s) := by cases s <;> exact EmitSS.U

@[reducible] def copyDstU (s : CopyStep) : Γ (copyDst s) := by cases s <;> exact EmitSS.U

/- Preparation control labels. -/
inductive Lab
  | rk | rn | reverse | copyN | restoreN | triangle | triAdd | triRestore
  | cmpLen | cmpLen1 (o : Ordering) | cmpLen2 (o : Ordering)
  | cmpKN | cmpKN1 (o : Ordering) | cmpKN2 (o : Ordering)
  | copyNToR | restoreNToR | subHead | subDec | subRest
  | mulHead | mulBody | mulBack | mulRest
  | initCD | cp1 (s : CopyStep) | cp2 (s : CopyStep)
  | good | bad
  deriving DecidableEq

instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([.rk, .rn, .reverse, .copyN, .restoreN, .triangle, .triAdd, .triRestore,
    .cmpLen, .cmpLen1 .lt, .cmpLen1 .eq, .cmpLen1 .gt,
    .cmpLen2 .lt, .cmpLen2 .eq, .cmpLen2 .gt,
    .cmpKN, .cmpKN1 .lt, .cmpKN1 .eq, .cmpKN1 .gt,
    .cmpKN2 .lt, .cmpKN2 .eq, .cmpKN2 .gt,
    .copyNToR, .restoreNToR, .subHead, .subDec, .subRest,
    .mulHead, .mulBody, .mulBack, .mulRest, .initCD, .good, .bad] ++
    [.bToC, .nToC, .kToC, .bToD, .nToD, .rToD, .nToLoD, .cToLoD, .loDTo2M, .dTo2M].map .cp1 ++
    [.bToC, .nToC, .kToC, .bToD, .nToD, .rToD, .nToLoD, .cToLoD, .loDTo2M, .dTo2M].map .cp2)
  (by
    intro l
    cases l with
    | cmpLen1 o | cmpLen2 o | cmpKN1 o | cmpKN2 o => cases o <;> decide
    | cp1 s | cp2 s => cases s <;> decide
    | _ => decide)

def nextCopy : CopyStep → Lab
  | .bToC => .cp1 .nToC
  | .nToC => .cp1 .kToC
  | .kToC => .cp1 .bToD
  | .bToD => .cp1 .nToD
  | .nToD => .cp1 .rToD
  | .rToD => .cp1 .nToLoD
  | .nToLoD => .cp1 .cToLoD
  | .cToLoD => .cp1 .loDTo2M
  | .loDTo2M => .cp1 .dTo2M
  | .dTo2M => .good

def readU (a : K) (u : Γ a) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .input (fun _ o => o.isSome) <| .branch id
    (.pop .input (fun _ o => o.getD false) <| .branch id
      (.push a (fun _ => u) (.goto fun _ => self)) (.goto fun _ => next))
    (.goto fun _ => .bad)

def cmpLenOut (o : Ordering) : Lab := if o = .eq then .cmpKN else .bad

def cmpKNOut (o : Ordering) : Lab := if o = .gt then .bad else .copyNToR

/- Full parser, validator (`bits.length = (pairs n).length` and `k ≤ n`), and unary arithmetic. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rk => readU .sizeK EmitSS.U .rk .rn
  | .rn => readU .n EmitSS.U .rn .reverse
  | .reverse => splitB .input .matrix .origSize some id (fun _ => EmitSS.U) .reverse .copyN
  | .copyN => xfer .n [⟨.work, EmitSS.U⟩, ⟨.aux, EmitSS.U⟩] .copyN .restoreN
  | .restoreN => xfer .aux [⟨.n, EmitSS.U⟩] .restoreN .triangle
  | .triangle => decr .work .cmpLen .triAdd
  | .triAdd => xfer .work [⟨.pairSize, EmitSS.U⟩, ⟨.aux, EmitSS.U⟩] .triAdd .triRestore
  | .triRestore => xfer .aux [⟨.work, EmitSS.U⟩] .triRestore .triangle
  | .cmpLen => cmpStep .origSize .pairSize .t1 .t2 EmitSS.U EmitSS.U .cmpLen
      (.cmpLen1 .lt) (.cmpLen1 .eq) (.cmpLen1 .gt)
  | .cmpLen1 o => xfer .t1 [⟨.origSize, EmitSS.U⟩] (.cmpLen1 o) (.cmpLen2 o)
  | .cmpLen2 o => xfer .t2 [⟨.pairSize, EmitSS.U⟩] (.cmpLen2 o) (cmpLenOut o)
  | .cmpKN => cmpStep .sizeK .n .t1 .t2 EmitSS.U EmitSS.U .cmpKN
      (.cmpKN1 .lt) (.cmpKN1 .eq) (.cmpKN1 .gt)
  | .cmpKN1 o => xfer .t1 [⟨.sizeK, EmitSS.U⟩] (.cmpKN1 o) (.cmpKN2 o)
  | .cmpKN2 o => xfer .t2 [⟨.n, EmitSS.U⟩] (.cmpKN2 o) (cmpKNOut o)
  | .copyNToR => xfer .n [⟨.remR, EmitSS.U⟩, ⟨.aux, EmitSS.U⟩] .copyNToR .restoreNToR
  | .restoreNToR => xfer .aux [⟨.n, EmitSS.U⟩] .restoreNToR .subHead
  | .subHead => forHead .sizeK .aux EmitSS.U .subDec .subRest
  | .subDec => decr .remR .subHead .subHead
  | .subRest => xfer .aux [⟨.sizeK, EmitSS.U⟩] .subRest .mulHead
  | .mulHead => forHead .sizeK .aux EmitSS.U .mulBody .mulRest
  | .mulBody => xfer .remR [⟨.boundK, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .mulBody .mulBack
  | .mulBack => xfer .t1 [⟨.remR, EmitSS.U⟩] .mulBack .mulHead
  | .mulRest => xfer .aux [⟨.sizeK, EmitSS.U⟩] .mulRest .initCD
  | .initCD =>
    .push .mC (fun _ => EmitSS.U) <| .push .mC (fun _ => EmitSS.U) <|
    .push .mD (fun _ => EmitSS.U) <| .push .mD (fun _ => EmitSS.U) <|
    .goto fun _ => .cp1 .bToC
  | .cp1 s => xfer (copySrc s) [⟨copyDst s, copyDstU s⟩, ⟨.aux, EmitSS.U⟩] (.cp1 s) (.cp2 s)
  | .cp2 s => xfer .aux [⟨copySrc s, copySrcU s⟩] (.cp2 s) (nextCopy s)
  | .good | .bad => .halt

private theorem read_some {a : K} {u : Γ a} {self next : Lab}
    (hp : prog self = readU a u self next) (ha : a ≠ .input)
    (n m : ℕ) (r : List Bool) (v : Bool) (S : (k : K) → List (Γ k))
    (hi : S .input = List.replicate n true ++ false :: r) (hc : S a = cnt u m) :
    Run prog (n + 1) ⟨some self, v, S⟩
      ⟨some next, false, update (update S .input r) a (cnt u (n + m))⟩ := by
  induction n generalizing m v S with
  | zero =>
    have hs : update (update S K.input r) a (cnt u (0 + m)) = update S K.input r := by
      have hs' : (update S K.input r) a = cnt u m := by rw [update_of_ne ha, hc]
      rw [Nat.zero_add, ← hs', update_eq_self]
    have hh : S .input = false :: r := hi
    rw [hs]
    apply Run.single
    simp [hp, readU, TM2.stepAux, hh]
  | succ n ih =>
    let r' := List.replicate n true ++ false :: r
    let S' := update (update S K.input r') a (cnt u (m + 1))
    have hh : S .input = true :: r' := hi
    have r₁ : Run prog 1 ⟨some self, v, S⟩ ⟨some self, true, S'⟩ := by
      apply Run.single
      simp [hp, readU, TM2.stepAux, hh, S', ha, hc, cnt_succ]
    have r₂ := ih (m + 1) true S' (by simp [S', ha.symm, r']) (by simp [S'])
    have hf : update (update S' K.input r) a (cnt u (n + (m + 1))) =
        update (update S K.input r) a (cnt u (n + 1 + m)) := by
      have hnm : n + (m + 1) = n + 1 + m := by omega
      rw [hnm]
      funext k
      by_cases hki : k = .input
      · subst k; simp [ha.symm]
      by_cases hka : k = a
      · subst k; simp
      simp [S', hki, hka]
    rw [hf] at r₂
    exact (r₁.trans r₂).of_eq (by omega)

private theorem read_none {a : K} {u : Γ a} {self next : Lab}
    (hp : prog self = readU a u self next) (ha : a ≠ .input) (x : List Bool)
    (hx : readUnaryLength x = none) (v : Bool) (S : (k : K) → List (Γ k)) (hi : S .input = x) :
    ∃ w T, Run prog (x.length + 1) ⟨some self, v, S⟩ ⟨some .bad, w, T⟩ := by
  induction x generalizing v S with
  | nil => exact ⟨false, S, Run.single (by simp [hp, readU, TM2.stepAux, hi])⟩
  | cons b x ih =>
    cases b with
    | false => simp [readUnaryLength] at hx
    | true =>
      have hn : readUnaryLength x = none := by simpa [readUnaryLength] using hx
      let S' := update (update S K.input x) a (u :: S a)
      have r₁ : Run prog 1 ⟨some self, v, S⟩ ⟨some self, true, S'⟩ := by
        apply Run.single
        simp [hp, readU, TM2.stepAux, hi, S', ha]
      obtain ⟨w, T, h₂⟩ := ih hn true S' (by simp [S', ha.symm])
      exact ⟨w, T, (r₁.trans h₂).of_eq (by simp; omega)⟩

private theorem triangle_run (n p : ℕ) (v : Bool) (S : (k : K) → List (Γ k))
    (hw : S .work = cnt EmitSS.U n) (hp : S .pairSize = cnt EmitSS.U p) (ha : S .aux = []) :
    ∃ w T, Run prog ((n + 1) ^ 2) ⟨some .triangle, v, S⟩ ⟨some .cmpLen, w, T⟩ ∧
      T .work = [] ∧ T .pairSize = cnt EmitSS.U (p + EmitSS.tri n) ∧
      ∀ j, j ≠ .work → j ≠ .pairSize → T j = S j := by
  induction n generalizing p v S with
  | zero =>
    refine ⟨Flag.tag false, S, decr_run_zero (M := prog) (self := .triangle) rfl v hw,
      hw, ?_, fun _ _ _ => rfl⟩
    simpa only [EmitSS.tri, Nat.add_zero] using hp
  | succ n ih =>
    let S₁ := update S K.work (cnt EmitSS.U n)
    let S₂ := update S₁ K.pairSize (cnt EmitSS.U (n + p))
    have f₁ : Run prog 1 ⟨some .triangle, v, S⟩ ⟨some .triAdd, true, S₁⟩ :=
      decr_run_cnt (M := prog) (self := .triangle) rfl v hw
    have f₂ : Run prog (2 * n + 2) ⟨some .triAdd, true, S₁⟩ ⟨some .triangle, false, S₂⟩ :=
      copy_run (M := prog) (l₁ := .triAdd) (l₂ := .triRestore) rfl rfl (by decide) (by decide)
        (by decide) n p true S₁ (by simp [S₁]) (by simpa [S₁] using hp) (by simpa [S₁] using ha)
    obtain ⟨w, T, f₃, hTw, hTp, hTf⟩ := ih (n + p) false S₂
      (by simp [S₂, S₁]) (by simp [S₂]) (by simp [S₂, S₁, ha])
    refine ⟨w, T, ((f₁.trans f₂).trans f₃).of_eq (by ring), hTw, ?_, ?_⟩
    · rw [hTp, EmitSS.tri]; congr 1; omega
    · intro j hj hq
      rw [hTf j hj hq]
      simp [S₂, S₁, hj, hq]

private theorem sub_run (k n : ℕ) (hk : k ≤ n) (v : Bool) (S : (k : K) → List (Γ k))
    (hK : S .sizeK = cnt EmitSS.U k) (hA : S .aux = []) (hR : S .remR = cnt EmitSS.U n) :
    Run prog (3 * k + 2) ⟨some .subHead, v, S⟩
      ⟨some .mulHead, Flag.tag false, update S .remR (cnt EmitSS.U (n - k))⟩ := by
  let P : ℕ → ((j : K) → List (Γ j)) → Prop := fun i S' =>
    ∀ j, j ≠ .sizeK → j ≠ .aux → S' j = update S .remR (cnt EmitSS.U (n - i)) j
  have h0 : P 0 S := fun j _ _ => by
    by_cases hj : j = .remR
    · subst hj; simp [hR]
    · simp [hj]
  obtain ⟨S', hrun, h'k, h'a, h'P⟩ := forLoop_run (M := prog)
    (c := K.sizeK) (cd := .aux) (uc := EmitSS.U) (ucd := EmitSS.U)
    (head := .subHead) (body := .subDec) (rest := .subRest) (next := .mulHead)
    rfl rfl (by decide) k P
    (fun i S₁ S₂ h hP j h1 h2 => (h j h1 h2).trans (hP j h1 h2))
    (fun _ => 1)
    (fun i hi S₁ h₁k h₁a hP => by
      have hr : S₁ .remR = cnt EmitSS.U ((n - (i + 1)) + 1) := by
        rw [hP .remR (by decide) (by decide), update_self]
        congr 1; omega
      refine ⟨_, _, decr_run_cnt (M := prog) (self := .subDec) rfl (Flag.tag true) hr,
        by rw [update_of_ne (by decide)], by rw [update_of_ne (by decide)], fun j h1 h2 => ?_⟩
      by_cases hj : j = .remR
      · subst hj; simp
      · rw [update_of_ne hj, hP j h1 h2, update_of_ne hj, update_of_ne hj])
    v S hK hA h0
  have hS' : S' = update S .remR (cnt EmitSS.U (n - k)) := by
    funext j
    by_cases h1 : j = .sizeK
    · subst h1; rw [h'k, update_of_ne (by decide), hK]
    by_cases h2 : j = .aux
    · subst h2; rw [h'a, update_of_ne (by decide), hA]
    exact h'P j h1 h2
  rw [hS', sumFrom_const] at hrun
  exact hrun.of_eq (by omega)

private theorem copyStep_run (s : CopyStep) (m p : ℕ) (v : Bool) (S : (k : K) → List (Γ k))
    (hs : S (copySrc s) = cnt (copySrcU s) m)
    (hd : S (copyDst s) = cnt (copyDstU s) p) (ha : S .aux = []) :
    Run prog (2 * m + 2) ⟨some (.cp1 s), v, S⟩
      ⟨some (nextCopy s), Flag.tag false,
        update S (copyDst s) (cnt (copyDstU s) (m + p))⟩ := by
  have hsd : copySrc s ≠ copyDst s := by cases s <;> decide
  have hsa : copySrc s ≠ .aux := by cases s <;> decide
  have hda : copyDst s ≠ .aux := by cases s <;> decide
  exact copy_run (M := prog) (l₁ := .cp1 s) (l₂ := .cp2 s) (next := nextCopy s)
    rfl rfl hsd hsa hda m p v S hs hd ha

/- Successful header, bit-count, and `k ≤ n` validation. -/
def parse (x : List Bool) : Option (ℕ × ℕ × List Bool) :=
  (decodeKG x).filter fun q => q.2.2.length == (pairs q.2.1).length && decide (q.1 ≤ q.2.1)

/- Input-only initial stacks. -/
def init (x : List Bool) : (k : K) → List (Γ k)
  | .input => x
  | _ => []

/- Full preparation run: rejects malformed or `k > n` inputs, and otherwise populates all unary
parameters in quadratic time. -/
public theorem run (x : List Bool) (v : Bool) :
    ∃ w T, RunLe prog (200 * (x.length + 1) ^ 2) ⟨some .rk, v, init x⟩
      ⟨some (if (parse x).isSome then .good else .bad), w, T⟩ ∧
      ∀ k n bits, parse x = some (k, n, bits) →
        T .matrix = bits.reverse ∧ T .n = cnt EmitSS.U n ∧
        T .boundK = cnt EmitSS.U (bisectBound n k) ∧
        T .mC = cnt EmitSS.U (bisectCliqueC n k) ∧
        T .mD = cnt EmitSS.U (bisectCliqueD n k) ∧
        T .loD = cnt EmitSS.U (bisectLoD n k) ∧
        T .twoM = cnt EmitSS.U (2 * bisectHalf n) := by
  cases h₀ : readUnaryLength x with
  | none =>
    obtain ⟨w, T, h⟩ := read_none (self := .rk) rfl (by decide) x h₀ v (init x) rfl
    have hn : parse x = none := by simp [parse, decodeKG, h₀]
    refine ⟨w, T, ?_, by simp [hn]⟩
    simpa only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
      h.le (show x.length + 1 ≤ 200 * (x.length + 1) ^ 2 by nlinarith)
  | some p =>
    obtain ⟨k, r⟩ := p
    have he := (readUnaryLength_eq_some_iff x k r).mp h₀
    let S₁ := update (update (init x) K.input r) K.sizeK (cnt EmitSS.U k)
    have h₁ : Run prog (k + 1) ⟨some .rk, v, init x⟩ ⟨some .rn, false, S₁⟩ :=
      read_some (self := .rk) rfl (by decide) k 0 r v (init x) he rfl
    cases h₁d : readUnaryLength r with
    | none =>
      obtain ⟨w, T, h⟩ := read_none (self := .rn) rfl (by decide) r h₁d false S₁ (by simp [S₁])
      have hn : parse x = none := by simp [parse, decodeKG, h₀, h₁d]
      have hx : x.length = k + 1 + r.length := by rw [he]; simp; omega
      refine ⟨w, T, ?_, by simp [hn]⟩
      simpa only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
        (h₁.trans h).le (show k + 1 + (r.length + 1) ≤ 200 * (x.length + 1) ^ 2 by nlinarith)
    | some q =>
      obtain ⟨n, bits⟩ := q
      have hr := (readUnaryLength_eq_some_iff r n bits).mp h₁d
      have hd : decodeKG x = some (k, n, bits) := by simp [decodeKG, h₀, h₁d]
      have hlen : x.length = k + n + bits.length + 2 := by rw [he, hr]; simp; omega
      let S₂ := update (update S₁ K.input bits) K.n (cnt EmitSS.U n)
      have h₂ : Run prog (n + 1) ⟨some .rn, false, S₁⟩ ⟨some .reverse, false, S₂⟩ :=
        read_some (self := .rn) rfl (by decide) n 0 bits false S₁
          (by simp [S₁, hr]) (by simp [S₁, init])
      obtain ⟨S₃, h₃, -, hbits, hsize, hf₃⟩ := splitB_run (M := prog) (self := .reverse)
        (a := .input) (b := .matrix) (c := .origSize) rfl (by decide) (by decide) (by decide)
        id (fun _ => rfl) bits [] false S₂ rfl (by simp [S₂])
      have hcopy := copy_run (M := prog) (l₁ := .copyN) (l₂ := .restoreN) (next := .triangle)
        rfl rfl (by decide) (by decide) (by decide) n 0 false S₃
        (by rw [hf₃ _ (by decide) (by decide) (by decide)]; simp [S₂])
        (by rw [hf₃ _ (by decide) (by decide) (by decide)]; simp [S₂, S₁, init])
        (by rw [hf₃ _ (by decide) (by decide) (by decide)]; simp [S₂, S₁, init])
      let S₄ := update S₃ K.work (cnt EmitSS.U n)
      obtain ⟨z, S₅, ht₁, hwork, htri, hframe⟩ := triangle_run n 0 false S₄ (by simp [S₄])
        (by simp (disch := decide) [S₄, hf₃, S₂, S₁, init])
        (by simp (disch := decide) [S₄, hf₃, S₂, S₁, init])
      have hS₅ (j : K) (hj : j ≠ .work) (hj' : j ≠ .pairSize) (hj1 : j ≠ .input)
          (hj2 : j ≠ .matrix) (hj3 : j ≠ .origSize) : S₅ j = S₂ j := by
        rw [hframe j hj hj']
        change update S₃ K.work (cnt EmitSS.U n) j = S₂ j
        rw [update_of_ne hj, hf₃ j hj1 hj2 hj3]
      have hcnt : S₅ .origSize = cnt EmitSS.U bits.length := by
        rw [hframe _ (by decide) (by decide)]; simp [S₄, hsize, S₂, S₁, init, cnt]
      have hmat : S₅ .matrix = bits.reverse := by
        rw [hframe _ (by decide) (by decide)]; simpa [S₄, S₂, S₁, init] using hbits
      have hn₅ : S₅ .n = cnt EmitSS.U n := by
        rw [hS₅ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [S₂]
      have hk₅ : S₅ .sizeK = cnt EmitSS.U k := by
        rw [hS₅ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [S₂, S₁]
      have hzero₅ (j : K) (hj : j ∈ [K.remR, .boundK, .mC, .mD, .loD, .twoM, .aux, .t1, .t2]) :
          S₅ j = [] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hS₅ _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;>
          simp [S₂, S₁, init]
      have hc₁ := cmp_run (M := prog) (self := .cmpLen) (r := Lab.cmpLen1) (rB := Lab.cmpLen2)
        (out := cmpLenOut) rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) bits.length (EmitSS.tri n) z S₅ hcnt
        (by simpa only [Nat.zero_add] using htri)
        (hzero₅ .t1 (by simp)) (hzero₅ .t2 (by simp))
      have hpre := (((((h₁.trans h₂).trans h₃).trans hcopy).trans ht₁).trans hc₁)
      have hmin₁ := Nat.min_le_left bits.length (EmitSS.tri n)
      by_cases hvalid : bits.length = (pairs n).length
      · have hyes₁ : cmpLenOut (compare bits.length (EmitSS.tri n)) = .cmpKN := by
          rw [hvalid, EmitSS.length_pairs_eq_tri, Nat.compare_eq_eq.mpr rfl]; rfl
        rw [hyes₁] at hpre
        have hc₂ := cmp_run (M := prog) (self := .cmpKN) (r := Lab.cmpKN1) (rB := Lab.cmpKN2)
          (out := cmpKNOut) rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) k n (Flag.tag false) S₅ hk₅ hn₅
          (hzero₅ .t1 (by simp)) (hzero₅ .t2 (by simp))
        have hpre₂ := hpre.trans hc₂
        have hmin₂ := Nat.min_le_left k n
        by_cases hkn : k ≤ n
        · have hyes₂ : cmpKNOut (compare k n) = .copyNToR := by
            unfold cmpKNOut
            cases hc : compare k n with
            | lt | eq => rfl
            | gt => exact absurd (Nat.compare_eq_gt.mp hc) (by omega)
          rw [hyes₂] at hpre₂
          let S₆ := update S₅ .remR (cnt EmitSS.U n)
          have hcpR : Run prog (2 * n + 2) ⟨some .copyNToR, Flag.tag false, S₅⟩
              ⟨some .subHead, Flag.tag false, S₆⟩ :=
            copy_run (M := prog) (l₁ := .copyNToR) (l₂ := .restoreNToR) (next := .subHead)
              rfl rfl (by decide) (by decide) (by decide) n 0 (Flag.tag false) S₅
              hn₅ (hzero₅ .remR (by simp)) (hzero₅ .aux (by simp))
          let S₇ := update S₅ .remR (cnt EmitSS.U (n - k))
          have hsub : Run prog (3 * k + 2) ⟨some .subHead, Flag.tag false, S₆⟩
              ⟨some .mulHead, Flag.tag false, S₇⟩ := by
            have h := sub_run k n hkn (Flag.tag false) S₆ (by simp [S₆, hk₅])
              (by simp [S₆, hzero₅ .aux (by simp)]) (by simp [S₆])
            rwa [update_idem] at h
          let S₈ := update S₇ .boundK (cnt EmitSS.U (k * (n - k)))
          have hmul : Run prog (k * (2 * (n - k) + 3) + k + 2)
              ⟨some .mulHead, Flag.tag false, S₇⟩ ⟨some .initCD, Flag.tag false, S₈⟩ := by
            have h := mul_run (M := prog) (a := K.sizeK) (ad := .aux) (b := .remR)
              (c := .boundK) (t := .t1) (ua := EmitSS.U) (uad := EmitSS.U) (ub := EmitSS.U)
              (uc := EmitSS.U) (ut := EmitSS.U) (head := .mulHead) (body := .mulBody)
              (l₂ := .mulBack) (rest := .mulRest) (next := .initCD)
              rfl rfl rfl rfl (by decide) k (n - k) 0 (Flag.tag false) S₇
              (by simp [S₇, hk₅]) (by simp [S₇, hzero₅ .aux (by simp)]) (by simp [S₇])
              (by simp [S₇, hzero₅ .boundK (by simp)]) (by simp [S₇, hzero₅ .t1 (by simp)])
            simpa only [Nat.add_zero] using h
          let S₉ := update (update S₈ .mC (cnt EmitSS.U 2)) .mD (cnt EmitSS.U 2)
          have hinit : Run prog 1 ⟨some .initCD, Flag.tag false, S₈⟩
              ⟨some (.cp1 .bToC), Flag.tag false, S₉⟩ := by
            have hmC : S₈ .mC = [] := by simp [S₈, S₇, hzero₅ .mC (by simp)]
            have hmD : S₈ .mD = [] := by simp [S₈, S₇, hzero₅ .mD (by simp)]
            apply Run.single
            simp only [prog, TM2.stepAux, update_idem, update_of_ne (by decide : K.mD ≠ K.mC),
              hmC, hmD]
            rfl
          let b := bits.length
          let mC := bisectCliqueC n k
          let mD := bisectCliqueD n k
          let loD := bisectLoD n k
          let twoM := 2 * bisectHalf n
          have hmC_eq : k + (n + (b + 2)) = mC := by
            dsimp only [mC, b]; unfold bisectCliqueC; omega
          have hmD_eq : (n - k) + (n + (b + 2)) = mD := by
            dsimp only [mD, b]; unfold bisectCliqueD; omega
          have hloD_eq : mC + (n + 0) = loD := by
            dsimp only [loD, mC]; unfold bisectLoD; omega
          have htwoM_eq : mD + (loD + 0) = twoM := by
            have := bisectLoD_add_D hkn
            dsimp only [twoM, loD, mD]; omega
          let T₁ := update S₉ .mC (cnt EmitSS.U (b + 2))
          have c1 := copyStep_run .bToC b 2 (Flag.tag false) S₉
            (by simp [S₉, S₈, S₇, copySrc, hcnt, b]) (by simp [S₉, copyDst])
            (by simp [S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₂ := update T₁ .mC (cnt EmitSS.U (n + (b + 2)))
          have c2 := copyStep_run .nToC n (b + 2) (Flag.tag false) T₁
            (by simp [T₁, S₉, S₈, S₇, copySrc, hn₅]) (by simp [T₁, copyDst])
            (by simp [T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₃ := update T₂ .mC (cnt EmitSS.U mC)
          have c3 : Run prog (2 * k + 2) ⟨some (.cp1 .kToC), Flag.tag false, T₂⟩
              ⟨some (.cp1 .bToD), Flag.tag false, T₃⟩ := by
            have h := copyStep_run .kToC k (n + (b + 2)) (Flag.tag false) T₂
              (by simp [T₂, T₁, S₉, S₈, S₇, copySrc, hk₅]) (by simp [T₂, copyDst])
              (by simp [T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
            rwa [hmC_eq] at h
          let T₄ := update T₃ .mD (cnt EmitSS.U (b + 2))
          have c4 := copyStep_run .bToD b 2 (Flag.tag false) T₃
            (by simp [T₃, T₂, T₁, S₉, S₈, S₇, copySrc, hcnt, b]) (by simp [T₃, T₂, T₁, S₉, copyDst])
            (by simp [T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₅ := update T₄ .mD (cnt EmitSS.U (n + (b + 2)))
          have c5 := copyStep_run .nToD n (b + 2) (Flag.tag false) T₄
            (by simp [T₄, T₃, T₂, T₁, S₉, S₈, S₇, copySrc, hn₅]) (by simp [T₄, copyDst])
            (by simp [T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₆ := update T₅ .mD (cnt EmitSS.U mD)
          have c6 : Run prog (2 * (n - k) + 2) ⟨some (.cp1 .rToD), Flag.tag false, T₅⟩
              ⟨some (.cp1 .nToLoD), Flag.tag false, T₆⟩ := by
            have h := copyStep_run .rToD (n - k) (n + (b + 2)) (Flag.tag false) T₅
              (by simp [T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, copySrc]) (by simp [T₅, copyDst])
              (by simp [T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
            rwa [hmD_eq] at h
          let T₇ := update T₆ .loD (cnt EmitSS.U (n + 0))
          have c7 := copyStep_run .nToLoD n 0 (Flag.tag false) T₆
            (by simp [T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, copySrc, hn₅])
            (by simp [T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, copyDst, hzero₅ .loD (by simp)])
            (by simp [T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₈ := update T₇ .loD (cnt EmitSS.U loD)
          have c8 : Run prog (2 * mC + 2) ⟨some (.cp1 .cToLoD), Flag.tag false, T₇⟩
              ⟨some (.cp1 .loDTo2M), Flag.tag false, T₈⟩ := by
            have h := copyStep_run .cToLoD mC (n + 0) (Flag.tag false) T₇
              (by simp [T₇, T₆, T₅, T₄, T₃, copySrc]) (by simp [T₇, copyDst])
              (by simp [T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
            rwa [hloD_eq] at h
          let T₉ := update T₈ .twoM (cnt EmitSS.U (loD + 0))
          have c9 := copyStep_run .loDTo2M loD 0 (Flag.tag false) T₈ (by simp [T₈, copySrc])
            (by simp [T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, copyDst, hzero₅ .twoM (by simp)])
            (by simp [T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
          let T₁₀ := update T₉ .twoM (cnt EmitSS.U twoM)
          have c10 : Run prog (2 * mD + 2) ⟨some (.cp1 .dTo2M), Flag.tag false, T₉⟩
              ⟨some .good, Flag.tag false, T₁₀⟩ := by
            have h := copyStep_run .dTo2M mD (loD + 0) (Flag.tag false) T₉
              (by simp [T₉, T₈, T₇, T₆, copySrc]) (by simp [T₉, copyDst])
              (by simp [T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hzero₅ .aux (by simp)])
            rwa [htwoM_eq] at h
          have hAll := ((((((((((((((hpre₂.trans hcpR).trans hsub).trans hmul).trans hinit).trans
            c1).trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans
            c9).trans c10)
          have hp : parse x = some (k, n, bits) := by simp [parse, hd, hvalid, hkn]
          refine ⟨Flag.tag false, T₁₀, ?_, ?_⟩
          · rw [hp]
            apply hAll.le
            have hmC_le : mC ≤ 3 * x.length + 2 := by dsimp only [mC]; unfold bisectCliqueC; omega
            have hmD_le : mD ≤ 3 * x.length + 2 := by dsimp only [mD]; unfold bisectCliqueD; omega
            have hloD_le : loD ≤ 4 * x.length + 2 := by dsimp only [loD]; unfold bisectLoD; omega
            split <;> split <;> nlinarith
          · intro k' n' bits' hh
            rw [hp] at hh
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh) |>.imp_right Prod.mk.inj
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [T₁₀, T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hmat]
            · simp [T₁₀, T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, S₇, hn₅]
            · simp [T₁₀, T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, S₉, S₈, bisectBound]
            · simp [T₁₀, T₉, T₈, T₇, T₆, T₅, T₄, T₃, mC]
            · simp [T₁₀, T₉, T₈, T₇, T₆, mD]
            · simp [T₁₀, T₉, T₈, loD]
            · simp [T₁₀, twoM]
        · have hno₂ : cmpKNOut (compare k n) = .bad := by
            rw [Nat.compare_eq_gt.mpr (by omega)]; rfl
          rw [hno₂] at hpre₂
          have hp : parse x = none := by simp [parse, hd, hvalid, show n < k by omega]
          refine ⟨Flag.tag false, S₅, ?_, by simp [hp]⟩
          rw [hp]
          apply hpre₂.le
          split <;> split <;> nlinarith
      · have hq : bits.length ≠ EmitSS.tri n := by simpa [EmitSS.length_pairs_eq_tri] using hvalid
        have hno₁ : cmpLenOut (compare bits.length (EmitSS.tri n)) = .bad := by
          simp [cmpLenOut, hq]
        rw [hno₁] at hpre
        have hp : parse x = none := by simp [parse, hd, hvalid]
        refine ⟨Flag.tag false, S₅, ?_, by simp [hp]⟩
        rw [hp]
        apply hpre.le
        split <;> nlinarith

end Cslib.Complexity.MinBisection.Internal.Prepare
