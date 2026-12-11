/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SavitchTheorem.Correct
public import CSLibExt.Computability.Complexity.SavitchTheorem.ReadInput
public import CSLibExt.Computability.Complexity.SavitchTheorem.Setup
public import CSLibExt.Computability.Complexity.ConfigGraph.Routines
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Interp
public import Mathlib.Tactic.Ring

/-!
# NPSPACE ⊆ PSPACE

Savitch's theorem, the inclusion of nondeterministic polynomial space in deterministic
polynomial space. For a nondeterministic machine $M$ deciding a language in space
$c_1 n^d + c_2$, a register program decides the language: it computes the window radius
$S = (c_1 + c_2 + 1)(n + 1)^{d + 1}$ and the code width $W$ of the window configurations of
radius $S$ (`CSLibExt/Computability/Complexity/ConfigGraph/`), and runs Savitch's midpoint
recursion (`CSLibExt/Computability/Complexity/SavitchTheorem/Correct.lean`) over the codes of
width $W$, with the one-step, acceptance and initial-code routines on codes and a routine that
reads the input symbol at a binary address. Every register and the recursion depth stay below
a polynomial in $n$, so `mem_PSPACE_of_exec` gives a deterministic polynomial-space machine.

## Main results

- `Cslib.Complexity.Savitch.NPSPACE_subset_PSPACE`: `NPSPACE ⊆ PSPACE`.

## References

- W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities",
  Journal of Computer and System Sciences 4 (1970), 177-192.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Function Relation _root_.Turing Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open Cslib.Complexity.ConfigGraph Cslib.Complexity.Classes

/-- **Registers of the routines.** The seven scratch registers of the routines on codes, the
reversed input `INP`, the registers of the setup (`NN` the unary input length plus one, `SR`
the unary radius, `RU` the ruler, `NR` the numeral of the input length plus one, and scratch
`ONE`, `CNT`, `Y1`, `Y2`, `CY`), the address `ADR` and symbol `A` of the input read, the flag
stack `T1`, and the scratch registers `RP`, `RT1`, `RT2`, `RY` of the input read. -/
private inductive QReg
  | st | tA | tB | tC | out | d1 | d2 | INP | NN | SR | RU | NR | ONE | CNT | Y1 | Y2 | CY
  | ADR | A | T1 | RP | RT1 | RT2 | RY
  deriving DecidableEq

private instance instFintypeQReg : Fintype QReg :=
  Fintype.ofList [.st, .tA, .tB, .tC, .out, .d1, .d2, .INP, .NN, .SR, .RU, .NR, .ONE, .CNT, .Y1,
    .Y2, .CY, .ADR, .A, .T1, .RP, .RT1, .RT2, .RY] (by intro x; cases x <;> simp)

/-- **The scratch registers of the routines on codes.** -/
private def scr : Scr (SReg ⊕ QReg) :=
  ⟨.inr .st, .inr .tA, .inr .tB, .inr .tC, .inr .out, .inr .d1, .inr .d2⟩

/-- **The commands of the program.** -/
private abbrev SCm := Cmd (SReg ⊕ QReg) Empty SPr

-- Splits an equation between states into one goal per register.
scoped macro "regs_all" : tactic =>
  `(tactic| (funext r; rcases r with r | r <;> cases r))

section Machine

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- **The input read.** Reads the input symbol at the binary address in `ADR` into `A`. -/
private def rdS : SCm :=
  readC (.inr .INP) (.inr .ADR) (.inr .A) (.inr .RP) (.inr .RT1) (.inr .RT2) (.inr .RY)

/-- **A negative answer.** Clears the flag stack `T1` and pushes `false` onto `F`. -/
private def falseF : SCm := clr (.inr .T1) ;; .push (.inl .F) false

/-- **The edge routine.** Pushes onto `F` whether `U` and `V` are codes of window
configurations of which the first steps to the second. -/
private noncomputable def stepS (M : MultiTapeNTM k Bool State) : SCm :=
  validTest k State (.inl .U) (.inr .NR) (.inr .T1) scr ;;
    validTest k State (.inl .V) (.inr .NR) (.inr .T1) scr ;;
    .ifh (.inr .T1) .skip falseF (.pop (.inr .T1) ;; .ifh (.inr .T1) .skip falseF
      (.pop (.inr .T1) ;;
        stepTest M rdS (.inl .U) (.inl .V) (.inr .NR) (.inr .ADR) (.inr .A) (.inl .F) scr))

/-- **The acceptance routine.** Pushes onto `F` whether `M` is the code of an accepting window
configuration. -/
private noncomputable def accS (k : ℕ) (State : Type) [Fintype State] [DecidableEq State] : SCm :=
  validTest k State (.inl .M) (.inr .NR) (.inr .T1) scr ;;
    .ifh (.inr .T1) .skip falseF (.pop (.inr .T1) ;; accTest k State (.inl .M) (.inl .F) scr)

/-- **The initial-code routine.** Writes the code of the initial window configuration into
`U`. -/
private noncomputable def initS (M : MultiTapeNTM k Bool State) : SCm :=
  initCode M (.inr .RU) (.inl .U) scr

/-- **The setup.** Computes the sizes from the reversed input. -/
private noncomputable def setupP (k : ℕ) (State : Type) [Fintype State] (e d : ℕ) : SCm :=
  setupC e d (rowW k State) (.inr .INP) (.inr .NN) (.inr .SR) (.inl .WID) (.inr .RU) (.inr .NR)
    (.inr .ONE) (.inr .CNT) (.inr .Y1) (.inr .Y2) (.inr .CY)

/-- **The Savitch program** for the machine `M` and the size constants `e` and `d`. -/
private noncomputable def savProg (M : MultiTapeNTM k Bool State) (e d : ℕ) :
    Prog (SReg ⊕ QReg) Empty SPr where
  body := savBody (stepS M) (accS k State)
  main := setupP k State e d ;; savMain (initS M)
  inp := .inr .INP
  res := .inl .F

/-- **The register contents of the routines** for the input `x` and the radius `S`. -/
private def ev (x : List Bool) (S : ℕ) : QReg → List Bool
  | .st => [] | .tA => [] | .tB => [] | .tC => [] | .out => [] | .d1 => [] | .d2 => []
  | .INP => x.reverse
  | .NN => List.replicate (x.length + 1) true
  | .SR => List.replicate S true
  | .RU => ruler S
  | .NR => bin (x.length + 1) (x.length + 1)
  | .ONE => [] | .CNT => [] | .Y1 => [] | .Y2 => [] | .CY => [] | .ADR => [] | .A => []
  | .T1 => [] | .RP => [] | .RT1 => [] | .RT2 => [] | .RY => []

-- The values of `ev` on each register, for `simp`.
@[simp] private theorem ev_st (x : List Bool) (S : ℕ) : ev x S .st = [] := rfl
@[simp] private theorem ev_tA (x : List Bool) (S : ℕ) : ev x S .tA = [] := rfl
@[simp] private theorem ev_tB (x : List Bool) (S : ℕ) : ev x S .tB = [] := rfl
@[simp] private theorem ev_tC (x : List Bool) (S : ℕ) : ev x S .tC = [] := rfl
@[simp] private theorem ev_out (x : List Bool) (S : ℕ) : ev x S .out = [] := rfl
@[simp] private theorem ev_d1 (x : List Bool) (S : ℕ) : ev x S .d1 = [] := rfl
@[simp] private theorem ev_d2 (x : List Bool) (S : ℕ) : ev x S .d2 = [] := rfl
@[simp] private theorem ev_INP (x : List Bool) (S : ℕ) : ev x S .INP = x.reverse := rfl
@[simp] private theorem ev_NN (x : List Bool) (S : ℕ) :
    ev x S .NN = List.replicate (x.length + 1) true := rfl
@[simp] private theorem ev_SR (x : List Bool) (S : ℕ) : ev x S .SR = List.replicate S true := rfl
@[simp] private theorem ev_RU (x : List Bool) (S : ℕ) : ev x S .RU = ruler S := rfl
@[simp] private theorem ev_NR (x : List Bool) (S : ℕ) :
    ev x S .NR = bin (x.length + 1) (x.length + 1) := rfl
@[simp] private theorem ev_ONE (x : List Bool) (S : ℕ) : ev x S .ONE = [] := rfl
@[simp] private theorem ev_CNT (x : List Bool) (S : ℕ) : ev x S .CNT = [] := rfl
@[simp] private theorem ev_Y1 (x : List Bool) (S : ℕ) : ev x S .Y1 = [] := rfl
@[simp] private theorem ev_Y2 (x : List Bool) (S : ℕ) : ev x S .Y2 = [] := rfl
@[simp] private theorem ev_CY (x : List Bool) (S : ℕ) : ev x S .CY = [] := rfl
@[simp] private theorem ev_ADR (x : List Bool) (S : ℕ) : ev x S .ADR = [] := rfl
@[simp] private theorem ev_A (x : List Bool) (S : ℕ) : ev x S .A = [] := rfl
@[simp] private theorem ev_T1 (x : List Bool) (S : ℕ) : ev x S .T1 = [] := rfl
@[simp] private theorem ev_RP (x : List Bool) (S : ℕ) : ev x S .RP = [] := rfl
@[simp] private theorem ev_RT1 (x : List Bool) (S : ℕ) : ev x S .RT1 = [] := rfl
@[simp] private theorem ev_RT2 (x : List Bool) (S : ℕ) : ev x S .RT2 = [] := rfl
@[simp] private theorem ev_RY (x : List Bool) (S : ℕ) : ev x S .RY = [] := rfl

/-- **The invariant of the routines' registers.** -/
private def EnvR (x : List Bool) (S : ℕ) (σ : QReg → List Bool) : Prop := ∀ q, σ q = ev x S q

open Classical in
/-- **Edges between codes.** `u` and `v` are codes of window configurations of which the first
steps to the second. -/
private noncomputable def edgeC (M : MultiTapeNTM k Bool State) (x : List Bool) (S : ℕ)
    (u v : List Bool) : Bool :=
  decide (∃ c c' : WinCfg k State x.length S, code c = u ∧ code c' = v ∧ WStep M x c c')

open Classical in
/-- **Accepting codes.** `m` is the code of an accepting window configuration. -/
private noncomputable def accC' (k : ℕ) (State : Type) [Fintype State] (x : List Bool) (S : ℕ)
    (m : List Bool) : Bool :=
  decide (∃ c : WinCfg k State x.length S, code c = m ∧ winAccepts c)

/-- **The routines' register bound.** -/
private noncomputable def LSb (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (x : List Bool) (S : ℕ) : ℕ :=
  rB k State S + 2 * x.length + 2 * (2 * S + 1) + 10

private theorem rdOut_eq (x : List Bool) (p : ℕ) : rdOut x p = optBits (inputTapeAt x p) := by
  unfold rdOut inputTapeAt
  split_ifs
  · rfl
  · cases x[p - 1]? <;> rfl

omit [DecidableEq State] in
private theorem edgeC_left {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}
    {u v : List Bool}
    (h : ¬ Valid k State x.length S u) : edgeC M x S u v = false := by
  simp only [edgeC, decide_eq_false_iff_not, not_exists, not_and]
  intro c _ hc
  exact absurd ⟨c, hc⟩ h

omit [DecidableEq State] in
private theorem edgeC_right {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}
    {u v : List Bool}
    (h : ¬ Valid k State x.length S v) : edgeC M x S u v = false := by
  simp only [edgeC, decide_eq_false_iff_not, not_exists, not_and]
  intro _ c' _ hc'
  exact absurd ⟨c', hc'⟩ h

omit [DecidableEq State] in
private theorem edgeC_code {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}
    (hP : PosFits x.length S) {c c' : WinCfg k State x.length S} {u v : List Bool}
    (hc : code c = u) (hc' : code c' = v) : edgeC M x S u v = decide (WStep M x c c') := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeC, decide_eq_true_eq]
  constructor
  · rintro ⟨d, d', hd, hd', hs⟩
    rw [code_injective hP (hd.trans hc.symm), code_injective hP (hd'.trans hc'.symm)] at hs
    exact hs
  · exact fun hs => ⟨c, c', hc, hc', hs⟩

omit [DecidableEq State] in
private theorem accC'_false {x : List Bool} {S : ℕ} {m : List Bool}
    (h : ¬ Valid k State x.length S m) : accC' k State x S m = false := by
  simp only [accC', decide_eq_false_iff_not, not_exists, not_and]
  intro c hc
  exact absurd ⟨c, hc⟩ h

omit [DecidableEq State] in
private theorem accC'_code {x : List Bool} {S : ℕ} (hP : PosFits x.length S)
    {c : WinCfg k State x.length S} {m : List Bool} (hc : code c = m) :
    accC' k State x S m = decide (winAccepts c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accC', decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd, ha⟩
    rw [code_injective hP (hd.trans hc.symm)] at ha
    exact ha
  · exact fun ha => ⟨c, hc, ha⟩

/-- **Clean scratch registers** in a state whose scratch registers are empty. -/
private theorem scr_clean {t : Regs (SReg ⊕ QReg)}
    (h : ∀ q ∈ [QReg.st, .tA, .tB, .tC, .out, .d1, .d2], t (.inr q) = []) : scr.Clean t := by
  intro r hr
  simp only [Scr.regs, scr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by simp)

variable {Ret : Empty → List Bool → List Bool → Prop}

private theorem stepSpec (M : MultiTapeNTM k Bool State) {x : List Bool} {S : ℕ}
    (hP : PosFits x.length S) :
    StepSpec (savBody (stepS M) (accS k State)) Ret (stepS M) (width k State S) (edgeC M x S)
      (EnvR x S) 40 (LSb k State x S) 0 := by
  intro B L n s ⟨henv, hU, hV, hF⟩ hs hLS hLB hn
  have hq : ∀ q, s (.inr q) = ev x S q := henv
  simp only [LSb] at hLS
  have hsB : Bd B s := hs.mono (by omega)
  have hrB : rB k State S ≤ B := by omega
  have hPf : x.length + 1 < 2 ^ (2 * S + 1) := hP
  refine .seq (exec_validTest (m := x.length) (w := x.length + 1) (by decide)
    (scr_clean (by simp [hq, ev])) hP hU (by simp [hq, ev]) (lt_two_pow_self' _) (by omega) hsB
    hrB (by simp [hq, ev]; omega)) ?_
  refine .seq (exec_validTest (m := x.length) (w := x.length + 1) (by decide)
    (scr_clean (by simp [hq, ev])) hP (by simpa using hV) (by simp [hq, ev])
    (lt_two_pow_self' _) (by omega) (by bdg) hrB (by simp [hq, ev]; omega)) ?_
  by_cases hvV : Valid k State x.length S (s (.inl .V))
  · by_cases hvU : Valid k State x.length S (s (.inl .U))
    · refine exec_ifh_some (b := true) (by simp [hvV]) ?_
      simp only [pick]
      refine .seq (exec_pop _ (by omega) (by bdg)) ?_
      refine exec_ifh_some (b := true) (by simp [hvU]) ?_
      simp only [pick]
      refine .seq (exec_pop _ (by omega) (by bdg)) ?_
      obtain ⟨c, hc⟩ := hvU
      obtain ⟨c', hc'⟩ := hvV
      have hpos := c.inputPos.isLt
      refine (exec_stepTest M x (w := x.length + 1) (c := c) (c' := c') (by decide)
        (scr_clean (by simp [hq, ev])) hP (by simp [hc.symm]) (by simp [hc'.symm])
        (by simp [hq, ev]) (lt_two_pow_self' _) (by simp [hq, ev]) (by simp [hq, ev]) (by omega)
        (by bdg) hrB (by simp [hF]; omega) ?_).cast ?_
      · refine (exec_readC (x := x) (w := 2 * S + 1) (pos := c.inputPos.val) (by decide)
          (by simp [hq, ev]) (by simp) (by omega) (by omega) (by simp [hq, ev]) (by simp [hq, ev])
          (by simp [hq, ev]) (by simp [hq, ev]) (by simp [hq, ev]) (by omega) (by bdg)
          (by omega)).cast ?_
        rw [rdOut_eq]
      · rw [edgeC_code hP hc hc']
        regs_all <;> simp [hq, ev, hF]
    · refine exec_ifh_some (b := true) (by simp [hvV]) ?_
      simp only [pick]
      refine .seq (exec_pop _ (by omega) (by bdg)) ?_
      refine exec_ifh_some (b := false) (by simp [hvU]) ?_
      simp only [pick, falseF]
      refine .seq (exec_clr _ (by omega) (by bdg)) ?_
      refine (exec_push _ _ (by omega) (by bdg)).cast ?_
      rw [edgeC_left hvU]
      regs_all <;> simp [hq, ev, hF]
  · refine exec_ifh_some (b := false) (by simp [hvV]) ?_
    simp only [pick, falseF]
    refine .seq (exec_clr _ (by omega) (by bdg)) ?_
    refine (exec_push _ _ (by omega) (by bdg)).cast ?_
    rw [edgeC_right hvV]
    regs_all <;> simp [hq, ev, hF]

private theorem accSpec (M : MultiTapeNTM k Bool State) {x : List Bool} {S : ℕ}
    (hP : PosFits x.length S) :
    AccSpec (savBody (stepS M) (accS k State)) Ret (accS k State) (width k State S)
      (accC' k State x S) (EnvR x S) 40 (LSb k State x S) 0 := by
  intro B L n s ⟨henv, hM, hF⟩ hs hLS hLB hn
  have hq : ∀ q, s (.inr q) = ev x S q := henv
  simp only [LSb] at hLS
  have hsB : Bd B s := hs.mono (by omega)
  have hrB : rB k State S ≤ B := by omega
  refine .seq (exec_validTest (m := x.length) (w := x.length + 1) (by decide)
    (scr_clean (by simp [hq, ev])) hP hM (by simp [hq, ev]) (lt_two_pow_self' _) (by omega) hsB
    hrB (by simp [hq, ev]; omega)) ?_
  by_cases hvM : Valid k State x.length S (s (.inl .M))
  · refine exec_ifh_some (b := true) (by simp [hvM]) ?_
    simp only [pick]
    refine .seq (exec_pop _ (by omega) (by bdg)) ?_
    obtain ⟨c, hc⟩ := hvM
    refine (exec_accTest (c := c) (by decide) (scr_clean (by simp [hq, ev])) (by simp [hc.symm])
      (by omega) (by bdg) hrB (by simp [hF]; omega)).cast ?_
    rw [accC'_code hP hc]
    regs_all <;> simp [hq, ev, hF]
  · refine exec_ifh_some (b := false) (by simp [hvM]) ?_
    simp only [pick, falseF]
    refine .seq (exec_clr _ (by omega) (by bdg)) ?_
    refine (exec_push _ _ (by omega) (by bdg)).cast ?_
    rw [accC'_false hvM]
    regs_all <;> simp [hq, ev, hF]

private theorem initSpec (M : MultiTapeNTM k Bool State) {x : List Bool} {S : ℕ} :
    InitSpec (savBody (stepS M) (accS k State)) Ret (initS M) (code (winInit M x.length S))
      (EnvR x S) 40 (LSb k State x S) 0 := by
  intro B L n s ⟨henv, hU⟩ hs hLS hLB hn
  have hq : ∀ q, s (.inr q) = ev x S q := henv
  simp only [LSb] at hLS
  exact exec_initCode M x (by decide) (scr_clean (by simp [hq, ev])) (by simp [hq, ev]) hU
    (by omega) (hs.mono (by omega)) (by omega)

omit [DecidableEq State] in
/-- **Reachability on codes is reachability of window configurations.** -/
private theorem codes_iff (M : MultiTapeNTM k Bool State) {x : List Bool} {S : ℕ}
    (hP : PosFits x.length S) :
    (∃ μ : List Bool, μ.length = width k State S ∧ accC' k State x S μ = true ∧
        ReflTransGen (codeEdge (width k State S) (edgeC M x S)) (code (winInit M x.length S)) μ) ↔
      ∃ v, ReflTransGen (WStep M x) (winInit M x.length S) v ∧ winAccepts v := by
  constructor
  · rintro ⟨μ, -, hacc, hr⟩
    have key : ∀ ν, ReflTransGen (codeEdge (width k State S) (edgeC M x S))
        (code (winInit M x.length S)) ν →
        ∃ c : WinCfg k State x.length S, code c = ν ∧
          ReflTransGen (WStep M x) (winInit M x.length S) c := by
      intro ν hν
      induction hν with
      | refl => exact ⟨_, rfl, .refl⟩
      | tail _ hbc ih =>
        obtain ⟨c, hc, hr⟩ := ih
        have he := hbc.2.2
        simp only [edgeC, decide_eq_true_eq] at he
        obtain ⟨d, d', hd, hd', hs⟩ := he
        rw [code_injective hP (hd.trans hc.symm)] at hs
        exact ⟨d', hd', hr.tail hs⟩
    obtain ⟨c, hc, hr⟩ := key μ hr
    simp only [accC', decide_eq_true_eq] at hacc
    obtain ⟨d, hd, ha⟩ := hacc
    rw [code_injective hP (hd.trans hc.symm)] at ha
    exact ⟨c, hr, ha⟩
  · rintro ⟨v, hv, ha⟩
    refine ⟨code v, length_code v, ?_, ?_⟩
    · simp only [accC', decide_eq_true_eq]
      exact ⟨v, rfl, ha⟩
    · refine hv.lift (p := codeEdge (width k State S) (edgeC M x S)) code fun a b hab =>
        ⟨length_code a, length_code b, ?_⟩
      simp only [edgeC, decide_eq_true_eq]
      exact ⟨a, b, rfl, rfl, hab⟩

end Machine

/-- **The program has no oracles.** -/
private noncomputable def noOracle : Oracle Empty where
  V e := e.elim
  ι e := e.elim
  oI e := e.elim
  oV e := e.elim
  hoV e := e.elim
  T e := e.elim

/-- **The size bounds.** With $T = (n + 1)^{d + 1}$, radius $S = eT$, code width
$W = r(2S + 1)$ and the bounds $L = K_1 T^2$ and $B = (K_1 + A^2 + 21A + 200) T^2$, every size
the program needs is within these bounds. -/
private theorem size_bounds {n d e rwd rk c₁ c₂ T S W A K1 L B : ℕ} (he : e = c₁ + c₂ + 1)
    (hT : T = (n + 1) ^ (d + 1)) (hS : S = e * T) (hW : W = rwd * (2 * S + 1))
    (hA : A = 2 * rwd * e + rwd + 1)
    (hK1 : K1 = 6 * A ^ 2 + (2 * rk * e + 2 * rk + 4 * e + 16) + (e + 1) * 2 ^ (d + 2) +
      3 * (rwd + 1) * (e + 1) ^ 2 + A + 10)
    (hL : L = K1 * (T * T)) (hB : B = (K1 + A ^ 2 + 21 * A + 200) * (T * T)) :
    c₁ * n ^ d + c₂ ≤ S ∧ n + 1 < 2 ^ (2 * S + 1) ∧ W + 1 ≤ L ∧
      (W + 1) * (6 * W + 3) ≤ L ∧ 2 * S + 1 ≤ L ∧
      rk * (2 * S + 2) + 2 * n + 2 * (2 * S + 1) + 10 ≤ L ∧ L + 10 ≤ B ∧
      W * (W + 20) + 40 + 30 + W + 40 + 20 ≤ B ∧ (e + 1) * (n + 2) ^ (d + 2) ≤ L ∧
      3 * (rwd + 1) * (S + 1) ^ 2 ≤ L ∧ 41 ≤ B := by
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_pow _ _ (by omega)
  have hnT : n + 1 ≤ T := by rw [hT]; exact Nat.le_self_pow (by omega) _
  have hTP : T ≤ T * T := Nat.le_mul_of_pos_right T (by omega)
  have hP1 : 1 ≤ T * T := le_trans hT1 hTP
  have hAT : A * T ≤ A * (T * T) := Nat.mul_le_mul_left A hTP
  have heT : e * T ≤ e * (T * T) := Nat.mul_le_mul_left e hTP
  have hrkeT : rk * e * T ≤ rk * e * (T * T) := Nat.mul_le_mul_left (rk * e) hTP
  have hrkP : rk ≤ rk * (T * T) := Nat.le_mul_of_pos_right rk (by omega)
  have hST : T ≤ S := by rw [hS]; exact Nat.le_mul_of_pos_left T (by omega)
  have hKL : ∀ c, c ≤ K1 → c * (T * T) ≤ L := fun c hc => hL ▸ Nat.mul_le_mul_right _ hc
  have hspace : c₁ * n ^ d + c₂ ≤ S := by
    have h1 : n ^ d ≤ T := by
      rw [hT]
      exact le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : c₁ * n ^ d ≤ c₁ * T := Nat.mul_le_mul_left c₁ h1
    have h3 : c₂ ≤ c₂ * T := Nat.le_mul_of_pos_right c₂ (by omega)
    have h4 : S = c₁ * T + c₂ * T + T := by rw [hS, he]; ring
    omega
  have hPos : n + 1 < 2 ^ (2 * S + 1) := by
    have h1 : n + 1 < 2 ^ (n + 1) := lt_two_pow_self' _
    have h2 : 2 ^ (n + 1) ≤ 2 ^ (2 * S + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hWA : W + 1 ≤ A * T := by
    have h1 : W = 2 * (rwd * e * T) + rwd := by rw [hW, hS]; ring
    have h2 : A * T = 2 * (rwd * e * T) + rwd * T + T := by rw [hA]; ring
    have h3 : rwd ≤ rwd * T := Nat.le_mul_of_pos_right rwd (by omega)
    omega
  have hW2 : (W + 1) * (W + 1) ≤ A ^ 2 * (T * T) := by
    have h1 := Nat.mul_le_mul hWA hWA
    have h2 : A * T * (A * T) = A ^ 2 * (T * T) := by ring
    omega
  have hL1 : W + 1 ≤ L := by
    have hAK : A ≤ K1 := by rw [hK1]; omega
    have := hKL A hAK
    omega
  have hSVL : (W + 1) * (6 * W + 3) ≤ L := by
    have h1 : (W + 1) * (6 * W + 3) ≤ 6 * ((W + 1) * (W + 1)) := by
      have : (W + 1) * (6 * W + 3) + 3 * (W + 1) = 6 * ((W + 1) * (W + 1)) := by ring
      omega
    have h6 : 6 * A ^ 2 ≤ K1 := by rw [hK1]; omega
    have h2 := hKL _ h6
    have h3 : 6 * A ^ 2 * (T * T) = 6 * (A ^ 2 * (T * T)) := by ring
    omega
  have hSL : 2 * S + 1 ≤ L := by
    have h1 : (2 * e + 1) * (T * T) = 2 * (e * (T * T)) + T * T := by ring
    have h2 : 2 * e + 1 ≤ K1 := by rw [hK1]; omega
    have h3 := hKL _ h2
    have h4 : S = e * T := hS
    omega
  have hLS : rk * (2 * S + 2) + 2 * n + 2 * (2 * S + 1) + 10 ≤ L := by
    have h1 : rk * (2 * S + 2) = 2 * (rk * e * T) + 2 * rk := by rw [hS]; ring
    have h2 : (2 * rk * e + 2 * rk + 4 * e + 16) * (T * T) =
        2 * (rk * e * (T * T)) + 2 * (rk * (T * T)) + 4 * (e * (T * T)) + 16 * (T * T) := by ring
    have h3 : 2 * rk * e + 2 * rk + 4 * e + 16 ≤ K1 := by rw [hK1]; omega
    have h4 := hKL _ h3
    have h5 : S = e * T := hS
    omega
  have hBe : B = K1 * (T * T) + A ^ 2 * (T * T) + 21 * (A * (T * T)) + 200 * (T * T) := by
    rw [hB]; ring
  have hLB : L + 10 ≤ B := by omega
  have hD : W * (W + 20) + 40 + 30 + W + 40 + 20 ≤ B := by
    have h1 : W * (W + 20) = W * W + 20 * W := by ring
    have h2 : (W + 1) * (W + 1) = W * W + 2 * W + 1 := by ring
    omega
  have hsetL1 : (e + 1) * (n + 2) ^ (d + 2) ≤ L := by
    have h1 : (n + 2) ^ (d + 2) ≤ 2 ^ (d + 2) * (T * T) := by
      calc (n + 2) ^ (d + 2) ≤ (2 * (n + 1)) ^ (d + 2) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (d + 2) * (n + 1) ^ (d + 2) := by rw [Nat.mul_pow]
        _ ≤ 2 ^ (d + 2) * (T * T) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [hT, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.mul_le_mul_left (e + 1) h1
    have h3 : (e + 1) * 2 ^ (d + 2) ≤ K1 := by rw [hK1]; omega
    have h4 := hKL _ h3
    have h5 : (e + 1) * (2 ^ (d + 2) * (T * T)) = (e + 1) * 2 ^ (d + 2) * (T * T) := by ring
    omega
  have hsetL2 : 3 * (rwd + 1) * (S + 1) ^ 2 ≤ L := by
    have h1 : S + 1 ≤ (e + 1) * T := by
      have : (e + 1) * T = e * T + T := by ring
      omega
    have h2 : (S + 1) ^ 2 ≤ (e + 1) ^ 2 * (T * T) := by
      have h := Nat.mul_le_mul h1 h1
      have e1 : (S + 1) ^ 2 = (S + 1) * (S + 1) := by ring
      have e2 : (e + 1) * T * ((e + 1) * T) = (e + 1) ^ 2 * (T * T) := by ring
      omega
    have h3 := Nat.mul_le_mul_left (3 * (rwd + 1)) h2
    have h4 : 3 * (rwd + 1) * (e + 1) ^ 2 ≤ K1 := by rw [hK1]; omega
    have h5 := hKL _ h4
    have h6 : 3 * (rwd + 1) * ((e + 1) ^ 2 * (T * T)) = 3 * (rwd + 1) * (e + 1) ^ 2 * (T * T) := by
      ring
    omega
  have h41 : 41 ≤ B := by omega
  exact ⟨hspace, hPos, hL1, hSVL, hSL, hLS, hLB, hD, hsetL1, hsetL2, h41⟩

/-- **NPSPACE ⊆ PSPACE.** Every decision problem whose language is decided by a
nondeterministic multi-tape Turing machine (binary alphabet, finitely many states) in space
$O(n^d)$ is decided by a deterministic multi-tape Turing machine that halts on every input and
uses space $O(n^{d'})$ for some $d'$, that is, belongs to `PSPACE`.

Source: W. J. Savitch, "Relationships between nondeterministic and deterministic tape
complexities", Journal of Computer and System Sciences 4 (1970), 177-192. -/
theorem NPSPACE_subset_PSPACE : NPSPACE ⊆ PSPACE := by
  intro Lg hLg
  obtain ⟨d, c₁, c₂, k, State, hfin, M, hM⟩ := hLg
  classical
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨e, he⟩ : ∃ e, e = c₁ + c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨rwd, hrwd⟩ : ∃ r, r = rowW k State := ⟨_, rfl⟩
  obtain ⟨rk, hrk⟩ : ∃ r, r = rK k State := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * rwd * e + rwd + 1 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 6 * A ^ 2 + (2 * rk * e + 2 * rk + 4 * e + 16) +
      (e + 1) * 2 ^ (d + 2) + 3 * (rwd + 1) * (e + 1) ^ 2 + A + 10 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = K1 + A ^ 2 + 21 * A + 200 := ⟨_, rfl⟩
  suffices h : ∀ x : List Bool, ∃ s', Exec (savProg M e d).body noOracle.Ret
      ((Polynomial.C K * (Polynomial.X + 1) ^ (2 * d + 2)).eval x.length) 0 (savProg M e d).main
      (update (fun _ => []) (savProg M e d).inp x.reverse) s' ∧
      (s' (savProg M e d).res).head? = some (decide (x ∈ langOf Lg)) by
    have hmain := mem_PSPACE_of_exec (savProg M e d) noOracle _
      (fun x => decide (x ∈ langOf Lg)) h
    change langOf Lg ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE
    simpa using hmain
  intro x
  obtain ⟨T, hT⟩ : ∃ T, T = (x.length + 1) ^ (d + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = K1 * (T * T) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (K1 + A ^ 2 + 21 * A + 200) * (T * T) := ⟨_, rfl⟩
  have hS : setupS e d x = e * T := by rw [hT]; rfl
  have hWe : width k State (setupS e d x) = rwd * (2 * setupS e d x + 1) := by rw [hrwd]; rfl
  obtain ⟨hspace, hPos, hL1, hSVL, hSL, hLS', hLB, hD', hsetL1, hsetL2, h41⟩ :=
    size_bounds (n := x.length) (rk := rk) he hT hS hWe hA hK1 hL hB
  have hBeq : (Polynomial.C K * (Polynomial.X + 1) ^ (2 * d + 2)).eval x.length = B := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [hB, hK, hT, ← pow_add, show d + 1 + (d + 1) = 2 * d + 2 by omega]
  rw [hBeq]
  have hLS : LSb k State x (setupS e d x) ≤ L := by
    simp only [LSb, rB]
    rw [← hrk]
    exact hLS'
  have hD : reachDepth (width k State (setupS e d x)) 40 (width k State (setupS e d x)) +
      width k State (setupS e d x) + 40 + 20 ≤ B := by
    simp only [reachDepth]
    exact hD'
  have hsetL2' : 3 * (rowW k State + 1) * (setupS e d x + 1) ^ 2 ≤ L := by
    rw [← hrwd]
    exact hsetL2
  have hW1L : rowW k State * (2 * setupS e d x + 1) ≤ L := by
    have : width k State (setupS e d x) = rowW k State * (2 * setupS e d x + 1) := rfl
    omega
  have hs0b : Bd L (update (fun _ => []) (.inr .INP) x.reverse : Regs (SReg ⊕ QReg)) := by
    intro r
    simp only [Function.update_apply]
    split_ifs
    · simp only [List.length_reverse]; omega
    · simp
  have hsetup := exec_setupC (body := savBody (stepS M) (accS k State)) (Ret := noOracle.Ret)
    (B := B) (n := 1) (L := L) (s := update (fun _ => []) (.inr .INP) x.reverse) (x := x) e d
    (rowW k State) (inp := .inr .INP) (nn := .inr .NN) (sr := .inr .SR) (wid := .inl .WID)
    (ru := .inr .RU) (nr := .inr .NR) (one := .inr .ONE) (cnt := .inr .CNT) (y1 := .inr .Y1)
    (y2 := .inr .Y2) (cy := .inr .CY) (by decide) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by omega) (by omega) hs0b hsetL1 hsetL2'
  generalize hs1 : update (update (update (update (update
    (update (fun _ => []) (.inr .INP) x.reverse : Regs (SReg ⊕ QReg)) (.inr .NN)
    (List.replicate (x.length + 1) true)) (.inr .SR) (List.replicate (setupS e d x) true))
    (.inl .WID) (List.replicate (rowW k State * (2 * setupS e d x + 1)) true))
    (.inr .RU) (List.replicate (setupS e d x) false ++ true ::
      List.replicate (setupS e d x) false))
    (.inr .NR) (bin (x.length + 1) (x.length + 1)) = s1 at hsetup
  have hs1b : Bd L s1 := by
    rw [← hs1]
    refine ((((hs0b.update _ ?_).update _ ?_).update _ ?_).update _ ?_).update _ ?_ <;>
      simp only [List.length_replicate, List.length_append, List.length_cons, length_bin] <;>
      omega
  have henv : EnvR x (setupS e d x) (fun q => s1 (.inr q)) := by
    intro q
    change s1 (.inr q) = _
    rw [← hs1]
    cases q <;> simp [ev, ruler]
  have hWID : s1 (.inl .WID) = List.replicate (width k State (setupS e d x)) true := by
    rw [← hs1]
    simp [width]
  obtain ⟨s', b, hex, hF, hb⟩ := exec_savMain (stepS M) (accS k State) (Ret := noOracle.Ret)
    (B := B) (L := L) (W := width k State (setupS e d x)) (E := edgeC M x (setupS e d x))
    (Env := EnvR x (setupS e d x)) (d := 40)
    (initC := initS M) (acc := accC' k State x (setupS e d x))
    (c0 := code (winInit M x.length (setupS e d x)))
    (LS := LSb k State x (setupS e d x)) (δ := 0)
    (stepSpec M hPos) (accSpec M hPos) (initSpec M) (length_code _) hL1 hLS (by omega) hSVL hD
    (s := s1) henv hWID (by rw [← hs1]; simp) (by rw [← hs1]; simp) (by rw [← hs1]; simp)
    (by rw [← hs1]; simp) (by rw [← hs1]; simp) (by rw [← hs1]; simp) (by rw [← hs1]; simp)
    (by rw [← hs1]; simp) (by rw [← hs1]; simp) (by rw [← hs1]; simp) hs1b
  refine ⟨s', .seq hsetup hex, ?_⟩
  change (s' (.inl .F)).head? = some (decide (x ∈ langOf Lg))
  have hmem : x ∈ langOf Lg ↔ b = true :=
    (mem_iff_reach hM hspace).trans ((codes_iff M hPos).symm.trans hb.symm)
  rw [hF]
  simp only [List.head?_cons, Option.some.injEq]
  cases b <;> simp [hmem]

end Cslib.Complexity.Savitch
