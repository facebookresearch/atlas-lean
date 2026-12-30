/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
public import CSLibExt.Computability.Machines.Turing.Universal.Diagonalization
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Machines.Turing.Universal.DiagonalDecider
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import Mathlib.Tactic.Linarith

/-!
# There is an EXP language outside P (time-hierarchy separation)

This module proves `MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.p_ne_exp`: there is a decision
problem in `Cslib.Complexity.Classes.EXP` that does not belong to
`MetaMathlibExt.ComplexityTheory.P`.

## Proof overview

The witness is the single-tape diagonal language `Cslib.Turing.Universal.diag (fun n ↦ 2 ^ n)`,
which accepts a bitstring `x` iff `x` is the code stack `Clocked.codeCells c` of a single-tape
code `c` that does not halt on `x` within `2 ^ |x|` steps with output `[bitSym true]`. This
cross-model route is derived here rather than routed through a single-model time hierarchy theorem.

1. **`diag (fun n ↦ 2 ^ n) ∉ P`.** Every problem in `P` lies in `SingleTapeP`
   (`Cslib.Complexity.P_subset_singleTapeP`). Each finite-alphabet `SingleTapeTM` is simulated in
   two steps per step by a Mathlib `TM0` machine over `Option Symbol`, which
   `Universal.Code.exists_code` turns into a single-tape `Code` deciding the same problem in
   polynomial time. Appending one unreachable transition row at a fresh state index produces an
   equivalent `Code` whose code stack is arbitrarily long; picking the length above the threshold
   where `p.eval n ≤ 2 ^ n` yields a contradiction with `Universal.diag_codeCells`.
2. **`diag (fun n ↦ 2 ^ n) ∈ EXP`.** A binary multi-stack `TM2` pipeline over `Bool` stacks
   composes four components via `TM2Embedding.runLe_embed` with shared handoff stacks:
   `Diag.Check.prog` (validating code stacks), a unary-doubling layout machine `ExpLayout.prog`
   (writing `encIn` with clock `2 ^ |x|`, defined on all bitstrings and returning the malformed
   sentinel `[false, true, true, false, false]` on inputs not starting with `true`),
   `Clocked.prog` (the clocked universal simulator), and `Diag.Readout.prog` (complementing the
   answer). The pipeline halts within `O(2 ^ (2 * n))` steps, hence within `O(2 ^ (n ^ 2))` steps,
   and `Cslib.Complexity.TM2ToMultiTape.exists_finMachine` compiles it with linear step overhead
   into a finite-state binary `MultiTapeTM` witnessing membership in `EXP`.

## References

- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (Section 2.6.2,
  Definition 2.24, p. 57; Section 3.1, Theorem 3.1, p. 66)][arora2007complexity].
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (Corollary 3.5)][arora2009complexity] (not read; unverified).
- [J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*
  (Transactions of the American Mathematical Society 117 (1965),
  pp. 285--306)][hartmanis1965computational] (not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.PneqEXP

open _root_.Turing Relation Function
open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open Cslib.Turing Cslib.Turing.Universal Cslib.Turing.Universal.Clocked
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding

/-! ### Part 1: Every problem in `P` is decided by a `Universal.Code` in polynomial time -/

section SingleTapeToCode

/-- Control states for the two-step `TM0` simulation of a `SingleTapeTM`. -/
private inductive STState (Q : Type) where
  | run (q : Q)
  | move (q : Option Q) (d : Option Dir)
  | stop
  deriving DecidableEq

private instance {Q : Type} [Inhabited Q] : Inhabited (STState Q) := ⟨.run default⟩

private instance instFiniteDir : Finite Dir :=
  Finite.of_injective (fun d : Dir ↦ match d with | .left => false | .right => true) (by
    rintro (_ | _) (_ | _) h <;> simp_all)

private instance {Q : Type} [Finite Q] : Finite (STState Q) :=
  Finite.of_injective
    (fun s : STState Q ↦
      match s with
      | .run q => Sum.inl q
      | .move q d => Sum.inr (Sum.inl (q, d))
      | .stop => Sum.inr (Sum.inr ()))
    (by rintro (_ | ⟨_, _⟩ | _) (_ | ⟨_, _⟩ | _) h <;> simp_all)

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Two-step `TM0` machine simulating `tm : SingleTapeTM Symbol` over `Option Symbol`
(with `none` as the blank). Each `SingleTapeTM` step writes the new symbol in step 1 and
performs the optional head move in step 2 (re-writing the current symbol when staying put). -/
private def stToTM0 (tm : SingleTapeTM Symbol) : TM0.Machine (Option Symbol) (STState tm.State)
  | .run q, s =>
    let res := tm.tr q s
    some (.move res.2 res.1.movement, .write res.1.symbol)
  | .move q (some d), _ =>
    some (q.elim .stop .run, .move d)
  | .move q none, s =>
    some (q.elim .stop .run, .write s)
  | .stop, _ => none

/-- Embedding of `SingleTapeTM` configurations into `stToTM0` configurations. -/
private def encodeSTCfg (tm : SingleTapeTM Symbol) (c : tm.Cfg) :
    TM0.Cfg (Option Symbol) (STState tm.State) :=
  ⟨c.state.elim .stop .run, c.BiTape.toTape⟩

private theorem encodeSTCfg_init (tm : SingleTapeTM Symbol) (l : List Symbol) :
    encodeSTCfg tm (tm.initCfg l) = TM0.init (l.map some) := by
  simp [encodeSTCfg, SingleTapeTM.initCfg, TM0.init, BiTape.toTape_mk₁]
  rfl

private theorem stToTM0_two_steps (tm : SingleTapeTM Symbol) {c₁ c₂ : tm.Cfg}
    (h : tm.TransitionRelation c₁ c₂) :
    (flip bind (TM0.step (stToTM0 tm)))^[2] (some (encodeSTCfg tm c₁)) =
      some (encodeSTCfg tm c₂) := by
  rcases c₁ with ⟨_ | q, t⟩
  · simp [SingleTapeTM.TransitionRelation] at h
  · simp only [SingleTapeTM.TransitionRelation, SingleTapeTM.step] at h
    generalize htr : tm.tr q t.head = res at h
    rcases res with ⟨⟨wr, dir⟩, q'⟩
    cases Option.some.inj h
    have hstep1 : TM0.step (stToTM0 tm) (encodeSTCfg tm ⟨some q, t⟩) =
        some ⟨.move q' dir, (t.write wr).toTape⟩ := by
      simp [encodeSTCfg, TM0.step, stToTM0, BiTape.head_toTape, htr, BiTape.toTape_write]
    have hstep2 : TM0.step (stToTM0 tm) ⟨.move q' dir, (t.write wr).toTape⟩ =
        some (encodeSTCfg tm ⟨q', (t.write wr).optionMove dir⟩) := by
      cases dir with
      | none =>
        simp [encodeSTCfg, TM0.step, stToTM0, BiTape.optionMove]
      | some d =>
        simp [encodeSTCfg, TM0.step, stToTM0, BiTape.optionMove, BiTape.toTape_move]
    change (flip bind (TM0.step (stToTM0 tm)))
      (TM0.step (stToTM0 tm) (encodeSTCfg tm ⟨some q, t⟩)) = _
    rw [hstep1]
    simpa [flip, htr] using hstep2

private theorem stToTM0_relatesInSteps (tm : SingleTapeTM Symbol) {n : ℕ} {c₁ c₂ : tm.Cfg}
    (h : RelatesInSteps tm.TransitionRelation c₁ c₂ n) :
    (flip bind (TM0.step (stToTM0 tm)))^[2 * n] (some (encodeSTCfg tm c₁)) =
      some (encodeSTCfg tm c₂) := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hbc ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, stToTM0_two_steps tm hbc]

private theorem list_eq_singleton_of_listBlank_eq {l : List ℕ} {a : ℕ}
    (hl : l.getLast? ≠ some 0) (ha : a ≠ 0) (h : ListBlank.mk l = ListBlank.mk [a]) :
    l = [a] := by
  rcases Quotient.exact h with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero => simpa using hk.symm
    | succ k =>
      exfalso
      have hne : List.replicate (k + 1) (0 : ℕ) ≠ [] := by simp
      have hlast : ([a] : List ℕ).getLast? = (l ++ List.replicate (k + 1) 0).getLast? :=
        congrArg List.getLast? hk
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate] at hlast
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact ha hlast
  · cases k with
    | zero => simpa using hk
    | succ k =>
      exfalso
      have hne : List.replicate (k + 1) (0 : ℕ) ≠ [] := by simp
      have hlast : l.getLast? = ([a] ++ List.replicate (k + 1) 0).getLast? :=
        congrArg List.getLast? hk
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate] at hlast
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hlast
      exact hl hlast

/-- Every decision problem in `SingleTapeP` is decided by some `Code` within a number of steps that
is polynomial in the length of the input. -/
public theorem exists_code_of_mem_singleTapeP {L : DecisionProblem}
    (hL : L ∈ Cslib.Complexity.SingleTapeP) :
    ∃ (c : Code) (p : Polynomial ℕ), c.DecidesWithin L (fun n ↦ p.eval n) := by
  obtain ⟨Symbol, _, _, ι, hι, tm, p, htm⟩ := hL
  let M := stToTM0 tm
  have hSupp : TM0.Supports M (Set.univ : Set (STState tm.State)) := ⟨trivial, fun _ _ ↦ trivial⟩
  obtain ⟨c, f, _, hf, heval, hhalts⟩ :=
    Code.exists_code M hSupp Set.finite_univ (fun b ↦ some (ι b))
      ((Option.some_injective Symbol).comp hι) (fun _ ↦ Option.some_ne_none _)
  refine ⟨c, 2 * p, fun w ↦ ?_⟩
  obtain ⟨m, hm, hrel⟩ := htm w
  have hit := stToTM0_relatesInSteps tm hrel
  rw [encodeSTCfg_init] at hit
  have hstop : TM0.step M (encodeSTCfg tm (tm.haltCfg [ι (L w)])) = none := rfl
  have hmap : ((w.map ι).map some).map f = input w := by
    simp [input, List.map_map, Function.comp_def, hf]
  have hMhalts : HaltsWithin M ((w.map ι).map some) (2 * p.eval w.length) :=
    ⟨2 * m, by omega, _, hit, hstop⟩
  have hChalts : HaltsWithin c.machine (input w) (2 * p.eval w.length) := by
    rw [← hmap]
    exact (hhalts _ _).2 hMhalts
  have hsome : (c.evalSteps w (2 * p.eval w.length)).isSome :=
    (Code.isSome_evalSteps_iff c w _).2 hChalts
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 hsome
  have hMeval : TM0.eval M ((w.map ι).map some) = Part.some (ListBlank.mk [some (ι (L w))]) := by
    have hmem : encodeSTCfg tm (tm.haltCfg [ι (L w)]) ∈
        StateTransition.eval (TM0.step M) (TM0.init ((w.map ι).map some)) :=
      StateTransition.mem_eval.2
        ⟨MetaMathlibExt.TM2Recursive.reaches_of_iterate_eq_some hit, hstop⟩
    rw [TM0.eval, Part.eq_some_iff]
    refine (Part.mem_map_iff _).2 ⟨_, hmem, ?_⟩
    simp [encodeSTCfg, SingleTapeTM.haltCfg, BiTape.toTape_mk₁, Tape.mk₁, Tape.mk₂, Tape.mk',
      Tape.right₀]
  have hCeval1 : TM0.eval c.machine (input w) = Part.some (ListBlank.mk [bitSym (L w)]) := by
    rw [← hmap, heval, hMeval, Part.map_some, ListBlank.map_mk]
    simp [hf]
  have hCeval2 : TM0.eval c.machine (input w) = Part.some (ListBlank.mk out) :=
    Code.eval_eq_some_of_evalSteps_eq_some hout
  have hlb : ListBlank.mk out = ListBlank.mk [bitSym (L w)] :=
    Part.some_injective (hCeval2.symm.trans hCeval1)
  have houtLast : out.getLast? ≠ some 0 := by
    have hcfg := ((Code.evalSteps_eq_some_iff_output c w _ out).1 hout).2
    rw [← hcfg, Code.Cfg.output, List.rdropWhile, List.getLast?_reverse]
    have hnot := List.head?_dropWhile_not (· == 0)
      ((c.cfgAfter w (2 * p.eval w.length)).head ::
        (c.cfgAfter w (2 * p.eval w.length)).right).reverse
    intro h0
    rw [h0] at hnot
    simp at hnot
  have hbitNe : bitSym (L w) ≠ 0 := by cases L w <;> decide
  have houtEq : out = [bitSym (L w)] := list_eq_singleton_of_listBlank_eq houtLast hbitNe hlb
  simpa [Polynomial.eval_mul, Polynomial.eval_ofNat, houtEq] using hout

end SingleTapeToCode

/-! ### Part 2: Padding a code and separating `diag (2 ^ ·)` from `P` -/

section CodePadding

/-- A state index strictly above every table row index and every state reachable by `c`. -/
private def padRow (c : Code) : ℕ := max c.table.length (c.states.sup id + 1)

/-- Append one unreachable row at index `padRow c` holding the transition `(0, N)` at column `0`.
This preserves all reachable behavior while forcing `|(codeCells (padCode c N))| ≥ N`. -/
private def padCode (c : Code) (N : ℕ) : Code :=
  ⟨c.table ++ List.replicate (padRow c - c.table.length) [] ++ [[some (0, N)]]⟩

private theorem padCode_lookup_of_lt (c : Code) (N : ℕ) {q : ℕ} (hq : q < padRow c) (a : ℕ) :
    (padCode c N).lookup q a = c.lookup q a := by
  have hlen : (c.table ++ List.replicate (padRow c - c.table.length) []).length = padRow c := by
    simp only [List.length_append, List.length_replicate, padRow]
    omega
  simp only [Code.lookup, padCode]
  rw [List.getElem?_append_left (by omega)]
  by_cases hqt : q < c.table.length
  · rw [List.getElem?_append_left hqt]
  · have hge : c.table.length ≤ q := Nat.not_lt.1 hqt
    have hidx : q - c.table.length < padRow c - c.table.length := by omega
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge, List.getElem?_replicate]
    simp only [hidx, ↓reduceIte]
    rfl

private theorem padCode_lookup_padRow (c : Code) (N : ℕ) :
    (padCode c N).lookup (padRow c) 0 = some (0, N) := by
  have hlen : (c.table ++ List.replicate (padRow c - c.table.length) []).length = padRow c := by
    simp only [List.length_append, List.length_replicate, padRow]
    omega
  simp only [Code.lookup, padCode]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem state_lt_padRow {c : Code} {q : ℕ} (hq : q ∈ c.states) : q < padRow c := by
  have hle : q ≤ c.states.sup id := Finset.le_sup (f := id) hq
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)

private theorem step_mem_states {c : Code} {k k' : Code.Cfg} (hk : k.q ∈ c.states)
    (h : c.step k = some k') : k'.q ∈ c.states := by
  simp only [Code.step, Option.map_eq_some_iff] at h
  obtain ⟨⟨q', s⟩, hlk, rfl⟩ := h
  have hmach : c.machine k.q k.head = some (q', decodeStmt s) := by
    simp [Code.machine, hlk]
  have hq' := c.supports_machine.2 hmach hk
  have hact : (k.act q' s).q = q' := by rcases s with _ | _ | a <;> rfl
  rw [hact]
  exact hq'

/-- The state of the configuration `c.cfgAfter x t` belongs to `c.states`. -/
public theorem cfgAfter_mem_states (c : Code) (x : List Bool) (t : ℕ) :
    (c.cfgAfter x t).q ∈ c.states := by
  induction t with
  | zero => exact c.supports_machine.1
  | succ t ih =>
    have hsucc : c.cfgAfter x (t + 1) = c.stepOrStay (c.cfgAfter x t) := by
      simp only [Code.cfgAfter, Function.iterate_succ_apply']
    rw [hsucc, Code.stepOrStay]
    cases hs : c.step (c.cfgAfter x t) with
    | none => exact ih
    | some k' => exact step_mem_states ih hs

private theorem padCode_step_of_mem_states (c : Code) (N : ℕ) {k : Code.Cfg}
    (hk : k.q ∈ c.states) : (padCode c N).step k = c.step k := by
  simp only [Code.step, padCode_lookup_of_lt c N (state_lt_padRow hk)]

private theorem padCode_cfgAfter (c : Code) (N : ℕ) (x : List Bool) (t : ℕ) :
    (padCode c N).cfgAfter x t = c.cfgAfter x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : (padCode c N).cfgAfter x (t + 1) =
        (padCode c N).stepOrStay ((padCode c N).cfgAfter x t) := by
      simp only [Code.cfgAfter, Function.iterate_succ_apply']
    have h2 : c.cfgAfter x (t + 1) = c.stepOrStay (c.cfgAfter x t) := by
      simp only [Code.cfgAfter, Function.iterate_succ_apply']
    rw [h1, h2, ih, Code.stepOrStay, Code.stepOrStay,
      padCode_step_of_mem_states c N (cfgAfter_mem_states c x t)]

private theorem padCode_evalSteps (c : Code) (N : ℕ) (x : List Bool) (T : ℕ) :
    (padCode c N).evalSteps x T = c.evalSteps x T := by
  simp only [Code.evalSteps, padCode_cfgAfter,
    padCode_step_of_mem_states c N (cfgAfter_mem_states c x T)]

private theorem action_le_length_cells_of_findEntry {q a q' s : ℕ} :
    ∀ {es : List (ℕ × ℕ × ℕ × ℕ)},
      findEntry q a es = some (q', s) → s ≤ (cells (entryNums es)).length
  | [], h => by simp [findEntry] at h
  | e :: es, h => by
    rw [cells_entryNums_cons]
    simp only [findEntry, List.length_append] at h ⊢
    split_ifs at h with hqa
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [cell, List.length_append, List.length_replicate, List.length_singleton]
      omega
    · have ih := action_le_length_cells_of_findEntry h
      omega

private theorem le_length_codeCells_padCode (c : Code) (N : ℕ) :
    N ≤ (codeCells (padCode c N)).length := by
  have hfe : findEntry (padRow c) 0 (entries (padCode c N)) = some (0, N) := by
    rw [findEntry_entries, padCode_lookup_padRow]
  exact action_le_length_cells_of_findEntry hfe

private theorem exists_poly_le_two_pow (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, p.eval n ≤ 2 ^ n := by
  obtain ⟨c, e, _, hp⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow p
  set k := 2 * e + 1
  refine ⟨k * max (c + 1) k, fun n hn ↦ ?_⟩
  set m := n / k
  have hkpos : 0 < k := by omega
  have hm : max (c + 1) k ≤ m := (Nat.le_div_iff_mul_le hkpos).2 (by simpa [Nat.mul_comm] using hn)
  have hmc : c + 1 ≤ m := (le_max_left _ _).trans hm
  have hmk : k ≤ m := (le_max_right _ _).trans hm
  have hlt : n < k * (m + 1) := Nat.lt_mul_div_succ n hkpos
  have hnc : n + c ≤ (2 ^ m) ^ 2 := by
    have h1 : n + c ≤ k * (m + 1) + m := by omega
    have h2 : k * (m + 1) + m ≤ m * (m + 1) + (m + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hmk) (Nat.le_succ m)
    have h3 : m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by ring
    have h4 : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m :=
      Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
    simpa [sq] using ((h1.trans h2).trans (le_of_eq h3)).trans h4
  calc p.eval n
      ≤ (n + c) ^ e := hp n
    _ ≤ ((2 ^ m) ^ 2) ^ e := Nat.pow_le_pow_left hnc e
    _ = 2 ^ (2 * e * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    _ ≤ 2 ^ (k * m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega))
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n k)

private theorem diag_two_pow_not_mem_P :
    diag (fun n ↦ 2 ^ n) ∉ MetaMathlibExt.ComplexityTheory.P := by
  intro hP
  obtain ⟨c, p, hc⟩ := exists_code_of_mem_singleTapeP (Cslib.Complexity.P_subset_singleTapeP hP)
  obtain ⟨N, hN⟩ := exists_poly_le_two_pow p
  let c' := padCode c N
  let x := codeCells c'
  have hxlen : N ≤ x.length := le_length_codeCells_padCode c N
  have hbound : p.eval x.length ≤ 2 ^ x.length := hN x.length hxlen
  have hev : c'.evalSteps x (2 ^ x.length) = some [bitSym (diag (fun n ↦ 2 ^ n) x)] := by
    rw [padCode_evalSteps]
    exact Code.evalSteps_mono (hc x) hbound
  have hdiag := diag_codeCells (fun n ↦ 2 ^ n) c'
  change diag (fun n ↦ 2 ^ n) x =
      decide (c'.evalSteps x (2 ^ x.length) ≠ some [bitSym true]) at hdiag
  rw [hev] at hdiag
  cases hb : diag (fun n ↦ 2 ^ n) x <;> simp [hb, bitSym] at hdiag

end CodePadding

/-! ### Part 3: Binary `TM2` exponential-clock layout and 4-stage pipeline for `EXP` -/

section ExpPipeline

/-- Stacks of the exponential-clock layout component. Every stack holds `Bool`. -/
private inductive ExpLayoutK | X | Z | N | A | B1 | B2 | O
  deriving DecidableEq

private instance ExpLayoutK.instFintype : Fintype ExpLayoutK where
  elems := ⟨↑[ExpLayoutK.X, .Z, .N, .A, .B1, .B2, .O], by decide⟩
  complete k := by cases k <;> decide

/-- Control labels of the exponential-clock layout component. -/
private inductive ExpLayoutLab
  | s0 | p1 | p1b | sep | p2 | p2b | expInit | expLoop | expDbl | expB1 | expB2
  | expMark | expEmit | bad | done
  deriving DecidableEq

private instance ExpLayoutLab.instFintype : Fintype ExpLayoutLab where
  elems := ⟨↑[ExpLayoutLab.s0, .p1, .p1b, .sep, .p2, .p2b, .expInit, .expLoop, .expDbl,
    .expB1, .expB2, .expMark, .expEmit, .bad, .done], by decide⟩
  complete l := by cases l <;> decide

private abbrev ExpLayoutΓ : ExpLayoutK → Type := fun _ ↦ Bool

/-- Layout program for clock `2 ^ |x|`. Correct on all bitstrings: on `true :: x` it writes
`cell (2 ^ |x|) ++ cells (input x) ++ (false :: x.reverse)` onto `O`; on `[]` or `false :: _`
(malformed code stacks as flagged by `Diag.Check.answer`) it writes the fixed sentinel
`[false, true, true, false, false]`. -/
private def expLayoutProg : ExpLayoutLab → TM2.Stmt ExpLayoutΓ ExpLayoutLab Bool
  | .s0 => .pop .X (fun _ o ↦ o == some true)
      (.branch id (.goto fun _ ↦ .p1) (.goto fun _ ↦ .bad))
  | .p1 => .peek .X (fun _ o ↦ o.isSome) (.branch id (.goto fun _ ↦ .p1b) (.goto fun _ ↦ .sep))
  | .p1b => .pop .X (fun _ o ↦ o.getD false) (.branch id
      (.push .O (fun _ ↦ true) (.push .Z (fun _ ↦ true) (.push .N (fun _ ↦ true)
        (.goto fun _ ↦ .p1))))
      (.push .O (fun _ ↦ false) (.push .Z (fun _ ↦ false) (.push .N (fun _ ↦ true)
        (.goto fun _ ↦ .p1)))))
  | .sep => incr .O false .p2
  | .p2 => .peek .Z (fun _ o ↦ o.isSome) (.branch id (.goto fun _ ↦ .p2b) (.goto fun _ ↦ .expInit))
  | .p2b => .pop .Z (fun _ o ↦ o.getD false) (.branch id
      (.push .O (fun _ ↦ false) (.push .O (fun _ ↦ true) (.push .O (fun _ ↦ true)
        (.goto fun _ ↦ .p2))))
      (.push .O (fun _ ↦ false) (.push .O (fun _ ↦ true) (.goto fun _ ↦ .p2))))
  | .expInit => incr .A true .expLoop
  | .expLoop => decr .N .expMark .expDbl
  | .expDbl => xfer .A [⟨.B1, true⟩, ⟨.B2, true⟩] .expDbl .expB1
  | .expB1 => xfer .B1 [⟨.A, true⟩] .expB1 .expB2
  | .expB2 => xfer .B2 [⟨.A, true⟩] .expB2 .expLoop
  | .expMark => incr .O false .expEmit
  | .expEmit => xfer .A [⟨.O, true⟩] .expEmit .done
  | .bad => emitR .O [false, true, true, false, false] .done
  | .done => .halt

/-- Target bitstring produced by `expLayoutProg`, defined on all bitstrings `List Bool`. -/
private def expLayout : List Bool → List Bool
  | true :: x => cell (2 ^ x.length) ++ (cells (input x) ++ (false :: x.reverse))
  | _ => [false, true, true, false, false]

private theorem expLayout_answer (x : List Bool) :
    expLayout (Diag.Check.answer x) =
      encIn (diagArg (fun n ↦ 2 ^ n) x).1 (diagArg (fun n ↦ 2 ^ n) x).2.1
        (diagArg (fun n ↦ 2 ^ n) x).2.2 := by
  rw [encIn_diagArg, ← Diag.chkFrom_zero]
  by_cases h : Diag.chkFrom 0 0 x = true <;> simp [Diag.Check.answer, expLayout, h]

private theorem expLayout_p1_run :
    ∀ (x : List Bool) (v : Bool) (S : ∀ k, List (ExpLayoutΓ k)), S .X = x →
      ∃ v' S', Run expLayoutProg (2 * x.length + 1) ⟨some .p1, v, S⟩ ⟨some .sep, v', S'⟩ ∧
        S' .O = x.reverse ++ S .O ∧ S' .Z = x.reverse ++ S .Z ∧
        S' .N = cnt true x.length ++ S .N ∧
        ∀ k, k ≠ ExpLayoutK.X → k ≠ ExpLayoutK.O → k ≠ ExpLayoutK.Z → k ≠ ExpLayoutK.N →
          S' k = S k
  | [], v, S, hX =>
    ⟨false, S, Run.single (by simp [expLayoutProg, TM2.stepAux, hX]),
      by simp, by simp, by simp, fun _ _ _ _ _ ↦ rfl⟩
  | b :: x, v, S, hX => by
    have r₁ : Run expLayoutProg 1 ⟨some .p1, v, S⟩ ⟨some .p1b, true, S⟩ :=
      Run.single (by simp [expLayoutProg, TM2.stepAux, hX])
    set S₁ := update (update (update (update S .X x) .O (b :: S .O)) .Z (b :: S .Z))
      .N (true :: S .N) with hS₁
    have r₂ : Run expLayoutProg 1 ⟨some .p1b, true, S⟩ ⟨some .p1, b, S₁⟩ := by
      refine Run.single ?_
      cases b <;>
      · simp only [expLayoutProg, TM2.stepAux, hX, List.head?_cons, List.tail_cons,
          Option.getD_some, id, Bool.cond_true, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
        funext k
        cases k <;> simp [hS₁]
    obtain ⟨v', S', r₃, hO, hZ, hN, hk⟩ := expLayout_p1_run x b S₁ (by simp [hS₁])
    refine ⟨v', S', ((r₁.trans r₂).trans r₃).of_eq (by simp; omega), ?_, ?_, ?_,
      fun k h1 h2 h3 h4 ↦ ?_⟩
    · rw [hO]; simp [hS₁]
    · rw [hZ]; simp [hS₁]
    · rw [hN]; simp [hS₁, List.replicate_succ']
    · rw [hk k h1 h2 h3 h4]
      simp [hS₁, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4]

private theorem expLayout_p2_run :
    ∀ (z : List Bool) (v : Bool) (S : ∀ k, List (ExpLayoutΓ k)), S .Z = z →
      ∃ v' S', Run expLayoutProg (2 * z.length + 1) ⟨some .p2, v, S⟩ ⟨some .expInit, v', S'⟩ ∧
        S' .O = cells (input z.reverse) ++ S .O ∧
        ∀ k, k ≠ ExpLayoutK.Z → k ≠ ExpLayoutK.O → S' k = S k
  | [], v, S, hZ =>
    ⟨false, S, Run.single (by simp [expLayoutProg, TM2.stepAux, hZ]),
      by simp [input, cells], fun _ _ _ ↦ rfl⟩
  | b :: z, v, S, hZ => by
    have r₁ : Run expLayoutProg 1 ⟨some .p2, v, S⟩ ⟨some .p2b, true, S⟩ :=
      Run.single (by simp [expLayoutProg, TM2.stepAux, hZ])
    set S₁ := update (update S .Z z) .O (cell (bitSym b) ++ S .O) with hS₁
    have r₂ : Run expLayoutProg 1 ⟨some .p2b, true, S⟩ ⟨some .p2, b, S₁⟩ := by
      refine Run.single ?_
      cases b <;>
      · simp only [expLayoutProg, TM2.stepAux, hZ, List.head?_cons, List.tail_cons,
          Option.getD_some, id, Bool.cond_true, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
        funext k
        cases k <;> simp [hS₁, cell, bitSym, cnt, List.replicate_succ]
    obtain ⟨v', S', r₃, hO, hk⟩ := expLayout_p2_run z b S₁ (by simp [hS₁])
    refine ⟨v', S', ((r₁.trans r₂).trans r₃).of_eq (by simp; omega), ?_, fun k h1 h2 ↦ ?_⟩
    · rw [hO]
      simp [hS₁, input, cells]
    · rw [hk k h1 h2]
      simp [hS₁, update_of_ne h1, update_of_ne h2]

private theorem expLayout_expLoop_run :
    ∀ (r m : ℕ) (v : Bool) (S : ∀ k, List (ExpLayoutΓ k)),
      S .N = cnt true r → S .A = cnt true m → S .B1 = [] → S .B2 = [] →
      ∃ v' S',
        Run expLayoutProg (3 * m * (2 ^ r - 1) + 4 * r + 1)
          ⟨some .expLoop, v, S⟩ ⟨some .expMark, v', S'⟩ ∧
        S' .A = cnt true (m * 2 ^ r) ∧ S' .O = S .O
  | 0, m, v, S, hN, hA, _, _ => by
    have r₁ := decr_run_zero (M := expLayoutProg) (self := .expLoop) (ifZero := .expMark)
      (ifPos := .expDbl) (k := .N) rfl v hN
    exact ⟨_, S, r₁.of_eq (by simp), by simpa using hA, rfl⟩
  | r + 1, m, v, S, hN, hA, hB1, hB2 => by
    have r₁ := decr_run_cnt (M := expLayoutProg) (self := .expLoop) (ifZero := .expMark)
      (ifPos := .expDbl) (k := .N) (u := true) rfl v hN
    set S₁ := update S .N (cnt true r) with hS₁
    have r₂ := xfer_run (M := expLayoutProg) (self := .expDbl) (next := .expB1) (k := .A)
      (ps := [⟨.B1, true⟩, ⟨.B2, true⟩]) rfl (pair_nodupKeys _ _ (by decide)) (by simp) true m
      (Flag.tag true) S₁ (by simp [hS₁, hA])
    set S₂ := addU [⟨ExpLayoutK.B1, true⟩, ⟨ExpLayoutK.B2, true⟩] m (update S₁ .A []) with hS₂
    have r₃ := xfer_run (M := expLayoutProg) (self := .expB1) (next := .expB2) (k := .B1)
      (ps := [⟨.A, true⟩]) rfl (single_nodupKeys _) (by simp) true m (Flag.tag false) S₂
      (by simp [hS₂, addU_pair_fst, hS₁, hB1])
    set S₃ := addU [⟨ExpLayoutK.A, true⟩] m (update S₂ .B1 []) with hS₃
    have r₄ := xfer_run (M := expLayoutProg) (self := .expB2) (next := .expLoop) (k := .B2)
      (ps := [⟨.A, true⟩]) rfl (single_nodupKeys _) (by simp) true m (Flag.tag false) S₃
      (by simp [hS₃, addU_single_ne _ _ _ (show ExpLayoutK.B2 ≠ ExpLayoutK.A by decide),
        hS₂, addU_pair_snd _ _ _ _ (show ExpLayoutK.B2 ≠ ExpLayoutK.B1 by decide), hS₁, hB2])
    set S₄ := addU [⟨ExpLayoutK.A, true⟩] m (update S₃ .B2 []) with hS₄
    have h4N : S₄ .N = cnt true r := by
      simp [hS₄, addU_single_ne _ _ _ (show ExpLayoutK.N ≠ ExpLayoutK.A by decide),
        hS₃, hS₂, addU_pair_ne _ _ _ _ (show ExpLayoutK.N ≠ ExpLayoutK.B1 by decide)
          (show ExpLayoutK.N ≠ ExpLayoutK.B2 by decide), hS₁]
    have h4A : S₄ .A = cnt true (2 * m) := by
      simp only [hS₄, addU_single_self, update_of_ne (show ExpLayoutK.A ≠ ExpLayoutK.B2 by decide),
        hS₃, update_of_ne (show ExpLayoutK.A ≠ ExpLayoutK.B1 by decide),
        hS₂, addU_pair_ne _ _ _ _ (show ExpLayoutK.A ≠ ExpLayoutK.B1 by decide)
          (show ExpLayoutK.A ≠ ExpLayoutK.B2 by decide), update_self, List.append_nil, cnt_add]
      congr 1
      omega
    have h4B1 : S₄ .B1 = [] := by
      simp [hS₄, addU_single_ne _ _ _ (show ExpLayoutK.B1 ≠ ExpLayoutK.A by decide), hS₃]
    have h4B2 : S₄ .B2 = [] := by
      simp [hS₄, addU_single_ne _ _ _ (show ExpLayoutK.B2 ≠ ExpLayoutK.A by decide)]
    have h4O : S₄ .O = S .O := by
      simp [hS₄, addU_single_ne _ _ _ (show ExpLayoutK.O ≠ ExpLayoutK.A by decide),
        hS₃, hS₂, addU_pair_ne _ _ _ _ (show ExpLayoutK.O ≠ ExpLayoutK.B1 by decide)
          (show ExpLayoutK.O ≠ ExpLayoutK.B2 by decide), hS₁]
    obtain ⟨v', S', r₅, hA', hO'⟩ :=
      expLayout_expLoop_run r (2 * m) (Flag.tag false) S₄ h4N h4A h4B1 h4B2
    refine ⟨v', S', ((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).of_eq ?_, ?_, hO'.trans h4O⟩
    · have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      zify [hpow, show 1 ≤ 2 ^ r * 2 by omega]
      ring
    · rw [hA']
      congr 1
      rw [Nat.pow_succ]
      ring

private theorem expLayout_run (y : List Bool) :
    ∃ v S', RunLe expLayoutProg (4 * 2 ^ y.length + 8 * y.length + 5)
      ⟨some .s0, false, update (fun _ ↦ []) .X y⟩ ⟨some .done, v, S'⟩ ∧
      S' .O = expLayout y := by
  have hbad (y₀ : List Bool) (hy : (y₀.head? == some true) = false)
      (hlay : expLayout y₀ = [false, true, true, false, false]) :
      ∃ v S', RunLe expLayoutProg (4 * 2 ^ y₀.length + 8 * y₀.length + 5)
        ⟨some .s0, false, update (fun _ ↦ []) .X y₀⟩ ⟨some .done, v, S'⟩ ∧
        S' .O = expLayout y₀ := by
    let Sbad : ∀ k, List (ExpLayoutΓ k) :=
      update (update (fun _ ↦ []) .X y₀) .X y₀.tail
    have r₁ : Run expLayoutProg 1 ⟨some .s0, false, update (fun _ ↦ []) .X y₀⟩
        ⟨some .bad, false, Sbad⟩ :=
      Run.single (by simp [expLayoutProg, TM2.stepAux, hy, Sbad])
    have r₂ := emitR_run (M := expLayoutProg) (self := .bad) (next := .done) (k := .O)
      (ys := [false, true, true, false, false]) rfl false Sbad
    refine ⟨_, _, (r₁.trans r₂).le ?_, ?_⟩
    · have := Nat.one_le_two_pow (n := y₀.length)
      omega
    · simp [Sbad, hlay]
  rcases y with _ | ⟨_ | _, x⟩
  · exact hbad [] rfl rfl
  · exact hbad (false :: x) rfl rfl
  · set n := x.length with hn
    set S₁ : ∀ k, List (ExpLayoutΓ k) :=
      update (update (fun _ ↦ []) .X (true :: x)) .X x with hS₁
    have r₁ : Run expLayoutProg 1 ⟨some .s0, false, update (fun _ ↦ []) .X (true :: x)⟩
        ⟨some .p1, true, S₁⟩ := Run.single rfl
    have h1ne : ∀ k, k ≠ ExpLayoutK.X → S₁ k = [] := fun k hk ↦ by simp [hS₁, update_of_ne hk]
    obtain ⟨v₂, S₂, r₂, h2O, h2Z, h2N, h2k⟩ := expLayout_p1_run x true S₁ (by simp [hS₁])
    have r₃ := incr_run (M := expLayoutProg) (self := .sep) (next := .p2) (k := .O) (u := false)
      rfl v₂ S₂
    set S₃ := update S₂ .O (false :: S₂ .O) with hS₃
    have h3Z : S₃ .Z = x.reverse := by
      rw [hS₃, update_of_ne (by decide), h2Z, h1ne _ (by decide), List.append_nil]
    obtain ⟨v₄, S₄, r₄, h4O, h4k⟩ := expLayout_p2_run x.reverse v₂ S₃ h3Z
    have h4O' : S₄ .O = cells (input x) ++ (false :: x.reverse) := by
      rw [h4O, List.reverse_reverse, hS₃, update_self, h2O, h1ne _ (by decide), List.append_nil]
    have h4N : S₄ .N = cnt true n := by
      rw [h4k _ (by decide) (by decide), hS₃, update_of_ne (by decide), h2N, h1ne _ (by decide),
        List.append_nil, hn]
    have h4A : S₄ .A = [] := by
      rw [h4k _ (by decide) (by decide), hS₃, update_of_ne (by decide),
        h2k _ (by decide) (by decide) (by decide) (by decide), h1ne _ (by decide)]
    have h4B1 : S₄ .B1 = [] := by
      rw [h4k _ (by decide) (by decide), hS₃, update_of_ne (by decide),
        h2k _ (by decide) (by decide) (by decide) (by decide), h1ne _ (by decide)]
    have h4B2 : S₄ .B2 = [] := by
      rw [h4k _ (by decide) (by decide), hS₃, update_of_ne (by decide),
        h2k _ (by decide) (by decide) (by decide) (by decide), h1ne _ (by decide)]
    have r₅ := incr_run (M := expLayoutProg) (self := .expInit) (next := .expLoop) (k := .A)
      (u := true) rfl v₄ S₄
    set S₅ := update S₄ .A (true :: S₄ .A) with hS₅
    obtain ⟨v₆, S₆, r₆, h6A, h6O⟩ := expLayout_expLoop_run n 1 v₄ S₅
      (by simp [hS₅, h4N]) (by simp [hS₅, h4A]) (by simp [hS₅, h4B1]) (by simp [hS₅, h4B2])
    have r₇ := incr_run (M := expLayoutProg) (self := .expMark) (next := .expEmit) (k := .O)
      (u := false) rfl v₆ S₆
    set S₇ := update S₆ .O (false :: S₆ .O) with hS₇
    have r₈ := xfer_run (M := expLayoutProg) (self := .expEmit) (next := .done) (k := .A)
      (ps := [⟨.O, true⟩]) rfl (single_nodupKeys _) (by simp) true (2 ^ n) v₆ S₇
      (by simpa [hS₇] using h6A)
    refine ⟨_, _, (((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).trans r₇).trans
      r₈).le ?_, ?_⟩
    · have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simp only [List.length_cons, List.length_reverse, ← hn, Nat.pow_succ]
      omega
    · simp only [addU_single_self, hS₇, update_self, h6O, hS₅,
        update_of_ne (show ExpLayoutK.O ≠ ExpLayoutK.A by decide),
        h4O', expLayout, cell, ← hn, List.append_assoc, List.cons_append, List.nil_append]

/-! #### Four-stage pipeline over `Fin pipeKCard → Bool` -/

private inductive PipeK where
  | chk (k : Diag.Check.K)
  | lay (k : ExpLayoutK)
  | univ (k : Clocked.K)
  | rdOut
  deriving DecidableEq

private def pipeKEquiv : PipeK ≃ Diag.Check.K ⊕ ExpLayoutK ⊕ Clocked.K ⊕ Unit where
  toFun
    | .chk k => .inl k
    | .lay k => .inr (.inl k)
    | .univ k => .inr (.inr (.inl k))
    | .rdOut => .inr (.inr (.inr ()))
  invFun
    | .inl k => .chk k
    | .inr (.inl k) => .lay k
    | .inr (.inr (.inl k)) => .univ k
    | .inr (.inr (.inr ())) => .rdOut
  left_inv k := by cases k <;> rfl
  right_inv k := by rcases k with _ | _ | _ | _ <;> rfl

private instance PipeK.instFintype : Fintype PipeK := Fintype.ofEquiv _ pipeKEquiv.symm

private abbrev pipeKCard : ℕ := Fintype.card PipeK

private noncomputable def eK : PipeK ≃ Fin pipeKCard := Fintype.equivFin PipeK

private noncomputable def embChk :
    SEmb Diag.Check.Γ (fun _ : Fin pipeKCard ↦ Bool) where
  e k := eK (.chk k)
  inj _ _ h := PipeK.chk.inj (eK.injective h)
  ι _ := Equiv.refl Bool

private noncomputable def embLay :
    SEmb ExpLayoutΓ (fun _ : Fin pipeKCard ↦ Bool) where
  e k := eK (match k with | .X => .chk .O | k => .lay k)
  inj a b h := by
    have h' := eK.injective h
    cases a <;> cases b <;> simp at h' ⊢
  ι _ := Equiv.refl Bool

private noncomputable def embUniv :
    SEmb Clocked.Γ (fun _ : Fin pipeKCard ↦ Bool) where
  e k := eK (match k with | .X => .lay .O | k => .univ k)
  inj a b h := by
    have h' := eK.injective h
    cases a <;> cases b <;> simp at h' ⊢
  ι _ := Equiv.refl Bool

private noncomputable def embRd :
    SEmb Diag.Readout.Γ (fun _ : Fin pipeKCard ↦ Bool) where
  e k := eK (match k with | .X => .univ .O | .O => .rdOut)
  inj a b h := by
    have h' := eK.injective h
    cases a <;> cases b <;> simp at h' ⊢
  ι _ := Equiv.refl Bool

private inductive PipeLab where
  | chk (l : Diag.Check.Lab)
  | lay (l : ExpLayoutLab)
  | univ (l : Clocked.Lab)
  | rd (l : Diag.Readout.Lab)
  deriving DecidableEq

private instance PipeLab.instFinite : Finite PipeLab :=
  Finite.of_injective
    (fun l : PipeLab ↦
      match l with
      | .chk a => Sum.inl a
      | .lay a => Sum.inr (Sum.inl a)
      | .univ a => Sum.inr (Sum.inr (Sum.inl a))
      | .rd a => Sum.inr (Sum.inr (Sum.inr a)))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)

private noncomputable def pipeProg :
    PipeLab → TM2.Stmt (fun _ : Fin pipeKCard ↦ Bool) PipeLab Bool
  | .chk .done => .load (fun _ ↦ false) (.goto fun _ ↦ .lay .s0)
  | .chk l => mapS embChk .chk (Diag.Check.prog l)
  | .lay .done => .load (fun _ ↦ false) (.goto fun _ ↦ .univ .pc0)
  | .lay l => mapS embLay .lay (expLayoutProg l)
  | .univ .done => .load (fun _ ↦ false) (.goto fun _ ↦ .rd .r0)
  | .univ l => mapS embUniv .univ (Clocked.prog l)
  | .rd l => mapS embRd .rd (Diag.Readout.prog l)

private theorem embeds_chk : Embeds embChk .chk Diag.Check.prog pipeProg := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_lay : Embeds embLay .lay expLayoutProg pipeProg := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_univ : Embeds embUniv .univ Clocked.prog pipeProg := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_rd : Embeds embRd .rd Diag.Readout.prog pipeProg :=
  fun _ ↦ Or.inl rfl

private theorem encIn_diagArg_length_le (x : List Bool) :
    (encIn (diagArg (fun n ↦ 2 ^ n) x).1 (diagArg (fun n ↦ 2 ^ n) x).2.1
      (diagArg (fun n ↦ 2 ^ n) x).2.2).length ≤ 2 ^ x.length + 4 * x.length + 5 := by
  rw [encIn_diagArg]
  split_ifs
  · have hci : (cells (input x)).length ≤ 3 * x.length := by
      rw [cells, List.length_flatMap, input, List.map_map]
      have hsum : ∀ xs : List Bool,
          (xs.map (fun b ↦ (cell (bitSym b)).length)).sum ≤ 3 * xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons b xs ih =>
          have hb : (cell (bitSym b)).length ≤ 3 := by cases b <;> decide
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      simpa only [Function.comp_def] using hsum x
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, cell,
      List.length_replicate]
    omega
  · have hpow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    simp only [List.length_cons, List.length_nil]
    omega

private theorem pipe_run (x : List Bool) :
    ∃ v S',
      RunLe pipeProg (2250 * 2 ^ (2 * x.length) + 20)
        ⟨some (.chk .dupP), false, Cslib.Complexity.TM2ToMultiTape.loaded (eK (.chk .X)) x⟩
        ⟨none, v, S'⟩ ∧
      S' (eK .rdOut) = [diag (fun n ↦ 2 ^ n) x] := by
  set n := x.length with hn
  set S₀ : Fin pipeKCard → List Bool :=
    Cslib.Complexity.TM2ToMultiTape.loaded (eK (.chk .X)) x with hS₀
  have hS₀_ne : ∀ p : PipeK, p ≠ .chk .X → S₀ (eK p) = [] := fun p hp ↦ by
    simp [hS₀, Cslib.Complexity.TM2ToMultiTape.loaded, update_of_ne (eK.injective.ne hp)]
  -- Stage 1: Check
  have hA1 : Agree embChk (update (fun _ ↦ []) .X x) S₀ := by
    intro k
    change S₀ (eK (.chk k)) = (update (fun _ ↦ []) .X x k).map id
    rw [List.map_id]
    by_cases hk : k = .X
    · subst hk; simp [hS₀, Cslib.Complexity.TM2ToMultiTape.loaded]
    · simp [hS₀_ne (.chk k) (by simp [hk]), hk]
  obtain ⟨v₁, T₁, rChk, hT₁O⟩ := Diag.Check.run x
  obtain ⟨S₁, r₁, hA1', hF1⟩ := runLe_embed PipeLab.chk embeds_chk rChk hA1
  have h1_step : Run pipeProg 1 ⟨some (.chk .done), v₁, S₁⟩ ⟨some (.lay .s0), false, S₁⟩ :=
    Run.single rfl
  -- Stage 2: ExpLayout
  have hA2 : Agree embLay (update (fun _ ↦ []) .X (Diag.Check.answer x)) S₁ := by
    intro k
    change S₁ (embLay.e k) = (update (fun _ ↦ []) .X (Diag.Check.answer x) k).map id
    rw [List.map_id]
    by_cases hk : k = .X
    · subst hk
      have hO := hA1' .O
      simpa [embLay, embChk, hT₁O] using hO
    · have hek : embLay.e k = eK (.lay k) := by cases k <;> simp_all [embLay]
      have hnot : ∀ j : Diag.Check.K, embChk.e j ≠ eK (.lay k) := fun j h ↦ by
        have := eK.injective h; cases this
      rw [hek, hF1 _ hnot, hS₀_ne (.lay k) (by simp), update_of_ne hk]
  obtain ⟨v₂, T₂, rLay, hT₂O⟩ := expLayout_run (Diag.Check.answer x)
  obtain ⟨S₂, r₂, hA2', hF2⟩ := runLe_embed PipeLab.lay embeds_lay rLay hA2
  have h2_step : Run pipeProg 1 ⟨some (.lay .done), v₂, S₂⟩ ⟨some (.univ .pc0), false, S₂⟩ :=
    Run.single rfl
  -- Stage 3: Clocked universal simulator
  set a := diagArg (fun k ↦ 2 ^ k) x with ha
  have hT₂O' : T₂ .O = encIn a.1 a.2.1 a.2.2 := hT₂O.trans (expLayout_answer x)
  have hA3 : Agree embUniv (update (fun _ ↦ []) .X (encIn a.1 a.2.1 a.2.2)) S₂ := by
    intro k
    change S₂ (embUniv.e k) = (update (fun _ ↦ []) .X (encIn a.1 a.2.1 a.2.2) k).map id
    rw [List.map_id]
    by_cases hk : k = .X
    · subst hk
      have hO := hA2' .O
      simpa [embUniv, embLay, hT₂O'] using hO
    · have hek : embUniv.e k = eK (.univ k) := by cases k <;> simp_all [embUniv]
      have hnot2 : ∀ j : ExpLayoutK, embLay.e j ≠ eK (.univ k) := fun j h ↦ by
        have := eK.injective h; cases j <;> simp at this
      have hnot1 : ∀ j : Diag.Check.K, embChk.e j ≠ eK (.univ k) := fun j h ↦ by
        have := eK.injective h; cases this
      rw [hek, hF2 _ hnot2, hF1 _ hnot1, hS₀_ne (.univ k) (by simp), update_of_ne hk]
  obtain ⟨v₃, T₃, rUniv, hT₃O⟩ := Clocked.univ_run a.1 a.2.1 a.2.2
  obtain ⟨S₃, r₃, hA3', hF3⟩ := runLe_embed PipeLab.univ embeds_univ rUniv hA3
  have h3_step : Run pipeProg 1 ⟨some (.univ .done), v₃, S₃⟩ ⟨some (.rd .r0), false, S₃⟩ :=
    Run.single rfl
  -- Stage 4: Readout
  have hA4 : Agree embRd (update (fun _ ↦ []) .X (encOut (a.1.evalSteps a.2.1 a.2.2))) S₃ := by
    intro k
    change S₃ (embRd.e k) =
      (update (fun _ ↦ []) .X (encOut (a.1.evalSteps a.2.1 a.2.2)) k).map id
    rw [List.map_id]
    cases k with
    | X =>
      have hO := hA3' .O
      simpa [embRd, embUniv, hT₃O] using hO
    | O =>
      change S₃ (eK .rdOut) = _
      have hnot3 : ∀ j : Clocked.K, embUniv.e j ≠ eK .rdOut := fun j h ↦ by
        have := eK.injective h; cases j <;> simp at this
      have hnot2 : ∀ j : ExpLayoutK, embLay.e j ≠ eK .rdOut := fun j h ↦ by
        have := eK.injective h; cases j <;> simp at this
      have hnot1 : ∀ j : Diag.Check.K, embChk.e j ≠ eK .rdOut := fun j h ↦ by
        have := eK.injective h; cases this
      rw [hF3 _ hnot3, hF2 _ hnot2, hF1 _ hnot1, hS₀_ne .rdOut (by decide)]
      simp
  obtain ⟨v₄, T₄, rRd, hT₄O⟩ := Diag.Readout.run (encOut (a.1.evalSteps a.2.1 a.2.2))
  obtain ⟨S₄, r₄, hA4', _⟩ := runLe_embed PipeLab.rd embeds_rd rRd hA4
  have h4_halt : Run pipeProg 1 ⟨some (.rd .done), v₄, S₄⟩ ⟨none, v₄, S₄⟩ :=
    Run.single rfl
  have hrun := ((((((r₁.trans (h1_step.le le_rfl)).trans r₂).trans
    (h2_step.le le_rfl)).trans r₃).trans (h3_step.le le_rfl)).trans r₄).trans
    (h4_halt.le le_rfl)
  refine ⟨v₄, S₄, hrun.mono ?_, ?_⟩
  · have hpow : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsq : (2 ^ n) ^ 2 = 2 ^ (2 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hans : (Diag.Check.answer x).length ≤ n + 1 := by
      unfold Diag.Check.answer
      split_ifs <;> simp [hn]
    have h2ans : 2 ^ (Diag.Check.answer x).length ≤ 2 * 2 ^ n := by
      calc 2 ^ (Diag.Check.answer x).length ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) hans
        _ = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hu : (encIn a.1 a.2.1 a.2.2).length + 1 ≤ 11 * 2 ^ n := by
      have hlen := encIn_diagArg_length_le x
      rw [← ha, ← hn] at hlen
      omega
    have huniv : univTime a.1 a.2.1 a.2.2 ≤ 18 * (11 * 2 ^ n) ^ 2 :=
      (univTime_le a.1 a.2.1 a.2.2).trans (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left hu 2))
    have hchk : 33 * (n + 1) ^ 2 ≤ 33 * (2 ^ n) ^ 2 :=
      Nat.mul_le_mul_left 33 (Nat.pow_le_pow_left hpow 2)
    have hlin : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow two_ne_zero _
    nlinarith [hsq, hchk, huniv, h2ans, hans, hpow, hpow1, hlin]
  · have hO := hA4' .O
    have hval : diag (fun k ↦ 2 ^ k) x =
        decide (encOut (a.1.evalSteps a.2.1 a.2.2) ≠ encOut (some [bitSym true])) := by
      have hc := congrFun (diag_eq_comp (fun k ↦ 2 ^ k)) x
      simpa only [Function.comp_apply, diagAnswer_eq_decide_encOut, ha] using hc
    simpa [embRd, hT₄O, hval] using hO

private theorem diag_two_pow_mem_exp : diag (fun n ↦ 2 ^ n) ∈ EXP := by
  obtain ⟨N, C, tm, htm⟩ :=
    Cslib.Complexity.TM2ToMultiTape.exists_finMachine pipeProg (.chk .dupP) false
      (eK (.chk .X)) (eK .rdOut)
  have htime : Cslib.Turing.MultiTapeTM.TimeBoundedBy tm
      (fun n ↦ (4500 * C + 4) * 2 ^ (n ^ 2) + (20 * C + 4)) := by
    intro x
    obtain ⟨v, S', hrun, hO⟩ := pipe_run x
    refine (htm x _ _ hrun rfl).1.mono ?_
    dsimp only
    rw [hO, Cslib.Complexity.TM2ToMultiTape.ioCost_eq, List.length_singleton]
    have h1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
    have h2 : 2 ^ x.length ≤ 2 ^ (2 * x.length) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (2 * x.length) ≤ 2 * 2 ^ (x.length ^ 2) := by
      by_cases hn : 2 ≤ x.length
      · have hsq : 2 * x.length ≤ x.length ^ 2 := by nlinarith
        exact (Nat.pow_le_pow_right (by decide) hsq).trans (by omega)
      · have : x.length = 0 ∨ x.length = 1 := by omega
        rcases this with h0 | h0 <;> simp [h0]
    nlinarith
  refine ⟨2, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.2
    ⟨4500 * C + 4, 20 * C + 4, pipeKCard, Fin N, inferInstance, tm, ?_, htime,
      _, htime.spaceBoundedBy⟩⟩
  intro x
  obtain ⟨v, S', hrun, hO⟩ := pipe_run x
  have hcomp := (htm x _ _ hrun rfl).2
  dsimp only at hcomp
  rw [hO] at hcomp
  have hind : MultiTapeTM.indicator (langOf (diag (fun n ↦ 2 ^ n))) x =
      diag (fun n ↦ 2 ^ n) x := by
    by_cases h : diag (fun n ↦ 2 ^ n) x = true <;> simp [MultiTapeTM.indicator, langOf, h]
  rwa [hind]

end ExpPipeline

/-- **There is an EXP language outside P (time-hierarchy separation).** There is a decision
problem that belongs to the class EXP but not to the complexity class P.

Only this separation is stated; the containment of P in EXP is not part of the statement.

Source: J. Hartmanis and R. E. Stearns, "On the computational complexity of algorithms",
Transactions of the American Mathematical Society 117 (1965), 285-306; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009, Corollary 3.5. -/
public theorem p_ne_exp :
    ∃ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ EXP ∧ L ∉ MetaMathlibExt.ComplexityTheory.P :=
  ⟨diag (fun n ↦ 2 ^ n), diag_two_pow_mem_exp, diag_two_pow_not_mem_P⟩

end MetaMathlibExt.Complexity.KeyTheorems.PneqEXP
