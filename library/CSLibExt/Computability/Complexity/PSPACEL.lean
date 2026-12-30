/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PSPACEL.Internal.OneTape
import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Machine
import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Correctness
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
import Mathlib.Tactic.Linarith

/-!
# There is a PSPACE language outside L (space-hierarchy separation)

This module proves `MetaMathlibExt.Complexity.KeyTheorems.PSPACEL.l_ne_pspace`: there exists a
decision problem in `PSPACE` that does not lie in `LogSpace`.

The proof carries out a direct diagonalization against logarithmic-space multi-tape Turing
machines:

1. `CSLibExt.Computability.Complexity.PSPACEL.Internal.OneTape` reduces any `DSPACE s` language
   to a single-work-tape machine with state set `Fin (2 ^ b)` (`0 < b`, start state `0`) in space
   `O(s(n))`.
2. `CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Machine` and
   `CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Correctness` construct a fixed
   6-work-tape universal simulator `univTM` that runs in linear space `8 * n + 14` (hence in
   `DSPACE (· ^ 1) ⊆ PSPACE`), halts on every input with output `[true]` or `[false]`, and on any
   sufficiently padded encoding of a 1-work-tape `Fin (2 ^ b)` machine simulates it faithfully up
   to `2 ^ n - 1` steps within work-tape window `[-n, n]` and flips its Boolean decision.
3. For any supposed `LogSpace` decider of the diagonal language, its 1-work-tape equivalent uses
   space `O(log n)` and, by `exists_exponential_time_bound`, halts in time `O(n * 2 ^ (O(log n)))`.
   Padding its encoding to length `2 ^ m` for large `m` makes both the space bound `< 2 ^ m` and
   the time bound `< 2 ^ (2 ^ m)`, giving a contradiction.

The single-work-tape reduction, the fenced and clocked universal simulator, and the padding
argument are derived here.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (Theorem 3.2, p. 66;
  Definition 4.1, Theorem 4.3 (Chapter 4 introduction, p. 76) and Claim 4.4, pp. 76-77;
  Definition 4.5, p. 78)][arora2007complexity].
* [R. E. Stearns, J. Hartmanis, and P. M. Lewis II, *Hierarchies of memory limited
  computations* (1965)][stearns1965hierarchies] (not read; unverified).
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (Cambridge University
  Press, 2009)][arora2009complexity] (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.PSPACEL

open _root_.Turing Cslib.Turing.MultiTapeTM Cslib.Complexity.Classes
open Cslib.Complexity.PSPACEL.Internal.OneTape
open Cslib.Complexity.PSPACEL.Internal.UniversalSim

private lemma log_two_pow_add_one_le (m : ℕ) (hm : 1 ≤ m) : Nat.log 2 (2 ^ m + 1) ≤ m := by
  have hlt : 2 ^ m + 1 < 2 ^ (m + 1) := by
    have hpos : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rw [pow_succ']; omega
  have := Nat.log_lt_of_lt_pow (by omega : 2 ^ m + 1 ≠ 0) hlt
  omega

private noncomputable def diagProblem : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => (univTM_outputs_bool x).choose

private lemma univTM_computes_diag (x : List Bool) : univTM.Computes x [diagProblem x] :=
  (univTM_outputs_bool x).choose_spec

private lemma univTM_decides_diag : Decides univTM (langOf diagProblem) := by
  intro x
  have hc := univTM_computes_diag x
  cases hx : diagProblem x with
  | true =>
    have hmem : x ∈ langOf diagProblem := hx
    simpa [MultiTapeTM.indicator, hmem, hx] using hc
  | false =>
    have hnmem : x ∉ langOf diagProblem := by simp [langOf, hx]
    simpa [MultiTapeTM.indicator, hnmem, hx] using hc

private lemma diagProblem_mem_PSPACE : diagProblem ∈ PSPACE := by
  change langOf diagProblem ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE
  rw [Cslib.Turing.MultiTapeTM.Classes.PSPACE, Set.mem_iUnion]
  refine ⟨1, ?_⟩
  rw [mem_DSPACE_iff]
  obtain ⟨a, c, hexp⟩ := exists_exponential_time_bound univTM
  refine ⟨8, 14, 6, UState, inferInstance, univTM, univTM_decides_diag, ?_,
    ⟨fun n => (n + 2) * a * 2 ^ (c * (8 * n + 14)), ?_⟩⟩
  · simpa [pow_one] using univTM_spaceBoundedBy
  · intro x
    obtain ⟨u, hh, _⟩ := univTM_computes_diag x
    exact hexp x (8 * x.length + 14) (univTM_spaceBoundedBy x) ⟨u, hh⟩

private lemma diagProblem_not_mem_LogSpace : diagProblem ∉ LogSpace := by
  rintro ⟨c, hL⟩
  obtain ⟨c₁, c₂, b, hb, tm, hq0, hd, hs, _⟩ := exists_one_tape_of_mem_DSPACE hL
  obtain ⟨a, e, hexp⟩ := exists_exponential_time_bound tm
  set A := c₁ * c
  set B := c₁ * c + c₂
  set K := e * A + 1
  set M := a + e * B + 1
  set L0 := (encodeMachine b tm).length
  set m := max 5 (K + M + L0 + A + B + 2)
  have hm5 : 5 ≤ m := le_max_left _ _
  have hm_ge : K + M + L0 + A + B + 2 ≤ m := le_max_right _ _
  have hsq : m ^ 2 < 2 ^ m := by
    have hgen : ∀ d : ℕ, (5 + d) ^ 2 < 2 ^ (5 + d) := by
      intro d; induction d with
      | zero => decide
      | succ d ih =>
        have h2 : (5 + (d + 1)) ^ 2 ≤ 2 * (5 + d) ^ 2 := by
          have : 2 * (5 + d) ^ 2 = (5 + (d + 1)) ^ 2 + (d ^ 2 + 8 * d + 14) := by ring
          omega
        have h3 : 2 ^ (5 + (d + 1)) = 2 * 2 ^ (5 + d) := by
          rw [show 5 + (d + 1) = (5 + d) + 1 by omega, pow_succ']
        omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm5
    rw [hd]; exact hgen d
  set N := 2 ^ m
  have hL0_le : L0 ≤ N := by nlinarith
  set pad := List.replicate (N - L0) false
  set x := encodeMachine b tm ++ pad
  have hxlen : x.length = N := by
    simp only [x, pad, L0, List.length_append, List.length_replicate]; omega
  set S := c₁ * (c * Nat.log 2 (x.length + 1) + c) + c₂
  have hlog : Nat.log 2 (x.length + 1) ≤ m := by
    rw [hxlen]; exact log_two_pow_add_one_le m (by omega)
  have hS_le : S ≤ A * m + B := by
    have : c₁ * (c * Nat.log 2 (x.length + 1) + c) + c₂ =
        A * Nat.log 2 (x.length + 1) + B := by simp only [A, B]; ring
    rw [show S = A * Nat.log 2 (x.length + 1) + B from this]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left A hlog) B
  have hS_lt_N : S < N := by nlinarith
  set T := (x.length + 2) * a * 2 ^ (e * S)
  have hT_lt : T < 2 ^ x.length := by
    have hTeq : T = (N + 2) * a * 2 ^ (e * S) := by simp only [T, hxlen]
    rw [hTeq, hxlen]
    have h1 : N + 2 ≤ 2 ^ (m + 1) := by
      have : 2 ≤ N := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [N, pow_succ']; omega
    have h2 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have h3 : 2 ^ (e * S) ≤ 2 ^ (e * (A * m + B)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e hS_le)
    have hprod : (N + 2) * a * 2 ^ (e * S) ≤ 2 ^ (K * m + M) := by
      calc (N + 2) * a * 2 ^ (e * S)
          ≤ 2 ^ (m + 1) * 2 ^ a * 2 ^ (e * (A * m + B)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = 2 ^ ((m + 1) + a + e * (A * m + B)) := by rw [← pow_add, ← pow_add]
        _ = 2 ^ (K * m + M) := by congr 1; simp only [K, M]; ring
    have hexp_lt : K * m + M < N := by nlinarith
    exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by decide) hexp_lt)
  set ans := diagProblem x
  have htm_comp : tm.Computes x [ans] := by
    have hdx := hd x
    cases hans : diagProblem x with
    | true =>
      have hmem : x ∈ langOf diagProblem := hans
      simpa [ans, hans, MultiTapeTM.indicator, hmem] using hdx
    | false =>
      have hnmem : x ∉ langOf diagProblem := by simp [langOf, hans]
      simpa [ans, hans, MultiTapeTM.indicator, hnmem] using hdx
  have ⟨u, hu_halt, _⟩ := htm_comp
  have hT_runs : tm.RunsInTime x T := hexp x S (hs x) ⟨u, hu_halt⟩
  have hT_halt : (tm.runFrom (tm.initCfg x) T).Halted := runsInTime_iff_halted.mp hT_runs
  have hT_out : (tm.runFrom (tm.initCfg x) T).output = [ans] :=
    (computes_iff_output_of_runsInTime hT_runs).mp htm_comp
  have hspace : ∀ t ≤ T, (-(x.length : ℤ)) ≤ (tm.runFrom (tm.initCfg x) t).workTapePos 0 ∧
      (tm.runFrom (tm.initCfg x) t).workTapePos 0 ≤ x.length := by
    intro t _
    have hna : ((tm.runFrom (tm.initCfg x) t).workTapePos 0).natAbs < S :=
      natAbs_workTapePos_lt_spaceUsed (hs x) t 0
    have hlt : ((tm.runFrom (tm.initCfg x) t).workTapePos 0).natAbs < x.length := by omega
    omega
  have hflip : univTM.Computes x [!ans] :=
    univTM_simulates hb tm hq0 pad ans T hT_lt hT_halt hT_out hspace
  have hsame : univTM.Computes x [ans] := univTM_computes_diag x
  have hcontra : [!ans] = [ans] := computes_unique hflip hsame
  have hbool : (!ans) = ans := (List.cons.inj hcontra).1
  cases ans <;> simp at hbool

/-- **There is a PSPACE language outside L (space-hierarchy separation).** There is a decision
problem that belongs to PSPACE but not to the class $\mathsf{L}$ of decision problems decidable
in deterministic logarithmic space.

Source: R. W.
Stearns, J. Hartmanis, and P. M. Lewis II, "Hierarchies of memory limited computations"
(1965); S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009. -/
public theorem l_ne_pspace :
    ∃ L : MetaMathlibExt.ComplexityTheory.DecisionProblem, L ∈ PSPACE ∧ L ∉ LogSpace :=
  ⟨diagProblem, diagProblem_mem_PSPACE, diagProblem_not_mem_LogSpace⟩

end MetaMathlibExt.Complexity.KeyTheorems.PSPACEL
