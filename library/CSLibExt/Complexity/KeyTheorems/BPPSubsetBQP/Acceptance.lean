/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.GateList

/-!
# Acceptance probability of the simulated verifier

For a polynomial-time verifier whose encoding includes its accepting output symbol, the generated
quantum circuit accepts with probability exactly the fraction of accepting random strings of the
specified polynomial length.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Simulation Nand Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Turing Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Hardness
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E : Enc V.tm) (p : Polynomial ℕ)

/-- On the actual input state, the generated circuit accepts with probability exactly the fraction
of random strings accepted by the verifier. -/
theorem actual_count (he : EncAccept V E) (x : List Bool) :
    acceptProb (applyCircuit _ (gates V E p x) (bqpInitState x ((ancillas V E p).eval x.length))) =
      ({r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true}.ncard : ℝ) /
          2 ^ (p.eval x.length) := by
  classical
  let n := x.length
  let m := p.eval n
  let a := (ancillas V E p).eval n
  let N := n + a
  let t := (Tpoly V p).eval n
  let d := raw n m
  let l := tape V E n m t
  let q := lastAddr V E n m t
  have ha : a = d + l.length := anc_eq V E p n
  have hfit : d + l.length ≤ N := by unfold N; omega
  have hd : raw x.length m ≤ x.length + a := by change d ≤ N; omega
  obtain ⟨hpos, hq⟩ := last_bounds V E p n he
  change 0 < q at hpos
  change q < N at hq
  obtain ⟨_, _, h⟩ := emit_correct d N l (tape_valid V E n m t) hfit
  have hsim (f : Fin m → Fin 2) := h (seed x a f) fun j hj _ => seed_high x a f _ hj
  choose u hu huw using hsim
  have keeps (f : Fin m → Fin 2) (i : Fin m) :
      readBit (n + 1 + i.val) (u f) = finTwoEquiv (f i) := by
    have hi : n + 1 + i.val < d := by change n + 1 + i.val < n + 1 + m; omega
    rw [huw, eval_keeps _ _ _ _ (Or.inl hi)]
    exact seed_coin x a hd f i
  have inj : Function.Injective u := by
    intro f g e
    funext i
    apply finTwoEquiv.injective
    exact ((keeps f i).symm.trans (congrArg (readBit (n + 1 + i.val)) e)).trans (keeps g i)
  apply prepare_then_count x a (n + 1) m (by omega) (by omega) hd
    (emit d l ++ readout q) (fun f => readoutIndex N q (u f)) ((readout_inj hpos).comp inj)
  · intro f
    rw [applyCircuit_append]
    exact (congrArg (applyCircuit N (readout q)) (hu f)).trans (readout_ket hpos hq (u f))
  · intro f
    let r := List.ofFn (fun i => finTwoEquiv (f i))
    have hl : r.length = m := List.length_ofFn
    have ht : V.time.eval (raw n r.length) ≤ t := by
      rw [hl]; unfold t m; rw [time_eq]; exact Nat.le_succ _
    have hv := tape_readout V E x r (fun i => readBit i (seed x a f)) (seed_gap x a f)
      (seed_input x a f) (seed_list x a hd f) t ht he
    rw [hl] at hv
    have hb : readBit 0 (readoutIndex N q (u f)) = R (x, r) :=
      (readout_correct hpos hq (u f)).trans ((huw f q).trans hv)
    exact (decide_eq_true_iff.symm).trans (congrArg (· = true) hb).to_iff

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
