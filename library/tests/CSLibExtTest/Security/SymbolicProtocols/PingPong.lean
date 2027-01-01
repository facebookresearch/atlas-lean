/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Security.SymbolicProtocols.PingPong
import Mathlib.Tactic.IntervalCases

/-!
# Ping-pong protocols: tests

* A protocol with two rules on one channel, answering `start` and `senc(x, k, z)`, is in C_pp.
* Two rules on one channel with the input term `x` break determinism.
* A rule whose output term has a name it does not generate is not a ping-pong rule.
* After the attacker sends `start`, the first rule outputs `senc(s, k, r)` for a fresh name `r`.
* The rule `!in(c, s).new r. out(c, senc(x, k, r))`, whose input binds no variable, never outputs:
  in particular it never outputs `senc(m, k, r)` for any message `m`.
-/

namespace CSLibExtTest.Security.SymbolicProtocols.PingPong

open Cslib.Security.SymbolicProtocols.PingPong

-- Constants: the start constant, a message `s`, a symmetric key `k` and a key pair.
private inductive K where
  | start
  | s
  | k
  | pk
  | sk
  deriving DecidableEq

-- Odd names are drawn by the attacker; `start` and the public key are public.
private def sig : Signature ℕ K where
  sortOf
    | .start => .msg
    | .s => .msg
    | .k => .symKey
    | .pk => .pubKey
    | .sk => .privKey
  isPublic c := c = .start ∨ c = .pk
  inv
    | .pk => .sk
    | .sk => .pk
    | c => c
  isAttackerName n := n % 2 = 1

-- `in(c, start).new 0. out(c, senc(s, k, 0))`.
private def rule₁ : Term ℕ K ℕ × List ℕ × Term ℕ K ℕ :=
  (.const .start, [0], .ctor .senc (.const .s) (.const .k) (.name 0))

-- `in(c, senc(x, k, z)).new 2. out(c, aenc(x, pk, 2))`, with `x = 0` and `z = 1`.
private def rule₂ : Term ℕ K ℕ × List ℕ × Term ℕ K ℕ :=
  (.ctor .senc (.var 0) (.const .k) (.var 1), [2], .ctor .aenc (.var 0) (.const .pk) (.name 2))

-- Both rules on the single channel.
private def groups : List (Unit × List (Term ℕ K ℕ × List ℕ × Term ℕ K ℕ)) :=
  [((), [rule₁, rule₂])]

example : groupsProc groups ∈ (pingPongProtocols sig).1 := by
  rw [mem_pingPongProtocols_fst_iff, isCpp_iff]
  refine ⟨0, groups, ?_, rfl⟩
  rw [isCppGroups_iff, rulesOf_eq]
  refine ⟨fun b hb => ?_, fun i j hi hj hij _ hu => ?_⟩
  · simp only [groups, rule₁, rule₂, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rw [Branch.isPingPong_iff]
    · exact ⟨.const _, by simp, .ctor _ _ _ (.const _), by simp, by simp, by simp [sig],
        by simp⟩
    · exact ⟨.ctor _ _ _ .var, by simp, .ctor _ _ _ .var, by simp,
        by simp [sig, Branch.varSort_eq], by simp [sig], by simp⟩
  · obtain ⟨θ, θ', h⟩ := (unifiable_iff _ _).1 hu
    simp only [groups, rule₁, rule₂, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.length_cons, List.length_nil] at hi hj h
    interval_cases i <;> interval_cases j <;> simp_all

-- Two rules on one channel with the input term `x`.
private def badGroups : List (Unit × List (Term ℕ K ℕ × List ℕ × Term ℕ K ℕ)) :=
  [((), [(.var 0, [], .var 0), (.var 0, [], .const .s)])]

example : ¬ IsCppGroups sig 0 badGroups := by
  rw [isCppGroups_iff, rulesOf_eq]
  rintro ⟨-, h⟩
  exact h 0 1 (by simp [badGroups]) (by simp [badGroups]) (by decide) (by simp [badGroups])
    ((unifiable_iff _ _).2 ⟨fun _ => .const .s, fun _ => .const .s, by simp [badGroups]⟩)

example : ¬ Branch.IsPingPong sig 0
    (⟨(), .const .start, [], .ctor .senc (.const .s) (.const .k) (.name 0)⟩ :
      Branch ℕ K ℕ Unit) := by
  rw [Branch.isPingPong_iff]
  rintro ⟨-, -, -, -, -, -, h⟩
  simpa using h 0 (by simp)

-- The process of the first rule alone.
private def P₁ : Proc ℕ K ℕ Unit :=
  (⟨(), rule₁.1, rule₁.2.1, rule₁.2.2⟩ : Branch ℕ K ℕ Unit).toProc

example : (pingPongProtocols sig).2 P₁ [.input () (.const K.start), .output () 0]
    [.ctor .senc (.const .s) (.const .k) (.name 2)] := by
  have hP : P₁ = .repl (.input () (.const .start)
      (.new 0 (.output () (.ctor .senc (.const .s) (.const .k) (.name 0)) .nil))) := by
    simp [P₁, Branch.toProc_eq, rule₁]
  rw [pingPongProtocols_snd_iff, isTrace_iff]
  refine ⟨Proc.nil ::ₘ P₁ ::ₘ 0, ?_⟩
  rw [hP]
  refine .silent (.repl _ 0 []) ?_
  refine .visible (.input () _ _ _ [] (.const K.start) (fun _ => .const K.start) ?_ ?_) ?_
  · simp [isRecipe_iff, sig]
  · exact (recipeMessage_iff _ _ _ _).2
      ⟨.const .start, by simp, by simp, by simp only [Term.bind_eqns]; exact .refl,
        by simp [isMessage_iff]⟩
  simp only [Proc.subst_eqns, Term.bind_eqns, Term.vars_eqns, List.not_mem_nil, ↓reduceIte]
  refine .silent (.new 0 2 _ _ [] (by simp [sig]) (by simp) (by simp)) ?_
  simp only [Proc.renameName_eqns, Term.renameName_eqns, ↓reduceIte]
  exact .visible (.output () _ _ _ [] (by simp [isMessage_iff])) (.refl _)

/-! ### A rule whose input binds no variable -/

-- The continuation `new 0. out(c, senc(x, k, 0))`, in which `x` is free.
private def nw : Proc ℕ K ℕ Unit :=
  .new 0 (.output () (.ctor .senc (.var 0) (.const .k) (.name 0)) .nil)

-- The input `in(c, s)` of the rule, followed by its continuation.
private def inp : Proc ℕ K ℕ Unit := .input () (.const .s) nw

-- The replicated rule `!in(c, s).new 0. out(c, senc(x, k, 0))`.
private def leaky : Proc ℕ K ℕ Unit := .repl inp

-- The output `out(c, senc(x, k, n))` after the generated name is renamed to `n`.
private def out (n : ℕ) : Proc ℕ K ℕ Unit :=
  .output () (.ctor .senc (.var 0) (.const .k) (.name n)) .nil

example : leaky =
    (⟨(), .const .s, [0], .ctor .senc (.var 0) (.const .k) (.name 0)⟩ : Branch ℕ K ℕ Unit).toProc :=
  by simp [Branch.toProc_eq, leaky, inp, nw]

-- The processes a run of `leaky` can reach.
private def Good (Q : Proc ℕ K ℕ Unit) : Prop :=
  Q = leaky ∨ Q = inp ∨ Q = nw ∨ ∃ n, Q = out n

-- A step from reachable processes with the empty frame reaches reachable processes and outputs
-- nothing: the input leaves `x` free in its continuation, so the output is not a message.
private theorem step_good {K₁ K₂ : Config ℕ K ℕ Unit} {a : Option (Action ℕ K Unit)}
    (h : Step sig K₁ a K₂) (hg : ∀ Q ∈ K₁.1, Good Q) (hφ : K₁.2 = []) :
    (∀ Q ∈ K₂.1, Good Q) ∧ K₂.2 = [] := by
  cases h with
  | nil Ps φ => exact absurd (hg .nil (by simp)) (by simp [Good, leaky, inp, nw, out])
  | par P Q Ps φ => exact absurd (hg (.par P Q) (by simp)) (by simp [Good, leaky, inp, nw, out])
  | repl P Ps φ =>
    have hP := hg (.repl P) (by simp)
    simp only [Good, leaky, inp, nw, out, Proc.repl.injEq, reduceCtorEq, or_false,
      exists_false] at hP
    subst hP
    refine ⟨fun Q hQ => ?_, hφ⟩
    simp only [Multiset.mem_cons] at hQ
    rcases hQ with rfl | rfl | hQ
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact hg Q (by simp [hQ])
  | new n n' P Ps φ _ _ _ =>
    have hP := hg (.new n P) (by simp)
    simp only [Good, leaky, inp, nw, out, Proc.new.injEq, reduceCtorEq, false_or, or_false,
      exists_false] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨fun Q hQ => ?_, hφ⟩
    simp only [Multiset.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact Or.inr (Or.inr (Or.inr ⟨n', by simp [out]⟩))
    · exact hg Q (by simp [hQ])
  | input c u P Ps φ R θ _ _ =>
    have hP := hg (.input c u P) (by simp)
    simp only [Good, leaky, inp, nw, out, Proc.input.injEq, reduceCtorEq, false_or, or_false,
      exists_false] at hP
    obtain ⟨-, rfl, rfl⟩ := hP
    refine ⟨fun Q hQ => ?_, hφ⟩
    simp only [Multiset.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact Or.inr (Or.inr (Or.inl (by simp [nw])))
    · exact hg Q (by simp [hQ])
  | output c u P Ps φ hmsg =>
    have hP := hg (.output c u P) (by simp)
    simp only [Good, leaky, inp, nw, out, reduceCtorEq, false_or] at hP
    obtain ⟨n, hn⟩ := hP
    rw [Proc.output.injEq] at hn
    obtain ⟨-, rfl, -⟩ := hn
    simp [isMessage_iff] at hmsg

-- Runs from reachable processes with the empty frame keep the empty frame.
private theorem run_good {K₁ K₂ : Config ℕ K ℕ Unit} {tr : List (Action ℕ K Unit)}
    (h : Run sig K₁ tr K₂) (hg : ∀ Q ∈ K₁.1, Good Q) (hφ : K₁.2 = []) : K₂.2 = [] := by
  induction h with
  | refl K => exact hφ
  | silent hs _ ih => exact ih (step_good hs hg hφ).1 (step_good hs hg hφ).2
  | visible hs _ ih => exact ih (step_good hs hg hφ).1 (step_good hs hg hφ).2

example (m : Term ℕ K ℕ) (r : ℕ) (tr : List (Action ℕ K Unit)) :
    ¬ (pingPongProtocols sig).2 leaky tr [.ctor .senc m (.const .k) (.name r)] := by
  rw [pingPongProtocols_snd_iff, isTrace_iff]
  rintro ⟨Ps, h⟩
  simpa using run_good h (by simp [Good]) rfl

end CSLibExtTest.Security.SymbolicProtocols.PingPong
