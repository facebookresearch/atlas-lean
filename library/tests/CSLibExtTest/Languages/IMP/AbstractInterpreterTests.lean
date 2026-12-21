/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.ParityDomain

/-!
# Tests for the abstract interpreter and the parity domain

The program `x0 := 2; while x0 ≤ 10 do x0 := x0 + 2` (`P` below, with loop `W`) is analyzed in
the parity domain from the initial abstract configuration that is `⊤` at `P` and `⊥` elsewhere.
An explicit abstract configuration `inv`, which is `⊤` at `P` and says that `x0` is even at the
other commands of the program, is not increased by the abstract transformer, so it bounds the
analysis. From it:

* every configuration that a run of `P` reaches at the loop head has `x0` even (acceptance and
  non-vacuity of the soundness theorem);
* the analysis is `⊥` at a command no run reaches (strictness).

The other tests check one abstract evaluation, show that an exclusive-or transfer for truncated
subtraction would be unsound while `paritySub` is not, and apply the Galois connections and the
soundness theorems to the parity domain. The analysis is never computed: every fact about it
comes from the theorems of the generic interpreter.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.IMP.Abstract.AbstractInterpreterTests

/-- The loop guard `x0 ≤ 10`. -/
private abbrev guard : BExp := .le (.var 0) (.const 10)

/-- The loop body `x0 := x0 + 2`. -/
private abbrev bodyA : Cmd := .assign 0 (.add (.var 0) (.const 2))

/-- The loop `while x0 ≤ 10 do x0 := x0 + 2`. -/
private abbrev W : Cmd := .while guard bodyA

/-- The program `x0 := 2; while x0 ≤ 10 do x0 := x0 + 2`. -/
private abbrev P : Cmd := .seq (.assign 0 (.const 2)) W

/-- The conditional that the loop unfolds into. -/
private abbrev I : Cmd := .ite guard (.seq bodyA W) .skip

/-- The abstract store in which `x0` is even and every other variable is unconstrained. -/
private abbrev evenAt0 : AbsState (Set Bool) := Function.update ⊤ 0 {false}

/-- The initial abstract configuration: `⊤` at `P` and `⊥` elsewhere. -/
private def init0 (c : Cmd) : AbsState (Set Bool) := if c = P then ⊤ else ⊥

/-- The invariant: `⊤` at `P`, `x0` even at the other commands of the program, and `⊥`
elsewhere. -/
private def inv (c : Cmd) : AbsState (Set Bool) :=
  if c = P then ⊤
  else if c = .seq .skip W ∨ c = W ∨ c = I ∨ c = .seq bodyA W ∨ c = .skip then evenAt0
  else ⊥

/-- The invariant is `⊥` outside the commands of the program. -/
private theorem inv_ne_bot {c : Cmd} (h : inv c ≠ ⊥) :
    c = P ∨ c = .seq .skip W ∨ c = W ∨ c = I ∨ c = .seq bodyA W ∨ c = .skip := by
  unfold inv at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

/-- The invariant at `P`. -/
private theorem inv_P : inv P = ⊤ := by simp [inv]

/-- The invariant at `skip; W`. -/
private theorem inv_seqSkipW : inv (.seq .skip W) = evenAt0 := by simp [inv]

/-- The invariant at the loop head. -/
private theorem inv_W : inv W = evenAt0 := by simp [inv]

/-- The invariant at the unfolded conditional. -/
private theorem inv_I : inv I = evenAt0 := by simp [inv]

/-- The invariant at `x0 := x0 + 2; W`. -/
private theorem inv_seqA : inv (.seq bodyA W) = evenAt0 := by simp [inv]

/-- The invariant at `skip`. -/
private theorem inv_skip : inv .skip = evenAt0 := by simp [inv]

/-- Updating any abstract store at `x0` with an even parity value gives a store below
`evenAt0`. -/
private theorem update_le_evenAt0 (s : AbsState (Set Bool)) {v : Set Bool} (hv : v ⊆ {false}) :
    Function.update s 0 v ≤ evenAt0 := by
  intro y
  by_cases hy : y = 0
  · subst hy
    simpa [evenAt0] using hv
  · change Function.update s 0 v y ≤ Function.update (⊤ : AbsState (Set Bool)) 0 {false} y
    rw [Function.update_of_ne hy, Function.update_of_ne hy]
    exact le_top

/-- The invariant is a pre-fixed point of the abstract transformer for `init0`. -/
private theorem transfer_inv_le : parity.transfer init0 inv ≤ inv := by
  intro c
  apply sup_le
  · unfold init0
    split_ifs with h
    · subst h
      rw [inv_P]
    · exact bot_le
  · apply sSup_le
    rintro s' ⟨c₀, hne, h⟩
    rcases inv_ne_bot hne with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [inv_P] at h
      cases h with
      | seqStep h' =>
        cases h' with
        | assign =>
          rw [inv_seqSkipW]
          apply update_le_evenAt0
          intro b hb
          simp [ValueDomain.aeval, parity] at hb
          simp [hb]
    · rw [inv_seqSkipW] at h
      cases h with
      | seqSkip => rw [inv_W]
      | seqStep h' => cases h'
    · rw [inv_W] at h
      cases h with
      | whileStep => rw [inv_I]
    · rw [inv_I] at h
      cases h with
      | iteThen => rw [inv_seqA]
      | iteElse => rw [inv_skip]
    · rw [inv_seqA] at h
      cases h with
      | seqStep h' =>
        cases h' with
        | assign =>
          rw [inv_seqSkipW]
          apply update_le_evenAt0
          intro b hb
          simp [ValueDomain.aeval, parity, evenAt0] at hb
          simp [hb]
    · rw [inv_skip] at h
      cases h

/-- Abstract evaluation: in a store where `x0` is even, `x0 + 1` is odd. -/
theorem aeval_add_one_of_even :
    parity.aeval (.add (.var 0) (.const 1)) (Function.update ⊤ 0 {false}) = {true} := by
  ext b
  simp [ValueDomain.aeval, parity]

/-- Negative control: an exclusive-or transfer for truncated subtraction would be unsound,
since `2 - 3 = 0` is even while the exclusive or of the parities of `2` and `3` is odd. -/
theorem bodd_two_sub_three_not_mem_xor :
    Nat.bodd (2 - 3) ∉ Set.image2 (· ^^ ·) {Nat.bodd 2} {Nat.bodd 3} := by
  simp

/-- The parity of `2 - 3` lies in the abstract subtraction of the parities of `2` and `3`. -/
theorem bodd_two_sub_three_mem_paritySub :
    Nat.bodd (2 - 3) ∈ paritySub {Nat.bodd 2} {Nat.bodd 3} :=
  bodd_sub_mem_paritySub (Set.mem_singleton _) (Set.mem_singleton _)

/-- Acceptance and non-vacuity: in every configuration that a run of
`x0 := 2; while x0 ≤ 10 do x0 := x0 + 2` reaches at the loop head, `x0` is even. -/
private theorem parity_even_at_loop_head {σ₀ σ : State} (h : Steps (P, σ₀) (W, σ)) :
    Nat.bodd (σ 0) = false := by
  have hreach : (W, σ) ∈ reachableConfigs {p : Config | p.1 = P} := ⟨(P, σ₀), rfl, h⟩
  have hinit : {p : Config | p.1 = P} ⊆ parity.gammaConfig init0 := by
    rintro ⟨c, τ⟩ hc
    simp only [Set.mem_ofPred_eq] at hc
    subst hc
    change τ ∈ parity.gammaState (init0 P)
    rw [ValueDomain.mem_gammaState]
    intro x
    simp [init0, parity]
  have h1 := parity.reachableConfigs_subset_gammaConfig init0 _ hinit hreach
  have h2 : parity.analysis init0 ≤ inv := parity.analysis_le_of_transfer_le transfer_inv_le
  have h3 : (W, σ) ∈ parity.gammaConfig inv := parity.gc_config.monotone_u h2 h1
  have h4 := (parity.mem_gammaState).mp ((parity.mem_gammaConfig).mp h3) 0
  rw [inv_W] at h4
  simpa [evenAt0, parity] using h4

/-- Strictness: the analysis is `⊥` at `x0 := 1; W`, a command that no run of the program
reaches. -/
private theorem analysis_eq_bot_of_unreached :
    parity.analysis init0 (.seq (.assign 0 (.const 1)) W) = ⊥ := by
  have h := parity.analysis_le_of_transfer_le transfer_inv_le (.seq (.assign 0 (.const 1)) W)
  simpa [inv] using h

/-- The Galois connection for stores, at the parity domain. -/
example : GaloisConnection parity.alphaState parity.gammaState := parity.gc_state

/-- The Galois connection for configurations, at the parity domain. -/
example : GaloisConnection parity.alphaConfig parity.gammaConfig := parity.gc_config

/-- Soundness at the parity domain and `init0`. -/
example (initial : Set Config) (hinit : initial ⊆ parity.gammaConfig init0) :
    parity.alphaConfig (collecting initial) ≤ parity.analysis init0 :=
  parity.alphaConfig_collecting_le init0 initial hinit

/-- The reachable-configuration corollary at the parity domain and `init0`. -/
example (initial : Set Config) (hinit : initial ⊆ parity.gammaConfig init0) :
    reachableConfigs initial ⊆ parity.gammaConfig (parity.analysis init0) :=
  parity.reachableConfigs_subset_gammaConfig init0 initial hinit

end Cslib.IMP.Abstract.AbstractInterpreterTests
