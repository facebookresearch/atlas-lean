/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Crypto.Framework.SSP.ReductionHybridSimulation

/-! Regression tests for the reduction, hybrid and state-simulation lemmas for packages. -/

namespace Cslib.Crypto.StatePackages

open Cslib.Crypto.Framework (OracleSig advantage winProb_pure)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

/-! ### Reduction: a linked adversary with advantage 1 -/

private abbrev Bit := OracleSig Unit Bool

-- Answers `b`, then `!b`, then `b`, and so on.
private noncomputable def alternate (b : Bool) : Game Bool Bit :=
  ⟨OracleSig Empty Empty, ⟨PMF.pure b, fun _ s => .pure (s, !s)⟩, ⟨Empty.elim⟩⟩

-- Calls twice, returns the second answer flipped as often as it has been called, and counts.
private noncomputable def second : Package ℕ Bit Bit where
  initial := PMF.pure 1
  body _ n := .liftBind (.inl ()) fun _ => .liftBind (.inl ()) fun (y : Bool) =>
    .pure (y ^^ n.bodd, n + 1)

-- Outputs the second answer.
private def secondAnswer : Adversary Bit :=
  .liftBind (.inl ()) fun _ => .liftBind (.inl ()) fun (y : Bool) => .pure y

private theorem gameOracle_second (b : Bool) (st : ℕ × Bool) :
    gameOracle (linkGame second (alternate b)) () st =
      PMF.pure (!st.2 ^^ st.1.bodd, (st.1 + 1, st.2)) := by
  have h := congrArg (PMF.map fun z => (z.1, z.2.1)) (statePackages.sequential_call second
    (alternate b).package (fun q (_ : Unit) => Empty.elim q) () st.1 st.2 ())
  simp only [second, alternate, runOracle, runProgram, PMF.pure_bind, PMF.pure_map, Bool.not_not,
    PMF.map_comp] at h
  simp only [gameOracle, linkGame]
  exact (congrArg (fun O => (runProgram O _ ()).map Prod.fst)
    (funext fun q => Empty.elim q)).trans h

-- The second call of `second` sees its counter at 2 and the third and fourth answers of the game.
private theorem output_second (b : Bool) :
    outputDistribution (linkGame second (alternate b)) secondAnswer = PMF.pure !b := by
  have hi : (linkGame second (alternate b)).package.initial = PMF.pure (1, b) := by
    refine (statePackages.sequential_initial second (alternate b).package).trans ?_
    simp only [second, alternate, PMF.pure_bind, PMF.pure_map]
  simp only [outputDistribution, secondAnswer, runProgram, hi, PMF.pure_bind, gameOracle_second,
    PMF.pure_map]
  cases b <;> rfl

example : distinguishingAdvantage (linkAdversary secondAnswer second) (alternate true)
    (alternate false) = 1 := by
  rw [← reduction_hybrid_stateSimulation.1, distinguishingAdvantage, output_second, output_second,
    advantage, winProb_pure, winProb_pure]
  norm_num

/-! ### State simulation -/

variable {S₀ S₁ : Type} {E : Interface.{0}}

-- `ψ` may relate all initial states of positive probability instead of a coupling of the laws.
example (M₀ : Game S₀ E) (M₁ : Game S₁ E) (ψ : S₀ → S₁ → Prop)
    (hinit : ∀ s₀ ∈ M₀.package.initial.support, ∀ s₁ ∈ M₁.package.initial.support, ψ s₀ s₁)
    (h : ∀ q s₀ s₁, ψ s₀ s₁ → ∃ π : PMF ((E.B q × S₀) × (E.B q × S₁)),
      π.map Prod.fst = gameOracle M₀ q s₀ ∧ π.map Prod.snd = gameOracle M₁ q s₁ ∧
        ∀ z ∈ π.support, z.1.1 = z.2.1 ∧ ψ z.1.2 z.2.2) (A : Adversary E) :
    distinguishingAdvantage A M₀ M₁ = 0 := by
  refine reduction_hybrid_stateSimulation.2.2 M₀ M₁ ψ
    ⟨M₀.package.initial.bind fun s => M₁.package.initial.map (Prod.mk s), ?_, ?_, ?_⟩ h A
  · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg _ (funext fun s => PMF.map_const _ s)).trans (PMF.bind_pure _)
  · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg _ (funext fun s => PMF.map_id _)).trans (PMF.bind_const _ _)
  · intro z hz
    obtain ⟨s₀, h₀, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨s₁, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hinit s₀ h₀ s₁ h₁

-- Answers with a fresh fair bit and counts its calls.
private noncomputable def coin : Game ℕ Bit :=
  ⟨OracleSig Empty Empty, ⟨PMF.pure 0, fun _ n =>
    .liftBind (.inr ⟨Bool, uniformOfFintype Bool⟩) fun (b : Bool) => .pure (b, n + 1)⟩,
    ⟨Empty.elim⟩⟩

-- Masks a fresh fair bit with a key drawn at the start, and counts its calls in steps of two.
private noncomputable def masked : Game (Bool × ℕ) Bit :=
  ⟨OracleSig Empty Empty, ⟨(uniformOfFintype Bool).map fun k => (k, 0), fun _ s =>
    .liftBind (.inr ⟨Bool, uniformOfFintype Bool⟩) fun (b : Bool) =>
      .pure (b ^^ s.1, s.1, s.2 + 2)⟩,
    ⟨Empty.elim⟩⟩

-- Coupling the bit `b` of `coin` with the bit `b ^^ k` of `masked` gives equal answers, whatever
-- the key `k` is, and keeps the second counter at twice the first.
example (A : Adversary Bit) : distinguishingAdvantage A coin masked = 0 := by
  refine reduction_hybrid_stateSimulation.2.2 coin masked (fun n s => s.2 = 2 * n)
    ⟨(uniformOfFintype Bool).map fun k => (0, k, 0), ?_, ?_, ?_⟩ ?_ A
  · simp only [coin, PMF.map_comp, Function.comp_def]
    exact PMF.map_const _ _
  · simp only [masked, PMF.map_comp, Function.comp_def]
  · intro z hz
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rfl
  · rintro ⟨⟩ n ⟨k, m⟩ hm
    refine ⟨(uniformOfFintype Bool).map fun b => ((b, n + 1), (b, k, m + 2)), ?_, ?_, ?_⟩
    · simp only [coin, gameOracle, runProgram, PMF.map_comp, PMF.map_bind, PMF.pure_map,
        Function.comp_def]
      exact (PMF.bind_pure_comp _ _).symm
    · let e : Bool ≃ Bool := ⟨(· ^^ k), (· ^^ k), fun b => by simp, fun b => by simp⟩
      rw [← uniformOfFintype_map_equiv e]
      simp only [masked, gameOracle, runProgram, PMF.map_comp, PMF.map_bind, PMF.pure_map,
        Function.comp_def]
      exact (PMF.bind_pure_comp _ _).symm
    · intro z hz
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact ⟨rfl, by simp only at hm ⊢; omega⟩

end Cslib.Crypto.StatePackages
