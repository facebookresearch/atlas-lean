/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.SSP.StatePackages

/-!
# Reduction, hybrid and state-simulation lemmas for packages

`linkGame R M` is the sequential composition $R \circ M$ of a package with a closed package, and
`linkAdversary A R` is the linked adversary $A \circ R$.

`reduction_hybrid_stateSimulation` states the three lemmas of state-separating proofs: moving a
package $R$ from the games into the adversary keeps the advantage, advantages satisfy the triangle
inequality, and two games are perfectly indistinguishable when some relation between their states
holds initially, in that their initial laws have a coupling supported on related states, and every
call preserves it under a coupling with equal answers.

## References

* C. Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*, Advances in Cryptology –
  ASIACRYPT 2018, 2018, Lemmas 6, 14 and 15, numbered as in the full version, Cryptology ePrint
  Archive, Paper 2018/306 (not read; unverified).
* P. G. Haselwarter et al., *SSProve: A Foundational Framework for Modular Cryptographic Proofs in
  Coq*, ACM Transactions on Programming Languages and Systems 45(3), 2023, Theorem 2.4 and
  Section 4.2, numbered as in Cryptology ePrint Archive, Paper 2021/397 (not read; unverified).
-/

namespace Cslib.Crypto.StatePackages

open Cslib.Crypto.Framework (advantage_self advantage_triangle)
open Cslib.Crypto.Framework.LazySampling (bind_congr_support)
open Cslib.Crypto.Framework.SSP (RunSig)

universe u v w

@[expose] public section

/-- **Sequential composition of a package with a game.** For a package `R` with exports `E` and
imports `I` and a game `M` with exports `I`, the game $R \circ M$ with exports `E` is the
sequential composition of `R` with the package of `M`: the calls of `R` are answered by `M`, and
the state is a pair of a state of `R` and a state of `M`. It has no imports because `M` has none. -/
noncomputable def linkGame {S T : Type u} {E I : Interface.{u}} (R : Package S E I)
    (M : Game T I) : Game (S × T) E :=
  ⟨M.imports, statePackages.sequential R M.package, M.closed⟩

/-- **Linked adversary.** For an adversary `A` that calls the interface `E` and a package `R` with
exports `E` and imports `I`, the linked adversary $A \circ R$ calls the interface `I`. It is the
sequential composition of `A` with `R`, where `A` is the package with a single state that exports
one oracle, without argument, returning the output bit of `A`. As a program it draws an initial
state of that composition and calls this oracle once: `A` runs with its calls answered by the code
of `R`, whose state is drawn from the initial law of `R` and kept between the calls. -/
noncomputable def linkAdversary {S : Type u} {E I : Interface.{u}} (A : Adversary E)
    (R : Package S E I) : Adversary I :=
  let P : Package (PUnit × S) RunSig I := statePackages.sequential
    ⟨PMF.pure PUnit.unit, fun _ s => A.map fun b => (ULift.up b, s)⟩ R
  .liftBind (.inr ⟨PUnit × S, P.initial⟩) fun s => (P.body PUnit.unit s).map fun z => z.1.down

end

-- Mapping the result of a program maps the result of its run.
private theorem runProgram_map {I : Interface.{u}} {α β R : Type*}
    (O : (q : I.A) → R → PMF (I.B q × R)) (f : α → β) :
    ∀ (c : Program I α) (r : R),
      runProgram O (c.map f) r = (runProgram O c r).map (Prod.map f id)
  | .pure _, _ => by simp only [PFunctor.FreeM.map, runProgram, PMF.pure_map, Prod.map, id]
  | .liftBind (.inl q) k, r => by
    simp only [PFunctor.FreeM.map, runProgram, PMF.map_bind, runProgram_map O f]
  | .liftBind (.inr d) k, r => by
    simp only [PFunctor.FreeM.map, runProgram, PMF.map_bind, runProgram_map O f]

-- A map of the oracle states that commutes with every call commutes with every run.
private theorem runProgram_mapState {I : Interface.{u}} {α R R' : Type*}
    {O : (q : I.A) → R → PMF (I.B q × R)} {O' : (q : I.A) → R' → PMF (I.B q × R')} (f : R → R')
    (h : ∀ q r, O' q (f r) = (O q r).map (Prod.map id f)) :
    ∀ (c : Program I α) (r : R),
      runProgram O' c (f r) = (runProgram O c r).map (Prod.map id f)
  | .pure _, _ => by simp only [runProgram, PMF.pure_map, Prod.map, id]
  | .liftBind (.inl q) k, r => by
    simp only [runProgram, h, PMF.map_bind, PMF.bind_map, Function.comp_def, Prod.map, id,
      runProgram_mapState f h]
  | .liftBind (.inr d) k, r => by
    simp only [runProgram, PMF.map_bind, runProgram_mapState f h]

-- The oracle of a game is one call of its package, run with any handler for its empty imports.
private theorem gameOracle_eq {S : Type u} {E : Interface.{u}} (G : Game S E)
    (O : (q : G.imports.A) → PUnit.{u + 1} → PMF (G.imports.B q × PUnit.{u + 1})) (q : E.A)
    (s : S) :
    gameOracle G q s = (runOracle G.package O q (s, PUnit.unit)).map fun z => (z.1, z.2.1) := by
  have h := runProgram_mapState (O := fun q (_ : Unit) => (G.closed.false q).elim) (O' := O)
    (fun _ => PUnit.unit) (fun q => (G.closed.false q).elim) (G.package.body q s) ()
  rw [gameOracle, runOracle, h, PMF.map_comp, PMF.map_comp]
  rfl

-- The oracle of `R ∘ M` runs the code of `R` against the oracle of `M`.
private theorem gameOracle_linkGame {S T : Type u} {E I : Interface.{u}} (R : Package S E I)
    (M : Game T I) (q : E.A) (st : S × T) :
    gameOracle (linkGame R M) q st = runOracle R (gameOracle M) q st := by
  let O : (q : M.imports.A) → PUnit.{u + 1} → PMF (M.imports.B q × PUnit.{u + 1}) :=
    fun q _ => (M.closed.false q).elim
  have h (q : I.A) (r : T × PUnit.{u + 1}) :
      gameOracle M q r.1 = (runOracle M.package O q r).map (Prod.map id Prod.fst) :=
    gameOracle_eq M O q r.1
  rw [gameOracle_eq (linkGame R M) O q st]
  change (runOracle (statePackages.sequential R M.package) O q ((st.1, st.2), PUnit.unit)).map _ = _
  rw [statePackages.sequential_call, runOracle, runOracle,
    runProgram_mapState Prod.fst h (R.body q st.1) (st.2, PUnit.unit)]
  simp only [PMF.map_comp]
  rfl

-- The output of `A ∘ R` against `M` is the output of `A` run against the calls of `R` to `M`.
private theorem outputDistribution_linkAdversary {S T : Type u} {E I : Interface.{u}}
    (A : Adversary E) (R : Package S E I) (M : Game T I) :
    outputDistribution M (linkAdversary A R) = outputDistribution (linkGame R M) A := by
  have hO : gameOracle (linkGame R M) = runOracle R (gameOracle M) :=
    funext fun q => funext fun st => gameOracle_linkGame R M q st
  let A' : Package PUnit.{u + 1} RunSig E :=
    ⟨PMF.pure PUnit.unit, fun _ s => A.map fun b => (ULift.up b, s)⟩
  have hrun (s : S) (t : T) :
      (runProgram (gameOracle M) ((statePackages.sequential A' R).body PUnit.unit (PUnit.unit, s))
        t).map (fun z => z.1.1.down) =
      (runProgram (runOracle R (gameOracle M)) A (s, t)).map Prod.fst := by
    have h := congrArg (PMF.map fun z => z.1.down) (statePackages.sequential_call A' R
      (gameOracle M) PUnit.unit PUnit.unit s t)
    simp only [runOracle, A', runProgram_map, PMF.map_comp] at h
    exact h
  have hi : (linkGame R M).package.initial =
      R.initial.bind fun s => M.package.initial.map fun t => (s, t) :=
    statePackages.sequential_initial R M.package
  simp only [outputDistribution, linkAdversary, runProgram, hO]
  rw [hi, statePackages.sequential_initial]
  simp only [PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def,
    runProgram_map, PMF.map_comp, Prod.map]
  rw [PMF.bind_comm]
  congr 1
  funext s
  congr 1
  funext t
  exact hrun s t

-- Two handlers whose calls preserve `ψ` under couplings with equal answers give every program the
-- same output law from `ψ`-related states.
private theorem map_fst_runProgram_eq {I : Interface.{u}} {α : Type v} {S₀ S₁ : Type w}
    {O₀ : (q : I.A) → S₀ → PMF (I.B q × S₀)} {O₁ : (q : I.A) → S₁ → PMF (I.B q × S₁)}
    {ψ : S₀ → S₁ → Prop}
    (h : ∀ q s₀ s₁, ψ s₀ s₁ → ∃ π : PMF ((I.B q × S₀) × (I.B q × S₁)),
      π.map Prod.fst = O₀ q s₀ ∧ π.map Prod.snd = O₁ q s₁ ∧
        ∀ z ∈ π.support, z.1.1 = z.2.1 ∧ ψ z.1.2 z.2.2) :
    ∀ (c : Program I α) (s₀ : S₀) (s₁ : S₁), ψ s₀ s₁ →
      (runProgram O₀ c s₀).map Prod.fst = (runProgram O₁ c s₁).map Prod.fst
  | .pure _, _, _, _ => by simp only [runProgram, PMF.pure_map]
  | .liftBind (.inl q) k, s₀, s₁, hs => by
    obtain ⟨π, h₀, h₁, hπ⟩ := h q s₀ s₁ hs
    simp only [runProgram, PMF.map_bind, ← h₀, ← h₁, PMF.bind_map]
    refine bind_congr_support π fun z hz => ?_
    obtain ⟨heq, hψ⟩ := hπ z hz
    simp only [Function.comp_apply, heq]
    exact map_fst_runProgram_eq h (k z.2.1) z.1.2 z.2.2 hψ
  | .liftBind (.inr d) k, s₀, s₁, hs => by
    simp only [runProgram, PMF.map_bind]
    exact congrArg _ (funext fun a => map_fst_runProgram_eq h (k a) s₀ s₁ hs)

/-- **Reduction, hybrid and state-simulation lemmas for packages.** A closed package is a game. The
imports `I` of a package list the oracles that it may call, and it need not call them all, so a
package `R` with imports `I` and a game `M` with exports `I` express the condition
$\mathrm{in}(R) \subseteq \mathrm{out}(M)$.

(i) *Reduction:* for a package `R` with exports `E` and imports `I`, games `M₀` and `M₁` with
exports `I`, and an adversary `A` that calls `E`, the advantage of `A` in distinguishing
$R \circ M_0$ from $R \circ M_1$ equals the advantage of the linked adversary $A \circ R$ in
distinguishing `M₀` from `M₁`.

(ii) *Hybrid:* for games `M₀`, `M₁` and `M₂` with the same exports and every adversary, the
advantage between `M₀` and `M₂` is at most the sum of the advantages between `M₀` and `M₁` and
between `M₁` and `M₂`.

(iii) *State simulation:* let `ψ` be a relation between the states of `M₀` and the states of `M₁`,
two games with the same exports. Suppose that `ψ` holds on the initial states, in that the two
initial laws have a coupling whose pairs of positive probability are all `ψ`-related, and that for
every query `q`, an oracle with its argument, and all `ψ`-related states `s₀` and `s₁`, the laws of
the answer and next state of `M₀` from `s₀` and of `M₁` from `s₁` have a coupling whose pairs of
positive probability all have equal answers and `ψ`-related next states. Then every adversary has
advantage $0$ in distinguishing `M₀` from `M₁`.

A coupling of two probability mass functions is a probability mass function on pairs with these
two marginals. For fixed initial states the condition on the initial laws says that `ψ` relates
them. For random ones it holds if `ψ` relates every initial state of `M₀` of positive probability to
every initial state of `M₁` of positive probability.

Sources: C. Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*, Advances in
Cryptology – ASIACRYPT 2018, 2018, Lemma 15 for (i) and Lemma 14 for (ii), numbered as in the full
version, Cryptology ePrint Archive, Paper 2018/306 (not read; unverified); P. G. Haselwarter et
al., *SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq*, ACM Transactions
on Programming Languages and Systems 45(3), 2023, Theorem 2.4 for (iii), numbered as in Cryptology
ePrint Archive, Paper 2021/397 (not read; unverified). -/
public theorem reduction_hybrid_stateSimulation {E : Interface.{u}} :
    (∀ {S T₀ T₁ : Type u} {I : Interface.{u}} (R : Package S E I) (M₀ : Game T₀ I)
      (M₁ : Game T₁ I) (A : Adversary E),
      distinguishingAdvantage A (linkGame R M₀) (linkGame R M₁) =
        distinguishingAdvantage (linkAdversary A R) M₀ M₁) ∧
    (∀ {S₀ S₁ S₂ : Type u} (M₀ : Game S₀ E) (M₁ : Game S₁ E) (M₂ : Game S₂ E) (A : Adversary E),
      distinguishingAdvantage A M₀ M₂ ≤
        distinguishingAdvantage A M₀ M₁ + distinguishingAdvantage A M₁ M₂) ∧
    (∀ {S₀ S₁ : Type u} (M₀ : Game S₀ E) (M₁ : Game S₁ E) (ψ : S₀ → S₁ → Prop),
      (∃ π : PMF (S₀ × S₁), π.map Prod.fst = M₀.package.initial ∧
        π.map Prod.snd = M₁.package.initial ∧ ∀ z ∈ π.support, ψ z.1 z.2) →
      (∀ (q : E.A) (s₀ : S₀) (s₁ : S₁), ψ s₀ s₁ →
        ∃ π : PMF ((E.B q × S₀) × (E.B q × S₁)), π.map Prod.fst = gameOracle M₀ q s₀ ∧
          π.map Prod.snd = gameOracle M₁ q s₁ ∧
            ∀ z ∈ π.support, z.1.1 = z.2.1 ∧ ψ z.1.2 z.2.2) →
      ∀ A : Adversary E, distinguishingAdvantage A M₀ M₁ = 0) := by
  refine ⟨fun R M₀ M₁ A => ?_, fun M₀ M₁ M₂ A => advantage_triangle _ _ _,
    fun M₀ M₁ ψ ⟨π, h₀, h₁, hπ⟩ h A => ?_⟩
  · simp only [distinguishingAdvantage, outputDistribution_linkAdversary]
  · have heq : outputDistribution M₀ A = outputDistribution M₁ A := by
      simp only [outputDistribution, ← h₀, ← h₁, PMF.bind_map]
      exact bind_congr_support π fun z hz => map_fst_runProgram_eq h A z.1 z.2 (hπ z hz)
    rw [distinguishingAdvantage, heq, advantage_self]

end Cslib.Crypto.StatePackages
