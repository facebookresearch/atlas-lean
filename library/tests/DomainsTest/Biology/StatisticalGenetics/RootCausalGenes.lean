/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.RootCausalGenes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import CSLibExt.MachineLearning.GraphicalModels.MarkovBlanket
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Tests for root causal genes in structural causal models

The model `X₀ = E₀`, `X₁ = X₀ xor E₁` on `Bool`, with fair coins as the laws of the error terms.

* `E₀` is a root cause of `X₁`, `E₁` is not a root cause of `X₀`, and `E₁` and `X₀` are
  independent.
* The event `E₁ = true`, `X₀ = false` has positive probability, and conditioning `X₁ = true` on it
  is conditioning it on `X₁ = true` and `X₀ = false`.

The model `X₀ = E₀`, `X₁ = X₀ && E₁`, whose equation for `X₁` forgets `E₁` when `X₀ = false`:

* The event `E₁ = true`, `X₀ = false` has positive probability, the event `X₁ = false`,
  `X₀ = false` holds at a unit with `E₁ = false` too, and conditioning `X₁ = false` on the first
  event is conditioning it on the second.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.RootCausalGenes

open Domains.Biology.StatisticalGenetics.RootCausalGenes Cslib.MachineLearning.GraphicalModels
open Convexity

-- The fair coin on `Bool`.
@[nolint docBlame]
noncomputable def fair : StdSimplex ℝ Bool :=
  StdSimplex.duple (s := 1 / 2) (t := 1 / 2) true false (by norm_num) (by norm_num) (by norm_num)

-- The parents: `X₀ → X₁`.
@[nolint docBlame]
def xorPa : (k : Fin 2) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}
  | ⟨_ + 2, h⟩ => absurd h (by omega)

-- The structural equations `X₀ = E₀` and `X₁ = X₀ xor E₁`.
@[nolint docBlame]
def xorMech : (k : Fin 2) → (xorPa k → Bool) → Bool → Bool
  | ⟨0, _⟩ => fun _ e => e
  | ⟨1, _⟩ => fun z e => xor (z ⟨0, by simp [xorPa]⟩) e
  | ⟨_ + 2, h⟩ => absurd h (by omega)

-- The model.
@[nolint docBlame]
noncomputable def xorSCM : SCM Bool Bool 2 where
  pa := xorPa
  noise _ := fair
  mech := xorMech

/-- In the model with $X_0 = E_0$ and $X_1 = X_0 \oplus E_1$ on $\{0, 1\}$, the error term $E_0$ is
a root cause of $X_1$, the error term $E_1$ is not a root cause of $X_0$, and $E_1$ and $X_0$ are
independent. -/
theorem xor_rootCauses :
    IsRootCause xorSCM 0 1 ∧ ¬IsRootCause xorSCM 1 0 ∧
      ∀ b y, prob xorSCM (fun u => u 1 = b ∧ xorSCM.solve u 0 = y) =
        prob xorSCM (fun u => u 1 = b) * prob xorSCM (fun u => xorSCM.solve u 0 = y) := by
  have h10 : ¬IsRootCause xorSCM 1 0 := fun h => absurd (BayesNet.IsDescendant.le _ h) (by decide)
  refine ⟨Relation.ReflTransGen.single ⟨by decide, by simp [SCM.toBayesNet, xorSCM, xorPa]⟩, h10,
    ?_⟩
  by_contra h
  exact h10 (isRootCause_of_dependent xorSCM 1 0 (Or.inl h))

/-- In the same model, the event $E_1 = 1$, $X_0 = 0$ has positive probability, and conditioning
$X_1 = 1$ on it is conditioning on $X_1 = 1$, $X_0 = 0$. -/
theorem xor_condProb :
    0 < prob xorSCM
        (fun u => u 1 = true ∧ xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) ∧
    condProb xorSCM (fun u => xorSCM.solve u 1 = true)
        (fun u => u 1 = true ∧ xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) =
      condProb xorSCM (fun u => xorSCM.solve u 1 = true)
        (fun u => xorSCM.solve u 1 = xorSCM.mech 1 (fun _ => false) true ∧
          xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) := by
  have hu : xorSCM.solve ![false, true] = ![false, true] := by
    rw [SCM.solve_eq_iff]
    intro k
    fin_cases k <;> rfl
  have hA : (![false, true] : Fin 2 → Bool) 1 = true ∧
      xorSCM.paVal 1 (xorSCM.solve ![false, true]) = fun _ => false := by
    refine ⟨rfl, ?_⟩
    funext q
    obtain ⟨q, hq⟩ := q
    have hq0 : q = ⟨0, by omega⟩ := by simpa [xorSCM, xorPa] using hq
    subst hq0
    simp only [SCM.paVal, hu]
    rfl
  have hpos : 0 < prob xorSCM
      (fun u => u 1 = true ∧ xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) := by
    unfold prob exOn ex
    refine Finset.sum_pos' (fun u _ => mul_nonneg (Finset.prod_nonneg fun k _ =>
      (xorSCM.noise k).weights_nonneg _) (by dsimp only; split_ifs <;> norm_num))
      ⟨![false, true], Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [hA, and_self, ↓reduceIte]
    simp [xorSCM, fair]
  exact ⟨hpos, (condProb_errorTerm_eq xorSCM 1 1 true true (fun _ => false) hpos).2⟩

-- The structural equations `X₀ = E₀` and `X₁ = X₀ && E₁`.
@[nolint docBlame]
def andMech : (k : Fin 2) → (xorPa k → Bool) → Bool → Bool
  | ⟨0, _⟩ => fun _ e => e
  | ⟨1, _⟩ => fun z e => z ⟨0, by simp [xorPa]⟩ && e
  | ⟨_ + 2, h⟩ => absurd h (by omega)

-- The model.
@[nolint docBlame]
noncomputable def andSCM : SCM Bool Bool 2 where
  pa := xorPa
  noise _ := fair
  mech := andMech

/-- In the model with $X_0 = E_0$ and $X_1 = X_0 \wedge E_1$ on $\{0, 1\}$, with fair coins as the
laws of the error terms, the event $E_1 = 1$, $X_0 = 0$ has positive probability, the event
$X_1 = 0$, $X_0 = 0$ holds at a unit with $E_1 = 0$ too, and conditioning $X_1 = 0$ on the first
event is conditioning it on the second. -/
theorem and_condProb :
    0 < prob andSCM
        (fun u => u 1 = true ∧ andSCM.paVal 1 (andSCM.solve u) = fun _ => false) ∧
    (∃ u : Fin 2 → Bool, u 1 = false ∧
      andSCM.solve u 1 = andSCM.mech 1 (fun _ => false) true ∧
        andSCM.paVal 1 (andSCM.solve u) = fun _ => false) ∧
    condProb andSCM (fun u => andSCM.solve u 1 = false)
        (fun u => u 1 = true ∧ andSCM.paVal 1 (andSCM.solve u) = fun _ => false) =
      condProb andSCM (fun u => andSCM.solve u 1 = false)
        (fun u => andSCM.solve u 1 = andSCM.mech 1 (fun _ => false) true ∧
          andSCM.paVal 1 (andSCM.solve u) = fun _ => false) := by
  have hsolve : ∀ u : Fin 2 → Bool, andSCM.solve u = ![u 0, u 0 && u 1] := by
    intro u
    rw [SCM.solve_eq_iff]
    intro k
    fin_cases k <;> rfl
  have hpa : ∀ u : Fin 2 → Bool, u 0 = false →
      andSCM.paVal 1 (andSCM.solve u) = fun _ => false := by
    intro u hu
    funext q
    obtain ⟨q, hq⟩ := q
    have hq0 : q = ⟨0, by omega⟩ := by simpa [andSCM, xorPa] using hq
    subst hq0
    simp only [SCM.paVal, hsolve, hu]
    rfl
  have hA : (![false, true] : Fin 2 → Bool) 1 = true ∧
      andSCM.paVal 1 (andSCM.solve ![false, true]) = fun _ => false := ⟨rfl, hpa _ rfl⟩
  have hpos : 0 < prob andSCM
      (fun u => u 1 = true ∧ andSCM.paVal 1 (andSCM.solve u) = fun _ => false) := by
    unfold prob exOn ex
    refine Finset.sum_pos' (fun u _ => mul_nonneg (Finset.prod_nonneg fun k _ =>
      (andSCM.noise k).weights_nonneg _) (by dsimp only; split_ifs <;> norm_num))
      ⟨![false, true], Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [hA, and_self, ↓reduceIte]
    simp [andSCM, fair]
  refine ⟨hpos, ⟨![false, false], rfl, ?_, hpa _ rfl⟩,
    (condProb_errorTerm_eq andSCM 1 1 false true (fun _ => false) hpos).2⟩
  rw [hsolve]
  rfl

end DomainsTest.Biology.StatisticalGenetics.RootCausalGenes
