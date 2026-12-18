/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Finite-state channels

A channel step produces a joint law of the output symbol and the next hidden state. The block law
composes these steps in order, carrying the state forward; it does not assume that successive
outputs are independent. The fixed initial state is also available to the encoder and decoder.

We define average-error coding capacity and finite-block mutual-information rates separately.
An input process for information stability is represented by a consistent family of finite prefix
laws, not by unrelated input distributions for each block length.

## References

* H. Boche, R. F. Schaefer and H. V. Poor, *Shannon meets Turing: non-computability and
  non-approximability of the finite state channel capacity*, arXiv:2008.13270v2, §3.
* D. Elkouss and D. Pérez-García, *Memory effects can make the transmission capability of a
  communication channel uncomputable*, arXiv:1601.06101v3, Supplementary Note 2.
-/

namespace InformationTheory

open Filter
open scoped BigOperators ENNReal Topology

/-- A channel with hidden state, given by its initial state and the joint output/next-state kernel.
The block law works without finiteness instances; the information quantities below use finite
input and output alphabets. -/
public structure FiniteStateChannel (α β σ : Type*) where
  /-- The specified initial state. -/
  initial : σ
  /-- The law of the output and the next state given an input and the current state. -/
  step : α → σ → PMF (β × σ)

namespace FiniteStateChannel

variable {α β σ : Type*} (C : FiniteStateChannel α β σ)

/-- For each input `x` and state `s`, the mass of `(y, t)` under `C.step x s` equals
`P(Y = y | x, s) * P(S' = t | x, s)`, the product of its output and next-state marginals. -/
@[expose] public def IsProductForm : Prop :=
  ∀ x s y t, C.step x s (y, t) = ((C.step x s).map Prod.fst) y * ((C.step x s).map Prod.snd) t

/-- Joint law of the output word and final state for input `x` and starting state `s`.
At length zero it is a point mass at the empty word paired with `s`. At length `n + 1`,
sample the block law for the first `n` inputs, then sample `C.step` at the last input and
that block's final state, append the new output, and keep the new state. -/
@[expose] public noncomputable def blockFrom (C : FiniteStateChannel α β σ) :
    {n : ℕ} → σ → (Fin n → α) → PMF ((Fin n → β) × σ)
  | 0, s, _ => PMF.pure (Fin.elim0, s)
  | n + 1, s, x =>
    (blockFrom C s (Fin.init x)).bind fun prev =>
      (C.step (x (Fin.last n)) prev.2).map fun z => (Fin.snoc prev.1 z.1, z.2)

@[simp] public theorem blockFrom_zero (s : σ) (x : Fin 0 → α) :
    C.blockFrom s x = PMF.pure (Fin.elim0, s) := rfl

/-- The next kernel extends the output word and replaces its final state. -/
public theorem blockFrom_succ {n : ℕ} (s : σ) (x : Fin (n + 1) → α) :
    C.blockFrom s x =
      (C.blockFrom s (Fin.init x)).bind fun prev =>
        (C.step (x (Fin.last n)) prev.2).map fun z => (Fin.snoc prev.1 z.1, z.2) := rfl

open scoped Classical in
private theorem extend_apply {n : ℕ} (q : PMF (β × σ)) (ys : Fin n → β)
    (y : Fin (n + 1) → β) (t : σ) :
    (q.map fun z => (Fin.snoc ys z.1, z.2)) (y, t) =
      if ys = Fin.init y then q (y (Fin.last n), t) else 0 := by
  classical
  have h (z : β × σ) :
      (y, t) = (Fin.snoc ys z.1, z.2) ↔ ys = Fin.init y ∧ z = (y (Fin.last n), t) := by
    constructor
    · intro e
      rw [Prod.mk.injEq] at e
      refine ⟨?_, Prod.ext ?_ e.2.symm⟩
      · simpa using (congrArg (fun w : Fin (n + 1) → β => Fin.init w) e.1).symm
      · simpa using (congrFun e.1 (Fin.last n)).symm
    · rintro ⟨rfl, rfl⟩
      rw [Fin.snoc_init_self]
  rw [PMF.map_apply]
  simp_rw [h]
  by_cases hp : ys = Fin.init y <;> simp [hp]

/-- The block transition probability sums over all intermediate states, for the prescribed output
prefix and last output symbol. -/
public theorem blockFrom_succ_apply [Finite β] [Fintype σ] {n : ℕ}
    (s t : σ) (x : Fin (n + 1) → α) (y : Fin (n + 1) → β) :
    C.blockFrom s x (y, t) = ∑ u, C.blockFrom s (Fin.init x) (Fin.init y, u) *
      C.step (x (Fin.last n)) u (y (Fin.last n), t) := by
  classical
  let : Fintype β := Fintype.ofFinite β
  rw [C.blockFrom_succ, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [extend_apply, mul_ite, mul_zero]
  simp

/-- Output-word marginal of the block law. -/
@[expose] public noncomputable def outputFrom {n : ℕ} (s : σ) (x : Fin n → α) :
    PMF (Fin n → β) := (C.blockFrom s x).map Prod.fst

/-- The output probability sums the joint block law over all final states. -/
public theorem outputFrom_apply [Finite β] [Fintype σ] (s : σ) {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) :
    C.outputFrom s x y = ∑ t, C.blockFrom s x (y, t) := by
  classical
  let : Fintype β := Fintype.ofFinite β
  rw [outputFrom, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- Final-state marginal of the block law. -/
@[expose] public noncomputable def stateFrom {n : ℕ} (s : σ) (x : Fin n → α) : PMF σ :=
  (C.blockFrom s x).map Prod.snd

/-- Indecomposability: initial-state effects on each final-state probability vanish uniformly
in the input word and the pair of initial states. -/
@[expose] public def Indecomposable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → α) (s t u : σ),
    |(C.stateFrom s x u).toReal - (C.stateFrom t x u).toReal| ≤ ε

/-- A code of block length `n` with `k + 1` messages. Both maps may use the known initial state. -/
public structure Code (α β σ : Type*) (n k : ℕ) where
  /-- A codeword for the given message and initial state. -/
  encode : Fin (k + 1) → σ → Fin n → α
  /-- The decoded message for an output word and initial state. -/
  decode : (Fin n → β) → σ → Fin (k + 1)

variable {n k : ℕ}

/-- The average probability of a decoding error under a uniform message. -/
@[expose] public noncomputable def averageErrorFrom (s : σ) (code : Code α β σ n k) : ℝ := by
  classical
  exact (∑ m : Fin (k + 1),
    (((C.outputFrom s (code.encode m s)).map fun y => decide (code.decode y s ≠ m)) true).toReal) /
      ((k + 1 : ℕ) : ℝ)

/-- The rate `log₂(k + 1) / n` in bits per use for `k + 1` messages at block length `n`.
It is zero at `n = 0` by totalized division. -/
@[expose] public noncomputable def rate (n k : ℕ) : ℝ :=
  Real.logb 2 ((k + 1 : ℕ) : ℝ) / (n : ℝ)

/-- A rate `R > 0` is achievable from state `s` if, for every tolerance `τ > 0`, there is a
family with a code of block length `n` for each `n`. At every sufficiently large `n` the rate
is strictly above `R - τ`, and the uniform-message average error from `s` tends to zero as
`n → ∞`. -/
@[expose] public def AchievableFrom (s : σ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ τ : ℝ, 0 < τ →
    ∃ (m : ℕ → ℕ) (code : ∀ n, Code α β σ n (m n)),
      (∀ᶠ n in atTop, 0 < n ∧ R - τ < rate n (m n)) ∧
        Tendsto (fun n => C.averageErrorFrom s (code n)) atTop (𝓝 0)

/-- The supremum in `ℝ≥0∞` of the positive rates achievable from `C.initial`, in bits per use.
It is zero if there are no such rates. -/
@[expose] public noncomputable def capacity : ℝ≥0∞ :=
  ⨆ R : ℝ, ⨆ (_ : C.AchievableFrom C.initial R), ENNReal.ofReal R

/-- A consistent family of finite prefix laws of an input process. -/
public structure PrefixProcess (α : Type*) where
  /-- Distribution of the first `n` inputs. -/
  law : (n : ℕ) → PMF (Fin n → α)
  /-- Forgetting the last coordinate gives the shorter prefix law. -/
  consistent : ∀ n, (law (n + 1)).map (Fin.init (α := fun _ => α)) = law n

/-- Joint distribution of a random input word and the resulting output word. -/
@[expose] public noncomputable def jointFrom (s : σ) (input : PMF (Fin n → α)) :
    PMF ((Fin n → α) × (Fin n → β)) :=
  input.bind fun x => (C.outputFrom s x).map (Prod.mk x)

/-- The joint law assigns each pair its input mass times its conditional output mass. -/
public theorem jointFrom_apply (s : σ) (input : PMF (Fin n → α))
    (x : Fin n → α) (y : Fin n → β) :
    C.jointFrom s input (x, y) = input x * C.outputFrom s x y := by
  classical
  rw [jointFrom, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply]
    simp
  · intro x' hx
    have h : ((C.outputFrom s x').map (Prod.mk x')) (x, y) = 0 := by
      rw [PMF.map_apply]
      simp [Ne.symm hx]
    rw [h, mul_zero]

/-- Both probabilities in the information-density ratio are nonzero on the joint support. -/
public theorem density_probabilities_ne_zero (s : σ) (input : PMF (Fin n → α))
    (x : Fin n → α) (y : Fin n → β) (h : C.jointFrom s input (x, y) ≠ 0) :
    C.outputFrom s x y ≠ 0 ∧ (((C.jointFrom s input).map Prod.snd) y) ≠ 0 := by
  constructor
  · intro hy
    exact h (by rw [C.jointFrom_apply, hy, mul_zero])
  · intro hy
    have hle : C.jointFrom s input (x, y) ≤ ((C.jointFrom s input).map Prod.snd) y :=
      le_map_apply (C.jointFrom s input) Prod.snd (x, y)
    rw [hy] at hle
    exact h (le_antisymm hle bot_le)

/-- Block mutual information in bits, for a given input law and initial state. -/
@[expose] public noncomputable def blockMutualInformationFrom [Fintype α] [Fintype β]
    (s : σ) (input : PMF (Fin n → α)) : ℝ :=
  finiteMutualInformation (C.jointFrom s input)

/-- For starting state `s` and block length `n`, the supremum in `ℝ≥0∞` of `I(X; Y) / n`,
in bits per use, over all input-word laws and their induced joint laws. Each real value is
embedded by `ENNReal.ofReal`. At `n = 0` the result is zero. -/
@[expose] public noncomputable def normalizedBlockCapacityFrom [Fintype α] [Fintype β]
    (s : σ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ input : PMF (Fin n → α), ENNReal.ofReal (C.blockMutualInformationFrom s input / (n : ℝ))

/-- For input law `input` and starting state `s`, the information density at `(x, y)` is
`log₂(P(Y = y | X = x, s) / P(Y = y))` in bits. It is zero if either mass is zero by
Lean's totalized division and logarithm. Neither mass is zero on the joint support. -/
@[expose] public noncomputable def informationDensityFrom (s : σ) (input : PMF (Fin n → α))
    (x : Fin n → α) (y : Fin n → β) : ℝ :=
  Real.logb 2 ((C.outputFrom s x y).toReal / (((C.jointFrom s input).map Prod.snd) y).toReal)

/-- Under the joint input-output law from `s`, the probability of `|i(X; Y) / (n * Cₙ) - 1| > γ`,
where `i` is the information density in bits and `Cₙ` is `C.normalizedBlockCapacityFrom s n`.
The quotient is zero when `n = 0` or `Cₙ` is zero or infinite, using `ENNReal.toReal` and
Lean's totalized division. In these cases the absolute deviation is one. -/
@[expose] public noncomputable def densityTailFrom [Fintype α] [Fintype β]
    (s : σ) (input : PMF (Fin n → α)) (γ : ℝ) : ℝ := by
  classical
  exact (((C.jointFrom s input).map fun z => decide
    (γ < |C.informationDensityFrom s input z.1 z.2 /
      ((n : ℝ) * (C.normalizedBlockCapacityFrom s n).toReal) - 1|)) true).toReal

/-- Information stability at `C.initial`. For each `γ > 0`, there must be a single input process
(allowed to depend on `γ`) with consistent laws for its prefixes across block lengths. Under its
induced joint input-output laws, the probability of `|i(X; Y) / (n * Cₙ) - 1| > γ` must tend to
zero. Here `Cₙ` is the supremum of block mutual information per use over all input laws, not
just the witness law. The normalizers `Cₙ` must eventually be positive and finite. -/
@[expose] public def InformationStable [Fintype α] [Fintype β] : Prop :=
  (∀ᶠ n in atTop, 0 < C.normalizedBlockCapacityFrom C.initial n ∧
    C.normalizedBlockCapacityFrom C.initial n < ⊤) ∧
    ∀ γ : ℝ, 0 < γ → ∃ input : PrefixProcess α,
      Tendsto (fun n => C.densityTailFrom C.initial (input.law n) γ) atTop (𝓝 0)

end FiniteStateChannel

end InformationTheory
