/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

@[expose] public section

namespace WantedExt.Economics.ModelIndependentArbitrageWanted

open MeasureTheory Filter

/-- **Paths.** For a horizon $T \in \mathbb N$, the paths are the points
$x = (x_1, \dots, x_T)$ of $\mathbb R_+^T = [0, \infty)^T$, as functions `Fin T → NNReal`; the
coordinate `x t` for `t : Fin T` is $x_{t+1}$. -/
abbrev Path (T : ℕ) := Fin T → NNReal

/-- **Admissible measures.** For a horizon $T$, an index set $I$ and payoff functions
$\varphi_i : \mathbb R_+^T \to \mathbb R$, a measure $\pi$ on $\mathbb R_+^T$ is admissible when
it is a probability measure and, for every $i \in I$, $\varphi_i$ is $\pi$-integrable and
$\int \varphi_i \, d\pi \le 0$. Beyond the condition $\int \varphi_i \, d\pi \le 0$ that defines
$\mathcal P_{(\varphi_i)}$, it also requires `Integrable (φ i) π`, which entails
$\int |\varphi_i| \, d\pi < \infty$: the integral is read as a Bochner integral, which excludes a
measure under which $\int \varphi_i \, d\pi = -\infty$. -/
def isAdmissibleMeasure (T : ℕ) (I : Type*) (φ : I → Path T → ℝ)
    (π : Measure (Path T)) : Prop :=
  IsProbabilityMeasure π ∧ ∀ i, Integrable (φ i) π ∧ ∫ x, φ i x ∂π ≤ 0

/-- **Gains of a trading strategy.** For a horizon $T$, an initial price $S_0$ and functions
$\Delta_t : \mathbb R_+^t \to \mathbb R$, the gains along a path $x$ are
$$(\Delta \cdot x)_T = \sum_{t=0}^{T-1} \Delta_t(x_1, \dots, x_t)\,(x_{t+1} - x_t)$$
with $x_0 := S_0$. -/
noncomputable def gains (T : ℕ) (S₀ : ℝ)
    (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ)
    (x : Path T) : ℝ :=
  ∑ t : Fin T, Δ t (fun s => x ⟨s.val, lt_trans s.isLt t.isLt⟩) *
    ((x t : ℝ) - (if t.val = 0 then S₀ else (x ⟨t.val - 1,
      lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ)))

/-- **Trading strategies.** For a horizon $T$, a family of functions
$\Delta_t : \mathbb R_+^t \to \mathbb R$, $t = 0, \dots, T-1$, is a trading strategy when every
$\Delta_t$ is Borel measurable; $\Delta_0$, a function on the one-point space $\mathbb R_+^0$, is a
constant. -/
def isTradingStrategy (T : ℕ) (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ) : Prop :=
  ∀ t, Measurable (Δ t)

/-- **Admissible growth functions.** A function $g : \mathbb R \to \mathbb R$ is an admissible
growth function when it is convex on $[0, \infty)$ and $g(y)/y \to \infty$ as $y \to \infty$.
Only its values on $[0, \infty)$ matter. -/
def isAdmissibleGrowth (g : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) g ∧ Tendsto (fun y => g y / y) atTop atTop

/-- **$g$-admissible trading strategies.** For a horizon $T$, an initial price $S_0$, a function
$g : \mathbb R \to \mathbb R$ and functions $\Delta_t : \mathbb R_+^t \to \mathbb R$, the family
$(\Delta_t)$ is $g$-admissible when every $\Delta_t$ is continuous and there is a real constant
$c$ with
$$|\Delta_t(x_1, \dots, x_t)\,(x_{t+1} - x_t)| \le c \max\Big(1, \sum_{s=1}^{t+1} g(x_s)\Big)$$
for every $t = 0, \dots, T-1$ and every path $x$, where $x_0 := S_0$. -/
def isGAdmissible (T : ℕ) (S₀ : ℝ) (g : ℝ → ℝ)
    (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ) : Prop :=
  (∀ t, Continuous (Δ t)) ∧
  ∃ c : ℝ, ∀ (t : Fin T) (x : Path T),
    |Δ t (fun s => x ⟨s.val, lt_trans s.isLt t.isLt⟩) *
      ((x t : ℝ) - (if t.val = 0 then S₀ else (x ⟨t.val - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ)))| ≤
      c * max 1 (∑ j : Fin (t.val + 1), g ((x ⟨j.val,
        lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt t.isLt)⟩ : ℝ)))

/-- **Martingale measures.** For a horizon $T$ and an initial price $S_0$, write
$S_0(x) = S_0$ and $S_t(x) = x_t$ for $t = 1, \dots, T$, the canonical price process on
$\mathbb R_+^T$. A measure $\pi$ on $\mathbb R_+^T$ is a martingale measure when it is a
probability measure, every $S_t$ is $\pi$-integrable (has finite first moment), and
$(S_t)_{t=0}^T$ is a martingale under $\pi$ with respect to its natural filtration
$\mathcal F_t = \sigma(S_0, \dots, S_t)$: for all $s \le t$, $\mathbb E_\pi[S_t \mid \mathcal F_s]
= S_s$ $\pi$-almost surely. Their set is $\mathcal M$. -/
def isMartingaleMeasure (T : ℕ) (S₀ : ℝ) (π : Measure (Path T)) : Prop :=
  let S : Fin (T + 1) → Path T → ℝ := fun t =>
    Fin.cases (motive := fun _ => Path T → ℝ) (fun _ => S₀) (fun s x => (x s : ℝ)) t
  IsProbabilityMeasure π ∧ (∀ t, Integrable (S t) π) ∧
    Martingale S
      (Filtration.natural S (by
        intro t
        induction t using Fin.cases with
        | zero =>
          change StronglyMeasurable (fun _ : Path T => S₀)
          exact stronglyMeasurable_const
        | succ s =>
          change StronglyMeasurable (fun x : Path T => (x s : ℝ))
          exact (NNReal.continuous_coe.measurable.comp (measurable_pi_apply s)).stronglyMeasurable))
      π

/-- **Admissible martingale measures.** For a horizon $T$, an initial price $S_0$, an index set
$I$ and payoff functions $\varphi_i$, a measure $\pi$ on $\mathbb R_+^T$ is an admissible
martingale measure when it is admissible (`isAdmissibleMeasure`: a probability measure under which
every $\varphi_i$ is integrable with $\int \varphi_i \, d\pi \le 0$) and a martingale measure
(`isMartingaleMeasure`). Their set is $\mathcal M_{(\varphi_i)} = \mathcal P_{(\varphi_i)} \cap
\mathcal M$, with $\mathcal P_{(\varphi_i)}$ read with integrable payoffs. -/
def isAdmissibleMartingaleMeasure (T : ℕ) (S₀ : ℝ) (I : Type*) (φ : I → Path T → ℝ)
    (π : Measure (Path T)) : Prop :=
  isAdmissibleMeasure T I φ π ∧ isMartingaleMeasure T S₀ π

/-- **Model-independent arbitrage with traded options.** Fix a horizon $T \in \mathbb N$ and initial
price $S_0 > 0$.
Paths are points $x = (x_1, \dots, x_T)$ of $\mathbb R_+^T = [0, \infty)^T$ (as `Fin T → NNReal`),
the risky asset is the canonical process $S_t(x) = x_t$ with $x_0 := S_0$, and the riskless asset is
constant $1$.
Options with Borel payoff functions $\varphi_i : \mathbb R_+^T \to \mathbb R$, $i \in I$, for an
arbitrary index set $I$, can be bought at time $0$ at price $0$; an option that can be bought and
sold appears as both $\varphi$ and $-\varphi$.
A trading strategy $\Delta = (\Delta_t)_{t=0}^{T-1}$ consists of Borel functions $\Delta_t : \mathbb
R_+^t \to \mathbb R$ ($\Delta_0$ a constant), with gains $(\Delta \cdot x)_T = \sum_{t=0}^{T-1}
\Delta_t(x_1, \dots, x_t)(x_{t+1} - x_t)$.
There is model-independent arbitrage if there are $\Delta \in \mathcal H$, constants $a_1, \dots,
a_N \ge 0$ and indices $i_1, \dots, i_N \in I$ such that $\sum_{n=1}^N a_n \varphi_{i_n}(x) +
(\Delta \cdot x)_T > 0$ for every $x \in \mathbb R_+^T$.

Source: B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", Mathematical Finance 26(2):233–251, 2016, https://doi.org/10.1111/mafi.12060, Section 1, (1.1), Definition 1.1, (1.2) and Definition 1.2; Section 2, Definition 2.2. -/
def_wanted modelIndependentArbitrage (T : ℕ) (S₀ : ℝ) (hS₀ : 0 < S₀)
    (I : Type*) (φ : I → Path T → ℝ) (hφ : ∀ i, Measurable (φ i)) :
  {arb : Prop // arb ↔ ∃ (Δ : (t : Fin T) → (Fin t.val → NNReal) → ℝ),
    isTradingStrategy T Δ ∧ ∃ (N : ℕ) (idx : Fin N → I) (a : Fin N → NNReal),
      ∀ x : Path T, 0 < (∑ n, ((a n : ℝ) * φ (idx n) x)) + gains T S₀ Δ x}

end WantedExt.Economics.ModelIndependentArbitrageWanted
