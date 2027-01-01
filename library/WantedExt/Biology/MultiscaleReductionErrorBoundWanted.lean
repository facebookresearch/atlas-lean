/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Error bound for the short-time reduction of multiscale stochastic reaction networks

A reaction network whose species split into low-copy species, with counts of order `1`, and
high-copy species, with counts of order `N`, is run on the short time scale `N ^ (-θ₀)`, where
`θ₀` is the largest mass-action order `β k + y k ⬝ α` of a reaction. This order is a formal scaling
exponent: the initial intensity itself is `0` when a low-copy species starts with fewer copies than
the reaction consumes. On that time scale the low-copy species approximately follow the *projected*
network: the reactions of maximal order, with the high-copy species frozen at their initial
concentrations and their frozen values absorbed into the rate constants. The theorem bounds the
error of that reduction, uniformly over events that constrain only the low-copy coordinates, by
`c max {1, T ^ 2} / N ^ ν`.

## Conventions of this module

* States are counts, `x : S → ℕ`; the scaled state divides the high-copy coordinates by `N`
  (`scaledState`). A reaction's jump is `x + src k = x' + prod k`, so no truncated subtraction of
  naturals appears.
* A law is a family `p : ℝ → (S → ℕ) → ℝ` of probability mass functions solving the Kolmogorov
  forward (master) equation of the chain, `IsMasterSolution`. The source's proof works with these
  forward equations.
* The reduced chain is stated with the *unmerged* reactions of `R₀`: the source merges the
  reactions with a common projection, summing their rate constants (its (16) and Remark 2.1), and
  drops those whose projection has equal source and product (its (14)). Neither changes the
  generator: summing intensities of reactions with equal source complex and equal jump is the same
  operator, and a reaction with zero jump contributes its inflow and its outflow at the same state.
* Low-copy states are counts whose high-copy coordinates vanish (`lowPart`), rather than functions
  on a subtype, and the event of the theorem is the cylinder `{x | lowPart x ∈ A}`.
* The theorem has two conjuncts, as the source has two statements: mass-action kinetics on its
  own, which is the theorem of Section 3, and every kinetics satisfying the source's (CD1)–(CD3)
  (`SatisfiesCD`), which is its extension in Section 4. Under (CD1)–(CD3) the reduced rate
  constant of a reaction is `κ k * λ̄_{H,k}(z₀)`, the source's `κ̄_u`. When it is zero, the
  reaction has zero limiting intensity; the converse can fail, since the low-copy factor may
  vanish. The mass-action order `β k + y k ⬝ α` plays no part there, since (CD1)–(CD3) do not tie
  the kinetics' scale to `β`.

## What is and is not claimed

The bound is over events that constrain only the low-copy coordinates. The source states it for
every measurable set of full scaled states, but it fails for an event that also constrains a
high-copy coordinate: the page's example takes the event that the scaled count of a high-copy
species is exactly its initial value, whose probability under the full chain stays below `1` while
its projection has probability `1` under the reduced chain. Nothing is asserted about existence or
uniqueness of the chains, about intermediate or long time scales, or about `N` below the
threshold where the constants take effect: the bound is stated for every `N ≥ 1`, which is what
`c` absorbs.

Source: German Enciso and Jinsu Kim, "Accuracy of Multiscale Reduction for Stochastic Reaction
Systems", *Multiscale Modeling & Simulation* 19 (2021), 1633–1658,
https://doi.org/10.1137/19m1301928; read in the preprint arXiv:1909.11916v4,
https://arxiv.org/abs/1909.11916v4, whose numbering is used throughout (v1 to v3 number their
displays differently): Section 2.3 (the scaling, (9)–(11)), Section 2.4 (the
projection, (12)–(16) and Remarks 2.1–2.3), Section 3.1 (hypothesis (17) and Theorem 3.1), and
Section 4 ((CD1)–(CD3) and Remarks 4.1–4.2).
-/

@[expose] public section

namespace WantedExt.Biology.MultiscaleReductionErrorBoundWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*}

open Classical in
/-- The scaled state: high-copy coordinates are divided by `N`, low-copy coordinates are the
counts themselves.

Source: Enciso and Kim, arXiv:1909.11916v4, Section 2.3. -/
noncomputable def scaledState (high : S → Bool) (n : ℕ) (x : S → ℕ) : S → ℝ :=
  fun i => if high i then (x i : ℝ) / n else (x i : ℝ)

/-- The low-copy part of a count vector: the high-copy coordinates are set to `0`. It plays the
role of the source's projection `q_L`.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (12). -/
def lowPart (high : S → Bool) (x : S → ℕ) : S → ℕ :=
  fun i => if high i then 0 else x i

/-- A function of the state depends only on the low-copy coordinates, the source's factors
through `q_L`.

Source: Enciso and Kim, arXiv:1909.11916v4, equations (12) and (15). -/
def DependsOnLow (high : S → Bool) (f : (S → ℝ) → ℝ) : Prop :=
  ∀ z z' : S → ℝ, (∀ i, high i = false → z i = z' i) → f z = f z'

/-- A function of the state depends only on the high-copy coordinates, the source's factors
through `q_H`.

Source: Enciso and Kim, arXiv:1909.11916v4, equations (12) and (15). -/
def DependsOnHigh (high : S → Bool) (f : (S → ℝ) → ℝ) : Prop :=
  ∀ z z' : S → ℝ, (∀ i, high i = true → z i = z' i) → f z = f z'

/-- **A multiscale reaction system**: a reaction network whose species carry a low/high split,
with rate constants `κ`, scaling exponents `β` and initial scaled state `z₀`. The scaling
exponent of a species is `α i = 1` for high-copy and `0` for low-copy species, and the initial
counts are `x i = N ^ (α i) z₀ i`.

Source: Enciso and Kim, arXiv:1909.11916v4, Section 2.3. -/
structure Multiscale (S ρ : Type*) where
  /-- The underlying reaction network. -/
  net : ReactionNetwork S ρ
  /-- Which species are high-copy. -/
  high : S → Bool
  /-- The rate constants. -/
  κ : ρ → ℝ
  /-- The scaling exponents of the rate constants. -/
  β : ρ → ℝ
  /-- The initial scaled state. -/
  z₀ : S → ℝ

namespace Multiscale

variable [Fintype S] [Fintype ρ] (M : Multiscale S ρ)

/-- The species scaling exponent `α i`: `1` for a high-copy species, `0` for a low-copy one. -/
def α (i : S) : ℝ := if M.high i then 1 else 0

/-- The order `β k + y k ⬝ α` of the reaction `k`: the formal scaling exponent of its mass-action
intensity. The initial intensity itself is `0` when a low-copy species starts with fewer copies than
the reaction consumes.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (9). -/
def order (k : ρ) : ℝ := M.β k + ∑ i, (M.net.src k i : ℝ) * M.α i

/-- `θ₀`, the largest order `β k + y k ⬝ α` of a reaction, named as a hypothesis rather than
defined, since a supremum over an empty reaction set has no meaning here.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (9). -/
def IsMaxOrder (θ₀ : ℝ) : Prop := (∀ k, M.order k ≤ θ₀) ∧ ∃ k, M.order k = θ₀

/-- The reactions of maximal order, the source's `R₀`.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (13). -/
def Fast (θ₀ : ℝ) (k : ρ) : Prop := M.order k = θ₀

open Classical in
/-- The frozen high-copy factor `s k = (z₀_h) ^ (q_H (y k))` of a fast reaction.

Source: Enciso and Kim, arXiv:1909.11916v4, Remark 2.3. -/
noncomputable def frozen (k : ρ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => M.high i = true), M.z₀ i ^ M.net.src k i

open Classical in
/-- The rate constant of the reduced reaction `k`: `κ k * s k` on a fast reaction and `0`
otherwise. Summing these over the reactions with a common projection gives the source's `κ̄ u`.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (16) and Remark 2.3. -/
noncomputable def reducedRate (θ₀ : ℝ) (k : ρ) : ℝ :=
  if M.Fast θ₀ k then M.κ k * M.frozen k else 0

open Classical in
/-- The mass-action low-copy factor `λ_L,k (z_ℓ) = ∏ over low-copy i of
`z i (z i - 1) ⋯ (z i - y k i + 1)`, the falling factorial for a real argument.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (15). -/
noncomputable def lowFactor (k : ρ) (z : S → ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => M.high i = false),
    ∏ j ∈ Finset.range (M.net.src k i), (z i - j)

open Classical in
/-- The mass-action high-copy factor
`λ^N_H,k (z_h) = N ^ (γ + β k + y k ⬝ α) ∏ over high-copy i of z i (z i - 1 / N) ⋯`,
with `γ = -θ₀`, so that the exponent is `-θ₀ + order k`.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (15). -/
noncomputable def highFactor (θ₀ : ℝ) (n : ℕ) (k : ρ) (z : S → ℝ) : ℝ :=
  (n : ℝ) ^ (-θ₀ + M.order k) *
    ∏ i ∈ Finset.univ.filter (fun i => M.high i = true),
      ∏ j ∈ Finset.range (M.net.src k i), (z i - j / n)

open Classical in
/-- The mass-action intensity of the scaled process on the short time scale, the source's (11)
and (15) with `γ = -θ₀`: `κ k` times the low-copy factor times the high-copy factor.

Source: Enciso and Kim, arXiv:1909.11916v4, equations (5), (11) and (15). -/
noncomputable def massActionIntensity (θ₀ : ℝ) (n : ℕ) (k : ρ) (z : S → ℝ) : ℝ :=
  M.κ k * M.lowFactor k z * M.highFactor θ₀ n k z

end Multiscale

open Classical in
/-- **A solution of the Kolmogorov forward (master) equation** on `[0, ∞)` for the chain on
counts with reactions `src k → prod k` and intensities `w`: a family of probability mass
functions with the given initial law whose derivative at a state, taken within `[0, ∞)` (so from the
right at time `0`), is the inflow from the predecessor states minus the outflow. The intensities are
nonnegative, as those of a Markov chain are.

A predecessor of `x` along `k` is a state `x'` with `x' + prod k = x + src k`, which avoids
subtraction of naturals; at most one state satisfies it.

Source: Enciso and Kim, arXiv:1909.11916v4, the chemical master equation of Section 2.2. -/
def IsMasterSolution [Fintype ρ] (src prod : ρ → S → ℕ) (w : ρ → (S → ℕ) → ℝ)
    (init : (S → ℕ) → ℝ) (q : ℝ → (S → ℕ) → ℝ) : Prop :=
  (∀ k x, 0 ≤ w k x) ∧ (∀ x, q 0 x = init x) ∧
    (∀ t, 0 ≤ t → ∀ x, 0 ≤ q t x) ∧ (∀ t, 0 ≤ t → HasSum (q t) 1) ∧
    ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => q s x)
      (∑ k, ((∑' x' : S → ℕ,
          if (fun i => x' i + prod k i) = (fun i => x i + src k i) then w k x' * q t x' else 0)
        - w k x * q t x)) (Set.Ici 0) t

open Classical in
/-- One step of the reduced chain: a reaction with positive intensity fires at `v`.

Source: Enciso and Kim, arXiv:1909.11916v4, the irreducibility hypothesis of (17). -/
def ReducedStep (src prod : ρ → S → ℕ) (w : ρ → (S → ℕ) → ℝ) (v v' : S → ℕ) : Prop :=
  ∃ k, 0 < w k v ∧ (fun i => v i + prod k i) = (fun i => v' i + src k i)

open Classical in
/-- **The source's hypothesis (17)**: the reduced chain is irreducible on the states reachable
from its initial state, and has a stationary distribution `π` whose squared intensities are
summable. The distribution is positive at the initial state, so it gives the closed class of that
state positive mass; it may charge other closed classes as well.

Source: Enciso and Kim, arXiv:1909.11916v4, equation (17). -/
structure ReducedRegular [Fintype ρ] (src prod : ρ → S → ℕ) (w : ρ → (S → ℕ) → ℝ)
    (v₀ : S → ℕ) (π : (S → ℕ) → ℝ) : Prop where
  /-- Every state reachable from `v₀` reaches `v₀` back. -/
  irreducible : ∀ v, Relation.ReflTransGen (ReducedStep src prod w) v₀ v →
    Relation.ReflTransGen (ReducedStep src prod w) v v₀
  /-- `π` is a probability distribution. -/
  nonneg : ∀ v, 0 ≤ π v
  /-- `π` has total mass one. -/
  hasSum_one : HasSum π 1
  /-- `π` charges the initial state. -/
  pos_initial : 0 < π v₀
  /-- `π` is stationary: the generator annihilates it at every state. -/
  stationary : ∀ v, ∑ k, ((∑' v' : S → ℕ,
      if (fun i => v' i + prod k i) = (fun i => v i + src k i) then w k v' * π v' else 0)
    - w k v * π v) = 0
  /-- The squared intensities are `π`-summable. -/
  summable_sq : Summable fun v => ∑ k, w k v ^ 2 * π v

open Classical in
/-- **The source's conditions (CD1)–(CD3) on general kinetics.** The scaled intensity of a
reaction factors into a rate constant, a low-copy factor and a high-copy factor; the low-copy
factor grows at most polynomially; and the high-copy factor converges, at rate `1 / N`, to a
limit that varies by at most `M / N` over the states within `M / N` of the initial one. The rate
constants and both factors are nonnegative on the states of the chain.

Source: Enciso and Kim, arXiv:1909.11916v4, Section 4. -/
structure SatisfiesCD [Fintype S] [Fintype ρ] (M : Multiscale S ρ)
    (lam : ℕ → ρ → (S → ℝ) → ℝ) (lamL : ρ → (S → ℝ) → ℝ) (lamH : ℕ → ρ → (S → ℝ) → ℝ)
    (lamHbar : ρ → (S → ℝ) → ℝ) : Prop where
  /-- (CD1): the intensity factors as `κ k * λ_L,k (q_L z) * λ_H,k (q_H z)`. -/
  factors : ∀ n k z, lam n k z = M.κ k * lamL k z * lamH n k z
  /-- Admissible kinetics: the rate constants are nonnegative, and so are both factors on the
  states of the chain. -/
  nonneg : (∀ k, 0 ≤ M.κ k) ∧ (∀ k (x : S → ℕ), 0 ≤ lamL k (fun i => (x i : ℝ))) ∧
    ∀ n k (x : S → ℕ), 0 ≤ lamH n k (scaledState M.high n x)
  /-- (CD1): the low-copy factor depends only on the low-copy coordinates. -/
  lamL_low : ∀ k, DependsOnLow M.high (lamL k)
  /-- (CD1): the high-copy factor depends only on the high-copy coordinates. -/
  lamH_high : ∀ n k, DependsOnHigh M.high (lamH n k)
  /-- (CD2): each low-copy factor grows at most polynomially in the sup norm, with its own
  constants. -/
  poly : ∀ k, ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℕ, ∀ x : S → ℕ,
    lamL k (fun i => (x i : ℝ)) ≤ c₁ * (max 1 (Finset.univ.sup fun i => x i) : ℕ) ^ c₂
  /-- (CD3): the high-copy factors converge pointwise to `λ̄_H,k`. -/
  tendsto : ∀ k z, Filter.Tendsto (fun n => lamH n k z) Filter.atTop (nhds (lamHbar k z))
  /-- (CD3): the convergence is at rate `1 / N` over the states within `M / N` of `z₀`. -/
  rate_near_initial : ∀ (c : ℝ) (n : ℕ) (k : ρ) (z : S → ℝ), 1 ≤ n → 0 ≤ c →
    (∀ i, |z i - M.z₀ i| ≤ c / n) → |lamH n k z - lamHbar k z| ≤ 1 / n
  /-- (CD3): the limit depends only on the high-copy coordinates. -/
  lamHbar_high : ∀ k, DependsOnHigh M.high (lamHbar k)
  /-- (CD3): the limit varies by at most `M / N` over the states within `M / N` of `z₀`. -/
  lipschitz_at_initial : ∀ (c : ℝ) (n : ℕ) (k : ρ) (z : S → ℝ), 1 ≤ n → 0 ≤ c →
    (∀ i, |z i - M.z₀ i| ≤ c / n) → |lamHbar k z - lamHbar k M.z₀| ≤ c / n

open Classical in
/-- **The reduction is accurate for the kinetics `lam` with low-copy factor `lamL`.**

For every scaling parameter `N ≥ 1`, let `pN N` be a law of the scaled chain on the short time
scale, started from the counts `N ^ (α i) z₀ i`, and let `p` be a law of the reduced chain,
started from the low-copy part of those counts and satisfying the source's hypothesis (17). Then
the low-copy marginals converge, the scaled high-copy coordinates concentrate at their initial
values, and the error over cylinder events is at most `c max {1, T ^ 2} / N ^ ν`, uniformly in
the event.

Source: Enciso and Kim, arXiv:1909.11916v4, Theorem 3.1. -/
def ReductionAccurate [Fintype S] [Fintype ρ] (M : Multiscale S ρ)
    (lam : ℕ → ρ → (S → ℝ) → ℝ) (lamL : ρ → (S → ℝ) → ℝ) (rate : ρ → ℝ) : Prop :=
  ∀ (x₀ : ℕ → S → ℕ) (pN : ℕ → ℝ → (S → ℕ) → ℝ) (p : ℝ → (S → ℕ) → ℝ) (π : (S → ℕ) → ℝ),
    (∀ n, 1 ≤ n → ∀ i, (x₀ n i : ℝ) = (n : ℝ) ^ M.α i * M.z₀ i) →
    (∀ n, 1 ≤ n → IsMasterSolution M.net.src M.net.prod
      (fun k x => lam n k (scaledState M.high n x))
      (fun x => if x = x₀ n then 1 else 0) (pN n)) →
    (∀ n, 1 ≤ n → IsMasterSolution (fun k => lowPart M.high (M.net.src k))
      (fun k => lowPart M.high (M.net.prod k))
      (fun k v => rate k * lamL k (fun i => (v i : ℝ)))
      (fun v => if v = lowPart M.high (x₀ n) then 1 else 0) p) →
    (∀ n, 1 ≤ n → ReducedRegular (fun k => lowPart M.high (M.net.src k))
      (fun k => lowPart M.high (M.net.prod k))
      (fun k v => rate k * lamL k (fun i => (v i : ℝ)))
      (lowPart M.high (x₀ n)) π) →
    (∀ t : ℝ, 0 ≤ t → ∀ A : Set (S → ℕ),
      Filter.Tendsto (fun n => ∑' x : S → ℕ, if lowPart M.high x ∈ A then pN n t x else 0)
        Filter.atTop (nhds (∑' v : S → ℕ, if v ∈ A then p t v else 0))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ε > 0,
      Filter.Tendsto (fun n => ∑' x : S → ℕ,
          if ∀ i, M.high i = true → |scaledState M.high n x i - M.z₀ i| < ε
            then pN n t x else 0)
        Filter.atTop (nhds 1)) ∧
    ∃ c ν : ℝ, 0 < c ∧ 0 < ν ∧ ν < 1 ∧
      ∀ (n : ℕ) (T t : ℝ) (A : Set (S → ℕ)), 1 ≤ n → 0 < T → t ∈ Set.Icc 0 T →
        |(∑' x : S → ℕ, if lowPart M.high x ∈ A then pN n t x else 0) -
            ∑' v : S → ℕ, if v ∈ A then p t v else 0| ≤
          c * max 1 (T ^ 2) / (n : ℝ) ^ ν

open Classical in
/-- **Error bound for the short-time reduction of multiscale stochastic reaction networks.**

For a multiscale system whose largest mass-action order `θ₀` (`Multiscale.order`) is positive and
whose high-copy species start at positive concentrations, the reduction is accurate for mass-action
kinetics on the short time scale `N ^ (-θ₀)`, and for every kinetics satisfying the source's
conditions (CD1)–(CD3) with the matching low-copy factor.

`ReductionAccurate` holds the conclusion: convergence of the low-copy marginals and
concentration of the scaled high-copy coordinates, which together are the convergence in
distribution of Theorem 3.1, and the bound `c max {1, T ^ 2} / N ^ ν` on events that constrain
only the low-copy coordinates, uniformly in the event. Its hypotheses on the two laws and on the
reduced chain, including the source's (17), are stated there.

The source's Remark 4.1, that mass action satisfies (CD1)–(CD3), is not asserted: the
mass-action high-copy factor of a slow reaction, one whose order falls below `θ₀` by some
`δ ∈ (0, 1)`, is of order `N ^ (-δ)` near `z₀`, whose distance to its limit `0` exceeds the
`1 / N` that (CD3) asks for there. The mass-action case is therefore stated on its own, as the
source states it in Section 3, rather than as an instance of the Section 4 version.

Source: Enciso and Kim, *Multiscale Modeling & Simulation* 19 (2021), 1633–1658; read in
arXiv:1909.11916v4, Theorem 3.1 with hypothesis (17), and Section 4. -/
theorem_wanted multiscale_short_time_reduction_error_bound
    {S ρ : Type*} [Fintype S] [DecidableEq S] [Fintype ρ] (M : Multiscale S ρ) (θ₀ : ℝ)
    (hθ₀ : M.IsMaxOrder θ₀) (hpos : 0 < θ₀)
    (hz₀ : ∀ i, M.high i = true → 0 < M.z₀ i) :
    ReductionAccurate M (fun n k z => M.massActionIntensity θ₀ n k z) M.lowFactor
      (M.reducedRate θ₀) ∧
    ∀ (lam : ℕ → ρ → (S → ℝ) → ℝ) (lamL : ρ → (S → ℝ) → ℝ) (lamH : ℕ → ρ → (S → ℝ) → ℝ)
      (lamHbar : ρ → (S → ℝ) → ℝ),
      SatisfiesCD M lam lamL lamH lamHbar →
      ReductionAccurate M lam lamL (fun k => M.κ k * lamHbar k M.z₀)

end WantedExt.Biology.MultiscaleReductionErrorBoundWanted
