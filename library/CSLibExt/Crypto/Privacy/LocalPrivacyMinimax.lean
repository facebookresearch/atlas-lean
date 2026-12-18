/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

set_option autoImplicit false

/-!
# Sequentially interactive local differential privacy and private minimax risks

Raw data `X_0, …, X_{n-1}` in a sample space `𝒳` are released through a channel: respondent `i`
releases `Z_i`, drawn from a Markov kernel `Q_i(· | x_i, z_0, …, z_{i-1})` into a measurable space
`𝒵_i`, which may depend on the earlier releases. The channel is sequentially interactive
`ε`-locally differentially private when, for every respondent and every history of earlier
releases, the kernel `x ↦ Q_i(· | x, z_0, …, z_{i-1})` is `ε`-differentially private for the
relation that makes every two inputs neighbours. A statistician who sees only `Z_0, …, Z_{n-1}`
estimates a parameter `θ(P)` of the law `P` of the raw data; the locally private minimax risks
take the infimum of the worst-case risk over the channels and the estimators. The central
`(ε, δ)`-differentially private minimax risk takes it over the estimators that see the whole
sample and are `(ε, δ)`-differentially private for samples that differ in one record.

## Main definitions

* `IsSequentialLDPChannel ε Q`: `Q` is a sequentially interactive `ε`-locally differentially
  private channel.
* `IsNonInteractive Q`: no kernel of `Q` depends on the earlier releases.
* `transcriptLaw Q P`: the law of the transcript `(Z_0, …, Z_{n-1})` when the raw sample has the
  product law `P^n`.
* `ldpMinimaxRisk`, `nonInteractiveLDPMinimaxRisk`: the locally private minimax risks, over all
  sequentially interactive and over the non-interactive channels.
* `centralDPMinimaxRisk`: the central `(ε, δ)`-differentially private minimax risk.

## Implementation notes

* Respondents are numbered `0, …, n - 1`. The output space of respondent `i` is `Z i` for a
  family `Z : ℕ → Type u` of measurable spaces, of which only `Z 0, …, Z (n - 1)` are used, and
  the history of respondent `i` is a tuple `(j : Fin i) → Z j`.
* The `ε`-local differential privacy of one kernel is `DifferentiallyPrivate` with every two
  inputs neighbours and `δ = 0`.
* `transcriptLaw Q P` integrates against the product law `P^n` of the raw sample the law of the
  transcript given the raw sample (`jointChannel`), built by composing for `i = 0, …, n - 1` in
  turn the kernels `Q_i(· | x_i, z_0, …, z_{i-1})`, starting from the point mass at the empty
  transcript (`jointChannelPrefix`). For Markov kernels it is a probability measure
  (`isProbabilityMeasure_transcriptLaw`).
* The locally private risks take the infimum over the output spaces, types of the universe of
  the sample space, as well as over the channels and the estimators.
* Losses are `Φ (ρ t θ)` for arbitrary functions `ρ : Θ → Θ → ℝ≥0` and `Φ : ℝ≥0 → ℝ≥0`, and
  risks are lower Lebesgue integrals in `ℝ≥0∞`; the sources take `ρ` a semimetric and `Φ`
  nondecreasing with `Φ 0 = 0` (Duchi, Jordan and Wainwright) or `ρ` a norm metric and `Φ`
  increasing (Cai, Wang and Zhang).

## References

* [J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally
  private estimation*][duchi2017minimax]
* [J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally
  private estimation*, Journal of the American Statistical Association 113 (2018), 182–201
  (not read)][duchi2018minimaxJASA]
* [T. T. Cai, Y. Wang and L. Zhang, *The cost of privacy: optimal rates of convergence for
  parameter estimation with differential privacy*][cai2020cost]
* [T. T. Cai, Y. Wang and L. Zhang, *The cost of privacy: optimal rates of convergence for
  parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850
  (not read)][cai2021costAOS]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Cslib.Crypto.Privacy

universe u w

variable {𝒳 : Type u} [MeasurableSpace 𝒳] {n : ℕ} {Z : ℕ → Type u} [∀ i, MeasurableSpace (Z i)]

/-- **Sequentially interactive locally differentially private channel.** Let $\mathcal{X}$ be a
measurable space, $n$ a number of respondents, $\varepsilon$ a real number and
$\mathcal{Z}_0, \dots, \mathcal{Z}_{n-1}$ measurable spaces. A family
$Q = (Q_i)_{i < n}$ of kernels, $Q_i$ from
$\mathcal{X} \times \mathcal{Z}_0 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$, is
a sequentially interactive $\varepsilon$-locally differentially private channel when every
$Q_i$ is a Markov kernel and, for every $i < n$, every history
$z_{<i} = (z_0, \dots, z_{i-1})$ with $z_j \in \mathcal{Z}_j$, every measurable
$S \subseteq \mathcal{Z}_i$ and all $x, x' \in \mathcal{X}$,

$$Q_i(S \mid x, z_{<i}) \le e^{\varepsilon}\, Q_i(S \mid x', z_{<i}).$$

Source: introduced here, for the $\alpha$-differentially locally private channels of
[J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally private
estimation* (§2.2, (2), Definition 1 and (3))][duchi2017minimax], which are stated there for
$\alpha \ge 0$ and one output space for all respondents, as the bound $\exp(\alpha)$ on the
supremum over measurable $S$ of the ratio of $Q_i(S \mid x, z_{1:i-1})$ to
$Q_i(S \mid x', z_{1:i-1})$. -/
def IsSequentialLDPChannel (ε : ℝ) (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) :
    Prop :=
  (∀ i, IsMarkovKernel (Q i)) ∧
    ∀ (i : Fin n) (z : (j : Fin i) → Z j),
      DifferentiallyPrivate (fun _ _ : 𝒳 ↦ True) (fun x ↦ Q i (x, z)) ε 0

/-- **Non-interactive channel.** Let $\mathcal{X}$ be a measurable space, $n$ a number of
respondents and $\mathcal{Z}_0, \dots, \mathcal{Z}_{n-1}$ measurable spaces. A family
$Q = (Q_i)_{i < n}$ of kernels, $Q_i$ from
$\mathcal{X} \times \mathcal{Z}_0 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$, is
non-interactive when no $Q_i$ depends on the earlier releases:
$Q_i(\cdot \mid x, z_{<i}) = Q_i(\cdot \mid x, z'_{<i})$ for every $i < n$, every
$x \in \mathcal{X}$ and all histories $z_{<i}, z'_{<i} \in \mathcal{Z}_0 \times \dots \times
\mathcal{Z}_{i-1}$.

Source: [J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally
private estimation* (§2.2, the non-interactive case, and (4))][duchi2017minimax], where each
$Z_i$ depends only on $X_i$, through $Q_i(\cdot \mid X_i = x_i)$. -/
def IsNonInteractive (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) : Prop :=
  ∀ (i : Fin n) (x : 𝒳) (z z' : (j : Fin i) → Z j), Q i (x, z) = Q i (x, z')

-- Appending a last release to a transcript.
theorem measurable_snoc_pair {k : ℕ} :
    Measurable fun p : ((j : Fin k) → Z j) × Z k ↦
      (Fin.snoc (α := fun j : Fin (k + 1) ↦ Z j) p.1 p.2 : (j : Fin (k + 1)) → Z j) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

-- The law of the first `k` releases given the raw sample `x`: respondent `k` releases a draw from
-- `Q_k(· | x_k, z_0, …, z_{k-1})`.
@[nolint docBlame]
noncomputable def jointChannelPrefix (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) :
    (k : ℕ) → k ≤ n → Kernel (Fin n → 𝒳) ((j : Fin k) → Z j)
  | 0, _ => Kernel.const _ (Measure.dirac fun j ↦ Fin.elim0 j)
  | k + 1, hk =>
    (jointChannelPrefix Q k (Nat.le_of_succ_le hk) ⊗ₖ
        (Q ⟨k, hk⟩).comap (fun p : (Fin n → 𝒳) × ((j : Fin k) → Z j) ↦ (p.1 ⟨k, hk⟩, p.2))
          (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)).map
      fun p ↦ Fin.snoc (α := fun j : Fin (k + 1) ↦ Z j) p.1 p.2

-- The law of the transcript given the raw sample.
@[nolint docBlame]
noncomputable def jointChannel (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) :
    Kernel (Fin n → 𝒳) ((i : Fin n) → Z i) :=
  jointChannelPrefix Q n le_rfl

/-- **Law of the private transcript.** Let $\mathcal{X}$ be a measurable space, $P$ a probability
measure on it, $n$ a number of respondents, $\mathcal{Z}_0, \dots, \mathcal{Z}_{n-1}$ measurable
spaces and $Q = (Q_i)_{i < n}$ a family of kernels, $Q_i$ from
$\mathcal{X} \times \mathcal{Z}_0 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$. For a
raw sample $x = (x_0, \dots, x_{n-1}) \in \mathcal{X}^n$, let $Q^n(\cdot \mid x) = K^n(x)$, where
the measures $K^i(x)$ on $\mathcal{Z}_0 \times \dots \times \mathcal{Z}_{i-1}$ are built for
$i = 0, \dots, n-1$ in turn: $K^0(x)$ is the point mass at the empty transcript, and $K^{i+1}(x)$
is the composition-product of $K^i(x)$ with the kernel $z_{<i} \mapsto Q_i(\cdot \mid x_i, z_{<i})$,
read on $\mathcal{Z}_0 \times \dots \times \mathcal{Z}_i$: the law of $(z_{<i}, Z_i)$ when $z_{<i}$
has law $K^i(x)$ and $Z_i$ law $Q_i(\cdot \mid x_i, z_{<i})$, the composition-product being zero
when a kernel is not s-finite. The law of the transcript is the measure
$M_Q^n(P)$ on $\mathcal{Z}_0 \times \dots \times \mathcal{Z}_{n-1}$ with

$$M_Q^n(P)(S) = \int_{\mathcal{X}^n} Q^n(S \mid x)\, dP^n(x)$$

for every measurable $S$, where $P^n$ is the product of $n$ copies of $P$: the law of
$(Z_0, \dots, Z_{n-1})$ when the raw sample has law $P^n$.

Source: introduced here, for the law of the private sample of
[J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally private
estimation* (§2.3, (5) and (6); §3.3, (13))][duchi2017minimax], which (13) writes as the
integral of the joint channel $Q^n(S \mid x_1, \dots, x_n)$ against a product law of the raw
sample, there with one output space for all respondents. -/
noncomputable def transcriptLaw (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i))
    (P : ProbabilityMeasure 𝒳) : Measure ((i : Fin n) → Z i) :=
  jointChannel Q ∘ₘ Measure.pi fun _ ↦ (P : Measure 𝒳)

-- For Markov kernels, the law of the first `k` releases given the raw sample is a Markov kernel.
theorem isMarkovKernel_jointChannelPrefix
    {Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)} (hQ : ∀ i, IsMarkovKernel (Q i)) :
    ∀ (k : ℕ) (hk : k ≤ n), IsMarkovKernel (jointChannelPrefix Q k hk)
  | 0, _ => by
    rw [jointChannelPrefix]
    infer_instance
  | k + 1, hk => by
    have := isMarkovKernel_jointChannelPrefix hQ k (Nat.le_of_succ_le hk)
    have := hQ ⟨k, hk⟩
    rw [jointChannelPrefix]
    exact Kernel.IsMarkovKernel.map _ measurable_snoc_pair

-- For Markov kernels, the law of the transcript is a probability measure.
theorem isProbabilityMeasure_transcriptLaw
    {Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)} (hQ : ∀ i, IsMarkovKernel (Q i))
    (P : ProbabilityMeasure 𝒳) : IsProbabilityMeasure (transcriptLaw Q P) := by
  have := isMarkovKernel_jointChannelPrefix hQ n le_rfl
  rw [transcriptLaw, jointChannel]
  infer_instance

/-- **Locally private minimax risk.** Let $\mathcal{X}$ be a measurable space, $\mathcal{P}$ a
set of probability measures on it, $\Theta$ a measurable space, $\theta : \mathcal{P} \to \Theta$
a map, $\rho : \Theta \times \Theta \to [0, \infty)$ and $\Phi : [0, \infty) \to [0, \infty)$
functions, $n$ a number of respondents and $\varepsilon$ a real number. The locally private
minimax risk is

$$\mathfrak{M}_n\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) =
\inf_{Q} \inf_{\hat\theta} \sup_{P \in \mathcal{P}}
\int \Phi\bigl(\rho(\hat\theta(z), \theta(P))\bigr)\, dM_Q^n(P)(z),$$

where $Q$ ranges over the sequentially interactive $\varepsilon$-locally differentially private
channels for $n$ respondents, with any measurable output spaces
$\mathcal{Z}_0, \dots, \mathcal{Z}_{n-1}$ of the same size class as $\mathcal{X}$; $\hat\theta$ over
the measurable maps from $\mathcal{Z}_0 \times \dots \times \mathcal{Z}_{n-1}$ to $\Theta$;
$M_Q^n(P)$ is the law of the transcript when the raw sample has law $P^n$, the product of $n$ copies
of $P$; and the integral is a lower Lebesgue integral, with values in $[0, \infty]$.

Source: introduced here, for the $\alpha$-private minimax risk of
[J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally private
estimation* (§2.1 and §2.3, Definition 2 and (6))][duchi2017minimax], which is stated there for
$\alpha > 0$, a semimetric $\rho$, a nondecreasing $\Phi$ with $\Phi(0) = 0$ and one output space
for all respondents. -/
noncomputable def ldpMinimaxRisk {Θ : Type w} [MeasurableSpace Θ] (𝔓 : Set (ProbabilityMeasure 𝒳))
    (θ : 𝔓 → Θ) (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (Z : ℕ → Type u) (_ : ∀ i, MeasurableSpace (Z i))
    (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) (_ : IsSequentialLDPChannel ε Q)
    (est : ((i : Fin n) → Z i) → Θ) (_ : Measurable est),
      ⨆ P : 𝔓, ∫⁻ z, (Φ (ρ (est z) (θ P)) : ℝ≥0∞) ∂transcriptLaw Q (P : ProbabilityMeasure 𝒳)

/-- **Non-interactive locally private minimax risk.** Let $\mathcal{X}$ be a measurable space,
$\mathcal{P}$ a set of probability measures on it, $\Theta$ a measurable space,
$\theta : \mathcal{P} \to \Theta$ a map, $\rho : \Theta \times \Theta \to [0, \infty)$ and
$\Phi : [0, \infty) \to [0, \infty)$ functions, $n$ a number of respondents and $\varepsilon$ a
real number. The non-interactive locally private minimax risk is

$$\mathfrak{M}_n^{\mathrm{ni}}\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) =
\inf_{Q} \inf_{\hat\theta} \sup_{P \in \mathcal{P}}
\int \Phi\bigl(\rho(\hat\theta(z), \theta(P))\bigr)\, dM_Q^n(P)(z),$$

where $Q$ ranges over the non-interactive $\varepsilon$-locally differentially private channels for
$n$ respondents, the sequentially interactive ones in which no kernel depends on the earlier
releases, with any measurable output spaces $\mathcal{Z}_0, \dots, \mathcal{Z}_{n-1}$ of the same
size class as $\mathcal{X}$; $\hat\theta$ over the measurable maps from
$\mathcal{Z}_0 \times \dots \times \mathcal{Z}_{n-1}$ to $\Theta$; $M_Q^n(P)$ is the law of the
transcript when the raw sample has law $P^n$, the product of $n$ copies of $P$; and the integral is
a lower Lebesgue integral, with values in $[0, \infty]$.

Source: introduced here, for the non-interactive private minimax risk that
[J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Minimax optimal procedures for locally private
estimation* (§4.2.1, Corollary 4; §2.3, Definition 2; §2.2, (4))][duchi2017minimax] bound, read
as their $\alpha$-private minimax risk of Definition 2, stated for $\alpha > 0$, a semimetric
$\rho$, a nondecreasing $\Phi$ with $\Phi(0) = 0$ and one output space for all respondents, over
the channels in which each $Z_i$ depends only on $X_i$, as in (4). -/
noncomputable def nonInteractiveLDPMinimaxRisk {Θ : Type w} [MeasurableSpace Θ]
    (𝔓 : Set (ProbabilityMeasure 𝒳)) (θ : 𝔓 → Θ) (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (Z : ℕ → Type u) (_ : ∀ i, MeasurableSpace (Z i))
    (Q : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) (_ : IsSequentialLDPChannel ε Q)
    (_ : IsNonInteractive Q) (est : ((i : Fin n) → Z i) → Θ) (_ : Measurable est),
      ⨆ P : 𝔓, ∫⁻ z, (Φ (ρ (est z) (θ P)) : ℝ≥0∞) ∂transcriptLaw Q (P : ProbabilityMeasure 𝒳)

/-- **Central differentially private minimax risk.** Let $\mathcal{X}$ be a measurable space,
$\mathcal{P}$ a set of probability measures on it, $\Theta$ a measurable space,
$\theta : \mathcal{P} \to \Theta$ a map, $\rho : \Theta \times \Theta \to [0, \infty)$ and
$\Phi : [0, \infty) \to [0, \infty)$ functions, $n$ a sample size, $\varepsilon$ a real number
and $\delta \in [0, \infty]$. Two samples $x, x' \in \mathcal{X}^n$ are neighbours when they
differ in at most one coordinate. The central $(\varepsilon, \delta)$-differentially private
minimax risk is

$$\inf_{M} \sup_{P \in \mathcal{P}} \int_{\mathcal{X}^n} \int_{\Theta}
\Phi\bigl(\rho(t, \theta(P))\bigr)\, dM(x)(t)\, dP^n(x),$$

where $M$ ranges over the Markov kernels from $\mathcal{X}^n$ to $\Theta$ with
$M(x)(S) \le e^{\varepsilon} M(x')(S) + \delta$ for all neighbours $x, x'$ and every measurable
$S \subseteq \Theta$, $P^n$ is the product of $n$ copies of $P$, and the integrals are lower
Lebesgue integrals, with values in $[0, \infty]$.

Source: introduced here, for the minimax risk with differential privacy constraint of
[T. T. Cai, Y. Wang and L. Zhang, *The cost of privacy: optimal rates of convergence for
parameter estimation with differential privacy* (§2.1, (2.1); §1, Definition 1)][cai2020cost],
which is stated there for $\Theta \subseteq \mathbb{R}^d$, $\rho$ the metric of a norm and an
increasing loss, over the $(\varepsilon, \delta)$-differentially private estimators, for data
sets that differ by one individual datum. -/
noncomputable def centralDPMinimaxRisk {Θ : Type w} [MeasurableSpace Θ]
    (𝔓 : Set (ProbabilityMeasure 𝒳)) (θ : 𝔓 → Θ) (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ)
    (ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (M : Kernel (Fin n → 𝒳) Θ) (_ : IsMarkovKernel M) (_ : DifferentiallyPrivate hammingAdj M ε δ),
    ⨆ P : 𝔓, ∫⁻ x, ∫⁻ t, (Φ (ρ t (θ P)) : ℝ≥0∞) ∂M x
      ∂Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure 𝒳) : Measure 𝒳)

end Cslib.Crypto.Privacy
