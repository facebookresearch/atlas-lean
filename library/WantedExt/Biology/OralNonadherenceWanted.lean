/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.NonadherentBolusDosing
public import Mathlib.Data.Matrix.Mul

/-! # One-compartment oral nonadherence model

The drug concentration of the one-compartment model with first-order oral absorption and
elimination under doses `D f_n` at times `nτ`, its perfect-adherence profile and average, the
Markov adherence chain on dosing histories, the single- and double-dose protocols, the pullback
series of the large-time concentration, and the relative mean, error and maximal overshoot. The
adherence record, its memory windows, the independent Bernoulli law, and the stationary masses
and transitions of the independent case are those of the bolus model,
`WantedExt.Biology.NonadherentBolusDosingWanted`.
-/

@[expose] public section

namespace WantedExt.Biology.OralNonadherenceWanted

open MeasureTheory Filter
open scoped Topology
open WantedExt.Biology.NonadherentBolusDosingWanted

/-- **Concentration scale.** For dose size $D$, bioavailability $F$, distribution volume $V$,
absorption rate $k_a$ and elimination rate $k_e$, the (possibly negative) concentration scale
$\kappa = \frac{DF}{V} \frac{k_a}{k_a - k_e}$.

Source: E. D. Counterman and S. D. Lawley, "Designing drug regimens that mitigate nonadherence",
Bulletin of Mathematical Biology 84 (2022), 20, https://doi.org/10.1007/s11538-021-00976-3;
arXiv:2108.08358, Section 2.1, Eq. (7). -/
noncomputable def concentrationScale (D F V ka ke : ℝ) : ℝ :=
  D * F / V * (ka / (ka - ke))

/-- **Index of the last dose.** For a dosing interval $\tau$ and a time $t$, the index
$N(t) = \lfloor t / \tau \rfloor$ of the last dosing time $n\tau \le t$ (and $0$ when
$t / \tau < 0$), so that $N(t) + 1$ dosing times occur in $[0, t]$ for $t \ge 0$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.1, the definition of $N(t)$ after Eq. (7). -/
noncomputable def lastDoseIndex (τ t : ℝ) : ℕ :=
  ⌊t / τ⌋₊

/-- **Drug concentration.** For dose multipliers $f_0, f_1, \dots$ and a time $t \ge 0$, the
concentration
$c(t) = \kappa \sum_{n=0}^{N(t)} \bigl(e^{-k_e(t - n\tau)} - e^{-k_a(t - n\tau)}\bigr) f_n$
of the one-compartment model with first-order absorption and elimination, where
$\kappa = \frac{DF}{V}\frac{k_a}{k_a - k_e}$ is the concentration scale and
$N(t) = \lfloor t/\tau \rfloor$; with $f_n = 1$ for all $n$ it is the perfect-adherence
concentration.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2, Eqs. (6) and (10). -/
noncomputable def concentration (D F V ka ke τ : ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  concentrationScale D F V ka ke *
    ∑ n ∈ Finset.range (lastDoseIndex τ t + 1),
      (Real.exp (-ke * (t - n * τ)) - Real.exp (-ka * (t - n * τ))) * f n

/-- **Drug amount at the absorption site.** For dose multipliers $f_0, f_1, \dots$ and a time
$t \ge 0$, the amount $g(t) = DF \sum_{n=0}^{N(t)} e^{-k_a(t - n\tau)} f_n$ at the absorption
site after the doses $DF f_n$ taken at the times $n\tau \le t$, where $N(t) = \lfloor t/\tau
\rfloor$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2, Eqs. (4) and (9). -/
noncomputable def absorptionAmount (D F ka τ : ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  D * F * ∑ n ∈ Finset.range (lastDoseIndex τ t + 1), Real.exp (-ka * (t - n * τ)) * f n

/-- **Perfect-adherence profile.** For $t \in [0, \tau]$, the long-time periodic concentration
profile of perfect adherence,
$C^{\mathrm{perf}}(t) =
\kappa\bigl(\frac{\alpha^{t/\tau}}{1 - \alpha} - \frac{\beta^{t/\tau}}{1 - \beta}\bigr)$,
where $\kappa$ is the concentration scale, $\alpha = e^{-k_e\tau}$ and $\beta = e^{-k_a\tau}$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Eqs. (6) and (25). -/
noncomputable def perfectProfile (D F V ka ke τ t : ℝ) : ℝ :=
  concentrationScale D F V ka ke *
    (Real.exp (-ke * τ) ^ (t / τ) / (1 - Real.exp (-ke * τ)) -
      Real.exp (-ka * τ) ^ (t / τ) / (1 - Real.exp (-ka * τ)))

/-- **Time average.** The average $\frac{1}{T}\int_0^T h(t)\,dt$ of a function $h$ over
$[0, T]$. -/
noncomputable def timeAverage (h : ℝ → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0)..T, h t

/-- **Perfect-adherence average.** The long-time average
$C_0 = \lim_{T \to \infty} \frac{1}{T}\int_0^T c^{\mathrm{perf}}(t)\,dt$ of the
perfect-adherence concentration ($f_n = 1$ for all $n$); it is an unspecified real number when
the limit does not exist.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.3, Eq. (13). -/
noncomputable def perfectAverage (D F V ka ke τ : ℝ) : ℝ :=
  limUnder atTop (timeAverage (concentration D F V ka ke τ fun _ => 1))

/-- **Markov adherence chain.** Under the law `μ` of the bi-infinite adherence record
$\xi \in \{0, 1\}^{\mathbb Z}$, the history windows $X_n = (\xi_{n-m}, \dots, \xi_n)$ form a
stationary, irreducible, time-homogeneous Markov chain on $\{0, 1\}^{m+1}$ with transition
matrix $P$ and stationary distribution $\pi$: they form a history chain with masses $\pi$ and
transitions $P$ (measurable windows, a probability vector $\pi$ with $P^\top \pi = \pi$,
stochastic rows of $P$, marginals $\pi$ at every time, and the Markov factorization of every
consecutive cylinder), and for all states $x, y$ some power $P^k$ has a positive $(x, y)$
entry.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 3.1, Eqs. (17)–(20). -/
def IsAdherenceChain (m : ℕ) (μ : Measure Adherence) (π : MemoryState m → ℝ)
    (P : MemoryState m → MemoryState m → ℝ) : Prop :=
  historyChain (MemoryState m) μ (memoryHistory m) π P ∧
    ∀ x y : MemoryState m, ∃ k : ℕ, 0 < (Matrix.of P ^ k) x y

/-- **Dosing protocol.** A dosing protocol with memory $m$ is a nonnegative function
$f : \{0, 1\}^{m+1} \to [0, \infty)$ on the history windows; the dose multiplier at the $n$th
dosing time is $f(X_n)$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 3.1, Eq. (23). -/
def IsDosingProtocol (m : ℕ) (f : MemoryState m → ℝ) : Prop :=
  ∀ x, 0 ≤ f x

/-- **Single-dose protocol.** The protocol with memory $m = 0$ that takes $f_n = 1$ dose when
$\xi_n = 1$ and $f_n = 0$ when $\xi_n = 0$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.2, Eq. (11). -/
def singleDose : MemoryState 0 → ℝ :=
  fun x => if x 0 then 1 else 0

/-- **Double-dose protocol.** The protocol with memory $m = 1$, on windows
$(\xi_{n-1}, \xi_n)$, that takes $f_n = 0$ when $\xi_n = 0$, $f_n = 1$ when
$\xi_n = \xi_{n-1} = 1$, and $f_n = 2$ when $\xi_n = 1$ and $\xi_{n-1} = 0$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.2, Eq. (12). -/
def doubleDose : MemoryState 1 → ℝ :=
  fun x => if x 1 then if x 0 then 1 else 2 else 0

/-- **Dose multipliers of a protocol.** Along the adherence record $\xi$, the dose multipliers
$f_n = f(X_n)$, $n \ge 0$, of the protocol $f$ with memory $m$, where
$X_n = (\xi_{n-m}, \dots, \xi_n)$. -/
def doseSequence (m : ℕ) (f : MemoryState m → ℝ) (ξ : Adherence) (n : ℕ) : ℝ :=
  f (memoryHistory m ξ n)

/-- **Pullback series.** For a protocol $f$ with memory $m$, a ratio $r$ and the adherence
record $\xi$, the series $\sum_{n=0}^{\infty} r^n f(X_{-n})$, taken to be $0$ when it is not
summable; with $r = \alpha = e^{-k_e\tau}$ it is $A$ and with $r = \beta = e^{-k_a\tau}$ it is $B$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 3.2, Eq. (24). -/
noncomputable def pullback (m : ℕ) (f : MemoryState m → ℝ) (r : ℝ) (ξ : Adherence) : ℝ :=
  ∑' n : ℕ, r ^ n * f (memoryHistory m ξ (-(n : ℤ)))

/-- **Large-time concentration.** For $t \in [0, \tau]$, the concentration
$C(t) = \kappa\bigl(\alpha^{t/\tau} A - \beta^{t/\tau} B\bigr)$, where $\kappa$ is the
concentration scale, $\alpha = e^{-k_e\tau}$, $\beta = e^{-k_a\tau}$, and $A$ and $B$ are the
pullback series of the protocol $f$ with ratios $\alpha$ and $\beta$.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 3.2, Eq. (26). -/
noncomputable def limitConcentration (D F V ka ke τ : ℝ) (m : ℕ) (f : MemoryState m → ℝ)
    (ξ : Adherence) (t : ℝ) : ℝ :=
  concentrationScale D F V ka ke *
    (Real.exp (-ke * τ) ^ (t / τ) * pullback m f (Real.exp (-ke * τ)) ξ -
      Real.exp (-ka * τ) ^ (t / τ) * pullback m f (Real.exp (-ka * τ)) ξ)

/-- **Large-time exposure.** The area $\mathrm{AUC} = \int_0^\tau C(t)\,dt$ under the large-time
concentration $C$ over one dosing interval. -/
noncomputable def limitExposure (D F V ka ke τ : ℝ) (m : ℕ) (f : MemoryState m → ℝ)
    (ξ : Adherence) : ℝ :=
  ∫ t in (0)..τ, limitConcentration D F V ka ke τ m f ξ t

/-- **Relative mean.** Along the adherence record $\xi$, the long-time average concentration
relative to the perfect-adherence average $C_0$,
$\mu = \frac{1}{C_0}\lim_{T \to \infty}\frac{1}{T}\int_0^T c(t)\,dt$, where $c$ is the
concentration under the dose multipliers $f_n = f(X_n)$; the limit is an unspecified real number
when it does not exist.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.3, Eq. (14). -/
noncomputable def relativeMean (D F V ka ke τ : ℝ) (m : ℕ) (f : MemoryState m → ℝ)
    (ξ : Adherence) : ℝ :=
  (perfectAverage D F V ka ke τ)⁻¹ *
    limUnder atTop (timeAverage (concentration D F V ka ke τ (doseSequence m f ξ)))

/-- **Relative error.** Along the adherence record $\xi$, the relative root-mean-square error
$\varepsilon = \frac{1}{C_0}\sqrt{\lim_{T \to \infty}\frac{1}{T}\int_0^T (c(t) - C_0)^2\,dt}$,
where $c$ is the concentration under the dose multipliers $f_n = f(X_n)$ and $C_0$ the
perfect-adherence average; the limit is an unspecified real number when it does not exist.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.3, Eq. (15). -/
noncomputable def relativeError (D F V ka ke τ : ℝ) (m : ℕ) (f : MemoryState m → ℝ)
    (ξ : Adherence) : ℝ :=
  (perfectAverage D F V ka ke τ)⁻¹ *
    Real.sqrt (limUnder atTop (timeAverage fun t =>
      (concentration D F V ka ke τ (doseSequence m f ξ) t - perfectAverage D F V ka ke τ) ^ 2))

/-- **Maximal relative overshoot.** For the protocol $f$, the overshoot
$\theta = \frac{1}{C_0}\bigl(\sup_{t \ge 0,\, \xi} c(t) - C_0\bigr)$, the supremum over all times
$t \ge 0$ and all deterministic adherence records $\xi \in \{0, 1\}^{\mathbb Z}$ of the
concentration under the dose multipliers $f_n = f(X_n)$, where $C_0$ is the perfect-adherence
average; the supremum is taken in the reals, and is $0$ for an unbounded family.

Source: E. D. Counterman and S. D. Lawley, Bull. Math. Biol. 84 (2022), 20; arXiv:2108.08358,
Section 2.3, Eq. (16). -/
noncomputable def maxOvershoot (D F V ka ke τ : ℝ) (m : ℕ) (f : MemoryState m → ℝ) : ℝ :=
  (perfectAverage D F V ka ke τ)⁻¹ *
    ((⨆ q : Adherence × Set.Ici (0 : ℝ),
        concentration D F V ka ke τ (doseSequence m f q.1) q.2) -
      perfectAverage D F V ka ke τ)

/-- **One-compartment oral nonadherence model.** Let $D > 0$, $F \in (0, 1]$, $V > 0$,
$k_a > 0$, $k_e > 0$ with $k_a \ne k_e$, and $\tau > 0$, and put $\alpha = e^{-k_e\tau}$ and
$\beta = e^{-k_a\tau}$. Then:

* $\alpha, \beta \in (0, 1)$.
* For any dose multipliers $f_0, f_1, \dots$, the concentration
  $c(t) = \kappa \sum_{n=0}^{N(t)} (e^{-k_e(t - n\tau)} - e^{-k_a(t - n\tau)}) f_n$ and the
  absorption-site amount $g(t) = DF \sum_{n=0}^{N(t)} e^{-k_a(t - n\tau)} f_n$ solve the
  impulsively forced system $\frac{dg}{dt} = -k_a g + I(t)$,
  $\frac{dc}{dt} = k_a \frac{g}{V} - k_e c$ with $I(t) = DF \sum_{n \ge 0}
  \delta(t - n\tau) f_n$, in the following sense: $c(0) = 0$ and $g(0) = DF f_0$; at every
  $t \ge 0$ that is not a dosing time $n\tau$, $g'(t) = -k_a g(t)$ and
  $c'(t) = k_a g(t)/V - k_e c(t)$; $c$ is continuous on $[0, \infty)$; $g$ is right-continuous
  at every dosing time $n\tau$, and its left limit at $n\tau$, $n \ge 1$, is $g(n\tau) - DF f_n$.
* Under perfect adherence ($f_n = 1$ for all $n$), $c^{\mathrm{perf}}(N\tau + t)$ tends to
  $C^{\mathrm{perf}}(t) =
  \kappa(\frac{\alpha^{t/\tau}}{1 - \alpha} - \frac{\beta^{t/\tau}}{1 - \beta})$ as
  $N \to \infty$ for every $t \in [0, \tau]$, and
  $\frac{1}{T}\int_0^T c^{\mathrm{perf}}(t)\,dt$ tends to $\frac{DF}{V k_e \tau}$ as
  $T \to \infty$, so that the perfect-adherence average is $C_0 = \frac{DF}{V k_e \tau}$.
* If $\xi_n$, $n \in \mathbb Z$, are independent Bernoulli($p$) with $p \in (0, 1)$, the history
  windows $X_n = (\xi_{n-m}, \dots, \xi_n)$ form, for every $m \ge 0$, a Markov adherence chain
  with $\pi(x) = p^{s(x)}(1 - p)^{m + 1 - s(x)}$, where $s(x)$ is the number of ones in $x$, and
  $P(x, y) = p$ if $y_0 = 1$ and $1 - p$ if $y_0 = 0$ whenever $x$ shifted by one step agrees
  with $y$ (that is, $(x_{-m+1}, \dots, x_0) = (y_{-m}, \dots, y_{-1})$), and $P(x, y) = 0$
  otherwise.

Source: E. D. Counterman and S. D. Lawley, "Designing drug regimens that mitigate nonadherence",
Bulletin of Mathematical Biology 84 (2022), 20, https://doi.org/10.1007/s11538-021-00976-3;
arXiv:2108.08358, Section 2, Eqs. (3)–(10) and (13), and Section 3.1, Eqs. (21)–(22). -/
public theorem_wanted oral_nonadherence_model (D F V ka ke τ : ℝ) (hD : 0 < D) (hF : 0 < F)
    (hF₁ : F ≤ 1) (hV : 0 < V) (hka : 0 < ka) (hke : 0 < ke) (hk : ka ≠ ke) (hτ : 0 < τ) :
    let α := Real.exp (-ke * τ)
    let β := Real.exp (-ka * τ)
    (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1) ∧
    (∀ f : ℕ → ℝ,
      concentration D F V ka ke τ f 0 = 0 ∧
      absorptionAmount D F ka τ f 0 = D * F * f 0 ∧
      (∀ t : ℝ, 0 ≤ t → (∀ n : ℕ, t ≠ n * τ) →
        HasDerivAt (absorptionAmount D F ka τ f) (-ka * absorptionAmount D F ka τ f t) t ∧
        HasDerivAt (concentration D F V ka ke τ f)
          (ka * absorptionAmount D F ka τ f t / V - ke * concentration D F V ka ke τ f t) t) ∧
      ContinuousOn (concentration D F V ka ke τ f) (Set.Ici 0) ∧
      (∀ n : ℕ, ContinuousWithinAt (absorptionAmount D F ka τ f) (Set.Ici (n * τ)) (n * τ)) ∧
      (∀ n : ℕ, 0 < n → Tendsto (absorptionAmount D F ka τ f) (𝓝[<] (n * τ))
        (𝓝 (absorptionAmount D F ka τ f (n * τ) - D * F * f n)))) ∧
    (∀ t ∈ Set.Icc 0 τ, Tendsto (fun N : ℕ => concentration D F V ka ke τ (fun _ => 1) (N * τ + t))
      atTop (𝓝 (perfectProfile D F V ka ke τ t))) ∧
    Tendsto (timeAverage (concentration D F V ka ke τ fun _ => 1)) atTop
      (𝓝 (D * F / (V * ke * τ))) ∧
    perfectAverage D F V ka ke τ = D * F / (V * ke * τ) ∧
    (∀ (p : unitInterval) (m : ℕ), 0 < (p : ℝ) → (p : ℝ) < 1 →
      IsAdherenceChain m (adherenceLaw p) (memoryMass (p : ℝ) m) (memoryTransition (p : ℝ) m))

end WantedExt.Biology.OralNonadherenceWanted
