/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Simultaneous equations identification and the Hausman specification test

The Koopmans–Rubin–Leipnik rank and order conditions for identification of one structural
equation of a linear simultaneous equations model, and Hausman's theorem on the asymptotic law
of the difference between an efficient and a robust estimator.
-/

set_option autoImplicit false

namespace WantedExt.Economics.SimultaneousEquationsSpecificationWanted

open MeasureTheory ProbabilityTheory Filter Matrix

noncomputable section

-- A structure `(B, Γ, Σ)` of the linear simultaneous equations model `B y + Γ x = u` with `G`
-- endogenous and `K` exogenous variables: `B` nonsingular and the disturbance covariance `Σ`
-- positive definite.
private structure LinearSEM (G K : ℕ) where
  -- The `G × G` coefficient matrix of the endogenous variables.
  B : Matrix (Fin G) (Fin G) ℝ
  -- The `G × K` coefficient matrix of the exogenous variables.
  Γ : Matrix (Fin G) (Fin K) ℝ
  -- The disturbance covariance matrix.
  Sigma : Matrix (Fin G) (Fin G) ℝ
  -- `B` is nonsingular.
  det_B_ne_zero : B.det ≠ 0
  -- `Σ` is positive definite.
  posDef_Sigma : Sigma.PosDef

-- The structural coefficient matrix `A = [B Γ]`, whose row `i` collects the coefficients of
-- equation `i` on `(y, x)`.
private def LinearSEM.coef {G K : ℕ} (s : LinearSEM G K) : Matrix (Fin G) (Fin G ⊕ Fin K) ℝ :=
  Matrix.of fun i v => Sum.elim (s.B i) (s.Γ i) v

-- `(Π, Ω)` is the reduced form of `s`: `Π = -B⁻¹Γ` and `Ω = B⁻¹ΣB⁻ᵀ`, written without inverses
-- as `B Π = -Γ` and `B Ω Bᵀ = Σ`.
private def LinearSEM.IsReducedForm {G K : ℕ} (s : LinearSEM G K)
    (P : Matrix (Fin G) (Fin K) ℝ) (Ω : Matrix (Fin G) (Fin G) ℝ) : Prop :=
  s.B * P = -s.Γ ∧ s.B * Ω * s.Bᵀ = s.Sigma

-- Two structures are observationally equivalent when they have the same reduced form.
private def ObservationallyEquivalent {G K : ℕ} (s s' : LinearSEM G K) : Prop :=
  ∃ P Ω, s.IsReducedForm P Ω ∧ s'.IsReducedForm P Ω

-- Equation `i` of `s` is identified under the restrictions `a_i Φ = 0` and the normalization
-- `ν ⬝ᵥ a_i = 1`: every observationally equivalent structure whose row `i` satisfies both has
-- the same row `i`.
private def EquationIdentified {G K : ℕ} {ι : Type*} (s : LinearSEM G K) (i : Fin G)
    (Φ : Matrix (Fin G ⊕ Fin K) ι ℝ) (ν : Fin G ⊕ Fin K → ℝ) : Prop :=
  ∀ s' : LinearSEM G K, ObservationallyEquivalent s s' →
    Matrix.vecMul (s'.coef i) Φ = 0 → ν ⬝ᵥ s'.coef i = 1 → s'.coef i = s.coef i

-- The exclusion restriction matrix of an equation that includes the endogenous variables in
-- `S₁` and the exogenous variables in `T₁`: one standard basis column per excluded variable.
private def exclusionMatrix {G K : ℕ} (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K)) :
    Matrix (Fin G ⊕ Fin K) ({j : Fin G // j ∉ S₁} ⊕ {k : Fin K // k ∉ T₁}) ℝ :=
  Matrix.of fun v c => if v = Sum.map Subtype.val Subtype.val c then 1 else 0

-- The reduced-form block `Π₁₂`: rows of the included endogenous variables `S₁`, columns of
-- the excluded exogenous variables.
private def reducedFormBlock12 {G K : ℕ} (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K))
    (P : Matrix (Fin G) (Fin K) ℝ) : Matrix {j : Fin G // j ∈ S₁} {k : Fin K // k ∉ T₁} ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- **Koopmans–Rubin–Leipnik rank and order conditions for SEM identification.** Koopmans (1949) and
Koopmans, Rubin and Leipnik (1950, the identification section; both not read; unverified) state that
one equation of a linear simultaneous equations model with $G$ endogenous variables is identified by
linear restrictions on its coefficients exactly when a rank condition holds, and only if the order
condition holds that there are at least $G - 1$ independent restrictions; for exclusion restrictions
these take a reduced-form rank form and a counting form.

The statement to prove here: consider the
linear simultaneous equations model $B y_t + \Gamma x_t = u_t$ with $G$ endogenous and $K$
exogenous variables. A structure $(B, \Gamma, \Sigma)$ consists of a nonsingular real
$G \times G$ matrix $B$, a real $G \times K$ matrix $\Gamma$ and a positive definite
$G \times G$ disturbance covariance $\Sigma$; its coefficient matrix is the
$G \times (G + K)$ matrix $A = [\,B \;\; \Gamma\,]$ with rows $a_1, \dots, a_G$, and its
reduced form is the pair $(\Pi, \Omega)$ with $B \Pi = -\Gamma$ and
$B \Omega B^\top = \Sigma$, that is, $\Pi = -B^{-1}\Gamma$ and
$\Omega = B^{-1} \Sigma B^{-\top}$. Two structures are observationally equivalent when they
have the same reduced form. For a $(G + K) \times R$ restriction matrix $\Phi$ and a
normalization vector $\nu \in \mathbb{R}^{G+K}$, equation $i$ of a structure is identified
when every observationally equivalent structure whose $i$-th coefficient row $\tilde a_i$
satisfies $\tilde a_i \Phi = 0$ and $\nu^\top \tilde a_i = 1$ has $\tilde a_i = a_i$; no
restriction is placed on $\Sigma$ or on the other equations. For sets $S_1$ of included
endogenous and $T_1$ of included exogenous variables, with $G_1 = \lvert S_1 \rvert$ and
$K_1 = \lvert T_1 \rvert$, the exclusion matrix has one standard basis column for each
excluded variable, so that $a \Phi = 0$ says that every excluded coefficient of $a$ is zero,
and $\Pi_{12}$ is the submatrix of $\Pi$ with the rows in $S_1$ and the columns of the excluded
exogenous variables.

Fix a structure with coefficient matrix $A$, an equation $i$, a real $(G + K) \times R$
matrix $\Phi$ and $\nu \in \mathbb{R}^{G+K}$, and assume the normalization
$\nu^\top a_i = 1$. Then:
(1) if $\Phi$ has rank $R$ and $a_i \Phi = 0$, equation $i$ is identified if and only if
$\operatorname{rank}(A \Phi) = G - 1$ (rank condition);
(2) under the same assumptions, if equation $i$ is identified then $R \ge G - 1$
(order condition);
(3) for all $S_1$ and $T_1$ such that $a_i$ satisfies the exclusion restrictions of $S_1$ and
$T_1$, if equation $i$ is identified under these exclusions then $K - K_1 \ge G_1 - 1$;
(4) under the same exclusions, for every reduced form $(\Pi, \Omega)$ of the structure,
equation $i$ is identified under these exclusions if and only if
$\operatorname{rank}(\Pi_{12}) = G_1 - 1$.

Sources: Tjalling C. Koopmans, *Identification Problems in Economic Model Construction*,
Econometrica 17(2):125–144, 1949, https://doi.org/10.2307/1905689, the rank and order
criteria for identification of one equation by linear restrictions (not read; unverified).
Tjalling C. Koopmans, Herman Rubin and Roy B. Leipnik, *Measuring the Equation Systems of
Dynamic Economics*, in T. C. Koopmans (ed.), Statistical Inference in Dynamic Economic
Models, Cowles Commission Monograph 10, Wiley, 1950, the identification section and its
rank and order conditions (not read; unverified). -/
public theorem_wanted koopmans_rubin_leipnik_rank_order_conditions {G K R : ℕ}
    (s : LinearSEM G K) (i : Fin G) (Φ : Matrix (Fin G ⊕ Fin K) (Fin R) ℝ)
    (ν : Fin G ⊕ Fin K → ℝ) :
    ν ⬝ᵥ s.coef i = 1 →
      ((Φ.rank = R → Matrix.vecMul (s.coef i) Φ = 0 →
          ((EquationIdentified s i Φ ν ↔ (s.coef * Φ).rank = G - 1) ∧
            (EquationIdentified s i Φ ν → G - 1 ≤ R))) ∧
        ∀ (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K)),
          Matrix.vecMul (s.coef i) (exclusionMatrix S₁ T₁) = 0 →
            (EquationIdentified s i (exclusionMatrix S₁ T₁) ν →
              S₁.card - 1 ≤ K - T₁.card) ∧
            ∀ P Om, s.IsReducedForm P Om →
              (EquationIdentified s i (exclusionMatrix S₁ T₁) ν ↔
                (reducedFormBlock12 S₁ T₁ P).rank = S₁.card - 1))

-- Convergence in distribution of measurable `X n` to `μ`: `E f(X n) → ∫ f dμ` for every
-- bounded continuous `f`.
private def ConvergesInDistribution {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) (μ : Measure E) : Prop :=
  (∀ n, Measurable (X n)) ∧ ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (nhds (∫ x, f x ∂μ))

-- Convergence in probability: `P(|X n - c| ≥ ε) → 0` for every `ε > 0`.
private def TendstoInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - c|}) atTop (nhds 0)

-- `μ = N(0, V)` for positive semidefinite `V`: every linear form `x ↦ t ⬝ᵥ x` has law
-- `N(0, t ⬝ᵥ V t)`.
private def IsCenteredGaussian {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (V : Matrix ι ι ℝ) : Prop :=
  V.PosSemidef ∧ ∀ t : ι → ℝ, μ.map (fun x => t ⬝ᵥ x) = gaussianReal 0 (t ⬝ᵥ (V *ᵥ t)).toNNReal

-- `μ = χ²_r`: the law of `z ⬝ᵥ z` for `z ~ N(0, I_r)`.
private def IsChiSquared (μ : Measure ℝ) (r : ℕ) : Prop :=
  ∃ ν : Measure (Fin r → ℝ), IsCenteredGaussian ν (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    μ = ν.map (fun z => z ⬝ᵥ z)

-- The Hausman statistic `n q ⬝ᵥ W q` for the contrast `q` and weight matrix `W`.
private def hausmanStat {k : ℕ} (n : ℕ) (q : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (n : ℝ) * (q ⬝ᵥ (W *ᵥ q))

/-- **Hausman specification test asymptotic chi-square theorem.** Hausman (1978, Lemma 2.1,
Corollary 2.6 and Theorem 2.1; not read; unverified) states that when one of two consistent, jointly
asymptotically normal estimators is asymptotically efficient, it has zero asymptotic covariance with
the difference of the two, the difference has asymptotic covariance equal to the difference of their
asymptotic covariances, and the quadratic-form statistic built from the difference is asymptotically
chi-square with $k$ degrees of freedom.

The statement to prove here: let
$(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, $\beta \in \mathbb{R}^k$ a
parameter, $\hat\beta_{0,n}$ and $\hat\beta_{1,n}$ two sequences of measurable estimators in
$\mathbb{R}^k$, $\hat q_n = \hat\beta_{1,n} - \hat\beta_{0,n}$, and $V_0, V_1, C$ real
$k \times k$ matrices. A law $\mu$ on $\mathbb{R}^d$ is centered Gaussian with covariance $V$
when $V$ is symmetric positive semidefinite and every linear form $t^\top x$ has law
$\mathcal{N}(0, t^\top V t)$ under $\mu$; the chi-square law $\chi^2_r$ is the law of
$z^\top z$ for $z \sim \mathcal{N}(0, I_r)$; convergence in distribution of measurable random
vectors means convergence of the expectations of every bounded continuous function; and
convergence in probability to a constant $c$ means
$\mathbb{P}(\lvert X_n - c \rvert \ge \varepsilon) \to 0$ for every $\varepsilon > 0$. For a
square matrix $M$, $M^{-1}$ denotes its inverse when $M$ is nonsingular and the zero matrix
otherwise.

Assume:
(a) joint asymptotic normality, $\sqrt{n}\,(\hat\beta_{0,n} - \beta,\ \hat\beta_{1,n} - \beta)$
converges in distribution to a centered Gaussian law on $\mathbb{R}^{2k}$ with block
covariance $\begin{bmatrix} V_0 & C \\ C^\top & V_1 \end{bmatrix}$;
(b) asymptotic efficiency of $\hat\beta_0$: for every fixed $k \times k$ matrix $M$ and every
$k \times k$ matrix $W$, if $\sqrt{n}\,(\hat\beta_{0,n} + M \hat q_n - \beta)$ converges in
distribution to a centered Gaussian law with covariance $W$, then $W - V_0$ is positive
semidefinite.

Then $C = V_0$, and $\sqrt{n}\, \hat q_n$ converges in distribution to the centered Gaussian
law with covariance $V_1 - V_0$. Moreover, if $V_1 - V_0$ is nonsingular, then for all
sequences of random matrices $\hat V_{0,n}$ and $\hat V_{1,n}$ with measurable entries that
converge entrywise in probability to $V_0$ and $V_1$, the Hausman statistic
$H_n = n\, \hat q_n^\top (\hat V_{1,n} - \hat V_{0,n})^{-1} \hat q_n$, which is $0$ on the
event that $\hat V_{1,n} - \hat V_{0,n}$ is singular, converges in distribution to
$\chi^2_k$.

Source: J. A. Hausman, *Specification Tests in Econometrics*, Econometrica 46(6):1251–1271,
1978, https://doi.org/10.2307/1913827, Lemma 2.1 (zero asymptotic covariance), Corollary 2.6
(asymptotic variance of the contrast) and Theorem 2.1 (chi-square limit of the statistic)
(not read; unverified). -/
public theorem_wanted hausman_specification_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (β : Fin k → ℝ)
    (b0 b1 : ℕ → Ω → Fin k → ℝ) (V0 V1 C : Matrix (Fin k) (Fin k) ℝ) :
    (∀ n, Measurable (b0 n)) → (∀ n, Measurable (b1 n)) →
    (∃ ν, IsCenteredGaussian ν (Matrix.fromBlocks V0 C Cᵀ V1) ∧ ConvergesInDistribution P
      (fun n ω => Sum.elim (Real.sqrt n • (b0 n ω - β)) (Real.sqrt n • (b1 n ω - β))) ν) →
    (∀ (M W : Matrix (Fin k) (Fin k) ℝ) (ν : Measure (Fin k → ℝ)),
      IsCenteredGaussian ν W → ConvergesInDistribution P
        (fun n ω => Real.sqrt n • (b0 n ω + M *ᵥ (b1 n ω - b0 n ω) - β)) ν →
      (W - V0).PosSemidef) →
    C = V0 ∧
      (∃ ν, IsCenteredGaussian ν (V1 - V0) ∧
        ConvergesInDistribution P (fun n ω => Real.sqrt n • (b1 n ω - b0 n ω)) ν) ∧
      ((V1 - V0).det ≠ 0 → ∀ V0h V1h : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ,
        (∀ n a b, Measurable (fun ω => V0h n ω a b)) →
        (∀ n a b, Measurable (fun ω => V1h n ω a b)) →
        (∀ a b, TendstoInProbability P (fun n ω => V0h n ω a b) (V0 a b)) →
        (∀ a b, TendstoInProbability P (fun n ω => V1h n ω a b) (V1 a b)) →
        ∃ μ, IsChiSquared μ k ∧ ConvergesInDistribution P
          (fun n ω => hausmanStat n (b1 n ω - b0 n ω) (V1h n ω - V0h n ω)⁻¹) μ)

end

end WantedExt.Economics.SimultaneousEquationsSpecificationWanted
