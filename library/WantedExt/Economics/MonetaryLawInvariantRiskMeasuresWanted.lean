/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convex and law-invariant risk measures

The Föllmer–Schied dual representations of convex risk measures, Kusuoka's representation of
law-invariant coherent risk measures, its comonotonic case, and the automatic Fatou property of
law-invariant convex risk measures.
-/

set_option autoImplicit false

namespace WantedExt.Economics.MonetaryLawInvariantRiskMeasuresWanted

open MeasureTheory

-- `X` is bounded and measurable: `Measurable X` and `|X ω| ≤ C` for some `C`.
private def IsBoundedMeasurable {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ C : ℝ, ∀ ω, |X ω| ≤ C

-- A convex risk measure on bounded measurable functions: monotone (decreasing), cash invariant
-- and convex.
private structure IsConvexRiskMeasure {Ω : Type*} [MeasurableSpace Ω] (ρ : (Ω → ℝ) → ℝ) :
    Prop where
  monotone : ∀ X Y, IsBoundedMeasurable X → IsBoundedMeasurable Y → (∀ ω, X ω ≤ Y ω) →
    ρ Y ≤ ρ X
  cash : ∀ X, IsBoundedMeasurable X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X - m
  convex : ∀ X Y, IsBoundedMeasurable X → IsBoundedMeasurable Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ρ (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * ρ X + (1 - l) * ρ Y

-- A nonnegative set function with total mass one, additive on disjoint measurable sets.
private structure FinAddProb (Ω : Type*) [MeasurableSpace Ω] where
  toFun : Set Ω → ℝ
  nonneg : ∀ A, 0 ≤ toFun A
  univ_eq : toFun Set.univ = 1
  additive : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
    toFun (A ∪ B) = toFun A + toFun B

-- The integral against a finitely additive `Q`: the supremum of the lower sums
-- `∑ i, (inf X on A i) Q (A i)` over finite measurable partitions `A` of `Ω`.
private noncomputable def faIntegral {Ω : Type*} [MeasurableSpace Ω] (Q : FinAddProb Ω)
    (X : Ω → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (n : ℕ) (A : Fin n → Set Ω), (∀ i, MeasurableSet (A i)) ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ ∧
    s = ∑ i, sInf (X '' A i) * Q.toFun (A i)}

/-- **Finitely additive representation of convex risk measures.** Föllmer and Schied (*Stochastic
Finance*, 3rd ed., 2011, Section 4.2, Theorem 4.16; not read; unverified) state that every convex
risk measure on bounded measurable functions is the maximum, over finitely additive probabilities
$Q$, of $E_Q[-X]-\alpha_{\min}(Q)$, and that $\alpha_{\min}$ is the least penalty function
representing it. The statement to prove here: let $(\Omega,\mathcal{F})$ be a measurable space and
let $\mathcal{X}$ be the set of measurable functions $X\colon\Omega\to\mathbb{R}$ with
$\sup_{\omega}|X(\omega)|\lt\infty$. Let $\rho$ be a real-valued function on real functions on
$\Omega$ that is a convex risk measure on $\mathcal{X}$: for all $X,Y\in\mathcal{X}$, $X\le Y$
pointwise implies $\rho(Y)\le\rho(X)$; $\rho(X+m)=\rho(X)-m$ for every $m\in\mathbb{R}$; and
$\rho(\lambda X+(1-\lambda)Y)\le\lambda\rho(X)+(1-\lambda)\rho(Y)$ for every
$\lambda\in[0,1]$. Let $\mathcal{M}_{1,f}$ be the set of functions $Q$ from subsets of $\Omega$
to $\mathbb{R}$ with $Q\ge 0$, $Q(\Omega)=1$ and $Q(A\cup B)=Q(A)+Q(B)$ for disjoint
$A,B\in\mathcal{F}$. For $Q\in\mathcal{M}_{1,f}$ and $X\colon\Omega\to\mathbb{R}$ let $E_Q[X]$ be
the supremum, over all partitions of $\Omega$ into finitely many sets $A_1,\dots,A_n\in\mathcal{F}$,
of $\sum_{i=1}^n\bigl(\inf_{A_i}X\bigr)\,Q(A_i)$. Write
$\mathcal{A}_\rho=\{Y\in\mathcal{X}:\rho(Y)\le 0\}$ for the acceptance set. Then:

1. for every $X\in\mathcal{X}$, every $Q\in\mathcal{M}_{1,f}$ and every $Y\in\mathcal{A}_\rho$,
   $E_Q[-X]-E_Q[-Y]\le\rho(X)$, and some $Q\in\mathcal{M}_{1,f}$ satisfies
   $E_Q[-Y]\le E_Q[-X]-\rho(X)$ for every $Y\in\mathcal{A}_\rho$; together these say
   $\rho(X)=\max_{Q\in\mathcal{M}_{1,f}}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr)$ with
   $\alpha_{\min}(Q)=\sup_{Y\in\mathcal{A}_\rho}E_Q[-Y]$, the maximum being attained;
2. if $\alpha\colon\mathcal{M}_{1,f}\to\mathbb{R}\cup\{+\infty\}$ is such that, for every
   $X\in\mathcal{X}$, $E_Q[-X]-\alpha(Q)\le\rho(X)$ for every $Q$ with $\alpha(Q)\lt\infty$, and for
   every $\varepsilon\gt 0$ some $Q$ with $\alpha(Q)\lt\infty$ has
   $\rho(X)-\varepsilon\lt E_Q[-X]-\alpha(Q)$ (so that
   $\rho(X)=\sup_{Q}\bigl(E_Q[-X]-\alpha(Q)\bigr)$), then $E_Q[-Y]\le\alpha(Q)$ for every
   $Q\in\mathcal{M}_{1,f}$ and every $Y\in\mathcal{A}_\rho$, that is, $\alpha\ge\alpha_{\min}$.

Source: Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete
Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.2 (Robust representation of
convex risk measures, pp. 186–198): Theorem 4.16 for the representation in clause 1, and
Section 4.2 for the minimality of the penalty in clause 2 (not read; unverified).
-/
public theorem_wanted follmerSchied_finitelyAdditive_representation {Ω : Type*}
    [MeasurableSpace Ω] (ρ : (Ω → ℝ) → ℝ) (hρ : IsConvexRiskMeasure ρ) :
    (∀ X, IsBoundedMeasurable X →
      (∀ (Q : FinAddProb Ω) (Y : Ω → ℝ), IsBoundedMeasurable Y → ρ Y ≤ 0 →
        faIntegral Q (fun ω => -X ω) - faIntegral Q (fun ω => -Y ω) ≤ ρ X) ∧
      ∃ Q : FinAddProb Ω, ∀ Y, IsBoundedMeasurable Y → ρ Y ≤ 0 →
        faIntegral Q (fun ω => -Y ω) ≤ faIntegral Q (fun ω => -X ω) - ρ X) ∧
    ∀ α : FinAddProb Ω → WithTop ℝ,
      (∀ X, IsBoundedMeasurable X →
        (∀ (Q : FinAddProb Ω) (a : ℝ), α Q = (a : WithTop ℝ) →
          faIntegral Q (fun ω => -X ω) - a ≤ ρ X) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (Q : FinAddProb Ω) (a : ℝ), α Q = (a : WithTop ℝ) ∧
          ρ X - ε < faIntegral Q (fun ω => -X ω) - a) →
      ∀ (Q : FinAddProb Ω) (Y : Ω → ℝ), IsBoundedMeasurable Y → ρ Y ≤ 0 →
        ((faIntegral Q (fun ω => -Y ω) : ℝ) : WithTop ℝ) ≤ α Q

-- `X` represents an element of `L∞(P)`: measurable and `|X| ≤ C` `P`-a.s.
private def IsEssBounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ C

-- A convex risk measure on `L∞(P)`: invariant under `P`-a.s. equality, monotone for the a.s.
-- order, cash invariant and convex.
private structure IsConvexRiskMeasureOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop where
  congr : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → X =ᵐ[P] Y → ρ X = ρ Y
  monotone : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → (∀ᵐ ω ∂P, X ω ≤ Y ω) →
    ρ Y ≤ ρ X
  cash : ∀ X, IsEssBounded P X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X - m
  convex : ∀ X Y, IsEssBounded P X → IsEssBounded P Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ρ (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * ρ X + (1 - l) * ρ Y

-- Fatou property: `ρ X ≤ liminf ρ (X n)` for uniformly a.s. bounded `X n → X` a.s., stated as
-- `c < ρ X → eventually c < ρ (X n)`.
private def HasFatouProperty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (Xs : ℕ → Ω → ℝ) (X : Ω → ℝ) (C : ℝ), (∀ n, IsEssBounded P (Xs n)) → IsEssBounded P X →
    (∀ n, ∀ᵐ ω ∂P, |Xs n ω| ≤ C) →
    (∀ᵐ ω ∂P, Filter.Tendsto (fun n => Xs n ω) Filter.atTop (nhds (X ω))) →
    ∀ c : ℝ, c < ρ X → ∀ᶠ n in Filter.atTop, c < ρ (Xs n)

-- Continuity from above: `X n ↓ X` a.s. gives `ρ (X n) → ρ X`.
private def IsContinuousFromAbove {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (Xs : ℕ → Ω → ℝ) (X : Ω → ℝ), (∀ n, IsEssBounded P (Xs n)) → IsEssBounded P X →
    (∀ᵐ ω ∂P, Antitone (fun n => Xs n ω) ∧
      Filter.Tendsto (fun n => Xs n ω) Filter.atTop (nhds (X ω))) →
    Filter.Tendsto (fun n => ρ (Xs n)) Filter.atTop (nhds (ρ X))

-- The acceptance set `{X | ρ X ≤ 0}` is weak* closed in `L∞(P)`: each `X` outside it has a
-- `σ(L∞, L¹)` neighbourhood `{Y | |E[f i (Y - X)]| < ε}` disjoint from it.
private def IsWeakStarClosedAcceptance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X → 0 < ρ X → ∃ (k : ℕ) (f : Fin k → Ω → ℝ) (ε : ℝ), 0 < ε ∧
    (∀ i, Integrable (f i) P) ∧ ∀ Y, IsEssBounded P Y →
      (∀ i, |∫ ω, f i ω * (Y ω - X ω) ∂P| < ε) → 0 < ρ Y

-- `ρ X = sup_{Q ≪ P} (E_Q[-X] - α_min Q)` over probability measures `Q ≪ P`, where
-- `α_min Q = sup_{ρ Y ≤ 0} E_Q[-Y]`.
private def IsRepresentedByAbsCont {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X →
    (∀ Q : Measure Ω, IsProbabilityMeasure Q → Q.AbsolutelyContinuous P →
      ∀ Y, IsEssBounded P Y → ρ Y ≤ 0 →
        ∫ ω, -X ω ∂Q - ∫ ω, -Y ω ∂Q ≤ ρ X) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q.AbsolutelyContinuous P ∧
      ∀ Y, IsEssBounded P Y → ρ Y ≤ 0 → ∫ ω, -Y ω ∂Q ≤ ∫ ω, -X ω ∂Q - ρ X + ε

/-- **Robust representation of convex risk measures under the Fatou property.** Föllmer and Schied
(*Stochastic Finance*, 3rd ed., 2011, Section 4.3; not read; unverified) state that, for a convex
risk measure on $L^\infty$, the Fatou property, continuity from above, weak* closedness of the
acceptance set and a representation by probability measures absolutely continuous with respect to
$P$ are equivalent. The statement to prove here: let $(\Omega,\mathcal{F},P)$ be a probability space
and let $L^\infty$ be the set of measurable functions $X\colon\Omega\to\mathbb{R}$ with $|X|\le C$
$P$-almost surely for some constant $C$. Let $\rho$ be a real-valued function on real functions on
$\Omega$ that is a convex risk measure on $L^\infty$: for all $X,Y\in L^\infty$, $X=Y$ almost surely
implies $\rho(X)=\rho(Y)$; $X\le Y$ almost surely implies $\rho(Y)\le\rho(X)$; $\rho(X+m)=\rho(X)-m$
for every $m\in\mathbb{R}$; and $\rho(\lambda X+(1-\lambda)Y)\le\lambda\rho(X)+(1-\lambda)\rho(Y)$
for every $\lambda\in[0,1]$. Then the following are equivalent:

1. (Fatou property) whenever $X_1,X_2,\dots$ and $X$ lie in $L^\infty$, $|X_n|\le C$ almost surely
   for every $n$ with one constant $C$, and $X_n\to X$ almost surely, every real $c\lt\rho(X)$
   satisfies $c\lt\rho(X_n)$ for all sufficiently large $n$, that is,
   $\rho(X)\le\liminf_n\rho(X_n)$;
2. (continuity from above) whenever $X_1,X_2,\dots$ and $X$ lie in $L^\infty$ and almost surely
   $(X_n)$ is decreasing with limit $X$, $\rho(X_n)\to\rho(X)$;
3. (weak* closed acceptance set) for every $X\in L^\infty$ with $\rho(X)\gt 0$ there are
   finitely many $P$-integrable functions $f_1,\dots,f_k$ and $\varepsilon\gt 0$ such that every
   $Y\in L^\infty$ with $\bigl|E_P[f_i\,(Y-X)]\bigr|\lt\varepsilon$ for all $i$ has
   $\rho(Y)\gt 0$;
4. (representation by measures absolutely continuous with respect to $P$) for every
   $X\in L^\infty$: every probability measure $Q\ll P$ and every $Y\in L^\infty$ with
   $\rho(Y)\le 0$ satisfy $E_Q[-X]-E_Q[-Y]\le\rho(X)$, and for every $\varepsilon\gt 0$ some
   probability measure $Q\ll P$ satisfies $E_Q[-Y]\le E_Q[-X]-\rho(X)+\varepsilon$ for every
   $Y\in L^\infty$ with $\rho(Y)\le 0$; together these say
   $\rho(X)=\sup_{Q\ll P}\bigl(E_Q[-X]-\alpha_{\min}(Q)\bigr)$ with
   $\alpha_{\min}(Q)=\sup\{E_Q[-Y]:Y\in L^\infty,\ \rho(Y)\le 0\}$.

Source: Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete
Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.3 (Convex risk measures on
$L^\infty$, pp. 199–206), for the equivalence of conditions 1 to 4 (not read; unverified).
-/
public theorem_wanted follmerSchied_linfty_representation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : (Ω → ℝ) → ℝ)
    (hρ : IsConvexRiskMeasureOn P ρ) :
    List.TFAE [HasFatouProperty P ρ, IsContinuousFromAbove P ρ, IsWeakStarClosedAcceptance P ρ,
      IsRepresentedByAbsCont P ρ]

-- Upper quantile `q⁺_X(γ) = inf {x | γ < P (X ≤ x)}`.
private noncomputable def upperQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (γ : ℝ) : ℝ :=
  sInf {x : ℝ | γ < (P {ω | X ω ≤ x}).toReal}

-- Essential infimum `ess inf X = sup {c | c ≤ X a.s.}`.
private noncomputable def essInfimum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  sSup {c : ℝ | ∀ᵐ ω ∂P, c ≤ X ω}

-- Average value at risk: `(1/λ) ∫_(0,λ] -q⁺_X(γ) dγ` for `λ ≠ 0`, and `-ess inf X` at `λ = 0`.
private noncomputable def avar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (l : ℝ)
    (X : Ω → ℝ) : ℝ :=
  if l = 0 then -essInfimum P X else
    (1 / l) * ∫ γ, -upperQuantile P X γ ∂((volume : Measure ℝ).restrict (Set.Ioc 0 l))

-- `ρ` is positively homogeneous, `ρ (c X) = c ρ X` for `c ≥ 0`.
private def IsPositivelyHomogeneous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X, IsEssBounded P X → ∀ c : ℝ, 0 ≤ c → ρ (fun ω => c * X ω) = c * ρ X

-- `ρ` is law invariant: `ρ X = ρ Y` when `X` and `Y` have the same law under `P`.
private def IsLawInvariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y, IsEssBounded P X → IsEssBounded P Y → P.map X = P.map Y → ρ X = ρ Y

-- `ρ` is comonotonic: `ρ (X + Y) = ρ X + ρ Y` whenever
-- `(X ω - X ω') (Y ω - Y ω') ≥ 0` for all `ω, ω'`.
private def IsComonotonic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y, IsEssBounded P X → IsEssBounded P Y →
    (∀ ω ω', 0 ≤ (X ω - X ω') * (Y ω - Y ω')) → ρ (fun ω => X ω + Y ω) = ρ X + ρ Y

-- `P` is atomless: every measurable `s` with `0 < P s` contains a measurable `t` with
-- `0 < P t < P s`.
private def IsAtomlessMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ s, MeasurableSet s → 0 < P s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < P t ∧ P t < P s

/-- **Kusuoka representation of law-invariant coherent risk measures.** Kusuoka (2001, Theorem 4;
not read; unverified) states that the law-invariant coherent risk measures with the Fatou property
are exactly the suprema, over a set of mixing probability measures, of mixtures of average value at
risk. The statement to prove here: let $(\Omega,\mathcal{F},P)$ be an atomless probability space:
every $A\in\mathcal{F}$ with $P(A)\gt 0$ contains some $B\in\mathcal{F}$ with $0\lt P(B)\lt P(A)$.
Let $L^\infty$ be the set of measurable functions $X\colon\Omega\to\mathbb{R}$ with $|X|\le C$
$P$-almost surely for some constant $C$. For a real-valued function $\rho$ on real functions on
$\Omega$ consider the following properties, each required for all $X,Y\in L^\infty$:

- convex risk measure: $X=Y$ almost surely implies $\rho(X)=\rho(Y)$; $X\le Y$ almost surely
  implies $\rho(Y)\le\rho(X)$; $\rho(X+m)=\rho(X)-m$ for $m\in\mathbb{R}$; and
  $\rho(\lambda X+(1-\lambda)Y)\le\lambda\rho(X)+(1-\lambda)\rho(Y)$ for $\lambda\in[0,1]$;
- positive homogeneity: $\rho(cX)=c\,\rho(X)$ for $c\ge 0$;
- law invariance: $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same distribution under $P$;
- Fatou property: whenever $X_1,X_2,\dots$ and $X$ lie in $L^\infty$, $|X_n|\le C$ almost surely
  for every $n$ with one constant $C$, and $X_n\to X$ almost surely, every real $c\lt\rho(X)$
  satisfies $c\lt\rho(X_n)$ for all sufficiently large $n$.

For $X\in L^\infty$ let $q_X^+(\gamma)=\inf\{x\in\mathbb{R}:P(X\le x)\gt\gamma\}$ be the upper
quantile function, let
$\operatorname{ess\,inf}X=\sup\{c\in\mathbb{R}:c\le X\text{ almost surely}\}$,
and define the average value at risk by
$\mathrm{AVaR}_\lambda(X)=\frac{1}{\lambda}\int_{(0,\lambda]}\bigl(-q_X^+(\gamma)\bigr)\,d\gamma$
for
$\lambda\in(0,1]$ and $\mathrm{AVaR}_0(X)=-\operatorname{ess\,inf}X$.

Then $\rho$ is a positively homogeneous, law-invariant convex risk measure with the Fatou
property if and only if there is a nonempty set $\mathcal{M}$ of probability measures $\mu$ on
$\mathbb{R}$, each with $\mu((0,1])=1$, such that
$\rho(X)=\sup_{\mu\in\mathcal{M}}\int\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda)$ for every
$X\in L^\infty$.

Sources:
- Shigeo Kusuoka, *On law invariant coherent risk measures*, in Advances in Mathematical
  Economics, Vol. 3, Springer, 2001, pp. 83–95, https://doi.org/10.1007/978-4-431-67891-5_4,
  Theorem 4, for the representation (not read; unverified).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*,
  3rd revised and extended ed., de Gruyter, 2011, Theorem 4.62, for the representation of
  law-invariant convex risk measures that are continuous from above, whose coherent case is this
  statement (not read; unverified).
-/
public theorem_wanted kusuoka_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomlessMeasure P) (ρ : (Ω → ℝ) → ℝ) :
    (IsConvexRiskMeasureOn P ρ ∧ IsPositivelyHomogeneous P ρ ∧ IsLawInvariant P ρ ∧
        HasFatouProperty P ρ) ↔
      ∃ M : Set (Measure ℝ), M.Nonempty ∧
        (∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc 0 1) = 1) ∧
        ∀ X, IsEssBounded P X → ρ X = sSup ((fun μ => ∫ l, avar P l X ∂μ) '' M)

/-- **Comonotonic law-invariant risk measures as mixtures of average value at risk.** Föllmer and
Schied (*Stochastic Finance*, 3rd ed., 2011, Section 4.7; not read; unverified) state that, on an
atomless probability space, the comonotonic law-invariant coherent risk measures are exactly the
mixtures of average value at risk. The statement to prove here: let $(\Omega,\mathcal{F},P)$ be an
atomless probability space: every $A\in\mathcal{F}$ with $P(A)\gt 0$ contains some $B\in\mathcal{F}$
with $0\lt P(B)\lt P(A)$. Let $L^\infty$ be the set of measurable functions
$X\colon\Omega\to\mathbb{R}$ with $|X|\le C$ $P$-almost surely for some constant $C$. Let $\rho$ be
a real-valued function on real functions on $\Omega$ with the following properties, each required
for all $X,Y\in L^\infty$:

- convex risk measure: $X=Y$ almost surely implies $\rho(X)=\rho(Y)$; $X\le Y$ almost surely
  implies $\rho(Y)\le\rho(X)$; $\rho(X+m)=\rho(X)-m$ for $m\in\mathbb{R}$; and
  $\rho(\lambda X+(1-\lambda)Y)\le\lambda\rho(X)+(1-\lambda)\rho(Y)$ for $\lambda\in[0,1]$;
- positive homogeneity: $\rho(cX)=c\,\rho(X)$ for $c\ge 0$;
- law invariance: $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same distribution under $P$;
- Fatou property: whenever $X_1,X_2,\dots$ and $X$ lie in $L^\infty$, $|X_n|\le C$ almost surely
  for every $n$ with one constant $C$, and $X_n\to X$ almost surely, every real $c\lt\rho(X)$
  satisfies $c\lt\rho(X_n)$ for all sufficiently large $n$.

Call $\rho$ comonotonic if $\rho(X+Y)=\rho(X)+\rho(Y)$ for all $X,Y\in L^\infty$ with
$\bigl(X(\omega)-X(\omega')\bigr)\bigl(Y(\omega)-Y(\omega')\bigr)\ge 0$ for all
$\omega,\omega'\in\Omega$. For $X\in L^\infty$ let
$q_X^+(\gamma)=\inf\{x\in\mathbb{R}:P(X\le x)\gt\gamma\}$, let
$\operatorname{ess\,inf}X=\sup\{c\in\mathbb{R}:c\le X\text{ almost surely}\}$, and let
$\mathrm{AVaR}_\lambda(X)=\frac{1}{\lambda}\int_{(0,\lambda]}\bigl(-q_X^+(\gamma)\bigr)\,d\gamma$
for
$\lambda\in(0,1]$ and $\mathrm{AVaR}_0(X)=-\operatorname{ess\,inf}X$.

Then $\rho$ is comonotonic if and only if there is a probability measure $\mu$ on $\mathbb{R}$
with $\mu([0,1])=1$ such that $\rho(X)=\int\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda)$ for every
$X\in L^\infty$.

Source: Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete
Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.7 (Comonotonic risk measures,
pp. 228–235), for the whole statement (not read; unverified).
-/
public theorem_wanted comonotonic_law_invariant_risk_measure_representation {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hP : IsAtomlessMeasure P)
    (ρ : (Ω → ℝ) → ℝ) (hρ : IsConvexRiskMeasureOn P ρ) (hhom : IsPositivelyHomogeneous P ρ)
    (hlaw : IsLawInvariant P ρ) (hfatou : HasFatouProperty P ρ) :
    IsComonotonic P ρ ↔ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1) = 1 ∧
      ∀ X, IsEssBounded P X → ρ X = ∫ l, avar P l X ∂μ

/-- **Automatic Fatou property of law-invariant convex risk measures.** Jouini, Schachermayer and
Touzi (2006, Theorem 2.1; not read; unverified) state that law-invariant convex risk measures on
$L^\infty$ of an atomless probability space with separable $L^2$ have the Fatou property, and
Svindland (2010, Proposition 1.2; not read; unverified) states that, on any atomless probability
space, every norm-closed convex law-invariant subset of $L^\infty$ is $\sigma(L^\infty,L^1)$-closed,
which yields the Fatou property through the acceptance set. The statement to prove here: let
$(\Omega,\mathcal{F},P)$ be an atomless probability space: every $A\in\mathcal{F}$ with $P(A)\gt 0$
contains some $B\in\mathcal{F}$ with $0\lt P(B)\lt P(A)$. Let $L^\infty$ be the set of measurable
functions $X\colon\Omega\to\mathbb{R}$ with $|X|\le C$ $P$-almost surely for some constant $C$. Let
$\rho$ be a real-valued function on real functions on $\Omega$ that is a convex risk measure on
$L^\infty$ (for all $X,Y\in L^\infty$: $X=Y$ almost surely implies $\rho(X)=\rho(Y)$; $X\le Y$
almost surely implies $\rho(Y)\le\rho(X)$; $\rho(X+m)=\rho(X)-m$ for $m\in\mathbb{R}$; and
$\rho(\lambda X+(1-\lambda)Y)\le\lambda\rho(X)+(1-\lambda)\rho(Y)$ for $\lambda\in[0,1]$) and is law
invariant ($\rho(X)=\rho(Y)$ whenever $X,Y\in L^\infty$ have the same distribution under $P$). Then
$\rho$ has the Fatou property: whenever $X_1,X_2,\dots$ and $X$ lie in $L^\infty$, $|X_n|\le C$
almost surely for every $n$ with one constant $C$, and $X_n\to X$ almost surely, every real
$c\lt\rho(X)$ satisfies $c\lt\rho(X_n)$ for all sufficiently large $n$.

Sources:
- Elyès Jouini, Walter Schachermayer and Nizar Touzi, *Law invariant risk measures have the
  Fatou property*, in Advances in Mathematical Economics, Vol. 9, Springer, 2006, pp. 49–71,
  Theorem 2.1 (with Theorem 2.2, proved in Section 4), for atomless probability spaces whose
  $L^2$ is separable (not read; unverified).
- Gregor Svindland, *Continuity properties of law-invariant (quasi-)convex risk functions on
  $L^\infty$*, Mathematics and Financial Economics 3:39–43, 2010, Proposition 1.2, for
  arbitrary atomless probability spaces (not read; unverified).
-/
public theorem_wanted automatic_fatou_property_law_invariant_risk_measures {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hP : IsAtomlessMeasure P)
    (ρ : (Ω → ℝ) → ℝ) (hρ : IsConvexRiskMeasureOn P ρ) (hlaw : IsLawInvariant P ρ) :
    HasFatouProperty P ρ

end WantedExt.Economics.MonetaryLawInvariantRiskMeasuresWanted
