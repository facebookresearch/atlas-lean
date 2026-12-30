/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Nonclassical measurement error with an instrument

The variables are the outcome $Y$, measurement $X$, latent regressor $T = X^*$ and
instrument $Z$. The measurement error $X-T$ need not be independent of $T$.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics.InstrumentMeasurementErrorModel

attribute [local instance] Measure.Subtype.measureSpace

/-- The common choice of function space for all operators: $L^1$ or bounded $L^1$. -/
inductive Space where
  | integrable
  | bounded

/-- Real $L^1$ classes for the reference measure, restricted in the bounded case to
those with an essentially bounded representative. -/
abbrev Input (G : Space) {A : Type*} [MeasurableSpace A] (ν : Measure A) :=
  {g : Lp ℝ 1 ν // G = .bounded → MemLp (⇑g) ∞ ν}

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A} {G : Space}

/-- The integral operator with density $f(b\mid a)$ sends $g$ to
$b \mapsto \int f(b\mid a) g(a)\,d\nu(a)$. A nonintegrable integrand gives zero. -/
def densityOperator (f : B → A → ℝ) (g : Input G ν) (b : B) : ℝ :=
  ∫ a, f b a * g.val a ∂ν

/-- Injectivity of the density operator: only the zero class maps to zero almost
everywhere for the output reference measure $\rho$. -/
def IsInjective (G : Space) (ν : Measure A) (ρ : Measure B) (f : B → A → ℝ) : Prop :=
  ∀ g : Input G ν, densityOperator f g =ᵐ[ρ] 0 → g.val = 0

/-- A bounded conditional density of $b$ given $a$ under $P$, with reference measure
$\rho$ on the values of $b$. Its nonnegative measurable version integrates to one for
each conditioning value. Multiplying it by the product of $\rho$ and the law of $a$
gives the joint law of $(b,a)$. -/
structure ConditionalDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → B) (a : Ω → A) (ρ : Measure B) where
  f : B → A → ℝ
  measurable : Measurable (Function.uncurry f)
  nonneg : ∀ y x, 0 ≤ f y x
  bounded : ∃ C, ∀ y x, f y x ≤ C
  unitMass : ∀ x, (∫ y, f y x ∂ρ) = 1
  law : P.map (fun ω => (b ω, a ω)) =
    (ρ.prod (P.map a)).withDensity (fun p => ENNReal.ofReal (f p.1 p.2))

variable {Y : Type} [MeasurableSpace Y] {n k : ℕ}
  {X T : Set (Fin n → ℝ)} {Z : Set (Fin k → ℝ)} {μ : Measure Y}

/-- A block of distinct coordinates, with its projection and product reference measure.
Indices $0,1,2,3$ stand for $Y,X,T,Z$, respectively. The outcome, when present, comes
first. The empty block is constant, for unconditional densities. -/
inductive Block (μ : Measure Y) (X T : Set (Fin n → ℝ)) (Z : Set (Fin k → ℝ)) :
    Finset (Fin 4) → {D : Type} → [MeasurableSpace D] → (Y × X × T × Z → D) → Measure D → Prop
  | empty : Block μ X T Z ∅ (fun _ => ()) (Measure.dirac ())
  | outcome : Block μ X T Z {0} Prod.fst μ
  | measurement : Block μ X T Z {1} (fun p => p.2.1) volume
  | truth : Block μ X T Z {2} (fun p => p.2.2.1) volume
  | instrument : Block μ X T Z {3} (fun p => p.2.2.2) volume
  | pair {D E : Type} [MeasurableSpace D] [MeasurableSpace E] {i j u v ρ σ} :
      Block μ X T Z i (D := D) u ρ → Block μ X T Z j (D := E) v σ →
      Disjoint i j → 0 ∉ j → Block μ X T Z (i ∪ j) (fun p => (u p, v p)) (ρ.prod σ)

/-- **Nonclassical measurement error model with an instrument.** The joint probability
law of $(Y,X,T,Z)$ has a bounded density relative to the product of a dominating measure
$\mu$ for the outcome and Lebesgue measures on the supports of the measurement, true
regressor and instrument. The first two vector supports lie in $\mathbb R^n$ and the
third in $\mathbb R^k$. All marginal and conditional densities are bounded. The
conditional densities are chosen versions of unit mass at each conditioning value.
At fixed $y$ the outcome operator integrates against $f_{YX\mid Z}(y,x\mid z)$ over
$z$, and the diagonal operator multiplies by $f_{Y\mid T}(y\mid t)$ at $t$.

At every support value the conditional density of $Y$ given $(X,T,Z)$ equals that given
$T$, and that of $X$ given $(T,Z)$ equals that given $T$. The operators with densities
$f_{X\mid T}$ and $f_{Z\mid X}$ have trivial kernel for the same choice $G$ of $L^1$
or bounded $L^1$. For any distinct $t,u$, the outcome densities given $t$ and $u$ differ
on a set of positive marginal outcome probability. The fixed location functional $M$
returns $t$ on the measurement density given $t$ for every $t$.

Source: [Y. Hu and S. M. Schennach, *Instrumental variable treatment of nonclassical
measurement error models* (Section 2, Assumptions 1–5, Definition 1, equations (2)–(4);
Appendix, the definitions of $L_{y; x \mid z}$ and $\Delta_{y; x^*}$)][hu2008instrumental]
(not read; unverified). -/
structure Model (μ : Measure Y) (X T : Set (Fin n → ℝ)) (Z : Set (Fin k → ℝ))
    (G : Space) (M : (X → ℝ) → Fin n → ℝ) where
  P : Measure (Y × X × T × Z)
  probability : IsProbabilityMeasure P
  densities : ∀ {D E : Type} [MeasurableSpace D] [MeasurableSpace E] {i j u v ρ σ},
    Block μ X T Z i (D := D) u ρ → Block μ X T Z j (D := E) v σ → Disjoint i j →
      Nonempty (ConditionalDensity P u v ρ)
  yGivenXTZ : ConditionalDensity P Prod.fst Prod.snd μ
  yGivenT : ConditionalDensity P Prod.fst (fun p => p.2.2.1) μ
  xGivenTZ : ConditionalDensity P (fun p => p.2.1) (fun p => p.2.2) volume
  xGivenT : ConditionalDensity P (fun p => p.2.1) (fun p => p.2.2.1) volume
  zGivenX : ConditionalDensity P (fun p => p.2.2.2) (fun p => p.2.1) volume
  yxGivenZ : ConditionalDensity P (fun p => (p.1, p.2.1)) (fun p => p.2.2.2) (μ.prod volume)
  outcomeExclusion : ∀ y x t z, yGivenXTZ.f y (x, t, z) = yGivenT.f y t
  measurementExclusion : ∀ x t z, xGivenTZ.f x (t, z) = xGivenT.f x t
  measurementInjective : IsInjective G volume volume xGivenT.f
  instrumentInjective : IsInjective G volume volume zGivenX.f
  distinct : ∀ t u, t ≠ u → 0 < P.map Prod.fst {y | yGivenT.f y t ≠ yGivenT.f y u}
  location : ∀ t, M (fun x => xGivenT.f x t) = t.val

variable {M : (X → ℝ) → Fin n → ℝ} (m : Model μ X T Z G M)

/-- At outcome $y$, integrate the input against $f_{YX\mid Z}(y,x\mid z)$ over $z$. -/
def Model.outcomeOperator (y : Y) (g : Input G (volume : Measure Z)) : X → ℝ :=
  densityOperator (fun x => m.yxGivenZ.f (y, x)) g

/-- At outcome $y$, multiply a representative of the input by $f_{Y\mid T}(y\mid t)$
pointwise on the latent support. -/
def Model.diagonalOperator (y : Y) (g : Input G (volume : Measure T)) (t : T) : ℝ :=
  m.yGivenT.f y t * g.val t

/-- The mean location of a measurement density with finite first moment. The integral
is zero when its integrand is not integrable. -/
def meanLocation (f : X → ℝ) : Fin n → ℝ :=
  ∫ x : X, f x • x.val

/-- A modal location is a support point at which the density is maximal. This allows
ties and does not assume a maximum exists. -/
def IsModeLocation (f : X → ℝ) (m : Fin n → ℝ) : Prop :=
  ∃ x : X, x.val = m ∧ IsMaxOn f Set.univ x

/-- The lower $\tau$-quantile of a scalar measurement density, as a one-dimensional
vector. The infimum is zero for an empty set or a set unbounded below; a nonintegrable
integrand gives zero. -/
def quantileLocation {S : Set (Fin 1 → ℝ)} (τ : ℝ) (f : S → ℝ) : Fin 1 → ℝ :=
  fun _ => sInf {t : ℝ | τ ≤ ∫ x in {x : S | x.val 0 ≤ t}, f x}

end WantedExt.Economics.InstrumentMeasurementErrorModel
