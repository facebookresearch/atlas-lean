/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Model
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Deterministic limit of two-scale selection

The particle dynamics and path spaces are those of
`Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Model`.
Here both selection coefficients stay fixed as the two population sizes grow.
-/

@[expose] public section

namespace WantedExt.Biology.TwoScaleSelection

open Filter MeasureTheory ProbabilityTheory TwoScaleSelectionFlemingViotWanted
open scoped Topology NNReal unitInterval

/-- A càdlàg path of probability measures on $[0,1]$ solves the deterministic two-scale
selection equation on $[0,T]$ with initial measure $\mu_0$ and coefficient $\ell$ if it starts
at $\mu_0$ and, for every strictly positive $C^1$ test function $f$ on $[0,1]$, satisfies

$$
\frac{d}{dt}\langle f,\mu_t\rangle = -\langle x(1-x)f',\mu_t\rangle
+ \ell(\langle xf,\mu_t\rangle - \langle f,\mu_t\rangle\langle x,\mu_t\rangle).
$$

Here $\langle g,\nu\rangle=\int g\,d\nu$. Derivatives are taken within the respective
closed intervals; the extension of the path by its endpoint values is only for real indexing.

Source: [S. Luo and J. C. Mattingly, *Scaling limits of a model for selection at two scales*
(Theorem 1, equation (2), pp. 3–4)][LuoMattingly2015TwoScalesV1]. -/
def IsSolution (ℓ : ℝ) (μ₀ : State) {T : ℝ≥0} (μ : DPath T) : Prop :=
  let p := Set.IccExtend zero_le μ.val ∘ Real.toNNReal
  p 0 = μ₀ ∧
    ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 1) → (∀ x ∈ Set.Icc 0 1, 0 < f x) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt (fun z => pairing f (p z))
        (-pairing (fun x => x * (1 - x) * derivWithin f (Set.Icc 0 1) x) (p t) +
          ℓ * covariance (p t) f groupFitness) (Set.Icc 0 T) t

/-- **Deterministic scaling limit of the two-scale selection process.** In each of $m$ groups
of size $n$, types I and G reproduce at rates $1+s$ and $1$, replacing a uniform member.
A group with type-G fraction $x$ copies itself over a uniform group at rate $w(1+rx)$.
The adapted càdlàg process of type-G counts $X^i_u$ satisfies the full generator martingale
problem, as in `TwoScaleSelectionFlemingViotWanted.empiricalMeasure_flemingViot_limit`.
The initial fractions $X^i_0/n$ are i.i.d. with common law tending weakly to $\mu_0$ as
both $m,n$ tend to infinity.

Fix $w>0$, $r\ge 0$ and $s>0$ (the unscaled model allows zero, but the clock change and
$\ell=wr/s$ require positive $s$). Use the rescaled clock $t=su$ for original time $u$.
For $T>0$, let $E$ be the almost everywhere measurable random path on $[0,T]$ given by

$$
E_t=\frac1m\sum_{i=1}^m\delta_{X^i_{t/s}/n}.
$$

The laws of $E$ converge weakly in the Skorokhod J1 space $D([0,T],\mathcal P([0,1]))$
to the point mass at the unique path $\mu$ satisfying `IsSolution` with coefficient $\ell$
and initial measure $\mu_0$.

At each $t\in[0,T]$, put $h(z)=\langle x,\mu_z\rangle$ and $d_t(x)=e^{-t}+x(1-e^{-t})$.
The solution is the pushforward of $\mu_0$ by the map with inverse $x\mapsto x/d_t(x)$,
weighted at the image point $x$ by $[d_t(x)\exp(t-\int_0^t h(z)\,dz)]^\ell$.

Source: [S. Luo and J. C. Mattingly, *Scaling limits of a model for selection at two scales*
(§1, equation (1); Theorem 1, equation (2); Lemma 5, equation (7); §4.2, Lemma 11 and
proof of Theorem 1, pp. 18–19)][LuoMattingly2015TwoScalesV1]. -/
public theorem_wanted empiricalMeasure_deterministic_limit
    (w s r T : ℝ≥0) (hw : 0 < w) (hs : 0 < s) (hT : 0 < T)
    (m n : ℕ → ℕ+) (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (initial : ℕ → State) (μ₀ : State) (hinit : Tendsto initial atTop (𝓝 μ₀))
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (ℱ : (k : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω k)))
    (X : (k : ℕ) → ℝ≥0 → Ω k → Configuration (m k) (n k))
    (hadapted : ∀ k, StronglyAdapted (ℱ k) (X k))
    (hcadlag : ∀ k ω, IsCadlag (fun u => X k u ω))
    (hiid : ∀ k, iIndepFun (fun i ω => position (n k) (X k 0 ω i)) (P k : Measure (Ω k)))
    (hlaw : ∀ k i, HasLaw (fun ω => position (n k) (X k 0 ω i))
      (initial k).toMeasure (P k : Measure (Ω k)))
    (hdynamics : ∀ k (F : Configuration (m k) (n k) → ℝ),
      Martingale (fun u ω => F (X k u ω) - F (X k 0 ω) -
        ∫ z in (0 : ℝ)..(u : ℝ),
          particleGenerator (m k) (n k) w s r F (X k (Real.toNNReal z) ω))
        (ℱ k) (P k : Measure (Ω k)))
    (E : (k : ℕ) → Ω k → DPath T)
    (hE : ∀ k ω (t : Set.Icc (0 : ℝ≥0) T),
      (E k ω).val t = empirical (m k) (n k) (X k ((t : ℝ≥0) / s) ω))
    (hEmeas : ∀ k, AEMeasurable (E k) (P k : Measure (Ω k))) :
    let ℓ := (w : ℝ) * r / s
    ∃ μ : DPath T, IsSolution ℓ μ₀ μ ∧
      (∀ ν : DPath T, IsSolution ℓ μ₀ ν → ν = μ) ∧
      Tendsto (fun k => (P k).map (E k)) atTop (𝓝 (diracProba μ)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        let p := Set.IccExtend zero_le μ.val ∘ Real.toNNReal
        let h := fun z => pairing groupFitness (p z)
        let d := fun x : unitInterval => Real.exp (-t) + (x : ℝ) * (1 - Real.exp (-t))
        ∃ φ : unitInterval ≃ᵐ unitInterval,
          (∀ x, (φ.symm x : ℝ) = (x : ℝ) / d x) ∧
          ((p t).toMeasure : Measure unitInterval) =
            ((μ₀.toMeasure : Measure unitInterval).map φ).withDensity
              (fun x => ENNReal.ofReal ((d x * Real.exp (t - ∫ z in (0 : ℝ)..t, h z)) ^ ℓ))

end WantedExt.Biology.TwoScaleSelection
