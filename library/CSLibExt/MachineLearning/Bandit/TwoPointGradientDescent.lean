/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
public import MathlibExt.Probability.FiniteKernelLearner

/-!
# Online gradient descent with two-point bandit feedback

In bandit convex optimization the learner sees only values of each loss function at points it
queries. With two queries per round, online gradient descent with two-point feedback keeps a
point $x_t$ of a shrunken copy $\mathcal K_\delta = (1 - \delta / r) \mathcal K$ of the convex set
$\mathcal K$, queries the loss at $x_t \pm \delta S_t$ for a uniformly random unit direction $S_t$,
plays one of the two queried points chosen by a fair coin, and takes a projected gradient step
with the estimate
$\tilde g_t = \frac{d}{2 \delta} \big(\ell_t(x_t + \delta S_t) - \ell_t(x_t - \delta S_t)\big) S_t$.

The definition gives the law of the sequence of played points, as the image of the product law
of the directions and coins. The results below compute the iterates from the directions, show
that they stay in $\mathcal K_\delta$, that the law is a probability measure, and that for Borel
measurable losses the played points are measurable functions of the directions and coins, so
that the law is their image law.

## References

* [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed
  Bandit Problems* (§6.1, p. 90; Theorem 6.1, p. 93)][bubeck2012regret]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise
open MathlibExt.Probability.FiniteKernelLearner
  (UnitSphere sphereLaw isProbabilityMeasure_sphereLaw)
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace Cslib.MachineLearning.Bandit.ConvexOptimization

variable {d : ℕ}

-- The iterates `x t` of online gradient descent with two-point feedback on the set `K`, with
-- radius `δ`, learning rate `η` and shrinking parameter `r`, for the losses `ℓ t` and the
-- directions `s t`: `x 0 = 0`, and `x (t + 1)` is the projection onto `(1 - δ / r) • K` of
-- `x t - η • g t`, with the two-point estimate
-- `g t = (d / (2 * δ) * (ℓ t (x t + δ • s t) - ℓ t (x t - δ • s t))) • s t`.
@[nolint docBlame]
noncomputable def twoPointIterate (K : Set (EuclideanSpace ℝ (Fin d))) (r δ η : ℝ)
    (ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℕ → UnitSphere d) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    convexProjection ((1 - δ / r) • K)
      (twoPointIterate K r δ η ℓ s t -
        η • ((d / (2 * δ) *
          (ℓ t (twoPointIterate K r δ η ℓ s t + δ • (s t : EuclideanSpace ℝ (Fin d))) -
            ℓ t (twoPointIterate K r δ η ℓ s t - δ • (s t : EuclideanSpace ℝ (Fin d))))) •
          (s t : EuclideanSpace ℝ (Fin d))))

-- The points played by online gradient descent with two-point feedback, as functions of the
-- sequence `ω` of directions and coins: in round `t`, the point `x t + δ • s t` if the coin
-- `(ω t).2` is `true` and `x t - δ • s t` otherwise, where `s t = (ω t).1`.
@[nolint docBlame]
noncomputable def twoPointPlayed (K : Set (EuclideanSpace ℝ (Fin d))) (r δ η : ℝ)
    (ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℕ → UnitSphere d × Bool) :
    ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
  if (ω t).2 then
    twoPointIterate K r δ η ℓ (fun u => (ω u).1) t + δ • ((ω t).1 : EuclideanSpace ℝ (Fin d))
  else
    twoPointIterate K r δ η ℓ (fun u => (ω u).1) t - δ • ((ω t).1 : EuclideanSpace ℝ (Fin d))

/-- **Online gradient descent with two-point bandit feedback.** Let $d \ge 1$, let
$\mathcal K \subseteq \mathbb R^d$ be closed and convex, with
$r \mathbb B \subseteq \mathcal K \subseteq R \mathbb B$ for reals $0 < r \le R$, where
$\mathbb B$ is the closed unit ball of the Euclidean norm $\|\cdot\|$, let $0 < \delta \le r$ and
$\eta > 0$, and write $\mathcal K_\delta = (1 - \delta / r) \mathcal K$. For loss functions
$\ell_0, \ell_1, \dots : \mathbb R^d \to \mathbb R$, online gradient descent with two-point
feedback, with radius $\delta$ and learning rate $\eta$, starts from $x_0 = 0$ and, in each round
$t = 0, 1, \dots$, takes a direction $S_t$ with the uniform law on the unit sphere
$\{u \in \mathbb R^d : \|u\| = 1\}$ and a fair coin $B_t$, showing heads or tails with
probability $1/2$ each, all the directions and coins being independent. It observes the two
values $\ell_t(X_t^+)$ and $\ell_t(X_t^-)$ at the points $X_t^{\pm} = x_t \pm \delta S_t$, plays
the point $\tilde X_t$, equal to $X_t^+$ if $B_t$ shows heads and to $X_t^-$ otherwise, and moves
to

$$
x_{t+1} = P_{\mathcal K_\delta}\big(x_t - \eta \, \tilde g_t\big),
\qquad
\tilde g_t = \frac{d}{2 \delta} \big(\ell_t(X_t^+) - \ell_t(X_t^-)\big) S_t ,
$$

where $P_{\mathcal K_\delta}$ is the nearest-point projection onto $\mathcal K_\delta$. The value is
the law of the sequence $(\tilde X_t)_{t \ge 0}$ of played points: the image of the product law of
the sequence of pairs $(S_t, B_t)$ under the map that computes the played points from it. If this
map is not measurable up to null sets, which can happen only when some $\ell_t$ is not Borel
measurable, the value is instead an unspecified point mass. The assumptions on $d$, $\mathcal K$,
$r$, $R$, $\delta$ and $\eta$ are hypotheses of the definition, which therefore applies only in
this setting; the value does not use them.

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (§6.1, p. 90; Theorem 6.1, p. 93)][bubeck2012regret]: the algorithm
with the two-point gradient estimate (6.1), p. 90, run on the shrunken set as in Theorem 6.1,
p. 93. The source numbers the rounds from $1$; here they are numbered from $0$. The source leaves
open how the played point is picked from the two queried points; here each is picked with
probability $1/2$, by a coin independent of everything else. The source fixes only $\delta > 0$;
here $\delta \le r$. -/
noncomputable def twoPointGradientDescent (_hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (_hKc : IsClosed K) (_hKv : Convex ℝ K) {r R : ℝ} (_hr : 0 < r) (_hrR : r ≤ R)
    (_hrK : Metric.closedBall 0 r ⊆ K) (_hKR : K ⊆ Metric.closedBall 0 R) {δ η : ℝ}
    (_hδ : 0 < δ) (_hδr : δ ≤ r) (_hη : 0 < η) (ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  (Measure.infinitePi fun _ : ℕ =>
      (sphereLaw d).prod (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)).map
    (twoPointPlayed K r δ η ℓ)

section Iterate

variable {K : Set (EuclideanSpace ℝ (Fin d))} {r δ η : ℝ} {ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}

-- The iterates start at the origin.
@[simp] theorem twoPointIterate_zero (s : ℕ → UnitSphere d) : twoPointIterate K r δ η ℓ s 0 = 0 :=
  rfl

-- One step of the iteration.
theorem twoPointIterate_succ (s : ℕ → UnitSphere d) (t : ℕ) :
    twoPointIterate K r δ η ℓ s (t + 1) =
      convexProjection ((1 - δ / r) • K)
        (twoPointIterate K r δ η ℓ s t -
          η • ((d / (2 * δ) *
            (ℓ t (twoPointIterate K r δ η ℓ s t + δ • (s t : EuclideanSpace ℝ (Fin d))) -
              ℓ t (twoPointIterate K r δ η ℓ s t - δ • (s t : EuclideanSpace ℝ (Fin d))))) •
            (s t : EuclideanSpace ℝ (Fin d)))) :=
  rfl

-- For a nonempty closed convex set `K`, the shrunken set `c • K` is nonempty, complete and convex.
private theorem nonempty_isComplete_convex_smul (hKc : IsClosed K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) (c : ℝ) : (c • K).Nonempty ∧ IsComplete (c • K) ∧ Convex ℝ (c • K) :=
  ⟨hKne.smul_set, (hKc.smul₀ c).isComplete, hKv.smul c⟩

-- For a nonempty closed convex set `K`, the iterates stay in `(1 - δ / r) • K`.
theorem twoPointIterate_mem (hKc : IsClosed K) (hKv : Convex ℝ K) (hK0 : (0 : _) ∈ K)
    (s : ℕ → UnitSphere d) (t : ℕ) : twoPointIterate K r δ η ℓ s t ∈ (1 - δ / r) • K := by
  cases t with
  | zero => simpa using Set.smul_mem_smul_set (a := 1 - δ / r) hK0
  | succ t =>
    obtain ⟨hne, hcomp, hconv⟩ := nonempty_isComplete_convex_smul hKc hKv ⟨0, hK0⟩ (1 - δ / r)
    rw [twoPointIterate_succ]
    exact convexProjection_mem hne hcomp hconv _

-- For a nonempty closed convex set `K` and Borel measurable losses, each iterate is a measurable
-- function of the directions.
theorem measurable_twoPointIterate (hKc : IsClosed K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    (hℓ : ∀ t, Measurable (ℓ t)) (t : ℕ) :
    Measurable fun s : ℕ → UnitSphere d => twoPointIterate K r δ η ℓ s t := by
  obtain ⟨hne, hcomp, hconv⟩ := nonempty_isComplete_convex_smul hKc hKv hKne (1 - δ / r)
  have hP : Measurable (convexProjection ((1 - δ / r) • K)) :=
    (lipschitzWith_convexProjection hne hcomp hconv).continuous.measurable
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hS : Measurable fun s : ℕ → UnitSphere d => (s t : EuclideanSpace ℝ (Fin d)) :=
      measurable_subtype_coe.comp (measurable_pi_apply t)
    have hplus : Measurable fun s : ℕ → UnitSphere d =>
        ℓ t (twoPointIterate K r δ η ℓ s t + δ • (s t : EuclideanSpace ℝ (Fin d))) :=
      (hℓ t).comp (ih.add (hS.const_smul δ))
    have hminus : Measurable fun s : ℕ → UnitSphere d =>
        ℓ t (twoPointIterate K r δ η ℓ s t - δ • (s t : EuclideanSpace ℝ (Fin d))) :=
      (hℓ t).comp (ih.sub (hS.const_smul δ))
    have hg : Measurable fun s : ℕ → UnitSphere d =>
        ((d / (2 * δ) *
          (ℓ t (twoPointIterate K r δ η ℓ s t + δ • (s t : EuclideanSpace ℝ (Fin d))) -
            ℓ t (twoPointIterate K r δ η ℓ s t - δ • (s t : EuclideanSpace ℝ (Fin d))))) •
          (s t : EuclideanSpace ℝ (Fin d))) :=
      (measurable_const.mul (hplus.sub hminus)).smul hS
    simp_rw [twoPointIterate_succ]
    exact hP.comp (ih.sub (hg.const_smul η))

-- For a nonempty closed convex set `K` and Borel measurable losses, the played points are a
-- measurable function of the directions and coins.
theorem measurable_twoPointPlayed (hKc : IsClosed K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    (hℓ : ∀ t, Measurable (ℓ t)) : Measurable (twoPointPlayed K r δ η ℓ) := by
  have hfst : Measurable fun ω : ℕ → UnitSphere d × Bool => fun u => (ω u).1 :=
    Measurable.of_eval fun u => measurable_fst.comp (measurable_pi_apply u)
  refine Measurable.of_eval fun t => ?_
  have hx := (measurable_twoPointIterate (r := r) (δ := δ) (η := η) hKc hKv hKne hℓ t).comp hfst
  have hS : Measurable fun ω : ℕ → UnitSphere d × Bool => ((ω t).1 : EuclideanSpace ℝ (Fin d)) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply t))
  refine Measurable.ite ?_ (hx.add (hS.const_smul δ)) (hx.sub (hS.const_smul δ))
  exact (measurable_snd.comp (measurable_pi_apply t)) (measurableSet_singleton true)

end Iterate

-- The law of the played points is a probability measure.
theorem isProbabilityMeasure_twoPointGradientDescent (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsClosed K) (hKv : Convex ℝ K) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hrK : Metric.closedBall 0 r ⊆ K) (hKR : K ⊆ Metric.closedBall 0 R)
    {δ η : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hη : 0 < η) (ℓ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsProbabilityMeasure
      (twoPointGradientDescent hd K hKc hKv hr hrR hrK hKR hδ hδr hη ℓ) := by
  have : IsProbabilityMeasure (sphereLaw d) := isProbabilityMeasure_sphereLaw hd
  unfold twoPointGradientDescent
  infer_instance

end Cslib.MachineLearning.Bandit.ConvexOptimization
