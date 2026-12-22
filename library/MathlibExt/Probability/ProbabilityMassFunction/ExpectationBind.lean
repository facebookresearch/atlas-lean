/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Expectation under a bind of probability mass functions

Computation rules for expectations in multi-stage experiments, such as the trajectories of Markov
chains and decision processes and the runs of probabilistic programs: two for `PMF.expect` on
finite types, and three for the extended expectation `PMF.expectENN`, which need no finiteness
hypothesis.

## Main results

* `PMF.expect_bind`: the expectation of `g` under `p.bind f` is the expectation under `p` of
  `a ↦ (f a).expect g`, from the masses `PMF.toReal_bind_apply_of_fintype` of a bind.
* `PMF.expect_const_add`: the expectation of `a ↦ c + g a` is `c + p.expect g`.
* `PMF.expectENN_pure`: the extended expectation of `f` under `PMF.pure a` is `f a`.
* `PMF.expectENN_bind`: the extended expectation of `g` under `p.bind f` is the extended
  expectation under `p` of `a ↦ (f a).expectENN g`.
* `PMF.expectENN_mono`: the extended expectation is monotone in the function, compared on the
  support of the law; with `PMF.expectENN_const`, a bound by a constant on the support bounds the
  extended expectation.

## References

* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
  Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
  Section 6.1, Theorems 6.2 and 6.5.
-/

@[expose] public section

open scoped ENNReal

namespace PMF

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Expectation of a constant plus a function on a finite type.** Let $\alpha$ be a finite set
with a σ-algebra in which singletons are measurable, let $p$ be a probability mass function on
$\alpha$, and write $\mathbb{E}_p[h]$ for the expectation of $h : \alpha \to \mathbb{R}$ under $p$.
For every $c \in \mathbb{R}$ and every $g : \alpha \to \mathbb{R}$, the function
$a \mapsto c + g(a)$ has expectation $c + \mathbb{E}_p[g]$.

Source: C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
Section 6.1, Theorem 6.2, which states $E(X + Y) = E(X) + E(Y)$ for random variables with finite
expected values; here $X$ is the constant $c$, whose expectation is $c$. -/
theorem expect_const_add [Finite α] (p : PMF α) (c : ℝ) (g : α → ℝ) :
    p.expect (fun a => c + g a) = c + p.expect g := by
  have := Fintype.ofFinite α
  rw [show (fun a => c + g a) = (fun _ => c) + g from rfl, expect_add, expect_const]

/-- **Expectation under a bind of probability mass functions on finite types.** Let $\alpha$ and
$\beta$ be finite sets, each with a σ-algebra in which singletons are measurable, let $p$ be a
probability mass function on $\alpha$, let $f$ send each $a \in \alpha$ to a probability mass
function $f(a)$ on $\beta$, and write $\mathbb{E}_q[h]$ for the expectation of a real function $h$
under a probability mass function $q$. Let $q$ be the bind of $p$ and $f$, the law of the outcome
$b$ of the two-stage experiment that draws $a$ from $p$ and then $b$ from $f(a)$, which gives each
$b \in \beta$ the mass $q(b) = \sum_{a \in \alpha} p(a) \, f(a)(b)$. For every
$g : \beta \to \mathbb{R}$,

$$
\mathbb{E}_q[g] = \mathbb{E}_p\big[a \mapsto \mathbb{E}_{f(a)}[g]\big].
$$

Source: C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
Section 6.1, Theorem 6.5, which states $E(X) = \sum_j E(X \mid F_j) P(F_j)$ for events
$F_1, \dots, F_r$ partitioning the sample space; the identity above is its case of the two-stage
experiment, with $X = g(b)$ and $F_a$ the event that the first stage gives $a$. -/
theorem expect_bind [Finite α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    (p.bind f).expect g = p.expect fun a => (f a).expect g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [expect_eq_sum, toReal_bind_apply_of_fintype, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Extended expectation under a point mass.** Let $\alpha$ be a set, let $a \in \alpha$ and let
$f : \alpha \to [0, \infty]$. The extended expectation of $f$ under the point mass $\delta_a$ at
$a$, the sum $\sum_{b \in \alpha} \delta_a(b)\, f(b)$ in $[0, \infty]$, where $\delta_a(b)$ is $1$
for $b = a$ and $0$ otherwise, equals $f(a)$.

Source: derived here. -/
theorem expectENN_pure (a : α) (f : α → ℝ≥0∞) : (PMF.pure a).expectENN f = f a := by
  rw [expectENN_eq_sum_of_finite_support _ {a} fun b hb => by simpa [PMF.pure_apply] using hb]
  simp

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Extended expectation under a bind of probability mass functions.** Let $\alpha$ and $\beta$
be sets, let $p$ be a probability mass function on $\alpha$, let $f$ send each $a \in \alpha$ to a
probability mass function $f(a)$ on $\beta$, and let $g : \beta \to [0, \infty]$. Write
$\overline{\mathbb{E}}_q[h] = \sum_{x} q(x)\, h(x) \in [0, \infty]$ for the extended expectation of
a function $h$ with values in $[0, \infty]$ under a probability mass function $q$, the sum running
over the set on which $q$ is defined. Let $q$ be the bind of $p$ and $f$, the law of the outcome
$b$ of the two-stage experiment that draws $a$ from $p$ and then $b$ from $f(a)$, which gives each
$b \in \beta$ the mass $q(b) = \sum_{a \in \alpha} p(a)\, f(a)(b)$. Then

$$
\overline{\mathbb{E}}_q[g] =
  \overline{\mathbb{E}}_p\big[a \mapsto \overline{\mathbb{E}}_{f(a)}[g]\big].
$$

The sets $\alpha$ and $\beta$ may be infinite, and the expectations may be $\infty$.

Source: derived here. -/
theorem expectENN_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    (p.bind f).expectENN g = p.expectENN fun a => (f a).expectENN g := by
  simp only [expectENN, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Monotonicity of extended expectation.** Let $p$ be a probability mass function on a set
$\alpha$, and write $\overline{\mathbb{E}}_p[h] = \sum_{a \in \alpha} p(a)\, h(a) \in [0, \infty]$
for the extended expectation of $h : \alpha \to [0, \infty]$ under $p$. If
$f, g : \alpha \to [0, \infty]$ satisfy $f(a) \le g(a)$ for every $a$ in the support of $p$,
the set of the $a \in \alpha$ with $p(a) > 0$, then
$\overline{\mathbb{E}}_p[f] \le \overline{\mathbb{E}}_p[g]$.

The set $\alpha$ may be infinite, and the expectations may be $\infty$.

Source: derived here. -/
theorem expectENN_mono {p : PMF α} {f g : α → ℝ≥0∞} (hfg : ∀ a ∈ p.support, f a ≤ g a) :
    p.expectENN f ≤ p.expectENN g :=
  tsum_le_tsum fun a => by
    by_cases ha : a ∈ p.support
    · exact mul_le_mul_of_nonneg_left (hfg a ha) zero_le
    · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

end PMF
