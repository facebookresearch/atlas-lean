/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.AlternatingValence.UniformDefect
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# A meromorphic function with excess maximum valence

The alternating spiral product has a target at each radius above one whose root count
exceeds the normalized spherical area by a fixed proportion whenever the area is positive.
If the proposed limit inferior were one, the area would eventually be positive, since a
zero denominator gives a zero ratio. Boundedness of the root counts is used only under
the assumption of the conjecture.
-/

@[expose] public section

namespace MathlibExt.Analysis.HaymanSphericalAreaRatioWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-1016`), CC BY 4.0. -/

/-- **Root count.** For $f\colon \mathbb{C} \to \mathbb{C}$, $a \in \mathbb{C}$ and real $r$, the
root count of $f$ at $a$ in radius $r$ is the number of roots of $f(z) = a$ in the open disk
$|z| < r$, counted with multiplicity: the sum over $z \in \mathbb{C}$ of the positive part of
the divisor of $f - a$ on that disk at $z$ (the sum is taken to be $0$ if infinitely many terms
are nonzero). -/
noncomputable def rootCount (f : ℂ → ℂ) (a : ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ z : ℂ, (MeromorphicOn.divisor (fun z => f z - a) (Metric.ball 0 r) z).toNat

/-- **Maximum valence.** For $f\colon \mathbb{C} \to \mathbb{C}$ and real $r$, $n(f, r)$ is the
supremum in $\mathbb{R}$, over all $a \in \mathbb{C}$, of the root count of $f$ at $a$ in radius
$r$, that is, of the number of roots of $f(z) = a$ in $|z| < r$ counted with multiplicity.

This is a conditional supremum of real numbers, so it is meaningful only when these root counts
are bounded above as $a$ varies; see bounded root counts. -/
noncomputable def n (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup (Set.range (fun a : ℂ => (rootCount f a r : ℝ)))

/-- **Spherical density.** For $f\colon \mathbb{C} \to \mathbb{C}$ and $z \in \mathbb{C}$, the
spherical density of $f$ at $z$ is $|f'(z)|^2 / (1 + |f(z)|^2)^2$, where $f'(z)$ is the complex
derivative of $f$ at $z$, taken to be $0$ where $f$ is not differentiable. -/
noncomputable def sphericalDensity (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖deriv f z‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2

/-- **Normalized spherical area.** For $f\colon \mathbb{C} \to \mathbb{C}$ and real $r$, the
normalized spherical area $A(f, r)$ of $f$ on the disk $|z| < r$ is $\frac{1}{\pi}$ times the
Lebesgue integral of the spherical density of $f$ over the open disk
$\{z \in \mathbb{C} : |z| < r\}$ (the integral is taken to be $0$ if the density is not
integrable there). -/
noncomputable def A (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in Metric.ball (0 : ℂ) r, sphericalDensity f z

/-- **Germ-wise nonconstant function.** A function $f\colon \mathbb{C} \to \mathbb{C}$ is
nonconstant if there are points $u, v \in \mathbb{C}$ at which $f$ is complex differentiable and
$f(u) \ne f(v)$.

This excludes pointwise-modified constant functions (for example $f(0) = 1$ and $f(z) = 0$ for
$z \ne 0$), which are meromorphic with zero derivative density but represent the constant zero
germ. -/
def IsNonconstant (f : ℂ → ℂ) : Prop :=
  ∃ u v : ℂ, DifferentiableAt ℂ f u ∧ DifferentiableAt ℂ f v ∧ f u ≠ f v

/-- **Bounded root counts.** A function $f\colon \mathbb{C} \to \mathbb{C}$ has bounded root
counts if for every real $r$ the root counts of $f$ in radius $r$, that is, the numbers of roots
of $f(z) = a$ in $|z| < r$ counted with multiplicity, are bounded above as $a$ ranges over
$\mathbb{C}$.

This guarantees that the supremum over $a$ defining the maximum valence of $f$ in radius $r$ is
taken over a bounded set. -/
def HasBoundedRootCounts (f : ℂ → ℂ) : Prop :=
  ∀ r : ℝ, BddAbove (Set.range (fun a : ℂ => (rootCount f a r : ℝ)))

/-- **Hayman's spherical-area ratio conjecture.** The statement that every function
$f\colon \mathbb{C} \to \mathbb{C}$ that is meromorphic on all of $\mathbb{C}$ and nonconstant
(complex differentiable at two points where it takes different values) has bounded root counts
(for every real $r$, the numbers of roots of $f(z) = a$ in $|z| < r$, counted with
multiplicity, are bounded above as $a$ ranges over $\mathbb{C}$) and satisfies
$$\liminf_{r \to \infty} \frac{n(f, r)}{A(f, r)} = 1,$$
where $n(f, r)$ is the supremum over $a \in \mathbb{C}$ of the number of roots of $f(z) = a$ in
$|z| < r$ counted with multiplicity, and $A(f, r)$ is the normalized spherical area of $f$ on
$|z| < r$.

For such $f$ it is known that $1 \le \liminf_{r \to \infty} n(f, r)/A(f, r) \le e$; Hayman asked
whether $e$ can be replaced by $1$. The statement is recorded as a proposition and is not
asserted.

Source: problem record AMR-022-1016 (W. K. Hayman). -/
def conjecture : Prop :=
  ∀ f : ℂ → ℂ, MeromorphicOn f Set.univ → IsNonconstant f →
    HasBoundedRootCounts f ∧
      Filter.liminf (fun r : ℝ => n f r / A f r) Filter.atTop = 1

open AlternatingValence Filter
open scoped Real

private lemma radius_index {r : ℝ} (hr : 1 < r) : ∃ i, radius i < r ∧ r ≤ radius (i + 1) := by
  have h : ∃ i, r ≤ radius i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 3 / 2)
    exact ⟨i, hi.le⟩
  have hs := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by
    intro he
    rw [he] at hs
    exact hr.not_ge (by simpa [radius] using hs)
  refine ⟨Nat.find h - 1, lt_of_not_ge (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

private lemma ratio_gap (h : HasBoundedRootCounts witness) {r : ℝ} (hr : 1 < r)
    (ha : 0 < A witness r) : 1 + 1 / 10 ^ 6 ≤ n witness r / A witness r := by
  obtain ⟨i, hl, hu⟩ := radius_index hr
  refine uniform_defect i r _ _ ha ?_ (area_bound hu)
  have hc : (rootCount witness (target i) r : ℝ) ≤ n witness r :=
    le_csSup (h r) ⟨target i, rfl⟩
  exact (count_bound hl hu).trans hc

private lemma no_unit_limit (h : HasBoundedRootCounts witness) :
    liminf (fun r : ℝ => n witness r / A witness r) atTop ≠ 1 := by
  intro he
  let s := {b : ℝ | ∀ᶠ r in atTop, b ≤ n witness r / A witness r}
  have hs : sSup s = 1 := (liminf_eq (u := fun r : ℝ => n witness r / A witness r)).symm.trans he
  have hb : BddAbove s := by
    by_contra hn
    rw [Real.sSup_of_not_bddAbove hn] at hs
    norm_num at hs
  have hne : s.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hs
    norm_num at hs
  obtain ⟨b, hbs, hb₀⟩ := exists_lt_of_lt_csSup hne (by rw [hs]; norm_num : 0 < sSup s)
  have he' : 1 + 1 / 10 ^ 6 ∈ s := by
    change ∀ᶠ r in atTop, b ≤ n witness r / A witness r at hbs
    change ∀ᶠ r in atTop, 1 + 1 / 10 ^ 6 ≤ n witness r / A witness r
    filter_upwards [hbs, eventually_gt_atTop (1 : ℝ)] with r hr hr'
    apply ratio_gap h hr'
    have ha : 0 ≤ A witness r := by
      apply mul_nonneg (by positivity)
      exact MeasureTheory.integral_nonneg fun z => by unfold sphericalDensity; positivity
    exact ha.lt_of_ne fun hz => by rw [← hz, div_zero] at hr; exact hb₀.not_ge hr
  have := le_csSup hb he'
  rw [hs] at this
  norm_num at this

/--
**Negation of Hayman's spherical-area ratio conjecture, as a statement to prove.**
The statement that it is not the case that every function $f\colon \mathbb{C} \to \mathbb{C}$ that
is meromorphic on all of $\mathbb{C}$ and nonconstant (complex differentiable at two points where it
takes different values) has bounded root counts and satisfies
$\liminf_{r \to \infty} n(f, r)/A(f, r) = 1$, where $n(f, r)$ is the maximum valence and $A(f, r)$
the normalized spherical area of $f$ on the disk $|z| < r$.

Toppila constructed a nonconstant meromorphic function $f$ with
$\liminf_{r \to \infty} n(f, r)/A(f, r) \ge 80/79$, and Hinkkanen and Miles (arXiv:2401.13808,
2024, Theorem 1.1) give one with $\liminf_{r \to \infty} n(f, r)/A(f, r) \ge 1.07328$.

As of 7 December 2026, `conjecture_refuted` is proved in A. Hinkkanen and J. Miles, Maximum and
average valence of meromorphic functions, Comput. Methods Funct. Theory 24 (2024), 575–603, Theorem
1.1 (read in arXiv:2401.13808v1); not proved here.

Source: A. Hinkkanen and J.
Miles, Maximum and Average Valence of Meromorphic Functions, Comput. Methods Funct. Theory 24
(2024), 575–603, arXiv:2401.13808, https://arxiv.org/abs/2401.13808.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨hb, he⟩ := h witness witness_meromorphic distinct_values
  exact no_unit_limit hb he

end MathlibExt.Analysis.HaymanSphericalAreaRatioWanted
