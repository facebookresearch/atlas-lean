/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.SOOLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# SOO only compares values

SOO maximizes a function $f$ from its values at the centers of the cells of a hierarchical
partition, and it uses these values only through comparisons. Does it matter whether one gives it a
score, its logarithm or its rank? And what do its guarantees say when $f$ is not smooth around its
maximizer, but some increasing transform of $f$ is?

* `HierarchicalPartition.isSOORun_iff_of_le_iff`: two functions whose values at the centers of the
  cells are in the same order have the same runs of SOO, for every depth function and budget.
* `HierarchicalPartition.isSOORun_comp_iff`: for $\varphi$ strictly increasing on the values of
  $f$, the runs of SOO on $\varphi \circ f$ are the runs on $f$.
* `HierarchicalPartition.IsSOORun.loss_comp_le`: for such a $\varphi$, if $\varphi \circ f$
  satisfies the hypotheses of the loss bound of SOO, then every run on $f$ with a constant depth
  function $H \ge 1$ returns a point $x(n)$ with
  $\varphi(f(x^*)) - \varphi(f(x(n))) \le \delta(\min(h(n), H + 1))$ for every maximizer $x^*$ of
  $f$; a lower bound on $f(x(n))$ follows through any $\psi$ that undoes $\varphi$ on the values of
  $f$ and is nondecreasing on $(-\infty, \varphi(f(x^*))]$.
* `slowPeak`: the function $s(x) = 1/\log(|x - x^*|/(2e))$ for $x \ne x^*$, with $s(x^*) = 0$.
* `slowPeak_rises_slowly`: up to the distance $2$ from $x^*$, $s$ decreases strictly with the
  distance to $x^*$, where its value is $0$, and $s(x^*) - s(x)$ is bounded by no multiple of a
  power $|x - x^*|^a$, $a > 0$, near $x^*$.
* `isSOORun_slowPeak_iff`: on every set of real numbers within distance $2$ of $x^*$, the runs of
  SOO on $s$ are the runs of SOO on $x \mapsto -|x - x^*|$.

**Reading.** For every hierarchical partition, depth function and budget, the set of the possible
runs of SOO depends only on the order of the values of $f$ at the centers of the cells. So it does
not change under a fixed encoding of the values that preserves all comparisons, ties included: a
positive change of scale, the logarithm of positive values, or, when $f$ takes finitely many values,
their ranks, with equal ranks for equal values. Ranks computed from the points evaluated so far, or
ranks that break ties, are not of this form. For $\varphi$ strictly increasing on the set of all
values of $f$, the loss bound of SOO with a constant depth function $H \ge 1$ therefore holds in
every scale $\varphi$ in which $\varphi \circ f$ satisfies its hypotheses, and $\varphi$ may be
chosen after the run; the bound is on the loss of $\varphi \circ f$. On the real line near $x^*$ the
loss $s(x^*) - s(x)$ is bounded by no constant multiple of a positive power of the distance. On
every set $S$ of real numbers within distance $2$ of $x^*$, SOO has the same possible runs on $s$
and on $-|x - x^*|$, whether or not $x^*$ belongs to $S$; when it does, $x^*$ maximizes both, and
$-|x - x^*|$ is locally smooth around it for the semi-metric $|x - y|$. DOO adds a bound $\delta(h)$
on the diameters to each value; a change of the scale of $f$ with $\delta$ kept fixed can change the
nodes that it expands (a test gives an exact example).

**Not claimed:** noisy evaluations (averages of noisy values are not compared through ranks, so
StoSOO is not covered), the choice of the semi-metric or of $\varphi$, or strictly decreasing
transforms, which turn maximization into minimization.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Section 4.1
  and Figure 2, Theorem 2 and Remark 2 (not read; unverified).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.1 and Figure 4.1, Section 4.1.1, Theorem 4.2 and its proof (not read; unverified).
-/

@[expose] public section

open Set Finset Filter Topology

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

-- A sweep for `f` is a sweep for every `g` with the same comparisons of values at the centers,
-- when the current values of `v_max` correspond: both `-∞`, or the values of one node.
private theorem SOOSweep.of_le_iff {f g : X → ℝ}
    (hfg : ∀ h j h' j', f (P.center h j) ≤ f (P.center h' j') ↔
      g (P.center h j) ≤ g (P.center h' j'))
    {n : ℕ} {e : ℕ → Node K} {htop i h : ℕ} {v : WithBot ℝ} {j : ℕ}
    (hs : P.SOOSweep f n e htop i h v j) :
    ∀ w : WithBot ℝ, (v = ⊥ ∧ w = ⊥) ∨
      (∃ m : Node K, v = f (P.center m.1 m.2) ∧ w = g (P.center m.1 m.2)) →
      P.SOOSweep g n e htop i h w j := by
  induction hs with
  | done hin hh => exact fun _ _ ↦ .done hin hh
  | stop => exact fun _ _ ↦ .stop
  | @skip i h v j hin hh hlt _ ih =>
    intro w hw
    refine .skip hin hh (fun m hm hmh ↦ ?_) (ih w hw)
    have h1 := hlt m hm hmh
    rcases hw with ⟨rfl, -⟩ | ⟨m₀, rfl, rfl⟩
    · exact absurd h1 (not_lt_bot)
    · have h2 : f (P.center m.1 m.2) < f (P.center m₀.1 m₀.2) := WithBot.coe_lt_coe.1 h1
      have h3 : ¬ g (P.center m₀.1 m₀.2) ≤ g (P.center m.1 m.2) := fun h ↦
        absurd ((hfg _ _ _ _).2 h) (not_le.2 h2)
      exact WithBot.coe_lt_coe.2 (not_le.1 h3)
  | @expand i h v j hin hh hleaf hfst hmaxf hv _ ih =>
    intro w hw
    refine .expand hin hh hleaf hfst (fun m hm hmh ↦ (hfg _ _ _ _).1 (hmaxf m hm hmh)) ?_
      (ih _ (Or.inr ⟨e i, rfl, rfl⟩))
    rcases hw with ⟨-, rfl⟩ | ⟨m₀, rfl, rfl⟩
    · exact bot_le
    · exact WithBot.coe_le_coe.2 ((hfg _ _ _ _).1 (WithBot.coe_le_coe.1 hv))

-- The rest of a run for `f` is the rest of a run for every `g` with the same comparisons.
private theorem SOORunFrom.of_le_iff {f g : X → ℝ}
    (hfg : ∀ h j h' j', f (P.center h j) ≤ f (P.center h' j') ↔
      g (P.center h j) ≤ g (P.center h' j'))
    {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K} {i : ℕ} (hr : P.SOORunFrom f hmax n e i) :
    P.SOORunFrom g hmax n e i := by
  induction hr with
  | finish => exact .finish
  | sweep hin hs _ ih => exact .sweep hin (hs.of_le_iff hfg ⊥ (Or.inl ⟨rfl, rfl⟩)) ih

-- A run for `f` is a run for every `g` with the same comparisons.
private theorem IsSOORun.of_le_iff {f g : X → ℝ}
    (hfg : ∀ h j h' j', f (P.center h j) ≤ f (P.center h' j') ↔
      g (P.center h j) ≤ g (P.center h' j'))
    {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K} {r : Node K} (hr : P.IsSOORun f hmax n e r) :
    P.IsSOORun g hmax n e r :=
  ⟨hr.runFrom.of_le_iff hfg, hr.mem, fun _ hm ↦ (hfg _ _ _ _).1 (hr.value_le hm)⟩

/-- **Two functions whose values at the centers of the cells are in the same order have the same
runs of SOO, for every depth function and every budget.** Let $P$ be a hierarchical partition of
a set $X$ with branching factor $K$ and centers $x_{h,i}$, and let $f, g : X \to \mathbb R$ satisfy
$f(x_{h,i}) \le f(x_{h',i'})$ if and only if $g(x_{h,i}) \le g(x_{h',i'})$, for all nodes $(h, i)$
and $(h', i')$. Let $h_{\max} : \mathbb N \to \mathbb N$ be a depth function, $n$ a budget,
$e_0, e_1, \dots$ nodes and $r$ a node. Then $e_0, \dots, e_{n-1}$ are the nodes expanded, in this
order, by a run of SOO on $g$ with depth function $h_{\max}$ and budget $n$ that returns the center
of $r$ if and only if they are the nodes expanded by such a run of SOO on $f$ that returns the
center of $r$.

Source: derived here. -/
theorem isSOORun_iff_of_le_iff {f g : X → ℝ}
    (hfg : ∀ h j h' j', f (P.center h j) ≤ f (P.center h' j') ↔
      g (P.center h j) ≤ g (P.center h' j'))
    {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K} {r : Node K} :
    P.IsSOORun g hmax n e r ↔ P.IsSOORun f hmax n e r :=
  ⟨fun h ↦ h.of_le_iff fun _ _ _ _ ↦ (hfg _ _ _ _).symm, fun h ↦ h.of_le_iff hfg⟩

/-- **For every function $\varphi$ that is strictly increasing on the set of values of $f$, the
runs of SOO on $\varphi \circ f$ are the runs of SOO on $f$, for every depth function and every
budget.** Let $P$ be a hierarchical partition of a set $X$ with branching factor $K$, let
$f : X \to \mathbb R$, and let $\varphi : \mathbb R \to \mathbb R$ satisfy
$\varphi(f(x)) < \varphi(f(y))$ whenever $f(x) < f(y)$. Let $h_{\max} : \mathbb N \to \mathbb N$
be a depth function, $n$ a budget, $e_0, e_1, \dots$ nodes and $r$ a node. Then
$e_0, \dots, e_{n-1}$ are the nodes expanded, in this order, by a run of SOO on $\varphi \circ f$
with depth function $h_{\max}$ and budget $n$ that returns the center of $r$ if and only if they
are the nodes expanded by such a run of SOO on $f$ that returns the center of $r$.

Source: derived here. -/
theorem isSOORun_comp_iff {f : X → ℝ} {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.range f))
    {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K} {r : Node K} :
    P.IsSOORun (φ ∘ f) hmax n e r ↔ P.IsSOORun f hmax n e r :=
  isSOORun_iff_of_le_iff fun _ _ _ _ ↦
    (hφ.le_iff_le (mem_range_self _) (mem_range_self _)).symm

/-- **If $\varphi$ is strictly increasing on the values of $f$ and $\varphi \circ f$ satisfies the
hypotheses of the loss bound of SOO, then every run of SOO on $f$ with a constant depth function
$H \ge 1$ and budget $n$ returns a point $x(n)$ with
$\varphi(f(x^*)) - \varphi(f(x(n))) \le \delta(\min(h(n), H + 1))$ for every maximizer $x^*$ of $f$,
and $f(x(n)) \ge \psi(\varphi(f(x^*)) - \delta(\min(h(n), H + 1)))$ for every $\psi$ nondecreasing
on $(-\infty, \varphi(f(x^*))]$ with $\psi(\varphi(f(y))) = f(y)$ for every $y$.**

Let $P$ be a hierarchical partition of a set $X$ with branching factor $K$, cells $X_{h,i}$ and
centers $x_{h,i}$, let $f : X \to \mathbb R$, and let $\varphi : \mathbb R \to \mathbb R$ satisfy
$\varphi(f(x)) < \varphi(f(y))$ whenever $f(x) < f(y)$; write $g = \varphi \circ f$. Let $\ell$ be
a semi-metric on $X$ such that some $x_0$ has $g(x) \le g(x_0)$ and $g(x_0) - g(x) \le \ell(x, x_0)$
for every $x$. Let $\delta : \mathbb N \to \mathbb R$ be positive and nonincreasing with
$\ell(x_{h,i}, x) \le \delta(h)$ for every node $(h, i)$ and every $x \in X_{h,i}$, let $\nu$ be a
real number such that every cell $X_{h,i}$ contains the open $\ell$-ball of radius $\nu \delta(h)$
about $x_{h,i}$, and let $d \ge 0$ and $C > 0$ be such that, for $0 < \varepsilon \le \delta(0)$,
every finite set of points $y$ with $g(y) \ge g(x_0) - \varepsilon$ whose open $\ell$-balls of
radius $\nu \varepsilon$ are pairwise disjoint has at most $C \varepsilon^{-d}$ elements. Let
$H \ge 1$ and $n \ge 0$ be integers, and let $h(n)$ be the smallest integer $h \ge 0$ with
$n \le C H \sum_{l=0}^{h} \delta(l)^{-d}$; it exists. Then $f$ attains its maximum, and every run
of SOO on $f$ with budget $n$ and the constant depth function $H$ returns a point $x(n)$ such that,
for every maximizer $x^*$ of $f$:

1. $\varphi(f(x^*)) - \varphi(f(x(n))) \le \delta(\min(h(n), H + 1))$;
2. $\psi(\varphi(f(x^*)) - \delta(\min(h(n), H + 1))) \le f(x(n))$ for every
   $\psi : \mathbb R \to \mathbb R$ that is nondecreasing on $(-\infty, \varphi(f(x^*))]$ and
   satisfies $\psi(\varphi(f(y))) = f(y)$ for every $y \in X$.

Source: item 1 is the loss bound of SOO with a constant depth function, applied to $\varphi \circ
f$, whose runs are those on $f$: R. Munos, *Optimistic optimization of a deterministic function
without the knowledge of its smoothness*, Advances in Neural Information Processing Systems 24
(NeurIPS 2011), Theorem 2 and Remark 2 (not read; unverified); R. Munos, *From Bandits to
Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*, Foundations
and Trends in Machine Learning 7(1), 2014, 1–129, Section 4.1.1, Theorem 4.2 and its proof (not
read; unverified). The form $\delta(\min(h(n), H + 1))$, the budget $n = 0$ and the range of $\nu$
are not attributed to these works. Derived here: the equality of the runs, the maximizer of $f$ and
item 2, with their proofs. -/
theorem IsSOORun.loss_comp_le {f : X → ℝ} {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.range f))
    {ℓ : SemiMetric X} (hg : IsLocallySmoothAroundMax ℓ (φ ∘ f)) {δ : ℕ → ℝ}
    (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ} (hshape : P.WellShaped ℓ δ ν)
    (hcond : NearOptimalityCondition ℓ (φ ∘ f) ν (δ 0) d C) (hd : 0 ≤ d) (hC : 0 < C)
    {H n : ℕ} (hH : 1 ≤ H) {e : ℕ → Node K} {r : Node K}
    (hrun : P.IsSOORun f (fun _ ↦ H) n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)} hn ∧
      (∃ xstar, ∀ y, f y ≤ f xstar) ∧
      ∀ xstar, (∀ y, f y ≤ f xstar) →
        φ (f xstar) - φ (f (P.center r.1 r.2)) ≤ δ (min hn (H + 1)) ∧
        ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Set.Iic (φ (f xstar))) → (∀ y, ψ (φ (f y)) = f y) →
          ψ (φ (f xstar) - δ (min hn (H + 1))) ≤ f (P.center r.1 r.2) := by
  obtain ⟨hn, hleast, hloss⟩ :=
    ((isSOORun_comp_iff hφ).2 hrun).exists_isLeast_and_loss_le hg hδ hshape hcond hd hC hH
  have hle : ∀ y z, φ (f y) ≤ φ (f z) ↔ f y ≤ f z := fun y z ↦
    hφ.le_iff_le (mem_range_self _) (mem_range_self _)
  obtain ⟨x₀, hx₀⟩ := hg
  refine ⟨hn, hleast, ⟨x₀, fun y ↦ (hle y x₀).1 (hx₀ y).1⟩, fun xstar hxs ↦ ?_⟩
  have hmax : ∀ y, (φ ∘ f) y ≤ (φ ∘ f) xstar := fun y ↦ (hle y xstar).2 (hxs y)
  rw [loss_eq_max_sub hmax] at hloss
  have hloss' : φ (f xstar) - φ (f (P.center r.1 r.2)) ≤ δ (min hn (H + 1)) := hloss
  refine ⟨hloss', fun ψ hψ hψφ ↦ ?_⟩
  have hpos := hδ.1 (min hn (H + 1))
  rw [← hψφ (P.center r.1 r.2)]
  refine hψ (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 ((hle _ _).2 (hxs _))) (by linarith)

end HierarchicalPartition

/-- **The function with a slow peak.** For real numbers $x^*$ and $x$, the value is $0$ for
$x = x^*$ and $1/\log(|x - x^*|/(2e))$ for $x \ne x^*$, where $e = \exp(1)$, $\log$ is the natural
logarithm and $1/0 = 0$.

Source: introduced here. -/
noncomputable def slowPeak (xstar x : ℝ) : ℝ :=
  if x = xstar then 0 else 1 / Real.log (|x - xstar| / (2 * Real.exp 1))

-- The function depends only on the distance to `x*`.
private theorem slowPeak_eq (xstar x : ℝ) : slowPeak xstar x = slowPeak 0 |x - xstar| := by
  by_cases hx : x = xstar
  · simp [slowPeak, hx]
  · have h : |x - xstar| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hx)
    simp only [slowPeak, hx, h, ↓reduceIte, sub_zero, abs_abs]

-- For a distance `0 < t ≤ 2`, the logarithm `log (t / (2 e))` is negative.
private theorem log_div_neg {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    Real.log (t / (2 * Real.exp 1)) < 0 := by
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  apply Real.log_neg (by positivity)
  rw [div_lt_one (by positivity)]
  linarith

-- As a function of the distance, the value decreases strictly on `[0, 2]`.
private theorem slowPeak_strictAntiOn : StrictAntiOn (slowPeak 0) (Set.Icc 0 2) := by
  intro s hs t ht hst
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have hlt := log_div_neg htpos ht.2
  have hv : slowPeak 0 t = 1 / Real.log (t / (2 * Real.exp 1)) := by
    simp [slowPeak, htpos.ne', abs_of_pos htpos]
  rw [hv]
  rcases hs.1.eq_or_lt with rfl | hspos
  · simp only [slowPeak, ↓reduceIte]
    exact one_div_neg.2 hlt
  · have hv' : slowPeak 0 s = 1 / Real.log (s / (2 * Real.exp 1)) := by
      simp [slowPeak, hspos.ne', abs_of_pos hspos]
    rw [hv', one_div_lt_one_div_of_neg hlt (log_div_neg hspos (hst.le.trans ht.2))]
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hst (by positivity))

/-- **The function $s(x) = 1/\log(|x - x^*|/(2e))$, with $s(x^*) = 0$, decreases strictly with the
distance to $x^*$ up to the distance $2$, and for every $a > 0$ and every real $L$ there are points
$x \ne x^*$ arbitrarily close to $x^*$ with $s(x^*) - s(x) > L |x - x^*|^a$.** Let $x^*$ be a real
number and $s$ the function with $s(x^*) = 0$ and $s(x) = 1/\log(|x - x^*|/(2e))$ for $x \ne x^*$,
where $e = \exp(1)$. Then:

1. $s(x^*) = 0$;
2. $s(y) < s(x)$ for all real $x$ and $y$ with $|x - x^*| < |y - x^*| \le 2$, so that $s(x) < 0$
   for every real $x \ne x^*$ with $|x - x^*| \le 2$;
3. for every real $a > 0$, every real $L$ and every $\varepsilon > 0$ there is a real $x$ with
   $0 < |x - x^*| < \varepsilon$ and $L |x - x^*|^a < s(x^*) - s(x)$, with the real power.

Source: derived here. -/
theorem slowPeak_rises_slowly (xstar : ℝ) :
    slowPeak xstar xstar = 0 ∧
      (∀ x y, |x - xstar| < |y - xstar| → |y - xstar| ≤ 2 →
        slowPeak xstar y < slowPeak xstar x) ∧
      ∀ a : ℝ, 0 < a → ∀ L ε : ℝ, 0 < ε → ∃ x, 0 < |x - xstar| ∧ |x - xstar| < ε ∧
        L * |x - xstar| ^ a < slowPeak xstar xstar - slowPeak xstar x := by
  have h0 : slowPeak xstar xstar = 0 := by simp [slowPeak]
  refine ⟨h0, fun x y hxy hy2 ↦ ?_, fun a ha L ε hε ↦ ?_⟩
  · rw [slowPeak_eq xstar x, slowPeak_eq xstar y]
    exact slowPeak_strictAntiOn ⟨abs_nonneg _, hxy.le.trans hy2⟩ ⟨abs_nonneg _, hy2⟩ hxy
  · set c : ℝ := Real.log 2 + 1
    -- `t ^ a * (c - log t) → 0` as `t → 0+`.
    have hlim : Tendsto (fun t : ℝ ↦ t ^ a * (c - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
        rw [Real.zero_rpow ha.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := tendsto_log_mul_rpow_nhdsGT_zero ha
      have h3 := (h1.const_mul c).sub h2
      simp only [mul_zero, sub_zero] at h3
      refine h3.congr' (Eventually.of_forall fun t ↦ ?_)
      ring
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ^ a * (c - Real.log t) < 1 / (|L| + 1) ∧ t < min ε 1 ∧ 0 < t := by
      refine (hlim.eventually (gt_mem_nhds (by positivity))).and (Filter.Eventually.and ?_ ?_)
      · exact nhdsWithin_le_nhds (gt_mem_nhds (lt_min hε one_pos))
      · exact self_mem_nhdsWithin
    obtain ⟨t, ht, htm, htpos⟩ := hev.exists
    refine ⟨xstar + t, by simpa [abs_of_pos htpos] using htpos, ?_, ?_⟩
    · simpa [abs_of_pos htpos] using htm.trans_le (min_le_left _ _)
    · have hne : xstar + t ≠ xstar := by linarith
      have habs : |xstar + t - xstar| = t := by simp [abs_of_pos htpos]
      have hlog : Real.log (t / (2 * Real.exp 1)) = -(c - Real.log t) := by
        rw [Real.log_div htpos.ne' (by positivity), Real.log_mul (by norm_num)
          (Real.exp_pos 1).ne', Real.log_exp]
        ring
      have hcpos : 0 < c - Real.log t := by
        have : Real.log t < 0 := Real.log_neg htpos (htm.trans_le (min_le_right _ _))
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      rw [h0]
      simp only [slowPeak, hne, ↓reduceIte, habs, hlog]
      rw [one_div_neg_eq_neg_one_div, zero_sub, neg_neg, lt_div_iff₀ hcpos]
      have hta : 0 ≤ t ^ a := Real.rpow_nonneg htpos.le a
      have h1 : L * t ^ a * (c - Real.log t) ≤ |L| * (t ^ a * (c - Real.log t)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self L) (mul_nonneg hta hcpos.le)
      have h2 : |L| * (t ^ a * (c - Real.log t)) ≤ |L| * (1 / (|L| + 1)) :=
        mul_le_mul_of_nonneg_left ht.le (abs_nonneg L)
      have h3 : |L| * (1 / (|L| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      linarith

/-- **On every set $S$ of real numbers within distance $2$ of a real $x^*$, the runs of SOO on
$s(x) = 1/\log(|x - x^*|/(2e))$, with $s(x^*) = 0$, are the runs of SOO on $x \mapsto -|x - x^*|$,
for every hierarchical partition of $S$, every depth function and every budget.** Let $x^*$ be a
real number, $S$ a set of real numbers with $|x - x^*| \le 2$ for every $x \in S$, $P$ a
hierarchical partition of $S$ with branching factor $K$, and $s$ the function with $s(x^*) = 0$
and $s(x) = 1/\log(|x - x^*|/(2e))$ for $x \ne x^*$, where $e = \exp(1)$. Let
$h_{\max} : \mathbb N \to \mathbb N$ be a depth function, $n$ a budget, $e_0, e_1, \dots$ nodes
and $r$ a node. Then $e_0, \dots, e_{n-1}$ are the nodes expanded, in this order, by a run of SOO
on $s$ with depth function $h_{\max}$ and budget $n$ that returns the center of $r$ if and only if
they are the nodes expanded by such a run of SOO on $x \mapsto -|x - x^*|$ that returns the center
of $r$.

Source: derived here. -/
theorem isSOORun_slowPeak_iff {S : Set ℝ} {xstar : ℝ} (hS : ∀ x ∈ S, |x - xstar| ≤ 2)
    (P : HierarchicalPartition S K) {hmax : ℕ → ℕ} {n : ℕ} {e : ℕ → Node K} {r : Node K} :
    P.IsSOORun (fun x ↦ slowPeak xstar x) hmax n e r ↔
      P.IsSOORun (fun x ↦ -|(x : ℝ) - xstar|) hmax n e r := by
  have hmono : StrictMonoOn (fun u ↦ slowPeak 0 (-u))
      (Set.range fun x : S ↦ -|(x : ℝ) - xstar|) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    simp only [neg_neg]
    refine slowPeak_strictAntiOn ⟨abs_nonneg _, ?_⟩ ⟨abs_nonneg _, ?_⟩ ?_
    · simpa using hS y y.2
    · simpa using hS x x.2
    · linarith
  have h := HierarchicalPartition.isSOORun_comp_iff hmono (P := P) (hmax := hmax) (n := n)
    (e := e) (r := r)
  have hfun : ((fun u ↦ slowPeak 0 (-u)) ∘ fun x : S ↦ -|(x : ℝ) - xstar|) =
      fun x : S ↦ slowPeak xstar x := by
    funext x
    simp [slowPeak_eq xstar x]
  rwa [hfun] at h

end Cslib.MachineLearning.OptimisticOptimization
