/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
public import MathlibExt.Analysis.Convex.GradientDescent
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A common lower bound on the change in each objective after one step

A model is trained for several rewards at once, or for several kinds of problems. A step along the
mean of the gradients of the objectives can lower one of them to first order. The point $d$ of least
norm of the convex hull $C$ of the gradients $g_1, \dots, g_n$ is a direction along which all of
them rise to first order, as long as no weighted mean of the gradients vanishes, and a step $\eta d$
with $\eta \ge 0$ changes each of them by at least $\eta(1 - L\eta/2)\|d\|^2$ when they have
quadratic lower bounds with the constant $L$. The gradients are assumed exact.

For $n \ge 1$ vectors $g_i$ of a real inner product space:

* **The shortest combination.** $C$ has exactly one point $d$ of least norm,
  $\langle g_i, d\rangle \ge \|d\|^2$ for every $i$, with equality for every $i$ of positive weight
  in any way of writing $d$ as a combination of the $g_i$ with nonnegative weights of sum $1$; and
  $d$ is the only point of $C$ with these inequalities.
* **The best common slope.** For every $v$ with $\|v\| \le 1$,
  $\min_i \langle g_i, v\rangle \le \|d\|$, with equality for $v = d/\|d\|$ when $d \ne 0$. A
  direction $v$ with $\langle g_i, v\rangle > 0$ for every $i$ exists exactly when $d \ne 0$, that
  is, when $0 \notin C$; so $d = 0$ exactly when some weighted mean of the gradients, with
  nonnegative weights of sum $1$, vanishes.
* **One step.** If $f_i(x + u) \ge f_i(x) + \langle g_i, u\rangle - \frac{L}{2}\|u\|^2$ for all $u$
  and $i$, then $f_i(x + \eta d) \ge f_i(x) + \eta(1 - L\eta/2)\|d\|^2$ for every $\eta \ge 0$ and
  every $i$; with $L > 0$ and $\eta = 1/L$, every objective gains at least $\|d\|^2/(2L)$. In a
  Hilbert space this holds for differentiable objectives whose gradients are $L$-Lipschitz, with
  $g_i$ their gradients at $x$.
* **The mean can hurt.** For the gradients $(1, 0)$ and $(-2, 1)$ in the plane, the mean has inner
  product $-1/2$ with the first, while $d = (1/10, 3/10)$ has inner product $1/10$ with both.

Nothing is said about where repeated steps lead.

## Statements

* `minNormCombination_spec`: the shortest combination.
* `inf_inner_le_norm_minNormCombination`: the best common slope.
* `le_apply_add_smul_minNormCombination`: one step, under quadratic lower bounds.
* `le_apply_add_smul_minNormCombination_gradient`: one step, for Lipschitz gradients.
* `minNormCombination_example`: the mean can hurt.

## Proof

The point $d$ is the projection of $0$ onto the compact convex set $C$, and the variational
inequality of the projection gives $\langle d, c\rangle \ge \|d\|^2$ for every $c \in C$; the least
norm and the uniqueness follow by the Cauchy–Schwarz inequality and the expansion of $\|d - d'\|^2$.
A half-space that contains the $g_i$ contains $C$, which gives the characterization and the bound on
the smallest slope. The step bound inserts $u = \eta d$ in the quadratic lower bound; for Lipschitz
gradients the lower bound is the descent lemma applied to $-f_i$.

## References

* J.-A. Désidéri, *Multiple-gradient descent algorithm (MGDA) for multiobjective optimization*,
  Comptes Rendus Mathématique 350, 2012 (not read; unverified).
* P. Gordan, *Über die Auflösung linearer Gleichungen mit reellen Coefficienten*, Mathematische
  Annalen 6, 1873 (not read; unverified).
* D. G. Luenberger, *Optimization by Vector Space Methods*, Wiley, 1969 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Analysis.InnerProductSpace.ConvexProjection
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Convex.CommonAscentDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Point of least norm of the convex hull of finitely many vectors.** Let $H$ be a real inner
product space and $g_1, \dots, g_n$ vectors of $H$, $n \ge 1$, and let $C$ be their convex hull, the
set of the combinations $\sum_i w_i g_i$ with nonnegative weights $w_i$ of sum $1$. The point is the
projection of $0$ onto $C$.

Source: the point of least norm of the convex hull of the gradients of J.-A. Désidéri,
*Multiple-gradient descent algorithm (MGDA) for multiobjective optimization*, Comptes Rendus
Mathématique 350, 2012 (not read; unverified). -/
noncomputable def minNormCombination (g : ι → H) : H :=
  convexProjection (convexHull ℝ (Set.range g)) 0

omit [Fintype ι] [Nonempty ι] in
-- The convex hull of finitely many vectors is complete.
private theorem isComplete_convexHull [Finite ι] (g : ι → H) :
    IsComplete (convexHull ℝ (Set.range g)) :=
  ((Set.finite_range g).isCompact_convexHull ℝ).isComplete

omit [Fintype ι] in
-- The convex hull of finitely many vectors, at least one, is nonempty.
private theorem convexHull_nonempty (g : ι → H) : (convexHull ℝ (Set.range g)).Nonempty :=
  convexHull_nonempty_iff.2 (Set.range_nonempty g)

omit [Fintype ι] in
-- The least-norm point lies in the convex hull.
private theorem mem_convexHull [Finite ι] (g : ι → H) :
    minNormCombination g ∈ convexHull ℝ (Set.range g) :=
  convexProjection_mem (convexHull_nonempty g) (isComplete_convexHull g) (convex_convexHull ℝ _) 0

omit [Fintype ι] in
-- The variational inequality at `0`: every point `c` of the hull has `‖d‖² ≤ ⟪d, c⟫`.
private theorem norm_sq_le_inner [Finite ι] (g : ι → H) {c : H}
    (hc : c ∈ convexHull ℝ (Set.range g)) :
    ‖minNormCombination g‖ ^ 2 ≤ inner ℝ (minNormCombination g) c := by
  have h := convexProjection_variational (convexHull_nonempty g) (isComplete_convexHull g)
    (convex_convexHull ℝ _) 0 c hc
  change inner ℝ (0 - minNormCombination g) (c - minNormCombination g) ≤ 0 at h
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith

omit [Fintype ι] [Nonempty ι] in
-- A half-space containing the vectors contains their convex hull.
private theorem inner_le_of_mem_convexHull (g : ι → H) (v : H) {a : ℝ}
    (ha : ∀ i, a ≤ inner ℝ (g i) v) {c : H} (hc : c ∈ convexHull ℝ (Set.range g)) :
    a ≤ inner ℝ c v := by
  have hconv : Convex ℝ {c : H | a ≤ inner ℝ c v} := by
    have := convex_halfSpace_ge (innerSL ℝ v).toLinearMap.isLinear a
    simpa [real_inner_comm] using this
  refine convexHull_min ?_ hconv hc
  rintro _ ⟨i, rfl⟩
  exact ha i

omit [Fintype ι] [Nonempty ι] in
-- A point `d` with `‖d‖² ≤ ⟪d, c⟫` for every `c` of a set has norm at most that of every `c`.
private theorem norm_le_of_norm_sq_le_inner {d c : H} (h : ‖d‖ ^ 2 ≤ ⟪d, c⟫) : ‖d‖ ≤ ‖c‖ := by
  by_contra hlt
  push Not at hlt
  have h1 := real_inner_le_norm d c
  nlinarith [mul_pos (lt_of_le_of_lt (norm_nonneg c) hlt) (sub_pos.2 hlt)]

omit [Fintype ι] [Nonempty ι] in
-- Two points `d`, `d'` of equal norm with `‖d‖² ≤ ⟪d, d'⟫` are equal.
private theorem eq_of_norm_eq_of_norm_sq_le_inner {d d' : H} (hn : ‖d'‖ = ‖d‖)
    (h : ‖d‖ ^ 2 ≤ ⟪d, d'⟫) : d' = d := by
  have h1 := norm_sub_sq_real d' d
  rw [hn, real_inner_comm] at h1
  have h2 : ‖d' - d‖ ^ 2 ≤ 0 := by linarith
  have h3 : ‖d' - d‖ = 0 := by nlinarith [norm_nonneg (d' - d)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-! ### The theorems -/

/-- **The convex hull of $n \ge 1$ vectors has exactly one point $d$ of least norm, and every
vector has an inner product at least $\|d\|^2$ with it.** Let $H$ be a real inner product space,
not necessarily complete, and let $g_1, \dots, g_n$ be $n \ge 1$ vectors of $H$, let $C$ be their
convex hull, the set of the combinations $\sum_i w_i g_i$ with nonnegative weights $w_i$ of sum
$1$, and let $d$ be the point of $C$ nearest to $0$. Then:

1. $d \in C$, $\|d\| \le \|c\|$ for every $c \in C$, and no other point of $C$ has this property;
2. $\langle g_i, d\rangle \ge \|d\|^2$ for every $i$;
3. a point $d'$ of $C$ with $\langle g_i, d'\rangle \ge \|d'\|^2$ for every $i$ is $d$;
4. if $d = \sum_i w_i g_i$ with nonnegative weights $w_i$ of sum $1$, then
   $\langle g_i, d\rangle = \|d\|^2$ for every $i$ with $w_i > 0$.

Source: item 1 is the nearest-point theorem for a nonempty complete convex set, applied to $C$ and
$0$. Item 2 is from J.-A. Désidéri, *Multiple-gradient descent algorithm (MGDA) for multiobjective
optimization*, Comptes Rendus Mathématique 350, 2012 (not read; unverified). Items 3 and 4 follow
here by convexity and by summing the weighted gaps, respectively. -/
theorem minNormCombination_spec (g : ι → H) :
    minNormCombination g ∈ convexHull ℝ (Set.range g) ∧
    (∀ c ∈ convexHull ℝ (Set.range g), ‖minNormCombination g‖ ≤ ‖c‖) ∧
    (∀ d ∈ convexHull ℝ (Set.range g), (∀ c ∈ convexHull ℝ (Set.range g), ‖d‖ ≤ ‖c‖) →
      d = minNormCombination g) ∧
    (∀ i, ‖minNormCombination g‖ ^ 2 ≤ ⟪g i, minNormCombination g⟫) ∧
    (∀ d ∈ convexHull ℝ (Set.range g), (∀ i, ‖d‖ ^ 2 ≤ ⟪g i, d⟫) → d = minNormCombination g) ∧
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∑ i, w i • g i = minNormCombination g →
      ∀ i, 0 < w i → ⟪g i, minNormCombination g⟫ = ‖minNormCombination g‖ ^ 2 := by
  set d := minNormCombination g with hd_def
  have hd := mem_convexHull g
  have hvar : ∀ c ∈ convexHull ℝ (Set.range g), ‖d‖ ^ 2 ≤ ⟪d, c⟫ := fun c hc ↦
    norm_sq_le_inner g hc
  have hleast : ∀ c ∈ convexHull ℝ (Set.range g), ‖d‖ ≤ ‖c‖ := fun c hc ↦
    norm_le_of_norm_sq_le_inner (hvar c hc)
  have huniq : ∀ d' ∈ convexHull ℝ (Set.range g),
      (∀ c ∈ convexHull ℝ (Set.range g), ‖d'‖ ≤ ‖c‖) → d' = d := fun d' hd' h ↦
    eq_of_norm_eq_of_norm_sq_le_inner (le_antisymm (h d hd) (hleast d' hd')) (hvar d' hd')
  have hineq : ∀ i, ‖d‖ ^ 2 ≤ ⟪g i, d⟫ := fun i ↦ by
    rw [real_inner_comm]
    exact hvar (g i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  refine ⟨hd, hleast, huniq, hineq, fun d' hd' h ↦ ?_, fun w hw0 hw1 hwd i hi ↦ ?_⟩
  · refine huniq d' hd' fun c hc ↦ norm_le_of_norm_sq_le_inner ?_
    rw [real_inner_comm]
    exact inner_le_of_mem_convexHull g d' h hc
  · -- the weighted gaps to `‖d‖²` are nonnegative and add up to `0`
    have hsum : ∑ j, w j * (⟪g j, d⟫ - ‖d‖ ^ 2) = 0 := by
      have h1 : ∑ j, w j * ⟪g j, d⟫ = ⟪∑ j, w j • g j, d⟫ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hwd, real_inner_self_eq_norm_sq] at h1
      simp only [mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hw1, one_mul, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw0 j) (sub_nonneg.2 (hineq j))).1 hsum i (mem_univ i)
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h hi.ne'
    · linarith

/-- **The largest value over the unit ball of the smallest inner product with $n \ge 1$ vectors is
the norm of the point $d$ of least norm of their convex hull; a direction with a positive inner
product with all of them exists exactly when $d \ne 0$, that is, when $0$ is not in the hull.** Let
$H$ be a real inner product space, not necessarily complete, and let $g_1, \dots, g_n$ be $n \ge 1$
vectors of $H$, let $C$ be their convex hull, the set of the combinations $\sum_i w_i g_i$ with
nonnegative weights $w_i$ of sum $1$, and let $d$ be the point of $C$ nearest to $0$, which is its
point of least norm. Then:

1. $\min_i \langle g_i, v\rangle \le \|d\|$ for every $v \in H$ with $\|v\| \le 1$;
2. if $d \ne 0$, then $\min_i \langle g_i, d/\|d\|\rangle = \|d\|$;
3. there is a $v \in H$ with $\langle g_i, v\rangle > 0$ for every $i$ exactly when $d \ne 0$;
4. $d = 0$ exactly when $0 \in C$.

Source: items 1 and 2 are the minimum norm duality for the distance from $0$ to the convex set $C$,
see D. G. Luenberger, *Optimization by Vector Space Methods*, Wiley, 1969 (not read; unverified),
whose maximum over the unit ball is attained, here at $d/\|d\|$; items 3 and 4 together are an
alternative of the kind of Gordan's theorem, P. Gordan, *Über die Auflösung linearer Gleichungen mit
reellen Coefficienten*, Mathematische Annalen 6, 1873 (not read; unverified), here for finitely many
vectors of an inner product space. Derived here: the form for finitely many vectors of an inner
product space that need not be complete, with its proof. The use of the point of least norm of the
convex hull of the gradients as a direction common to all the objectives is from J.-A. Désidéri,
*Multiple-gradient descent algorithm (MGDA) for multiobjective optimization*, Comptes Rendus
Mathématique 350, 2012 (not read; unverified). -/
theorem inf_inner_le_norm_minNormCombination (g : ι → H) :
    (∀ v : H, ‖v‖ ≤ 1 → univ.inf' univ_nonempty (fun i ↦ ⟪g i, v⟫) ≤ ‖minNormCombination g‖) ∧
    (minNormCombination g ≠ 0 →
      univ.inf' univ_nonempty (fun i ↦ ⟪g i, ‖minNormCombination g‖⁻¹ • minNormCombination g⟫) =
        ‖minNormCombination g‖) ∧
    ((∃ v : H, ∀ i, 0 < ⟪g i, v⟫) ↔ minNormCombination g ≠ 0) ∧
    (minNormCombination g = 0 ↔ (0 : H) ∈ convexHull ℝ (Set.range g)) := by
  set d := minNormCombination g with hd_def
  obtain ⟨hd, hleast, -, hineq, -, -⟩ := minNormCombination_spec g
  have hball : ∀ v : H, ‖v‖ ≤ 1 → univ.inf' univ_nonempty (fun i ↦ ⟪g i, v⟫) ≤ ‖d‖ := by
    intro v hv
    have h1 := inner_le_of_mem_convexHull g v (a := univ.inf' univ_nonempty (fun i ↦ ⟪g i, v⟫))
      (fun i ↦ Finset.inf'_le (fun i ↦ ⟪g i, v⟫) (mem_univ i)) hd
    have h2 := real_inner_le_norm d v
    have h3 : ‖d‖ * ‖v‖ ≤ ‖d‖ := mul_le_of_le_one_right (norm_nonneg d) hv
    linarith
  refine ⟨hball, fun hd0 ↦ ?_, ⟨fun ⟨v, hv⟩ hd0 ↦ ?_, fun hd0 ↦ ⟨d, fun i ↦ ?_⟩⟩, ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩⟩
  · have hn : 0 < ‖d‖ := norm_pos_iff.2 hd0
    refine le_antisymm (hball _ ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [real_inner_smul_right]
      have := hineq i
      rw [le_inv_mul_iff₀ hn]
      nlinarith
  · have hpos : 0 < univ.inf' univ_nonempty (fun i ↦ ⟪g i, v⟫) :=
      (Finset.lt_inf'_iff _).2 fun i _ ↦ hv i
    have h0 : (0 : H) ∈ convexHull ℝ (Set.range g) := hd0 ▸ hd
    have := inner_le_of_mem_convexHull g v (a := univ.inf' univ_nonempty (fun i ↦ ⟪g i, v⟫))
      (fun i ↦ Finset.inf'_le (fun i ↦ ⟪g i, v⟫) (mem_univ i)) h0
    rw [inner_zero_left] at this
    linarith
  · have := hineq i
    have : 0 < ‖d‖ ^ 2 := by positivity
    linarith
  · exact h ▸ hd
  · have := hleast 0 h
    rw [norm_zero] at this
    exact norm_le_zero_iff.1 this

omit [Fintype ι] in
/-- **For objectives with quadratic lower bounds, the change in each objective after a step $\eta
\ge 0$ along the point $d$ of least norm of the convex hull of the vectors in these bounds is at
least $\eta(1 - L\eta/2)\|d\|^2$.** Let $H$ be a real inner product space, not necessarily complete,
let $g_1, \dots, g_n$ be $n \ge 1$ vectors of $H$, let $C$ be their convex hull, the set of the
combinations $\sum_i w_i g_i$ with nonnegative weights $w_i$ of sum $1$, and let $d$ be the point of
$C$ nearest to $0$, which is its point of least norm. Let $f_1, \dots, f_n$ be real functions on
$H$, $x \in H$ and $L$ a real number with $f_i(x + u) \ge f_i(x) + \langle g_i, u\rangle -
\frac{L}{2}\|u\|^2$ for all $u \in H$ and every $i$. Then:

1. $f_i(x + \eta d) \ge f_i(x) + \eta (1 - L\eta/2) \|d\|^2$ for every $\eta \ge 0$ and every $i$;
2. if $L > 0$, then $f_i(x + d/L) \ge f_i(x) + \|d\|^2/(2L)$ for every $i$.

Source: derived here. The use of the point of least norm of the convex hull of the gradients as a
direction common to all the objectives is from J.-A. Désidéri, *Multiple-gradient descent algorithm
(MGDA) for multiobjective optimization*, Comptes Rendus Mathématique 350, 2012 (not read;
unverified). -/
theorem le_apply_add_smul_minNormCombination [Finite ι] (g : ι → H) (f : ι → H → ℝ) (x : H)
    (L : ℝ)
    (hf : ∀ i u, f i x + ⟪g i, u⟫ - L / 2 * ‖u‖ ^ 2 ≤ f i (x + u)) :
    (∀ η : ℝ, 0 ≤ η → ∀ i, f i x + η * (1 - L * η / 2) * ‖minNormCombination g‖ ^ 2 ≤
      f i (x + η • minNormCombination g)) ∧
    (0 < L → ∀ i, f i x + ‖minNormCombination g‖ ^ 2 / (2 * L) ≤
      f i (x + L⁻¹ • minNormCombination g)) := by
  have := Fintype.ofFinite ι
  set d := minNormCombination g with hd_def
  have hineq := (minNormCombination_spec g).2.2.2.1
  have hstep : ∀ η : ℝ, 0 ≤ η → ∀ i, f i x + η * (1 - L * η / 2) * ‖d‖ ^ 2 ≤
      f i (x + η • d) := by
    intro η hη i
    have h1 := hf i (η • d)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη] at h1
    have h2 := mul_le_mul_of_nonneg_left (hineq i) hη
    nlinarith
  refine ⟨hstep, fun hL i ↦ ?_⟩
  have := hstep L⁻¹ (inv_nonneg.2 hL.le) i
  have heq : L⁻¹ * (1 - L * L⁻¹ / 2) * ‖d‖ ^ 2 = ‖d‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rwa [heq] at this

-- The gradient of the opposite of a function is the opposite of its gradient.
private theorem gradient_neg' [CompleteSpace H] (f : H → ℝ) : gradient (-f) = -gradient f := by
  funext y
  simp [gradient, fderiv_neg]

omit [Fintype ι] in
/-- **For objectives with $L$-Lipschitz gradients in a real Hilbert space, the change in each
objective after a step $\eta \ge 0$ along the point $d$ of least norm of the convex hull of the
gradients is at least $\eta(1 - L\eta/2)\|d\|^2$.** Let $H$ be a real Hilbert space, let $f_1,
\dots, f_n$ be $n \ge 1$ differentiable real functions on $H$ whose gradients are $L$-Lipschitz for
some $L \ge 0$, and let $x \in H$. Let $C$ be the convex hull of the gradients $\nabla f_1(x),
\dots, \nabla f_n(x)$, the set of their combinations with nonnegative weights of sum $1$, and let
$d$ be the point of $C$ nearest to $0$, which is its point of least norm. Then:

1. $f_i(x + \eta d) \ge f_i(x) + \eta (1 - L\eta/2) \|d\|^2$ for every $\eta \ge 0$ and every $i$;
2. if $L > 0$, then $f_i(x + d/L) \ge f_i(x) + \|d\|^2/(2L)$ for every $i$.

Source: derived here. The use of the point of least norm of the convex hull of the gradients as a
direction common to all the objectives is from J.-A. Désidéri, *Multiple-gradient descent algorithm
(MGDA) for multiobjective optimization*, Comptes Rendus Mathématique 350, 2012 (not read;
unverified). -/
theorem le_apply_add_smul_minNormCombination_gradient [Finite ι] [CompleteSpace H]
    (f : ι → H → ℝ) {L : ℝ} (hL : 0 ≤ L) (hdiff : ∀ i, Differentiable ℝ (f i))
    (hsmooth : ∀ i, LipschitzWith ⟨L, hL⟩ (gradient (f i))) (x : H) :
    (∀ η : ℝ, 0 ≤ η → ∀ i, f i x + η * (1 - L * η / 2) *
        ‖minNormCombination (fun j ↦ gradient (f j) x)‖ ^ 2 ≤
      f i (x + η • minNormCombination (fun j ↦ gradient (f j) x))) ∧
    (0 < L → ∀ i, f i x + ‖minNormCombination (fun j ↦ gradient (f j) x)‖ ^ 2 / (2 * L) ≤
      f i (x + L⁻¹ • minNormCombination (fun j ↦ gradient (f j) x))) := by
  refine le_apply_add_smul_minNormCombination _ f x L fun i u ↦ ?_
  have h := MetaMathlibExt.gradientDescent_descent_lemma hL (hdiff i).neg
    (by rw [gradient_neg']; exact (hsmooth i).neg) x u
  simp only [gradient_neg', Pi.neg_apply, inner_neg_left] at h
  linarith

/-- **For the gradients $(1, 0)$ and $(-2, 1)$ the mean has a negative inner product with the
first, while the point of least norm of the segment between them, $(1/10, 3/10)$, has the inner
product $1/10$ with both.** In the Euclidean plane let $g_1 = (1, 0)$ and $g_2 = (-2, 1)$. Then:

1. the mean $(g_1 + g_2)/2$ has inner product $-1/2$ with $g_1$;
2. the point of least norm of the segment between $g_1$ and $g_2$ is $d = (1/10, 3/10)$;
3. $\langle g_1, d\rangle = \langle g_2, d\rangle = 1/10$.

Source: derived here. -/
theorem minNormCombination_example :
    ⟪!₂[(1 : ℝ), 0], (1 / 2 : ℝ) • (!₂[(1 : ℝ), 0] + !₂[-2, 1])⟫ = -1 / 2 ∧
    minNormCombination ![!₂[(1 : ℝ), 0], !₂[-2, 1]] = !₂[1 / 10, 3 / 10] ∧
    ∀ i, ⟪![!₂[(1 : ℝ), 0], !₂[-2, 1]] i, minNormCombination ![!₂[(1 : ℝ), 0], !₂[-2, 1]]⟫ =
      1 / 10 := by
  set g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[-2, 1]] with hg
  have hmem : !₂[(1 : ℝ) / 10, 3 / 10] ∈ convexHull ℝ (Set.range g) := by
    have h0 : g 0 ∈ convexHull ℝ (Set.range g) := subset_convexHull ℝ _ ⟨0, rfl⟩
    have h1 : g 1 ∈ convexHull ℝ (Set.range g) := subset_convexHull ℝ _ ⟨1, rfl⟩
    have h := convex_convexHull ℝ (Set.range g) h0 h1 (a := 7 / 10) (b := 3 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    ext k
    fin_cases k <;> simp [hg]
    norm_num
  have hinner : ∀ i, ⟪g i, !₂[(1 : ℝ) / 10, 3 / 10]⟫ = 1 / 10 := by
    intro i
    fin_cases i <;> simp [hg, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hnorm : ‖!₂[(1 : ℝ) / 10, 3 / 10]‖ ^ 2 = 1 / 10 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two]
    norm_num
  have hd : minNormCombination g = !₂[1 / 10, 3 / 10] :=
    ((minNormCombination_spec g).2.2.2.2.1 _ hmem fun i ↦ by rw [hnorm, hinner i]).symm
  refine ⟨?_, hd, fun i ↦ by rw [hd, hinner i]⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

end MathlibExt.Analysis.Convex.CommonAscentDirection
