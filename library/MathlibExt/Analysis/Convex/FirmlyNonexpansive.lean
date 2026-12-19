/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
import Mathlib.Tactic.Module
import MathlibExt.Analysis.Convex.Cocoercivity

/-!
# Firmly nonexpansive and averaged operators

Let `H` be a real inner product space and `D ⊆ H`. An operator `T : D → H` is a function on the
subtype `D`, whose points are coerced to `H`. It is *firmly nonexpansive* if
`‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫` for all `x, y ∈ D`, and, for `α ∈ (0, 1]`, it is
*`α`-averaged* if `T = (1 - α) I + α N` for some nonexpansive operator `N : D → H`. Here an
operator `N : D → H` is nonexpansive when `‖N x - N y‖ ≤ ‖x - y‖` for all `x, y ∈ D`, that is,
when it is `1`-Lipschitz (`LipschitzWith 1 N`) for the distance that `D` inherits from `H`; it
need not map `D` into itself.

## Main definitions

* `IsFirmlyNonexpansive T`: the operator `T : D → H` is firmly nonexpansive.
* `IsAveraged α T`: `α ∈ (0, 1]` and the operator `T : D → H` is `α`-averaged.

## Main results

* `isFirmlyNonexpansive_iff_norm_sub_sq_add_norm_sub_sq_le`,
  `isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub`: `T` is firmly nonexpansive if and only
  if `‖T x - T y‖ ^ 2 + ‖(I - T) x - (I - T) y‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all `x, y ∈ D`, and if and
  only if `2 T - I` is nonexpansive.
* `isAveraged_iff_norm_sub_sq_add_div_mul_norm_sub_sq_le`,
  `norm_sub_sq_add_div_mul_norm_sub_sq_le_iff`, `isAveraged_iff_norm_sub_sq_sub_inner_add_nonpos`:
  the quadratic inequality that characterizes `α`-averaged operators, and its form with cleared
  denominators.
* `isFirmlyNonexpansive_iff_isAveraged_one_half`, `isAveraged_one_iff_lipschitzWith_one`: the
  firmly nonexpansive operators are the `1 / 2`-averaged ones, and the `1`-averaged operators are
  the nonexpansive ones.
* `isFirmlyNonexpansive_domRestrict_convexProjection`: the nearest-point projection onto a
  nonempty closed convex subset of a real Hilbert space is firmly nonexpansive.
* `isAveraged_domRestrict_sub_smul_gradient`: for a convex differentiable function `f` with
  `L`-Lipschitz gradient and `0 < h ≤ 2 / L`, the gradient step `I - h ∇f` is
  `h L / 2`-averaged.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
  p. 69, and Proposition 4.4, p. 70,
  [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
* P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive
  operators", arXiv:1407.5100v2 (2014), Definition 1.1 and Proposition 2.1, p. 2.
-/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace MathlibExt.Analysis.Convex.FirmlyNonexpansive

open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Firmly nonexpansive operator.** Let $H$ be a real inner product space and $D \subseteq H$,
possibly empty. An operator $T : D \to H$ is firmly nonexpansive if for all $x, y \in D$

$$\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle.$$

Source: H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
p. 69, and Proposition 4.4, p. 70,
[doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5). The source takes $D$
nonempty; the empty case is derived here. -/
def IsFirmlyNonexpansive {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, (x : H) - y⟫_ℝ

/-- **Averaged operator.** Let $H$ be a real inner product space, $D \subseteq H$, possibly
empty, and $\alpha \in \mathbb{R}$. An operator $T : D \to H$ is $\alpha$-averaged if
$\alpha \in (0, 1]$ and there is a nonexpansive operator $N : D \to H$, that is, one with
$\|Nx - Ny\| \le \|x - y\|$ for all $x, y \in D$, such that $T = (1 - \alpha) I + \alpha N$:
$Tx = (1 - \alpha) x + \alpha N x$ for every $x \in D$. So no operator is $\alpha$-averaged when
$\alpha \notin (0, 1]$; $\alpha = 1$ is included, as on the page.

Source: P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged
nonexpansive operators", arXiv:1407.5100v2 (2014), Definition 1.1, p. 2, which takes $D$ nonempty,
$\alpha \in (0, 1)$ and $T$ nonexpansive (which the decomposition implies); the case $\alpha = 1$ is
added here. -/
def IsAveraged {D : Set H} (α : ℝ) (T : D → H) : Prop :=
  α ∈ Set.Ioc 0 1 ∧ ∃ N : D → H, LipschitzWith 1 N ∧ ∀ x, T x = (1 - α) • (x : H) + α • N x

/-- The square of `‖u - c • d‖`, expanded. -/
private theorem norm_sub_smul_sq (u d : H) (c : ℝ) :
    ‖u - c • d‖ ^ 2 = ‖u‖ ^ 2 - 2 * c * ⟪u, d⟫_ℝ + c ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The two inequalities of firm nonexpansiveness, for one pair of points: `u = T x - T y` and
`d = x - y`. -/
private theorem norm_sq_le_inner_iff_norm_sq_add_norm_sub_sq_le (u d : H) :
    ‖u‖ ^ 2 ≤ ⟪u, d⟫_ℝ ↔ ‖u‖ ^ 2 + ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm u d]
  constructor <;> intro h <;> linarith

/-- Firm nonexpansiveness and nonexpansiveness of `2 T - I`, for one pair of points:
`u = T x - T y` and `d = x - y`. -/
private theorem norm_sq_le_inner_iff_norm_two_smul_sub_sq_le (u d : H) :
    ‖u‖ ^ 2 ≤ ⟪u, d⟫_ℝ ↔ ‖(2 : ℝ) • u - d‖ ^ 2 ≤ ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_two, mul_pow]
  constructor <;> intro h <;> nlinarith

/-- The averagedness inequality and its form with cleared denominators, for one pair of points:
`u = T x - T y` and `d = x - y`. -/
private theorem norm_sq_add_div_mul_norm_sub_sq_le_iff {α : ℝ} (hα : 0 < α) (u d : H) :
    ‖u‖ ^ 2 + (1 - α) / α * ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2 ↔
      ‖u‖ ^ 2 - 2 * (1 - α) * ⟪u, d⟫_ℝ + (1 - 2 * α) * ‖d‖ ^ 2 ≤ 0 := by
  rw [norm_sub_sq_real, real_inner_comm u d, div_mul_eq_mul_div, add_div' _ _ _ hα.ne',
    div_le_iff₀ hα]
  constructor <;> intro h <;> linarith

omit [InnerProductSpace ℝ H] in
/-- An operator on `D` is `1`-Lipschitz exactly when it does not increase squared distances. -/
private theorem lipschitzWith_one_iff_norm_sub_sq_le {D : Set H} (N : D → H) :
    LipschitzWith 1 N ↔ ∀ x y : D, ‖N x - N y‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul, Subtype.dist_eq,
    dist_eq_norm]
  exact forall₂_congr fun x y => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- **Firm nonexpansiveness through the complementary operator.** Let $H$ be a real inner
product space, $D \subseteq H$ and $T : D \to H$, and let $I$ be the identity, so that
$(I - T)x = x - Tx$. Then $T$ is firmly nonexpansive, that is,
$\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle$ for all $x, y \in D$, if and only if for all
$x, y \in D$

$$\|Tx - Ty\|^2 + \|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2.$$

Source: H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
p. 69, and Proposition 4.4, p. 70,
[doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5). The source takes $D$
nonempty; the empty case is derived here. -/
theorem isFirmlyNonexpansive_iff_norm_sub_sq_add_norm_sub_sq_le {D : Set H} (T : D → H) :
    IsFirmlyNonexpansive T ↔ ∀ x y : D,
      ‖T x - T y‖ ^ 2 + ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
  refine forall₂_congr fun x y => ?_
  rw [show ((x : H) - T x) - ((y : H) - T y) = ((x : H) - y) - (T x - T y) by abel]
  exact norm_sq_le_inner_iff_norm_sq_add_norm_sub_sq_le _ _

/-- **Firm nonexpansiveness through the reflected operator.** Let $H$ be a real inner product
space, $D \subseteq H$ and $T : D \to H$, and let $I$ be the identity. Then $T$ is firmly
nonexpansive if and only if $2T - I$ is nonexpansive on $D$, that is,
$\|(2Tx - x) - (2Ty - y)\| \le \|x - y\|$ for all $x, y \in D$.

Source: H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
p. 69, and Proposition 4.4, p. 70,
[doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5). The source takes $D$
nonempty; the empty case is derived here. -/
theorem isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub {D : Set H} (T : D → H) :
    IsFirmlyNonexpansive T ↔ LipschitzWith 1 fun x : D => (2 : ℝ) • T x - (x : H) := by
  simp only [lipschitzWith_one_iff_norm_sub_sq_le]
  refine forall₂_congr fun x y => ?_
  rw [show (2 : ℝ) • T x - (x : H) - ((2 : ℝ) • T y - (y : H)) =
      (2 : ℝ) • (T x - T y) - ((x : H) - y) by module]
  exact norm_sq_le_inner_iff_norm_two_smul_sub_sq_le _ _

/-- **Averagedness through a quadratic inequality, with denominators cleared.** Let $H$ be a
real inner product space, $D \subseteq H$, $\alpha \in (0, 1]$ ($\alpha = 1$ is included, as on
the page) and $T : D \to H$. Then $T$ is $\alpha$-averaged if and only if for all $x, y \in D$

$$\|Tx - Ty\|^2 - 2(1 - \alpha)\langle Tx - Ty, x - y \rangle + (1 - 2\alpha)\|x - y\|^2 \le 0.$$

Source: P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged
nonexpansive operators", arXiv:1407.5100v2 (2014), Definition 1.1 and Proposition 2.1, p. 2, for $D$
nonempty, $\alpha \in (0, 1)$ and $T$ nonexpansive. The empty case, the case $\alpha = 1$, and the
equivalence without assuming $T$ nonexpansive (each side implies it) are derived here. For these
characterizations that paper refers to Proposition 4.25 of the first edition (2011) of Bauschke and
Combettes's book. -/
theorem isAveraged_iff_norm_sub_sq_sub_inner_add_nonpos {D : Set H} {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (T : D → H) :
    IsAveraged α T ↔ ∀ x y : D,
      ‖T x - T y‖ ^ 2 - 2 * (1 - α) * ⟪T x - T y, (x : H) - y⟫_ℝ +
        (1 - 2 * α) * ‖(x : H) - y‖ ^ 2 ≤ 0 := by
  have hα0 : 0 < α := hα.1
  constructor
  · rintro ⟨-, N, hN, hT⟩ x y
    rw [lipschitzWith_one_iff_norm_sub_sq_le] at hN
    have hsub : T x - T y - (1 - α) • ((x : H) - y) = α • (N x - N y) := by
      rw [hT x, hT y]
      module
    have key := norm_sub_smul_sq (T x - T y) ((x : H) - y) (1 - α)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hα0, mul_pow] at key
    have hle := mul_le_mul_of_nonneg_left (hN x y) (sq_nonneg α)
    linarith
  · intro h
    refine ⟨hα, fun x => α⁻¹ • (T x - (1 - α) • (x : H)), ?_, fun x => ?_⟩
    · rw [lipschitzWith_one_iff_norm_sub_sq_le]
      intro x y
      have hsub : α⁻¹ • (T x - (1 - α) • (x : H)) - α⁻¹ • (T y - (1 - α) • (y : H)) =
          α⁻¹ • (T x - T y - (1 - α) • ((x : H) - y)) := by
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα0, mul_pow,
        norm_sub_smul_sq, inv_pow, inv_mul_le_iff₀ (by positivity)]
      linarith [h x y]
    · simp only [smul_smul, mul_inv_cancel₀ hα0.ne', one_smul]
      abel

/-- **Clearing denominators in the averagedness inequality.** Let $H$ be a real inner product
space, $D \subseteq H$, $\alpha > 0$, $T : D \to H$ and $x, y \in D$, and let $I$ be the
identity, so that $(I - T)x = x - Tx$. Then

$$\|Tx - Ty\|^2 + \frac{1 - \alpha}{\alpha}\|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2$$

if and only if

$$\|Tx - Ty\|^2 - 2(1 - \alpha)\langle Tx - Ty, x - y \rangle + (1 - 2\alpha)\|x - y\|^2 \le 0.$$

Source: P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged
nonexpansive operators", arXiv:1407.5100v2 (2014), Proposition 2.1 (iii) and (iv), p. 2, for $\alpha
\in (0, 1)$ and $T$ nonexpansive, at every pair of points. This equivalence, for each pair of points
and every $\alpha > 0$, is derived here. -/
theorem norm_sub_sq_add_div_mul_norm_sub_sq_le_iff {D : Set H} {α : ℝ} (hα : 0 < α)
    (T : D → H) (x y : D) :
    ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2 ≤
        ‖(x : H) - y‖ ^ 2 ↔
      ‖T x - T y‖ ^ 2 - 2 * (1 - α) * ⟪T x - T y, (x : H) - y⟫_ℝ +
        (1 - 2 * α) * ‖(x : H) - y‖ ^ 2 ≤ 0 := by
  rw [show ((x : H) - T x) - ((y : H) - T y) = ((x : H) - y) - (T x - T y) by abel]
  exact norm_sq_add_div_mul_norm_sub_sq_le_iff hα _ _

/-- **Averagedness through a quadratic inequality.** Let $H$ be a real inner product space,
$D \subseteq H$, $\alpha \in (0, 1]$ ($\alpha = 1$ is included, as on the page) and
$T : D \to H$, and let $I$ be the identity, so that $(I - T)x = x - Tx$. Then $T$ is
$\alpha$-averaged if and only if for all $x, y \in D$

$$\|Tx - Ty\|^2 + \frac{1 - \alpha}{\alpha}\|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2.$$

Source: P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged
nonexpansive operators", arXiv:1407.5100v2 (2014), Definition 1.1 and Proposition 2.1, p. 2, for $D$
nonempty, $\alpha \in (0, 1)$ and $T$ nonexpansive. The empty case, the case $\alpha = 1$, and the
equivalence without assuming $T$ nonexpansive (each side implies it) are derived here. For these
characterizations that paper refers to Proposition 4.25 of the first edition (2011) of Bauschke and
Combettes's book. -/
theorem isAveraged_iff_norm_sub_sq_add_div_mul_norm_sub_sq_le {D : Set H} {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (T : D → H) :
    IsAveraged α T ↔ ∀ x y : D,
      ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2 ≤
        ‖(x : H) - y‖ ^ 2 := by
  rw [isAveraged_iff_norm_sub_sq_sub_inner_add_nonpos hα]
  exact forall₂_congr fun x y => (norm_sub_sq_add_div_mul_norm_sub_sq_le_iff hα.1 T x y).symm

/-- **Firmly nonexpansive operators are the $\frac{1}{2}$-averaged operators.** Let $H$ be a
real inner product space, $D \subseteq H$ and $T : D \to H$. Then $T$ is firmly nonexpansive if
and only if $T$ is $\frac{1}{2}$-averaged.

Sources:
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
  p. 69, and Proposition 4.4, p. 70,
  [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5), for firm
  nonexpansiveness and its form $\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle$ (item (iv)),
  which implies nonexpansiveness (p. 70);
- P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive
  operators", arXiv:1407.5100v2 (2014), Definition 1.1 and Proposition 2.1 (iv), p. 2, which for
  $\alpha = \frac{1}{2}$ is that form.

The equivalence is derived here from these, with the empty case. -/
theorem isFirmlyNonexpansive_iff_isAveraged_one_half {D : Set H} (T : D → H) :
    IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2) T := by
  rw [isAveraged_iff_norm_sub_sq_sub_inner_add_nonpos ⟨by norm_num, by norm_num⟩]
  refine forall₂_congr fun x y => ?_
  constructor <;> intro h' <;> linarith

/-- **The $1$-averaged operators are the nonexpansive operators.** Let $H$ be a real inner
product space, $D \subseteq H$ and $T : D \to H$. Then $T$ is $1$-averaged ($\alpha = 1$ is
included, as on the page) if and only if $T$ is nonexpansive, that is,
$\|Tx - Ty\| \le \|x - y\|$ for all $x, y \in D$.

Sources: H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in
Hilbert Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4,
Definition 4.1 (ii), p. 69,
[doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5), for the notion of a
nonexpansive operator; P. L. Combettes and I. Yamada, "Compositions and convex combinations of
averaged nonexpansive operators", arXiv:1407.5100v2 (2014), Definition 1.1, p. 2, for averaged
operators with $\alpha \in (0, 1)$. The equivalence is derived here from the definition: for $\alpha
= 1$, $T = (1 - \alpha) I + \alpha N$ says $T = N$. -/
theorem isAveraged_one_iff_lipschitzWith_one {D : Set H} (T : D → H) :
    IsAveraged 1 T ↔ LipschitzWith 1 T := by
  constructor
  · rintro ⟨-, N, hN, hT⟩
    have hTN : T = N := funext fun x => by rw [hT x, sub_self, zero_smul, zero_add, one_smul]
    rwa [hTN]
  · intro hT
    exact ⟨⟨one_pos, le_rfl⟩, T, hT, fun x => by rw [sub_self, zero_smul, zero_add, one_smul]⟩

/-- **Nearest-point projections are firmly nonexpansive.** Let $H$ be a real Hilbert space, let
$K \subseteq H$ be nonempty, closed and convex, and let $P_K : H \to H$ be the nearest-point
projection onto $K$. Then for every $D \subseteq H$ the restriction of $P_K$ to $D$ is firmly
nonexpansive: $\|P_K x - P_K y\|^2 \le \langle P_K x - P_K y, x - y \rangle$ for all
$x, y \in D$. In particular ($D = H$), $P_K$ is firmly nonexpansive.

Source: H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
Spaces*, 2nd ed., Springer, 2017, read in the publisher's preview of Chapter 4: Definition 4.1,
p. 69, and Proposition 4.4, p. 70,
[doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5), for the notion of a
firmly nonexpansive operator. The statement itself is derived here from the inequality $\|P_K x -
P_K y\|^2 + \|(x - P_K x) - (y - P_K y)\|^2 \le \|x - y\|^2$. -/
theorem isFirmlyNonexpansive_domRestrict_convexProjection [CompleteSpace H] {K : Set H}
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKv : Convex ℝ K) (D : Set H) :
    IsFirmlyNonexpansive (D.domRestrict (convexProjection K)) :=
  (isFirmlyNonexpansive_iff_norm_sub_sq_add_norm_sub_sq_le _).2 fun x y =>
    convexProjection_firmly_nonexpansive hKne hKc.isComplete hKv x y

/-- **Gradient steps are averaged.** Let $H$ be a real Hilbert space, let $L \ge 0$, and let
$f : H \to \mathbb{R}$ be convex and Fréchet differentiable with $L$-Lipschitz gradient
$\nabla f$: $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$. Let
$0 < h \le 2/L$, where $2/0 = 0$; this forces $L > 0$, so that $f$ belongs to the class
$\mathcal{F}_{0, L}(H)$ of $L$-smooth convex functions. Then for every $D \subseteq H$ the
gradient step $I - h \nabla f$, the operator $x \mapsto x - h \nabla f(x)$, restricted to $D$,
is $\frac{hL}{2}$-averaged. In particular ($D = H$), $I - h \nabla f$ is
$\frac{hL}{2}$-averaged. For $h = 2/L$ this is the case $\frac{hL}{2} = 1$, which is included,
as on the page.

Source: P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged
nonexpansive operators", arXiv:1407.5100v2 (2014), Definition 1.1, p. 2, for the notion of an
averaged operator. The statement itself is derived here: $I - h \nabla f = (1 - \frac{hL}{2}) I +
\frac{hL}{2} N$ with $N = I - \frac{2}{L} \nabla f$, which is nonexpansive because $\nabla f$ is
co-coercive: $\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \frac{1}{L}\|\nabla f(x) - \nabla
f(y)\|^2$. -/
theorem isAveraged_domRestrict_sub_smul_gradient [CompleteSpace H] {f : H → ℝ} {L : ℝ≥0}
    (hf : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hL : LipschitzWith L (gradient f)) {h : ℝ} (hh : 0 < h) (hhL : h ≤ 2 / L) (D : Set H) :
    IsAveraged (h * L / 2) (D.domRestrict fun x => x - h • gradient f x) := by
  have hL0 : (0 : ℝ) < L := by
    rcases L.coe_nonneg.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, div_zero] at hhL
      linarith
  refine ⟨⟨by positivity, ?_⟩, D.domRestrict fun x => x - (2 / L : ℝ) • gradient f x, ?_,
    fun x => ?_⟩
  · rw [le_div_iff₀ hL0] at hhL
    linarith
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Set.domRestrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact MathlibExt.Analysis.Convex.Cocoercivity.norm_gradientStep_sub_le hL0 hf hdiff hL
      (by positivity) le_rfl x y
  · have hLne : (L : ℝ) ≠ 0 := hL0.ne'
    have hscalar : h * L / 2 * (2 / L) = h := by field_simp
    simp only [Set.domRestrict_apply, smul_sub, smul_smul, hscalar]
    module

end MathlibExt.Analysis.Convex.FirmlyNonexpansive
