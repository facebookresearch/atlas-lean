/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.EllipsoidVolume
import MathlibExt.LinearAlgebra.Matrix.FischerDeterminant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A ball inside the ellipsoids of the rounded ellipsoid method

For a positive definite real $n \times n$ matrix $A$ and a point $a \in \mathbb{R}^n$, the
ellipsoid $E(a, A) = \{x : (x - a)^\top A^{-1} (x - a) \le 1\}$ has support function
$v \mapsto v^\top a + \sqrt{v^\top A v}$: this is the largest value of $v^\top x$ on $E(a, A)$.
The ellipsoid method in finite precision rounds every new centre and matrix to a fixed number of
binary digits, and the rounded ellipsoid need not contain the half-ellipsoid it was computed from.
Grötschel, Lovász and Schrijver explain this difficulty and overcome it by enlarging the rounded
ellipsoid by a fixed factor in every step. This file takes another route: it keeps track of a
Euclidean ball $B(z, \rho)$ inside the current ellipsoid, written through support functions as
$v^\top z + \rho \|v\| \le v^\top a + \sqrt{v^\top A v}$ for every $v \in \mathbb{R}^n$
(`BallIn`). This form involves no inverse matrix, so it survives small entrywise changes of $a$
and $A$, at the price of a small loss of radius. The invariant and its perturbation bound are
derived here; the facts about ellipsoids they rest on are standard.

Main results:

* `ballIn_iff_subset`: for positive definite $A$ and $\rho \ge 0$, the support-function
  inequality holds exactly when $B(z, \rho) \subseteq E(a, A)$.
* `ballIn_init`, `BallIn.next`: the invariant holds for the ball $E(a, R^2 I)$ of radius $R$ when
  $\|z - a\| + \rho \le R$, and it survives an exact central-cut step whose cut leaves the ball on
  the kept side.
* `BallIn.perturb`, `BallIn.mono`: entrywise errors of at most $\delta$ in the centre and at most
  $\eta$ in the matrix shrink the radius by at most $n \delta + n \eta / \rho$; a smaller ball
  stays inside.
* `BallIn.sq_mul_le`, `BallIn.posDef`, `BallIn.pow_le_det`: a ball of radius $\rho > 0$ inside
  forces $v^\top A v \ge \rho^2 \|v\|^2$, positive definiteness, and $\det A \ge \rho^{2n}$.
* `det_le_det_of_quad_le`, `det_le_of_entry_close`, `det_nextMatrix_le`: the determinant is
  monotone in the Loewner order, grows by a factor of at most $(1 + n \eta / \rho^2)^n$ under
  entrywise errors of at most $\eta$, and drops by the factor $e^{-1/(n+1)}$ in an exact
  central-cut step. With the lower bound $\rho^{2n}$ this bounds the number of steps.
* `sq_dotProduct_mulVec_le`, `abs_mulVec_le_of_posSemidef`, `abs_cutDirection_le`,
  `trace_nextMatrix_le`, `abs_le_trace_of_posSemidef`: the Cauchy–Schwarz inequality for a
  positive semidefinite matrix, and bounds through the trace on the sizes of the numbers that
  occur.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.1, (3.1.1), (3.1.4), (3.1.7), (3.1.8) and (3.1.10)–(3.1.12), pp. 66–70; Lemma (3.1.34),
  p. 77; the rounding problem, pp. 80–81; §3.2, pp. 86–88, with the enlarged rounded update
  (3.2.6)–(3.2.7) on p. 88)][grotschel1988geometric]
* [M. X. Goemans, *Lecture notes on the ellipsoid algorithm* (Definition 7.1 and Lemma 7.1, p. 2;
  equations (3)–(5) and Claim 7.2, p. 4)][goemans2009ellipsoid]
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LinearFeasibility

open Matrix MathlibExt.Analysis.Convex.EllipsoidMethod

variable {n : ℕ} {z a a' c : Fin n → ℝ} {A A' X Y : Matrix (Fin n) (Fin n) ℝ} {ρ δ η R : ℝ}

/-- **A ball inside an ellipsoid, in support-function form.** For points $z, a \in \mathbb{R}^n$, a
radius $\rho$ and a real $n \times n$ matrix $A$, the condition
$\operatorname{BallIn}(z, \rho, a, A)$ says that for every vector $v \in \mathbb{R}^n$
$$v^\top z + \rho \sqrt{v^\top v} \le v^\top a + \sqrt{v^\top A v}.$$
For $\rho \ge 0$ the left side is the largest value of the linear function $x \mapsto v^\top x$ on
the Euclidean ball $B(z, \rho) = \{x : \|x - z\| \le \rho\}$. For positive definite $A$ the right
side is its largest value on the ellipsoid $E(a, A) = \{x : (x - a)^\top A^{-1} (x - a) \le 1\}$.
So, for positive definite $A$ and $\rho \ge 0$, the condition says exactly that
$B(z, \rho) \subseteq E(a, A)$ (`ballIn_iff_subset`). The condition involves no inverse matrix, and
it is the invariant that survives rounding in the ellipsoid method.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, (3.1.8), p. 69)][grotschel1988geometric] for the largest value of a linear
function on an ellipsoid; the condition is introduced here. -/
def BallIn (z : Fin n → ℝ) (ρ : ℝ) (a : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ⬝ᵥ z + ρ * √(v ⬝ᵥ v) ≤ v ⬝ᵥ a + √(v ⬝ᵥ (A *ᵥ v))

private theorem dot_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem dot_self_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.1 hv))

private theorem dot_mulVec_comm (hA : A.IsHermitian) (u w : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
  have hsym : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

/-- **Cauchy–Schwarz inequality for a positive semidefinite matrix.** For vectors
$u, w \in \mathbb{R}^n$ and a positive semidefinite real $n \times n$ matrix $A$,
$$(u^\top A w)^2 \le (u^\top A u)(w^\top A w).$$ -/
theorem sq_dotProduct_mulVec_le (hA : A.PosSemidef) (u w : Fin n → ℝ) :
    (u ⬝ᵥ (A *ᵥ w)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (w ⬝ᵥ (A *ᵥ w)) := by
  have hsym := dot_mulVec_comm hA.isHermitian w u
  have key : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ (A *ᵥ w)) * (t * t) + (2 * (u ⬝ᵥ (A *ᵥ w))) * t +
      u ⬝ᵥ (A *ᵥ u) := by
    intro t
    have := hA.dotProduct_mulVec_nonneg (u + t • w)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym] at this
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

private theorem dot_mulVec_le_sqrt (hA : A.PosSemidef) (u w : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ w) ≤ √(u ⬝ᵥ (A *ᵥ u)) * √(w ⬝ᵥ (A *ᵥ w)) := by
  rw [← Real.sqrt_mul (by simpa using hA.dotProduct_mulVec_nonneg u)]
  exact Real.le_sqrt_of_sq_le (sq_dotProduct_mulVec_le hA u w)

private theorem dot_le_sqrt (u w : Fin n → ℝ) : u ⬝ᵥ w ≤ √(u ⬝ᵥ u) * √(w ⬝ᵥ w) := by
  simpa using dot_mulVec_le_sqrt (PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef) u w

/-- **Entries of $A v$ for a positive semidefinite matrix $A$.** Let $A$ be a positive semidefinite
real $n \times n$ matrix whose entries satisfy $|A_{ij}| \le M$ for some $M \ge 1$. Then every
vector $v \in \mathbb{R}^n$ and every index $i$ satisfy $|(A v)_i| \le M \sqrt{v^\top A v}$. By the
Cauchy–Schwarz inequality for $A$, $(A v)_i^2 \le A_{ii} \, v^\top A v$, and $A_{ii} \le M^2$. -/
theorem abs_mulVec_le_of_posSemidef (hA : A.PosSemidef)
    {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ i j, |A i j| ≤ M) (v : Fin n → ℝ) (i : Fin n) :
    |(A *ᵥ v) i| ≤ M * √(v ⬝ᵥ (A *ᵥ v)) := by
  have hcs := sq_dotProduct_mulVec_le hA (Pi.single i 1) v
  rw [single_one_dotProduct, mulVec_single_one] at hcs
  have hii : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (A.col i) = A i i := by
    rw [single_one_dotProduct]; rfl
  rw [hii] at hcs
  have hG : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_nonneg v
  have hAii : A i i ≤ M ^ 2 := by
    have := (le_abs_self _).trans (hM i i); nlinarith
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ M),
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [sq_abs]
  calc (A *ᵥ v) i ^ 2 ≤ A i i * (v ⬝ᵥ (A *ᵥ v)) := hcs
    _ ≤ M ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := mul_le_mul_of_nonneg_right hAii hG

private theorem inv_quad (hA : A.PosDef) (y : Fin n → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ y) = y ∧ (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  have hunit : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have h1 : A *ᵥ (A⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  exact ⟨h1, by rw [h1, dotProduct_comm]⟩

/-- **A ball inside bounds the quadratic form from below.** If
$\operatorname{BallIn}(z, \rho, a, A)$ holds with $\rho > 0$, then
$\rho^2 \, v^\top v \le v^\top A v$ for every $v \in \mathbb{R}^n$: the condition for $v$ and for
$-v$ adds up to $\rho \|v\| \le \sqrt{v^\top A v}$. For positive definite $A$ this is the
support-function form of the fact that a ball inside $E(a, A)$ has radius at most $\sqrt{\lambda}$,
where $\lambda$ is the smallest eigenvalue of $A$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, p. 67)][grotschel1988geometric] for the largest ball inside an ellipsoid. -/
theorem BallIn.sq_mul_le (h : BallIn z ρ a A) (hρ : 0 < ρ) (v : Fin n → ℝ) :
    ρ ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have h1 := h v
  have h2 := h (-v)
  simp only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at h2
  have hs : ρ * √(v ⬝ᵥ v) ≤ √(v ⬝ᵥ (A *ᵥ v)) := by linarith
  rcases le_or_gt 0 (v ⬝ᵥ (A *ᵥ v)) with hq | hq
  · have := (Real.le_sqrt (by positivity) hq).1 hs
    rwa [mul_pow, Real.sq_sqrt (dot_self_nonneg v)] at this
  · exfalso
    rw [Real.sqrt_eq_zero'.2 hq.le] at hs
    have h0 : √(v ⬝ᵥ v) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hs hρ) (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero (dot_self_nonneg v), dotProduct_self_eq_zero] at h0
    subst h0
    simp at hq

/-- **A ball inside forces positive definiteness.** If $\operatorname{BallIn}(z, \rho, a, A)$ holds
with $\rho > 0$ and $A$ is a symmetric real $n \times n$ matrix, then $A$ is positive definite,
since $v^\top A v \ge \rho^2 \, v^\top v > 0$ for every $v \ne 0$. -/
theorem BallIn.posDef (h : BallIn z ρ a A) (hρ : 0 < ρ) (hA : A.IsHermitian) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hA fun v hv => ?_
  simp only [star_trivial]
  have := dot_self_pos hv
  calc 0 < ρ ^ 2 * (v ⬝ᵥ v) := by positivity
    _ ≤ _ := h.sq_mul_le hρ v

/-- **The support-function form describes a ball inside an ellipsoid.** Let $A$ be a positive
definite real $n \times n$ matrix, $z, a \in \mathbb{R}^n$ and $\rho \ge 0$. Then
$\operatorname{BallIn}(z, \rho, a, A)$ holds if and only if the Euclidean ball
$\{x : (x - z)^\top (x - z) \le \rho^2\}$ is contained in the ellipsoid
$E(a, A) = \{x : (x - a)^\top A^{-1} (x - a) \le 1\}$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, (3.1.1), p. 66, and (3.1.8), p. 69)][grotschel1988geometric] for the ellipsoid
and its support function; the equivalence is derived here. -/
theorem ballIn_iff_subset (hA : A.PosDef) (hρ : 0 ≤ ρ) :
    BallIn z ρ a A ↔ {x | (x - z) ⬝ᵥ (x - z) ≤ ρ ^ 2} ⊆ ellipsoid a A := by
  constructor
  · intro h x hx
    simp only [ellipsoid, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := inv_quad hA (x - a)
    set w := A⁻¹ *ᵥ (x - a)
    set q := (x - a) ⬝ᵥ (A⁻¹ *ᵥ (x - a))
    have hv := h w
    rw [h2] at hv
    have hxz : √((x - z) ⬝ᵥ (x - z)) ≤ ρ := (Real.sqrt_le_left hρ).2 hx
    have hcs := (dot_le_sqrt w (x - z)).trans
      (mul_le_mul_of_nonneg_left hxz (Real.sqrt_nonneg (w ⬝ᵥ w)))
    have hq : q = w ⬝ᵥ (x - a) := dotProduct_comm _ _
    rw [dotProduct_sub] at hcs hq
    have : q ≤ √q := by nlinarith
    exact Real.le_sqrt_self_iff.1 this
  · intro hsub v
    by_cases hv : v = 0
    · subst hv
      simp
    have hvv := dot_self_pos hv
    set s := √(v ⬝ᵥ v) with hs_def
    have hs : 0 < s := Real.sqrt_pos.2 hvv
    have hss : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv.le
    have hxz : (z + (ρ / s) • v) - z = (ρ / s) • v := add_sub_cancel_left _ _
    have hx : z + (ρ / s) • v ∈ {x | (x - z) ⬝ᵥ (x - z) ≤ ρ ^ 2} := by
      simp only [Set.mem_ofPred_eq]
      rw [hxz, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hss]
      field_simp
      exact le_refl _
    have hE := hsub hx
    simp only [ellipsoid, Set.mem_ofPred_eq] at hE
    obtain ⟨h1, h2⟩ := inv_quad hA (z + (ρ / s) • v - a)
    have hcs := dot_mulVec_le_sqrt hA.posSemidef v (A⁻¹ *ᵥ (z + (ρ / s) • v - a))
    rw [h2, h1] at hcs
    have hq1 : √((z + (ρ / s) • v - a) ⬝ᵥ (A⁻¹ *ᵥ (z + (ρ / s) • v - a))) ≤ 1 :=
      Real.sqrt_le_one.2 hE
    have hcs' := hcs.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hq1)
    have hvx : v ⬝ᵥ (z + (ρ / s) • v - a) = v ⬝ᵥ z + ρ * s - v ⬝ᵥ a := by
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, ← hss]
      field_simp
    linarith

/-- **The initial ball.** Let $z, a \in \mathbb{R}^n$, $\rho \ge 0$ and $R$ satisfy
$\|z - a\| + \rho \le R$. Then $\operatorname{BallIn}(z, \rho, a, R^2 I)$ holds: the ball
$B(z, \rho)$ lies in the ellipsoid $E(a, R^2 I)$, which is the ball of radius $R$ around $a$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.2, (3.2.5), p. 88)][grotschel1988geometric] for the initial ellipsoid $R^2 I$ of
the central-cut ellipsoid method. -/
theorem ballIn_init (hρ : 0 ≤ ρ) (h : √((z - a) ⬝ᵥ (z - a)) + ρ ≤ R) :
    BallIn z ρ a (R ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro v
  have hR : 0 ≤ R := by linarith [Real.sqrt_nonneg ((z - a) ⬝ᵥ (z - a))]
  have e : v ⬝ᵥ ((R ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = R ^ 2 * (v ⬝ᵥ v) := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
  have hcs := dot_le_sqrt v (z - a)
  rw [dotProduct_sub] at hcs
  have := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (v ⬝ᵥ v))
  nlinarith

/-- **A ball inside survives a central-cut step.** Let $n \ge 2$, let $A$ be a positive definite
real $n \times n$ matrix, $\rho \ge 0$ and $c \in \mathbb{R}^n$ nonzero. Suppose that
$\operatorname{BallIn}(z, \rho, a, A)$ holds and that the ball lies on the kept side of the cut
through the centre, $c^\top z + \rho \|c\| \le c^\top a$. Then
$\operatorname{BallIn}(z, \rho, a', A')$ holds for the ellipsoid $E(a', A')$ of the central-cut
step, $a' = a - b / (n + 1)$ and
$A' = \frac{n^2}{n^2 - 1} \left(A - \frac{2}{n + 1} b b^\top\right)$ with
$b = A c / \sqrt{c^\top A c}$, because the ball lies in the half-ellipsoid
$E(a, A) \cap \{x : c^\top x \le c^\top a\}$, which $E(a', A')$ contains.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, (3.1.7), p. 68, and (3.1.10)–(3.1.12), p. 70)][grotschel1988geometric];
[M. X. Goemans, *Lecture notes on the ellipsoid algorithm* (equations (3)–(5),
p. 4)][goemans2009ellipsoid]. -/
theorem BallIn.next (hn : 2 ≤ n) (hA : A.PosDef) (h : BallIn z ρ a A) (hρ : 0 ≤ ρ)
    (_hc : c ≠ 0) (hcut : c ⬝ᵥ z + ρ * √(c ⬝ᵥ c) ≤ c ⬝ᵥ a) :
    BallIn z ρ (nextCenter a A c) (nextMatrix A c) := by
  rw [ballIn_iff_subset (nextMatrix_posDef hn hA (c := c)) hρ]
  intro x hx
  refine halfEllipsoid_subset_nextEllipsoid hA a (c := c) ⟨(ballIn_iff_subset hA hρ).1 h hx, ?_⟩
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hxz : √((x - z) ⬝ᵥ (x - z)) ≤ ρ := (Real.sqrt_le_left hρ).2 hx
  have hcs := dot_le_sqrt c (x - z)
  rw [dotProduct_sub] at hcs
  have := mul_le_mul_of_nonneg_left hxz (Real.sqrt_nonneg (c ⬝ᵥ c))
  nlinarith

private theorem sum_abs_le (v : Fin n → ℝ) : ∑ i, |v i| ≤ n * √(v ⬝ᵥ v) := by
  have hi : ∀ i, |v i| ≤ √(v ⬝ᵥ v) := fun i => by
    apply Real.abs_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  calc ∑ i, |v i| ≤ ∑ _i : Fin n, √(v ⬝ᵥ v) := Finset.sum_le_sum fun i _ => hi i
    _ = n * √(v ⬝ᵥ v) := by simp

private theorem sq_sum_abs_le (v : Fin n → ℝ) : (∑ i, |v i|) ^ 2 ≤ n * (v ⬝ᵥ v) := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
  simpa [sq_abs, dotProduct, sq] using this

private theorem abs_quad_sub_le {B : Matrix (Fin n) (Fin n) ℝ} (hη : 0 ≤ η)
    (hAB : ∀ i j, |A i j - B i j| ≤ η) (v : Fin n → ℝ) :
    |v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (B *ᵥ v)| ≤ n * η * (v ⬝ᵥ v) := by
  rw [← dotProduct_sub, ← sub_mulVec]
  have h1 : |v ⬝ᵥ ((A - B) *ᵥ v)| ≤ η * (∑ i, |v i|) ^ 2 := by
    calc |v ⬝ᵥ ((A - B) *ᵥ v)| = |∑ i, v i * ∑ j, (A i j - B i j) * v j| := by
          simp [dotProduct, mulVec]
      _ ≤ ∑ i, |v i * ∑ j, (A i j - B i j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |v i| * ∑ j, η * |v j| := by
          gcongr with i
          rw [abs_mul]
          gcongr
          calc |∑ j, (A i j - B i j) * v j| ≤ ∑ j, |(A i j - B i j) * v j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j, η * |v j| := by
                gcongr with j
                rw [abs_mul]
                gcongr
                exact hAB i j
      _ = η * (∑ i, |v i|) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
  calc _ ≤ η * (∑ i, |v i|) ^ 2 := h1
    _ ≤ η * (n * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left (sq_sum_abs_le v) hη
    _ = n * η * (v ⬝ᵥ v) := by ring

/-- **A ball inside under rounding.** Suppose that $\operatorname{BallIn}(z, \rho, a, A)$ holds with
$\rho > 0$, and that $a' \in \mathbb{R}^n$ and the $n \times n$ matrix $A'$ differ from $a$ and $A$
entrywise by at most $\delta \ge 0$ and $\eta \ge 0$: $|a'_i - a_i| \le \delta$ and
$|A'_{ij} - A_{ij}| \le \eta$ for all $i, j$. Then
$\operatorname{BallIn}(z, \rho - n \delta - n \eta / \rho, a', A')$ holds: the centre moves by at
most $n \delta \|v\|$ in each direction $v$, and $\sqrt{v^\top A v}$ drops by at most
$n \eta \|v\| / \rho$, since $v^\top A v \ge \rho^2 \|v\|^2$.

Source: derived here. -/
theorem BallIn.perturb (h : BallIn z ρ a A) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ha : ∀ i, |a' i - a i| ≤ δ) (hA : ∀ i j, |A' i j - A i j| ≤ η) :
    BallIn z (ρ - n * δ - n * η / ρ) a' A' := by
  intro v
  set s := √(v ⬝ᵥ v) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg v)
  have h0 := h v
  -- the centre moves by at most `n δ ‖v‖` in direction `v`
  have hav : v ⬝ᵥ a ≤ v ⬝ᵥ a' + n * δ * s := by
    have h1 : v ⬝ᵥ a - v ⬝ᵥ a' ≤ δ * ∑ i, |v i| := by
      rw [← dotProduct_sub, Finset.mul_sum]
      calc v ⬝ᵥ (a - a') = ∑ i, v i * (a i - a' i) := rfl
        _ ≤ ∑ i, |v i| * δ := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc v i * (a i - a' i) ≤ |v i * (a i - a' i)| := le_abs_self _
              _ = |v i| * |a' i - a i| := by rw [abs_mul, abs_sub_comm]
              _ ≤ |v i| * δ := by gcongr; exact ha i
        _ = ∑ i, δ * |v i| := by simp_rw [mul_comm]
    have h2 := mul_le_mul_of_nonneg_left (sum_abs_le v) hδ
    nlinarith
  -- the square root of the quadratic form moves by at most `n η ‖v‖ / ρ`
  have hAv : √(v ⬝ᵥ (A *ᵥ v)) ≤ √(v ⬝ᵥ (A' *ᵥ v)) + n * η / ρ * s := by
    set X := v ⬝ᵥ (A *ᵥ v)
    set X' := v ⬝ᵥ (A' *ᵥ v)
    have hX : ρ ^ 2 * s ^ 2 ≤ X := by rw [hss]; exact h.sq_mul_le hρ v
    have hdiff : X - X' ≤ n * η * s ^ 2 := by
      rw [hss]
      refine (le_abs_self _).trans (abs_quad_sub_le hη (fun i j => ?_) v)
      rw [abs_sub_comm]
      exact hA i j
    have hterm : 0 ≤ n * η / ρ * s := by positivity
    rcases le_or_gt X X' with hXX | hXX
    · linarith [Real.sqrt_le_sqrt hXX]
    · have hX0 : 0 ≤ X := le_trans (by positivity) hX
      have hs : 0 < s := by
        rcases hs0.lt_or_eq with hs | hs
        · exact hs
        · rw [← hs] at hdiff
          linarith
      set t := √X
      set t' := √X'
      have ht : ρ * s ≤ t := by
        rw [show ρ * s = √((ρ * s) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hX)
      have htt : t ^ 2 = X := Real.sq_sqrt hX0
      have htt' : X' ≤ t * t' := by
        rcases le_or_gt X' 0 with h0' | h0'
        · exact h0'.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        · have h1 : t' ≤ t := Real.sqrt_le_sqrt hXX.le
          have h2 : t' * t' = X' := Real.mul_self_sqrt h0'.le
          nlinarith [Real.sqrt_nonneg X']
      rcases le_or_gt t t' with htt2 | htt2
      · linarith
      · have hkey : (t - t') * (ρ * s) ≤ n * η * s ^ 2 := by nlinarith
        have hkey' : (t - t') * ρ ≤ n * η * s := by
          have : (t - t') * ρ * s ≤ n * η * s * s := by nlinarith
          exact le_of_mul_le_mul_right this hs
        have : t - t' ≤ n * η / ρ * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
          linarith
        linarith
  have e : (ρ - n * δ - n * η / ρ) * s = ρ * s - n * δ * s - n * η / ρ * s := by ring
  rw [e]
  linarith

/-- **A smaller ball stays inside.** If $\operatorname{BallIn}(z, \rho, a, A)$ holds and
$\rho' \le \rho$, then $\operatorname{BallIn}(z, \rho', a, A)$ holds. -/
theorem BallIn.mono {ρ' : ℝ} (h : BallIn z ρ a A) (hρ : ρ' ≤ ρ) : BallIn z ρ' a A := by
  intro v
  have := h v
  have : ρ' * √(v ⬝ᵥ v) ≤ ρ * √(v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  linarith

/-- **The determinant is monotone in the Loewner order.** Let $X$ and $Y$ be symmetric real
$n \times n$ matrices with $X$ positive semidefinite and $v^\top X v \le v^\top Y v$ for every
$v \in \mathbb{R}^n$. Then $\det X \le \det Y$: the hypothesis says that $Y - X$ is positive
semidefinite. -/
theorem det_le_det_of_quad_le (hX : X.PosSemidef) (hY : Y.IsHermitian)
    (h : ∀ v, v ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v)) : X.det ≤ Y.det := by
  refine Matrix.det_le_det_of_posSemidef_le hX ?_
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hY.sub hX.isHermitian) fun v => ?_
  simpa [sub_mulVec, dotProduct_sub] using h v

/-- **A ball inside bounds the determinant from below.** If $A$ is a positive definite real
$n \times n$ matrix and $\operatorname{BallIn}(z, \rho, a, A)$ holds with $\rho > 0$, then
$\rho^{2n} \le \det A$, since $v^\top A v \ge \rho^2 \, v^\top v$ for every $v$ and
$\det(\rho^2 I) = \rho^{2n}$.

Source: derived here. -/
theorem BallIn.pow_le_det (hA : A.PosDef) (h : BallIn z ρ a A) (hρ : 0 < ρ) :
    ρ ^ (2 * n) ≤ A.det := by
  have hX : (ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.one.smul (by positivity)
  have := det_le_det_of_quad_le hX.posSemidef hA.isHermitian fun v => by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact h.sq_mul_le hρ v
  rwa [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this

/-- **Determinant of an entrywise approximation.** Let $A'$ and $Y$ be positive definite real
$n \times n$ matrices, let $\rho > 0$ and $\eta \ge 0$, and suppose that
$\rho^2 \, v^\top v \le v^\top Y v$ for every $v \in \mathbb{R}^n$ and $|A'_{ij} - Y_{ij}| \le \eta$
for all $i, j$. Then $\det A' \le (1 + n \eta / \rho^2)^n \det Y$, because
$v^\top A' v \le (1 + n \eta / \rho^2) \, v^\top Y v$ for every $v$.

Source: derived here. -/
theorem det_le_of_entry_close (hA' : A'.PosDef) (hY : Y.PosDef) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hYρ : ∀ v, ρ ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v)) (hclose : ∀ i j, |A' i j - Y i j| ≤ η) :
    A'.det ≤ (1 + n * η / ρ ^ 2) ^ n * Y.det := by
  have hk : 0 < 1 + n * η / ρ ^ 2 := by positivity
  have hY' : ((1 + n * η / ρ ^ 2) • Y).PosDef := hY.smul hk
  have := det_le_det_of_quad_le hA'.posSemidef hY'.isHermitian fun v => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := abs_quad_sub_le hη hclose v
    have h2 := hYρ v
    have h3 : n * η * (v ⬝ᵥ v) ≤ n * η / ρ ^ 2 * (v ⬝ᵥ (Y *ᵥ v)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ (n : ℝ) * η := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 this]
    nlinarith [(abs_le.1 h1).2]
  rwa [det_smul, Fintype.card_fin] at this

/-- **The determinant drops in a central-cut step.** Let $n \ge 2$, let $A$ be a positive definite
real $n \times n$ matrix and $c \in \mathbb{R}^n$ nonzero, and let
$A' = \frac{n^2}{n^2 - 1} \left(A - \frac{2}{n + 1} b b^\top\right)$ with
$b = A c / \sqrt{c^\top A c}$ be the matrix of the central-cut step. Then
$\det A' \le e^{-1/(n+1)} \det A$. Since the volume of $E(a, A)$ is $\sqrt{\det A}$ times the volume
of the unit ball, this is the square of the bound $e^{-1/(2(n+1))}$ on the ratio of the volumes of
the two ellipsoids.

Source: [M. X. Goemans, *Lecture notes on the ellipsoid algorithm* (Lemma 7.1, p. 2, and Claim 7.2,
p. 4)][goemans2009ellipsoid]; [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and
Combinatorial Optimization* (§3.1, (3.1.4), p. 67, and Lemma (3.1.34),
p. 77)][grotschel1988geometric]. -/
theorem det_nextMatrix_le (hn : 2 ≤ n) (hA : A.PosDef) (hc : c ≠ 0) :
    (nextMatrix A c).det ≤ Real.exp (-1 / ((n : ℝ) + 1)) * A.det := by
  rw [det_nextMatrix hA hc]
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hq : (0 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
  have hr0 : (0 : ℝ) ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
    by positivity
  have hr : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) <
      Real.exp (-1 / ((n : ℝ) + 1)) := by
    rw [← Real.sq_sqrt hr0, sqrt_detRatio_eq_volumeRatio hn]
    have e : Real.exp (-1 / ((n : ℝ) + 1)) = Real.exp (-1 / (2 * ((n : ℝ) + 1))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      norm_num
    rw [e]
    exact pow_lt_pow_left₀ (volumeRatio_lt_exp (n := n)) (volumeRatio_pos (n := n) (by omega)).le
      two_ne_zero
  exact mul_le_mul_of_nonneg_right hr.le hA.det_pos.le

/-- **Entries of the cut direction.** For a positive definite real $n \times n$ matrix $A$ and a
nonzero $c \in \mathbb{R}^n$, every entry of the cut direction $b = A c / \sqrt{c^\top A c}$
satisfies $|b_i| \le \sqrt{A_{ii}}$, by the Cauchy–Schwarz inequality for $A$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, (3.1.7), p. 68)][grotschel1988geometric] for the cut direction; the bound is
derived here. -/
theorem abs_cutDirection_le (hA : A.PosDef) (hc : c ≠ 0) (i : Fin n) :
    |cutDirection A c i| ≤ √(A i i) := by
  have hpos : 0 < c ⬝ᵥ (A *ᵥ c) := by simpa using hA.dotProduct_mulVec_pos hc
  have hs : 0 < √(c ⬝ᵥ (A *ᵥ c)) := Real.sqrt_pos.2 hpos
  have hcs := sq_dotProduct_mulVec_le hA.posSemidef (Pi.single i 1) c
  simp only [single_one_dotProduct, mulVec_single_one, col_apply] at hcs
  have h1 : |(A *ᵥ c) i| ≤ √(A i i) * √(c ⬝ᵥ (A *ᵥ c)) := by
    rw [← Real.sqrt_mul hA.posSemidef.diag_nonneg]
    exact Real.abs_le_sqrt hcs
  rw [cutDirection, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs,
    inv_mul_le_iff₀ hs, mul_comm]
  exact h1

/-- **The trace in a central-cut step.** Let $n \ge 2$. For every real $n \times n$ matrix $A$ and
every $c \in \mathbb{R}^n$, the matrix
$A' = \frac{n^2}{n^2 - 1} \left(A - \frac{2}{n + 1} b b^\top\right)$ of the central-cut step, with
$b = A c / \sqrt{c^\top A c}$, satisfies
$\operatorname{tr} A' \le \frac{n^2}{n^2 - 1} \operatorname{tr} A$, since
$\operatorname{tr}(b b^\top) = b^\top b \ge 0$.

Source: [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization* (§3.1, (3.1.12), p. 70)][grotschel1988geometric] for the matrix of the step; the bound
is derived here. -/
theorem trace_nextMatrix_le (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    (nextMatrix A c).trace ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * A.trace := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hb := dot_self_nonneg (cutDirection A c)
  rw [nextMatrix, trace_smul, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 0 ≤ 2 / ((n : ℝ) + 1) * (cutDirection A c ⬝ᵥ cutDirection A c) := by positivity
  linarith

/-- **The trace bounds the entries of a positive semidefinite matrix.** For a positive semidefinite
real $n \times n$ matrix $A$, $|A_{ij}| \le \operatorname{tr} A$ for all $i, j$: the diagonal
entries are nonnegative and $A_{ij}^2 \le A_{ii} A_{jj}$. -/
theorem abs_le_trace_of_posSemidef (hA : A.PosSemidef) (i j : Fin n) : |A i j| ≤ A.trace := by
  have hdiag : ∀ k, A k k ≤ A.trace := fun k =>
    Finset.single_le_sum (f := fun k => A k k) (fun k _ => hA.diag_nonneg) (Finset.mem_univ k)
  have hcs := sq_dotProduct_mulVec_le hA (Pi.single i 1) (Pi.single j 1)
  simp only [single_one_dotProduct, mulVec_single_one, col_apply] at hcs
  apply abs_le_of_sq_le_sq _ hA.trace_nonneg
  have hi : 0 ≤ A i i := hA.diag_nonneg
  have hj : 0 ≤ A j j := hA.diag_nonneg
  have := mul_le_mul (hdiag i) (hdiag j) hj hA.trace_nonneg
  nlinarith

end MathlibExt.Analysis.Convex.LinearFeasibility
