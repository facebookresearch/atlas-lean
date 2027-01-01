/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.MarkovChain.RandomTargetLemma
import MathlibExt.Probability.FiniteMarkovChainConvergence
-- Reuse the Dirichlet potential, its stopped-path expectation, and stationary drift.
import all MathlibExt.Probability.MarkovChain.RandomTargetLemma
import MathlibExt.Probability.MarkovChain.AbsorptionPath
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kemeny's constant under rank-one changes of transition probabilities

A visit at time zero counts. A single reference row can be used for two different chains,
even when the stationary distribution changes. The resulting trace formula turns a change
of one row, or more generally any rank-one perturbation, into a scalar quotient.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.FiniteMarkovChain
open scoped ENNReal

namespace StochasticMatrix

variable {M : ℕ}
local notation "S" => Fin (M + 1)

/-- **A reference-row fundamental matrix.** For a transition matrix $P$ and a row $r$
with sum one, set $Z_r=(I-P+\mathbf{1}r)^{-1}$. For irreducible $P$ the inverse exists,
even for signed $r$.

Source: Kemeny and Snell’s stationary-row matrix is recalled by Pitman and Tang
[§1, after (1.14), p. 6](https://arxiv.org/pdf/1603.09017v3#page=6). Hunter,
[Theorem 1(a,b) and (2.1), p. 4](https://arxiv.org/pdf/1602.05247#page=4), gives nonsingularity
and the row sums for a finite irreducible chain. Take the left update vector to be the vector of
ones. Xia and Glynn [§§1–2.1, p. 3 and (8), p. 7](https://arxiv.org/pdf/1604.04343v1#page=7)
describe Kemeny’s earlier normalized-row construction and allow rows of nonzero sum, assuming
aperiodicity in their Theorems 1–2. -/
@[expose] public def referenceFundamental (P : StochasticMatrix M) (r : S → ℝ) : Matrix S S ℝ :=
  (1 - P.toMatrix + vecMulVec 1 r)⁻¹

private abbrev pencil (P : StochasticMatrix M) (r : S → ℝ) := 1 - P.toMatrix + vecMulVec 1 r

/-- **Mean first-visit time on canonical paths.** Starting at $x$, take the expectation
of the first time the chain visits $y$, including time zero and allowing infinity.

Source: Pitman and Tang, [§1, pp. 2, 6, (1.14)](https://arxiv.org/pdf/1603.09017v3#page=2),
use strictly positive first-passage times; the convention here gives zero when $x=y$. -/
@[expose] public def visitMean (P : StochasticMatrix M) (x y : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (hittingAfter (fun t (w : ℕ → S) ↦ w t) ({y} : Set S) 0 ω)
    ∂markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

/-- **Stationary random-target time.** Draw the target according to $\pi$ independently of
the entire chain trajectory and average its first-visit time from $x$, counting an initial
visit. The real-valued expression is used for
irreducible finite chains, for which the individual means are finite.

Source: Kemeny and Snell, *Finite Markov Chains*, Corollary 4.3.6, as identified by Pitman and
Tang [§1, (1.14), p. 6](https://arxiv.org/pdf/1603.09017v3#page=6). Their positive-return
convention adds one because the diagonal mean return time is the reciprocal of the target’s
stationary mass. -/
@[expose] public def targetTime (P : StochasticMatrix M) (π : Distribution M) (x : S) : ℝ :=
  ∑ y, π.val y * (P.visitMean x y).toReal

private lemma weighted_sub (q f : S → ℝ) (hq : ∑ i, q i = 1) (c a : ℝ) :
    ∑ i, q i * (c - a * f i) = c - a * ∑ i, q i * f i := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul, mul_sum]
  congr 1; apply sum_congr rfl; intro i _; ring

private lemma model (P : StochasticMatrix M) (hi : P.IsIrreducible) (π : Distribution M)
    (hπ : P.IsStationary π) (r : S → ℝ) (hr : ∑ i, r i = 1) :
    ∃ G : Matrix S S ℝ, pencil P r * G = 1 ∧
      ∀ x y, π.val y * (P.visitMean x y).toReal = G y y - G x y := by
  classical
  choose f f0 fn fd using potential P hi
  let D y x := f y x - ∑ z, P.prob x z * f y z
  let c y := 1 - D y y
  have drift y x : D y x = 1 - if x = y then c y else 0 := by
    by_cases e : x = y
    · subst x; simp [c]
    · simp only [e, ite_false, sub_zero, D]; linarith [fd y x e]
  have norm y : π.val y * c y = 1 := by
    have h : ∑ x, π.val x * D y x = 0 := stationary_drift P π hπ _
    simp_rw [drift, mul_sub, mul_one, mul_ite, mul_zero] at h
    simp [sum_sub_distrib, π.sum_one] at h; linarith
  let b y := π.val y + π.val y * ∑ z, r z * f y z
  let G : Matrix S S ℝ := of fun x y ↦ b y - π.val y * f y x
  refine ⟨G, ?_, ?_⟩
  · ext x y
    rw [add_mul, sub_mul, one_mul, Matrix.add_apply, Matrix.sub_apply]
    change (b y - π.val y * f y x) - (∑ z, P.prob x z * (b y - π.val y * f y z)) +
      (∑ z, (1 * r z) * (b y - π.val y * f y z)) = _
    simp only [one_mul, weighted_sub _ _ (P.row_sum x), weighted_sub _ _ hr, Matrix.one_apply]
    have d := drift y x; dsimp only [D] at d
    by_cases e : x = y
    · subst x; simp only [ite_true] at *; dsimp [b]; nlinarith [congrArg (π.val y * ·) d, norm y]
    · simp only [e, ite_false, sub_zero] at *; dsimp [b]; nlinarith [congrArg (π.val y * ·) d]
  · intro x y
    have he : P.visitMean x y = ENNReal.ofReal (f y x) :=
      hitting_mean P x y (f0 y) (fn y) (fd y)
    rw [he, ENNReal.toReal_ofReal (fn y x)]; simp [G, f0]

private lemma stationary_exists (P : StochasticMatrix M) :
    ∃ π : Distribution M, P.IsStationary π := by
  obtain ⟨v, hv, hs, he⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary
      P.toMatrix_mem_rowStochastic
  exact ⟨⟨v, hv, hs⟩, fun j ↦ congrFun he j⟩

private lemma unit_pencil (P : StochasticMatrix M) (hi : P.IsIrreducible) (r : S → ℝ)
    (hr : ∑ i, r i = 1) : IsUnit (pencil P r).det := by
  obtain ⟨π, hπ⟩ := stationary_exists P; obtain ⟨G, h, _⟩ := model P hi π hπ r hr
  exact Matrix.isUnit_det_of_right_inverse h

/-- **Finite mean time to any state.** For a finite irreducible chain, the expected first
visit to any state is finite, including when the starting point is the target.

Source: Pitman and Tang, [§1, pp. 2, 5, (1.1), (1.11)](https://arxiv.org/pdf/1603.09017v3#page=2),
for positive first-passage times. An initial visit counts here. -/
public theorem visitMean_lt_top (P : StochasticMatrix M) (hi : P.IsIrreducible) (x y : S) :
    P.visitMean x y < ⊤ := by
  obtain ⟨f, h0, hn, hd⟩ := potential P hi y
  rw [visitMean, hitting_mean P x y h0 hn hd]
  exact ENNReal.ofReal_lt_top

/-- **Hitting times from a fundamental matrix.** Let $P$ be finite and irreducible, with
stationary distribution $\pi$. For any real reference row $r$ with sum one,
$\pi_y\mathbb E_x\tau_y=Z_r(y,y)-Z_r(x,y)$. The formula also holds for periodic chains;
both sides are zero when $x=y$.

Source: Hunter,
[Theorem 1, (2.1), and Corollary 7.1, (4.6), pp. 4, 7](https://arxiv.org/pdf/1602.05247#page=7),
gives the entry differences for a generalized inverse whose row sums are constant. Here they
equal one. Counting the initial visit removes the diagonal return term. -/
public theorem visitMean_eq_reference_difference (P : StochasticMatrix M) (hi : P.IsIrreducible)
    (π : Distribution M) (hπ : P.IsStationary π) (r : S → ℝ) (hr : ∑ i, r i = 1) (x y : S) :
    π.val y * (P.visitMean x y).toReal =
      P.referenceFundamental r y y - P.referenceFundamental r x y := by
  obtain ⟨G, h, g⟩ := model P hi π hπ r hr
  simpa only [referenceFundamental, Matrix.inv_eq_right_inv h] using g x y

private lemma rowZ (P : StochasticMatrix M) (hi : P.IsIrreducible) (r : S → ℝ)
    (hr : ∑ i, r i = 1) (x : S) :
    ∑ y, P.referenceFundamental r x y = 1 := by
  have a : pencil P r *ᵥ (1 : S → ℝ) = 1 := by
    ext i
    change ∑ j, (((1 : Matrix S S ℝ) i j - P.prob i j) + 1 * r j) * 1 = 1
    simp [Matrix.one_apply, sum_add_distrib, sum_sub_distrib, P.row_sum, hr]
  have e := congrArg (fun v ↦ P.referenceFundamental r *ᵥ v) a
  change (∑ y, P.referenceFundamental r x y) = 1
  change (pencil P r)⁻¹ *ᵥ (pencil P r *ᵥ (1 : S → ℝ)) = (pencil P r)⁻¹ *ᵥ 1 at e
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (unit_pencil P hi r hr), one_mulVec] at e
  change (∑ y, (pencil P r)⁻¹ x y) = 1
  simpa [mulVec, dotProduct] using congrFun e.symm x

/-- **Trace formula with an arbitrary reference row.** Let $P$ be a finite irreducible chain
with stationary distribution $\pi$. Draw the target from $\pi$ independently of the entire chain
trajectory. From every starting state the mean time to this target, counting a visit at
time zero, is $\operatorname{tr}(Z_r)-1$ for any real reference
row $r$ with sum one. The trace does not depend on $r$, whose entries may have either sign.

Source: Altafini, Bini, Cutini, Meini and Poloni,
[Lemma 2.1 and Corollary 2.2, (2.1), p. 651](https://arpi.unipi.it/bitstream/11568/1170026/2/Poloni_1170026.pdf#page=4),
give this identity for a real row of sum one. Compare Hunter (2006), *Mixing times with
applications to perturbed Markov chains*, Theorem 2.4, via Catral et al.
[§2, (2.4)–(2.6), pp. 4–5](https://mural.maynoothuniversity.ie/id/eprint/2185/1/SK_kemeny0209_revised.pdf#page=5),
and Hunter’s [generalized-inverse trace formula, p. 5](https://arxiv.org/pdf/1208.4716#page=5).
Their positive-return constant is one larger. -/
public theorem targetTime_eq_trace (P : StochasticMatrix M) (hi : P.IsIrreducible)
    (π : Distribution M) (hπ : P.IsStationary π) (r : S → ℝ) (hr : ∑ i, r i = 1) (x : S) :
    P.targetTime π x = (P.referenceFundamental r).trace - 1 := by
  unfold targetTime; simp_rw [visitMean_eq_reference_difference P hi π hπ r hr]
  rw [sum_sub_distrib, rowZ P hi r hr]; rfl

private lemma pencil_step {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (r : S → ℝ) :
    pencil Q r = pencil P r - vecMulVec u v := by dsimp only [pencil]; rw [h]; abel

private lemma det_step {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible)
    (r : S → ℝ) (hr : ∑ i, r i = 1) : (pencil Q r).det =
    (pencil P r).det * (1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u))) := by
  rw [pencil_step h, sub_eq_add_neg, ← Matrix.neg_vecMulVec,
    Matrix.det_add_vecMulVec_of_isUnit_det _ _ _ (unit_pencil P hi r hr)]
  rw [Matrix.mulVec_neg, dotProduct_neg]; rfl

private lemma resolvent {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible) (hj : Q.IsIrreducible)
    (r : S → ℝ) (hr : ∑ i, r i = 1) : Q.referenceFundamental r - P.referenceFundamental r =
      vecMulVec (Q.referenceFundamental r *ᵥ u) (v ᵥ* P.referenceFundamental r) := by
  let A := pencil P r; let B := pencil Q r
  have diff : A - B = vecMulVec u v := by dsimp only [A, B]; rw [pencil_step h]; abel
  change B⁻¹ - A⁻¹ = _
  have units : IsUnit B ↔ IsUnit A := iff_of_true
    ((Matrix.isUnit_iff_isUnit_det B).2 (unit_pencil Q hj r hr))
    ((Matrix.isUnit_iff_isUnit_det A).2 (unit_pencil P hi r hr))
  rw [Matrix.inv_sub_inv units, diff, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]; rfl

private lemma perturbed_column {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible) (hj : Q.IsIrreducible)
    (r : S → ℝ) (hr : ∑ i, r i = 1) (i : S) :
    (1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u))) * (Q.referenceFundamental r *ᵥ u) i =
      (P.referenceFundamental r *ᵥ u) i := by
  have e := congrArg (fun H : Matrix S S ℝ ↦ (H *ᵥ u) i) (resolvent h hi hj r hr)
  change ((Q.referenceFundamental r - P.referenceFundamental r) *ᵥ u) i = (_ *ᵥ u) i at e
  rw [sub_mulVec, Matrix.vecMulVec_mulVec, ← dotProduct_mulVec] at e
  change (Q.referenceFundamental r *ᵥ u) i - (P.referenceFundamental r *ᵥ u) i =
    (Q.referenceFundamental r *ᵥ u) i * (v ⬝ᵥ (P.referenceFundamental r *ᵥ u)) at e
  nlinarith

/-- **Exact change in the stationary random-target time.** Let $P$ and $Q=P+uv^T$ be finite
irreducible transition matrices. Use the same real reference row $r$ of sum one for both and
put $Z=Z_r(P)$. Then the change, new time minus old, is $v^TZ^2u/(1-v^TZu)$. Each chain uses
its own stationary target law; their starting states need not agree.

Source: Altafini et al.,
[Theorem 3.1, (3.3)–(3.5), pp. 652–653](https://arpi.unipi.it/bitstream/11568/1170026/2/Poloni_1170026.pdf#page=5),
take the trace of the Woodbury update for removal of a non-cut edge in a weighted undirected
graph. Here the same algebra gives a scalar quotient for any admissible rank-one transition change,
without an undirected graph assumption. Catral et al.
[§5, (5.17)–(5.18), Theorems 5.3 and 5.5, pp. 11–12](https://mural.maynoothuniversity.ie/id/eprint/2185/1/SK_kemeny0209_revised.pdf#page=11)
treat single-row changes and identical changes to all rows, respectively. -/
public theorem targetTime_sub_rankOne {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible) (hj : Q.IsIrreducible)
    (π η : Distribution M) (hπ : P.IsStationary π) (hη : Q.IsStationary η)
    (r : S → ℝ) (hr : ∑ i, r i = 1) (x y : S) :
    Q.targetTime η y - P.targetTime π x =
      ((v ᵥ* P.referenceFundamental r) ⬝ᵥ (P.referenceFundamental r *ᵥ u)) /
        (1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u))) := by
  have nz : 1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u)) ≠ 0 := by
    intro hz; have eq := det_step h hi r hr; rw [hz, mul_zero] at eq
    exact (unit_pencil Q hj r hr).ne_zero eq
  rw [targetTime_eq_trace Q hj η hη r hr, targetTime_eq_trace P hi π hπ r hr]
  rw [sub_sub_sub_cancel_right, ← Matrix.trace_sub, resolvent h hi hj r hr, Matrix.trace_vecMulVec]
  apply (eq_div_iff nz).2
  change (∑ i, _ * _) * _ = ∑ i, _ * _
  rw [sum_mul]; apply sum_congr rfl; intro i _
  have eq := perturbed_column h hi hj r hr i
  linear_combination (v ᵥ* P.referenceFundamental r) i * eq

/-- **Interpolation of transition matrices.** At each step, conditional on the whole past,
choose $Q$ with probability $t$ and $P$ otherwise, then use the chosen transition row.
The resulting transition matrix is $(1-t)P+tQ$.

Source: Catral et al.,
[§5, Theorem 5.12, p. 17](https://mural.maynoothuniversity.ie/id/eprint/2185/1/SK_kemeny0209_revised.pdf#page=17),
study convex mixtures of transition matrices; their convexity result concerns symmetric doubly
stochastic endpoints. The mixture itself requires neither restriction. -/
@[expose] public def interpolate (P Q : StochasticMatrix M) (t : Set.Icc (0 : ℝ) 1) :
    StochasticMatrix M where
  prob i j := (1 - t.val) * P.prob i j + t.val * Q.prob i j
  nonneg i j := add_nonneg (mul_nonneg (sub_nonneg.2 t.property.2) (P.nonneg i j))
    (mul_nonneg t.property.1 (Q.nonneg i j))
  row_sum i := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, P.row_sum, Q.row_sum]; ring

private lemma irreducible_mid (P Q : StochasticMatrix M) (hi : P.IsIrreducible)
    (hj : Q.IsIrreducible)
    (t : Set.Icc (0 : ℝ) 1) : (P.interpolate Q t).IsIrreducible := by
  by_cases endpt : t.val = 1
  · have eq : P.interpolate Q t = Q := by cases Q; simp [interpolate, endpt]
    rwa [eq]
  let T := P.interpolate Q t
  have pos : 0 < 1 - t.val := sub_pos.2 (lt_of_le_of_ne t.property.2 endpt)
  have le (n : ℕ) (i j : S) : (1 - t.val) ^ n * P.matPow n i j ≤ T.matPow n i j := by
    induction n generalizing i with
    | zero => simp [matPow]
    | succ n ih =>
      rw [matPow, matPow, pow_succ, mul_sum]; apply sum_le_sum; intro k _
      have A : (1 - t.val) * P.prob i k ≤ T.prob i k :=
        le_add_of_nonneg_right (mul_nonneg t.property.1 (Q.nonneg _ _))
      calc _ = ((1 - t.val) * P.prob i k) * ((1 - t.val) ^ n * P.matPow n k j) := by ring
           _ ≤ _ := mul_le_mul A (ih k)
             (mul_nonneg (pow_nonneg pos.le _) (P.matPow_nonneg ..)) (T.nonneg ..)
  intro i j; obtain ⟨k, hk, h⟩ := hi i j
  exact ⟨k, hk, (mul_pos (pow_pos pos _) h).trans_le (le _ _ _)⟩

private lemma interpolate_step {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (t : Set.Icc (0 : ℝ) 1) :
    (P.interpolate Q t).toMatrix = P.toMatrix + vecMulVec (t.val • u) v := by
  ext i j; have e := congrFun (congrFun h i) j
  change Q.prob i j = P.prob i j + u i * v j at e
  change (1 - t.val) * P.prob i j + t.val * Q.prob i j = P.prob i j + (t.val * u i) * v j
  rw [e]; ring

/-- **Positivity of the rank-one denominator.** For two irreducible transition matrices
$Q=P+uv^T$ and any row $r$ of total mass one, $1-v^TZ_r(P)u>0$. Neither reversibility nor
aperiodicity is assumed.

Source: Hunter, [Theorem 10(c), (5.7), p. 9](https://arxiv.org/pdf/1602.05247#page=9), gives the
nonzero Sherman–Morrison denominator for a stationary-law update. Strict positivity here follows
because every matrix on the segment is irreducible: the determinant cannot vanish, and the scalar
determinant ratio starts at one. -/
public theorem rankOne_denominator_pos {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible) (hj : Q.IsIrreducible)
    (r : S → ℝ) (hr : ∑ i, r i = 1) : 0 < 1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u)) := by
  let b := v ⬝ᵥ (P.referenceFundamental r *ᵥ u)
  by_contra! hn; have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbp : 0 < b := zero_lt_one.trans_le hb
  let t : Set.Icc (0 : ℝ) 1 := ⟨b⁻¹, inv_nonneg.2 hbp.le, inv_le_one_of_one_le₀ hb⟩
  have E := det_step (interpolate_step h t) hi r hr
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at E
  change _ = _ * (1 - b⁻¹ * b) at E
  rw [inv_mul_cancel₀ hbp.ne', sub_self, mul_zero] at E
  exact (unit_pencil _ (irreducible_mid P Q hi hj t) r hr).ne_zero E

/-- **Interpolation rule for Kemeny's constant.** Let $Q=P+uv^T$ with both endpoints finite
irreducible transition matrices. Fix a real row $r$ with sum one. For $0\le t\le1$, the mean
time to a stationary random target for $(1-t)P+tQ$, counting a visit at time zero, is
$$K_t=\frac{(1-t)K_0+t d K_1}{(1-t)+td},\qquad d=1-v^TZ_r(P)u>0.$$
For each chain, draw the target from its own stationary distribution independently of
the entire trajectory. The intermediate time lies between the two
endpoint times, but need not equal their ordinary affine interpolation.

Source: The fractional-linear identity follows here by scaling the rank-one update in the trace
comparison of Altafini et al.
[Theorem 3.1, (3.5), pp. 652–653](https://arpi.unipi.it/bitstream/11568/1170026/2/Poloni_1170026.pdf#page=5).
Compare Catral et al.
[Theorem 5.12, p. 17](https://mural.maynoothuniversity.ie/id/eprint/2185/1/SK_kemeny0209_revised.pdf#page=17):
their convexity bound for symmetric doubly stochastic matrices is not this identity. -/
public theorem targetTime_interpolate {P Q : StochasticMatrix M} {u v : S → ℝ}
    (h : Q.toMatrix = P.toMatrix + vecMulVec u v) (hi : P.IsIrreducible) (hj : Q.IsIrreducible)
    (π η : Distribution M) (hπ : P.IsStationary π) (hη : Q.IsStationary η)
    (r : S → ℝ) (hr : ∑ i, r i = 1) (t : Set.Icc (0 : ℝ) 1) (ρ : Distribution M)
    (hρ : (P.interpolate Q t).IsStationary ρ) (x y z : S) :
    let d := 1 - (v ⬝ᵥ (P.referenceFundamental r *ᵥ u))
    (P.interpolate Q t).targetTime ρ z =
      ((1 - t.val) * P.targetTime π x + t.val * d * Q.targetTime η y) /
      ((1 - t.val) + t.val * d) := by
  let b := v ⬝ᵥ (P.referenceFundamental r *ᵥ u)
  let c := (v ᵥ* P.referenceFundamental r) ⬝ᵥ (P.referenceFundamental r *ᵥ u)
  have dpos : 0 < 1 - b := rankOne_denominator_pos h hi hj r hr
  have non : 0 < 1 - t.val * b := by
    by_cases tz : t.val = 0
    · simp [tz]
    · nlinarith [mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm tz)) dpos, t.property.2]
  have e := targetTime_sub_rankOne h hi hj π η hπ hη r hr x y
  have et := targetTime_sub_rankOne (interpolate_step h t) hi
    (irreducible_mid P Q hi hj t)
    π ρ hπ hρ r hr x z
  rw [Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at et
  change _ - _ = c / (1 - b) at e
  change _ - _ = t.val * c / (1 - t.val * b) at et
  rw [eq_div_iff dpos.ne'] at e; rw [eq_div_iff non.ne'] at et
  dsimp only; change _ = _ / ((1 - t.val) + t.val * (1 - b))
  apply (eq_div_iff (by nlinarith : (1 - t.val) + t.val * (1 - b) ≠ 0)).2
  linear_combination et - t.val * e

end StochasticMatrix
