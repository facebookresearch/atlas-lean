/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear models, temporal-difference solutions and Bellman error features

For a Markov reward process with transition matrix `P`, reward `R` and discount `γ`, features given
by the columns of a matrix `Φ` and positive weights `ξ` on the states, the temporal-difference
solutions `w` are those whose Bellman residual `R + γ P Φ w - Φ w` is `ξ`-orthogonal to every
feature. They are the solutions `w` of `Φ w = Φ (r_Φ + γ P_Φ w)`, where `(r_Φ, P_Φ)` is the linear
model obtained by least squares, hence of its value equation `w = r_Φ + γ P_Φ w` when the features
are linearly independent, and their Bellman residual splits into the model's errors on the reward
and on the next features. When `P` does not increase the `ξ`-weighted norm, adding the Bellman error
of a function `V̂` to features whose span contains `V̂` brings the error of the best approximation
of the value to at most `γ` times the error of `V̂`.

## Statements

* `tdSolution_linearModel`: the temporal-difference solutions and the linear model.
* `bellmanErrorFeature_bestApprox_le`: Bellman error features.

## Implementation notes

The `ξ`-orthogonal projections are not used: the least-squares fits, the temporal-difference
solutions and the best approximations are described by their normal equations or by their
minimality, and `Φᵀ Ξ` with `Ξ = diagonal ξ` gives the inner products with the features.

## References

* [R. Parr, L. Li, G. Taylor, C. Painter-Wakefield and M. L. Littman, *An analysis of linear
  models, linear value-function approximation, and feature selection for reinforcement
  learning*][parr2008linear]
* [R. Parr, C. Painter-Wakefield, L. Li and M. L. Littman, *Analyzing feature generation for
  value-function approximation*][parr2007feature]
* R. Schoknecht, *Optimality of reinforcement learning algorithms with linear function
  approximation*, Advances in Neural Information Processing Systems 15, 1555–1562, 2002 (not read;
  unverified)
* B. Van Roy, *Learning and Value Function Approximation in Complex Decision Processes*, PhD
  thesis, Massachusetts Institute of Technology, 1998 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Finset Filter Topology Simplex

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]

/-! ### The weighted Gram map -/

omit [Fintype ι] in
-- `(Φᵀ Ξ x) j = ∑ₛ ξ s Φ s j x s`.
private theorem gram_mulVec_apply (Φ : Matrix S ι ℝ) (ξ : S → ℝ) (x : S → ℝ) (j : ι) :
    ((Φᵀ * diagonal ξ) *ᵥ x) j = ∑ s, ξ s * Φ s j * x s := by
  simp only [mulVec, dotProduct, mul_diagonal, transpose_apply]
  exact sum_congr rfl fun s _ => by ring

-- `u ⬝ᵥ Φᵀ Ξ (Φ u) = ∑ₛ ξ s ((Φ u) s)²`.
private theorem dotProduct_gram (Φ : Matrix S ι ℝ) (ξ : S → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((Φᵀ * diagonal ξ) *ᵥ (Φ *ᵥ u)) = ∑ s, ξ s * (Φ *ᵥ u) s ^ 2 := by
  simp only [dotProduct, gram_mulVec_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have e : (Φ *ᵥ u) s = ∑ j, Φ s j * u j := rfl
  calc ∑ j, u j * (ξ s * Φ s j * (Φ *ᵥ u) s) = ξ s * (Φ *ᵥ u) s * ∑ j, Φ s j * u j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ξ s * (Φ *ᵥ u) s ^ 2 := by rw [← e]; ring

-- With positive weights, a vector of the span of the features that is orthogonal to every feature
-- is zero.
private theorem mulVec_eq_zero_of_gram {Φ : Matrix S ι ℝ} {ξ : S → ℝ} (hξ : ∀ s, 0 < ξ s)
    {u : ι → ℝ} (h : (Φᵀ * diagonal ξ) *ᵥ (Φ *ᵥ u) = 0) : Φ *ᵥ u = 0 := by
  have h0 : ∑ s, ξ s * (Φ *ᵥ u) s ^ 2 = 0 := by rw [← dotProduct_gram, h, dotProduct_zero]
  funext s
  have h1 := (sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hξ s).le (sq_nonneg _)).1 h0 s
    (mem_univ s)
  simpa using (mul_eq_zero.1 h1).resolve_left (hξ s).ne'

-- The value of a reward in the span of the features lies in that span when the span is invariant
-- under `P`.
private theorem exists_mulVec_eq_mrpValue {Φ : Matrix S ι ℝ} {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : ι → ℝ}
    {M : Matrix ι ι ℝ} (hM : P * Φ = Φ * M) :
    ∃ w, Φ *ᵥ w = mrpValue P hP hγ0 hγ1 (Φ *ᵥ r) := by
  classical
  have hpow : ∀ t, P ^ t * Φ = Φ * M ^ t := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Matrix.mul_assoc, hM, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have hclosed := Submodule.isClosed_of_finiteDimensional (LinearMap.range (mulVecLin Φ))
  have hmem : ∀ n, ∑ t ∈ range n, γ ^ t • (P ^ t *ᵥ (Φ *ᵥ r)) ∈ LinearMap.range (mulVecLin Φ) :=
    fun n => ⟨∑ t ∈ range n, γ ^ t • (M ^ t *ᵥ r), by
      simp only [mulVecLin_apply, mulVec_sum, mulVec_smul, mulVec_mulVec, hpow]⟩
  obtain ⟨w, hw⟩ := hclosed.mem_of_tendsto (tendsto_mrpValue hP hγ0 hγ1 (Φ *ᵥ r))
    (Eventually.of_forall hmem)
  exact ⟨w, hw⟩

variable [DecidableEq ι]

/-- **The temporal-difference solution is the value of a linear model.** Let $S$ be a finite set of
states, $P$ a real $S \times S$ matrix, $R : S \to \mathbb{R}$ a reward and $\gamma$ a real number.
Let $\Phi$ be a real matrix with rows indexed by the states and columns, the features, indexed by
a finite set, let $\xi(s) > 0$ be weights on the states and $\Xi$ the diagonal matrix with entries
$\xi(s)$. Let $r_\Phi$ and $P_\Phi$ be least-squares fits of $R$ and of the columns of $P\Phi$ by
the features, that is, solutions of the normal equations $\Phi^\top \Xi (R - \Phi r_\Phi) = 0$
and $\Phi^\top \Xi (P\Phi - \Phi P_\Phi) = 0$: $\Phi r_\Phi$ and the columns of $\Phi P_\Phi$
are the $\xi$-weighted orthogonal projections of $R$ and of the columns of $P\Phi$ onto the span
of the features. Call $w$ a temporal-difference solution if the Bellman residual
$R + \gamma P \Phi w - \Phi w$ is $\xi$-orthogonal to every feature,
$\Phi^\top \Xi (R + \gamma P \Phi w - \Phi w) = 0$, that is, $\Phi w$ is the $\xi$-weighted
orthogonal projection of $R + \gamma P \Phi w$ onto the span of the features.

1. $w$ is a temporal-difference solution if and only if
   $\Phi (r_\Phi + \gamma P_\Phi w) = \Phi w$.
2. For a temporal-difference solution $w$, the Bellman residual splits into the errors of the
   linear model on the reward and on the next features:
   $R + \gamma P \Phi w - \Phi w = \Delta_R + \gamma \Delta_\Phi w$, with
   $\Delta_R = R - \Phi r_\Phi$ and $\Delta_\Phi = P\Phi - \Phi P_\Phi$.
3. If the columns of $\Phi$ are linearly independent, then $G = \Phi^\top \Xi \Phi$ is invertible,
   $r_\Phi = G^{-1} \Phi^\top \Xi R$, $P_\Phi = G^{-1} \Phi^\top \Xi P \Phi$, and $w$ is a
   temporal-difference solution if and only if $w = r_\Phi + \gamma P_\Phi w$, the value equation
   of the linear model.
4. Suppose that $P$ is row-stochastic (nonnegative entries, rows summing to $1$) and
   $0 \le \gamma < 1$, and let $V$ be the value of $R$, the unique solution of
   $V = R + \gamma P V$. If $R$ lies in the span of the features and the span is invariant under
   $P$ ($P \Phi = \Phi M$ for some matrix $M$), then a temporal-difference solution exists and
   every temporal-difference solution $w$ satisfies $\Phi w = V$.

Source: [R. Parr, L. Li, G. Taylor, C. Painter-Wakefield and M. L. Littman, *An analysis of linear
models, linear value-function approximation, and feature selection for reinforcement learning*
(§2.1, equation (1), and §2.2, equations (5) and (6), p. 2; §3.1, equations (7)–(9) and
Theorem 3.1, p. 3; §4, Theorem 4.1 and its proof, p. 4; §5.3, Theorems 5.4 and 5.5 and their
proofs, pp. 5–6; pages of the proceedings copy)][parr2008linear]. Items 1 and 3 are Theorem 3.1
with equations (5) and (6), item 2 is Theorem 4.1, stated there for the fixed point, and item 4 is
the case $\hat R = R$ of Theorem 5.5, whose proof gives the existence through the series
$\sum_i \gamma^i P^i R$. The paper proves them for linearly independent features and unweighted
projections, and says that they extend to linearly dependent features (footnote 1, p. 2) and to
weighted projections (§2.2, p. 2, and §3, p. 3); both extensions are proved here. The authors'
addendum to the paper credits the equivalence of item 3 to the proof of Lemma 1 of R. Schoknecht,
*Optimality of reinforcement learning algorithms with linear function approximation*, Advances in
Neural Information Processing Systems 15, 1555–1562, 2002 (not read; unverified). -/
theorem tdSolution_linearModel (Φ : Matrix S ι ℝ) {ξ : S → ℝ} (hξ : ∀ s, 0 < ξ s)
    (P : Matrix S S ℝ) (R : S → ℝ) (γ : ℝ) {rΦ : ι → ℝ} {PΦ : Matrix ι ι ℝ}
    (hr : (Φᵀ * diagonal ξ) *ᵥ (R - Φ *ᵥ rΦ) = 0)
    (hM : Φᵀ * diagonal ξ * (P * Φ - Φ * PΦ) = 0) :
    (∀ w, (Φᵀ * diagonal ξ) *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 ↔
      Φ *ᵥ (rΦ + γ • (PΦ *ᵥ w)) = Φ *ᵥ w) ∧
    (∀ w, (Φᵀ * diagonal ξ) *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 →
      R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w = (R - Φ *ᵥ rΦ) + γ • ((P * Φ - Φ * PΦ) *ᵥ w)) ∧
    ((∀ u, Φ *ᵥ u = 0 → u = 0) →
      IsUnit (Φᵀ * diagonal ξ * Φ) ∧
      rΦ = (Φᵀ * diagonal ξ * Φ)⁻¹ *ᵥ ((Φᵀ * diagonal ξ) *ᵥ R) ∧
      PΦ = (Φᵀ * diagonal ξ * Φ)⁻¹ * (Φᵀ * diagonal ξ * (P * Φ)) ∧
      ∀ w, (Φᵀ * diagonal ξ) *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 ↔
        w = rΦ + γ • (PΦ *ᵥ w)) ∧
    ∀ (hP : P ∈ rowStochastic ℝ S) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1),
      (∃ r, R = Φ *ᵥ r) → (∃ M, P * Φ = Φ * M) →
      (∃ w, (Φᵀ * diagonal ξ) *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0) ∧
      ∀ w, (Φᵀ * diagonal ξ) *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 →
        Φ *ᵥ w = mrpValue P hP hγ0 hγ1 R := by
  set A := Φᵀ * diagonal ξ
  have hR : A *ᵥ R = A *ᵥ (Φ *ᵥ rΦ) := by rwa [mulVec_sub, sub_eq_zero] at hr
  have hPM : A * (P * Φ) = A * (Φ * PΦ) := by rwa [Matrix.mul_sub, sub_eq_zero] at hM
  -- the residual seen by the features is that of the linear model
  have hkey : ∀ w, A *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) =
      A *ᵥ (Φ *ᵥ (rΦ + γ • (PΦ *ᵥ w) - w)) := fun w => by
    have h1 : A *ᵥ (P *ᵥ (Φ *ᵥ w)) = A *ᵥ (Φ *ᵥ (PΦ *ᵥ w)) := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        hPM, ← Matrix.mul_assoc]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, hR, h1]
  have h1 : ∀ w, A *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 ↔
      Φ *ᵥ (rΦ + γ • (PΦ *ᵥ w)) = Φ *ᵥ w := fun w => by
    rw [hkey]
    constructor
    · intro h
      have := mulVec_eq_zero_of_gram hξ h
      rwa [mulVec_sub, sub_eq_zero] at this
    · intro h
      rw [mulVec_sub, h, sub_self, mulVec_zero]
  refine ⟨h1, fun w hw => ?_, fun hinj => ?_, fun hP hγ0 hγ1 ⟨r, hRr⟩ ⟨M, hPΦ⟩ => ?_⟩
  · -- item 2
    have e := (h1 w).1 hw
    funext s
    have es := congrFun e s
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at es
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mulVec,
      ← mulVec_mulVec]
    linarith
  · -- item 3
    set G := A * Φ
    have hGinj : Function.Injective G.mulVec := by
      intro u v huv
      have h0 : A *ᵥ (Φ *ᵥ (u - v)) = 0 := by
        rw [mulVec_mulVec, mulVec_sub, sub_eq_zero]
        exact huv
      exact sub_eq_zero.1 (hinj _ (mulVec_eq_zero_of_gram hξ h0))
    have hG : IsUnit G := mulVec_injective_iff_isUnit.1 hGinj
    have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).1 hG
    refine ⟨hG, ?_, ?_, fun w => ?_⟩
    · have hGr : G *ᵥ rΦ = A *ᵥ R := by rw [hR, mulVec_mulVec]
      rw [← hGr, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    · have hGP : G * PΦ = A * (P * Φ) := by rw [hPM, Matrix.mul_assoc]
      rw [← hGP, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
    · rw [h1]
      constructor
      · intro h
        exact (sub_eq_zero.1 (hinj _ (by rw [mulVec_sub, h, sub_self]))).symm
      · intro h
        rw [← h]
  · -- item 4
    have hzero : ∀ w, A *ᵥ (R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 →
        R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w = 0 := fun w hw => by
      have e : R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w = Φ *ᵥ (r + γ • (M *ᵥ w) - w) := by
        rw [hRr, mulVec_mulVec, hPΦ, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
      rw [e] at hw ⊢
      exact mulVec_eq_zero_of_gram hξ hw
    refine ⟨?_, fun w hw => ?_⟩
    · obtain ⟨w, hw⟩ := exists_mulVec_eq_mrpValue hP hγ0 hγ1 (r := r) hPΦ
      refine ⟨w, ?_⟩
      have e : R + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w = 0 := by
        rw [hw, ← hRr]
        funext s
        have := mrpValue_eq hP hγ0 hγ1 R s
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          mulVec, dotProduct]
        linarith
      rw [e, mulVec_zero]
    · have e := hzero w hw
      refine eq_mrpValue hP hγ0 hγ1 fun s => ?_
      have es := congrFun e s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mulVec, dotProduct] at es ⊢
      linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **Bellman error features multiply the squared weighted approximation error by at most the
squared discount factor when the transitions do not increase the weighted norm.** Let $P$ be a
row-stochastic matrix on a finite set $S$ of states (nonnegative entries, rows summing to $1$), $0
\le \gamma < 1$, $R : S \to \mathbb{R}$ a reward and $V$ its value, the unique solution of $V = R +
\gamma P V$. For real weights $\xi(s)$ write $\lVert v \rVert^2 = \sum_s \xi(s) v(s)^2$, and assume
that $\lVert P v \rVert^2 \le \lVert v \rVert^2$ for every function $v$ on the states. For a
function $\hat V$, write $T \hat V = R + \gamma P \hat V$ and call $T \hat V - \hat V$ its Bellman
error.

1. If a subspace $F'$ of the functions on the states contains $T \hat V$, then every function $p$
   with $\lVert V - p \rVert^2 \le \lVert V - u \rVert^2$ for every $u \in F'$ (a best
   approximation of $V$ in $F'$ when $p \in F'$) satisfies
   $\lVert V - p \rVert^2 \le \gamma^2 \lVert V - \hat V \rVert^2$.
2. Let $F_0 \subseteq F_1 \subseteq \cdots$ be subspaces and $p_0, p_1, \dots$ functions with
   $p_m \in F_m$, such that $F_{m+1}$ contains the Bellman error of $p_m$ and $p_{m+1}$ is a best
   approximation of $V$ in $F_{m+1}$, for every $m$. Then
   $\lVert V - p_m \rVert^2 \le \gamma^{2m} \lVert V - p_0 \rVert^2$ for every $m$.

Source: derived here, from two facts recalled in [R. Parr, C. Painter-Wakefield, L. Li and
M. L. Littman, *Analyzing feature generation for value-function approximation* (§2 and §3,
p. 2)][parr2007feature]: adding the Bellman error of $\hat V$ to a basis containing $\hat V$ puts
$T \hat V$ in the span, and $T$ is a $\gamma$-contraction in the weighted norm when $\xi$ is the
stationary distribution of $P$, which the paper credits to B. Van Roy, *Learning and Value Function
Approximation in Complex Decision Processes*, PhD thesis, Massachusetts Institute of Technology,
1998 (not read; unverified). The paper adds the Bellman errors of linear fixed points rather than
of best approximations, and bounds the improvement of the best approximation in its Theorem 3.4
(§3.1, p. 3). -/
theorem bellmanErrorFeature_bestApprox_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R ξ : S → ℝ)
    (hPξ : ∀ v, ∑ s, ξ s * (P *ᵥ v) s ^ 2 ≤ ∑ s, ξ s * v s ^ 2) :
    (∀ (F : Submodule ℝ (S → ℝ)) (W p : S → ℝ), R + γ • (P *ᵥ W) ∈ F →
      (∀ u ∈ F, ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - p s) ^ 2 ≤
        ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - u s) ^ 2) →
      ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - p s) ^ 2 ≤
        γ ^ 2 * ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - W s) ^ 2) ∧
    ∀ (F : ℕ → Submodule ℝ (S → ℝ)) (p : ℕ → S → ℝ), (∀ m, F m ≤ F (m + 1)) →
      (∀ m, p m ∈ F m) → (∀ m, R + γ • (P *ᵥ p m) - p m ∈ F (m + 1)) →
      (∀ m, ∀ u ∈ F (m + 1), ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - p (m + 1) s) ^ 2 ≤
        ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - u s) ^ 2) →
      ∀ m, ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - p m s) ^ 2 ≤
        γ ^ (2 * m) * ∑ s, ξ s * (mrpValue P hP hγ0 hγ1 R s - p 0 s) ^ 2 := by
  set V := mrpValue P hP hγ0 hγ1 R
  have h1 : ∀ (F : Submodule ℝ (S → ℝ)) (W p : S → ℝ), R + γ • (P *ᵥ W) ∈ F →
      (∀ u ∈ F, ∑ s, ξ s * (V s - p s) ^ 2 ≤ ∑ s, ξ s * (V s - u s) ^ 2) →
      ∑ s, ξ s * (V s - p s) ^ 2 ≤ γ ^ 2 * ∑ s, ξ s * (V s - W s) ^ 2 := by
    intro F W p hT hbest
    have e : ∀ s, V s - (R + γ • (P *ᵥ W)) s = γ * (P *ᵥ (V - W)) s := fun s => by
      have := mrpValue_eq hP hγ0 hγ1 R s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.sub_apply,
        mul_sub, sum_sub_distrib] at this ⊢
      linarith
    calc ∑ s, ξ s * (V s - p s) ^ 2 ≤ ∑ s, ξ s * (V s - (R + γ • (P *ᵥ W)) s) ^ 2 :=
          hbest _ hT
      _ = γ ^ 2 * ∑ s, ξ s * (P *ᵥ (V - W)) s ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [e]; ring
      _ ≤ γ ^ 2 * ∑ s, ξ s * (V - W) s ^ 2 :=
          mul_le_mul_of_nonneg_left (hPξ _) (sq_nonneg γ)
      _ = γ ^ 2 * ∑ s, ξ s * (V s - W s) ^ 2 := rfl
  refine ⟨h1, fun F p hmono hp hbe hbest m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hT : R + γ • (P *ᵥ p m) ∈ F (m + 1) := by
      have := (F (m + 1)).add_mem (hbe m) (hmono m (hp m))
      rwa [sub_add_cancel] at this
    calc ∑ s, ξ s * (V s - p (m + 1) s) ^ 2 ≤ γ ^ 2 * ∑ s, ξ s * (V s - p m s) ^ 2 :=
          h1 (F (m + 1)) (p m) (p (m + 1)) hT (hbest m)
      _ ≤ γ ^ 2 * (γ ^ (2 * m) * ∑ s, ξ s * (V s - p 0 s) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg γ)
      _ = γ ^ (2 * (m + 1)) * ∑ s, ξ s * (V s - p 0 s) ^ 2 := by ring

end Cslib.Algorithms.Lean.MarkovDecision
