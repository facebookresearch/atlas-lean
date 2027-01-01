/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SoftmaxJacobian
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Comparing the Gauss–Newton, Fisher and empirical Fisher matrices

For $K \ge 2$ classes, logits $z \in \mathbb{R}^K$ and the softmax $p = \mathrm{softmax}(z)$, the
cross-entropy loss $-\log p_y$ of a label $y$ has the gradient $p - e_y$ in the logits, where
$e_y$ is the $y$-th standard basis vector, and the Hessian $\mathrm{diag}(p) - p p^\top$, the same
for every label. For weights $q$ on the labels, write

$$M(q, p) = \sum_y q_y (e_y - p)(e_y - p)^\top.$$

With $q = p$, the labels drawn from the model itself, $M(p, p)$ is the Fisher matrix in the logits,
and it equals the Hessian. With $q$ the law of the labels in the data, $M(q, p)$ is the empirical
Fisher matrix. Through the Jacobian $J$ of the logits in the parameters, the Gauss–Newton matrix
$J^\top (\mathrm{diag}(p) - p p^\top) J$ is the Fisher matrix of the parameters, the mean outer
product of the score $J^\top (e_y - p)$ under the model's own labels. In the logits, for $q$ and $p$
of sum $1$, the empirical Fisher matrix $M(q, p)$ equals the Fisher matrix $M(p, p)$ when $q = p$;
for $K \ge 3$ classes and $p > 0$ only then, and for $K = 2$ also when $p = (1/2, 1/2)$. For a
single parameter, the step of minus the gradient divided by the empirical Fisher number can grow
without bound while the step divided by the Fisher number tends to $1$.

* `scoreMoment`: the moment $M(q, p)$.
* `logit_derivatives`: for $K \ge 2$, the derivative of $-\log \mathrm{softmax}(z)_y$ in the
  logits is $v \mapsto (p - e_y) \cdot v$, and the Jacobian of $z \mapsto p - e_y$ is
  $\mathrm{diag}(p) - p p^\top$.
* `gaussNewton_eq_fisher`: for weights $p$ of sum $1$ and every $K \times d$ matrix $J$,
  $M(p, p) = \mathrm{diag}(p) - p p^\top$ and $J^\top (\mathrm{diag}(p) - p p^\top) J$ is the
  mean of $J^\top (e_y - p) (J^\top (e_y - p))^\top$ with weights $p_y$.
* `score_eq`: for $K \ge 2$, logits $f(\theta)$ differentiable at $\theta$ with Jacobian $J$ and
  $p = \mathrm{softmax}(f(\theta))$,
  the derivative of $\log \mathrm{softmax}(f(\theta))_y$ in $\theta$ is
  $v \mapsto J^\top (e_y - p) \cdot v$.
* `empirical_fisher`: for real weights $q$ of sum $1$ and every $p$, $M(q, p)$ is
  $\mathrm{diag}(p) - p p^\top$ plus $\mathrm{diag}(\delta) - \delta p^\top - p \delta^\top$, with
  $\delta = q - p$.
* `empirical_eq_fisher_iff`: for $K \ge 3$ and weights $q$ and $p > 0$ of sum $1$,
  $M(q, p) = M(p, p)$ exactly when $q = p$.
* `empirical_eq_fisher_iff_two`: for $K = 2$ and weights of sum $1$, $M(q, p) = M(p, p)$ exactly
  when $q = p$ or $p_0 = p_1$.
* `empirical_step_unbounded`: for one parameter $\theta$, the logits $(\theta, 0)$ and labels always
  $0$, minus the gradient divided by the Fisher number is $1/p_0(\theta)$, which tends to $1$, and
  minus the gradient divided by the empirical Fisher number is $1/(1 - p_0(\theta))$, which tends
  to $\infty$.

## References

* J. Martens, *New insights and perspectives on the natural gradient method*, Journal of Machine
  Learning Research 21 (2020).
* F. Kunstner, L. Balles and P. Hennig, *Limitations of the empirical Fisher approximation for
  natural gradient descent*, Advances in Neural Information Processing Systems 32, 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.GaussNewtonFisher

open Matrix Filter Topology Finset

/-- **Sum of the outer products of $e_y - p$ with real weights $q$.** For $K$ classes and
real vectors $q, p \in \mathbb{R}^K$,

$$M(q, p) = \sum_y q_y (e_y - p)(e_y - p)^\top,$$

where $e_y$ is the $y$-th standard basis vector. For $K \ge 2$ and $p$ the softmax of the logits,
$e_y - p$ is the gradient of $\log p_y$ in the logits; $M(p, p)$ is then the Fisher matrix in the
logits, and $M(q, p)$, for $q$ the law of the labels in the data, is the empirical Fisher matrix in
the logits.

Source: introduced here, as notation. -/
noncomputable def scoreMoment {K : ℕ} (q p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  ∑ y, q y • vecMulVec (Pi.single y 1 - p) (Pi.single y 1 - p)

-- The entries of the moment.
private theorem scoreMoment_apply {K : ℕ} (q p : Fin K → ℝ) (i j : Fin K) :
    scoreMoment q p i j =
      (if i = j then q i else 0) - q i * p j - p i * q j + (∑ y, q y) * p i * p j := by
  simp only [scoreMoment, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
    Pi.single_apply, smul_eq_mul]
  have h : ∀ y, q y * (((if i = y then (1 : ℝ) else 0) - p i) * ((if j = y then 1 else 0) - p j)) =
      (if i = y then (if j = y then q y else 0) else 0) - (if i = y then q y else 0) * p j
        - p i * (if j = y then q y else 0) + q y * p i * p j := by
    intro y; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => h y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- **For $K \ge 2$ classes, the cross-entropy loss $-\log \mathrm{softmax}(z)_y$ has the
gradient $p - e_y$ and the Hessian $\mathrm{diag}(p) - p p^\top$ in the logits, for every label
$y$.** Let $K \ge 2$, $z \in \mathbb{R}^K$, $p = \mathrm{softmax}(z)$, with
$p_k = e^{z_k} / \sum_l e^{z_l}$, and let $y$ be a class. The map
$w \mapsto -\log \mathrm{softmax}(w)_y$ is differentiable at $z$ with the derivative
$v \mapsto (p - e_y) \cdot v$, and the Jacobian matrix of its gradient
$w \mapsto \mathrm{softmax}(w) - e_y$ at $z$ is

$$\mathrm{diag}(p) - p p^\top.$$

Source: the Jacobian of the softmax as stated by H. Kim, G. Papamakarios and A. Mnih, *The
Lipschitz constant of self-attention*, ICML 2021, Appendix A; the Hessian of the cross-entropy loss
in the logits as the Fisher matrix, J. Martens, *New insights and perspectives on the natural
gradient method*, JMLR 21 (2020), in substance; derived here: this statement. -/
theorem logit_derivatives {K : ℕ} (hK : 2 ≤ K) (y : Fin K) (z : Fin K → ℝ) :
    HasFDerivAt (fun w => -Real.log (softmax w y)) (Real.dotL (softmax z - Pi.single y 1)) z ∧
    MetaMathlibExt.jacobianMatrix (fun w => softmax w - Pi.single y 1) z =
      diagonal (softmax z) - vecMulVec (softmax z) (softmax z) := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  constructor
  · have h := (Real.hasFDerivAt_logSumExp z).sub (hasFDerivAt_apply y z)
    have hf : (fun w : Fin K → ℝ => -Real.log (softmax w y)) =
        fun w => Real.logSumExp w - w y := by
      funext w; rw [softmax, Real.log_softmax]; ring
    rw [hf]
    convert h using 1
    ext v
    simp [Real.dotL_apply, dotProduct_sub, softmax]
  · rw [← (softmax_jacobian hK z).1]
    ext i j
    simp only [MetaMathlibExt.jacobianMatrix_apply, Pi.sub_apply]
    exact deriv_sub_const _

/-- **For real weights $p$ of sum $1$ and every $K \times d$ matrix $J$, the matrix
$J^\top (\mathrm{diag}(p) - p p^\top) J$ is the sum of the outer products of $J^\top (e_y - p)$ with
weights $p_y$; when $p$ is the softmax of differentiable logits with Jacobian $J$, the Gauss–Newton
matrix is the Fisher matrix.** Let $p \in \mathbb{R}^K$ have sum $1$, with no sign condition, and
let $J$ be a real $K \times d$ matrix. Then $M(p, p) = \mathrm{diag}(p) - p p^\top$, and

$$J^\top (\mathrm{diag}(p) - p p^\top) J = \sum_y p_y \, J^\top (e_y - p) (J^\top (e_y - p))^\top.$$

When $p$ is the softmax of differentiable logits with Jacobian $J$ in the parameters, the left side
is the Gauss–Newton matrix and the right side the Fisher matrix of the parameters, since
$J^\top (e_y - p)$ is the score of the label $y$.

Source: J. Martens, *New insights and perspectives on the natural gradient method*, JMLR 21 (2020),
in substance; derived here: this statement. -/
theorem gaussNewton_eq_fisher {K d : ℕ} (p : Fin K → ℝ) (hp : ∑ k, p k = 1)
    (J : Matrix (Fin K) (Fin d) ℝ) :
    scoreMoment p p = diagonal p - vecMulVec p p ∧
    Jᵀ * (diagonal p - vecMulVec p p) * J =
      ∑ y, p y • vecMulVec (Jᵀ *ᵥ (Pi.single y 1 - p)) (Jᵀ *ᵥ (Pi.single y 1 - p)) := by
  have h1 : scoreMoment p p = diagonal p - vecMulVec p p := by
    ext i j
    rw [scoreMoment_apply, hp]
    by_cases hij : i = j
    · subst hij; simp [vecMulVec_apply]
    · simp [hij, vecMulVec_apply]
  refine ⟨h1, ?_⟩
  rw [← h1, scoreMoment, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

/-- **For $K \ge 2$ classes, logits $f(\theta)$ differentiable at $\theta$ with Jacobian $J$ and
$p = \mathrm{softmax}(f(\theta))$, the score of a label $y$, the gradient of $\log
\mathrm{softmax}(f(\theta))_y$ in $\theta$, is $J^\top (e_y - p)$.** Let $K \ge 2$, let $f :
\mathbb{R}^d \to \mathbb{R}^K$ be differentiable at $\theta$, let $J$ be its Jacobian matrix at
$\theta$ and $p = \mathrm{softmax}(f(\theta))$. For every class $y$, the map $\vartheta \mapsto \log
\mathrm{softmax}(f(\vartheta))_y$ is differentiable at $\theta$ with the derivative

$$v \mapsto J^\top (e_y - p) \cdot v.$$

Source: the chain rule, as used for the Fisher matrix of a network with softmax outputs by
J. Martens, *New insights and perspectives on the natural gradient method*, JMLR 21 (2020), in
substance; derived here: this statement. -/
theorem score_eq {K d : ℕ} (hK : 2 ≤ K) (f : (Fin d → ℝ) → (Fin K → ℝ)) (θ : Fin d → ℝ)
    (hf : DifferentiableAt ℝ f θ) (y : Fin K) :
    HasFDerivAt (fun ϑ => Real.log (softmax (f ϑ) y))
      (Real.dotL ((MetaMathlibExt.jacobianMatrix f θ)ᵀ *ᵥ (Pi.single y 1 - softmax (f θ)))) θ := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hg := (hasFDerivAt_apply y (f θ)).sub (Real.hasFDerivAt_logSumExp (f θ))
  have hc := hg.comp θ hf.hasFDerivAt
  have hfun : (fun ϑ => Real.log (softmax (f ϑ) y)) =
      (fun w : Fin K → ℝ => w y - Real.logSumExp w) ∘ f := by
    funext ϑ; simp only [Function.comp, softmax, Real.log_softmax]
  rw [hfun]
  convert hc using 1
  ext v
  simp only [Real.dotL_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply]
  rw [← MetaMathlibExt.jacobianMatrix_mulVec_eq_fderiv f θ hf v, dotProduct_mulVec,
    vecMul_transpose, dotProduct_sub, dotProduct_single, mul_one]
  rfl

/-- **For real weights $q$ of sum $1$ and every real vector $p$, the moment $M(q, p)$ is
$\mathrm{diag}(p) - p p^\top$ plus $\mathrm{diag}(\delta) - \delta p^\top - p \delta^\top$, with
$\delta = q - p$.** Let $q, p \in \mathbb{R}^K$, with $q$ of sum $1$ and no condition on $p$.
Then

$$M(q, p) = \mathrm{diag}(p) - p p^\top + \mathrm{diag}(\delta) - \delta p^\top - p \delta^\top.$$

Source: F. Kunstner, L. Balles and P. Hennig, *Limitations of the empirical Fisher approximation
for natural gradient descent*, NeurIPS 2019, in substance; derived here: this statement. -/
theorem empirical_fisher {K : ℕ} (q p : Fin K → ℝ) (hq : ∑ k, q k = 1) :
    scoreMoment q p = (diagonal p - vecMulVec p p) +
      (diagonal (q - p) - vecMulVec (q - p) p - vecMulVec p (q - p)) := by
  ext i j
  rw [scoreMoment_apply, hq]
  by_cases hij : i = j
  · subst hij; simp [vecMulVec_apply]; ring
  · simp [hij, vecMulVec_apply]; ring

-- For $q$ and $p$ of sum $1$, the off-diagonal entries of the two moments differ by
-- $-(\delta_i p_j + p_i \delta_j)$, so equal moments give $\delta_i p_j + p_i \delta_j = 0$.
private theorem moment_offdiag {K : ℕ} {q p : Fin K → ℝ} (hq : ∑ k, q k = 1)
    (hp : ∑ k, p k = 1) (h : scoreMoment q p = scoreMoment p p) {i j : Fin K} (hij : i ≠ j) :
    (q i - p i) * p j + p i * (q j - p j) = 0 := by
  have := congrFun (congrFun h i) j
  rw [scoreMoment_apply, scoreMoment_apply, hq, hp] at this
  simp only [hij, ite_false] at this
  linarith

/-- **For $K \ge 3$ classes and real weights $q$ and $p$ of sum $1$ with every $p_k > 0$, the
moments $M(q, p)$ and $M(p, p)$ are equal exactly when $q = p$.** Let $K \ge 3$ and
$q, p \in \mathbb{R}^K$ both of sum $1$, with $p_k > 0$ for every $k$. Then $M(q, p) = M(p, p)$ if
and only if $q = p$.

Source: F. Kunstner, L. Balles and P. Hennig, *Limitations of the empirical Fisher approximation
for natural gradient descent*, NeurIPS 2019, in substance; derived here: this statement. -/
theorem empirical_eq_fisher_iff {K : ℕ} (hK : 3 ≤ K) (q p : Fin K → ℝ) (hq : ∑ k, q k = 1)
    (hp : ∑ k, p k = 1) (hpos : ∀ k, 0 < p k) :
    scoreMoment q p = scoreMoment p p ↔ q = p := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  funext i
  -- two indices different from `i` and from each other
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin K, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    have e : ∀ a b : Fin K, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg _ e)
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, e _ _ (by simp; omega), e _ _ (by simp; omega),
        e _ _ (by simp)⟩
    by_cases h1 : i.val = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, e _ _ (by simp; omega), e _ _ (by simp; omega),
        e _ _ (by simp)⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, e _ _ (by simp; omega), e _ _ (by simp; omega),
        e _ _ (by simp)⟩
  have e1 := moment_offdiag hq hp h hij
  have e2 := moment_offdiag hq hp h hik
  have e3 := moment_offdiag hq hp h hjk
  have key : 2 * (q i - p i) * (p j * p k) = 0 := by
    linear_combination p k * e1 + p j * e2 - p i * e3
  have hjk' : 0 < p j * p k := mul_pos (hpos j) (hpos k)
  have : q i - p i = 0 := by
    rcases mul_eq_zero.1 key with h' | h'
    · linarith
    · linarith
  linarith

/-- **For $2$ classes and real weights $q$ and $p$ of sum $1$, the moments $M(q, p)$ and $M(p, p)$
are equal exactly when $q = p$ or $p_0 = p_1$.** Let
$q, p \in \mathbb{R}^2$ both of sum $1$, with no sign condition. Then $M(q, p) = M(p, p)$ if and
only if $q = p$ or $p_0 = p_1$; in the second case $p = (1/2, 1/2)$ and every $q$ of sum $1$ gives
$M(q, p) = M(p, p)$.

Source: derived here. -/
theorem empirical_eq_fisher_iff_two (q p : Fin 2 → ℝ) (hq : ∑ k, q k = 1)
    (hp : ∑ k, p k = 1) :
    scoreMoment q p = scoreMoment p p ↔ q = p ∨ p 0 = p 1 := by
  rw [Fin.sum_univ_two] at hq hp
  constructor
  · intro h
    have e := moment_offdiag (by rw [Fin.sum_univ_two]; exact hq)
      (by rw [Fin.sum_univ_two]; exact hp) h (i := 0) (j := 1) (by decide)
    have key : (q 0 - p 0) * (p 0 - p 1) = 0 := by
      linear_combination (-1 : ℝ) * e + p 0 * hq - p 0 * hp
    rcases mul_eq_zero.1 key with h0 | h0
    · left
      funext k
      fin_cases k
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]
    · have hp0 : p 0 = 1 / 2 := by linarith
      have hp1 : p 1 = 1 / 2 := by linarith
      ext i j
      rw [scoreMoment_apply, scoreMoment_apply, Fin.sum_univ_two, Fin.sum_univ_two, hq, hp]
      fin_cases i <;> fin_cases j <;> simp [hp0, hp1] <;> linarith

/-- **For one parameter $\theta$, the logits $(\theta, 0)$ and labels always $0$, minus the
gradient divided by the Fisher number is $1/p_0(\theta)$, which tends to $1$ as
$\theta \to \infty$, and minus the gradient divided by the empirical Fisher number is
$1/(1 - p_0(\theta))$, which tends to $\infty$.** Let $p(\theta) = \mathrm{softmax}(\theta, 0)$ for
a real parameter $\theta$, let $g(\theta)$ be the derivative of $-\log p_0(\theta)$, the loss when
the label is always $0$, and let $F(\theta)$ and $E(\theta)$ be the entries $(0, 0)$ of
$M(p(\theta), p(\theta))$ and of $M(e_0, p(\theta))$, the Fisher and the empirical Fisher numbers
of the parameter, whose Jacobian is $(1, 0)^\top$. Then for every $\theta$

$$-g(\theta)/F(\theta) = 1/p_0(\theta), \qquad -g(\theta)/E(\theta) = 1/(1 - p_0(\theta)),$$

and as $\theta \to \infty$ the first tends to $1$ and the second to $\infty$.

Source: F. Kunstner, L. Balles and P. Hennig, *Limitations of the empirical Fisher approximation
for natural gradient descent*, NeurIPS 2019, in substance (the empirical Fisher step near a
minimum); derived here: this example. -/
theorem empirical_step_unbounded :
    let p : ℝ → Fin 2 → ℝ := fun θ => softmax ![θ, 0]
    let g : ℝ → ℝ := fun θ => deriv (fun ϑ => -Real.log (p ϑ 0)) θ
    let F : ℝ → ℝ := fun θ => scoreMoment (p θ) (p θ) 0 0
    let E : ℝ → ℝ := fun θ => scoreMoment (Pi.single 0 1) (p θ) 0 0
    (∀ θ, -g θ / F θ = 1 / p θ 0 ∧ -g θ / E θ = 1 / (1 - p θ 0)) ∧
      Tendsto (fun θ => -g θ / F θ) atTop (𝓝 1) ∧
      Tendsto (fun θ => -g θ / E θ) atTop atTop := by
  intro p g F E
  -- the two coordinates of the softmax
  have hp0 : ∀ θ, p θ 0 = 1 / (1 + Real.exp (-θ)) := by
    intro θ
    simp only [p, softmax, Real.softmax, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    rw [Real.exp_neg]; field_simp
  have hsum : ∀ θ, p θ 0 + p θ 1 = 1 := by
    intro θ
    have := sum_softmax (ι := Fin 2) ![θ, 0]
    rw [Fin.sum_univ_two] at this
    exact this
  have hpos : ∀ θ, 0 < p θ 0 ∧ p θ 0 < 1 := by
    intro θ
    rw [hp0]
    have := Real.exp_pos (-θ)
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]; linarith
  -- the derivative of the loss in the parameter
  have hg : ∀ θ, g θ = p θ 0 - 1 := by
    intro θ
    have hcurve : HasDerivAt (fun ϑ : ℝ => (![ϑ, 0] : Fin 2 → ℝ)) ![1, 0] θ := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_id' θ
      · simpa using hasDerivAt_const θ (0 : ℝ)
    have h := (logit_derivatives (le_refl 2) 0 ![θ, 0]).1.comp_hasDerivAt θ hcurve
    have : g θ = Real.dotL (softmax ![θ, 0] - Pi.single 0 1) ![1, 0] := h.deriv
    rw [this, Real.dotL_apply]
    simp [dotProduct, Fin.sum_univ_two, p]
  have hF : ∀ θ, F θ = p θ 0 * (1 - p θ 0) := by
    intro θ
    simp only [F]
    rw [scoreMoment_apply, Fin.sum_univ_two, hsum]
    simp; ring
  have hE : ∀ θ, E θ = (1 - p θ 0) ^ 2 := by
    intro θ
    simp only [E]
    rw [scoreMoment_apply, Fin.sum_univ_two]
    simp; ring
  have hstep : ∀ θ, -g θ / F θ = 1 / p θ 0 ∧ -g θ / E θ = 1 / (1 - p θ 0) := by
    intro θ
    obtain ⟨h0, h1⟩ := hpos θ
    have h1' : 0 < 1 - p θ 0 := by linarith
    rw [hg, hF, hE]
    constructor <;> field_simp <;> ring
  refine ⟨hstep, ?_, ?_⟩
  · have h : ∀ θ, -g θ / F θ = 1 + Real.exp (-θ) := by
      intro θ; rw [(hstep θ).1, hp0]; field_simp
    simp only [h]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_add 1
  · have h : ∀ θ, -g θ / E θ = 1 + Real.exp θ := by
      intro θ
      rw [(hstep θ).2, hp0]
      have := Real.exp_pos (-θ)
      rw [Real.exp_neg] at this ⊢
      field_simp
      ring
    simp only [h]
    exact tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop

end Cslib.MachineLearning.GaussNewtonFisher
