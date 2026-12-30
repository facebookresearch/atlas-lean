/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Statistics.LinearModel.WeightedLasso

/-! # Truncating lasso for graphical Granger models of gene regulation

This is a deterministic relation on the observed matrices. Independence of replicates is a
sampling assumption, not a test on their realised values. Times and lags use zero-based indices:
`X 0` represents time 1 and `B 0` contains the coefficients at lag 1. The auxiliary functions
of `IsTruncatingLassoEstimate` use the same convention. In particular, `model` applies equally
to true coefficients and innovations or to fitted coefficients and residuals.
-/

public section

namespace GeneRegulatoryNetwork

open Matrix Finset Filter Cslib.MachineLearning.LeastSquares
open scoped Topology

local notation "Network" p:max d:max => Fin d → Matrix (Fin p) (Fin p) ℝ

/-- **Truncating lasso estimator of a graphical Granger model.** Let $X^1,\ldots,X^T$ be real
$n\times p$ expression matrices, $n,p>0$, $0\le d<T$. For target $i$, put $y_i=X^T_i$ and
$Z_{tj}=X^{T-t}_j$ (columns, $1\le t\le d$). The model for a network $B$ and errors $e$ is
$y_i=Z B_i+e_i$, with $B_i=(B^t_{ij})_{t,j}$. Nonzero entries mark edges from $j$ to $i$.

Take $\lambda>0$, $0\le\beta<1$ and $M>1$. Without a pilot, supply finite nonnegative weights
$w^t_{ij}$, all one for ordinary lasso. An adaptive pilot specifies $\lambda_0>0$ and a network
whose rows minimise the lasso objective on $Z,y_i$ with multiplier $n\lambda_0$. A nonzero
pilot entry $a$ gives weight $\max(1,1/|a|)$. At a zero entry we use infinite weight: the
corresponding coefficient must be zero in the start, every update and the estimate. Its finite
$w^t_{ij}$ in the formula below is then an arbitrary nonnegative placeholder.

At state $B$ put $\Psi^1=1$ and for $t>1$ put $\Psi^t=M$ if the number of nonzeros in the
whole matrix $B^{t-1}$ is strictly below $p^2\beta/(T-t)$, otherwise $1$. The objective is

$$
 Q_i(B,\theta)=\frac{1}{n}\|y_i-Z\theta\|_2^2+
 \lambda\sum_{t,j}\Psi^t w^t_{ij}|\theta^t_j|.
$$

Fix a feasible start, a permutation of the lags for each sweep and a tie rule. At each visit the
rule selects a row for each target given the current network, lag, target and restricted objective.
Each selection must be feasible and minimise over feasible rows, varying just that lag with
factors frozen at the pre-update state. Replace the lag matrix simultaneously for all targets.
For zero lags the path is constant. The estimate $A$ must be the limit after individual updates
and each row at each lag a feasible minimiser of its block objective at $A$. The outputs record
its model residuals, the first lag $t$ with fewer than $p^2\beta/(T-t)$ edges at $t$ minus one
(default $d$), and the largest occupied lag (default zero), separately.

Source: ATLAS, *Truncating lasso estimator of a graphical Granger model*, Model and Estimator.
Run choices, boundary conventions and the two order summaries are explicit here. The page cites
[A. Shojaie and G. Michailidis, *Discovering graphical Granger causality using the truncating
lasso penalty*, Bioinformatics (2010), §2.2 (6), §2.3 (7)–(8), Algorithm 1 and Lemma 2.1
(not read; unverified)][shojaie2010truncating]. -/
@[expose] noncomputable def IsTruncatingLassoEstimate {n p T d : ℕ} (h : d < T)
    (X : Fin T → Matrix (Fin n) (Fin p) ℝ) (lam β M : ℝ) (w : Network p d)
    (pilot : Option (ℝ × (Network p d))) (start : Network p d)
    (order : ℕ → Equiv.Perm (Fin d))
    (pick : (Network p d) → Fin d → Fin p → ((Fin p → ℝ) → ℝ) → Fin p → ℝ)
    (A : Network p d) (ε : Fin p → Fin n → ℝ) (cutoff lastLag : ℕ) : Prop :=
  0 < n ∧ 0 < p ∧ 0 < lam ∧ β ∈ Set.Ico 0 1 ∧ 1 < M ∧
  (∀ t i j, 0 ≤ w t i j) ∧ (∀ a ∈ pilot, adaptive a.1 a.2) ∧
  (∀ t i, start t i ∈ feasible t i) ∧
  (∀ k (hd : 0 < d) i, optimal (path k) (visit k hd) i (path (k + 1))) ∧
  Tendsto path atTop (𝓝 A) ∧ (∀ t i, optimal A t i A) ∧ model A ε ∧
  cutoff = thresholdOrder A ∧ lastLag = supportOrder A
where
  design : Matrix (Fin n) (Fin d × Fin p) ℝ :=
    Matrix.of fun r a => X ⟨T - (a.1.val + 2), by omega⟩ r a.2
  response (i : Fin p) (r : Fin n) : ℝ := X ⟨T - 1, by omega⟩ r i
  row (B : Network p d) (i : Fin p) (a : Fin d × Fin p) : ℝ := B a.1 i a.2
  model (B : Network p d) (e : Fin p → Fin n → ℝ) : Prop :=
    ∀ i, response i = design *ᵥ row B i + e i
  adaptive (lam₀ : ℝ) (B : Network p d) : Prop :=
    0 < lam₀ ∧ (∀ i, IsMinOn (lasso design (response i) (n * lam₀)) Set.univ (row B i)) ∧
      ∀ t i j, B t i j ≠ 0 → w t i j = max 1 (1 / |B t i j|)
  feasible (t : Fin d) (i : Fin p) : Set (Fin p → ℝ) :=
    {x | ∀ a ∈ pilot, ∀ j, a.2 t i j = 0 → x j = 0}
  edges (B : Network p d) (t : Fin d) : Finset (Fin p × Fin p) :=
    univ.filter fun a => B t a.1 a.2 ≠ 0
  threshold (t : Fin d) : ℝ := (p : ℝ) ^ 2 * β / (T - (t.val + 1) : ℝ)
  factor (B : Network p d) (t : Fin d) : ℝ :=
    if ht : 0 < t.val then
      if ((edges B ⟨t.val - 1, by omega⟩).card : ℝ) < threshold t then M else 1
    else 1
  objective (B : Network p d) (i : Fin p) (θ : Fin d × Fin p → ℝ) : ℝ :=
    2 / n * WeightedLasso.loss design (response i)
      (fun a => n / 2 * lam * factor B a.1 * w a.1 i a.2) θ
  block (B : Network p d) (t : Fin d) (i : Fin p) (x : Fin p → ℝ) : ℝ :=
    objective B i fun a => if a.1 = t then x a.2 else row B i a
  optimal (B : Network p d) (t : Fin d) (i : Fin p) (C : Network p d) : Prop :=
    C t i ∈ feasible t i ∧ IsMinOn (block B t i) (feasible t i) (C t i)
  visit (k : ℕ) (hd : 0 < d) : Fin d := order (k / d) ⟨k % d, Nat.mod_lt k hd⟩
  step (k : ℕ) (B : Network p d) : Network p d :=
    if hd : 0 < d then
      let t := visit k hd
      Function.update B t (Matrix.of fun i => pick B t i (block B t i))
    else B
  path : ℕ → (Network p d) := Nat.rec start step
  thresholdOrder (B : Network p d) : ℕ :=
    let low := univ.filter fun t => ((edges B t).card : ℝ) < threshold t
    (insert d (low.image Fin.val)).min' (by simp)
  supportOrder (B : Network p d) : ℕ :=
    (univ.filter fun t => (edges B t).Nonempty).sup fun t => t.val + 1

open IsTruncatingLassoEstimate in
theorem isTruncatingLassoEstimate_iff {n p T d : ℕ} {h : d < T}
    {X : Fin T → Matrix (Fin n) (Fin p) ℝ} {lam β M : ℝ} {w : Network p d}
    {pilot : Option (ℝ × (Network p d))} {start : Network p d}
    {order : ℕ → Equiv.Perm (Fin d)}
    {pick : (Network p d) → Fin d → Fin p → ((Fin p → ℝ) → ℝ) → Fin p → ℝ}
    {A : Network p d} {ε : Fin p → Fin n → ℝ} {cutoff lastLag : ℕ} :
    IsTruncatingLassoEstimate h X lam β M w pilot start order pick A ε cutoff lastLag ↔
      let run := path h X lam β M w start order pick
      0 < n ∧ 0 < p ∧ 0 < lam ∧ β ∈ Set.Ico 0 1 ∧ 1 < M ∧
      (∀ t i j, 0 ≤ w t i j) ∧ (∀ a ∈ pilot, adaptive h X w a.1 a.2) ∧
      (∀ t i, start t i ∈ feasible pilot t i) ∧
      (∀ k (hd : 0 < d) i, optimal h X lam β M w pilot (run k) (visit order k hd) i (run (k + 1))) ∧
      Tendsto run atTop (𝓝 A) ∧ (∀ t i, optimal h X lam β M w pilot A t i A) ∧ model h X A ε ∧
      cutoff = thresholdOrder (T := T) β A ∧ lastLag = supportOrder A :=
  Iff.rfl

end GeneRegulatoryNetwork
