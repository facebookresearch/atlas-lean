/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ExponentialGrowth
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# The Q-process on the transient states of a finite chain

The transient block `M` acts on columns, whereas the Q-process kernel acts on rows.
For a positive left eigenvector `w` with positive eigenvalue `μ`, we give the stochastic
kernel and the forward equation for the normalized, time-rescaled transient law. With a
positive right eigenvector `z` normalized by `w ⬝ᵥ z = 1`, the stationary law is `w * z`.
We prove uniqueness for irreducible cores and characterize detailed balance.

The conventions follow the ATLAS page *Gradient-flow structure of absorbing evolutionary
Markov chains via the Q-process*, paragraphs on the setting and Q-process and the formula
for the rescaled transient law. The results here concern the finite forward equation, not
its metric interpretation.
-/

@[expose] public section

open Matrix

namespace ProbabilityTheory.QProcess

variable {S : Type*} {M : Matrix S S ℝ} {μ : ℝ} {w z : S → ℝ}

/-- The Q-process kernel of a real transient block $M$ acting on columns, with left
weights $w$ and eigenvalue parameter $μ$. Its entry from $i$ to $j$ is
$w_j M_{ji}/(μ w_i)$, taken to be zero for a zero denominator. -/
noncomputable def kernel (M : Matrix S S ℝ) (μ : ℝ) (w : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => w j * M j i / (μ * w i)

/-- For a nonnegative real matrix $M$ and positive weights $w$ and scale $μ$, the Q-process
kernel has nonnegative entries. -/
theorem kernel_nonneg (hM : ∀ i j, 0 ≤ M i j) (hμ : 0 < μ) (hw : ∀ i, 0 < w i) (i j : S) :
    0 ≤ kernel M μ w i j :=
  div_nonneg (mul_nonneg (hw j).le (hM j i)) (mul_pos hμ (hw i)).le

/-- The Q-process kernel of an irreducible nonnegative real matrix is irreducible for
any positive weights $w$ and positive scale $μ$. -/
theorem kernel_isIrreducible (hM : M.IsIrreducible) (hμ : 0 < μ) (hw : ∀ i, 0 < w i) :
    (kernel M μ w).IsIrreducible := by
  have hgraph : (kernel M μ w).toQuiver = Mᵀ.toQuiver := by
    unfold Matrix.toQuiver
    congr 1
    funext i j
    have h : 0 < kernel M μ w i j ↔ 0 < Mᵀ i j := by
      simp only [kernel, of_apply, transpose_apply, div_pos_iff_of_pos_right (mul_pos hμ (hw i)),
        mul_pos_iff_of_pos_left (hw j)]
    rw [h]
  refine ⟨kernel_nonneg hM.nonneg hμ hw, ?_⟩
  rw [hgraph]
  exact hM.transpose.connected

variable [Fintype S]

/-- If $M$ is a nonnegative real matrix on a finite set and $w$ is a strictly positive
left eigenvector with eigenvalue $μ>0$, its Q-process kernel is row-stochastic. -/
theorem kernel_mem_rowStochastic [DecidableEq S] (hM : ∀ i j, 0 ≤ M i j) (hμ : 0 < μ)
    (hw : ∀ i, 0 < w i) (hleft : w ᵥ* M = μ • w) : kernel M μ w ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.mpr ⟨kernel_nonneg hM hμ hw, fun i => ?_⟩
  simp only [kernel, of_apply, ← Finset.sum_div]
  exact (congrArg (· / (μ * w i)) (congrFun hleft i)).trans (div_self (mul_pos hμ (hw i)).ne')

/-- For nonzero weights $w_i$, a real vector $p$ on a finite set and a real matrix $M$,
applying the Q-process kernel to the row with entries $w_i p_i$ gives the row with entries
$w_j (Mp)_j / μ$. Both sides are zero when $μ=0$. -/
theorem vecMul_kernel (M : Matrix S S ℝ) (μ : ℝ) (hw : ∀ i, w i ≠ 0) (p : S → ℝ) :
    (w * p) ᵥ* kernel M μ w = μ⁻¹ • (w * (M *ᵥ p)) := by
  funext j
  simp only [vecMul, dotProduct, Pi.mul_apply, kernel, of_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, _root_.mul_inv_rev]
  calc
    _ = w i * (w i)⁻¹ * (μ⁻¹ * (w j * (M j i * p i))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hw i), one_mul]

/-- For positive left and right eigenvectors $w,z$ of a finite nonnegative real matrix $M$
with common eigenvalue $μ>0$ and $w\cdot z=1$, the Q-process kernel is stochastic and
$π_i=w_i z_i$ is a strictly positive stationary probability distribution. -/
theorem stationary [DecidableEq S] (hM : ∀ i j, 0 ≤ M i j) (hμ : 0 < μ)
    (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i) (hleft : w ᵥ* M = μ • w)
    (hright : M *ᵥ z = μ • z) (hnorm : w ⬝ᵥ z = 1) :
    kernel M μ w ∈ rowStochastic ℝ S ∧ (∀ i, 0 < (w * z) i) ∧
      ∑ i, (w * z) i = 1 ∧ (w * z) ᵥ* kernel M μ w = w * z := by
  refine ⟨kernel_mem_rowStochastic hM hμ hw hleft, fun i => mul_pos (hw i) (hz i), hnorm, ?_⟩
  rw [vecMul_kernel M μ (fun i => (hw i).ne'), hright, mul_smul_comm, inv_smul_smul₀ hμ.ne']

/-- For an irreducible nonnegative real matrix $M$ on a finite set, let $w,z$ be positive
left and right eigenvectors for $μ>0$ with $w\cdot z=1$. Every invariant row of total
mass one for the Q-process kernel equals the stationary law $w_i z_i$. -/
theorem stationary_unique (hM : M.IsIrreducible) (hμ : 0 < μ) (hw : ∀ i, 0 < w i)
    (hz : ∀ i, 0 < z i) (hleft : w ᵥ* M = μ • w) (hright : M *ᵥ z = μ • z)
    (hnorm : w ⬝ᵥ z = 1) {p : S → ℝ} (hp : p ᵥ* kernel M μ w = p) (hp₁ : ∑ i, p i = 1) :
    p = w * z := by
  classical
  obtain ⟨hK, -, hsum, hinv⟩ := stationary hM.nonneg hμ hw hz hleft hright hnorm
  have hirr := kernel_isIrreducible hM hμ hw
  funext j
  have hreach (i : S) : ∃ n : ℕ, 0 < (kernel M μ w ^ n) i j := by
    obtain ⟨n, -, hn⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i j
    exact ⟨n, hn⟩
  exact congrFun (MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable
    hK hreach hp hp₁ hinv hsum) j

/-- For nonzero scale $μ$ and nonvanishing weights $w$ on a finite set, the Q-process
kernel satisfies detailed balance with weights $w_i z_i$ exactly when
$\operatorname{diag}(w) M \operatorname{diag}(z)$ is symmetric (micro-reversibility).
This is an algebraic equivalence for every real matrix $M$ and vector $z$. -/
theorem detailedBalance_iff [DecidableEq S] (hμ : μ ≠ 0) (hw : ∀ i, w i ≠ 0) :
    IsDetailedBalance (w * z) (kernel M μ w) ↔ (diagonal w * M * diagonal z).IsSymm := by
  have flow (i j : S) : (w * z) i * kernel M μ w i j =
      (diagonal w * M * diagonal z) j i / μ := by
    simp only [Pi.mul_apply, kernel, of_apply, mul_diagonal, diagonal_mul]
    field_simp [hw i]
  simp only [IsDetailedBalance, flow, div_left_inj₀ hμ, Matrix.IsSymm.ext_iff]

/-- For a finite transient column trajectory $p$, weights $w$ and scale $μ$, the rescaled
law at time $t$ has entries $w_i p_i(t/μ)/(w\cdot p(t/μ))$. Division by zero gives zero. -/
noncomputable def rescaledLaw (μ : ℝ) (w : S → ℝ) (p : ℝ → S → ℝ) (t : ℝ) : S → ℝ :=
  (w ⬝ᵥ p (t / μ))⁻¹ • (w * p (t / μ))

/-- If a finite real column $p$ satisfies $p'=Mp-p$ at $s$ and $w$ is a left eigenvector
of $M$ for $μ$, its weighted mass has derivative $(μ-1)(w\cdot p(s))$ there. -/
theorem hasDerivAt_weightedMass (hleft : w ᵥ* M = μ • w) {p : ℝ → S → ℝ} {s : ℝ}
    (hp : ∀ i, HasDerivAt (fun u => p u i) ((M *ᵥ p s) i - p s i) s) :
    HasDerivAt (fun u => w ⬝ᵥ p u) ((μ - 1) * (w ⬝ᵥ p s)) s := by
  have heq : (μ - 1) * (w ⬝ᵥ p s) = w ⬝ᵥ (M *ᵥ p s - p s) := by
    rw [dotProduct_sub, dotProduct_mulVec, hleft, smul_dotProduct, smul_eq_mul, sub_mul, one_mul]
  rw [heq]
  exact HasDerivAt.fun_sum fun i _ => (hp i).const_mul (w i)

open MathlibExt.Analysis.ODE.ExponentialGrowth in
/-- For a finite real column trajectory satisfying $p'=Mp-p$ at every nonnegative time
and a left eigenvector $w$ of $M$ for $μ$, the weighted mass at $t≥0$ is its initial
value times $\exp((μ-1)t)$. -/
theorem weightedMass_eq_exp (hleft : w ᵥ* M = μ • w) {p : ℝ → S → ℝ}
    (hp : ∀ s, 0 ≤ s → ∀ i, HasDerivAt (fun u => p u i) ((M *ᵥ p s) i - p s i) s)
    {t : ℝ} (ht : 0 ≤ t) : w ⬝ᵥ p t = (w ⬝ᵥ p 0) * Real.exp ((μ - 1) * t) := by
  have hf (s : ℝ) (hs : 0 ≤ s) := hasDerivAt_weightedMass hleft (hp s hs)
  have hg := expGrowthPath_hasDerivAt (w ⬝ᵥ p 0) (μ - 1)
  exact ODE_solution_unique (f := fun s => w ⬝ᵥ p s) (g := expGrowthPath (w ⬝ᵥ p 0) (μ - 1))
    (v := fun _ y => (μ - 1) * y) (a := 0) (b := t) (fun _ => lipschitzWith_smul (μ - 1))
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt)
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).hasDerivWithinAt) (expGrowthPath_zero _ _).symm ⟨ht, le_rfl⟩

/-- For nonnegative weights and a finite column nonnegative at $t/μ$ with positive
weighted mass there, the rescaled law at $t$ is nonnegative and has total mass one.
The scale $μ$ is real, with $t/0=0$. -/
theorem rescaledLaw_probability (hw : ∀ i, 0 ≤ w i) {p : ℝ → S → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p (t / μ) i) (hmass : 0 < w ⬝ᵥ p (t / μ)) :
    (∀ i, 0 ≤ rescaledLaw μ w p t i) ∧ ∑ i, rescaledLaw μ w p t i = 1 := by
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hmass.le) (mul_nonneg (hw i) (hp i)), ?_⟩
  simp only [rescaledLaw, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hmass.ne'

/-- Let $w$ be a positive left eigenvector of a finite real matrix $M$ for $μ>0$.
If the transient column $p$ satisfies $p'=Mp-p$ at $t/μ$ and its weighted mass there is
nonzero, the rescaled law $q$ satisfies the row forward equation $q'=qK-q$ at $t$,
where $K$ is the Q-process kernel. -/
theorem hasDerivAt_rescaledLaw (hμ : 0 < μ) (hw : ∀ i, 0 < w i) (hleft : w ᵥ* M = μ • w)
    {p : ℝ → S → ℝ} {t : ℝ} (hmass : w ⬝ᵥ p (t / μ) ≠ 0)
    (hp : ∀ i, HasDerivAt (fun u => p u i) ((M *ᵥ p (t / μ)) i - p (t / μ) i) (t / μ))
    (i : S) :
    HasDerivAt (fun u => rescaledLaw μ w p u i)
      ((rescaledLaw μ w p t ᵥ* kernel M μ w) i - rescaledLaw μ w p t i) t := by
  have hd := (((hp i).const_mul (w i)).fun_div (hasDerivAt_weightedMass hleft hp) hmass).comp t
    ((hasDerivAt_id' t).div_const μ)
  unfold rescaledLaw
  rw [smul_vecMul, vecMul_kernel M μ (fun j => (hw j).ne')]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← div_eq_inv_mul]
  convert hd using 1
  · rfl
  · field_simp
    ring

end ProbabilityTheory.QProcess
