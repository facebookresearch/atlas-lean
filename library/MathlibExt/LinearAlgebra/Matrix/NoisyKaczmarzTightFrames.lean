/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact noisy Kaczmarz error and tight frames

A row operation deletes the component of the error parallel to its row, then adds a new parallel
component determined by the fixed noise. Averaging this identity leaves a Rayleigh quotient;
its independence of the direction is precisely tightness.
-/

namespace Matrix

open Finset Filter
open scoped Topology

variable {m n : ℕ}

/-- **Expected squared error of noisy row projections.** Write $b=Ax_*+w$, fix the noise vector
$w$, and start from error $e=x_0-x_*$. At each step independently sample a row $a_i$ with
probability $\|a_i\|^2/\sum_j\|a_j\|^2$, and replace the error by
$e+(w_i-a_i^Te)a_i/\|a_i\|^2$. The finite weighted sum over $k$ such steps is the expected
squared Euclidean error. The stated probabilistic interpretation assumes positive total row
energy. If every row is zero, in particular if $m=0$, the weights vanish by the convention
$x/0=0$ and the value is $0$ for every $k\ge1$.

Source: A. Zouzias and N. M. Freris, *Randomized Extended Kaczmarz for Solving Least Squares*,
SIAM J. Matrix Anal. Appl. 34 (2013), no. 2, 773–793, [DOI](https://doi.org/10.1137/120889897),
read in [arXiv:1205.5770v3](https://arxiv.org/pdf/1205.5770v3#page=7), Algorithm 2 and
Theorem 7, pp. 6–7, for the ordinary noisy row iteration. The finite expectation is defined here. -/
@[expose] public noncomputable def noisyKaczmarzError (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin m → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, e => e ⬝ᵥ e
  | k + 1, e => ∑ i, (A i ⬝ᵥ A i / ∑ j, A j ⬝ᵥ A j) * noisyKaczmarzError A w k
      (e + ((w i - A i ⬝ᵥ e) / (A i ⬝ᵥ A i)) • A i)

namespace NoisyKaczmarz

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
private noncomputable abbrev energy (A : Mat m n) := ∑ i, A i ⬝ᵥ A i
private noncomputable abbrev prob (A : Mat m n) (i : Fin m) := (A i ⬝ᵥ A i) / energy A
private noncomputable abbrev step (A : Mat m n) (w : Fin m → ℝ) (e : Fin n → ℝ) (i : Fin m) :=
  e + ((w i - A i ⬝ᵥ e) / (A i ⬝ᵥ A i)) • A i

private lemma row_pos {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  exact lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg (a j))
    (Ne.symm <| dotProduct_self_eq_zero.not.mpr ha)

private lemma energy_pos [NeZero m] (A : Mat m n) (ha : ∀ i, A i ≠ 0) : 0 < energy A :=
  Finset.sum_pos (fun i _ => row_pos (ha i)) univ_nonempty

private lemma weights [NeZero m] (A : Mat m n) (ha : ∀ i, A i ≠ 0) : ∑ i, prob A i = 1 := by
  simp only [prob, ← Finset.sum_div]; exact div_self (energy_pos A ha).ne'

private lemma weighted_row (a e : Fin n → ℝ) (w : ℝ) (ha : a ≠ 0) :
    let v := e + ((w - a ⬝ᵥ e) / (a ⬝ᵥ a)) • a
    (a ⬝ᵥ a) * (v ⬝ᵥ v) = (a ⬝ᵥ a) * (e ⬝ᵥ e) - (a ⬝ᵥ e) ^ 2 + w ^ 2 := by
  dsimp only
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm e a]
  field_simp [(row_pos ha).ne']; ring

private lemma gram_form (A : Mat m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma one_step [NeZero m] (A : Mat m n) (ha : ∀ i, A i ≠ 0) (w : Fin m → ℝ)
    (e : Fin n → ℝ) : energy A * noisyKaczmarzError A w 1 e =
      energy A * (e ⬝ᵥ e) - e ⬝ᵥ ((Aᵀ * A) *ᵥ e) + w ⬝ᵥ w := by
  change energy A * (∑ i, prob A i * (step A w e i ⬝ᵥ step A w e i)) = _
  rw [Finset.mul_sum, gram_form]
  calc
    _ = ∑ i, ((A i ⬝ᵥ A i) * (e ⬝ᵥ e) - (A i ⬝ᵥ e) ^ 2 + (w i) ^ 2) := by
      apply sum_congr rfl; intro i _
      rw [← mul_assoc, show energy A * prob A i = A i ⬝ᵥ A i by
        unfold prob; field_simp [(energy_pos A ha).ne']]
      exact weighted_row (A i) e (w i) (ha i)
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, energy, dotProduct, mulVec, sq]

private lemma polar (A : Mat m n) (c : ℝ)
    (h : ∀ e : Fin n → ℝ, (A *ᵥ e) ⬝ᵥ (A *ᵥ e) = c * (e ⬝ᵥ e)) : Aᵀ * A = c • 1 := by
  have cross (x y : Fin n → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = c * (x ⬝ᵥ y) := by
    have hs := h (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_comm y x,
      dotProduct_comm (A *ᵥ y) (A *ᵥ x)] at hs
    linarith [h x, h y]
  ext i j
  have hc := cross (Pi.single i 1) (Pi.single j 1)
  rw [← gram_form] at hc
  simpa [single_dotProduct, mulVec_single_one, Pi.single_apply, eq_comm, Matrix.one_apply] using hc

private lemma trace_gram (A : Mat m n) : (Aᵀ * A).trace = energy A := by
  change (∑ j, ∑ i, A i j * A i j) = ∑ i, ∑ j, A i j * A i j
  exact sum_comm

private lemma tight_form {A : Mat m n} {c : ℝ} (h : Aᵀ * A = c • 1) (e : Fin n → ℝ) :
    e ⬝ᵥ ((Aᵀ * A) *ᵥ e) = c * (e ⬝ᵥ e) := by rw [h]; simp [smul_mulVec, dotProduct_smul]

private lemma tight_energy {A : Mat m n} {c : ℝ} (h : Aᵀ * A = c • 1) : energy A = c * n := by
  rw [← trace_gram, h, trace_smul, trace_one]; simp

private lemma propagate [NeZero m] (A : Mat m n) (ha : ∀ i, A i ≠ 0) (w : Fin m → ℝ)
    (ρ β : ℝ) (one : ∀ e, noisyKaczmarzError A w 1 e = ρ * (e ⬝ᵥ e) + β) :
    ∀ k e, noisyKaczmarzError A w (k + 1) e = ρ * noisyKaczmarzError A w k e + β := by
  intro k; induction k with
  | zero => exact one
  | succ k ih =>
    intro e
    change ∑ i, prob A i * noisyKaczmarzError A w (k + 1) (step A w e i) =
      ρ * (∑ i, prob A i * noisyKaczmarzError A w k (step A w e i)) + β
    simp_rw [ih, mul_add, ← mul_assoc, mul_comm (prob A _) ρ, mul_assoc]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, weights A ha, one_mul]

end NoisyKaczmarz

open NoisyKaczmarz

/-- **One-step noisy Kaczmarz energy identity.** Let $A$ have $m\ge1$ nonzero real rows, let
$F=\sum_i\|a_i\|^2$, and fix $b=Ax_*+w$. Starting at error $e=x_0-x_*$, the exact expected
squared error after one squared-norm-weighted row draw, multiplied by $F$, is
$F\|e\|^2-e^TA^TAe+\|w\|^2$.

Source: A. Zouzias and N. M. Freris, *Randomized Extended Kaczmarz for Solving Least Squares*,
SIAM J. Matrix Anal. Appl. 34 (2013), no. 2, 773–793, [DOI](https://doi.org/10.1137/120889897),
read in [arXiv:1205.5770v3](https://arxiv.org/pdf/1205.5770v3#page=7), Theorem 7 (5), p. 7
and its proof (14)–(16), p. 18. They bound the squared error using the orthogonal noise
contribution. The exact quadratic-form identity for arbitrary starting errors is derived here. -/
public theorem noisyKaczmarzError_one [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ i, A i ≠ 0) (w : Fin m → ℝ) (e : Fin n → ℝ) :
    (∑ i, A i ⬝ᵥ A i) * noisyKaczmarzError A w 1 e =
      (∑ i, A i ⬝ᵥ A i) * (e ⬝ᵥ e) - e ⬝ᵥ ((Aᵀ * A) *ᵥ e) + w ⬝ᵥ w := one_step A ha w e

/-- **Tight frames are exactly the noisy row iterations with a scalar error recurrence.**
Fix a real $m$ by $n$ matrix $A$ with nonzero rows, $m,n>0$, and a noise vector $w$.
For each deterministic starting error $e$ write $M_k(e)$ for the expected squared error of
the noisy Kaczmarz iteration with independent squared-row-norm sampling. For given real
constants $\rho,\beta$, the identity $M_{k+1}(e)=\rho M_k(e)+\beta$ holds for **all**
$e$ and $k\ge0$ if and only if $A^TA=cI$ for some $c>0$, $\rho=1-1/n$, and
$\beta=\|w\|^2/(cn)$. No orthogonality condition is imposed on $w$. -/
public theorem noisyKaczmarzError_affine_iff [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (ha : ∀ i, A i ≠ 0) (w : Fin m → ℝ) (ρ β : ℝ) :
    (∀ k e, noisyKaczmarzError A w (k + 1) e = ρ * noisyKaczmarzError A w k e + β) ↔
      ∃ c : ℝ, 0 < c ∧ Aᵀ * A = c • 1 ∧ ρ = 1 - 1 / (n : ℝ) ∧ β = (w ⬝ᵥ w) / (c * n) := by
  have hF := energy_pos A ha
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  constructor
  · intro h
    have he (e) := one_step A ha w e
    have hβ : energy A * β = w ⬝ᵥ w := by
      have h0 := he 0; rw [h 0 0] at h0; simpa [noisyKaczmarzError] using h0
    let c := energy A * (1 - ρ)
    have ht : Aᵀ * A = c • 1 := by
      apply polar; intro e; have hz := he e; rw [h 0 e, gram_form] at hz
      change energy A * (ρ * (e ⬝ᵥ e) + β) = _ at hz; dsimp [c]; linarith only [hz, hβ]
    have hcn := tight_energy ht
    have hc : 0 < c := pos_of_mul_pos_left (hcn ▸ hF) hn.le
    refine ⟨c, hc, ht, ?_, (eq_div_iff (mul_pos hc hn).ne').mpr ?_⟩
    · have hh : (1 - ρ) * n = 1 := by
        apply mul_left_cancel₀ hF.ne' (a := energy A); dsimp [c] at hcn; linarith only [hcn]
      field_simp; linarith only [hh]
    · rw [← hcn, mul_comm]; exact hβ
  · rintro ⟨c, hc, ht, rfl, rfl⟩
    apply propagate A ha w; intro e; have hs := one_step A ha w e
    rw [tight_energy ht, tight_form ht] at hs
    field_simp [hc.ne', hn.ne']; linarith only [hs]

/-- **Exact noisy Kaczmarz transient and limiting error.** Suppose $A^TA=cI$, $c>0$, for a
real matrix with $n\ge1$ columns and nonzero rows. Fix $b=Ax_*+w$, start at any error $e$,
and select rows independently with probabilities proportional to their squared norms. With
$\rho=1-1/n$, the expected squared error after $k$ steps is
$\rho^k\|e\|^2+(1-\rho^k)\|w\|^2/c$. It converges to $\|w\|^2/c$, including when $n=1$. -/
public theorem noisyKaczmarzError_tight [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (ha : ∀ i, A i ≠ 0) {c : ℝ} (hc : 0 < c)
    (ht : Aᵀ * A = c • 1) (w : Fin m → ℝ) (e : Fin n → ℝ) :
    let ρ := 1 - 1 / (n : ℝ)
    let L := (w ⬝ᵥ w) / c
    (∀ k, noisyKaczmarzError A w k e = ρ ^ k * (e ⬝ᵥ e) + (1 - ρ ^ k) * L) ∧
      Tendsto (fun k => noisyKaczmarzError A w k e) atTop (𝓝 L) := by
  intro ρ L
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr : 0 ≤ ρ := by dsimp [ρ]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn)
  have hl : ρ < 1 := by dsimp [ρ]; linarith [one_div_pos.mpr (show 0 < (n : ℝ) by linarith)]
  have hh := (noisyKaczmarzError_affine_iff A ha w ρ ((w ⬝ᵥ w) / (c * n))).mpr ⟨c, hc, ht, rfl, rfl⟩
  have hb : (w ⬝ᵥ w) / (c * n) = (1 - ρ) * L := by dsimp [ρ, L]; ring
  have formula (k : ℕ) : noisyKaczmarzError A w k e = ρ ^ k * (e ⬝ᵥ e) + (1 - ρ ^ k) * L := by
    induction k with
    | zero => simp [noisyKaczmarzError]
    | succ k ih => rw [hh, ih, hb, pow_succ]; ring
  refine ⟨formula, ?_⟩
  simp_rw [formula]; have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr hl
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using (h0.mul_const (e ⬝ᵥ e)).add ((h1.sub h0).mul_const L)

end Matrix
