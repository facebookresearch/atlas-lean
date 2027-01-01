/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Order

/-!
# The path Laplacian and the discrete Poincaré inequality

After a unitary change of basis that removes the gates, the propagation term of the
Feynman-Kitaev Hamiltonian of a $T$-step circuit acts on the legal clock subspace as
$L \otimes I$, where $L = \sum_{t < T} \tfrac{1}{2}(e_{t+1} - e_t)(e_{t+1} - e_t)^*$ is half the
Laplacian of the path on $\{0, \dots, T\}$. This file proves the spectral facts about $L$ that
Kitaev's QMA-hardness proof uses.

* `path_poincare`: a mean-zero $x \in \mathbb{C}^{T+1}$ satisfies
  $\sum_t |x_t|^2 \le T(T+1)\sum_{t<T} |x_{t+1} - x_t|^2$; `path_poincare_sq` states it with
  $(T+1)^2$.
* `pathLaplacian_posSemidef`, `pathLaplacian_mulVec_eq_zero_iff`, `pathLaplacian_gap` and
  `pathLaplacian_gap_of_orthogonal`: $L$ is positive semidefinite, its kernel is the constant
  vectors, and $\langle x, L x\rangle \ge \|x\|^2 / (2(T+1)^2)$ off the kernel.
* `blockPathLaplacian_posSemidef`, `blockPathLaplacian_mulVec_eq_zero_iff` and
  `blockPathLaplacian_gap_of_orthogonal`: the same for $L \otimes I_\kappa$, whose kernel is the
  vectors $x(t, k) = \varphi(k)$.

The gap statements off the kernel have the form of the gap hypotheses of Kitaev's geometric
lemma.

## References

* A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Chapter 14.
* D. Aharonov and T. Naveh, *Quantum NP: a survey*, arXiv:quant-ph/0210077.
-/

@[expose] public section

open Matrix

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-- **Squared norm as a sum.** For $x \in \mathbb{C}^\iota$, the real part of
$\bar{x} \cdot x$ is $\sum_i |x_i|^2$. -/
lemma re_star_dotProduct_self_eq_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, Complex.conj_mul']
  norm_cast

section Poincare

variable {T : ℕ}

-- Every value differs from the first by at most the total variation.
private lemma norm_sub_zero_le (x : Fin (T + 1) → ℂ) (s : Fin (T + 1)) :
    ‖x s - x 0‖ ≤ ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ := by
  set f : ℕ → ℂ := fun n => if h : n < T + 1 then x ⟨n, h⟩ else 0 with hf
  have hfs : ∀ s : Fin (T + 1), f s = x s := fun s => by simp [hf, Fin.is_le]
  have hfe : ∀ e : Fin T, f (e + 1) - f e = x e.succ - x e.castSucc := fun e => by
    have h1 : (e : ℕ) + 1 < T + 1 := by omega
    have h2 : (e : ℕ) < T + 1 := by omega
    simp only [hf, h1, h2, ↓reduceDIte]
    rfl
  have h0 : f 0 = x 0 := by simp [hf]
  calc ‖x s - x 0‖ = ‖∑ i ∈ Finset.range s, (f (i + 1) - f i)‖ := by
        rw [Finset.sum_range_sub, hfs, h0]
    _ ≤ ∑ i ∈ Finset.range s, ‖f (i + 1) - f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range T, ‖f (i + 1) - f i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.lt_succ_iff.mp s.isLt))
          (fun _ _ _ => norm_nonneg _)
    _ = ∑ e : Fin T, ‖f (e + 1) - f e‖ :=
        (Fin.sum_univ_eq_sum_range (fun i => ‖f (i + 1) - f i‖) T).symm
    _ = ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ := by
        simp_rw [hfe]

-- A mean-zero vector is closer to the origin than to any constant.
private lemma sum_sq_le_sum_sq_sub {ι : Type*} [Fintype ι] (x : ι → ℂ) (hx : ∑ i, x i = 0)
    (z : ℂ) : ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, ‖x i - z‖ ^ 2 := by
  simp_rw [Complex.sq_norm, Complex.normSq_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.sum_mul, hx, zero_mul, Complex.zero_re, mul_zero, sub_zero]
  have := Complex.normSq_nonneg z
  have : 0 ≤ ∑ _i : ι, Complex.normSq z := Finset.sum_nonneg (fun _ _ => this)
  linarith

/-- **Discrete Poincaré inequality on a path.** If $x_0, \dots, x_T \in \mathbb{C}$ sum to
zero, then $\sum_t |x_t|^2 \le T(T+1) \sum_{t < T} |x_{t+1} - x_t|^2$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*
(Chapter 14). -/
theorem path_poincare (x : Fin (T + 1) → ℂ) (hx : ∑ t, x t = 0) :
    ∑ t, ‖x t‖ ^ 2 ≤ T * (T + 1) * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 := by
  set D := ∑ t : Fin T, ‖x t.succ - x t.castSucc‖
  have hD : D ^ 2 ≤ T * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T)))
      (f := fun t => ‖x t.succ - x t.castSucc‖)
    simpa using this
  calc ∑ t, ‖x t‖ ^ 2 ≤ ∑ t, ‖x t - x 0‖ ^ 2 := sum_sq_le_sum_sq_sub x hx (x 0)
    _ ≤ ∑ _t : Fin (T + 1), D ^ 2 := Finset.sum_le_sum fun s _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_zero_le x s) 2
    _ = (T + 1) * D ^ 2 := by simp
    _ ≤ (T + 1) * (T * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Discrete Poincaré inequality on a path, constant $(T+1)^2$.** If
$x_0, \dots, x_T \in \mathbb{C}$ sum to zero, then
$\sum_t |x_t|^2 \le (T+1)^2 \sum_{t < T} |x_{t+1} - x_t|^2$. -/
theorem path_poincare_sq (x : Fin (T + 1) → ℂ) (hx : ∑ t, x t = 0) :
    ∑ t, ‖x t‖ ^ 2 ≤ (T + 1) ^ 2 * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 := by
  refine (path_poincare x hx).trans ?_
  have : 0 ≤ ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 := by positivity
  have hT : (T : ℝ) * (T + 1) ≤ (T + 1) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hT this

end Poincare

section Laplacian

variable {T : ℕ}

/-- **Path edge vector.** The vector $e_{t+1} - e_t$ of the edge from $t$ to $t + 1$ of the
path on $\{0, \dots, T\}$. -/
def pathEdge (t : Fin T) : Fin (T + 1) → ℂ :=
  Pi.single t.succ 1 - Pi.single t.castSucc 1

/-- **Path Laplacian.** The matrix
$L = \sum_{t < T} \tfrac{1}{2}(e_{t+1} - e_t)(e_{t+1} - e_t)^*$ on $\mathbb{C}^{T+1}$, the
propagation term of the Feynman-Kitaev Hamiltonian after the change of basis that removes the
gates. -/
noncomputable def pathLaplacian (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℂ :=
  ∑ t : Fin T, (1 / 2 : ℂ) • vecMulVec (pathEdge t) (star (pathEdge t))

/-- **Edge coordinates.** $\langle e_{t+1} - e_t, x\rangle = x_{t+1} - x_t$. -/
lemma star_pathEdge_dotProduct (t : Fin T) (x : Fin (T + 1) → ℂ) :
    star (pathEdge t) ⬝ᵥ x = x t.succ - x t.castSucc := by
  simp [pathEdge, sub_dotProduct]

/-- **Action of the path Laplacian.**
$L x = \sum_{t < T} \tfrac{1}{2}(x_{t+1} - x_t)(e_{t+1} - e_t)$. -/
lemma pathLaplacian_mulVec (x : Fin (T + 1) → ℂ) :
    pathLaplacian T *ᵥ x = ∑ t : Fin T, ((1 / 2 : ℂ) * (x t.succ - x t.castSucc)) • pathEdge t := by
  rw [pathLaplacian, sum_mulVec]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, star_pathEdge_dotProduct, op_smul_eq_smul, smul_smul]

/-- **Quadratic form of the path Laplacian.**
$\langle x, L x\rangle = \tfrac{1}{2}\sum_{t < T} |x_{t+1} - x_t|^2$. -/
lemma pathLaplacian_form (x : Fin (T + 1) → ℂ) :
    star x ⬝ᵥ (pathLaplacian T *ᵥ x) =
      ((1 / 2 * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 : ℝ) : ℂ) := by
  rw [pathLaplacian_mulVec, dotProduct_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  have : star x ⬝ᵥ pathEdge t = star (star (pathEdge t) ⬝ᵥ x) := by
    simp [dotProduct, star_sum, mul_comm]
  rw [this, star_pathEdge_dotProduct, RCLike.star_def, mul_assoc, Complex.mul_conj']

/-- **Real quadratic form of the path Laplacian.**
$\operatorname{Re}\langle x, L x\rangle = \tfrac{1}{2}\sum_{t < T} |x_{t+1} - x_t|^2$. -/
lemma pathLaplacian_form_re (x : Fin (T + 1) → ℂ) :
    (star x ⬝ᵥ (pathLaplacian T *ᵥ x)).re =
      1 / 2 * ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 := by
  rw [pathLaplacian_form, Complex.ofReal_re]

open scoped ComplexOrder in
/-- **The path Laplacian is positive semidefinite.** -/
theorem pathLaplacian_posSemidef (T : ℕ) : (pathLaplacian T).PosSemidef :=
  posSemidef_sum _ fun t _ =>
    (posSemidef_vecMulVec_self_star _).smul (by norm_num [Complex.nonneg_iff])

/-- **Kernel of the path Laplacian.** $L x = 0$ exactly when $x$ is constant. -/
theorem pathLaplacian_mulVec_eq_zero_iff (x : Fin (T + 1) → ℂ) :
    pathLaplacian T *ᵥ x = 0 ↔ ∀ t, x t = x 0 := by
  constructor
  · intro h
    have hf := pathLaplacian_form_re x
    rw [h, dotProduct_zero, Complex.zero_re] at hf
    have hsum : ∑ t : Fin T, ‖x t.succ - x t.castSucc‖ ^ 2 = 0 := by linarith
    have he : ∀ t : Fin T, x t.succ = x t.castSucc := fun t => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsum t
        (Finset.mem_univ _)
      simpa [sub_eq_zero] using this
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih => rw [he t, ih]
  · intro h
    rw [pathLaplacian_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [h t.succ, h t.castSucc, sub_self, mul_zero, zero_smul]

/-- **Spectral gap of the path Laplacian.** If $\sum_t x_t = 0$, then
$\langle x, L x\rangle \ge \|x\|^2 / (2(T+1)^2)$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*
(Chapter 14). -/
theorem pathLaplacian_gap (x : Fin (T + 1) → ℂ) (hx : ∑ t, x t = 0) :
    1 / (2 * (T + 1) ^ 2) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (pathLaplacian T *ᵥ x)).re := by
  rw [pathLaplacian_form_re, re_star_dotProduct_self_eq_sum_sq]
  have h := path_poincare_sq x hx
  have hT : (0 : ℝ) < (T + 1) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Spectral gap of the path Laplacian off its kernel.** If $x$ is orthogonal to every
vector in the kernel of $L$, then $\langle x, L x\rangle \ge \|x\|^2 / (2(T+1)^2)$. -/
theorem pathLaplacian_gap_of_orthogonal (x : Fin (T + 1) → ℂ)
    (hx : ∀ y, pathLaplacian T *ᵥ y = 0 → star y ⬝ᵥ x = 0) :
    1 / (2 * (T + 1) ^ 2) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (pathLaplacian T *ᵥ x)).re := by
  refine pathLaplacian_gap x ?_
  have := hx (fun _ => 1) ((pathLaplacian_mulVec_eq_zero_iff _).mpr fun _ => rfl)
  simpa [dotProduct] using this

end Laplacian

section Block

variable {κ : Type*} [Fintype κ]

/-- **Action of $M \otimes I$.** $((M \otimes I) x)(i, k) = (M x_{\cdot k})(i)$, where
$x_{\cdot k}$ is the column $j \mapsto x(j, k)$. -/
lemma kroneckerMap_one_mulVec_apply [DecidableEq κ] {n : Type*} [Fintype n] (M : Matrix n n ℂ)
    (x : n × κ → ℂ) (p : n × κ) :
    (kroneckerMap (· * ·) M (1 : Matrix κ κ ℂ) *ᵥ x) p = (M *ᵥ fun j => x (j, p.2)) p.1 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single p.2]
  · rw [kroneckerMap_apply, one_apply_eq, mul_one]
  · intro k _ hk
    rw [kroneckerMap_apply, one_apply_ne (Ne.symm hk), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Quadratic form of $M \otimes I$.**
$\langle x, (M \otimes I) x\rangle = \sum_k \langle x_{\cdot k}, M x_{\cdot k}\rangle$. -/
lemma star_dotProduct_kroneckerMap_one_mulVec [DecidableEq κ] {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : n × κ → ℂ) :
    star x ⬝ᵥ (kroneckerMap (· * ·) M (1 : Matrix κ κ ℂ) *ᵥ x) =
      ∑ k, star (fun j => x (j, k)) ⬝ᵥ (M *ᵥ fun j => x (j, k)) := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_one_mulVec_apply]
  rfl

/-- **Squared norm by columns.** $\|x\|^2 = \sum_k \|x_{\cdot k}\|^2$ for $x$ indexed by a
product. -/
lemma re_star_dotProduct_self_prod_eq_sum {n : Type*} [Fintype n] (x : n × κ → ℂ) :
    (star x ⬝ᵥ x).re = ∑ k, (star (fun j => x (j, k)) ⬝ᵥ fun j => x (j, k)).re := by
  simp_rw [re_star_dotProduct_self_eq_sum_sq]
  rw [Fintype.sum_prod_type_right]

/-- **Block path Laplacian.** The matrix $L \otimes I_\kappa$ on $\mathbb{C}^{(T+1) \times \kappa}$:
the propagation term of the Feynman-Kitaev Hamiltonian on the legal clock subspace, after the
change of basis that removes the gates. -/
noncomputable def blockPathLaplacian (T : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Matrix (Fin (T + 1) × κ) (Fin (T + 1) × κ) ℂ :=
  kroneckerMap (· * ·) (pathLaplacian T) (1 : Matrix κ κ ℂ)

open scoped ComplexOrder in
/-- **The block path Laplacian is positive semidefinite.** -/
theorem blockPathLaplacian_posSemidef [DecidableEq κ] (T : ℕ) :
    (blockPathLaplacian T κ).PosSemidef :=
  (pathLaplacian_posSemidef T).kronecker PosSemidef.one

/-- **Kernel of the block path Laplacian.** $(L \otimes I) x = 0$ exactly when
$x(t, k) = \varphi(k)$ for some $\varphi$ independent of $t$. -/
theorem blockPathLaplacian_mulVec_eq_zero_iff [DecidableEq κ] {T : ℕ} (x : Fin (T + 1) × κ → ℂ) :
    blockPathLaplacian T κ *ᵥ x = 0 ↔ ∃ φ : κ → ℂ, ∀ t k, x (t, k) = φ k := by
  constructor
  · intro h
    refine ⟨fun k => x (0, k), fun t k => ?_⟩
    have hk : pathLaplacian T *ᵥ (fun j => x (j, k)) = 0 := by
      funext i
      have := congrFun h (i, k)
      rwa [blockPathLaplacian, kroneckerMap_one_mulVec_apply] at this
    exact (pathLaplacian_mulVec_eq_zero_iff _).mp hk t
  · rintro ⟨φ, hφ⟩
    funext p
    rw [blockPathLaplacian, kroneckerMap_one_mulVec_apply]
    have : pathLaplacian T *ᵥ (fun j => x (j, p.2)) = 0 :=
      (pathLaplacian_mulVec_eq_zero_iff _).mpr fun t => by simp [hφ]
    rw [this]
    rfl

/-- **Spectral gap of the block path Laplacian off its kernel.** If $x$ is orthogonal to every
vector in the kernel of $L \otimes I$, then
$\langle x, (L \otimes I) x\rangle \ge \|x\|^2 / (2(T+1)^2)$. -/
theorem blockPathLaplacian_gap_of_orthogonal [DecidableEq κ] {T : ℕ} (x : Fin (T + 1) × κ → ℂ)
    (hx : ∀ y, blockPathLaplacian T κ *ᵥ y = 0 → star y ⬝ᵥ x = 0) :
    1 / (2 * (T + 1) ^ 2) * (star x ⬝ᵥ x).re ≤
      (star x ⬝ᵥ (blockPathLaplacian T κ *ᵥ x)).re := by
  rw [blockPathLaplacian, star_dotProduct_kroneckerMap_one_mulVec,
    re_star_dotProduct_self_prod_eq_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => pathLaplacian_gap _ ?_
  have := hx (fun p => if p.2 = k then 1 else 0)
    ((blockPathLaplacian_mulVec_eq_zero_iff _).mpr ⟨fun k' => if k' = k then 1 else 0,
      fun _ _ => rfl⟩)
  simpa [dotProduct, Fintype.sum_prod_type] using this

end Block

end Cslib.Complexity.Classes.QMA
