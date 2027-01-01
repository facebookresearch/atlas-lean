/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.Spectral
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The directed triangle inequality for resistance on balanced digraphs

Balance makes the all-ones vector a left and right null vector of the outdegree Laplacian.
Strong connectivity and a maximum principle identify its Moore–Penrose inverse. A column
difference of this inverse is a potential with one source and one sink; a maximum occurs at
the source, giving the directed triangle inequality.
-/

open Matrix Finset

namespace Digraph.BalancedResistance

private noncomputable def laplacianOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := diagonal (fun i ↦ ∑ j, A i j) - A

variable {ι : Type*} [Fintype ι]
private noncomputable def proj (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹
variable [DecidableEq ι]
private theorem lap_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (laplacianOf A *ᵥ x) i = ∑ j, A i j * (x i - x j) := by
  rw [laplacianOf, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

private theorem at_max {A : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) {i : ι}
    (hm : ∀ t, x t ≤ x i) : 0 ≤ (laplacianOf A *ᵥ x) i := by
  rw [lap_apply]; exact sum_nonneg fun t _ ↦ mul_nonneg (hn _ _) (sub_nonneg.mpr (hm t))

private theorem one_pole {A : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (x : ι → ℝ) (j : ι) (hx : ∀ i, i ≠ j → (laplacianOf A *ᵥ x) i < 0) :
    ∀ i, i ≠ j → x i < x j := by
  let : Nonempty ι := ⟨j⟩
  obtain ⟨t, _, ht⟩ := univ.exists_max_image x univ_nonempty
  have hm (i : ι) : x i ≤ x t := ht i (mem_univ _)
  have he : t = j := by by_contra h; exact (not_lt_of_ge (at_max hn x hm)) (hx t h)
  subst t
  intro i hij
  apply lt_of_le_of_ne (hm i)
  intro e
  exact (not_lt_of_ge (at_max hn x (fun t ↦ (hm t).trans_eq e.symm))) (hx i hij)

private theorem max_principle {A : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < A a b) i j)
    (x : ι → ℝ) (j : ι) (hx : ∀ i, i ≠ j → (laplacianOf A *ᵥ x) i ≤ 0) : ∀ i, x i ≤ x j := by
  let : Nonempty ι := ⟨j⟩
  obtain ⟨t, _, ht⟩ := univ.exists_max_image x univ_nonempty
  have hm (a : ι) : x a ≤ x t := ht a (mem_univ _)
  suffices h : x t ≤ x j from fun i ↦ (hm i).trans h
  by_contra! h
  have step {a b : ι} (ha : x a = x t) (hab : 0 < A a b) : x b = x t := by
    have haj : a ≠ j := by rintro rfl; linarith
    have hsum := hx a haj
    rw [lap_apply] at hsum
    have hsummand (k : ι) : 0 ≤ A a k * (x a - x k) :=
      mul_nonneg (hn _ _) (sub_nonneg.mpr ((hm k).trans_eq ha.symm))
    have hle := Finset.single_le_sum (fun k (_ : k ∈ univ) ↦ hsummand k) (mem_univ b)
    have hz := le_antisymm (hle.trans hsum) (hsummand b)
    have he := (mul_eq_zero.mp hz).resolve_left hab.ne'
    exact (sub_eq_zero.mp he).symm.trans ha
  have reach {a : ι} (p : Relation.ReflTransGen (fun a b ↦ 0 < A a b) t a) : x a = x t := by
    induction p with
    | refl => rfl
    | tail _ e ih => exact step ih e
  exact h.ne (reach (hc t j))

omit [DecidableEq ι] in
private theorem proj_apply (x : ι → ℝ) (i : ι) :
    (proj ι *ᵥ x) i = (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j := by
  simp [proj, Matrix.mulVec, dotProduct, Finset.mul_sum]

private theorem lap_transpose (A : Matrix ι ι ℝ) (hb : ∀ i, ∑ j, A i j = ∑ j, A j i) :
    laplacianOf Aᵀ = (laplacianOf A)ᵀ := by
  ext i j
  by_cases he : i = j
  · subst j; simp [laplacianOf, hb]
  · simp [laplacianOf, he, Ne.symm he]

private theorem lap_proj (A : Matrix ι ι ℝ) : laplacianOf A * proj ι = 0 := by
  ext i j
  change (laplacianOf A *ᵥ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)) i = 0
  simp [lap_apply]

omit [DecidableEq ι] in
private theorem proj_sq [Nonempty ι] : proj ι * proj ι = proj ι := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  simp [Matrix.mul_apply, proj, h]

private theorem mp_products [Nonempty ι] {A : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < A a b) i j)
    (hb : ∀ i, ∑ j, A i j = ∑ j, A j i) :
    let L := laplacianOf A
    let P := proj ι
    L.moorePenrose = (L + P)⁻¹ - P ∧ L * L.moorePenrose = 1 - P ∧ L.moorePenrose * L = 1 - P := by
  let L := laplacianOf A
  let P := proj ι
  let X := L + P
  change L.moorePenrose = X⁻¹ - P ∧ L * L.moorePenrose = 1 - P ∧ L.moorePenrose * L = 1 - P
  have hP : Pᵀ = P := rfl
  have hPP : P * P = P := proj_sq
  have hLP : L * P = 0 := lap_proj A
  have hPL : P * L = 0 := by
    have ht := congrArg Matrix.transpose (lap_proj Aᵀ)
    rw [lap_transpose A hb, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at ht
    exact ht
  have hPX : P * X = P := by
    change P * (L + P) = P
    rw [Matrix.mul_add, hPL, hPP, zero_add]
  have hXP : X * P = P := by
    change (L + P) * P = P
    rw [Matrix.add_mul, hLP, hPP, zero_add]
  have hu : IsUnit X := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective X.mulVecLin
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x h
    change X *ᵥ x = 0 at h
    have hpx : P *ᵥ x = 0 := by rw [← hPX, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    have hlx : L *ᵥ x = 0 := by simpa only [X, Matrix.add_mulVec, hpx, add_zero] using h
    have hconst (i j : ι) : x i = x j := by
      have hfix (t u : ι) := max_principle hn hc x t (fun b _ ↦ (congrFun hlx b).le) u
      exact le_antisymm (hfix j i) (hfix i j)
    funext i
    have hs := congrFun hpx i
    rw [show (P *ᵥ x) i = (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j from proj_apply x i,
      Finset.sum_congr rfl (fun j _ ↦ hconst j i)] at hs
    simpa [Fintype.card_ne_zero] using hs
  have hd := (Matrix.isUnit_iff_isUnit_det X).mp hu
  have hx := X.mul_nonsing_inv hd
  have hy := X.nonsing_inv_mul hd
  have hleft : X⁻¹ * P = P := by calc
    _ = X⁻¹ * (X * P) := by rw [hXP]
    _ = _ := by rw [← Matrix.mul_assoc, hy, Matrix.one_mul]
  have hright : P * X⁻¹ = P := by calc
    _ = (P * X) * X⁻¹ := by rw [hPX]
    _ = _ := by rw [Matrix.mul_assoc, hx, Matrix.mul_one]
  have hL : L = X - P := by simp [X]
  have hl : L * (X⁻¹ - P) = 1 - P := by
    rw [Matrix.mul_sub, hLP, sub_zero, hL, Matrix.sub_mul, hx, hright]
  have hr : (X⁻¹ - P) * L = 1 - P := by
    rw [Matrix.sub_mul, hPL, sub_zero, hL, Matrix.mul_sub, hy, hleft]
  have hQ : L.moorePenrose = X⁻¹ - P := by
    apply Eq.symm
    apply Matrix.IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hl, Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
    · rw [hr, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hright, hPP, sub_self, sub_zero]
    · rw [hl, transpose_sub, transpose_one, hP]
    · rw [hr, transpose_sub, transpose_one, hP]
  exact ⟨hQ, hQ ▸ hl, hQ ▸ hr⟩

private theorem col_lt [Nonempty ι] {A Q : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (hp : laplacianOf A * Q = 1 - proj ι) {i j : ι} (hij : i ≠ j) : Q i j < Q j j := by
  apply one_pole hn (fun u ↦ Q u j) j _ i hij
  intro u hu
  change (laplacianOf A * Q) u j < 0
  rw [hp, Matrix.sub_apply, Matrix.one_apply_ne hu]
  change 0 - (Fintype.card ι : ℝ)⁻¹ < 0
  exact sub_neg.mpr (by positivity)

private theorem triangle_diff {A Q : Matrix ι ι ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < A a b) i j)
    (hp : laplacianOf A * Q = 1 - proj ι) (i j k : ι) : Q i j - Q i k ≤ Q j j - Q j k := by
  apply max_principle hn hc ((fun s ↦ Q s j) - (fun s ↦ Q s k)) j _ i
  intro u hu
  rw [Matrix.mulVec_sub, Pi.sub_apply]
  change (laplacianOf A * Q) u j - (laplacianOf A * Q) u k ≤ 0
  rw [hp]
  by_cases huk : u = k
  · subst k; simp [proj, Matrix.one_apply_ne hu]
  · simp [proj, Matrix.one_apply_ne hu, Matrix.one_apply_ne huk]


/-- **Positivity and the directed triangle inequality for balanced digraph resistance.**

Let $G$ be a finite strongly connected digraph for which indegree equals outdegree at each
vertex. With rows of the adjacency matrix $A$ indexed by sources, let
$Q=(\operatorname{diag}(A\mathbf1)-A)^\dagger$ and $r_{ij}=Q_{ii}+Q_{jj}-2Q_{ij}$.
This directed resistance vanishes on the diagonal, is strictly positive off the diagonal, and
satisfies $r_{ik}\le r_{ij}+r_{jk}$. Neither symmetry nor strictness in the triangle inequality
is asserted.

Source: R. Balaji, R. B. Bapat and S. Goel, *Resistance matrices of balanced directed graphs*,
Linear and Multilinear Algebra 70 (2022), no. 5, 787–808,
[DOI](https://doi.org/10.1080/03081087.2020.1748850), read in
[arXiv:1906.01165v3](https://arxiv.org/pdf/1906.01165v3#page=11), Definition 1 and (3), p. 3,
Theorem 7, pp. 9–10, and Theorem 8, p. 11. The extension allowing loops is proved here. -/
public theorem resistance_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Digraph ι) [DecidableRel G.Adj] (hc : ∀ i j, Relation.ReflTransGen G.Adj i j)
    (hb : ∀ i, ∑ j, G.adjMatrix ℕ i j = ∑ j, G.adjMatrix ℕ j i) :
    let A := G.adjMatrix ℝ
    let Q := (diagonal (fun a ↦ ∑ b, A a b) - A).moorePenrose
    let r := fun i j ↦ Q i i + Q j j - 2 * Q i j
    (∀ i, r i i = 0) ∧ (∀ i j, i ≠ j → 0 < r i j) ∧ ∀ i j k, r i k ≤ r i j + r j k := by
  intro A Q r
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  | inr h =>
    have hbal (i : ι) : ∑ j, A i j = ∑ j, A j i := by
      simpa only [Nat.cast_sum, Digraph.natCast_adjMatrix_apply, A] using
        congrArg (Nat.cast : ℕ → ℝ) (hb i)
    have hn (i j : ι) : 0 ≤ A i j := by by_cases e : G.Adj i j <;> simp [A, e]
    have hr (i j : ι) : Relation.ReflTransGen (fun a b ↦ 0 < A a b) i j :=
      Relation.ReflTransGen.mono (fun a b (e : G.Adj a b) ↦ by simp [A, e]) i j (hc i j)
    obtain ⟨_, hl, hright⟩ := mp_products hn hr hbal
    have hrev : laplacianOf Aᵀ * Qᵀ = 1 - proj ι := by
      rw [lap_transpose A hbal, ← Matrix.transpose_mul]
      change ((laplacianOf A).moorePenrose * laplacianOf A)ᵀ = _
      rw [hright, transpose_sub, transpose_one]; rfl
    have eqr (i j : ι) : r i j = Q i i + Q j j - 2 * Q i j := rfl
    refine ⟨fun i ↦ by rw [eqr]; ring, ?_, ?_⟩
    · intro i j hij
      have hcol := col_lt hn hl hij
      have hrow := col_lt (Q := Qᵀ) (A := Aᵀ) (fun a b ↦ hn b a) hrev hij.symm
      change Q i j < Q j j at hcol
      change Q i j < Q i i at hrow
      rw [eqr]; linarith
    · intro i j k
      have hd := triangle_diff hn hr hl i j k
      change Q i j - Q i k ≤ Q j j - Q j k at hd
      rw [eqr, eqr, eqr]; linarith

end Digraph.BalancedResistance
