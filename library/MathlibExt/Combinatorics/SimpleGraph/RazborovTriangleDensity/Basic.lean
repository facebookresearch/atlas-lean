/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction
import MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge and triangle densities of vertex-weighted fractional graphs

Following Nikiforov (*The number of cliques in graphs of given order and size*, Trans. Amer.
Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), we work with a symmetric matrix
`A : Fin n → Fin n → ℝ` with zero diagonal and entries in `[0, 1]` (a *fractional graph*) and a
probability vector `x` of vertex weights. Its edge density and triangle density are the
homomorphism densities
`edgeDensity A x = ∑ i j, A i j x i x j` and
`triangleDensity A x = ∑ i j k, A i j A j k A i k x i x j x k`.
For the adjacency matrix of a simple graph on `n` vertices with uniform weights these are
`2 m / n ^ 2` and `6 T / n ^ 3`, where `m` is the number of edges and `T` the number of triangles.

The vertex-wise first derivatives used by the variational argument are `degree`
(`∂ edgeDensity / ∂ x i = 2 degree`), `triDegree` (`∂ triangleDensity / ∂ x i = 3 triDegree`)
and `codegree`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset

variable {n : ℕ}

/-- **Fractional graph.** A symmetric real matrix with zero diagonal and entries in `[0, 1]`. -/
structure IsFractionalGraph (A : Fin n → Fin n → ℝ) : Prop where
  diag : ∀ i, A i i = 0
  symm : ∀ i j, A i j = A j i
  nonneg : ∀ i j, 0 ≤ A i j
  le_one : ∀ i j, A i j ≤ 1

/-- **Probability vector.** Nonnegative vertex weights summing to `1`. -/
structure IsProbVec (x : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  sum_eq_one : ∑ i, x i = 1

/-- **Edge density** of a vertex-weighted fractional graph: `∑ i j, A i j x i x j`. -/
noncomputable def edgeDensity (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- **Triangle density** of a vertex-weighted fractional graph:
`∑ i j k, A i j A j k A i k x i x j x k`. -/
noncomputable def triangleDensity (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j * A j k * A i k * x i * x j * x k

/-- **Weighted degree** of a vertex: `∑ j, A i j x j`, an entry of the matrix-vector product
`Matrix.mulVec A x`. -/
noncomputable abbrev degree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Matrix.mulVec A x i

/-- The weighted degree as a sum. -/
theorem degree_eq_sum (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    degree A x i = ∑ j, A i j * x j := rfl

/-- **Weighted triangle degree** of a vertex: `∑ j k, A i j A j k A i k x j x k`. -/
noncomputable def triDegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, ∑ k, A i j * A j k * A i k * x j * x k

/-- **Weighted codegree** of two vertices: `∑ k, A i k A j k x k`. -/
noncomputable def codegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, A i k * A j k * x k

/-- The real adjacency matrix of the complete graph on `Fin n` has zero diagonal and all other
entries `1`. -/
theorem adjMatrix_top_apply (i j : Fin n) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ i j = if i = j then 0 else 1 := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : i = j <;> simp [h]

/-! ### Basic properties -/

/-- The adjacency matrix of a simple graph is a fractional graph. -/
theorem isFractionalGraph_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsFractionalGraph (G.adjMatrix ℝ) := by
  refine ⟨fun i => by simp [SimpleGraph.adjMatrix_apply], fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩ <;>
    simp only [SimpleGraph.adjMatrix_apply]
  · simp only [G.adj_comm]
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- The adjacency matrix of the complete graph is a fractional graph. -/
theorem isFractionalGraph_adjMatrix_top :
    IsFractionalGraph ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) :=
  isFractionalGraph_adjMatrix ⊤

/-- The uniform weights on a nonempty vertex set form a probability vector. -/
theorem isProbVec_uniform (hn : 0 < n) : IsProbVec (fun _ : Fin n => (n : ℝ)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [this]

/-- Scaling a fractional graph by a factor in `[0, 1]` gives a fractional graph. -/
theorem IsFractionalGraph.smul {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) : IsFractionalGraph (fun i j => α * A i j) :=
  ⟨fun i => by simp [hA.diag], fun i j => by rw [hA.symm], fun i j => mul_nonneg h0 (hA.nonneg i j),
    fun i j => by nlinarith [hA.nonneg i j, hA.le_one i j]⟩

/-- The edge density is homogeneous of degree one in the matrix. -/
theorem edgeDensity_smul (α : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    edgeDensity (fun i j => α * A i j) x = α * edgeDensity A x := by
  simp only [edgeDensity, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The triangle density is homogeneous of degree three in the matrix. -/
theorem triangleDensity_smul (α : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    triangleDensity (fun i j => α * A i j) x = α ^ 3 * triangleDensity A x := by
  simp only [triangleDensity, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The edge density of a weighted fractional graph is nonnegative. -/
theorem edgeDensity_nonneg {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A)
    (hx : IsProbVec x) : 0 ≤ edgeDensity A x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hA.nonneg i j) (hx.nonneg i)) (hx.nonneg j)

/-- The triangle density of a weighted fractional graph is nonnegative. -/
theorem triangleDensity_nonneg {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hA : IsFractionalGraph A) (hx : IsProbVec x) : 0 ≤ triangleDensity A x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hA.nonneg i j) (hA.nonneg j k))
      (hA.nonneg i k)) (hx.nonneg i)) (hx.nonneg j)) (hx.nonneg k)

private theorem edgeDensity_adjMatrix_top_aux (x : Fin n → ℝ) :
    edgeDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x = (∑ i, x i) ^ 2 - ∑ i, x i ^ 2 := by
  have h : ∀ i j, (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ i j * x i * x j =
      x i * x j - if i = j then x i ^ 2 else 0 := by
    intro i j
    simp only [adjMatrix_top_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sq (∑ i, x i), Finset.sum_mul_sum]
  simp only [edgeDensity, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The edge density of a weighted fractional graph is less than `1`. -/
theorem edgeDensity_lt_one {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A)
    (hx : IsProbVec x) : edgeDensity A x < 1 := by
  have hle : edgeDensity A x ≤ edgeDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hx.nonneg i)) (hx.nonneg j)
    simp only [adjMatrix_top_apply]
    split_ifs with h
    · subst h; rw [hA.diag]
    · exact hA.le_one i j
  have hpos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), 0 < x i := by
      by_contra h
      push Not at h
      have : ∑ i, x i ≤ 0 := sum_nonpos fun i hi => h i hi
      linarith [hx.sum_eq_one]
    exact lt_of_lt_of_le (by positivity) (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))
  rw [edgeDensity_adjMatrix_top_aux, hx.sum_eq_one] at hle
  linarith

/-- Euler's identity for the edge density. -/
theorem sum_mul_degree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, x i * degree A x i = edgeDensity A x := by
  simp only [degree_eq_sum, edgeDensity, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Euler's identity for the triangle density. -/
theorem sum_mul_triDegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, x i * triDegree A x i = triangleDensity A x := by
  simp only [triDegree, triangleDensity, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The triangle degree of a vertex through codegrees: `∑ j, A i j x j codegree i j`. -/
theorem triDegree_eq_sum_codegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    triDegree A x i = ∑ j, A i j * x j * codegree A x i j := by
  simp only [triDegree, codegree, Finset.mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The codegree is symmetric in its two vertices. -/
theorem codegree_comm (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    codegree A x i j = codegree A x j i := by
  unfold codegree
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Scaling the weights by `c` scales the edge density by `c ^ 2`. -/
theorem edgeDensity_mul_weights (A : Fin n → Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    edgeDensity A (fun a => c * y a) = c ^ 2 * edgeDensity A y := by
  unfold edgeDensity
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Scaling the weights by `c` scales the triangle density by `c ^ 3`. -/
theorem triangleDensity_mul_weights (A : Fin n → Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    triangleDensity A (fun a => c * y a) = c ^ 3 * triangleDensity A y := by
  unfold triangleDensity
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-! ### Exact expansions under perturbations -/

/-- The edge density is quadratic in the weights. -/
theorem edgeDensity_add {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) :
    edgeDensity A (x + Δ) =
      edgeDensity A x + 2 * ∑ i, Δ i * degree A x i + edgeDensity A Δ := by
  have hexp : edgeDensity A (x + Δ) = edgeDensity A x + ∑ i, ∑ j, A i j * x i * Δ j +
      ∑ i, ∑ j, A i j * Δ i * x j + edgeDensity A Δ := by
    simp only [edgeDensity, Pi.add_apply, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 : ∑ i, ∑ j, A i j * x i * Δ j = ∑ i, Δ i * degree A x i := by
    rw [Finset.sum_comm]
    simp only [degree_eq_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hA j i]; ring
  have h2 : ∑ i, ∑ j, A i j * Δ i * x j = ∑ i, Δ i * degree A x i := by
    simp only [degree_eq_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hexp, h1, h2]; ring

/-- The trilinear form `∑ i j k, A i j A j k A i k f i g j h k` of a matrix `A`. -/
private noncomputable def tri (A : Fin n → Fin n → ℝ) (f g h : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j * A j k * A i k * f i * g j * h k

private theorem tri_swap₁₂ {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (f g h : Fin n → ℝ) : tri A f g h = tri A g f h := by
  unfold tri
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [hA j i]; ring

private theorem tri_swap₂₃ {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (f g h : Fin n → ℝ) : tri A f g h = tri A f h g := by
  unfold tri
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [hA k j]; ring

/-- The triangle density is cubic in the weights. -/
theorem triangleDensity_add {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) :
    triangleDensity A (x + Δ) =
      triangleDensity A x + 3 * ∑ i, Δ i * triDegree A x i +
        3 * ∑ i, x i * triDegree A Δ i + triangleDensity A Δ := by
  have hexp : triangleDensity A (x + Δ) = tri A x x x + tri A Δ x x + tri A x Δ x +
      tri A x x Δ + tri A x Δ Δ + tri A Δ x Δ + tri A Δ Δ x + tri A Δ Δ Δ := by
    simp only [triangleDensity, tri, Pi.add_apply, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have ht : ∀ y, triangleDensity A y = tri A y y y := fun y => rfl
  have hd : ∀ y z, ∑ i, y i * triDegree A z i = tri A y z z := by
    intro y z
    simp only [triDegree, tri, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [hexp, ht, ht, hd, hd, ← tri_swap₁₂ hA Δ x x, ← tri_swap₂₃ hA x Δ x,
    ← tri_swap₁₂ hA Δ x Δ, tri_swap₁₂ hA Δ Δ x, ← tri_swap₂₃ hA Δ x Δ,
    ← tri_swap₁₂ hA x Δ x]
  ring

/-- The matrix `A` with the symmetric pair of entries at `(p, q)` and `(q, p)` set to `b`. -/
noncomputable def setPair (A : Fin n → Fin n → ℝ) (p q : Fin n) (b : ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then b else A i j

/-- Setting a symmetric pair of off-diagonal entries of a fractional graph to a value in
`[0, 1]` gives a fractional graph. -/
theorem IsFractionalGraph.setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (hpq : p ≠ q) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsFractionalGraph (setPair A p q b) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    unfold RazborovTriangleDensity.setPair
  · rw [ite_eq_right, hA.diag]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hpq rfl
  · by_cases h : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
    · rw [ite_eq_left h, ite_eq_left (by tauto)]
    · rw [ite_eq_right h, ite_eq_right (by tauto), hA.symm]
  · split_ifs
    exacts [hb0, hA.nonneg i j]
  · split_ifs
    exacts [hb1, hA.le_one i j]

/-- The indicator of the pair `{p, q}`: `1` at `(p, q)` and `(q, p)`, `0` elsewhere. -/
private noncomputable def pairInd (p q i j : Fin n) : ℝ :=
  if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0

private theorem setPair_eq_add {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A) (p q : Fin n)
    (b : ℝ) (i j : Fin n) : setPair A p q b i j = A i j + (b - A p q) * pairInd p q i j := by
  unfold setPair pairInd
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ring
    · rw [hA.symm i j]; ring
  · ring

private theorem pairInd_eq (p q i j : Fin n) (hpq : p ≠ q) :
    pairInd p q i j = (if i = p then (if j = q then 1 else 0) else 0) +
      (if i = q then (if j = p then 1 else 0) else 0) := by
  unfold pairInd
  split_ifs <;> simp_all

private theorem sum_pairInd_mul {p q : Fin n} (hpq : p ≠ q) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, pairInd p q i j * F i j = F p q + F q p := by
  simp [pairInd_eq _ _ _ _ hpq, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem pairInd_symm (p q i j : Fin n) : pairInd p q i j = pairInd p q j i := by
  unfold pairInd
  congr 1
  apply propext
  tauto

private theorem pairInd_self {p q : Fin n} (hpq : p ≠ q) (i : Fin n) : pairInd p q i i = 0 := by
  unfold pairInd
  rw [ite_eq_right]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hpq rfl

private theorem eq_of_pairInd_ne_zero {p q : Fin n} (hpq : p ≠ q) {i j k : Fin n}
    (h1 : pairInd p q i j ≠ 0) (h2 : pairInd p q j k ≠ 0) : i = k := by
  unfold pairInd at h1 h2
  split_ifs at h1 h2 with c1 c2
  · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | exact absurd h hpq | exact absurd h hpq.symm
  all_goals simp at h1 h2

/-- The edge density is affine in one symmetric pair of entries. -/
theorem edgeDensity_setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A) {p q : Fin n}
    (hpq : p ≠ q) (b : ℝ) (x : Fin n → ℝ) :
    edgeDensity (setPair A p q b) x = edgeDensity A x + 2 * (b - A p q) * x p * x q := by
  have h : edgeDensity (setPair A p q b) x = edgeDensity A x +
      (b - A p q) * ∑ i, ∑ j, pairInd p q i j * (x i * x j) := by
    simp only [edgeDensity, setPair_eq_add hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, sum_pairInd_mul hpq]; ring

private theorem pairInd_mul_pairInd_mul {p q : Fin n} (hpq : p ≠ q) {M : Fin n → Fin n → ℝ}
    (hM : ∀ i, M i i = 0) (i j k : Fin n) : pairInd p q i j * pairInd p q j k * M i k = 0 := by
  by_cases h1 : pairInd p q i j = 0
  · simp [h1]
  by_cases h2 : pairInd p q j k = 0
  · simp [h2]
  rw [eq_of_pairInd_ne_zero hpq h1 h2, hM, mul_zero]

/-- The triangle density is affine in one symmetric pair of entries. -/
theorem triangleDensity_setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (hpq : p ≠ q) (b : ℝ) (x : Fin n → ℝ) :
    triangleDensity (setPair A p q b) x =
      triangleDensity A x + 6 * (b - A p q) * x p * x q * codegree A x p q := by
  set d := b - A p q
  have key : ∀ i j k, setPair A p q b i j * setPair A p q b j k * setPair A p q b i k =
      A i j * A j k * A i k + d * (pairInd p q i j * A j k * A i k +
        A i j * pairInd p q j k * A i k + A i j * A j k * pairInd p q i k) := by
    intro i j k
    rw [setPair_eq_add hA, setPair_eq_add hA, setPair_eq_add hA]
    have f1 := pairInd_mul_pairInd_mul hpq hA.diag i j k
    have f1' := pairInd_mul_pairInd_mul hpq (pairInd_self hpq) i j k
    have f2 := pairInd_mul_pairInd_mul hpq hA.diag j i k
    rw [pairInd_symm p q j i] at f2
    have f3 := pairInd_mul_pairInd_mul hpq hA.diag j k i
    rw [pairInd_symm p q k i, hA.symm j i] at f3
    linear_combination d ^ 2 * (f1 + f2 + f3) + d ^ 3 * f1'
  have h : triangleDensity (setPair A p q b) x = triangleDensity A x + d *
      (∑ i, ∑ j, pairInd p q i j * ∑ k, A j k * A i k * x i * x j * x k +
        ∑ i, ∑ j, ∑ k, pairInd p q j k * (A i j * A i k * x i * x j * x k) +
        ∑ i, ∑ j, ∑ k, pairInd p q i k * (A i j * A j k * x i * x j * x k)) := by
    simp only [triangleDensity, key, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have h3 : ∑ i, ∑ j, ∑ k, pairInd p q i k * (A i j * A j k * x i * x j * x k) =
      ∑ i, ∑ k, pairInd p q i k * ∑ j, A i j * A j k * x i * x j * x k :=
    sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  rw [h, h3, sum_pairInd_mul hpq, sum_pairInd_mul hpq,
    sum_congr rfl fun i _ => sum_pairInd_mul hpq (fun j k => A i j * A i k * x i * x j * x k)]
  congr 1
  simp only [codegree, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [hA.symm m p, hA.symm m q]
  ring

/-! ### Deleting a vertex of weight zero -/

/-- Deleting a vertex of a fractional graph gives a fractional graph. -/
theorem IsFractionalGraph.succAbove {A : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hA : IsFractionalGraph A) (i : Fin (n + 1)) :
    IsFractionalGraph (fun a b => A (i.succAbove a) (i.succAbove b)) :=
  ⟨fun _ => hA.diag _, fun _ _ => hA.symm _ _, fun _ _ => hA.nonneg _ _,
    fun _ _ => hA.le_one _ _⟩

/-- Deleting a vertex of weight zero from a probability vector gives a probability vector. -/
theorem IsProbVec.succAbove {x : Fin (n + 1) → ℝ} (hx : IsProbVec x) {i : Fin (n + 1)}
    (hxi : x i = 0) : IsProbVec (fun a => x (i.succAbove a)) := by
  refine ⟨fun a => hx.nonneg _, ?_⟩
  have h := hx.sum_eq_one
  rw [Fin.sum_univ_succAbove _ i, hxi, zero_add] at h
  exact h

/-- Deleting a vertex of weight zero does not change the edge density. -/
theorem edgeDensity_succAbove (A : Fin (n + 1) → Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hxi : x i = 0) :
    edgeDensity (fun a b => A (i.succAbove a) (i.succAbove b)) (fun a => x (i.succAbove a)) =
      edgeDensity A x := by
  unfold edgeDensity
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.sum_univ_succAbove _ i, hxi, mul_zero, zero_mul, sum_const_zero, add_zero,
    zero_add]

/-- Deleting a vertex of weight zero does not change the triangle density. -/
theorem triangleDensity_succAbove (A : Fin (n + 1) → Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hxi : x i = 0) :
    triangleDensity (fun a b => A (i.succAbove a) (i.succAbove b))
        (fun a => x (i.succAbove a)) =
      triangleDensity A x := by
  unfold triangleDensity
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.sum_univ_succAbove _ i, hxi, mul_zero, zero_mul, sum_const_zero, add_zero,
    zero_add]

/-! ### Goodman's bound for weighted fractional graphs -/

/-- **Goodman's bound** `t ≥ e (2 e - 1)` for vertex-weighted fractional graphs. -/
theorem edgeDensity_mul_le_triangleDensity {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hA : IsFractionalGraph A) (hx : IsProbVec x) :
    edgeDensity A x * (2 * edgeDensity A x - 1) ≤ triangleDensity A x := by
  set e := edgeDensity A x
  have key : ∑ i, ∑ j, A i j * x i * x j * (degree A x i + degree A x j - 1) ≤
      triangleDensity A x := by
    unfold triangleDensity
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hsum : ∑ k, (A i k + A j k - 1) * x k = degree A x i + degree A x j - 1 := by
      simp only [add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hx.sum_eq_one, degree_eq_sum]
    rw [← hsum, Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hA.nonneg i j) (hx.nonneg i))
      (hx.nonneg j)) (hx.nonneg k))
      (mul_nonneg (sub_nonneg.2 (hA.le_one i k)) (sub_nonneg.2 (hA.le_one j k)))
    linarith
  have T1 : ∑ i, ∑ j, A i j * x i * x j * degree A x i =
      ∑ i, x i * degree A x i * degree A x i := by
    refine sum_congr rfl fun i _ => ?_
    rw [show x i * degree A x i * degree A x i =
      x i * degree A x i * ∑ j, A i j * x j from rfl, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have T2 : ∑ i, ∑ j, A i j * x i * x j * degree A x j =
      ∑ i, x i * degree A x i * degree A x i := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show x j * degree A x j * degree A x j =
      x j * degree A x j * ∑ i, A j i * x i from rfl, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hA.symm j i]; ring
  have hsplit : ∑ i, ∑ j, A i j * x i * x j * (degree A x i + degree A x j - 1) =
      ∑ i, ∑ j, A i j * x i * x j * degree A x i + ∑ i, ∑ j, A i j * x i * x j * degree A x j -
        e := by
    simp only [e, edgeDensity, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hvar : 0 ≤ ∑ i, x i * (degree A x i - e) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hx.nonneg i) (sq_nonneg _)
  have hexp : ∑ i, x i * (degree A x i - e) ^ 2 = ∑ i, x i * degree A x i * degree A x i -
      2 * e * ∑ i, x i * degree A x i + e ^ 2 * ∑ i, x i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hsplit, T1, T2] at key
  rw [hexp, sum_mul_degree, hx.sum_eq_one] at hvar
  nlinarith

/-! ### Complete graphs -/

/-- The edge density of a weighted complete graph: `1 - ∑ i, x i ^ 2`. -/
theorem edgeDensity_adjMatrix_top {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    edgeDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x = 1 - ∑ i, x i ^ 2 := by
  rw [edgeDensity_adjMatrix_top_aux, hx, one_pow]

/-- The triangle density of a weighted complete graph:
`1 - 3 ∑ i, x i ^ 2 + 2 ∑ i, x i ^ 3`. -/
theorem triangleDensity_adjMatrix_top {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    triangleDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x =
      1 - 3 * ∑ i, x i ^ 2 + 2 * ∑ i, x i ^ 3 := by
  have h : ∀ i j k, (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ i j *
      (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ j k * (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ i k *
      x i * x j * x k =
      x i * x j * x k - (if i = j then x i ^ 2 * x k else 0) -
        (if j = k then x i * x j ^ 2 else 0) - (if i = k then x i ^ 2 * x j else 0) +
        (if i = j then (if j = k then 2 * x i ^ 3 else 0) else 0) := by
    intro i j k
    simp only [adjMatrix_top_apply]
    split_ifs <;> subst_vars <;> first | (exfalso; contradiction) | ring
  simp only [triangleDensity, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul, hx]
  ring

/-! ### Simple graphs with uniform weights -/

/-- The edge density of a simple graph with uniform weights is `2 m / n ^ 2`, where `m` is the
number of edges. -/
theorem edgeDensity_adjMatrix_uniform (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeDensity (G.adjMatrix ℝ) (fun _ => (n : ℝ)⁻¹) = 2 * (#G.edgeFinset : ℝ) / (n : ℝ) ^ 2 := by
  have h : ∑ i, ∑ j, G.adjMatrix ℝ i j = 2 * (#G.edgeFinset : ℝ) := by
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← G.neighborFinset_eq_filter,
      G.card_neighborFinset_eq_degree]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [edgeDensity, ← Finset.sum_mul]
  rw [h, div_eq_mul_inv, ← inv_pow]
  ring

/-- The triangle density of a simple graph with uniform weights is `6 T / n ^ 3`, where `T` is
the number of triangles. -/
theorem triangleDensity_adjMatrix_uniform (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    triangleDensity (G.adjMatrix ℝ) (fun _ => (n : ℝ)⁻¹) =
      6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ) ^ 3 := by
  have h : ∑ i, ∑ j, ∑ k, G.adjMatrix ℝ i j * G.adjMatrix ℝ j k * G.adjMatrix ℝ i k =
      (#(GoodmanTriangleBound.orderedTriangles G) : ℝ) := by
    rw [GoodmanTriangleBound.orderedTriangles, Finset.card_filter]
    push_cast
    rw [← univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [← univ_product_univ, sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases h1 : G.Adj i j <;> by_cases h2 : G.Adj j k <;> by_cases h3 : G.Adj i k <;>
      simp [SimpleGraph.adjMatrix_apply, h1, h2, h3]
  have h6 : (#(GoodmanTriangleBound.orderedTriangles G) : ℝ) = 6 * #(G.cliqueFinset 3) := by
    exact_mod_cast GoodmanTriangleBound.card_orderedTriangles_eq_six_mul G
  simp only [triangleDensity, ← Finset.sum_mul]
  rw [h, h6, div_eq_mul_inv, ← inv_pow]
  ring

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
