/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.Spectral
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverting the resistance matrix of a strongly connected balanced digraph on at least two vertices

The directed Laplacian is the outdegree diagonal minus the adjacency matrix, not the symmetric
incidence Gram matrix. Its Moore–Penrose inverse defines an ordered resistance for each pair of
vertices. The rank-one correction in the inverse involves the skew part of the Laplacian; it
reduces to a symmetric outer product for a bidirected graph.
-/

open Matrix Finset

namespace Digraph.BalancedResistance

/-- **Outdegree Laplacian of a finite digraph.**

For a digraph $G$ on $n$ vertices, let $A_{ij}$ be one when there is an arc from $i$ to $j$
and zero otherwise. The real outdegree Laplacian is $L=\operatorname{diag}(A\mathbf1)-A$.
Its row sums vanish; balance means its column sums also vanish. A loop cancels from $L$.

Source: R. Balaji, R. B. Bapat and S. Goel, *Resistance matrices of balanced directed graphs*,
Linear and Multilinear Algebra 70 (2022), no. 5, 787–808,
[DOI](https://doi.org/10.1080/03081087.2020.1748850), read in
[arXiv:1906.01165v3](https://arxiv.org/pdf/1906.01165v3), pp. 2–3.
The paper uses this Laplacian for simple, strongly connected balanced digraphs. This
definition accepts any finite digraph with decidable adjacency. -/
@[expose] public noncomputable def laplacian {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i ↦ ∑ j, G.adjMatrix ℝ i j) - G.adjMatrix ℝ

/-- **Resistance matrix of a balanced directed graph.**

For a strongly connected balanced digraph with outdegree Laplacian $L$, let $Q=L^\dagger$
be its real Moore–Penrose inverse. Define $R_{ij}=Q_{ii}+Q_{jj}-2Q_{ij}$. The two ordered
pairs $(i,j)$ and $(j,i)$ may have different resistances; the diagonal is zero.

Source: R. Balaji, R. B. Bapat and S. Goel, *Resistance matrices of balanced directed graphs*,
Linear and Multilinear Algebra 70 (2022), no. 5, 787–808,
[DOI](https://doi.org/10.1080/03081087.2020.1748850), read in
[arXiv:1906.01165v3](https://arxiv.org/pdf/1906.01165v3), Eq. (3), p. 3.
There the resistance is defined for simple, strongly connected balanced digraphs. The entry
formula here defines a matrix for any finite digraph with decidable adjacency. -/
@[expose] public noncomputable def resistanceMatrix {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  let Q := (laplacian G).moorePenrose
  Matrix.of fun i j ↦ Q i i + Q j j - 2 * Q i j

/-- **Resistance weights from reversed entries on outgoing arcs.**

For a strongly connected balanced digraph with directed resistance matrix $R$, the weight
at vertex $i$ is $τ_i=2-\sum_{i\to j}R_{ji}$. The arc goes out of $i$, but the resistance
in the sum is measured from $j$ to $i$.

Source: R. Balaji, R. B. Bapat and S. Goel, *Resistance matrices of balanced directed graphs*,
Linear and Multilinear Algebra 70 (2022), no. 5, 787–808,
[DOI](https://doi.org/10.1080/03081087.2020.1748850), read in
[arXiv:1906.01165v3](https://arxiv.org/pdf/1906.01165v3), Theorem 3, p. 6 and Section 4, p. 11.
The paper introduces these weights for simple, strongly connected balanced digraphs. This
definition takes the same outgoing-arc sum for any finite digraph with decidable adjacency. -/
@[expose] public noncomputable def weights {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → ℝ := fun i ↦ 2 - ∑ j, G.adjMatrix ℝ i j * resistanceMatrix G j i

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable def P (n : ℕ) : Mat n := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹

private noncomputable def res {n : ℕ} (Q : Mat n) : Mat n :=
  Matrix.of fun i j ↦ Q i i + Q j j - 2 * Q i j

private noncomputable def tau {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (R : Mat n) :
    Fin n → ℝ := fun i ↦ 2 - ∑ j, G.adjMatrix ℝ i j * R j i

section

variable {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]

/- Every row of the outdegree Laplacian sums to zero. -/
private theorem lap_row_sum (i : Fin n) : ∑ j, laplacian G i j = 0 := by
  simp [laplacian, diagonal_apply, sum_sub_distrib]

variable (hbal : ∀ i, ∑ j, G.adjMatrix ℝ i j = ∑ j, G.adjMatrix ℝ j i)

include hbal

/- Balance makes the columns of the outdegree Laplacian sum to zero as well. -/
private theorem lap_col_sum (i : Fin n) : ∑ j, laplacian G j i = 0 := by
  simpa [laplacian, diagonal_apply, sum_sub_distrib] using sub_eq_zero.mpr (hbal i)

/- The quadratic form is half the sum of the squared differences over ordered arcs. -/
private theorem lap_energy_eq (x : Fin n → ℝ) :
    x ⬝ᵥ (laplacian G *ᵥ x) = (∑ i, ∑ j, G.adjMatrix ℝ i j * (x i - x j) ^ 2) / 2 := by
  let A := G.adjMatrix ℝ
  have hswap : (∑ i, ∑ j, A i j * x j ^ 2) = ∑ i, (∑ j, A i j) * x i ^ 2 := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    exact sum_congr rfl fun i _ ↦ congrArg (· * x i ^ 2) (hbal i).symm
  have hrow (i : Fin n) : (∑ j, A i j * (x i - x j) ^ 2) =
      (∑ j, A i j) * x i ^ 2 - 2 * (x i * ∑ j, A i j * x j) + ∑ j, A i j * x j ^ 2 := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hquad : x ⬝ᵥ (laplacian G *ᵥ x) =
      (∑ i, (∑ j, A i j) * x i ^ 2) - ∑ i, x i * (A *ᵥ x) i := by
    simp only [laplacian, sub_mulVec, dotProduct, Pi.sub_apply, mulVec_diagonal, mul_sub,
      sum_sub_distrib, A]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  change x ⬝ᵥ (laplacian G *ᵥ x) = (∑ i, ∑ j, A i j * (x i - x j) ^ 2) / 2
  rw [hquad, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [hrow]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hswap]
  simp only [mulVec, dotProduct]
  ring

omit hbal in
private theorem arc_term_nonneg (x : Fin n → ℝ) (i j : Fin n) :
    0 ≤ G.adjMatrix ℝ i j * (x i - x j) ^ 2 := by
  by_cases h : G.Adj i j <;> simp [h, sq_nonneg]

/- The Laplacian of a balanced digraph has nonnegative energy. -/
private theorem lap_energy_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (laplacian G *ᵥ x) := by
  rw [lap_energy_eq G hbal]
  exact div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ arc_term_nonneg G x i j)
    (by norm_num)

/- On a strongly connected balanced digraph every vector of zero energy is constant. -/
private theorem eq_const_of_lap_energy_eq_zero
    (hconn : ∀ i j, Relation.ReflTransGen G.Adj i j) (x : Fin n → ℝ)
    (hx : x ⬝ᵥ (laplacian G *ᵥ x) = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  rw [lap_energy_eq G hbal, div_eq_zero_iff] at hx
  have hsum := hx.resolve_right (by norm_num)
  have hedge {i j : Fin n} (h : G.Adj i j) : x i = x j := by
    have hrow := (sum_eq_zero_iff_of_nonneg fun u _ ↦
      sum_nonneg fun v _ ↦ arc_term_nonneg G x u v).mp hsum i (mem_univ i)
    have hterm := (sum_eq_zero_iff_of_nonneg fun v _ ↦ arc_term_nonneg G x i v).mp
      hrow j (mem_univ j)
    simpa [h, sub_eq_zero] using hterm
  rcases isEmpty_or_nonempty (Fin n) with he | hne
  · exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  obtain ⟨v⟩ := hne
  refine ⟨x v, funext fun i ↦ ?_⟩
  induction hconn v i with
  | refl => rfl
  | tail _ h ih => exact (hedge h).symm.trans ih

end

section

private lemma mul_P_apply {n : ℕ} (M : Mat n) (i j : Fin n) :
    (M * P n) i j = (∑ k, M i k) * (n : ℝ)⁻¹ := by
  simp [Matrix.mul_apply, P, Finset.sum_mul]

private lemma P_mul_apply {n : ℕ} (M : Mat n) (i j : Fin n) :
    (P n * M) i j = (n : ℝ)⁻¹ * ∑ k, M k j := by
  simp [Matrix.mul_apply, P, Finset.mul_sum]

private lemma P_mulVec_const {n : ℕ} (hn : (n : ℝ) ≠ 0) (c : ℝ) :
    P n *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  funext i
  simp [Matrix.mulVec, dotProduct, P, nsmul_eq_mul, hn]

private lemma isUnit_add_P {n : ℕ} {L : Mat n} (hn : (n : ℝ) ≠ 0)
    (hPA : P n * (L + P n) = P n)
    (hker : ∀ x, L *ᵥ x = 0 → ∃ c : ℝ, x = fun _ ↦ c) : IsUnit (L + P n) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (L + P n).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro x hx
  have hPx : P n *ᵥ x = 0 := by
    calc
      P n *ᵥ x = (P n * (L + P n)) *ᵥ x := by rw [hPA]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rw [Matrix.add_mulVec, hPx, add_zero] at hx
  obtain ⟨c, rfl⟩ := hker x hx
  rwa [P_mulVec_const hn] at hPx

/- Both Green matrix products are the projection off the constants, and the Green matrix
itself has zero row and column sums. No symmetry of `L` is needed. -/
private theorem greenMatrix_spec {n : ℕ} (L : Mat n) (hn : 2 ≤ n)
    (hrow : ∀ i, ∑ j, L i j = 0) (hcol : ∀ i, ∑ j, L j i = 0)
    (hker : ∀ x, L *ᵥ x = 0 → ∃ c : ℝ, x = fun _ ↦ c) :
    L * L.moorePenrose = 1 - P n ∧ L.moorePenrose * L = 1 - P n ∧
      (∀ i, ∑ j, L.moorePenrose i j = 0) ∧ (∀ i, ∑ j, L.moorePenrose j i = 0) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hLP : L * P n = 0 := by ext i j; simp [mul_P_apply, hrow]
  have hPL : P n * L = 0 := by ext i j; simp [P_mul_apply, hcol]
  have hPP : P n * P n = P n := by
    ext i j
    rw [mul_P_apply]
    simp [P, nsmul_eq_mul, hn']
  let A := L + P n
  have hAP : A * P n = P n := by simp [A, add_mul, hLP, hPP]
  have hPA : P n * A = P n := by simp [A, mul_add, hPL, hPP]
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_add_P hn' hPA hker)
  have hBA := Matrix.nonsing_inv_mul A hdet
  have hAB := Matrix.mul_nonsing_inv A hdet
  have hBP : A⁻¹ * P n = P n := by
    calc
      A⁻¹ * P n = A⁻¹ * (A * P n) := by rw [hAP]
      _ = P n := by rw [← mul_assoc, hBA, one_mul]
  have hPB : P n * A⁻¹ = P n := by
    calc
      P n * A⁻¹ = (P n * A) * A⁻¹ := by rw [hPA]
      _ = P n := by rw [mul_assoc, hAB, mul_one]
  let X := A⁻¹ - P n
  have hLX : L * X = 1 - P n := by
    rw [show L * X = L * A⁻¹ by simp [X, mul_sub, hLP]]
    apply eq_sub_of_add_eq
    calc
      L * A⁻¹ + P n = (L + P n) * A⁻¹ := by rw [add_mul, hPB]
      _ = 1 := hAB
  have hXL : X * L = 1 - P n := by
    rw [show X * L = A⁻¹ * L by simp [X, sub_mul, hPL]]
    apply eq_sub_of_add_eq
    calc
      A⁻¹ * L + P n = A⁻¹ * (L + P n) := by rw [mul_add, hBP]
      _ = 1 := hBA
  have hXP : X * P n = 0 := by simp [X, sub_mul, hBP, hPP]
  have hPX : P n * X = 0 := by simp [X, mul_sub, hPB, hPP]
  have hsym : (1 - P n)ᵀ = 1 - P n := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]; rfl
  have hX : L.IsMoorePenroseInverse X := by
    refine ⟨?_, ?_, hLX ▸ hsym, hXL ▸ hsym⟩
    · rw [hLX, sub_mul, one_mul, hPL, sub_zero]
    · rw [hXL, sub_mul, one_mul, hPX, sub_zero]
  rw [← hX.eq_moorePenrose]
  refine ⟨hLX, hXL, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := congrArg (fun M : Mat n ↦ M i i) hXP
    simpa [mul_P_apply, hn'] using h
  · have h := congrArg (fun M : Mat n ↦ M i i) hPX
    simpa [P_mul_apply, hn'] using h

end

section

private lemma tau_eq_lap_diag {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (Q : Mat n) (hQ : laplacian G * Q = 1 - P n) :
    tau G (res Q) = laplacian G *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ) := by
  funext i
  let A := G.adjMatrix ℝ
  let w := ∑ j, A i j
  have hdiag : w * Q i i - ∑ j, A i j * Q j i = 1 - (n : ℝ)⁻¹ := by
    rw [laplacian, Matrix.sub_mul] at hQ
    have he := congrFun (congrFun hQ i) i
    simp only [Matrix.sub_apply] at he
    rw [Matrix.diagonal_mul] at he
    simpa only [Matrix.one_apply_eq, Matrix.mul_apply, P, Matrix.of_apply, A, w] using he
  have hr : ∑ j, A i j * res Q j i =
      (∑ j, A i j * Q j j) + w * Q i i - 2 * ∑ j, A i j * Q j i := by
    simp only [res, Matrix.of_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, w, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change 2 - ∑ j, A i j * res Q j i = _
  rw [hr]
  simp only [Pi.add_apply, laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal, Matrix.diag_apply,
    div_eq_mul_inv]
  change _ = w * Q i i - (∑ j, A i j * Q j j) + 2 * (n : ℝ)⁻¹
  linarith

end

section

variable {n : ℕ} {L Q : Mat n} {t : Fin n → ℝ}

private lemma dot_const (v : Fin n → ℝ) (c : ℝ) :
    v ⬝ᵥ (fun _ ↦ c) = (∑ j, v j) * c := by
  rw [dotProduct, Finset.sum_mul]

private lemma mulVec_const_zero {A : Mat n} (hrow : ∀ i, ∑ j, A i j = 0) (c : ℝ) :
    A *ᵥ (fun _ ↦ c) = 0 := by
  funext i
  change (fun j ↦ A i j) ⬝ᵥ (fun _ ↦ c) = 0
  rw [dot_const, hrow, zero_mul]

private lemma sum_normalized (hn : 2 ≤ n) (hLcol : ∀ j, ∑ i, L i j = 0)
    (htn : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ)) : ∑ i, t i = 2 := by
  have hsum : ∑ i, (L *ᵥ Q.diag) i = 0 := by
    simp only [mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hLcol, zero_mul, Finset.sum_const_zero]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [htn]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma normalized_image (hQL : Q * L = 1 - P n) (hQrow : ∀ i, ∑ j, Q i j = 0)
    (htn : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ)) (i : Fin n) :
    (Q *ᵥ t) i = Q i i - (n : ℝ)⁻¹ * Q.trace := by
  rw [htn, mulVec_add, mulVec_const_zero hQrow, add_zero, mulVec_mulVec, hQL,
    sub_mulVec, one_mulVec]
  change Q i i - (∑ j, (n : ℝ)⁻¹ * Q j j) = _
  rw [← Finset.mul_sum]
  rfl

private lemma resistance_image_apply (Q : Mat n) (t : Fin n → ℝ) (i : Fin n) :
    (res Q *ᵥ t) i = Q i i * (∑ j, t j) + Q.diag ⬝ᵥ t - 2 * (Q *ᵥ t) i := by
  simp only [mulVec_apply_eq_sum, res, of_apply, sub_mul, add_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, Matrix.diag]

private lemma resistance_image_const (hsum : ∑ i, t i = 2) (hQL : Q * L = 1 - P n)
    (hQrow : ∀ i, ∑ j, Q i j = 0) (htn : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ)) :
    res Q *ᵥ t = fun _ ↦ Q.diag ⬝ᵥ (L *ᵥ Q.diag) + 4 / (n : ℝ) * Q.trace := by
  funext i
  rw [resistance_image_apply, hsum, normalized_image hQL hQrow htn, htn, dotProduct_add,
    dot_const]
  change _ + (_ + Q.trace * _) - _ = _
  ring

/- Every entry of the resistance image is half the quadratic denominator. -/
private theorem res_mulVec_eq_half_denominator (hn : 2 ≤ n) (hQL : Q * L = 1 - P n)
    (hLcol : ∀ j, ∑ i, L i j = 0) (hQrow : ∀ i, ∑ j, Q i j = 0)
    (htn : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ)) :
    res Q *ᵥ t = fun _ ↦ (t ⬝ᵥ (res Q *ᵥ t)) / 2 := by
  have hsum := sum_normalized hn hLcol htn
  rw [resistance_image_const hsum hQL hQrow htn, dot_const, hsum]
  funext i
  ring

private lemma diag_pos_of_energy (hn : 2 ≤ n) (hLQ : L * Q = 1 - P n)
    (hLrow : ∀ i, ∑ j, L i j = 0) (hQcol : ∀ j, ∑ i, Q i j = 0)
    (hnonneg : ∀ x, 0 ≤ x ⬝ᵥ (L *ᵥ x))
    (hconst : ∀ x, x ⬝ᵥ (L *ᵥ x) = 0 → ∃ c : ℝ, x = fun _ ↦ c) (i : Fin n) :
    0 < Q i i := by
  have himage : L *ᵥ Q.col i = Pi.single i 1 - fun _ ↦ (n : ℝ)⁻¹ := by
    rw [← mulVec_single_one, mulVec_mulVec, hLQ, sub_mulVec, one_mulVec, mulVec_single_one]
    rfl
  have henergy : Q.col i ⬝ᵥ (L *ᵥ Q.col i) = Q i i := by
    rw [himage, dotProduct_sub, dotProduct_single_one, dot_const]
    change Q i i - (∑ j, Q j i) * _ = _
    rw [hQcol, zero_mul, sub_zero]
  rw [← henergy]
  apply lt_of_le_of_ne (hnonneg _)
  intro hzero
  obtain ⟨c, hc⟩ := hconst _ hzero.symm
  rw [hc, mulVec_const_zero hLrow] at himage
  have hii := congrFun himage i
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same] at hii
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  linarith [inv_lt_one_of_one_lt₀ hn']

/- The quadratic denominator in the balanced resistance inverse is strictly positive. -/
private theorem res_denominator_pos (hn : 2 ≤ n) (hQL : Q * L = 1 - P n) (hLQ : L * Q = 1 - P n)
    (hLrow : ∀ i, ∑ j, L i j = 0) (hLcol : ∀ j, ∑ i, L i j = 0)
    (hQrow : ∀ i, ∑ j, Q i j = 0) (hQcol : ∀ j, ∑ i, Q i j = 0)
    (htn : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ)) (hnonneg : ∀ x, 0 ≤ x ⬝ᵥ (L *ᵥ x))
    (hconst : ∀ x, x ⬝ᵥ (L *ᵥ x) = 0 → ∃ c : ℝ, x = fun _ ↦ c) :
    0 < t ⬝ᵥ (res Q *ᵥ t) := by
  have hsum := sum_normalized hn hLcol htn
  rw [resistance_image_const hsum hQL hQrow htn, dot_const, hsum]
  have hdiag := diag_pos_of_energy hn hLQ hLrow hQcol hnonneg hconst
  have htrace : 0 < Q.trace := by
    apply Finset.sum_pos
    · exact fun i _ ↦ hdiag i
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hnonneg _) (by positivity))

end

section

variable {n : ℕ} {L Q : Mat n} {t : Fin n → ℝ}

private lemma res_mul_eq (hQL : Q * L = 1 - P n) (hcol : ∀ j, ∑ i, L i j = 0) :
    res Q * L = vecMulVec (1 : Fin n → ℝ) (Lᵀ *ᵥ diag Q) - (2 : ℝ) • (1 - P n) := by
  have hres : res Q = vecMulVec (diag Q) 1 + vecMulVec 1 (diag Q) - (2 : ℝ) • Q := by
    ext i j
    change Q i i + Q j j - 2 * Q i j = Q i i * 1 + 1 * Q j j - 2 * Q i j
    simp
  have hc : (1 : Fin n → ℝ) ᵥ* L = 0 := by
    funext j
    simpa [vecMul, dotProduct] using hcol j
  rw [hres, sub_mul, add_mul, vecMulVec_mul, vecMulVec_mul, hc, vecMulVec_zero, zero_add,
    Matrix.smul_mul, hQL, mulVec_transpose]

variable (hQL : Q * L = 1 - P n) (hcol : ∀ j, ∑ i, L i j = 0)
    (ht : t = L *ᵥ diag Q + fun _ ↦ 2 / (n : ℝ)) (hden : 0 < t ⬝ᵥ (res Q *ᵥ t))
    (hRt : res Q *ᵥ t = fun _ ↦ (t ⬝ᵥ (res Q *ᵥ t)) / 2)

include hQL hcol ht hden hRt

local notation "den" => t ⬝ᵥ (res Q *ᵥ t)
local notation "β" => t + (L - Lᵀ)ᵀ *ᵥ diag Q

private lemma res_mul_inverse_formula :
    res Q * ((-(1 / 2) : ℝ) • L + den⁻¹ • vecMulVec t β) = 1 := by
  have hβ : β = Lᵀ *ᵥ diag Q + fun _ ↦ 2 / (n : ℝ) := by
    rw [ht, transpose_sub, transpose_transpose, sub_mulVec]
    abel
  have hrow : res Q * L + (2 : ℝ) • (1 : Mat n) = vecMulVec (1 : Fin n → ℝ) β := by
    rw [res_mul_eq hQL hcol, hβ]
    ext i j
    change 1 * (Lᵀ *ᵥ diag Q) j - 2 * ((1 : Mat n) i j - (n : ℝ)⁻¹) +
      2 * (1 : Mat n) i j = 1 * ((Lᵀ *ᵥ diag Q) j + 2 / (n : ℝ))
    ring
  have hcancel (b : ℝ) : den⁻¹ * (den / 2 * b) = b / 2 := by
    field_simp [hden.ne']
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec,
    congrArg (fun v ↦ vecMulVec v β) hRt]
  ext i j
  have hij := congrArg (fun A : Mat n ↦ A i j) hrow
  change (res Q * L) i j + 2 * (1 : Mat n) i j = 1 * β j at hij
  change -(1 / 2) * (res Q * L) i j + den⁻¹ * (den / 2 * β j) = (1 : Mat n) i j
  rw [hcancel]
  linarith only [hij]

/- The inverse is `-L / 2` plus a rank-one term. Its right factor uses the transpose
of `L - Lᵀ`; no symmetry of `L` or `Q` is required. -/
private theorem res_inv_eq : (res Q)⁻¹ = (-(1 / 2) : ℝ) • L + den⁻¹ • vecMulVec t β :=
  Matrix.inv_eq_right_inv (res_mul_inverse_formula hQL hcol ht hden hRt)

/- The resistance matrix is nonsingular under the same hypotheses as `res_inv_eq`. -/
private theorem res_det_ne_zero : (res Q).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (res_mul_inverse_formula hQL hcol ht hden hRt)

end

/-- **Inverse of the resistance matrix of a strongly connected balanced digraph on at least two
vertices.**

Let $G$ have $n\ge2$ vertices, with directed paths between every ordered pair and equal in- and
outdegree at every vertex. For the adjacency matrix $A$ with rows indexed by sources, let
$L=\operatorname{diag}(A\mathbf1)-A$, $Q=L^\dagger$ its real Moore–Penrose inverse, and
$d_i=Q_{ii}$. Put $R_{ij}=d_i+d_j-2Q_{ij}$ and $τ_i=2-\sum_{i\to j}R_{ji}$. The scalar
$c=τ^{\mathsf T}Rτ$ is strictly positive, $R$ is nonsingular, and
$R^{-1}=-L/2+c^{-1}τ(τ^{\mathsf T}+d^{\mathsf T}(L-L^{\mathsf T}))$.
In particular the two factors in the rank-one correction need not agree.

Source: R. Balaji, R. B. Bapat and S. Goel, *Resistance matrices of balanced directed graphs*,
Linear and Multilinear Algebra 70 (2022), no. 5, 787–808,
[DOI](https://doi.org/10.1080/03081087.2020.1748850), read in
[arXiv:1906.01165v3](https://arxiv.org/pdf/1906.01165v3), Theorem 3, p. 6 and Lemma 2(vii), p. 11.
Theorem 3 states the inverse and Lemma 2(vii) gives strict positivity for simple, strongly
connected balanced digraphs. The theorem here also permits loops. -/
public theorem inverse_formula {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (hbal : ∀ i, ∑ j, G.adjMatrix ℝ i j = ∑ j, G.adjMatrix ℝ j i)
    (hconn : ∀ i j, Relation.ReflTransGen G.Adj i j) :
    let L := laplacian G
    let d := L.moorePenrose.diag
    let R := resistanceMatrix G
    let t := weights G
    let c := t ⬝ᵥ (R *ᵥ t)
    0 < c ∧ R.det ≠ 0 ∧ R⁻¹ = (-(1 / 2) : ℝ) • L +
      c⁻¹ • vecMulVec t (t + (L - Lᵀ)ᵀ *ᵥ d) := by
  let L := laplacian G
  let Q := L.moorePenrose
  let t := tau G (res Q)
  have hr := lap_row_sum G
  have hc := lap_col_sum G hbal
  have henergy := lap_energy_nonneg G hbal
  have hconst := eq_const_of_lap_energy_eq_zero G hbal hconn
  have hker (x : Fin n → ℝ) (h : L *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c :=
    hconst x (show x ⬝ᵥ (L *ᵥ x) = 0 by rw [h, dotProduct_zero])
  obtain ⟨hLQ, hQL, hQr, hQc⟩ := greenMatrix_spec L hn hr hc hker
  have ht : t = L *ᵥ Q.diag + fun _ ↦ 2 / (n : ℝ) := tau_eq_lap_diag G Q hLQ
  have hden := res_denominator_pos hn hQL hLQ hr hc hQr hQc ht henergy hconst
  have hRt := res_mulVec_eq_half_denominator hn hQL hc hQr ht
  exact ⟨hden, res_det_ne_zero hQL hc ht hden hRt, res_inv_eq hQL hc ht hden hRt⟩

end Digraph.BalancedResistance
