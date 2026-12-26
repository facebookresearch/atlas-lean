/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Lyapunov equation of a transposed rate matrix

Let `L` be a real square matrix whose transpose is a rate matrix: its off-diagonal entries are
nonnegative and its columns sum to `0`, as for the transposed generator `L = Qᵀ` of a finite
continuous-time Markov chain acting on occupation vectors. On the space `𝒴` of symmetric
matrices with zero column sums, the Lyapunov operator `C ↦ L C + C Lᵀ` maps `𝒴` into itself.
If the kernel of `L` is one-dimensional and contains a nonzero nonnegative vector, this operator
is a bijection of `𝒴`: for every `F ∈ 𝒴` the equation `L C + C Lᵀ = F` has exactly one solution
`C ∈ 𝒴` (Lemma 1 of Schmidt, Galán and Thomas). If moreover `L` is diagonalizable over `ℝ`, that
solution is `C = -∫₀^∞ e^{tL} F (e^{tL})ᵀ dt`, entrywise.

## Main definitions

* `ProbabilityTheory.symmZeroColSum ι`: the subspace `𝒴` of symmetric real `ι × ι` matrices
  whose columns sum to `0`.

## Main results

* `ProbabilityTheory.existsUnique_lyapunov_mem_symmZeroColSum`: Lemma 1, existence and
  uniqueness of the solution in `𝒴`.
* `ProbabilityTheory.lyapunov_solution_eq_neg_integral`: the integral formula for the solution
  when `L = V diag(d) V⁻¹`.

## References

* [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance for
  Markov chains with timescale separation* (Results, Definition 1 and Lemma 1; Methods, Proof of
  Lemma 1)][schmidt2018stochastic]
-/

@[expose] public section

open Finset Matrix

namespace ProbabilityTheory

/-- **Symmetric matrices with zero column sums.** For a finite index set $\iota$, the real
subspace $\mathcal{Y}$ of the $\iota \times \iota$ real matrices $C$ with $C^\top = C$ and
$\sum_i C_{ij} = 0$ for every $j$.

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Definition 1)][schmidt2018stochastic]. -/
def symmZeroColSum (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {C | Cᵀ = C ∧ ∀ j, ∑ i, C i j = 0}
  add_mem' := fun {A B} hA hB => by
    refine ⟨by rw [transpose_add, hA.1, hB.1], fun j => ?_⟩
    rw [show ∑ i, (A + B) i j = ∑ i, A i j + ∑ i, B i j from sum_add_distrib, hA.2 j, hB.2 j,
      add_zero]
  zero_mem' := ⟨transpose_zero, fun j => by simp⟩
  smul_mem' := fun c A hA => by
    refine ⟨by rw [transpose_smul, hA.1], fun j => ?_⟩
    rw [show ∑ i, (c • A) i j = c * ∑ i, A i j by simp [mul_sum], hA.2 j, mul_zero]

variable {ι : Type*} [Fintype ι]

theorem mem_symmZeroColSum {C : Matrix ι ι ℝ} :
    C ∈ symmZeroColSum ι ↔ Cᵀ = C ∧ ∀ j, ∑ i, C i j = 0 :=
  Iff.rfl

/-- The Lyapunov operator maps `𝒴` into itself when the columns of `L` sum to zero. -/
private theorem lyapunov_mem {L : Matrix ι ι ℝ} (hcol : ∀ j, ∑ i, L i j = 0) {C : Matrix ι ι ℝ}
    (hC : C ∈ symmZeroColSum ι) : L * C + C * Lᵀ ∈ symmZeroColSum ι := by
  obtain ⟨hs, hc⟩ := hC
  refine ⟨?_, fun j => ?_⟩
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hs, add_comm]
  · have h1 : ∑ i, (L * C) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp [← sum_mul, hcol]
    have h2 : ∑ i, (C * Lᵀ) i j = 0 := by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [sum_comm]
      simp [← sum_mul, hc]
    calc ∑ i, (L * C + C * Lᵀ) i j = ∑ i, (L * C) i j + ∑ i, (C * Lᵀ) i j := by
          simp only [Matrix.add_apply, sum_add_distrib]
      _ = 0 := by rw [h1, h2, add_zero]

/-- A weighted Dirichlet identity: for `L v = 0` and zero column sums of `L`,
`∑_{i,k} L i k v k (a i - a k)² = -2 ∑_{i,k} L i k v k a i a k`. -/
private theorem sum_sq_sub_eq {L : Matrix ι ι ℝ} (hcol : ∀ j, ∑ i, L i j = 0) {v : ι → ℝ}
    (hv : L *ᵥ v = 0) (a : ι → ℝ) :
    ∑ i, ∑ k, L i k * v k * (a i - a k) ^ 2 = -2 * ∑ i, ∑ k, L i k * v k * a i * a k := by
  have h1 : ∑ i, ∑ k, L i k * v k * a i ^ 2 = 0 := by
    have hrow : ∀ i, ∑ k, L i k * v k = 0 := fun i => by
      simpa [mulVec, dotProduct] using congrFun hv i
    simp [← sum_mul, hrow]
  have h2 : ∑ i, ∑ k, L i k * v k * a k ^ 2 = 0 := by
    rw [sum_comm]
    have : ∀ k, ∑ i, L i k * v k * a k ^ 2 = (∑ i, L i k) * (v k * a k ^ 2) := fun k => by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp [this, hcol]
  have e : ∀ i k, L i k * v k * (a i - a k) ^ 2 =
      L i k * v k * a i ^ 2 + L i k * v k * a k ^ 2 - 2 * (L i k * v k * a i * a k) :=
    fun i k => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2]
  ring

/- Proof of injectivity (the source proves uniqueness from the shape of the kernel, and existence
by the Fredholm alternative together with an integral formula valid under detailed balance; the
argument here works without detailed balance). If `L C + C Lᵀ = 0` with `C ∈ 𝒴`, write
`P = L + c 1` with `c ≥ 0` large enough that `P` has nonnegative entries (uniformization); the
triangle inequality shows that `L |C| + |C| Lᵀ` has nonnegative entries, so the row sums of `|C|`
form a nonnegative vector in `ker L`, a multiple of the null vector `v`. Hence `C` vanishes on the
rows and columns where `v` vanishes. With `U i j = C i j / (v i v j)`, the energy
`∑ U i j (L C) i j` is zero because `L C` is antisymmetric and `U` symmetric, and it equals
`-½ ∑_j v j ∑_{i,k} L i k v k (U i j - U k j)²`, a sum of nonpositive terms. So `U · j` is constant
along every edge of positive weight, every column of `C` lies in `ker L`, and the zero column sums
force `C = 0`. Surjectivity follows because `𝒴` is finite-dimensional. -/

/-- Injectivity of the Lyapunov operator on `𝒴` (the uniqueness half of Lemma 1). -/
private theorem eq_zero_of_lyapunov_eq_zero {L : Matrix ι ι ℝ} (hL : IsRateMatrix Lᵀ)
    (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1) {v : ι → ℝ} (hv : L *ᵥ v = 0)
    (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {C : Matrix ι ι ℝ} (hC : C ∈ symmZeroColSum ι)
    (h : L * C + C * Lᵀ = 0) : C = 0 := by
  classical
  obtain ⟨hs, hc⟩ := hC
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j => by simpa [transpose_apply] using hL.sum_row j
  have hoff : ∀ i k, i ≠ k → 0 ≤ L i k := fun i k hik => by
    simpa [transpose_apply] using hL.nonneg_of_ne hik.symm
  have hsymm : ∀ i j, C i j = C j i := fun i j => by
    rw [← transpose_apply C j i, hs]
  -- every vector of `ker L` is a multiple of `v`
  have hspan : ∀ w : ι → ℝ, L *ᵥ w = 0 → ∃ a : ℝ, a • v = w := by
    intro w hw
    have hv' : (⟨v, by simpa using hv⟩ : LinearMap.ker L.mulVecLin) ≠ 0 := fun h0 =>
      hv0 (congrArg Subtype.val h0)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv').1 hker ⟨w, by simpa using hw⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have hvsum : 0 < ∑ i, v i := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hv0 (funext hne)
    exact lt_of_lt_of_le (lt_of_le_of_ne (hvnn i) (Ne.symm hi))
      (single_le_sum (fun j _ => hvnn j) (mem_univ i))
  -- Step 1: the row sums of `|C|` lie in `ker L`.
  obtain ⟨c, hc0, hP⟩ := hL.exists_add_smul_one_nonneg
  set P : Matrix ι ι ℝ := L + c • (1 : Matrix ι ι ℝ) with hPdef
  have hPnn : ∀ a b, 0 ≤ P a b := fun a b => by
    have := hP b a
    rw [Matrix.add_apply, transpose_apply, Matrix.smul_apply] at this
    rw [hPdef, Matrix.add_apply, Matrix.smul_apply]
    by_cases hab : a = b
    · subst hab; simpa using this
    · simpa [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)] using this
  set D : Matrix ι ι ℝ := Matrix.of fun i j => |C i j| with hDdef
  have hPl : ∀ X : Matrix ι ι ℝ, P * X = L * X + c • X := fun X => by
    rw [hPdef, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hPr : ∀ X : Matrix ι ι ℝ, X * Pᵀ = X * Lᵀ + c • X := fun X => by
    rw [hPdef, transpose_add, transpose_smul, transpose_one, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one]
  have hsplit : ∀ X : Matrix ι ι ℝ, P * X + X * Pᵀ = (L * X + X * Lᵀ) + (2 * c) • X := fun X => by
    rw [hPl, hPr, two_mul, add_smul]
    abel
  have hPC : P * C + C * Pᵀ = (2 * c) • C := by rw [hsplit, h, zero_add]
  have hPD : P * D + D * Pᵀ = (L * D + D * Lᵀ) + (2 * c) • D := hsplit D
  have key : ∀ i j, 0 ≤ (L * D + D * Lᵀ) i j := by
    intro i j
    have tri : |(P * C + C * Pᵀ) i j| ≤ (P * D + D * Pᵀ) i j := by
      rw [Matrix.add_apply, Matrix.add_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
        rw [abs_mul, abs_of_nonneg (hPnn i k)]
        rfl
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
        rw [abs_mul, transpose_apply, abs_of_nonneg (hPnn j k)]
        rfl
    rw [hPC, hPD] at tri
    have h2c : (0 : ℝ) ≤ 2 * c := by positivity
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, abs_mul, abs_of_nonneg h2c] at tri
    have hDij : D i j = |C i j| := rfl
    rw [hDij] at tri
    rw [Matrix.add_apply]
    linarith
  set r : ι → ℝ := D *ᵥ 1 with hrdef
  have hLr_eq : L *ᵥ r = (L * D + D * Lᵀ) *ᵥ 1 := by
    have hz : (D * Lᵀ) *ᵥ (1 : ι → ℝ) = 0 := by
      rw [← mulVec_mulVec, hL.mulVec_one, mulVec_zero]
    rw [hrdef, mulVec_mulVec, add_mulVec, hz, add_zero]
  have hLr_nn : ∀ i, 0 ≤ (L *ᵥ r) i := fun i => by
    rw [hLr_eq]
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    exact sum_nonneg fun j _ => key i j
  have hLr_sum : ∑ i, (L *ᵥ r) i = 0 := by
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    simp [← sum_mul, hcol]
  have hLr : L *ᵥ r = 0 := funext fun i =>
    (sum_eq_zero_iff_of_nonneg (fun i _ => hLr_nn i)).1 hLr_sum i (mem_univ i)
  -- Step 2: `C` vanishes on the rows and columns where `v` vanishes.
  obtain ⟨a, ha⟩ := hspan r hLr
  have hrow : ∀ i, v i = 0 → ∀ j, C i j = 0 := by
    intro i hvi j
    have hri : r i = 0 := by rw [← ha]; simp [hvi]
    have hsum : ∑ j, |C i j| = 0 := by simpa [hrdef, hDdef, mulVec, dotProduct] using hri
    exact abs_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (C i j))).1 hsum j (mem_univ j))
  have hcolz : ∀ j, v j = 0 → ∀ i, C i j = 0 := fun j hvj i => by
    rw [hsymm]; exact hrow j hvj i
  -- Step 3: the energy argument.
  set U : Matrix ι ι ℝ := Matrix.of fun i j => C i j / (v i * v j) with hUdef
  have hCU : ∀ i j, C i j = v i * v j * U i j := by
    intro i j
    by_cases hij : v i * v j = 0
    · rcases mul_eq_zero.1 hij with hi | hj
      · simp [hrow i hi j, hi]
      · simp [hcolz j hj i, hj]
    · simp only [hUdef, of_apply]
      exact (mul_div_cancel₀ (C i j) hij).symm
  have hUsymm : ∀ i j, U j i = U i j := fun i j => by
    simp only [hUdef, of_apply, hsymm j i, mul_comm (v j)]
  have hW : ∀ i j, (L * C) j i = -(L * C) i j := by
    intro i j
    have h1 : (L * C + C * Lᵀ) i j = 0 := by rw [h]; rfl
    have h2 : (C * Lᵀ) i j = (L * C) j i := by
      simp only [Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun k _ => by rw [hsymm i k, mul_comm]
    rw [Matrix.add_apply, h2] at h1
    linarith
  set S : ℝ := ∑ i, ∑ j, U i j * (L * C) i j with hSdef
  have hS0 : S = 0 := by
    have hneg : S = -S := by
      calc S = ∑ i, ∑ j, U j i * (L * C) j i := by rw [hSdef, sum_comm]
        _ = -S := by
          rw [hSdef, ← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun j _ => by rw [hUsymm, hW]; ring
    linarith
  -- the weight of the squared differences in column `j`
  set Q : ι → ℝ := fun j => ∑ i, ∑ k, L i k * v k * (U i j - U k j) ^ 2 with hQdef
  have hterm_nn : ∀ i k j, 0 ≤ L i k * v k * (U i j - U k j) ^ 2 := by
    intro i k j
    by_cases hik : i = k
    · subst hik; simp
    · exact mul_nonneg (mul_nonneg (hoff i k hik) (hvnn k)) (sq_nonneg _)
  have hQnn : ∀ j, 0 ≤ Q j := fun j => sum_nonneg fun i _ => sum_nonneg fun k _ => hterm_nn i k j
  have hSQ : S = -(1 / 2) * ∑ j, v j * Q j := by
    have hLC : ∀ i j, (L * C) i j = v j * ∑ k, L i k * v k * U k j := by
      intro i j
      simp only [Matrix.mul_apply, mul_sum]
      exact sum_congr rfl fun k _ => by rw [hCU k j]; ring
    have hcolQ : ∀ j, ∑ i, U i j * (L * C) i j = -(1 / 2) * (v j * Q j) := by
      intro j
      have hd : ∑ i, ∑ k, L i k * v k * (U i j - U k j) ^ 2 =
          -2 * ∑ i, ∑ k, L i k * v k * U i j * U k j := sum_sq_sub_eq hcol hv (fun i => U i j)
      have e : ∑ i, U i j * (L * C) i j = v j * ∑ i, ∑ k, L i k * v k * U i j * U k j := by
        simp only [hLC, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      rw [e, hQdef]
      simp only
      rw [hd]
      ring
    rw [hSdef, sum_comm]
    simp only [hcolQ, ← mul_sum]
  have hvQ : ∀ j, v j * Q j = 0 := by
    have hsum : ∑ j, v j * Q j = 0 := by
      have := hSQ; rw [hS0] at this; linarith
    exact fun j => (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hvnn j) (hQnn j))).1 hsum j
      (mem_univ j)
  -- Step 4: `L C = 0`.
  have hLC0 : ∀ i j, (L * C) i j = 0 := by
    intro i j
    by_cases hvj : v j = 0
    · simp only [Matrix.mul_apply]
      exact sum_eq_zero fun k _ => by rw [hcolz j hvj k, mul_zero]
    · have hQj : Q j = 0 := by
        rcases mul_eq_zero.1 (hvQ j) with h0 | h0
        · exact absurd h0 hvj
        · exact h0
      have hterm : ∀ i k, L i k * v k * (U i j - U k j) ^ 2 = 0 := fun i k =>
        (sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn i k j)).1
          ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun k _ => hterm_nn i k j)).1 hQj i
            (mem_univ i)) k (mem_univ k)
      have hrep : ∀ k, L i k * C k j = v j * U i j * (L i k * v k) := by
        intro k
        rw [hCU k j]
        by_cases hz : L i k * v k = 0
        · have : L i k * (v k * v j * U k j) = (L i k * v k) * (v j * U k j) := by ring
          rw [this, hz]; ring
        · have hsq : (U i j - U k j) ^ 2 = 0 := by
            rcases mul_eq_zero.1 (hterm i k) with h0 | h0
            · exact absurd h0 hz
            · exact h0
          have hUk : U k j = U i j := by
            have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
            linarith
          rw [hUk]; ring
      simp only [Matrix.mul_apply, hrep, ← mul_sum]
      have hrowv : ∑ k, L i k * v k = 0 := by simpa [mulVec, dotProduct] using congrFun hv i
      rw [hrowv, mul_zero]
  -- Step 5: every column of `C` lies in `ker L`, hence vanishes.
  ext i j
  obtain ⟨b, hb⟩ := hspan (fun i => C i j) (funext fun i => by
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hLC0 i j)
  have hb0 : b = 0 := by
    have hsumj : ∑ i, C i j = b * ∑ i, v i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simpa using (congrFun hb i).symm
    rw [hc j] at hsumj
    rcases mul_eq_zero.1 hsumj.symm with h0 | h0
    · exact h0
    · exact absurd h0 hvsum.ne'
  have hCij : C i j = b * v i := by simpa using (congrFun hb i).symm
  rw [hCij, hb0, zero_mul]
  rfl

/-- **Lyapunov equation on symmetric matrices with zero column sums.** Let $L$ be a real
$\iota \times \iota$ matrix, $\iota$ finite, with $L_{ij} \geq 0$ for $i \neq j$ and
$\sum_i L_{ij} = 0$ for every $j$ (that is, $L^\top$ is a rate matrix), whose kernel is
one-dimensional and contains a nonzero vector $v$ with $v_i \geq 0$ for every $i$.
Then for every $F \in \mathcal{Y}$, the space of symmetric real $\iota \times \iota$ matrices
whose columns sum to $0$, the Lyapunov equation $L C + C L^\top = F$ has exactly one solution
$C \in \mathcal{Y}$.

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Lemma 1, Eq. 27)][schmidt2018stochastic]. -/
theorem existsUnique_lyapunov_mem_symmZeroColSum {L : Matrix ι ι ℝ} (hL : IsRateMatrix Lᵀ)
    (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1) {v : ι → ℝ} (hv : L *ᵥ v = 0)
    (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {F : Matrix ι ι ℝ} (hF : F ∈ symmZeroColSum ι) :
    ∃! C, C ∈ symmZeroColSum ι ∧ L * C + C * Lᵀ = F := by
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j => by simpa [transpose_apply] using hL.sum_row j
  let A : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun C => L * C + C * Lᵀ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun a X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  let T : symmZeroColSum ι →ₗ[ℝ] symmZeroColSum ι := A.restrict fun C hC => lyapunov_mem hcol hC
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro C hC
    exact Subtype.ext (eq_zero_of_lyapunov_eq_zero hL hker hv hv0 hvnn C.2
      (congrArg Subtype.val hC))
  obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨F, hF⟩
  have hCF : L * C.1 + C.1 * Lᵀ = F := congrArg Subtype.val hC
  refine ⟨C.1, ⟨C.2, hCF⟩, fun C' hC' => ?_⟩
  have hd : C' - C.1 ∈ symmZeroColSum ι := sub_mem hC'.1 C.2
  have he : L * (C' - C.1) + (C' - C.1) * Lᵀ = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have := hC'.2
    rw [← hCF] at this
    rw [sub_add_sub_comm, ← this]
    abel
  exact sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero hL hker hv hv0 hvnn hd he)

/- Proof of the integral formula. With `M = V⁻¹ F V⁻ᵀ`, Gershgorin's theorem for `Lᵀ` gives
`d a ≤ 0`, and a row of `V⁻¹` with `d a = 0` is a left null vector of `L`, hence a multiple of the
all-ones vector, so `M a b = 0` unless `d a < 0` and `d b < 0`. Entrywise, `e^{tL} F (e^{tL})ᵀ` is
the finite sum `∑_{a,b} V i a M a b V j b e^{(d a + d b) t}`, whose integral over `(0, ∞)` is
`-(V N Vᵀ) i j` with `N a b = M a b / (d a + d b)`; the matrix `V N Vᵀ` lies in `𝒴` and solves the
equation, so it is `C` by uniqueness. No decay estimate for the exponential is needed. -/

/-- **Integral formula for the Lyapunov solution on symmetric zero-sum matrices.** Let $L$ be a
real $\iota \times \iota$ matrix, $\iota$ finite, with $L_{ij} \geq 0$ for $i \neq j$ and
$\sum_i L_{ij} = 0$ for every $j$, whose kernel is one-dimensional and contains a nonzero vector
$v$ with $v_i \geq 0$ for every $i$, and suppose that $L = V \operatorname{diag}(d) V^{-1}$ for an
invertible real matrix $V$ and a real vector $d$. Let $F$ and $C$ be symmetric real
$\iota \times \iota$ matrices whose columns sum to $0$, with $L C + C L^\top = F$. Then for all
$i, j$ the function $t \mapsto \bigl(e^{tL} F (e^{tL})^\top\bigr)_{ij}$ is integrable on
$(0, \infty)$, and

$$C_{ij} = -\int_0^\infty \bigl(e^{tL} F (e^{tL})^\top\bigr)_{ij}\,dt.$$

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Theorem 1, Eqs. 30–31, and its
proof)][schmidt2018stochastic], where the formula is stated for $F = -B B^\top$, with $B$ the noise
matrix of a first-order transition network, and an $L$ satisfying detailed balance with a real
biorthogonal eigenbasis (Methods, Notation, Eqs. 33–36). -/
theorem lyapunov_solution_eq_neg_integral [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsRateMatrix Lᵀ) (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1)
    {v : ι → ℝ} (hv : L *ᵥ v = 0) (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {V : Matrix ι ι ℝ}
    {d : ι → ℝ} (hV : IsUnit V) (hLV : L = V * diagonal d * V⁻¹) {F C : Matrix ι ι ℝ}
    (hF : F ∈ symmZeroColSum ι) (hC : C ∈ symmZeroColSum ι) (hCF : L * C + C * Lᵀ = F)
    (i j : ι) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ => (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j)
        (Set.Ioi 0) ∧
      C i j = -∫ t in Set.Ioi (0 : ℝ),
        (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j := by
  classical
  obtain ⟨hFs, hFc⟩ := hF
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hVW : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j => by simpa [transpose_apply] using hL.sum_row j
  have hLVd : L * V = V * diagonal d := by
    rw [hLV, Matrix.mul_assoc (V * diagonal d) V⁻¹ V, hWV, Matrix.mul_one]
  have hWL : V⁻¹ * L = diagonal d * V⁻¹ := by
    rw [hLV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWV, Matrix.one_mul]
  -- each row of `V⁻¹` is a left eigenvector of `L`
  have hrowW : ∀ a, (fun k => V⁻¹ a k) ≠ 0 := by
    intro a h
    have h1 := congrFun (congrFun hWV a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∀ k, V⁻¹ a k = 0 := fun k => congrFun h k
    simp [h0] at h1
  have hleft : ∀ a, Lᵀ *ᵥ (fun k => V⁻¹ a k) = d a • (fun k => V⁻¹ a k) := by
    intro a
    ext k
    have h1 := congrFun (congrFun hWL a) k
    rw [Matrix.mul_apply, diagonal_mul] at h1
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h1]
    exact sum_congr rfl fun l _ => mul_comm _ _
  -- the eigenvalues are nonpositive (Gershgorin's theorem for `Lᵀ`)
  have hdle : ∀ a, d a ≤ 0 := by
    intro a
    have hev : Module.End.HasEigenvalue (Matrix.toLin' Lᵀ) (d a) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun k => V⁻¹ a k) ⟨?_, hrowW a⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hleft a
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
    rw [Metric.mem_closedBall, Real.dist_eq] at hk
    have hsum : ∑ l ∈ univ.erase k, ‖Lᵀ k l‖ = -Lᵀ k k := by
      rw [hL.diag_eq k, neg_neg]
      exact sum_congr rfl fun l hl => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hL.nonneg_of_ne (ne_of_mem_erase hl).symm)]
    rw [hsum] at hk
    have := (abs_le.1 hk).2
    linarith
  -- the kernel of `Lᵀ` is spanned by the all-ones vector
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (funext fun i => (h.false i).elim)
  have hkerT : ∀ w : ι → ℝ, Lᵀ *ᵥ w = 0 → ∃ c : ℝ, c • (1 : ι → ℝ) = w := by
    have hfin : Module.finrank ℝ (LinearMap.ker Lᵀ.mulVecLin) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker Lᵀ.mulVecLin
      have hr := Matrix.rank_transpose L
      rw [Matrix.finrank_range_mulVecLin] at h1 h2
      omega
    have hone : (⟨1, LinearMap.mem_ker.2 hL.mulVec_one⟩ : LinearMap.ker Lᵀ.mulVecLin) ≠ 0 := by
      intro h
      obtain ⟨i⟩ := hne
      simpa using congrFun (congrArg Subtype.val h) i
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hone).1 hfin ⟨w, LinearMap.mem_ker.2 hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  -- the matrix `M = V⁻¹ F V⁻ᵀ` vanishes on rows and columns of zero eigenvalues
  set M : Matrix ι ι ℝ := V⁻¹ * F * (V⁻¹)ᵀ with hMdef
  have hMsymm : ∀ a b, M b a = M a b := by
    intro a b
    have h : Mᵀ = M := by
      rw [hMdef, transpose_mul, transpose_mul, transpose_transpose, hFs, Matrix.mul_assoc]
    rw [← transpose_apply M a b, h]
  have hMzero : ∀ a b, d a = 0 → M a b = 0 := by
    intro a b hda
    have hw : Lᵀ *ᵥ (fun k => V⁻¹ a k) = 0 := by rw [hleft a, hda, zero_smul]
    obtain ⟨c, hc⟩ := hkerT _ hw
    have hk : ∀ k, V⁻¹ a k = c := fun k => by simpa using (congrFun hc k).symm
    have e : M a b = ∑ l, (∑ k, V⁻¹ a k * F k l) * (V⁻¹)ᵀ l b := by
      simp only [hMdef, Matrix.mul_apply]
    rw [e]
    refine sum_eq_zero fun l _ => ?_
    simp only [hk, ← mul_sum, hFc l, mul_zero, zero_mul]
  have hdneg : ∀ a b, M a b ≠ 0 → d a < 0 := fun a b h =>
    lt_of_le_of_ne (hdle a) fun h0 => h (hMzero a b h0)
  have hdneg' : ∀ a b, M a b ≠ 0 → d b < 0 := fun a b h =>
    hdneg b a (by rwa [hMsymm a b])
  -- the columns of `V` with nonzero eigenvalue sum to zero
  have hVsum : ∀ a, d a ≠ 0 → ∑ i, V i a = 0 := by
    intro a ha
    have h1 : ∑ i, (L * V) i a = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp [← sum_mul, hcol]
    rw [hLVd] at h1
    simp only [mul_diagonal, ← sum_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h ha
  -- the candidate solution `V N Vᵀ`
  set N : Matrix ι ι ℝ := Matrix.of fun a b => M a b / (d a + d b) with hNdef
  have hNsymm : Nᵀ = N := by
    ext a b
    simp only [hNdef, transpose_apply, of_apply, hMsymm a b, add_comm (d b)]
  have hDN : diagonal d * N + N * diagonal d = M := by
    ext a b
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
    simp only [hNdef, of_apply]
    by_cases hM : M a b = 0
    · simp [hM]
    · have hs : d a + d b ≠ 0 := by
        have := hdneg a b hM
        have := hdneg' a b hM
        linarith
      field_simp
  set C' : Matrix ι ι ℝ := V * N * Vᵀ with hC'def
  have hVL : Vᵀ * Lᵀ = diagonal d * Vᵀ := by
    rw [← transpose_mul, hLVd, transpose_mul, diagonal_transpose]
  have hC'eq : L * C' + C' * Lᵀ = F := by
    have e1 : L * (V * N * Vᵀ) = V * (diagonal d * N) * Vᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLVd, Matrix.mul_assoc V (diagonal d) N]
    have e2 : V * N * Vᵀ * Lᵀ = V * (N * diagonal d) * Vᵀ := by
      rw [Matrix.mul_assoc (V * N), hVL, ← Matrix.mul_assoc, Matrix.mul_assoc V N]
    rw [hC'def, e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hDN, hMdef, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVW, Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, hVW,
      transpose_one, Matrix.mul_one]
  have hC'mem : C' ∈ symmZeroColSum ι := by
    refine ⟨?_, fun b => ?_⟩
    · rw [hC'def, transpose_mul, transpose_mul, transpose_transpose, hNsymm, Matrix.mul_assoc]
    · have e : ∑ i, C' i b = ∑ a, (∑ i, V i a) * (N * Vᵀ) a b := by
        have hx : ∀ x, C' x b = ∑ a, V x a * (N * Vᵀ) a b := fun x => by
          rw [hC'def, Matrix.mul_assoc, Matrix.mul_apply]
        simp only [hx]
        rw [sum_comm]
        simp only [sum_mul]
      rw [e]
      refine sum_eq_zero fun a _ => ?_
      by_cases hda : d a = 0
      · have h0 : (N * Vᵀ) a b = 0 := by
          simp [Matrix.mul_apply, hNdef, hMzero a _ hda]
        rw [h0, mul_zero]
      · rw [hVsum a hda, zero_mul]
  have hCC' : C = C' :=
    (existsUnique_lyapunov_mem_symmZeroColSum hL hker hv hv0 hvnn ⟨hFs, hFc⟩).unique ⟨hC, hCF⟩
      ⟨hC'mem, hC'eq⟩
  -- the exponential in the eigenbasis
  have hexp : ∀ t : ℝ,
      NormedSpace.exp (t • L) = V * diagonal (fun a => Real.exp (t * d a)) * V⁻¹ := by
    intro t
    have e : t • L = V * diagonal (t • d) * V⁻¹ := by
      rw [hLV, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, Matrix.exp_conj V _ hV, Matrix.exp_diagonal, Pi.exp_def]
    simp only [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  have hconj : ∀ (X : Matrix ι ι ℝ) (i j : ι),
      (V * X * Vᵀ) i j = ∑ a, ∑ b, V i a * X a b * V j b := by
    intro X i j
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
    rw [sum_comm]
  have hentry : ∀ t : ℝ,
      (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j =
        ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) := by
    intro t
    rw [hexp t]
    set E : Matrix ι ι ℝ := diagonal (fun a => Real.exp (t * d a)) with hEdef
    have e : V * E * V⁻¹ * F * (V * E * V⁻¹)ᵀ = V * (E * M * E) * Vᵀ := by
      rw [transpose_mul, transpose_mul, hEdef, diagonal_transpose, hMdef]
      simp only [Matrix.mul_assoc]
    have hEME : ∀ a b, (E * M * E) a b = Real.exp (t * d a) * M a b * Real.exp (t * d b) := by
      intro a b
      rw [hEdef, mul_diagonal, diagonal_mul]
    rw [e, hconj]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hEME, add_mul, Real.exp_add, mul_comm (d a) t, mul_comm (d b) t]
    ring
  have hterm : ∀ a b,
      MeasureTheory.IntegrableOn
          (fun t : ℝ => V i a * M a b * V j b * Real.exp ((d a + d b) * t)) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), V i a * M a b * V j b * Real.exp ((d a + d b) * t) =
          -(V i a * N a b * V j b) := by
    intro a b
    by_cases hM : M a b = 0
    · simp [hM, hNdef]
    · have hs : d a + d b < 0 := by
        have := hdneg a b hM
        have := hdneg' a b hM
        linarith
      refine ⟨(integrableOn_exp_mul_Ioi hs 0).const_mul _, ?_⟩
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hs 0]
      simp only [hNdef, of_apply, mul_zero, Real.exp_zero]
      field_simp
  have hfun : (fun t : ℝ => (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j) =
      fun t => ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) := funext hentry
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t))
      (Set.Ioi 0) :=
    MeasureTheory.integrable_finsetSum _ fun a _ =>
      MeasureTheory.integrable_finsetSum _ fun b _ => (hterm a b).1
  refine ⟨hfun ▸ hint, ?_⟩
  rw [hfun, MeasureTheory.integral_finsetSum _ fun a _ =>
    MeasureTheory.integrable_finsetSum _ fun b _ => (hterm a b).1]
  have hinner : ∀ a, ∫ t in Set.Ioi (0 : ℝ),
      ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) = ∑ b, -(V i a * N a b * V j b) := by
    intro a
    rw [MeasureTheory.integral_finsetSum _ fun b _ => (hterm a b).1]
    exact sum_congr rfl fun b _ => (hterm a b).2
  simp only [hinner, sum_neg_distrib, neg_neg]
  rw [hCC', hC'def, hconj]

end ProbabilityTheory
