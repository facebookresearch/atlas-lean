/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A unitary lift of Birkhoff rays and counter-rays

Let $D$ be the diagonal part of a robust complex Hadamard matrix $H$. The two-by-two principal
blocks imply $HD^*+DH^*=2I$, so scaling the diagonal and off-diagonal separately gives an
explicit unitary with two prescribed entry magnitudes. Multiplication on the right by a
permutation matrix puts the first magnitude in the desired positions.
-/

open Matrix

namespace Matrix

/-- **A complex Hadamard matrix all of whose principal two-by-two blocks are Hadamard.**

In addition to $HH^*=nI$ and $|H_{ij}|=1$ for all entries, require the submatrix on rows and
columns $i,j$ to be a complex Hadamard matrix for every $i\ne j$. The row and column indices
of each block are the same pair; the condition is not imposed on arbitrary two-by-two minors.

Source: G. Rajchel, A. Gąsiorowski and K. Życzkowski, *Robust Hadamard matrices, unistochastic
rays in Birkhoff polytope and equi-entangled bases in composite spaces*, Mathematics in
Computer Science 12 (2018), 473–490, [DOI](https://doi.org/10.1007/s11786-018-0384-y), read in
[arXiv:1804.10715v2, Definitions 2.1–2.2, p. 2](https://arxiv.org/pdf/1804.10715v2#page=2). -/
@[expose] public def IsRobustHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHadamard ∧ ∀ i j : Fin n, i ≠ j → (H.submatrix ![i, j] ![i, j]).IsHadamard

namespace RobustHadamard

/-- **Explicit two-weight lift toward a permutation corner of the Birkhoff polytope.**

For $D=\operatorname{diag}(H_{11},\ldots,H_{nn})$, $b=(1-\alpha)/n$ and $a=\alpha+b$,
return $(\sqrt a\,D+\sqrt b\,(H-D))P$, where $P$ is the matrix of the given permutation.

Source: G. Rajchel, A. Gąsiorowski and K. Życzkowski, *Robust Hadamard matrices, unistochastic
rays in Birkhoff polytope and equi-entangled bases in composite spaces*, Mathematics in
Computer Science 12 (2018), 473–490, [DOI](https://doi.org/10.1007/s11786-018-0384-y), read in
[arXiv:1804.10715v2](https://arxiv.org/pdf/1804.10715v2#page=6), (3.4), p. 6, and the proof
of Lemma 3.6, p. 7.
The displayed construction there is for the identity permutation; the right factor $P$ for a
general permutation is added here. -/
@[expose] public noncomputable def rayLift {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let D := diagonal H.diag
  let b := (1 - α) / (n : ℝ)
  ((Real.sqrt (α + b) : ℂ) • D + (Real.sqrt b : ℂ) • (H - D)) * σ.permMatrix ℂ

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private noncomputable def D {n : ℕ} (H : Mat n) : Mat n := diagonal H.diag
private noncomputable def liftBase {n : ℕ} (H : Mat n) (a b : ℝ) : Mat n :=
  (Real.sqrt a : ℂ) • D H + (Real.sqrt b : ℂ) • (H - D H)
private noncomputable def off (n : ℕ) (α : ℝ) : ℝ := (1 - α) / (n : ℝ)
private noncomputable def on (n : ℕ) (α : ℝ) : ℝ := α + off n α

private lemma rayLift_eq {n : ℕ} (H : Mat n) (σ : Equiv.Perm (Fin n)) (α : ℝ) :
    rayLift H σ α = liftBase H (on n α) (off n α) * σ.permMatrix ℂ := rfl

section

variable {n : ℕ} {H : Mat n}

/- The diagonal entries of a robust Hadamard matrix form a unitary diagonal matrix. -/
private theorem diag_mul_star (h : H.IsRobustHadamard) : D H * (D H)ᴴ = 1 := by
  rw [D, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg diagonal
  funext i
  exact Unitary.mul_star_self_of_mem (h.1.apply_mem i i)

/- Distinct rows cancel in the mixed Gram sum by orthogonality of their principal block. -/
private theorem cross (h : H.IsRobustHadamard) : H * (D H)ᴴ + D H * Hᴴ = (2 : ℂ) • 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, D, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply]
  change H i j * star (H j j) + H i i * star (H j i) = 2 * (1 : Mat n) i j
  by_cases hij : i = j
  · subst j
    rw [Unitary.mul_star_self_of_mem (h.1.apply_mem i i), Matrix.one_apply_eq]
    norm_num
  · rw [Matrix.one_apply_ne hij, mul_zero, add_comm]
    have hGram := (h.2 i j hij).mul_conjTranspose
    have h01 := congrArg (fun M : Mat 2 => M 0 1) hGram
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply_ne (by norm_num : (0 : Fin 2) ≠ 1), smul_zero] at h01
    exact h01

end

section

/- The normalized two-weight lift of a robust Hadamard matrix is unitary. -/
private theorem base_unitary {n : ℕ} {H : Mat n} (h : H.IsRobustHadamard) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + ((n : ℝ) - 1) * b = 1) :
    liftBase H a b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  let x : ℂ := Real.sqrt a
  let y : ℂ := Real.sqrt b
  have hx : star x = x := by simp [x]
  have hy : star y = y := by simp [y]
  have hxa : x ^ 2 = (a : ℂ) := by
    dsimp [x]
    exact_mod_cast Real.sq_sqrt ha
  have hyb : y ^ 2 = (b : ℂ) := by
    dsimp [y]
    exact_mod_cast Real.sq_sqrt hb
  have hab' : (a : ℂ) + ((n : ℂ) - 1) * b = 1 := by exact_mod_cast hab
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (x • D H + y • (H - D H)) * (x • D H + y • (H - D H))ᴴ = 1
  calc
    _ = (x - y) ^ 2 • (D H * (D H)ᴴ) +
          ((x - y) * y) • (H * (D H)ᴴ + D H * Hᴴ) + y ^ 2 • (H * Hᴴ) := by
      simp only [conjTranspose_add, conjTranspose_smul, hx, hy, conjTranspose_sub,
        add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub]
      module
    _ = ((x - y) ^ 2 + (x - y) * y * 2 + y ^ 2 * n) • (1 : Mat n) := by
      rw [diag_mul_star h, cross h, h.1.mul_conjTranspose, Fintype.card_fin]
      module
    _ = 1 := by
      have hc : (x - y) ^ 2 + (x - y) * y * 2 + y ^ 2 * n = 1 := by
        linear_combination hxa + ((n : ℂ) - 1) * hyb + hab'
      rw [hc, one_smul]

end

section

private theorem weight_facts (n : ℕ) (hn : 2 ≤ n) (α : ℝ)
    (hlo : -1 / ((n : ℝ) - 1) ≤ α) (hhi : α ≤ 1) :
    0 ≤ on n α ∧ 0 ≤ off n α ∧ on n α + ((n : ℝ) - 1) * off n α = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have h := (div_le_iff₀ hd).mp hlo
  refine ⟨?_, div_nonneg (by linarith) hp.le, ?_⟩
  · unfold on off
    calc
      0 ≤ (α * ((n : ℝ) - 1) + 1) / n := div_nonneg (by linarith) hp.le
      _ = _ := by field_simp; ring
  · unfold on off
    field_simp
    ring

private theorem liftBase_norm {n : ℕ} {H : Mat n} (h : H.IsRobustHadamard) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (i j : Fin n) : ‖liftBase H a b i j‖ ^ 2 = if i = j then a else b := by
  have hz : ‖H i j‖ = 1 := CStarRing.norm_of_mem_unitary (h.1.apply_mem i j)
  by_cases hij : i = j
  · subst j
    simp [liftBase, D, Matrix.diag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      hz, Real.sq_sqrt ha]
  · simp [liftBase, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hij, hz,
      Real.sq_sqrt hb]

end

section

variable {n : ℕ} {H : Mat n} (σ : Equiv.Perm (Fin n)) {α : ℝ}

/- Right multiplication by the permutation matrix preserves unitarity of the base lift. -/
private theorem liftRay_mem_unitaryGroup
    (hbase : liftBase H (on n α) (off n α) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    rayLift H σ α ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [rayLift_eq, PEquiv.mul_toMatrix_toPEquiv]
  exact (Matrix.submatrix_equiv_mem_unitary (e₁ := Equiv.refl _) (e₂ := σ.symm)).2 hbase

/- The on-weight moves from the diagonal to the positions `(i, σ i)`. -/
private theorem norm_liftRay_sq
    (habs : ∀ i j, ‖liftBase H (on n α) (off n α) i j‖ ^ 2 =
      if i = j then on n α else off n α) :
    ∀ i j, ‖rayLift H σ α i j‖ ^ 2 = α * (σ.permMatrix ℝ) i j + (1 - α) / (n : ℝ) := by
  intro i j
  rw [rayLift_eq, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq, habs,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  by_cases h : σ i = j <;> simp [σ.eq_symm_apply, h, on, off]

end

/-- **A robust complex Hadamard matrix gives unitary lifts of all rays and counter-rays.**

Suppose a robust complex Hadamard matrix of order $n\ge2$ is given. For every permutation
matrix $P$ and $-1/(n-1)\le\alpha\le1$, the matrix $\alpha P+(1-\alpha)J/n$ is
unistochastic: it is the entrywise squared magnitude of a unitary matrix. Here $J$ is the
all-ones matrix. The witness is `rayLift`, including the endpoints where one weight vanishes.

Source: G. Rajchel, A. Gąsiorowski and K. Życzkowski, *Robust Hadamard matrices, unistochastic
rays in Birkhoff polytope and equi-entangled bases in composite spaces*, Mathematics in
Computer Science 12 (2018), 473–490, [DOI](https://doi.org/10.1007/s11786-018-0384-y), read in
[arXiv:1804.10715v2](https://arxiv.org/pdf/1804.10715v2#page=6), Definitions 3.4–3.5 and
Lemma 3.6, pp. 6–7. Their proof constructs the unitary for the identity permutation; the
explicit witness for a general permutation is proved here. -/
public theorem unitary_lift {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℂ}
    (h : H.IsRobustHadamard) (σ : Equiv.Perm (Fin n)) {α : ℝ}
    (hlo : -1 / ((n : ℝ) - 1) ≤ α) (hhi : α ≤ 1) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, U.val = rayLift H σ α ∧
      ∀ i j, ‖U.val i j‖ ^ 2 = α * (σ.permMatrix ℝ) i j + (1 - α) / (n : ℝ) := by
  obtain ⟨ha, hb, hab⟩ := weight_facts n hn α hlo hhi
  have hu := base_unitary h ha hb hab
  exact ⟨⟨rayLift H σ α, liftRay_mem_unitaryGroup σ hu⟩, rfl,
    norm_liftRay_sq σ (liftBase_norm h ha hb)⟩

end RobustHadamard

end Matrix
