/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.GroupBasedMarkovEmbedding
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.LinearAlgebra.Matrix.DiagonalCentralizer
import MathlibExt.RingTheory.SuperAlgebra.Basic

/-!
# Embeddability of Kimura 3ST Markov matrices

The Kimura 3ST model of nucleotide substitution is the group-based model on the four states
$\mathbb Z_2 \times \mathbb Z_2$ in which every state has its own label: its matrices
$K(a, b, c, d)$ (`k3Matrix`) have the entry $a$, $b$, $c$ or $d$ in row $g$ and column $h$
according as $h - g$ is $(0,0)$, $(0,1)$, $(1,0)$ or $(1,1)$. The Hadamard matrix $S$
(`k3Hadamard`) diagonalizes all of them, with eigenvalues $a + b + c + d$, $x = a + b - c - d$,
$y = a - b + c - d$ and $z = a - b - c + d$ (`k3Matrix_diagonalization`).

For a K3 matrix $M$ whose rows sum to $1$, a real logarithm of K3 form exists exactly when
$x, y, z > 0$, and it is then the principal logarithm $S \operatorname{diag}(0, \log x, \log y,
\log z) S^{-1}$ (`k3Log`, `exists_k3Log_iff`). When $M$ is moreover Markov, it is the exponential
of a rate matrix of K3 form exactly when $x, y, z > 0$, $x \ge yz$, $y \ge xz$ and $z \ge xy$
(`isEmbeddable_id_k3Matrix_iff`).
When $M$ is Markov and $x$, $y$, $z$ are pairwise distinct, every real logarithm of $M$ is the
principal logarithm, embeddability, K3-embeddability and the inequalities agree, and the Markov
generator is unique (`log_eq_k3Log_of_pairwise_ne`).

## References

* [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
  matrices*][rocalacostena2019kimura]
-/

public section

namespace Domains.Biology.Phylogenetics.KimuraThreeST

open Matrix NormedSpace ProbabilityTheory MathlibExt.LinearAlgebra.GroupBasedModel

/-- **Kimura 3ST matrices.** For real numbers $a, b, c, d$, the Kimura 3ST matrix
$K(a, b, c, d)$ is the real matrix indexed by the states $\mathbb Z_2 \times \mathbb Z_2$ whose
entry in row $g$ and column $h$ is $a$, $b$, $c$ or $d$ according as $h - g$ is $(0,0)$, $(0,1)$,
$(1,0)$ or $(1,1)$. In the state order $(0,0), (0,1), (1,0), (1,1)$ it is
$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix}.$$

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Definition 2.3, with the nucleotides in the order A, G, C, T)][rocalacostena2019kimura].
-/
def k3Matrix (a b c d : ℝ) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
  (Matrix.circulant fun g => ![![a, b], ![c, d]] g.1 g.2)ᵀ

/-- **Kimura 3ST Markov matrices.** The matrix $K(a, b, c, d)$ is Markov (nonnegative entries,
rows summing to $1$) when $a, b, c, d \ge 0$ and $a + b + c + d = 1$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Definition 2.1 and Section 2.2)][rocalacostena2019kimura]. -/
def IsK3Markov (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1

/-- **The Hadamard matrix.** The real matrix $S$ indexed by $\mathbb Z_2 \times \mathbb Z_2$ with
entry $1$ or $-1$ in row $g$ and column $h$ according as $g_1 h_2 + g_2 h_1$ is $0$ or $1$ in
$\mathbb Z_2$. In the state order $(0,0), (0,1), (1,0), (1,1)$ its rows are $(1,1,1,1)$,
$(1,1,-1,-1)$, $(1,-1,1,-1)$ and $(1,-1,-1,1)$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Section 2.2, before Lemma 2.4)][rocalacostena2019kimura]. -/
def k3Hadamard : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
  Matrix.of fun g h => if g.1 * h.2 + g.2 * h.1 = 0 then 1 else -1

/-- **Eigenvalues of a Kimura 3ST matrix.** The function on $\mathbb Z_2 \times \mathbb Z_2$ with
values $a + b + c + d$, $x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$ at
$(0,0)$, $(0,1)$, $(1,0)$ and $(1,1)$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Lemma 2.4 and Equation (2))][rocalacostena2019kimura]. -/
def k3Eigen (a b c d : ℝ) : ZMod 2 × ZMod 2 → ℝ :=
  fun g => ![![a + b + c + d, a + b - c - d], ![a - b + c - d, a - b - c + d]] g.1 g.2

/-- **The principal logarithm of a Kimura 3ST Markov matrix.** For real numbers $a, b, c, d$, with
$x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$, the matrix
$\operatorname{Log} K(a, b, c, d) = S \operatorname{diag}(0, \log x, \log y, \log z)\, S^{-1}$,
where $S$ is the Hadamard matrix and the diagonal entries sit at $(0,0)$, $(0,1)$, $(1,0)$ and
$(1,1)$. When $a + b + c + d = 1$ and $x, y, z > 0$ it is the principal logarithm of
$K(a, b, c, d)$, the logarithm whose eigenvalues are the principal logarithms of the eigenvalues
$1, x, y, z$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Section 2.1 and Theorem 3.3 (i))][rocalacostena2019kimura]. -/
noncomputable def k3Log (a b c d : ℝ) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
  k3Hadamard * diagonal (fun g => ![![0, Real.log (a + b - c - d)],
    ![Real.log (a - b + c - d), Real.log (a - b - c + d)]] g.1 g.2) * k3Hadamard⁻¹

/-- **Embeddable matrices.** A real square matrix $M$ is embeddable when $M = e^Q$ for a rate
matrix $Q$, a Markov generator: a real matrix with nonnegative off-diagonal entries and rows
summing to $0$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Definition 2.1 and Section 2.1)][rocalacostena2019kimura]. -/
def IsMarkovEmbeddable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ Q : Matrix ι ι ℝ, IsRateMatrix Q ∧ exp Q = M

/-- **The Kimura 3ST matrix with given eigenvalues.** For real numbers $x, y, z$, the matrix
$K(a, b, c, d)$ with $a = (1 + x + y + z)/4$, $b = (1 + x - y - z)/4$, $c = (1 - x + y - z)/4$ and
$d = (1 - x - y + z)/4$: its rows sum to $1$ and its eigenvalues are $1, x, y, z$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Section 2.2, Equation (2), and Section 4)][rocalacostena2019kimura]. -/
noncomputable def k3OfEigen (x y z : ℝ) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
  k3Matrix ((1 + x + y + z) / 4) ((1 + x - y - z) / 4) ((1 - x + y - z) / 4) ((1 - x - y + z) / 4)

/-- **The Kimura 2ST labeling.** The labeling of $\mathbb Z_2 \times \mathbb Z_2$ that gives
$(1,1)$ the label of $(1,0)$ and every other state its own label. Its rate matrices and Markov
matrices are the Kimura 3ST rate matrices and Markov matrices $K(a, b, c, d)$ with $c = d$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Section 2.2, after Definition 2.3)][rocalacostena2019kimura]. -/
def k2Label (g : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if g = (1, 1) then (1, 0) else g

/-- **The Jukes–Cantor labeling.** The labeling of $\mathbb Z_2 \times \mathbb Z_2$ that gives
$(0,0)$ one label and the three other states another. Its rate matrices and Markov matrices are
the Kimura 3ST rate matrices and Markov matrices $K(a, b, c, d)$ with $b = c = d$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Section 2.2, after Definition 2.3)][rocalacostena2019kimura]. -/
def jcLabel (g : ZMod 2 × ZMod 2) : Bool :=
  decide (g = 0)

/-! ### Unfolding the definitions -/

-- The entries of `k3Matrix`: the value at `h - g` of the function with the values `a`, `b`, `c`
-- and `d` at `(0,0)`, `(0,1)`, `(1,0)` and `(1,1)`.
theorem k3Matrix_apply (a b c d : ℝ) (g h : ZMod 2 × ZMod 2) :
    k3Matrix a b c d g h = ![![a, b], ![c, d]] (h - g).1 (h - g).2 := by
  rw [k3Matrix, Matrix.transpose_apply, Matrix.circulant_apply]

-- The conditions of `IsK3Markov`.
theorem isK3Markov_iff {a b c d : ℝ} :
    IsK3Markov a b c d ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 := by
  rw [IsK3Markov]

-- The entries of `k3Hadamard`.
theorem k3Hadamard_apply (g h : ZMod 2 × ZMod 2) :
    k3Hadamard g h = if g.1 * h.2 + g.2 * h.1 = 0 then 1 else -1 := by
  rw [k3Hadamard, Matrix.of_apply]

-- The values of `k3Eigen`.
theorem k3Eigen_apply (a b c d : ℝ) (g : ZMod 2 × ZMod 2) :
    k3Eigen a b c d g =
      ![![a + b + c + d, a + b - c - d], ![a - b + c - d, a - b - c + d]] g.1 g.2 := by
  rw [k3Eigen]

-- `k3Log` as a product of matrices.
theorem k3Log_def (a b c d : ℝ) :
    k3Log a b c d = k3Hadamard * diagonal (fun g => ![![0, Real.log (a + b - c - d)],
      ![Real.log (a - b + c - d), Real.log (a - b - c + d)]] g.1 g.2) * k3Hadamard⁻¹ := by
  rw [k3Log]

-- The condition of `IsMarkovEmbeddable`.
theorem isMarkovEmbeddable_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} :
    IsMarkovEmbeddable M ↔ ∃ Q : Matrix ι ι ℝ, IsRateMatrix Q ∧ exp Q = M := by
  rw [IsMarkovEmbeddable]

-- `k3OfEigen` as a Kimura 3ST matrix.
theorem k3OfEigen_def (x y z : ℝ) :
    k3OfEigen x y z = k3Matrix ((1 + x + y + z) / 4) ((1 + x - y - z) / 4)
      ((1 - x + y - z) / 4) ((1 - x - y + z) / 4) := by
  rw [k3OfEigen]

-- The values of `k2Label`.
theorem k2Label_apply (g : ZMod 2 × ZMod 2) : k2Label g = if g = (1, 1) then (1, 0) else g := by
  rw [k2Label]

-- The values of `jcLabel`.
theorem jcLabel_apply (g : ZMod 2 × ZMod 2) : jcLabel g = decide (g = 0) := by
  rw [jcLabel]

/-! ### Computations on the four states -/

-- Mathlib's `Matrix.cons_val_zero` and `Matrix.cons_val_one`, stated for the index type `ZMod 2`:
-- `simp` does not apply Mathlib's lemmas here, since their index type is `Fin 2`.
private theorem vec2_zero {α : Type*} (u v : α) : ![u, v] (0 : ZMod 2) = u := rfl

private theorem vec2_one {α : Type*} (u v : α) : ![u, v] (1 : ZMod 2) = v := rfl

private theorem sum_four {M : Type*} [AddCommMonoid M] (F : ZMod 2 × ZMod 2 → M) :
    ∑ g, F g = F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [show ∀ G : ZMod 2 → M, ∑ x, G x = G 0 + G 1 from fun G => Fin.sum_univ_two G]
  abel

private theorem k3Hadamard_mul_smul : k3Hadamard * ((1 / 4 : ℝ) • k3Hadamard) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, sum_four]
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one k with rfl | rfl <;> rcases ZMod.eq_zero_or_one l with rfl | rfl <;>
    simp (config := { decide := true }) [k3Hadamard] <;> norm_num

private theorem k3Matrix_mul_k3Hadamard (a b c d : ℝ) :
    k3Matrix a b c d * k3Hadamard = k3Hadamard * diagonal (k3Eigen a b c d) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, sum_four, Matrix.mul_diagonal]
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one k with rfl | rfl <;> rcases ZMod.eq_zero_or_one l with rfl | rfl <;>
    simp (config := { decide := true }) [k3Hadamard, k3Matrix, Matrix.transpose_apply,
      Matrix.circulant_apply, k3Eigen, vec2_zero, vec2_one] <;> ring

private theorem k3Matrix_eq_conj (a b c d : ℝ) :
    k3Matrix a b c d = k3Hadamard * diagonal (k3Eigen a b c d) * k3Hadamard⁻¹ := by
  rw [← k3Matrix_mul_k3Hadamard, Matrix.mul_nonsing_inv_cancel_right _ _
    (Matrix.isUnit_det_of_right_inverse k3Hadamard_mul_smul)]

/-- A matrix diagonalized by `k3Hadamard` is the K3 matrix of its diagonal's Hadamard transform. -/
private theorem conj_eq_k3Matrix (v : ZMod 2 × ZMod 2 → ℝ) :
    k3Hadamard * diagonal v * k3Hadamard⁻¹ =
      k3Matrix ((v (0, 0) + v (0, 1) + v (1, 0) + v (1, 1)) / 4)
        ((v (0, 0) + v (0, 1) - v (1, 0) - v (1, 1)) / 4)
        ((v (0, 0) - v (0, 1) + v (1, 0) - v (1, 1)) / 4)
        ((v (0, 0) - v (0, 1) - v (1, 0) + v (1, 1)) / 4) := by
  have hv : v = k3Eigen ((v (0, 0) + v (0, 1) + v (1, 0) + v (1, 1)) / 4)
      ((v (0, 0) + v (0, 1) - v (1, 0) - v (1, 1)) / 4)
      ((v (0, 0) - v (0, 1) + v (1, 0) - v (1, 1)) / 4)
      ((v (0, 0) - v (0, 1) - v (1, 0) + v (1, 1)) / 4) := by
    funext ⟨i, j⟩
    rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
      simp only [k3Eigen, vec2_zero, vec2_one] <;> ring
  rw [k3Matrix_eq_conj, ← hv]

private theorem exp_conj_diagonal (v : ZMod 2 × ZMod 2 → ℝ) :
    exp (k3Hadamard * diagonal v * k3Hadamard⁻¹) =
      k3Hadamard * diagonal (fun g => Real.exp (v g)) * k3Hadamard⁻¹ := by
  rw [Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse k3Hadamard_mul_smul)),
    Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

private theorem eq_of_conj_eq {u w : ZMod 2 × ZMod 2 → ℝ}
    (h : k3Hadamard * diagonal u * k3Hadamard⁻¹ = k3Hadamard * diagonal w * k3Hadamard⁻¹) :
    u = w := by
  have hu := Matrix.isUnit_det_of_right_inverse k3Hadamard_mul_smul
  have key : ∀ v,
      diagonal v = k3Hadamard⁻¹ * (k3Hadamard * diagonal v * k3Hadamard⁻¹) * k3Hadamard :=
    fun v => by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hu,
        Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  exact Matrix.diagonal_injective (by rw [key u, key w, h])

/-- The diagonal of the principal logarithm is the logarithm of the eigenvalues. -/
private theorem k3Log_eq {a b c d : ℝ} (habcd : a + b + c + d = 1) :
    k3Log a b c d =
      k3Hadamard * diagonal (fun g => Real.log (k3Eigen a b c d g)) * k3Hadamard⁻¹ := by
  rw [k3Log]
  congr 3
  funext ⟨i, j⟩
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    simp [k3Eigen, vec2_zero, vec2_one, habcd]

/-- A K3 matrix is the exponential of a K3 matrix exactly when the eigenvalues match. -/
private theorem exp_k3Matrix_eq_iff (α β γ δ a b c d : ℝ) :
    exp (k3Matrix α β γ δ) = k3Matrix a b c d ↔
      ∀ g, Real.exp (k3Eigen α β γ δ g) = k3Eigen a b c d g := by
  rw [k3Matrix_eq_conj α, k3Matrix_eq_conj a, exp_conj_diagonal]
  constructor
  · intro h g
    exact congrFun (eq_of_conj_eq h) g
  · intro h
    rw [show (fun g => Real.exp (k3Eigen α β γ δ g)) = k3Eigen a b c d from funext h]

private theorem k3Matrix_zero_apply (a b c d : ℝ) (h : ZMod 2 × ZMod 2) :
    k3Matrix a b c d 0 h = ![![a, b], ![c, d]] h.1 h.2 := by
  simp [k3Matrix, Matrix.transpose_apply, Matrix.circulant_apply]

/-- The principal logarithm is a logarithm: when $a + b + c + d = 1$ and $x, y, z > 0$,
$e^{\operatorname{Log} K(a, b, c, d)} = K(a, b, c, d)$. -/
private theorem exp_k3Log {a b c d : ℝ} (habcd : a + b + c + d = 1) (hx : 0 < a + b - c - d)
    (hy : 0 < a - b + c - d) (hz : 0 < a - b - c + d) :
    exp (k3Log a b c d) = k3Matrix a b c d := by
  rw [k3Log_eq habcd, exp_conj_diagonal, k3Matrix_eq_conj a]
  congr 3
  funext ⟨i, j⟩
  refine Real.exp_log ?_
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    simp only [k3Eigen, vec2_zero, vec2_one] <;> linarith

private theorem transpose_circulant_eq_k3Matrix (ψ : ZMod 2 × ZMod 2 → ℝ) :
    (Matrix.circulant ψ)ᵀ = k3Matrix (ψ (0, 0)) (ψ (0, 1)) (ψ (1, 0)) (ψ (1, 1)) := by
  rw [k3Matrix]
  congr 2
  funext ⟨i, j⟩
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    rfl

/-- The entries of the principal logarithm, as in the source's proof of Theorem 3.3 (ii). -/
private theorem k3Log_eq_k3Matrix (a b c d : ℝ) :
    k3Log a b c d = k3Matrix
      ((Real.log (a + b - c - d) + Real.log (a - b + c - d) + Real.log (a - b - c + d)) / 4)
      ((Real.log (a + b - c - d) - Real.log (a - b + c - d) - Real.log (a - b - c + d)) / 4)
      ((Real.log (a - b + c - d) - Real.log (a + b - c - d) - Real.log (a - b - c + d)) / 4)
      ((Real.log (a - b - c + d) - Real.log (a + b - c - d) - Real.log (a - b + c - d)) / 4) := by
  rw [k3Log, conj_eq_k3Matrix]
  simp only [vec2_zero, vec2_one]
  congr 1 <;> ring

/-! ### Real logarithms and embeddability -/

/-- **Kimura 3ST matrices are the matrices diagonalized by the Hadamard matrix.** Let $S$ be the
Hadamard matrix. For all real numbers $a, b, c, d$,
$K(a, b, c, d) = S \operatorname{diag}(a + b + c + d, a + b - c - d, a - b + c - d,
a - b - c + d)\, S^{-1}$, with the diagonal entries at $(0,0)$, $(0,1)$, $(1,0)$ and $(1,1)$; and a
real matrix $M$ indexed by $\mathbb Z_2 \times \mathbb Z_2$ is a Kimura 3ST matrix
$K(a, b, c, d)$ if and only if $M = S D S^{-1}$ for a real diagonal matrix $D$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Lemma 2.4, stated there for complex matrices)][rocalacostena2019kimura]. -/
theorem k3Matrix_diagonalization :
    (∀ a b c d : ℝ, k3Matrix a b c d = k3Hadamard * diagonal (k3Eigen a b c d) * k3Hadamard⁻¹) ∧
      ∀ M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
        (∃ a b c d : ℝ, M = k3Matrix a b c d) ↔
          ∃ v : ZMod 2 × ZMod 2 → ℝ, M = k3Hadamard * diagonal v * k3Hadamard⁻¹ := by
  refine ⟨k3Matrix_eq_conj, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨_, k3Matrix_eq_conj a b c d⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, _, _, conj_eq_k3Matrix v⟩

/-- **Real logarithms of Kimura 3ST form.** Let $a, b, c, d$ be real numbers with
$a + b + c + d = 1$, and let $x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$;
the eigenvalues of $K(a, b, c, d)$ are $1, x, y, z$. Then $K(a, b, c, d)$ has a real logarithm
of Kimura 3ST form, a matrix $K(\alpha, \beta, \gamma, \delta)$ with real entries and
$e^{K(\alpha, \beta, \gamma, \delta)} = K(a, b, c, d)$, if and only if $x, y, z > 0$; and every
such logarithm is the principal logarithm
$S \operatorname{diag}(0, \log x, \log y, \log z)\, S^{-1}$, with $S$ the Hadamard matrix.

The source states this for Kimura 3ST Markov matrices; the statement for every Kimura 3ST matrix
with row sum $1$ is derived here.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Theorem 3.3 (i))][rocalacostena2019kimura]. -/
theorem exists_k3Log_iff {a b c d : ℝ} (habcd : a + b + c + d = 1) :
    ((∃ α β γ δ : ℝ, exp (k3Matrix α β γ δ) = k3Matrix a b c d) ↔
        0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d) ∧
      ∀ α β γ δ : ℝ, exp (k3Matrix α β γ δ) = k3Matrix a b c d →
        k3Matrix α β γ δ = k3Log a b c d := by
  have hpos : ∀ α β γ δ : ℝ, exp (k3Matrix α β γ δ) = k3Matrix a b c d →
      ∀ g, 0 < k3Eigen a b c d g := fun α β γ δ h g => by
    rw [← (exp_k3Matrix_eq_iff α β γ δ a b c d).mp h g]
    exact Real.exp_pos _
  refine ⟨⟨fun ⟨α, β, γ, δ, h⟩ => ⟨hpos α β γ δ h (0, 1), hpos α β γ δ h (1, 0),
    hpos α β γ δ h (1, 1)⟩, fun ⟨hx, hy, hz⟩ => ?_⟩, fun α β γ δ h => ?_⟩
  · obtain ⟨α, β, γ, δ, hQ⟩ := (k3Matrix_diagonalization.2 (k3Log a b c d)).mpr ⟨_, rfl⟩
    refine ⟨α, β, γ, δ, ?_⟩
    rw [← hQ]
    exact exp_k3Log habcd hx hy hz
  · have hexp := (exp_k3Matrix_eq_iff α β γ δ a b c d).mp h
    rw [k3Log_eq habcd, k3Matrix_eq_conj α]
    congr 3
    funext g
    rw [← hexp g, Real.log_exp]

/-- **Kimura 3ST embeddability.** Let $a, b, c, d \ge 0$ with $a + b + c + d = 1$, and let
$x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$; the eigenvalues of the Kimura
3ST Markov matrix $K(a, b, c, d)$ are $1, x, y, z$. Then $K(a, b, c, d) = e^Q$ for a rate
matrix $Q$ of Kimura 3ST form (a matrix $K(\alpha, \beta, \gamma, \delta)$ with
$\beta, \gamma, \delta \ge 0$ and $\alpha + \beta + \gamma + \delta = 0$) if and only if
$x, y, z > 0$, $x \ge yz$, $y \ge xz$ and $z \ge xy$.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Theorem 3.3 (ii))][rocalacostena2019kimura]. -/
theorem isEmbeddable_id_k3Matrix_iff {a b c d : ℝ} (hM : IsK3Markov a b c d) :
    IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3Matrix a b c d) ↔
      0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d ∧
        (a - b + c - d) * (a - b - c + d) ≤ a + b - c - d ∧
        (a + b - c - d) * (a - b - c + d) ≤ a - b + c - d ∧
        (a + b - c - d) * (a - b + c - d) ≤ a - b - c + d := by
  have habcd := hM.2.2.2.2
  constructor
  · intro hE
    obtain ⟨ψ, hψr, hψ⟩ := isEmbeddable_def.1 hE
    obtain ⟨-, hnn, -⟩ := isRateFunction_iff.1 hψr
    rw [transpose_circulant_eq_k3Matrix] at hψ
    obtain ⟨hx, hy, hz⟩ := (exists_k3Log_iff habcd).1.mp ⟨_, _, _, _, hψ.symm⟩
    have hQ := (exists_k3Log_iff habcd).2 _ _ _ _ hψ.symm
    rw [k3Log_eq_k3Matrix] at hQ
    have e01 := congrFun (congrFun hQ 0) (0, 1)
    have e10 := congrFun (congrFun hQ 0) (1, 0)
    have e11 := congrFun (congrFun hQ 0) (1, 1)
    simp only [k3Matrix_zero_apply, vec2_zero, vec2_one] at e01 e10 e11
    have n01 := hnn (0, 1) (by decide)
    have n10 := hnn (1, 0) (by decide)
    have n11 := hnn (1, 1) (by decide)
    rw [e01] at n01
    rw [e10] at n10
    rw [e11] at n11
    refine ⟨hx, hy, hz, ?_, ?_, ?_⟩
    · rw [← Real.log_le_log_iff (mul_pos hy hz) hx, Real.log_mul hy.ne' hz.ne']
      linarith
    · rw [← Real.log_le_log_iff (mul_pos hx hz) hy, Real.log_mul hx.ne' hz.ne']
      linarith
    · rw [← Real.log_le_log_iff (mul_pos hx hy) hz, Real.log_mul hx.ne' hy.ne']
      linarith
  · rintro ⟨hx, hy, hz, h₁, h₂, h₃⟩
    have l₁ := Real.log_le_log (mul_pos hy hz) h₁
    have l₂ := Real.log_le_log (mul_pos hx hz) h₂
    have l₃ := Real.log_le_log (mul_pos hx hy) h₃
    rw [Real.log_mul hy.ne' hz.ne'] at l₁
    rw [Real.log_mul hx.ne' hz.ne'] at l₂
    rw [Real.log_mul hx.ne' hy.ne'] at l₃
    refine isEmbeddable_def.2 ⟨fun g => ![![(Real.log (a + b - c - d) + Real.log (a - b + c - d) +
        Real.log (a - b - c + d)) / 4, (Real.log (a + b - c - d) - Real.log (a - b + c - d) -
        Real.log (a - b - c + d)) / 4], ![(Real.log (a - b + c - d) - Real.log (a + b - c - d) -
        Real.log (a - b - c + d)) / 4, (Real.log (a - b - c + d) - Real.log (a + b - c - d) -
        Real.log (a - b + c - d)) / 4]] g.1 g.2, isRateFunction_iff.2 ⟨?_, fun g hg => ?_,
        fun g h hgh => by rw [show g = h from hgh]⟩, ?_⟩
    · rw [sum_four]
      simp only [vec2_zero, vec2_one]
      ring
    · obtain ⟨i, j⟩ := g
      rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl
      · exact absurd rfl hg
      all_goals simp only [vec2_zero, vec2_one]; linarith
    · change k3Matrix a b c d = exp (k3Matrix _ _ _ _)
      rw [← k3Log_eq_k3Matrix, exp_k3Log habcd hx hy hz]

/-- **Real logarithms of a Kimura 3ST Markov matrix with distinct eigenvalues.** Let
$a, b, c, d \ge 0$ with $a + b + c + d = 1$, and suppose that the eigenvalues
$x = a + b - c - d$, $y = a - b + c - d$ and $z = a - b - c + d$ of $M = K(a, b, c, d)$ are
pairwise distinct. Then every real matrix $Q$ with $e^Q = M$ is the principal logarithm
$S \operatorname{diag}(0, \log x, \log y, \log z)\, S^{-1}$, with $S$ the Hadamard matrix.
Moreover, $M$ is embeddable (it is $e^Q$ for a rate matrix $Q$) if and only if it is the
exponential of a rate matrix of Kimura 3ST form, if and only if $x, y, z > 0$, $x \ge yz$,
$y \ge xz$ and $z \ge xy$; and when $M$ is embeddable, its rate matrix $Q$ with $e^Q = M$ is
unique.

Source: [J. Roca-Lacostena and J. Fernández-Sánchez, *Embeddability of Kimura 3ST Markov
matrices* (Lemma 3.4 and Corollary 3.5, stated there for matrices with no repeated eigenvalue;
Theorem 3.9 (1))][rocalacostena2019kimura]. The source's hypothesis also asks that none of $x$,
$y$, $z$ is $1$; for a Kimura 3ST Markov matrix with $x$, $y$, $z$ pairwise distinct this holds,
which is derived here. -/
theorem log_eq_k3Log_of_pairwise_ne {a b c d : ℝ} (hM : IsK3Markov a b c d)
    (hxy : a + b - c - d ≠ a - b + c - d) (hxz : a + b - c - d ≠ a - b - c + d)
    (hyz : a - b + c - d ≠ a - b - c + d) :
    (∀ Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ, exp Q = k3Matrix a b c d →
        Q = k3Log a b c d) ∧
      (IsMarkovEmbeddable (k3Matrix a b c d) ↔
        IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3Matrix a b c d)) ∧
      (IsMarkovEmbeddable (k3Matrix a b c d) ↔
        0 < a + b - c - d ∧ 0 < a - b + c - d ∧ 0 < a - b - c + d ∧
          (a - b + c - d) * (a - b - c + d) ≤ a + b - c - d ∧
          (a + b - c - d) * (a - b - c + d) ≤ a - b + c - d ∧
          (a + b - c - d) * (a - b + c - d) ≤ a - b - c + d) ∧
      (IsMarkovEmbeddable (k3Matrix a b c d) →
        ∃! Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ,
          IsRateMatrix Q ∧ exp Q = k3Matrix a b c d) := by
  obtain ⟨ha, hb, hc, hd, habcd⟩ := hM
  have hD : ∀ g k, g ≠ k → k3Eigen a b c d g ≠ k3Eigen a b c d k := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hgk
    rcases ZMod.eq_zero_or_one i with rfl | rfl <;> rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.eq_zero_or_one k with rfl | rfl <;>
      rcases ZMod.eq_zero_or_one l with rfl | rfl <;>
      first
      | exact absurd rfl hgk
      | simp only [k3Eigen, vec2_zero, vec2_one, ne_eq]
        intro h
        first
        | exact hxy (by linarith)
        | exact hxz (by linarith)
        | exact hyz (by linarith)
  have hu := Matrix.isUnit_det_of_right_inverse k3Hadamard_mul_smul
  have hlog : ∀ Q : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ, exp Q = k3Matrix a b c d →
      Q = k3Log a b c d := by
    intro Q hQ
    have hcomm : Commute Q (k3Matrix a b c d) := hQ ▸ (Commute.refl Q).exp_right
    have hSD := (k3Matrix_mul_k3Hadamard a b c d).symm
    have hDS : k3Hadamard⁻¹ * k3Matrix a b c d = diagonal (k3Eigen a b c d) * k3Hadamard⁻¹ := by
      rw [k3Matrix_eq_conj a, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    have hP : Commute (k3Hadamard⁻¹ * Q * k3Hadamard) (diagonal (k3Eigen a b c d)) := by
      change k3Hadamard⁻¹ * Q * k3Hadamard * diagonal (k3Eigen a b c d) =
        diagonal (k3Eigen a b c d) * (k3Hadamard⁻¹ * Q * k3Hadamard)
      calc k3Hadamard⁻¹ * Q * k3Hadamard * diagonal (k3Eigen a b c d)
          = k3Hadamard⁻¹ * (Q * k3Matrix a b c d) * k3Hadamard := by
            rw [Matrix.mul_assoc, hSD]
            simp only [Matrix.mul_assoc]
        _ = k3Hadamard⁻¹ * (k3Matrix a b c d * Q) * k3Hadamard := by rw [hcomm.eq]
        _ = diagonal (k3Eigen a b c d) * (k3Hadamard⁻¹ * Q * k3Hadamard) := by
            rw [← Matrix.mul_assoc k3Hadamard⁻¹, hDS]
            simp only [Matrix.mul_assoc]
    have hinj : Function.Injective (k3Eigen a b c d) := fun g k h =>
      not_not.mp fun hgk => hD g k hgk h
    have hPd : k3Hadamard⁻¹ * Q * k3Hadamard =
        diagonal fun g => (k3Hadamard⁻¹ * Q * k3Hadamard) g g :=
      ((Matrix.commute_diagonal_left_iff_of_injective _ hinj _).mp hP.symm).diagonal_diag.symm
    have hQ' : Q = k3Hadamard * diagonal (fun g => (k3Hadamard⁻¹ * Q * k3Hadamard) g g) *
        k3Hadamard⁻¹ := by
      rw [← hPd, Matrix.mul_assoc k3Hadamard⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
        Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    have hpe : ∀ g, Real.exp ((k3Hadamard⁻¹ * Q * k3Hadamard) g g) = k3Eigen a b c d g := by
      have h₁ := hQ
      rw [hQ', exp_conj_diagonal, k3Matrix_eq_conj a] at h₁
      exact fun g => congrFun (eq_of_conj_eq h₁) g
    rw [hQ', k3Log_eq habcd]
    congr 3
    funext g
    rw [← hpe g, Real.log_exp]
  have hK3 : IsMarkovEmbeddable (k3Matrix a b c d) ↔
      IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (k3Matrix a b c d) := by
    constructor
    · rintro ⟨Q, hQ, hexp⟩
      have hQK : Q = (Matrix.circulant fun g => Q 0 g)ᵀ := by
        rw [hlog Q hexp, k3Log_eq_k3Matrix]
        ext i j
        simp [k3Matrix, Matrix.transpose_apply, Matrix.circulant_apply]
      refine isEmbeddable_def.2 ⟨fun g => Q 0 g, isRateFunction_iff.2 ⟨hQ.sum_row 0,
        fun g hg => hQ.nonneg_of_ne (Ne.symm hg), fun g h hgh => by rw [show g = h from hgh]⟩, ?_⟩
      rw [← hQK, hexp]
    · intro hE
      obtain ⟨ψ, hψ, hexp⟩ := isEmbeddable_def.1 hE
      exact ⟨(Matrix.circulant ψ)ᵀ, (isRateFunction_iff_isRateMatrix.1 hψ).1, hexp.symm⟩
  refine ⟨hlog, hK3, hK3.trans (isEmbeddable_id_k3Matrix_iff ⟨ha, hb, hc, hd, habcd⟩), ?_⟩
  rintro ⟨Q, hQ, hexp⟩
  exact ⟨Q, ⟨hQ, hexp⟩, fun Q' hQ' => (hlog Q' hQ'.2).trans (hlog Q hexp).symm⟩

end Domains.Biology.Phylogenetics.KimuraThreeST
