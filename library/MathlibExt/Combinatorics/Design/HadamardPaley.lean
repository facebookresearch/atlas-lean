/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import MathlibExt.NumberTheory.LegendreSymbol.QuadraticPolynomialSum
import Mathlib.Tactic.Ring

/-!
# Paley's first construction and Hadamard designs

The Paley matrix over a finite field of order $q \equiv 3 \pmod 4$ is Hadamard.
Normalized integer Hadamard matrices of order $4t$ correspond to the incidence matrices
of symmetric $2$-$(4t-1,2t-1,t-1)$ designs, including the singleton blocks at $t=1$.

## References

* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320.
* D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004.
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed.,
  Cambridge University Press, 2001.
* M. Hall, *Combinatorial Theory*, 2nd ed., Wiley, 1986.
-/

namespace MathlibExt.Hadamard

open Matrix

variable {ι : Type*}

/-- **Border of ones.** For a square integer matrix $C$ indexed by a set $X$, adjoin a new
index to $X$ and put ones in the new row and column, including their intersection. -/
public def border (C : Matrix ι ι ℤ) : Matrix (Option ι) (Option ι) ℤ :=
  Matrix.of fun i j ↦ i.elim 1 fun a ↦ j.elim 1 (C a)

public lemma border_apply (C : Matrix ι ι ℤ) (i j : Option ι) :
    border C i j = i.elim 1 (fun a ↦ j.elim 1 (C a)) := by simp [border]

variable [Fintype ι] [DecidableEq ι]

-- The extra coordinate contributes one to every inner product of rows.
private theorem border_iff (C : Matrix ι ι ℤ) :
    (border C).IsHadamard ↔ (∀ i j, C i j ∈ unitary ℤ) ∧ (∀ i, ∑ j, C i j = -1) ∧
      C * Cᵀ = ((Fintype.card ι : ℤ) + 1) • (1 : Matrix ι ι ℤ) - Matrix.of fun _ _ ↦ 1 := by
  rw [isHadamard_iff_mul_conjTranspose (IsRegular.of_ne_zero (by simp; omega)),
    conjTranspose_eq_transpose_of_trivial]
  have gram (i j : ι) :
      (border C * (border C)ᵀ) (some i) (some j) =
        ((Fintype.card (Option ι) : ℤ) • (1 : Matrix (Option ι) (Option ι) ℤ)) (some i) (some j) ↔
      (C * Cᵀ) i j = (((Fintype.card ι : ℤ) + 1) • (1 : Matrix ι ι ℤ) -
        Matrix.of (fun _ _ ↦ 1) : Matrix ι ι ℤ) i j := by
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp [Matrix.mul_apply, Fintype.sum_option, border, Matrix.one_apply, Function.swap]
    omega
  constructor
  · rintro ⟨he, hg⟩
    refine ⟨fun i j ↦ he (some i) (some j), fun i ↦ ?_, ?_⟩
    · have h := congr($hg (some i) none)
      simp [Matrix.mul_apply, Fintype.sum_option, border, Function.swap] at h
      omega
    · exact Matrix.ext fun i j ↦ (gram i j).mp (congr($hg (some i) (some j)))
  · rintro ⟨he, hs, hg⟩
    constructor
    · rintro (_ | i) (_ | j)
      · exact one_mem _
      · exact one_mem _
      · exact one_mem _
      · exact he i j
    · ext i j
      cases i <;> cases j
      · simp [Matrix.mul_apply, Function.swap, border]
      · simp [Matrix.mul_apply, Function.swap, border, Fintype.sum_option, hs]
      · simp [Matrix.mul_apply, Function.swap, border, Fintype.sum_option, hs]
      · rename_i i j
        exact (gram i j).mpr (congr($hg i j))

section Paley

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- **Jacobsthal matrix.** For a finite field $F$ with quadratic character $\chi$ extended
by zero, the integer matrix $Q$ indexed by $F$ has entries $Q_{xy}=\chi(y-x)$. -/
public def jacobsthal : Matrix F F ℤ := Matrix.of fun x y ↦ quadraticChar F (y - x)

/-- **First Paley matrix.** For a finite field $F$, border its Jacobsthal matrix minus the
identity with a row and column of ones. -/
public def paley : Matrix (Option F) (Option F) ℤ := border (jacobsthal F - 1)

public lemma jacobsthal_apply (x y : F) : jacobsthal F x y = quadraticChar F (y - x) := by
  simp [jacobsthal]

public lemma paley_eq_border : paley F = border (jacobsthal F - 1) := by rw [paley]

/-- **Jacobsthal identities.** For a finite field of odd characteristic and order
$q \equiv 3 \pmod 4$, the Jacobsthal matrix $Q$ satisfies $Q^T=-Q$, $QQ^T=qI-J$ and
$QJ=JQ=0$, where $I$ is the identity and $J$ is the all-ones matrix. -/
public theorem jacobsthal_identities (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) :
    let Q := jacobsthal F
    let J : Matrix F F ℤ := Matrix.of fun _ _ ↦ 1
    Qᵀ = -Q ∧ Q * Qᵀ = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - J ∧
      Q * J = 0 ∧ J * Q = 0 := by
  intro Q J
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x y
    change quadraticChar F (x - y) = -quadraticChar F (y - x)
    rw [← neg_sub y x, ← neg_one_mul, map_mul, quadraticChar_neg_one hF,
      ZMod.χ₄_nat_three_mod_four hq, neg_one_mul]
  · ext x y
    -- The polynomial (z - x)(z - y) has discriminant (x - y)².
    have hd : (-(x + y)) ^ 2 - 4 * 1 * (x * y) = (x - y) ^ 2 := by ring
    have hp (z : F) : (z - x) * (z - y) = 1 * z ^ 2 + -(x + y) * z + x * y := by ring
    simp only [Matrix.mul_apply, transpose_apply, Q, jacobsthal, of_apply, ← map_mul, hp]
    rw [FiniteField.sum_quadraticChar_quadratic hF one_ne_zero, hd]
    rw [Matrix.sub_apply, Matrix.smul_apply]
    by_cases h : x = y <;> simp [J, Matrix.one_apply, sub_eq_zero, h]
  · ext x y
    simp only [Matrix.mul_apply, Q, J, jacobsthal, of_apply, mul_one, Matrix.zero_apply]
    exact ((Equiv.subRight x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  · ext x y
    simp only [Matrix.mul_apply, Q, J, jacobsthal, of_apply, one_mul, Matrix.zero_apply]
    exact ((Equiv.subLeft y).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)

/-- **Paley's first construction.** For a finite field $F$ of odd characteristic and order
$q \equiv 3 \pmod 4$, the first Paley matrix is Hadamard of order $q+1$. -/
public theorem isHadamard_paley (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) :
    (paley F).IsHadamard := by
  obtain ⟨hskew, hgram, hrow, _⟩ := jacobsthal_identities F hF hq
  apply (border_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    by_cases h : x = y
    · simp [jacobsthal, h]
    · simpa [jacobsthal, h] using quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm h))
  · intro x
    have hs := congr($hrow x x)
    simp [Matrix.mul_apply] at hs
    simp [Finset.sum_sub_distrib, hs, Matrix.one_apply]
  · rw [transpose_sub, transpose_one, sub_mul, mul_sub, hgram, one_mul, mul_one, hskew,
      add_smul, one_smul]
    abel

end Paley

/-- **Existence at order $q+1$.** For a finite field of odd characteristic and order
$q \equiv 3 \pmod 4$, there exists an integer Hadamard matrix indexed by $0,\ldots,q$. -/
public theorem exists_isHadamard_succ (F : Type*) [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ, H.IsHadamard := by
  classical
  let e : Option F ≃ Fin (Fintype.card F + 1) := Fintype.equivFinOfCardEq Fintype.card_option
  exact ⟨_, (isHadamard_paley F hF hq).reindex e e⟩

/-- **Normalization by signs.** In an integer Hadamard matrix with one distinguished index,
there are signs $r_i,c_j\in\{1,-1\}$ and a core $C$ on the remaining indices such that
$(r_i H_{ij} c_j)_{ij}$ is the Hadamard matrix obtained by bordering $C$ with ones. -/
public theorem exists_normalization {H : Matrix (Option ι) (Option ι) ℤ} (hH : H.IsHadamard) :
    ∃ r c : Option ι → ℤ, (∀ i, r i ∈ unitary ℤ) ∧ (∀ j, c j ∈ unitary ℤ) ∧
      ∃ C : Matrix ι ι ℤ, (∀ i j, border C i j = r i * H i j * c j) ∧ (border C).IsHadamard := by
  -- First make the distinguished column positive, then the distinguished row.
  let r i := H i none
  let c j := r none * H none j
  let B := Matrix.of fun i j ↦ r i * H i j * c j
  have hr (i) : r i ∈ unitary ℤ := hH.apply_mem i none
  have hc (j) : c j ∈ unitary ℤ := mul_mem (hr none) (hH.apply_mem none j)
  have sq {x : ℤ} (hx : x ∈ unitary ℤ) : x * x = 1 := by
    simpa using (Unitary.mem_iff.mp hx).1
  have hb : B.IsHadamard := by
    refine IsHadamard.of_mul_conjTranspose
      (fun i j ↦ mul_mem (mul_mem (hr i) (hH.apply_mem i j)) (hc j)) ?_
      (IsRegular.of_ne_zero (by simp; omega))
    ext i k
    have h (j) : B i j * B k j = r i * r k * (H i j * H k j) := by
      change r i * H i j * c j * (r k * H k j * c j) = _
      rw [mul_mul_mul_comm, sq (hc j), mul_one, mul_mul_mul_comm]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
    simp only [transpose_apply, h, ← Finset.mul_sum]
    have hg := congr($hH.mul_conjTranspose i k)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply] at hg
    simp only [transpose_apply] at hg
    rw [hg, Matrix.smul_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst k; rw [sq (hr i), one_mul]
    · simp [hik]
  let C := B.submatrix some some
  have he : border C = B := by
    ext i j
    cases i with
    | none => exact (sq (hc j)).symm
    | some i =>
      cases j with
      | none =>
        change 1 = r (some i) * r (some i) * (r none * r none)
        rw [sq (hr _), sq (hr _), one_mul]
      | some j => rfl
  exact ⟨r, c, hr, hc, C, fun i j ↦ congr($he i j), he.symm ▸ hb⟩

variable {t : ℕ}

/-- **Hadamard matrices and symmetric designs.** Let $t\ge 1$ be an integer, $N$ an integer
matrix of order $4t-1$, $I$ the identity and $J$ the all-ones matrix. Bordering $2N-J$ with
ones gives a Hadamard matrix of order $4t$ if and only if $N$ has entries in $\{0,1\}$,
row sums $2t-1$ and $NN^T=tI+(t-1)J$. These are the incidence matrix conditions for a
symmetric $2$-$(4t-1,2t-1,t-1)$ design, allowing singleton blocks when $t=1$. -/
public theorem isHadamard_iff_design (ht : 1 ≤ t) (hn : Fintype.card ι = 4 * t - 1)
    (N : Matrix ι ι ℤ) :
    let J : Matrix ι ι ℤ := Matrix.of fun _ _ ↦ 1
    (border ((2 : ℤ) • N - J)).IsHadamard ↔
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ (∀ i, ∑ j, N i j = 2 * (t : ℤ) - 1) ∧
        N * Nᵀ = (t : ℤ) • (1 : Matrix ι ι ℤ) + ((t : ℤ) - 1) • J := by
  intro J
  let C := (2 : ℤ) • N - J
  have hcard : (Fintype.card ι : ℤ) = 4 * (t : ℤ) - 1 := by omega
  have entry (i j) : C i j = 2 * N i j - 1 := by
    simp only [C, J, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  have row (i) : (∑ j, C i j) = -1 ↔ (∑ j, N i j) = 2 * (t : ℤ) - 1 := by
    simp only [entry, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    omega
  have gram (hs : ∀ i, ∑ j, N i j = 2 * (t : ℤ) - 1) :
      C * Cᵀ = ((Fintype.card ι : ℤ) + 1) • (1 : Matrix ι ι ℤ) - J ↔
        N * Nᵀ = (t : ℤ) • (1 : Matrix ι ι ℤ) + ((t : ℤ) - 1) • J := by
    rw [← Matrix.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    have prod (k) : C i k * C j k =
        4 * (N i k * N j k) - 2 * N i k - 2 * N j k + 1 := by rw [entry, entry]; ring
    simp only [Matrix.mul_apply, transpose_apply, prod, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, J, of_apply, mul_one]
    split <;> simp only [mul_one, mul_zero] <;> omega
  have sign (i j) : C i j ∈ unitary ℤ ↔ N i j = 0 ∨ N i j = 1 := by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one, entry]
    omega
  rw [border_iff]
  constructor
  · rintro ⟨he, hr, hg⟩
    have hs := fun i ↦ (row i).mp (hr i)
    exact ⟨fun i j ↦ (sign i j).mp (he i j), hs, (gram hs).mp hg⟩
  · rintro ⟨he, hs, hg⟩
    exact ⟨fun i j ↦ (sign i j).mpr (he i j), fun i ↦ (row i).mpr (hs i), (gram hs).mpr hg⟩

/-- **Incidence matrix of a normalized Hadamard matrix.** Let $t\ge 1$ be an integer and
$C$ an integer matrix of order $4t-1$ whose border of ones is Hadamard. Write $I$ for the
identity and $J$ for the all-ones matrix. Then $N=(J+C)/2$ has entries in $\{0,1\}$,
row sums $2t-1$ and $NN^T=tI+(t-1)J$, and $C=2N-J$. -/
public theorem design_of_isHadamard (ht : 1 ≤ t) (hn : Fintype.card ι = 4 * t - 1)
    {C : Matrix ι ι ℤ} (h : (border C).IsHadamard) :
    let N := Matrix.of fun i j ↦ (1 + C i j) / 2
    let J : Matrix ι ι ℤ := Matrix.of fun _ _ ↦ 1
    C = (2 : ℤ) • N - J ∧ (∀ i j, N i j = 0 ∨ N i j = 1) ∧
      (∀ i, ∑ j, N i j = 2 * (t : ℤ) - 1) ∧
      N * Nᵀ = (t : ℤ) • (1 : Matrix ι ι ℤ) + ((t : ℤ) - 1) • J := by
  intro N J
  have he : C = (2 : ℤ) • N - J := by
    ext i j
    have hs := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (h.apply_mem (some i) (some j))
    change C i j = 1 ∨ C i j = -1 at hs
    change C i j = 2 * ((1 + C i j) / 2) - 1
    omega
  exact ⟨he, (isHadamard_iff_design ht hn N).mp (by rw [← he]; exact h)⟩

end MathlibExt.Hadamard
