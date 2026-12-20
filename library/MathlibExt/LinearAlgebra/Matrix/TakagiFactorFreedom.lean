/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.AutonneTakagi
import Mathlib.Data.Matrix.Block

/-!
# Freedom in a Takagi factor for a fixed diagonal

The stabilizer of a nonnegative diagonal under unitary congruence consists of real orthogonal
blocks on its positive level sets and a complex unitary block on its zero level set.
-/

namespace Matrix

open scoped ComplexConjugate

variable {n : ℕ}

/-- **Independent Takagi blocks.** For a real vector $d=(d_1,\ldots,d_n)$: a complex unitary
matrix indexed by $\{i : d_i=0\}$ and, for each real $t>0$, a real orthogonal matrix indexed by
$\{i : d_i=t\}$. Indices with $d_i<0$ carry no block. When no index has $d_i=t$, the block is
the unique empty matrix. -/
@[ext] public structure TakagiBlocks (d : Fin n → ℝ) where
  /-- The complex unitary block on the zero level set. -/
  zeroBlock : unitaryGroup {i // d i = 0} ℂ
  /-- The real orthogonal block on each strictly positive level set. -/
  positiveBlock (t : ℝ) (ht : 0 < t) : orthogonalGroup {i // d i = t} ℝ

namespace TakagiBlocks

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable abbrev D (d : Fin n → ℝ) := diagonal fun i => (d i : ℂ)
private abbrev Good (d : Fin n → ℝ) (Q : Mat n) :=
  (∀ i j, d i ≠ d j → Q i j = 0) ∧ (∀ i j, 0 < d i → (Q i j).im = 0)

private lemma condition (Q : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Q.val * D d * Q.valᵀ = D d ↔ Good d Q.val := by
  let C := Q.val.map star
  have h1 : Q.valᵀ * C = 1 := by
    have h := congrArg Matrix.transpose Q.property.1
    simpa only [transpose_mul, transpose_one, star_eq_conjTranspose, conjTranspose_transpose]
      using h
  have h2 : C * Q.valᵀ = 1 := by
    have h := congrArg Matrix.transpose Q.property.2
    simpa only [transpose_mul, transpose_one, star_eq_conjTranspose, conjTranspose_transpose]
      using h
  have eqv : Q.val * D d * Q.valᵀ = D d ↔ Q.val * D d = D d * C := by
    constructor
    · intro h; simpa only [mul_assoc, h1, mul_one] using congrArg (· * C) h
    · intro h; rw [h, mul_assoc, h2, mul_one]
  rw [eqv, ← Matrix.ext_iff]
  simp only [D, mul_diagonal, diagonal_mul, C, map_apply]
  change (∀ i j, Q.val i j * (d j : ℂ) = (d i : ℂ) * conj (Q.val i j)) ↔ _
  constructor
  · intro h
    have normEq (i j) := congrArg norm (h i j)
    refine ⟨fun i j hij => ?_, fun i j hi => ?_⟩
    · have hh := normEq i j
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd _),
        Complex.norm_conj] at hh
      by_contra hne; have hp := norm_pos_iff.mpr hne; apply hij; nlinarith
    · have hh := congrArg Complex.im (h i j)
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im,
        zero_mul, mul_zero, zero_add, add_zero] at hh
      have hj := hd j
      exact (mul_eq_zero.mp (show (Q.val i j).im * (d i + d j) = 0 by linarith)).resolve_right
        (by linarith)
  · rintro ⟨off, real⟩ i j
    by_cases h : d i = d j
    · rw [← h]; by_cases hz : d i = 0
      · simp [hz]
      · have hi := lt_of_le_of_ne (hd i) (Ne.symm hz)
        have hc : conj (Q.val i j) = Q.val i j := Complex.ext (by simp) (by simp [real i j hi])
        rw [hc, mul_comm]
    · simp [off i j h]

private abbrev Fib (d : Fin n → ℝ) (t : ℝ) := {i // d i = t}
private abbrev cut (d : Fin n → ℝ) (M : Mat n) (t : ℝ) : Matrix (Fib d t) (Fib d t) ℂ :=
  M.submatrix (Subtype.val : Fib d t → _) Subtype.val

private lemma block_gram (d : Fin n → ℝ) (Q : Mat n) (off : ∀ i j, d i ≠ d j → Q i j = 0)
    (t : ℝ) (i j : Fib d t) : (Q * Qᴴ) i.val j.val = (cut d Q t * (cut d Q t)ᴴ) i j := by
  classical
  simp only [Matrix.mul_apply, conjTranspose_apply, cut, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => d l = t)
    (fun l => Q i.val l * star (Q j.val l))]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {l // ¬d l = t})), add_zero]
  intro l _; rw [off _ _ (by rw [i.property]; exact Ne.symm l.property), zero_mul]

private lemma unitary_iff (d : Fin n → ℝ) (Q : Mat n) (off : ∀ i j, d i ≠ d j → Q i j = 0) :
    Q ∈ unitaryGroup (Fin n) ℂ ↔ ∀ t, cut d Q t ∈ unitaryGroup (Fib d t) ℂ := by
  classical
  constructor
  · intro h t; apply mem_unitaryGroup_iff.mpr; ext i j
    rw [star_eq_conjTranspose, ← block_gram d Q off, show Q * Qᴴ = 1 from h.2]
    simp [Matrix.one_apply, Subtype.ext_iff]
  · intro h; apply mem_unitaryGroup_iff.mpr; ext i j
    change (Q * Qᴴ) i j = _
    by_cases ht : d i = d j
    · let u : Fib d (d i) := ⟨i, rfl⟩; let v : Fib d (d i) := ⟨j, ht.symm⟩
      rw [block_gram d Q off _ u v, show cut d Q (d i) * (cut d Q (d i))ᴴ = 1 from (h _).2]
      simp [Matrix.one_apply, u, v, Subtype.ext_iff]
    · rw [Matrix.one_apply_ne (fun e => ht (congrArg d e)), Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro k _; by_cases hk : d i = d k
      · rw [conjTranspose_apply, off j k (fun e => ht (hk.trans e.symm)), star_zero, mul_zero]
      · rw [off i k hk, zero_mul]

private lemma cast_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) :
    L.map Complex.ofRealHom ∈ unitaryGroup ι ℂ ↔ L ∈ orthogonalGroup ι ℝ := by
  have cc : (L.map Complex.ofRealHom)ᴴ = Lᵀ.map Complex.ofRealHom := by ext; simp
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, cc, mem_orthogonalGroup_iff]
  have h : Complex.ofRealHom.mapMatrix (L * Lᵀ) =
      (L.map Complex.ofRealHom) * (Lᵀ.map Complex.ofRealHom) :=
    (Complex.ofRealHom.mapMatrix).map_mul ..
  rw [← h, ← (Complex.ofRealHom.mapMatrix).map_one]
  exact ⟨fun e => Matrix.ext fun i j => Complex.ofReal_injective (congrArg (fun X => X i j) e),
    congrArg _⟩

variable {d : Fin n → ℝ}

private noncomputable def blocks (B : TakagiBlocks d) (t : ℝ) :
    Matrix (Fib d t) (Fib d t) ℂ := by
  classical
  by_cases hz : t = 0
  · subst t; exact B.zeroBlock.val
  · by_cases hp : 0 < t
    · exact (B.positiveBlock t hp).val.map Complex.ofRealHom
    · exact 1

private lemma blocks_unit (B : TakagiBlocks d) (t : ℝ) :
    blocks B t ∈ unitaryGroup (Fib d t) ℂ := by
  classical
  by_cases h : t = 0
  · subst t; simp [blocks]
  · by_cases hp : 0 < t
    · simp [blocks, h, hp, cast_orth]
    · simp [blocks, h, hp]

/-- **Matrix assembled from the Takagi blocks.** The complex $n\times n$ matrix $Q$ with
$Q_{ij}=0$ when $d_i\ne d_j$. When $d_i=d_j=0$, $Q_{ij}$ is the $(i,j)$ entry of the unitary
block. When $d_i=d_j>0$, it is the $(i,j)$ entry of the real orthogonal block of level $d_i$, as
a complex number. When $d_i=d_j<0$, where no block is chosen, $Q_{ij}=0$. -/
@[expose] public noncomputable def matrix (B : TakagiBlocks d) : Matrix (Fin n) (Fin n) ℂ := by
  classical exact of fun i j => if h : d j = d i then
    (if hz : d i = 0 then B.zeroBlock ⟨i, hz⟩ ⟨j, h.trans hz⟩ else
      if hp : 0 < d i then ((B.positiveBlock (d i) hp ⟨i, rfl⟩ ⟨j, h⟩ : ℝ) : ℂ) else 0) else 0

private lemma off_matrix (B : TakagiBlocks d) (i j) (h : d i ≠ d j) : B.matrix i j = 0 := by
  simp [matrix, Ne.symm h]

private lemma cut_matrix (B : TakagiBlocks d) (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    cut d B.matrix t = blocks B t := by
  classical
  by_cases hz : t = 0
  · subst t; ext ⟨i, hi⟩ ⟨j, hj⟩; simp [cut, matrix, blocks, hi, hj]
  · ext ⟨i, hi⟩ ⟨j, hj⟩; subst t
    have hp : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hz)
    simp [cut, matrix, blocks, hj, hz, hp]

private lemma matrix_unit (B : TakagiBlocks d) (hd : ∀ i, 0 ≤ d i) :
    B.matrix ∈ unitaryGroup (Fin n) ℂ := by
  apply (unitary_iff d _ (off_matrix B)).mpr; intro t; rw [cut_matrix B hd]; exact blocks_unit ..

private lemma matrix_good (B : TakagiBlocks d) : Good d B.matrix := by
  refine ⟨off_matrix B, fun i j hp => ?_⟩
  by_cases eq : d j = d i
  · simp [matrix, eq, hp.ne', hp]
  · simp [matrix, eq]

private noncomputable def extract (d : Fin n → ℝ) (Q : unitaryGroup (Fin n) ℂ)
    (g : Good d Q.val) : TakagiBlocks d where
  zeroBlock := ⟨_, (unitary_iff d Q.val g.1).mp Q.property 0⟩
  positiveBlock t hp := by
    let L := cut d Q.val t
    let R := L.map Complex.re
    have eq : R.map Complex.ofRealHom = L := by
      ext i j; apply Complex.ext
      · simp [R, L]
      · change 0 = (Q.val i.val j.val).im; exact (g.2 i j (i.property.symm ▸ hp)).symm
    refine ⟨R, (cast_orth R).mp ?_⟩; rw [eq]; exact (unitary_iff d _ g.1).mp Q.property t

private lemma matrix_extract (hd : ∀ i, 0 ≤ d i) (Q : unitaryGroup (Fin n) ℂ) (g : Good d Q.val) :
    (extract d Q g).matrix = Q.val := by
  ext i j; by_cases e : d j = d i
  · by_cases hz : d i = 0
    · simp [matrix, e, hz, extract, cut]
    · have hp : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hz)
      simp only [matrix, of_apply, dite_eq_left e, dite_eq_right hz, dite_eq_left hp]
      apply Complex.ext
      · rfl
      · exact (g.2 i j hp).symm
  · rw [off_matrix _ _ _ (Ne.symm e), g.1 i j (Ne.symm e)]

private lemma matrix_inj (hd : ∀ i, 0 ≤ d i) : Function.Injective (@matrix n d) := by
  intro B C h
  have eq (t : ℝ) := congrArg (fun M => cut d M t) h
  simp only [cut_matrix _ hd] at eq
  apply TakagiBlocks.ext
  · exact Subtype.ext (by simpa [blocks] using eq 0)
  · funext t hp; apply Subtype.ext; ext i j
    have he := congrArg (fun M : Matrix (Fib d t) (Fib d t) ℂ => M i j) (eq t)
    apply Complex.ofReal_injective; simpa [blocks, hp.ne', hp] using he

private abbrev act (U : unitaryGroup (Fin n) ℂ) (X : Mat n) := U.val * X * U.valᵀ

private lemma act_mul (U V : unitaryGroup (Fin n) ℂ) (X : Mat n) :
    act (U * V) X = act U (act V X) := by simp [act, transpose_mul, mul_assoc]

private lemma relative (U V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) :
    act V (D d) = act U (D d) ↔ act (U⁻¹ * V) (D d) = D d := by
  constructor
  · intro h; rw [act_mul, h, ← act_mul, inv_mul_cancel]; simp [act]
  · intro h; have e := congrArg (act U) h; rwa [← act_mul, mul_inv_cancel_left] at e

/-- **Unitary-congruence stabilizer of a nonnegative diagonal.** A unitary matrix $Q$ fixes
$D=\operatorname{diag}(d_i)$ by $QDQ^T=D$ exactly when entries between unequal values vanish
and every row on a positive level has real entries. On each positive level its diagonal block
is therefore real orthogonal; on the zero level the block need only be unitary. -/
public theorem fixes_diagonal_iff (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (Q : unitaryGroup (Fin n) ℂ) :
    Q.val * diagonal (fun i => (d i : ℂ)) * Q.valᵀ = diagonal (fun i => (d i : ℂ)) ↔
      (∀ i j, d i ≠ d j → Q.val i j = 0) ∧ (∀ i j, 0 < d i → (Q.val i j).im = 0) :=
  condition Q d hd

/-- **Independent block choices preserve Takagi data.** Every choice of the real orthogonal
and complex unitary blocks gives a unitary matrix $Q$ satisfying $QDQ^T=D$ for the fixed
nonnegative diagonal $D$. -/
public theorem unitary_and_fixes (B : TakagiBlocks d) (hd : ∀ i, 0 ≤ d i) :
    B.matrix ∈ unitaryGroup (Fin n) ℂ ∧
      B.matrix * diagonal (fun i => (d i : ℂ)) * B.matrixᵀ = diagonal (fun i => (d i : ℂ)) :=
  ⟨matrix_unit B hd, (condition ⟨_, matrix_unit B hd⟩ d hd).mpr (matrix_good B)⟩

end TakagiBlocks

open TakagiBlocks

/-- **All Takagi factors relative to one fixed factor.** Fix any nonnegative diagonal
$D=\operatorname{diag}(d_i)$ and a unitary factor $U$, so $A=UDU^T$. A matrix $V$ is unitary
and satisfies $A=VDV^T$ if and only if $V=UQ$ for a unique independent choice of real
orthogonal blocks on the positive levels of $D$ and a complex unitary block on its zero level.
Here $Q$ is the matrix assembled from those blocks in the original coordinate order.

Source: L. Dieci, A. Papini and A. Pugliese, *Takagi Factorization of Matrices Depending on
Parameters and Locating Degeneracies of Singular Values*, SIAM J. Matrix Anal. Appl. 43 (2022),
no. 3, 1148–1161, DOI 10.1137/21M1456273, read in
[arXiv:2110.15918v1](https://arxiv.org/pdf/2110.15918v1#page=2), Lemma 1.1 (uniqueness),
p. 2, describes the block freedom relative to an SVD, including arbitrary unitary freedom
at zero. The classification relative to a fixed Takagi factor is derived here. -/
public theorem takagiFactor_iff_unique_blocks (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : unitaryGroup (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ) :
    let D := diagonal (fun i => (d i : ℂ))
    (V ∈ unitaryGroup (Fin n) ℂ ∧ V * D * Vᵀ = U.val * D * U.valᵀ) ↔
      ∃! B : TakagiBlocks d, V = U.val * B.matrix := by
  intro D; constructor
  · rintro ⟨hv, eq⟩; let V' : unitaryGroup (Fin n) ℂ := ⟨V, hv⟩
    let Q := U⁻¹ * V'
    have g := (condition Q d hd).mp ((relative U V' d).mp eq)
    have hQ : U.val * Q.val = V := congrArg Subtype.val (mul_inv_cancel_left U V')
    refine ⟨extract d Q g, by dsimp only; rw [matrix_extract hd, hQ], fun B h => matrix_inj hd ?_⟩
    have he := congrArg (U⁻¹.val * ·) (h.symm.trans hQ.symm)
    rw [← mul_assoc, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, one_mul,
      ← mul_assoc, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val, one_mul] at he
    rw [matrix_extract hd]; exact he
  · rintro ⟨B, rfl, _⟩; let Q : unitaryGroup (Fin n) ℂ := ⟨B.matrix, matrix_unit B hd⟩
    refine ⟨(U * Q).property, ?_⟩
    change act (U * Q) D = act U D
    rw [act_mul]; exact congrArg (act U) ((condition Q d hd).mpr (matrix_good B))

/-- **Column signs for simple positive Takagi data.** Let $d_1,\ldots,d_n$ be pairwise distinct
positive reals, in any order, and $D=\operatorname{diag}(d_1,\ldots,d_n)$. For unitary $U,V$,
$VDV^{\mathsf T}=UDU^{\mathsf T}$ if and only if $V=U\operatorname{diag}(s_1,\ldots,s_n)$ with
every $s_i\in\{1,-1\}$, that is, each column of $V$ is the corresponding column of $U$ or its
negative.

Source: L. Dieci, A. Papini and A. Pugliese, *Takagi Factorization of Matrices Depending on
Parameters and Locating Degeneracies of Singular Values*, SIAM J. Matrix Anal. Appl. 43 (2022),
no. 3, 1148–1161, DOI 10.1137/21M1456273, read in
[arXiv:2110.15918v1](https://arxiv.org/pdf/2110.15918v1#page=2), Remark 1.2, p. 2. -/
public theorem takagiFactor_simple_iff_signs (d : Fin n → ℝ) (hp : ∀ i, 0 < d i)
    (inj : Function.Injective d) (U V : unitaryGroup (Fin n) ℂ) :
    let D := diagonal (fun i => (d i : ℂ))
    V.val * D * V.valᵀ = U.val * D * U.valᵀ ↔ ∃ s : Fin n → ℂ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ V.val = U.val * diagonal s := by
  intro D
  let Q := U⁻¹ * V
  have hq : U.val * Q.val = V.val := congrArg Subtype.val (mul_inv_cancel_left U V)
  have hrel := relative U V d
  constructor
  · intro h; obtain ⟨off, real⟩ := (condition Q d (fun i => (hp i).le)).mp (hrel.mp h)
    let s (i : Fin n) := Q.val i i
    have diag : Q.val = diagonal s := by
      ext i j; by_cases e : i = j
      · subst j; simp [s]
      · simp [diagonal_apply_ne _ e, off i j (fun h => e (inj h))]
    refine ⟨s, fun i => ?_, by rw [← diag, hq]⟩
    have hh := Q.property.2
    change Q.val * Q.valᴴ = 1 at hh
    rw [diag, diagonal_conjTranspose, diagonal_mul_diagonal] at hh
    have hi := congrArg (fun M : Mat n => M i i) hh
    have hc : star (s i) = s i := Complex.ext (by simp) (by simp [s, real _ _ (hp i)])
    apply mul_self_eq_one_iff.mp
    simpa only [diagonal_apply_eq, one_apply_eq, Pi.star_apply, hc] using hi
  · rintro ⟨s, hs, he⟩; apply hrel.mpr; apply (condition Q d (fun i => (hp i).le)).mpr
    have diag : Q.val = diagonal s := by
      have h := congrArg ((U⁻¹).val * ·) (hq.trans he)
      simpa only [← mul_assoc, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
        one_mul] using h
    rw [diag]; refine ⟨fun i j h => diagonal_apply_ne _ (fun e => h (congrArg d e)), ?_⟩
    intro i j _; by_cases e : i = j
    · subst j; rw [diagonal_apply_eq]; rcases hs i with h | h <;> simp [h]
    · rw [diagonal_apply_ne _ e]; rfl

/-- **Parametrization of ordered Takagi factors.** Let $A$ be a complex symmetric $n\times n$
matrix with singular values $\sigma_1\ge\cdots\ge\sigma_n$, and let
$D=\operatorname{diag}(\sigma_1,\ldots,\sigma_n)$. Some unitary $U$ satisfies
$A=UDU^{\mathsf T}$. For this $U$, a matrix $V$ is unitary with $VDV^{\mathsf T}=A$ if and only
if $V=UQ$, where $Q$ is assembled in the original coordinates from a unique choice of a real
orthogonal matrix on each set $\{i:\sigma_i=t\}$ with $t>0$ and a complex unitary matrix on
$\{i:\sigma_i=0\}$.

Source: L. Dieci, A. Papini and A. Pugliese, *Takagi Factorization of Matrices Depending on
Parameters and Locating Degeneracies of Singular Values*, SIAM J. Matrix Anal. Appl. 43 (2022),
no. 3, 1148–1161, DOI 10.1137/21M1456273, read in
[arXiv:2110.15918v1](https://arxiv.org/pdf/2110.15918v1#page=2), Lemma 1.1, pp. 1–2.
The parametrization relative to a fixed Takagi factor is derived here. -/
public theorem exists_takagi_with_all_factors (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.IsSymm) :
    let d := fun i : Fin n => A.toEuclideanLin.singularValues i.val
    let D := diagonal fun i => (d i : ℂ)
    ∃ U : unitaryGroup (Fin n) ℂ, A = U.val * D * U.valᵀ ∧ ∀ V : Matrix (Fin n) (Fin n) ℂ,
      (V ∈ unitaryGroup (Fin n) ℂ ∧ V * D * Vᵀ = A) ↔
        ∃! B : TakagiBlocks d, V = U.val * B.matrix := by
  intro d D; obtain ⟨U, hu⟩ := exists_autonne_takagi A ha
  refine ⟨U, hu, fun V => ?_⟩
  have h := takagiFactor_iff_unique_blocks d
    (fun i => A.toEuclideanLin.singularValues_nonneg i) U V
  exact ⟨fun ⟨hv, eq⟩ => h.mp ⟨hv, eq.trans hu⟩, fun hb =>
    ⟨(h.mpr hb).1, (h.mpr hb).2.trans hu.symm⟩⟩

end Matrix
