/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The set-theoretic salmon problem (Sturmfels, Open Problems in Algebraic Statistics)

B. Sturmfels, Open problems in algebraic statistics, Specific Problem (the salmon problem;
Pachter-Sturmfels, Conjecture 3.24): consider the variety of `4 × 4 × 4`-tables of tensor rank at
most `4`. There are certain known polynomials of degree at most nine which vanish on this variety.
Do they suffice to cut out the variety?
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SalmonSetTheoreticAMR146Problem0001Wanted

/-!
Source: B. Sturmfels, Open problems in algebraic statistics, in Emerging Applications of Algebraic
Geometry, IMA Vol. Math. Appl. 149 (2009), arXiv:0707.4558, Section 2, Specific Problem.
UnsolvedMath record UM-00800862 (`AMR-146-0001`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Tables are points of `ℂ^{64}` indexed by `Fin 4 × Fin 4 × Fin 4`. The variety of tables of tensor
rank at most `4` is the Zariski closure of the sums of four rank-one tables (the tables of border
rank at most `4`, the affine cone over the fourth secant variety of `ℙ³ × ℙ³ × ℙ³`), written as the
zero locus of the vanishing ideal. The source's known polynomials (its quintics, the
Landsberg-Manivel sextics and the generators of degree nine) are not named; the statement says that
the polynomials of total degree at most `9` vanishing on the variety cut it out, which is implied by
a positive answer to the source's question. The source's conclusion asks the question
'Set-theoretically? Ideal-theoretically?'; this module states the set-theoretic version, the one
Friedland and Gross proved.
-/

/-- `4 × 4 × 4` complex tables `(p_{ijk})`, as points of `ℂ^{64}`. -/
abbrev Table : Type := Fin 4 × Fin 4 × Fin 4 → ℂ

/-- The tables of tensor rank at most `4`: sums of four tables of the form `a ⊗ b ⊗ c`. -/
def rankAtMostFour : Set Table :=
  {T | ∃ a b c : Fin 4 → Fin 4 → ℂ, ∀ i j k, T (i, j, k) = ∑ r, a r i * b r j * c r k}

/-- The variety of `4 × 4 × 4` tables of tensor rank at most `4`: the common zero set of all
polynomials vanishing on `rankAtMostFour` (its Zariski closure, the affine cone over the fourth
secant variety of the Segre variety `ℙ³ × ℙ³ × ℙ³`). -/
noncomputable def salmonVariety : Set Table :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ rankAtMostFour)

/-- Sturmfels's Specific Problem (the salmon problem, set-theoretic form): polynomials of degree at
most `9` vanishing on the variety cut it out, that is, a table at which every polynomial of total
degree at most `9` vanishing on `rankAtMostFour` vanishes lies in the variety. -/
def degreeNineCutsOutSalmonVariety : Prop :=
  {T : Table | ∀ f ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour, f.totalDegree ≤ 9 →
      MvPolynomial.eval T f = 0} = salmonVariety

open MvPolynomial Matrix

/-! ### Slices, permutations and commutation equations -/

-- The common zero set of the polynomials of degree at most `9` in the vanishing ideal.
private def lowDegZero : Set Table :=
  {T : Table | ∀ f ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour, f.totalDegree ≤ 9 →
      MvPolynomial.eval T f = 0}

-- The slice `∑ₖ αₖ T(·, ·, k)` of a table along its third index.
private def slice3 (T : Table) (α : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ∑ k, α k * T (i, j, k)

-- Exchanging the first and third index.
private def e13 : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

-- Exchanging the second and third index.
private def e23 : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun x := (x.1, x.2.2, x.2.1)
  invFun x := (x.1, x.2.2, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

-- The matrix `∑ₖ αₖ x_{··k}` of linear forms.
private noncomputable def Xpoly (α : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ) :=
  Matrix.of fun i j => ∑ k, C (α k) * X (i, j, k)

-- Strassen's degree-five commutation polynomials.
private noncomputable def strassen (α β γ : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ) :=
  Xpoly β * adjugate (Xpoly α) * Xpoly γ - Xpoly γ * adjugate (Xpoly α) * Xpoly β

private theorem salmonVariety_subset_lowDegZero : salmonVariety ⊆ lowDegZero :=
  fun _ hT f hf _ => hT f hf

private theorem closure_subset_salmonVariety : closure rankAtMostFour ⊆ salmonVariety := by
  refine closure_minimal (fun T hT f hf => hf T hT) ?_
  have : salmonVariety = ⋂ f ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour,
      {T : Table | eval T f = 0} := by
    ext T
    simp only [salmonVariety, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const

private theorem comp_e13_mem {T : Table} (hT : T ∈ rankAtMostFour) : T ∘ e13 ∈ rankAtMostFour := by
  obtain ⟨a, b, c, h⟩ := hT
  refine ⟨c, b, a, fun i j k => ?_⟩
  simp only [Function.comp_apply, e13, Equiv.coe_fn_mk, h]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem comp_e23_mem {T : Table} (hT : T ∈ rankAtMostFour) : T ∘ e23 ∈ rankAtMostFour := by
  obtain ⟨a, b, c, h⟩ := hT
  refine ⟨a, c, b, fun i j k => ?_⟩
  simp only [Function.comp_apply, e23, Equiv.coe_fn_mk, h]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem lowDegZero_comp (e : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4)
    (he : ∀ S ∈ rankAtMostFour, S ∘ e ∈ rankAtMostFour) {T : Table} (hT : T ∈ lowDegZero) :
    T ∘ e ∈ lowDegZero := by
  intro f hf hdeg
  have h1 : rename e f ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour := by
    rw [mem_vanishingIdeal_iff]
    intro S hS
    rw [aeval_rename]
    exact hf _ (he S hS)
  have := hT (rename e f) h1 ((totalDegree_rename_le e f).trans hdeg)
  rwa [eval_rename] at this

private theorem mem_salmonVariety_of_comp (e : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4)
    (he : ∀ S ∈ rankAtMostFour, S ∘ e.symm ∈ rankAtMostFour) {T : Table}
    (hT : T ∘ e ∈ salmonVariety) : T ∈ salmonVariety := by
  intro f hf
  have h1 : rename e.symm f ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour := by
    rw [mem_vanishingIdeal_iff]
    intro S hS
    rw [aeval_rename]
    exact hf _ (he S hS)
  have := hT _ h1
  rw [aeval_rename] at this
  have hc : (T ∘ e) ∘ e.symm = T := by
    ext x
    simp
  rwa [hc] at this

private theorem Xpoly_map_eval (T : Table) (δ : Fin 4 → ℂ) :
    (eval T).mapMatrix (Xpoly δ) = slice3 T δ := by
  ext i j
  simp [Xpoly, slice3]

private theorem strassen_map_eval (T : Table) (α β γ : Fin 4 → ℂ) :
    (strassen α β γ).map (eval T) =
      slice3 T β * adjugate (slice3 T α) * slice3 T γ -
        slice3 T γ * adjugate (slice3 T α) * slice3 T β := by
  change (eval T).mapMatrix (strassen α β γ) = _
  simp only [strassen, map_sub, map_mul, RingHom.map_adjugate, Xpoly_map_eval]

-- On a table of rank at most four, each slice is `Aᵀ * D * B` with `D` diagonal.
private theorem slice3_eq_of_mem {S : Table} {a b c : Fin 4 → Fin 4 → ℂ}
    (h : ∀ i j k, S (i, j, k) = ∑ r, a r i * b r j * c r k) (δ : Fin 4 → ℂ) :
    slice3 S δ = (Matrix.of a)ᵀ * diagonal (fun r => ∑ k, δ k * c r k) * Matrix.of b := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [slice3, of_apply, h, Matrix.mul_diagonal, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

private theorem diagonal_mul_diagonal_mul (x y : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    diagonal x * (diagonal y * M) = diagonal (fun r => x r * y r) * M := by
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]

private theorem sandwich (A B : Matrix (Fin 4) (Fin 4) ℂ) (x y z : Fin 4 → ℂ) :
    A * diagonal x * B * adjugate (A * diagonal y * B) * (A * diagonal z * B) =
      (A.det * B.det) •
        (A * diagonal (fun r => x r * (∏ j ∈ Finset.univ.erase r, y j) * z r) * B) := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_diagonal]
  have e : A * diagonal x * B * (adjugate B * (diagonal (fun r => ∏ j ∈ Finset.univ.erase r, y j) *
      adjugate A)) * (A * diagonal z * B) = A * diagonal x * (B * adjugate B) *
      diagonal (fun r => ∏ j ∈ Finset.univ.erase r, y j) * (adjugate A * A) * diagonal z * B := by
    simp only [Matrix.mul_assoc]
  rw [e, mul_adjugate, adjugate_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc,
    diagonal_mul_diagonal_mul]

private theorem strassen_eq_of_mem {S : Table} (hS : S ∈ rankAtMostFour) (α β γ : Fin 4 → ℂ) :
    slice3 S β * adjugate (slice3 S α) * slice3 S γ =
      slice3 S γ * adjugate (slice3 S α) * slice3 S β := by
  obtain ⟨a, b, c, h⟩ := hS
  simp only [slice3_eq_of_mem h, sandwich, mul_comm, mul_left_comm]

private theorem totalDegree_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ)) (d : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ Fintype.card n * d := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  have hp : (∏ i, M (σ i) i).totalDegree ≤ Fintype.card n * d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => h _ _
      _ = Fintype.card n * d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact hp
  · rw [hs, Units.neg_smul, one_smul, totalDegree_neg]
    exact hp

private theorem totalDegree_mul_apply_le {M N : Matrix (Fin 4) (Fin 4)
    (MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ)} {dM dN : ℕ}
    (hM : ∀ i j, (M i j).totalDegree ≤ dM) (hN : ∀ i j, (N i j).totalDegree ≤ dN) (i j : Fin 4) :
    ((M * N) i j).totalDegree ≤ dM + dN := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun l _ =>
    (totalDegree_mul _ _).trans (add_le_add (hM _ _) (hN _ _))

private theorem Xpoly_totalDegree (δ : Fin 4 → ℂ) (i j : Fin 4) :
    (Xpoly δ i j).totalDegree ≤ 1 := by
  simp only [Xpoly, of_apply]
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

private theorem adjugate_Xpoly_totalDegree (δ : Fin 4 → ℂ) (i j : Fin 4) :
    (adjugate (Xpoly δ) i j).totalDegree ≤ 4 := by
  rw [adjugate_apply]
  refine (totalDegree_det_le _ 1 fun k l => ?_).trans (by simp)
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact Xpoly_totalDegree δ k l

private theorem strassen_mem (α β γ : Fin 4 → ℂ) (i j : Fin 4) :
    strassen α β γ i j ∈ MvPolynomial.vanishingIdeal ℂ rankAtMostFour := by
  rw [mem_vanishingIdeal_iff]
  intro S hS
  change eval S (strassen α β γ i j) = 0
  have := congrFun (congrFun (strassen_map_eval S α β γ) i) j
  rw [Matrix.map_apply] at this
  rw [this, strassen_eq_of_mem hS, sub_self, Matrix.zero_apply]

private theorem strassen_totalDegree (α β γ : Fin 4 → ℂ) (i j : Fin 4) :
    (strassen α β γ i j).totalDegree ≤ 9 := by
  have h6 : ∀ δ ε ζ : Fin 4 → ℂ, ∀ i j,
      ((Xpoly δ * adjugate (Xpoly ε) * Xpoly ζ) i j).totalDegree ≤ 6 := fun δ ε ζ =>
    totalDegree_mul_apply_le
      (totalDegree_mul_apply_le (Xpoly_totalDegree δ) (adjugate_Xpoly_totalDegree ε))
      (Xpoly_totalDegree ζ)
  simp only [strassen, Matrix.sub_apply]
  exact (totalDegree_sub _ _).trans (max_le ((h6 _ _ _ _ _).trans (by norm_num))
    ((h6 _ _ _ _ _).trans (by norm_num)))

private theorem strassen_of_mem_lowDegZero {T : Table} (hT : T ∈ lowDegZero)
    (α β γ : Fin 4 → ℂ) :
    slice3 T β * adjugate (slice3 T α) * slice3 T γ =
      slice3 T γ * adjugate (slice3 T α) * slice3 T β := by
  have h0 : (strassen α β γ).map (eval T) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact hT _ (strassen_mem α β γ i j) (strassen_totalDegree α β γ i j)
  rw [strassen_map_eval] at h0
  exact sub_eq_zero.mp h0

/-! ### One-parameter limits -/

-- A point of a parametrised curve at `0` lies in the closure of the points off a countable set.
private theorem mem_closure_of_param {α : Type*} [TopologicalSpace α] {s : Set α} (F : ℂ → α)
    (hF : Continuous F) (B : Set ℂ) (hB : B.Countable) (hs : ∀ t ∉ B, F t ∈ s) :
    F 0 ∈ closure s := by
  have h0 : (0 : ℂ) ∈ closure Bᶜ := by
    rw [(hB.dense_compl ℂ).closure_eq]
    exact Set.mem_univ _
  exact closure_mono (Set.image_subset_iff.mpr fun t ht => hs t ht)
    (image_closure_subset_closure_image hF ⟨0, h0, rfl⟩)

/-! ### Commuting triples of matrices of size at most four -/

-- Families of `m` simultaneously diagonalizable `n × n` matrices.
private def simulDiagN (n m : ℕ) : Set (Fin m → Matrix (Fin n) (Fin n) ℂ) :=
  {Z | ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ ∃ D : Fin m → Fin n → ℂ,
      ∀ i, Z i = S * Matrix.diagonal (D i) * S⁻¹}

-- The block-diagonal triple with blocks `Z₁` and `Z₂`.
private def blockTriple {a b : ℕ} (Z₁ : Fin 3 → Matrix (Fin a) (Fin a) ℂ)
    (Z₂ : Fin 3 → Matrix (Fin b) (Fin b) ℂ) : Fin 3 → Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (Z₁ i) 0 0 (Z₂ i))

private theorem closure_simulDiagN_conj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : IsUnit U.det) {Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ closure (simulDiagN n 3)) : (fun i => U * Z i * U⁻¹) ∈ closure (simulDiagN n 3) := by
  have hcont : Continuous fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ => fun i => U * W i * U⁻¹ :=
    continuous_pi fun i => (continuous_const.matrix_mul (continuous_apply i)).matrix_mul
      continuous_const
  have himage : (fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ => fun i => U * W i * U⁻¹) ''
      simulDiagN n 3 ⊆ simulDiagN n 3 := by
    rintro _ ⟨W, ⟨S, hS, D, hD⟩, rfl⟩
    refine ⟨U * S, ?_, D, fun i => ?_⟩
    · rw [Matrix.det_mul]
      exact hU.mul hS
    · change U * W i * U⁻¹ = _
      rw [hD, Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
  exact closure_mono himage (image_closure_subset_closure_image hcont ⟨_, hZ, rfl⟩)

private theorem closure_simulDiagN_affine {n : ℕ} (L : Fin 3 → Fin 3 → ℂ) (c : Fin 3 → ℂ)
    {Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ closure (simulDiagN n 3)) :
    (fun i => ∑ j, L i j • Z j + c i • (1 : Matrix (Fin n) (Fin n) ℂ)) ∈
      closure (simulDiagN n 3) := by
  have hcont : Continuous fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ =>
      fun i => ∑ j, L i j • W j + c i • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    fun_prop
  have himage : (fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ =>
      fun i => ∑ j, L i j • W j + c i • (1 : Matrix (Fin n) (Fin n) ℂ)) '' simulDiagN n 3 ⊆
      simulDiagN n 3 := by
    rintro _ ⟨W, ⟨S, hS, D, hD⟩, rfl⟩
    refine ⟨S, hS, fun i r => ∑ j, L i j * D j r + c i, fun i => ?_⟩
    have hdiag : diagonal (fun r => ∑ j, L i j * D j r + c i) =
        ∑ j, L i j • diagonal (D j) + c i • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [Matrix.sum_apply]
      · simp [diagonal_apply_ne _ hpq, Matrix.sum_apply, Matrix.one_apply_ne hpq]
    rw [hdiag]
    simp only [hD, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv _ hS]
  exact closure_mono himage (image_closure_subset_closure_image hcont ⟨_, hZ, rfl⟩)

private theorem blockTriple_mem_closure {a b : ℕ} {Z₁ : Fin 3 → Matrix (Fin a) (Fin a) ℂ}
    {Z₂ : Fin 3 → Matrix (Fin b) (Fin b) ℂ} (h₁ : Z₁ ∈ closure (simulDiagN a 3))
    (h₂ : Z₂ ∈ closure (simulDiagN b 3)) : blockTriple Z₁ Z₂ ∈ closure (simulDiagN (a + b) 3) := by
  let Φ : (Fin 3 → Matrix (Fin a) (Fin a) ℂ) × (Fin 3 → Matrix (Fin b) (Fin b) ℂ) →
      Fin 3 → Matrix (Fin (a + b)) (Fin (a + b)) ℂ := fun W => blockTriple W.1 W.2
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => ?_
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks
      ((continuous_apply i).comp continuous_fst) continuous_const continuous_const
      ((continuous_apply i).comp continuous_snd)) _ _
  have himage : Φ '' (simulDiagN a 3 ×ˢ simulDiagN b 3) ⊆ simulDiagN (a + b) 3 := by
    rintro _ ⟨⟨W₁, W₂⟩, ⟨⟨S₁, hS₁, D₁, hD₁⟩, ⟨S₂, hS₂, D₂, hD₂⟩⟩, rfl⟩
    set e := (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
    let S := Matrix.reindex e e (Matrix.fromBlocks S₁ 0 0 S₂)
    let Sinv := Matrix.reindex e e (Matrix.fromBlocks S₁⁻¹ 0 0 S₂⁻¹)
    have hSS : S * Sinv = 1 := by
      simp only [S, Sinv, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply,
        Matrix.mul_nonsing_inv _ hS₁, Matrix.mul_nonsing_inv _ hS₂, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    have hSu : IsUnit S.det := by
      simp only [S, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
      exact hS₁.mul hS₂
    have hinv : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hSS
    refine ⟨S, hSu, fun i => Sum.elim (D₁ i) (D₂ i) ∘ e.symm, fun i => ?_⟩
    rw [hinv]
    simp only at hD₁ hD₂
    have hblock : Matrix.fromBlocks (W₁ i) 0 0 (W₂ i) =
        Matrix.fromBlocks S₁ 0 0 S₂ * Matrix.diagonal (Sum.elim (D₁ i) (D₂ i)) *
          Matrix.fromBlocks S₁⁻¹ 0 0 S₂⁻¹ := by
      rw [← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [hD₁, hD₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    change Matrix.reindex e e (Matrix.fromBlocks (W₁ i) 0 0 (W₂ i)) = _
    rw [hblock, ← Matrix.submatrix_diagonal_equiv]
    simp only [S, Sinv, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hmem : (Z₁, Z₂) ∈ closure (simulDiagN a 3 ×ˢ simulDiagN b 3) := by
    rw [closure_prod_eq]
    exact ⟨h₁, h₂⟩
  exact closure_mono himage (image_closure_subset_closure_image hΦ ⟨_, hmem, rfl⟩)

-- A commuting triple one of whose matrices has two distinct eigenvalues is conjugate to a
-- block-diagonal triple with two smaller blocks.
private theorem exists_split {n : ℕ} (Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hZ : ∀ i j, Z i * Z j = Z j * Z i) (i : Fin 3) (hi : ∀ μ : ℂ, ¬ IsNilpotent (Z i - μ • 1))
    (hn : 0 < n) :
    ∃ a b : ℕ, ∃ h : a + b = n, 0 < a ∧ 0 < b ∧ ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnit U.det ∧
      ∃ Z₁ : Fin 3 → Matrix (Fin a) (Fin a) ℂ, ∃ Z₂ : Fin 3 → Matrix (Fin b) (Fin b) ℂ,
        (∀ i j, Z₁ i * Z₁ j = Z₁ j * Z₁ i) ∧ (∀ i j, Z₂ i * Z₂ j = Z₂ j * Z₂ i) ∧
        ∀ j, Z j = U * Matrix.reindex (finCongr h) (finCongr h) (blockTriple Z₁ Z₂ j) * U⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLinAlgEquiv' (Z i))
  set A := Z i - μ • (1 : Matrix (Fin n) (Fin n) ℂ) with hAdef
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A with hfdef
  obtain ⟨k, hk1, hcompl⟩ :
      ∃ k, 1 ≤ k ∧ IsCompl (LinearMap.ker (f ^ k)) (LinearMap.range (f ^ k)) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  set K := LinearMap.ker (f ^ k) with hKdef
  set R := LinearMap.range (f ^ k) with hRdef
  have hcomm : ∀ j, (f ^ k) * Matrix.toLinAlgEquiv' (Z j) =
      Matrix.toLinAlgEquiv' (Z j) * f ^ k := by
    intro j
    have hA : Commute A (Z j) := by
      simp only [Commute, SemiconjBy, hAdef, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZ i j]
    have hAk := (hA.pow_left k).map (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _)
    simpa [hfdef, map_pow] using hAk.eq
  have hKinv : ∀ j, ∀ x ∈ K, Z j *ᵥ x ∈ K := by
    intro j x hx
    have h := congrArg (fun g : Module.End ℂ (Fin n → ℂ) => g x) (hcomm j)
    simp only [mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply] at h
    rw [hKdef, LinearMap.mem_ker] at hx ⊢
    rw [h, hx, Matrix.mulVec_zero]
  have hRinv : ∀ j, ∀ y ∈ R, Z j *ᵥ y ∈ R := by
    intro j y hy
    obtain ⟨x, rfl⟩ := hy
    have h := congrArg (fun g : Module.End ℂ (Fin n → ℂ) => g x) (hcomm j)
    simp only [mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply] at h
    exact ⟨Z j *ᵥ x, h⟩
  set a := Module.finrank ℂ K
  set b := Module.finrank ℂ R
  have hab : a + b = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  let b₁ : Module.Basis (Fin a) ℂ K := Module.finBasisOfFinrankEq ℂ K rfl
  let b₂ : Module.Basis (Fin b) ℂ R := Module.finBasisOfFinrankEq ℂ R rfl
  let vecs : Fin a ⊕ Fin b → (Fin n → ℂ) :=
    Sum.elim (fun l => (b₁ l : Fin n → ℂ)) (fun l => (b₂ l : Fin n → ℂ))
  have hli : LinearIndependent ℂ vecs := by
    refine LinearIndependent.sum_type (b₁.linearIndependent.map' K.subtype K.ker_subtype)
      (b₂.linearIndependent.map' R.subtype R.ker_subtype) ?_
    refine hcompl.disjoint.mono ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact (b₁ l).2
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact (b₂ l).2
  set e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab) with hedef
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => vecs (e.symm c) r
  have hU : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    have : U.col = vecs ∘ e.symm := by
      funext c r
      rfl
    rw [this]
    exact hli.comp _ e.symm.injective
  let Z₁ : Fin 3 → Matrix (Fin a) (Fin a) ℂ := fun j =>
    Matrix.of fun l l' => b₁.repr ⟨Z j *ᵥ b₁ l', hKinv j _ (b₁ l').2⟩ l
  let Z₂ : Fin 3 → Matrix (Fin b) (Fin b) ℂ := fun j =>
    Matrix.of fun l l' => b₂.repr ⟨Z j *ᵥ b₂ l', hRinv j _ (b₂ l').2⟩ l
  have hexp₁ : ∀ j l', Z j *ᵥ (b₁ l' : Fin n → ℂ) = ∑ l, Z₁ j l l' • (b₁ l : Fin n → ℂ) := by
    intro j l'
    have h := b₁.sum_repr ⟨Z j *ᵥ b₁ l', hKinv j _ (b₁ l').2⟩
    have h' := congrArg (fun x : K => (x : Fin n → ℂ)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    exact h'.symm
  have hexp₂ : ∀ j l', Z j *ᵥ (b₂ l' : Fin n → ℂ) = ∑ l, Z₂ j l l' • (b₂ l : Fin n → ℂ) := by
    intro j l'
    have h := b₂.sum_repr ⟨Z j *ᵥ b₂ l', hRinv j _ (b₂ l').2⟩
    have h' := congrArg (fun x : R => (x : Fin n → ℂ)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    exact h'.symm
  let B : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun j =>
    Matrix.reindex (finCongr hab) (finCongr hab) (blockTriple Z₁ Z₂ j)
  have hB : ∀ j, B j = (Matrix.fromBlocks (Z₁ j) 0 0 (Z₂ j)).submatrix e.symm e.symm := by
    intro j
    rfl
  have hZU : ∀ j, Z j * U = U * B j := by
    intro j
    ext r c
    have hL : (Z j * U) r c = (Z j *ᵥ vecs (e.symm c)) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Matrix.of_apply]
    have hR : (U * B j) r c =
        ∑ s, vecs s r * Matrix.fromBlocks (Z₁ j) 0 0 (Z₂ j) s (e.symm c) := by
      rw [hB j, Matrix.mul_apply, ← e.sum_comp]
      simp only [U, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply]
    rw [hL, hR]
    rcases e.symm c with l' | l'
    · simp only [vecs, Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [hexp₁ j l']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · simp only [vecs, Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [hexp₂ j l']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hZeq : ∀ j, Z j = U * B j * U⁻¹ := by
    intro j
    rw [← hZU j, Matrix.mul_nonsing_inv_cancel_right _ _ hU]
  have hBcomm : ∀ j j', B j * B j' = B j' * B j := by
    intro j j'
    have h := hZ j j'
    rw [hZeq j, hZeq j'] at h
    have h2 : U * (B j * B j') * U⁻¹ = U * (B j' * B j) * U⁻¹ := by
      simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU] using h
    have h3 := congrArg (fun M => U⁻¹ * M * U) h2
    simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU,
      Matrix.nonsing_inv_mul _ hU, Matrix.mul_one] using h3
  have hblk : ∀ j j', Matrix.fromBlocks (Z₁ j * Z₁ j') 0 0 (Z₂ j * Z₂ j') =
      Matrix.fromBlocks (Z₁ j' * Z₁ j) 0 0 (Z₂ j' * Z₂ j) := by
    intro j j'
    have h := hBcomm j j'
    simp only [hB, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add] at h
    have h' := congrArg (fun M => M.submatrix e e) h
    simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using h'
  have ha : 0 < a := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hfv : f v = 0 := by
      have h := hv.apply_eq_smul
      simp only [hfdef, hAdef, Matrix.toLinAlgEquiv'_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec] at h ⊢
      rw [h, sub_self]
    have hvK : v ∈ K := by
      rw [hKdef, LinearMap.mem_ker]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, mul_apply_eq_comp, hfv, map_zero]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hvK⟩, fun h0 => hv.2 (congrArg Subtype.val h0)⟩
  have hb : 0 < b := by
    refine Nat.pos_of_ne_zero fun hb0 => hi μ ⟨k, ?_⟩
    have hR0 : R = ⊥ := Submodule.finrank_eq_zero.mp hb0
    have hf0 : f ^ k = 0 := LinearMap.range_eq_bot.mp hR0
    apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).injective
    rw [map_pow, map_zero]
    exact hf0
  refine ⟨a, b, hab, ha, hb, U, hU, Z₁, Z₂, fun j j' => ?_, fun j j' => ?_, hZeq⟩
  · exact (Matrix.fromBlocks_inj.mp (hblk j j')).1
  · exact (Matrix.fromBlocks_inj.mp (hblk j j')).2.2.2

private theorem pow_card_eq_zero_of_nilpotent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsNilpotent M) : M ^ n = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
  rw [isNilpotent_iff_eq_zero, sub_eq_zero] at h
  have h' := Matrix.aeval_self_charpoly M
  rwa [h, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h'

-- The entries of `(P + s • M - ((tr P + s tr M) / n) • 1) ^ n` are polynomials in `s`.
private theorem shifted_pow_poly {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ G : Matrix (Fin n) (Fin n) (Polynomial ℂ), ∀ s : ℂ, G.map (Polynomial.eval s) =
      (P + s • M - ((P.trace + s * M.trace) / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n := by
  refine ⟨(P.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C -
    (Polynomial.C (1 / (n : ℂ)) * (Polynomial.C P.trace + Polynomial.X * Polynomial.C M.trace)) •
      (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))) ^ n, fun s => ?_⟩
  rw [← Polynomial.coe_evalRingHom, ← RingHom.mapMatrix_apply, map_pow]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, div_eq_inv_mul]
    ring
  · simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
    ring

-- Perturbing the first matrix of a commuting triple by a non-local matrix commuting with the
-- other two makes the triple non-local, except for countably many perturbation sizes.
private theorem perturb_local_mem_closure {n : ℕ}
    (hNL : ∀ W : Fin 3 → Matrix (Fin n) (Fin n) ℂ, (∀ i j, W i * W j = W j * W i) →
      (∃ i, ∀ μ : ℂ, ¬ IsNilpotent (W i - μ • 1)) → W ∈ closure (simulDiagN n 3))
    (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i j, N i * N j = N j * N i)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : ∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1))
    (h1 : P * N 1 = N 1 * P) (h2 : P * N 2 = N 2 * P) : N ∈ closure (simulDiagN n 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact subset_closure ⟨1, by simp, fun _ => 0, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨G, hG⟩ := shifted_pow_poly P (N 0)
  have hH0 : (P - (P.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n ≠ 0 := fun h =>
    hP _ ⟨n, h⟩
  have hG0 : G.map (Polynomial.eval 0) ≠ 0 := by
    rw [hG]
    simpa using hH0
  obtain ⟨a, b, hab⟩ : ∃ a b, (G.map (Polynomial.eval 0)) a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG0 (Matrix.ext hcon)
  have hGab : G a b ≠ 0 := fun h => hab (by simp [h])
  let F : ℂ → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun ε => ![N 0 + ε • P, N 1, N 2]
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, cons_val_zero, F, Fin.mk_one,
      cons_val_one, Fin.reduceFinMk, cons_val] <;> fun_prop
  have hF0 : F 0 = N := by
    funext i
    fin_cases i <;> simp [F]
  let B : Set ℂ := {0} ∪ (fun s => s⁻¹) '' {s | (G a b).eval s = 0}
  have hB : B.Countable := by
    refine (Set.countable_singleton 0).union (Set.Countable.image ?_ _)
    refine ((G a b).roots.toFinset.finite_toSet.subset fun s hs => ?_).countable
    simpa [Polynomial.mem_roots hGab] using hs
  have hgood : ∀ ε ∉ B, F ε ∈ closure (simulDiagN n 3) := by
    intro ε hε
    have hε0 : ε ≠ 0 := fun h => hε (Or.inl h)
    have hεG : (G a b).eval ε⁻¹ ≠ 0 := fun h => hε (Or.inr ⟨ε⁻¹, h, inv_inv ε⟩)
    have c01 : (N 0 + ε • P) * N 1 = N 1 * (N 0 + ε • P) := by
      rw [add_mul, mul_add, hN 0 1, Matrix.smul_mul, Matrix.mul_smul, h1]
    have c02 : (N 0 + ε • P) * N 2 = N 2 * (N 0 + ε • P) := by
      rw [add_mul, mul_add, hN 0 2, Matrix.smul_mul, Matrix.mul_smul, h2]
    refine hNL (F ε) (fun i j => ?_) ⟨0, fun μ hμ => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [rfl, c01, c02, c01.symm, rfl, hN 1 2, c02.symm, hN 2 1, rfl]
    · simp only [F, Matrix.cons_val_zero] at hμ
      have htr : (N 0 + ε • P - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 :=
        isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hμ)
      have hpow := pow_card_eq_zero_of_nilpotent hμ
      have hμeq : μ = ε * ((P.trace + ε⁻¹ * (N 0).trace) / n) := by
        simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul] at htr
        have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
        linear_combination -htr
      have hsplit : N 0 + ε • P - μ • (1 : Matrix (Fin n) (Fin n) ℂ) =
          ε • (P + ε⁻¹ • N 0 - ((P.trace + ε⁻¹ * (N 0).trace) / n) •
            (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [hμeq, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hε0, one_smul, smul_smul]
        abel
      rw [hsplit, smul_pow, ← hG ε⁻¹] at hpow
      have hab' := congrFun (congrFun hpow a) b
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul,
        mul_eq_zero, pow_eq_zero_iff', hε0, false_and, false_or] at hab'
      exact hεG hab'
  rw [← hF0]
  exact closure_minimal (fun x hx => hx) isClosed_closure
    (mem_closure_of_param F hF B hB hgood)

/-! ### Polynomials in a matrix with a cyclic vector, any size -/

-- The matrix with columns `v, R v, …, R ^ (n - 1) v`.
private def krylovN {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => ((R ^ (k : ℕ)) *ᵥ v) i

-- The companion matrix with columns `e₁, …, e_{n-1}, c`.
private def companionN {n : ℕ} (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => if (k : ℕ) + 1 < n then (if (i : ℕ) = k + 1 then 1 else 0) else c i

private theorem mul_krylovN {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : IsUnit (krylovN R v).det) :
    R * krylovN R v = krylovN R v * companionN ((krylovN R v)⁻¹ *ᵥ ((R ^ n) *ᵥ v)) := by
  set K := krylovN R v
  set c := K⁻¹ *ᵥ ((R ^ n) *ᵥ v)
  have hK : K *ᵥ c = (R ^ n) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv, Matrix.one_mulVec]
  ext i k
  have hL : (R * K) i k = ((R ^ ((k : ℕ) + 1)) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [K, krylovN, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hL, Matrix.mul_apply]
  by_cases hk : (k : ℕ) + 1 < n
  · simp only [companionN, Matrix.of_apply, ite_eq_left hk]
    rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, hk⟩]
    · simp [K, krylovN]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ k + 1 := fun h => hj (Fin.ext h)
      simp [hj']
    · simp
  · have hkn : (k : ℕ) + 1 = n := by
      have := k.isLt
      omega
    simp only [companionN, Matrix.of_apply, ite_eq_right hk]
    have hs : ∑ j, K i j * c j = (K *ᵥ c) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hs, hK, hkn]

private theorem vandermonde_mul_companionN {n : ℕ} (c μ : Fin n → ℂ)
    (hμ : ∀ i, μ i ^ n = ∑ j, c j * μ i ^ (j : ℕ)) :
    vandermonde μ * companionN c = diagonal μ * vandermonde μ := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_mul, vandermonde_apply]
  by_cases hk : (k : ℕ) + 1 < n
  · simp only [companionN, Matrix.of_apply, ite_eq_left hk, vandermonde_apply]
    rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, hk⟩]
    · simp [pow_succ, mul_comm]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ k + 1 := fun h => hj (Fin.ext h)
      simp [hj']
    · simp
  · have hkn : (k : ℕ) + 1 = n := by
      have := k.isLt
      omega
    simp only [companionN, Matrix.of_apply, ite_eq_right hk, vandermonde_apply]
    rw [← pow_succ', hkn, hμ i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

-- The polynomial `X ^ n - ∑ⱼ cⱼ X ^ j`.
private noncomputable def compPoly {n : ℕ} (c : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ n - ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private theorem compPoly_sum_degree_lt {n : ℕ} (c : Fin n → ℂ) :
    (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree < (n : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).mpr fun j _ => ?_)
  · exact WithBot.bot_lt_coe n
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast j.isLt)

private theorem compPoly_natDegree {n : ℕ} (c : Fin n → ℂ) : (compPoly c).natDegree = n := by
  unfold compPoly
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
  exact compPoly_sum_degree_lt c

private theorem compPoly_monic {n : ℕ} (c : Fin n → ℂ) : (compPoly c).Monic :=
  Polynomial.monic_X_pow_sub (compPoly_sum_degree_lt c)

private theorem eval_compPoly {n : ℕ} (c : Fin n → ℂ) (x : ℂ) :
    (compPoly c).eval x = x ^ n - ∑ j, c j * x ^ (j : ℕ) := by
  simp [compPoly, Polynomial.eval_finsetSum]

-- The first standard basis vector.
private def e0 {n : ℕ} (hn : 0 < n) : Fin n → ℂ := Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ)

private theorem compPoly_add_e0 {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) (t : ℂ) :
    compPoly (c + t • e0 hn) = compPoly c - Polynomial.C t := by
  unfold compPoly
  have h : ∑ j : Fin n, Polynomial.C ((c + t • e0 hn) j) * Polynomial.X ^ (j : ℕ) =
      ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + Polynomial.C t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [e0]
    · intro j _ hj
      simp [e0, hj]
    · simp
  rw [h]
  ring

-- Off a countable set of `t`, the polynomial of `c + t • e₀` has `n` distinct roots.
private theorem exists_distinct_roots {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ t ∉ B, ∃ μ : Fin n → ℂ, Function.Injective μ ∧
      ∀ i, μ i ^ n = ∑ j, (c + t • e0 hn) j * μ i ^ (j : ℕ) := by
  set f := compPoly c
  have hf' : Polynomial.derivative f ≠ 0 := by
    intro h
    have hdeg : f.natDegree = n := compPoly_natDegree c
    have h0 : f.natDegree = 0 := Polynomial.derivative_eq_zero.mp h
    omega
  refine ⟨f.eval '' {x | (Polynomial.derivative f).eval x = 0}, ?_, fun t ht => ?_⟩
  · refine Set.Countable.image ?_ _
    refine ((Polynomial.derivative f).roots.toFinset.finite_toSet.subset fun x hx => ?_).countable
    simpa [Polynomial.mem_roots hf'] using hx
  set g := compPoly (c + t • e0 hn) with hg
  have hgf : g = f - Polynomial.C t := compPoly_add_e0 hn c t
  have hgmon : g.Monic := compPoly_monic _
  have hg0 : g ≠ 0 := hgmon.ne_zero
  have hgdeg : g.natDegree = n := compPoly_natDegree _
  have hcard : Multiset.card g.roots = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hgdeg]
  have hnodup : g.roots.Nodup := by
    classical
    refine Multiset.nodup_iff_count_le_one.mpr fun x => ?_
    rw [Polynomial.count_roots]
    by_contra hx
    push Not at hx
    obtain ⟨hx1, hx2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).mp hx
    apply ht
    refine ⟨x, ?_, ?_⟩
    · rw [hgf, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero] at hx2
      exact hx2
    · rw [hgf, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hx1
      exact hx1
  set l := g.roots.toList with hl
  have hlen : l.length = n := by
    rw [hl, Multiset.length_toList, hcard]
  have hlnodup : l.Nodup := by
    rw [hl, ← Multiset.coe_nodup, Multiset.coe_toList]
    exact hnodup
  refine ⟨fun i => l.get ⟨i, by rw [hlen]; exact i.isLt⟩, fun i j hij => ?_, fun i => ?_⟩
  · have := (List.Nodup.get_inj_iff hlnodup).mp hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · have hmem : l.get ⟨i, by rw [hlen]; exact i.isLt⟩ ∈ g.roots := by
      rw [← Multiset.mem_toList, ← hl]
      exact List.get_mem _ _
    have hroot := (Polynomial.mem_roots hg0).mp hmem
    rw [Polynomial.IsRoot, hg, eval_compPoly, sub_eq_zero] at hroot
    exact hroot

private theorem conj_powN {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S.det)
    (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (S * D * S⁻¹) ^ k = S * D ^ k * S⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv _ hS]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hS]

private theorem aeval_conjN {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S.det)
    (D : Matrix (Fin n) (Fin n) ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval (S * D * S⁻¹) q = S * Polynomial.aeval D q * S⁻¹ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_powN S hS, Matrix.mul_smul, Matrix.smul_mul]

private theorem aeval_diagonalN {n : ℕ} (d : Fin n → ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval (diagonal d) q = diagonal (fun r => q.eval (d r)) := by
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ (n := Fin n)) d q
  simp only [Matrix.diagonalAlgHom_apply] at h
  rw [h, Polynomial.aeval_pi_apply]
  congr 1

-- Polynomials in a matrix with a cyclic vector are limits of simultaneously diagonalizable
-- families.
private theorem aevalN_mem_closure {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : IsUnit (krylovN R v).det) (p : Fin 3 → Polynomial ℂ) :
    (fun i => Polynomial.aeval R (p i)) ∈ closure (simulDiagN n 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact subset_closure ⟨1, by simp, fun _ => 0, fun _ => Subsingleton.elim _ _⟩
  set K := krylovN R v
  set c := K⁻¹ *ᵥ ((R ^ n) *ᵥ v)
  have hR : R = K * companionN c * K⁻¹ := by
    rw [← mul_krylovN R v hv, Matrix.mul_nonsing_inv_cancel_right _ _ hv]
  let F : ℂ → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun t i =>
    Polynomial.aeval (K * companionN (c + t • e0 hn) * K⁻¹) (p i)
  have hF0 : F 0 = fun i => Polynomial.aeval R (p i) := by
    funext i
    simp only [F, zero_smul, add_zero, ← hR]
  have hcomp : Continuous fun t : ℂ => companionN (c + t • e0 hn) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    simp only [companionN, Matrix.of_apply]
    split_ifs <;> fun_prop
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    exact (Polynomial.continuous_aeval (p i)).comp
      ((continuous_const.matrix_mul hcomp).matrix_mul continuous_const)
  obtain ⟨B, hB, hroots⟩ := exists_distinct_roots hn c
  have hgood : ∀ t ∉ B, F t ∈ simulDiagN n 3 := by
    intro t ht
    obtain ⟨μ, hinj, hμ⟩ := hroots t ht
    set V := vandermonde μ
    have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hinj)
    have hC : companionN (c + t • e0 hn) = V⁻¹ * diagonal μ * V := by
      rw [Matrix.mul_assoc, ← vandermonde_mul_companionN _ μ hμ,
        Matrix.nonsing_inv_mul_cancel_left _ _ hV]
    have hS : IsUnit (K * V⁻¹).det := by
      rw [Matrix.det_mul]
      exact hv.mul (Matrix.isUnit_nonsing_inv_det V hV)
    refine ⟨K * V⁻¹, hS, fun i r => (p i).eval (μ r), fun i => ?_⟩
    have hconj : K * companionN (c + t • e0 hn) * K⁻¹ =
        (K * V⁻¹) * diagonal μ * (K * V⁻¹)⁻¹ := by
      rw [hC, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hV]
      simp only [Matrix.mul_assoc]
    simp only [F, hconj, aeval_conjN _ hS, aeval_diagonalN]
  rw [← hF0]
  exact closure_minimal (fun x hx => subset_closure hx) isClosed_closure
    (mem_closure_of_param F hF B hB hgood)

private theorem krylovN_mulVec {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    krylovN R v *ᵥ w = ∑ j, w j • ((R ^ (j : ℕ)) *ᵥ v) := by
  ext i
  simp [krylovN, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private theorem commute_krylovN_eq_aeval {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (hv : IsUnit (krylovN R v).det) (hX : X * R = R * X) :
    ∃ q : Polynomial ℂ, X = Polynomial.aeval R q := by
  set K := krylovN R v
  set w := K⁻¹ *ᵥ (X *ᵥ v)
  refine ⟨∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ), ?_⟩
  have haeval : Polynomial.aeval R (∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)) =
      ∑ j : Fin n, w j • R ^ (j : ℕ) := by
    simp [map_sum, Polynomial.aeval_C, Algebra.smul_def]
  rw [haeval]
  have hXv : X *ᵥ v = ∑ j, w j • ((R ^ (j : ℕ)) *ᵥ v) := by
    rw [← krylovN_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv, Matrix.one_mulVec]
  have hcols : ∀ k : ℕ,
      X *ᵥ ((R ^ k) *ᵥ v) = (∑ j : Fin n, w j • R ^ (j : ℕ)) *ᵥ ((R ^ k) *ᵥ v) := by
    intro k
    have hc : X * R ^ k = R ^ k * X := (Commute.pow_right hX k)
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← pow_add, ← pow_add, add_comm]
  have hK : X * K = (∑ j : Fin n, w j • R ^ (j : ℕ)) * K := by
    ext i k
    have h1 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (M * K) i k = (M *ᵥ ((R ^ (k : ℕ)) *ᵥ v)) i := by
      intro M
      simp [K, krylovN, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, h1, hcols]
  calc X = X * K * K⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hv).symm
    _ = _ := by rw [hK, Matrix.mul_nonsing_inv_cancel_right _ _ hv]

-- A triple all of whose matrices commute with one matrix with a cyclic vector.
private theorem commute_cyclicN_mem_closure {n : ℕ} (Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hv : IsUnit (krylovN R v).det)
    (hR : ∀ i, Z i * R = R * Z i) : Z ∈ closure (simulDiagN n 3) := by
  choose q hq using fun i => commute_krylovN_eq_aeval R (Z i) v hv (hR i)
  have h := aevalN_mem_closure R v hv q
  convert h using 1
  funext i
  exact hq i

-- A rank-one idempotent `w ⊗ χ` with `χ w = 1` and `χ` zero on `W`: it commutes with every matrix
-- killing `w` with range in `W`, and it has two distinct eigenvalues.
private theorem rankOne_commuting {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (hw : w ∉ W) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1)) ∧
      ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y *ᵥ w = 0 → (∀ x, Y *ᵥ x ∈ W) → P * Y = Y * P := by
  obtain ⟨f₀, hf₀, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  set f : Module.Dual ℂ (Fin n → ℂ) := (f₀ w)⁻¹ • f₀ with hfdef
  have hfw : f w = 1 := by
    simp [hfdef, inv_mul_cancel₀ hf₀]
  have hfW : ∀ x ∈ W, f x = 0 := by
    intro x hx
    have : f₀ x ∈ W.map f₀ := ⟨x, hx, rfl⟩
    rw [hW, Submodule.mem_bot] at this
    simp [hfdef, this]
  let χ : Fin n → ℂ := fun j => f (Pi.single j 1)
  have hχ : ∀ x, χ ⬝ᵥ x = f x := by
    intro x
    conv_rhs => rw [← Finset.univ_sum_single x]
    simp only [χ, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec w χ with hPdef
  have hPv : ∀ x, P *ᵥ x = f x • w := by
    intro x
    ext i
    simp only [hPdef, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul]
    rw [← hχ x]
    simp [dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  refine ⟨P, fun μ hμ => ?_, fun Y hYw hYW => ?_⟩
  · have hpow := pow_card_eq_zero_of_nilpotent hμ
    have hw0 : w ≠ 0 := fun h => hw (h ▸ W.zero_mem)
    -- eigenvalue `1` on `w`
    have hstep : (P - μ • 1) *ᵥ w = (1 - μ) • w := by
      rw [Matrix.sub_mulVec, hPv, hfw, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
    have h1 : ∀ k : ℕ, ((P - μ • 1) ^ k) *ᵥ w = (1 - μ) ^ k • w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ']
    have hμ1 : μ = 1 := by
      have := h1 n
      rw [hpow, Matrix.zero_mulVec] at this
      have h' := (smul_eq_zero.mp this.symm).resolve_right hw0
      exact (sub_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp h')).symm
    -- a nonzero vector in the kernel of `f`
    obtain ⟨u, hu, hu0⟩ : ∃ u, f u = 0 ∧ u ≠ 0 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker f
      have hr : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range f)
      rw [Module.finrank_fin_fun] at hrank
      obtain ⟨⟨u, hu⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < Module.finrank ℂ (LinearMap.ker f) by omega)
      exact ⟨u, hu, fun h => hne (Subtype.ext h)⟩
    have hstep0 : (P - μ • 1) *ᵥ u = (-μ) • u := by
      rw [Matrix.sub_mulVec, hPv, hu, zero_smul, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        neg_smul]
    have h0 : ∀ k : ℕ, ((P - μ • 1) ^ k) *ᵥ u = (-μ) ^ k • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hstep0, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ']
    have h2 := h0 n
    rw [hpow, Matrix.zero_mulVec] at h2
    have h' := (smul_eq_zero.mp h2.symm).resolve_right hu0
    have hμ0 : -μ = 0 := pow_eq_zero_iff (by omega) |>.mp h'
    rw [hμ1] at hμ0
    norm_num at hμ0
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hPv, hfW _ (hYW x), zero_smul, hPv, Matrix.mulVec_smul, hYw, smul_zero]

-- A nilpotent matrix with `X ^ (n - 1) v ≠ 0` has the cyclic vector `v`.
private theorem cyclic_of_pow_ne_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X ^ n = 0) (v : Fin n → ℂ) (hv : (X ^ (n - 1)) *ᵥ v ≠ 0) :
    IsUnit (krylovN X v).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  have hcol : (krylovN X v).col = fun k : Fin n => (X ^ (k : ℕ)) *ᵥ v := by
    funext k i
    rfl
  rw [hcol, Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  -- the smallest index with a nonzero coefficient
  classical
  let S := Finset.univ.filter fun k : Fin n => a k ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, by simp [S, hk]⟩
  set j := S.min' hS
  have hj : a j ≠ 0 := by
    have := S.min'_mem hS
    simpa [S] using this
  have hlt : ∀ k : Fin n, k < j → a k = 0 := by
    intro k hk
    by_contra hak
    exact absurd (S.min'_le k (by simp [S, hak])) (not_le.mpr hk)
  have hj1 : (j : ℕ) ≤ n - 1 := by
    have := j.isLt
    omega
  have happ := congrArg (fun x => (X ^ (n - 1 - j)) *ᵥ x) ha
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
    Matrix.mulVec_zero] at happ
  rw [Finset.sum_eq_single j] at happ
  · rw [show n - 1 - (j : ℕ) + j = n - 1 by omega] at happ
    exact hv ((smul_eq_zero.mp happ).resolve_left hj)
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with hk | hk
    · rw [hlt k hk, zero_smul]
    · have hpow : X ^ (n - 1 - (j : ℕ) + k) = 0 := by
        have hle : n ≤ n - 1 - (j : ℕ) + k := by
          have := Fin.lt_def.mp hk
          omega
        rw [← Nat.add_sub_cancel' hle, pow_add, hX, zero_mul]
      rw [hpow, Matrix.zero_mulVec, smul_zero]
  · simp

private theorem finrank_range_mul_add {n : ℕ} (X B : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X * B))) +
      Module.finrank ℂ (LinearMap.ker
        ((Matrix.toLin' X).domRestrict (LinearMap.range (Matrix.toLin' B)))) =
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' B)) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Matrix.toLin' X).domRestrict (LinearMap.range (Matrix.toLin' B)))
  rwa [LinearMap.range_domRestrict, ← LinearMap.range_comp, ← Matrix.toLin'_mul] at h

private theorem finrank_ker_domRestrict_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (p : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (LinearMap.ker ((Matrix.toLin' X).domRestrict p)) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' X)) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict
    (LinearMap.ker (Matrix.toLin' X)) (p.subtype ∘ₗ (LinearMap.ker
      ((Matrix.toLin' X).domRestrict p)).subtype) fun x => ?_) ?_
  · rw [LinearMap.mem_ker]
    have hx := x.2
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
    simpa using hx
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at h
    exact Subtype.ext (Subtype.ext h)

private theorem finrank_ker_domRestrict_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (p : Submodule ℂ (Fin n → ℂ)) (hp : LinearMap.ker (Matrix.toLin' X) ≤ p) :
    Module.finrank ℂ (LinearMap.ker ((Matrix.toLin' X).domRestrict p)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' X)) := by
  rw [LinearMap.ker_domRestrict]
  exact (Submodule.comapSubtypeEquivOfLe hp).finrank_eq

-- A non-local matrix commuting with a square-zero `4 × 4` matrix of rank two.
private theorem nonlocal_commuting_sqZero (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X * X = 0)
    (u₁ u₂ : Fin 4 → ℂ) (hli : LinearIndependent ℂ ![X *ᵥ u₁, X *ᵥ u₂]) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℂ, (∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1)) ∧ P * X = X * P := by
  let cols : Fin 4 → Fin 4 → ℂ := ![X *ᵥ u₁, u₁, X *ᵥ u₂, u₂]
  let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i k => cols k i
  have hXX : ∀ v, X *ᵥ (X *ᵥ v) = 0 := fun v => by
    rw [Matrix.mulVec_mulVec, hX, Matrix.zero_mulVec]
  have hli2 : ∀ a b : ℂ, a • X *ᵥ u₁ + b • X *ᵥ u₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have := Fintype.linearIndependent_iff.mp hli ![a, b] (by simpa [Fin.sum_univ_two] using h)
    exact ⟨this 0, this 1⟩
  have hU : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    have hcol : U.col = cols := by
      funext k i
      rfl
    rw [hcol, Fintype.linearIndependent_iff]
    intro a ha
    simp only [Fin.sum_univ_four, cols, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ha
    have hXa := congrArg (fun v => X *ᵥ v) ha
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXX, smul_zero, zero_add,
      Matrix.mulVec_zero] at hXa
    obtain ⟨h1, h3⟩ := hli2 _ _ (by simpa using hXa)
    rw [h1, h3, zero_smul, zero_smul, add_zero, add_zero] at ha
    obtain ⟨h0, h2⟩ := hli2 _ _ (by simpa using ha)
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  let J : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, 0, 0]
  have hcolX : ∀ i k, (X * U) i k = (X *ᵥ cols k) i := by
    intro i k
    simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hXU : X * U = U * J := by
    ext i k
    rw [hcolX, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases k
    · simp [cols, hXX, J]
    · simp [cols, J, U]
    · simp [cols, hXX, J]
    · simp [cols, J, U]
  have hX' : X = U * J * U⁻¹ := by
    rw [← hXU, Matrix.mul_nonsing_inv_cancel_right _ _ hU]
  have hDJ : D * J = J * D := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [D, J, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨U * D * U⁻¹, fun μ hμ => ?_, ?_⟩
  · have hconj : U * D * U⁻¹ - μ • 1 = U * (D - μ • 1) * U⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hU]
    rw [hconj] at hμ
    obtain ⟨k, hk⟩ := hμ
    rw [conj_powN U hU] at hk
    have hk' : (D - μ • 1) ^ k = 0 := by
      have := congrArg (fun M => U⁻¹ * M * U) hk
      simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU,
        Matrix.nonsing_inv_mul _ hU] using this
    have hdiag : D - μ • 1 = Matrix.diagonal ![1 - μ, 1 - μ, -μ, -μ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    rw [hdiag, Matrix.diagonal_pow] at hk'
    have h0 := congrFun (congrFun hk' 0) 0
    have h2 := congrFun (congrFun hk' 2) 2
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at h0 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h2
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at h0
    · have hμ1 : 1 - μ = 0 := (pow_eq_zero_iff hk0.ne').mp h0
      have hμ0 : -μ = 0 := (pow_eq_zero_iff hk0.ne').mp h2
      rw [neg_eq_zero] at hμ0
      rw [hμ0, sub_zero] at hμ1
      exact one_ne_zero hμ1
  · rw [hX']
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU]
    rw [← Matrix.mul_assoc D J, hDJ, Matrix.mul_assoc]

private theorem finrank_range_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) = 0 ↔ A = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    exact Matrix.toLin'.injective (by rw [h, map_zero])
  · rintro rfl
    exact map_zero _

-- A nilpotent matrix of size `2 ≤ n ≤ 4` has a cyclic vector or commutes with a matrix with two
-- distinct eigenvalues.
private theorem cyclic_or_nonlocal {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsNilpotent X) :
    (∃ v, IsUnit (krylovN X v).det) ∨
      ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1)) ∧ P * X = X * P := by
  by_cases hA : ∃ w, X *ᵥ w = 0 ∧ w ∉ LinearMap.range (Matrix.toLin' X)
  · obtain ⟨w, hw0, hw⟩ := hA
    obtain ⟨P, hP, hcomm⟩ := rankOne_commuting hn2 w _ hw
    exact Or.inr ⟨P, hP, hcomm X hw0 fun x => ⟨x, rfl⟩⟩
  push Not at hA
  have hker : LinearMap.ker (Matrix.toLin' X) ≤ LinearMap.range (Matrix.toLin' X) :=
    fun w hw => hA w (by simpa using hw)
  have hXn := pow_card_eq_zero_of_nilpotent hX
  by_cases hc : X ^ (n - 1) = 0
  swap
  · left
    have : ∃ v, (X ^ (n - 1)) *ᵥ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hc
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
      exact hcon v
    obtain ⟨v, hv⟩ := this
    exact ⟨v, cyclic_of_pow_ne_zero X hXn v hv⟩
  right
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X)
  rw [Module.finrank_fin_fun] at hrk
  have hkr := Submodule.finrank_mono hker
  have h2 := finrank_range_mul_add X X
  rw [finrank_ker_domRestrict_eq X _ hker] at h2
  have h3 := finrank_range_mul_add X (X * X)
  have h3' := finrank_ker_domRestrict_le X (LinearMap.range (Matrix.toLin' (X * X)))
  obtain rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  · -- `n = 2`: `X = 0`
    have : Module.finrank ℂ (LinearMap.range (Matrix.toLin' X)) = 0 :=
      (finrank_range_eq_zero_iff X).mpr (by simpa using hc)
    omega
  · -- `n = 3`: `X ^ 2 = 0`
    have : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X * X))) = 0 :=
      (finrank_range_eq_zero_iff _).mpr (by simpa [sq] using hc)
    omega
  · -- `n = 4`: `X ^ 3 = 0`, so `X * X = 0` and `X` has rank two
    have h30 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X * (X * X)))) = 0 :=
      (finrank_range_eq_zero_iff _).mpr (by simpa [pow_succ, Matrix.mul_assoc] using hc)
    have hr1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' X)) = 2 := by omega
    have hXX : X * X = 0 := (finrank_range_eq_zero_iff _).mp (by omega)
    let b : Module.Basis (Fin 2) ℂ (LinearMap.range (Matrix.toLin' X)) :=
      Module.finBasisOfFinrankEq ℂ _ hr1
    choose u hu using fun i : Fin 2 => (b i).2
    have hli : LinearIndependent ℂ ![X *ᵥ u 0, X *ᵥ u 1] := by
      have hb := b.linearIndependent.map' (LinearMap.range (Matrix.toLin' X)).subtype
        (Submodule.ker_subtype _)
      convert hb using 1
      funext i
      fin_cases i <;> simp [← hu, Matrix.toLin'_apply]
    exact nonlocal_commuting_sqZero X hXX (u 0) (u 1) hli

private theorem simulDiagN_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin 3))
    {Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∘ σ ∈ closure (simulDiagN n 3)) :
    Z ∈ closure (simulDiagN n 3) := by
  have hcont : Continuous fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ => W ∘ σ.symm :=
    continuous_pi fun i => continuous_apply _
  have himage : (fun W : Fin 3 → Matrix (Fin n) (Fin n) ℂ => W ∘ σ.symm) '' simulDiagN n 3 ⊆
      simulDiagN n 3 := by
    rintro _ ⟨W, ⟨S, hS, D, hD⟩, rfl⟩
    exact ⟨S, hS, D ∘ σ.symm, fun i => hD _⟩
  have h := closure_mono himage (image_closure_subset_closure_image hcont ⟨_, hZ, rfl⟩)
  simpa [Function.comp_def] using h

-- The non-local hypothesis available inside the induction on the size.
private def NonLocalOK (n : ℕ) : Prop :=
  ∀ W : Fin 3 → Matrix (Fin n) (Fin n) ℂ, (∀ i j, W i * W j = W j * W i) →
    (∃ i, ∀ μ : ℂ, ¬ IsNilpotent (W i - μ • 1)) → W ∈ closure (simulDiagN n 3)

private theorem nilpotent_pair_mem_closure {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hNL : NonLocalOK n) (X Y : Matrix (Fin n) (Fin n) ℂ) (hXY : X * Y = Y * X)
    (hY : IsNilpotent Y) : ![X, Y, 0] ∈ closure (simulDiagN n 3) := by
  have hcomm : ∀ i j, (![X, Y, 0] : Fin 3 → Matrix (Fin n) (Fin n) ℂ) i * ![X, Y, 0] j =
      ![X, Y, 0] j * ![X, Y, 0] i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hXY]
  rcases cyclic_or_nonlocal hn2 hn4 Y hY with ⟨v, hv⟩ | ⟨P, hP, hPY⟩
  · exact commute_cyclicN_mem_closure _ Y v hv fun i => by
      fin_cases i <;> simp [hXY]
  · exact perturb_local_mem_closure hNL _ hcomm P hP (by simpa using hPY) (by simp)

-- A commuting nilpotent triple whose third matrix is a combination of the other two.
private theorem dep_nilpotent_mem_closure {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hNL : NonLocalOK n) (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (hnil : ∀ i, IsNilpotent (N i)) (c₀ c₁ : ℂ)
    (h : N 2 = c₀ • N 0 + c₁ • N 1) : N ∈ closure (simulDiagN n 3) := by
  have hW := nilpotent_pair_mem_closure hn2 hn4 hNL (N 0) (N 1) (hN 0 1) (hnil 1)
  have h' := closure_simulDiagN_affine (fun i j => ![![1, 0, 0], ![0, 1, 0], ![c₀, c₁, 0]] i j)
    0 hW
  convert h' using 1
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, h]

-- The nilpotent matrix with one Jordan block of size three and one of size one.
private def J31 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

-- The commuting nilpotent matrices of `J31`.
private def B31 (b c d e : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, b, c, d; 0, 0, b, 0; 0, 0, 0, 0; 0, 0, e, 0]

private theorem commute_J31 (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : B * J31 = J31 * B)
    (hnil : IsNilpotent B) : ∃ b c d e : ℂ, B = B31 b c d e := by
  have h := fun i j => congrFun (congrFun hB i) j
  simp only [J31, Matrix.mul_apply, Fin.sum_univ_four] at h
  have h00 := h 0 1; have h01 := h 0 2; have h02 := h 1 1; have h03 := h 1 2
  have h10 := h 0 0; have h11 := h 1 0; have h12 := h 2 1; have h13 := h 3 1
  have h20 := h 2 2; have h21 := h 3 2; have h22 := h 0 3; have h23 := h 1 3
  simp only [Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_zero, cons_val_fin_one,
    mul_one, mul_zero, add_zero, cons_val, zero_mul, one_mul,
    zero_add] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23
  -- the trace of `B` and of `B ^ 2` vanish
  have htr1 := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hnil)
  have hnil2 : IsNilpotent (B ^ 2) := by
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, by rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow (by norm_num)]⟩
  have htr2 := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hnil2)
  simp only [Matrix.trace, Fin.sum_univ_four, Matrix.diag, sq, Matrix.mul_apply] at htr1 htr2
  simp only [← h10, ← h11, h13, h20, h21, ← h22, ← h23, mul_zero, zero_mul, add_zero,
    zero_add] at htr2
  rw [← h03, ← h00] at htr1 htr2
  have ha : B 0 0 = 0 := by
    have h12 : 12 * B 0 0 ^ 2 = 0 := by
      linear_combination htr2 + (3 * B 0 0 - B 3 3) * htr1
    simpa using h12
  have hf : B 3 3 = 0 := by
    linear_combination htr1 - 3 * ha
  refine ⟨B 0 1, B 0 2, B 0 3, B 3 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, B31, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val] <;>
    first
    | assumption | exact h10.symm | exact h22.symm | exact h23.symm
    | rw [← h00]; exact ha | rw [← h03, ← h00]; exact ha | exact h01.symm

-- The Jordan form of a nilpotent `4 × 4` matrix with blocks of sizes three and one.
private theorem normal_form_31 (X : Matrix (Fin 4) (Fin 4) ℂ) (hX3 : X * (X * X) = 0)
    (v w : Fin 4 → ℂ) (hv : (X * X) *ᵥ v ≠ 0) (hw : X *ᵥ w = 0)
    (hwr : w ∉ LinearMap.range (Matrix.toLin' X)) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnit U.det ∧ X * U = U * J31 := by
  let cols : Fin 4 → Fin 4 → ℂ := ![(X * X) *ᵥ v, X *ᵥ v, v, w]
  let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i k => cols k i
  have hXXX : ∀ u, X *ᵥ ((X * X) *ᵥ u) = 0 := fun u => by
    rw [Matrix.mulVec_mulVec, hX3, Matrix.zero_mulVec]
  have hXX : ∀ u, X *ᵥ (X *ᵥ u) = (X * X) *ᵥ u := fun u => Matrix.mulVec_mulVec _ _ _
  refine ⟨U, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    have hcol : U.col = cols := by
      funext k i
      rfl
    rw [hcol, Fintype.linearIndependent_iff]
    intro a ha
    simp only [Fin.sum_univ_four, cols, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ha
    -- apply `X * X`, then `X`
    have h2 := congrArg (fun u => (X * X) *ᵥ u) ha
    have e1 : (X * X) *ᵥ ((X * X) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hX3, Matrix.mul_zero, Matrix.zero_mulVec]
    have e2 : (X * X) *ᵥ (X *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hX3, Matrix.zero_mulVec]
    have e3 : (X * X) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, e1, e2, e3,
      smul_zero, zero_add, add_zero] at h2
    have h2c : a 2 = 0 := (smul_eq_zero.mp h2).resolve_right hv
    rw [h2c, zero_smul, add_zero] at ha
    have h1 := congrArg (fun u => X *ᵥ u) ha
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, hXXX, hXX, hw,
      smul_zero, zero_add, add_zero] at h1
    have h1c : a 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv
    rw [h1c, zero_smul, add_zero] at ha
    have h3c : a 3 = 0 := by
      by_contra h3
      apply hwr
      refine ⟨-(a 3)⁻¹ • (a 0 • X *ᵥ v), ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, hXX]
      have : a 3 • w = -(a 0 • (X * X) *ᵥ v) := eq_neg_of_add_eq_zero_right ha
      calc -(a 3)⁻¹ • a 0 • (X * X) *ᵥ v = (a 3)⁻¹ • (a 3 • w) := by
            rw [this, smul_neg, neg_smul]
        _ = w := by rw [smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [h3c, zero_smul, add_zero] at ha
    have h0c : a 0 = 0 := (smul_eq_zero.mp ha).resolve_right hv
    intro k
    fin_cases k
    exacts [h0c, h1c, h2c, h3c]
  · have hcolX : ∀ i k, (X * U) i k = (X *ᵥ cols k) i := by
      intro i k
      simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    ext i k
    rw [hcolX, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases k
    · simp [cols, hXXX, J31]
    · simp [cols, hXX, J31, U]
    · simp [cols, J31, U]
    · simp [cols, hw, J31]

private theorem lincomb_comm {n : ℕ} (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (a b : Fin 3 → ℂ) :
    (∑ l, a l • N l) * (∑ l, b l • N l) = (∑ l, b l • N l) * (∑ l, a l • N l) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hN j i, mul_comm (b j)]

private theorem B31_comm (b c d e b' c' d' e' : ℂ)
    (h : B31 b c d e * B31 b' c' d' e' = B31 b' c' d' e' * B31 b c d e) : d * e' = d' * e := by
  have h02 := congrFun (congrFun h 0) 2
  simp [B31, Matrix.mul_apply, Fin.sum_univ_four] at h02
  linear_combination h02

private theorem B31_sub (b c d e b' c' d' e' t : ℂ) :
    B31 b c d e - t • B31 b' c' d' e' =
      B31 (b - t * b') (c - t * c') (d - t * d') (e - t * e') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B31]

private theorem B31_commute_E33 (b c : ℂ) :
    Matrix.diagonal ![0, 0, 0, 1] * B31 b c 0 0 = B31 b c 0 0 * Matrix.diagonal ![0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B31, Matrix.mul_apply, Fin.sum_univ_four]

private theorem conj_nonlocal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnit U.det)
    (D : Matrix (Fin n) (Fin n) ℂ) (hD : ∀ μ : ℂ, ¬ IsNilpotent (D - μ • 1)) :
    ∀ μ : ℂ, ¬ IsNilpotent (U * D * U⁻¹ - μ • 1) := by
  intro μ hμ
  apply hD μ
  have hconj : U * D * U⁻¹ - μ • 1 = U * (D - μ • 1) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hU]
  rw [hconj] at hμ
  obtain ⟨k, hk⟩ := hμ
  refine ⟨k, ?_⟩
  rw [conj_powN U hU] at hk
  have := congrArg (fun M => U⁻¹ * M * U) hk
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU,
    Matrix.nonsing_inv_mul _ hU] using this

private theorem E33_nonlocal : ∀ μ : ℂ,
    ¬ IsNilpotent ((Matrix.diagonal ![0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ) - μ • 1) := by
  intro μ ⟨k, hk⟩
  have hdiag : (Matrix.diagonal ![0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ) - μ • 1 =
      Matrix.diagonal ![-μ, -μ, -μ, 1 - μ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.diagonal_pow] at hk
  have h0 := congrFun (congrFun hk 0) 0
  have h3 := congrFun (congrFun hk 3) 3
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, diagonal_apply_eq, Pi.pow_apply,
    cons_val_zero, Matrix.zero_apply, pow_eq_zero_iff', neg_eq_zero, ne_eq, cons_val] at h0 h3
  rw [h0.1] at h3
  simp at h3

-- The type (3, 1) case, with the first matrix having a nonzero `E₀₃` or `E₃₂` coefficient.
private theorem indep_case_31_zero (hNL : NonLocalOK 4) (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : IsUnit U.det)
    (b c d e : Fin 3 → ℂ) (hB : ∀ i, U⁻¹ * N i * U = B31 (b i) (c i) (d i) (e i))
    (h0 : d 0 ≠ 0 ∨ e 0 ≠ 0) : N ∈ closure (simulDiagN 4 3) := by
  have hde : ∀ i j, d i * e j = d j * e i := by
    intro i j
    apply B31_comm (b i) (c i) (d i) (e i) (b j) (c j) (d j) (e j)
    rw [← hB i, ← hB j]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
    rw [← Matrix.mul_assoc (N i), hN i j, Matrix.mul_assoc]
  let lam : Fin 3 → ℂ := fun j => if d 0 ≠ 0 then d j / d 0 else e j / e 0
  have hlamd : ∀ j, d j - lam j * d 0 = 0 := by
    intro j
    by_cases hd : d 0 ≠ 0
    · simp only [lam, ite_eq_left hd]
      field_simp
      ring
    · have he : e 0 ≠ 0 := h0.resolve_left hd
      push Not at hd
      simp only [lam, hd, ne_eq, not_true_eq_false, ite_false, mul_zero, sub_zero]
      have := hde j 0
      rw [hd, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_right he
  have hlame : ∀ j, e j - lam j * e 0 = 0 := by
    intro j
    by_cases hd : d 0 ≠ 0
    · simp only [lam, ite_eq_left hd]
      have := hde 0 j
      field_simp
      linear_combination this
    · have he : e 0 ≠ 0 := h0.resolve_left hd
      simp only [lam, ite_eq_right hd]
      field_simp
      ring
  let W : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := ![N 0, N 1 - lam 1 • N 0, N 2 - lam 2 • N 0]
  have hWsum : W = fun i => ∑ l, (![![1, 0, 0], ![-lam 1, 1, 0], ![-lam 2, 0, 1]] i l) • N l := by
    funext i
    fin_cases i <;> simp [W, Fin.sum_univ_three, sub_eq_add_neg, add_comm]
  have hWc : ∀ i j, W i * W j = W j * W i := by
    intro i j
    rw [hWsum]
    exact lincomb_comm N hN _ _
  have hconjW : ∀ j, j ≠ 0 → U⁻¹ * W j * U = B31 (b j - lam j * b 0) (c j - lam j * c 0) 0 0 := by
    intro j hj
    have hsub : U⁻¹ * (N j - lam j • N 0) * U = B31 (b j) (c j) (d j) (e j) -
        lam j • B31 (b 0) (c 0) (d 0) (e 0) := by
      rw [← hB j, ← hB 0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    fin_cases j
    · exact absurd rfl hj
    · simpa [W, B31_sub, hlamd 1, hlame 1] using hsub
    · simpa [W, B31_sub, hlamd 2, hlame 2] using hsub
  set P := U * Matrix.diagonal ![0, 0, 0, 1] * U⁻¹
  have hPW : ∀ j, j ≠ 0 → P * W j = W j * P := by
    intro j hj
    have hW : W j = U * B31 (b j - lam j * b 0) (c j - lam j * c 0) 0 0 * U⁻¹ := by
      rw [← hconjW j hj]
      simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU,
        Matrix.mul_nonsing_inv _ hU]
    rw [hW]
    simp only [P, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), B31_commute_E33, Matrix.mul_assoc]
  have hWcl := perturb_local_mem_closure hNL W hWc P (conj_nonlocal U hU _ E33_nonlocal)
    (hPW 1 (by decide)) (hPW 2 (by decide))
  have h' := closure_simulDiagN_affine
    (fun i j => ![![1, 0, 0], ![lam 1, 1, 0], ![lam 2, 0, 1]] i j) 0 hWcl
  convert h' using 1
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, W]

private theorem indep_case_31 (hNL : NonLocalOK 4) (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : IsUnit U.det)
    (hB : ∀ i, ∃ b c d e : ℂ, U⁻¹ * N i * U = B31 b c d e) :
    N ∈ closure (simulDiagN 4 3) := by
  choose b c d e hbcde using hB
  by_cases hall : ∀ i, d i = 0 ∧ e i = 0
  · set P := U * Matrix.diagonal ![0, 0, 0, 1] * U⁻¹
    have hPN : ∀ i, P * N i = N i * P := by
      intro i
      have hW : N i = U * B31 (b i) (c i) 0 0 * U⁻¹ := by
        have h := hbcde i
        rw [(hall i).1, (hall i).2] at h
        rw [← h]
        simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU,
          Matrix.mul_nonsing_inv _ hU]
      rw [hW]
      simp only [P, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU]
      rw [← Matrix.mul_assoc (Matrix.diagonal _), B31_commute_E33, Matrix.mul_assoc]
    exact perturb_local_mem_closure hNL N hN P (conj_nonlocal U hU _ E33_nonlocal) (hPN 1)
      (hPN 2)
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have hk' : d k ≠ 0 ∨ e k ≠ 0 := by
    by_cases hd : d k = 0
    · exact Or.inr (hk hd)
    · exact Or.inl hd
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  refine simulDiagN_comp_perm σ (indep_case_31_zero hNL (N ∘ σ) (fun i j => hN _ _) U hU
    (b ∘ σ) (c ∘ σ) (d ∘ σ) (e ∘ σ) (fun i => hbcde _) ?_)
  simpa [σ] using hk'

private theorem exists_ker_not_range (X : Matrix (Fin 4) (Fin 4) ℂ) (hX3 : X * (X * X) = 0)
    (hX2 : X * X ≠ 0) : ∃ w, X *ᵥ w = 0 ∧ w ∉ LinearMap.range (Matrix.toLin' X) := by
  by_contra hcon
  push Not at hcon
  have hker : LinearMap.ker (Matrix.toLin' X) ≤ LinearMap.range (Matrix.toLin' X) :=
    fun w hw => hcon w (by simpa using hw)
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X)
  rw [Module.finrank_fin_fun] at hrk
  have hkr := Submodule.finrank_mono hker
  have h2 := finrank_range_mul_add X X
  rw [finrank_ker_domRestrict_eq X _ hker] at h2
  have h3 := finrank_range_mul_add X (X * X)
  have h3' := finrank_ker_domRestrict_le X (LinearMap.range (Matrix.toLin' (X * X)))
  have h30 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X * (X * X)))) = 0 :=
    (finrank_range_eq_zero_iff _).mpr hX3
  exact hX2 ((finrank_range_eq_zero_iff _).mp (by omega))

-- The independent case through a commuting matrix `X` of Jordan type (3, 1).
private theorem indep_via_X (hNL : NonLocalOK 4) (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (hnil : ∀ i, IsNilpotent (N i))
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hXN : ∀ i, X * N i = N i * X) (hX : IsNilpotent X)
    (hX2 : X * X ≠ 0) (hXc : ∀ v, ¬ IsUnit (krylovN X v).det) :
    N ∈ closure (simulDiagN 4 3) := by
  have hX3 : X * (X * X) = 0 := by
    by_contra h3
    have : ∃ v, (X ^ (4 - 1)) *ᵥ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply h3
      have h' : X ^ 3 = 0 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => ?_
        rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
        exact hcon v
      simpa [pow_succ, Matrix.mul_assoc] using h'
    obtain ⟨v, hv⟩ := this
    exact hXc v (cyclic_of_pow_ne_zero X (pow_card_eq_zero_of_nilpotent hX) v hv)
  obtain ⟨w, hw, hwr⟩ := exists_ker_not_range X hX3 hX2
  obtain ⟨v, hv⟩ : ∃ v, (X * X) *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hX2
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact hcon v
  obtain ⟨U, hU, hXU⟩ := normal_form_31 X hX3 v w hv hw hwr
  refine indep_case_31 hNL N hN U hU fun i => ?_
  have hJ : U⁻¹ * X * U = J31 := by
    rw [Matrix.mul_assoc, hXU, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  apply commute_J31
  · rw [← hJ]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
    rw [← Matrix.mul_assoc (N i), ← hXN i, Matrix.mul_assoc]
  · obtain ⟨m, hm⟩ := hnil i
    refine ⟨m, ?_⟩
    have := conj_powN U⁻¹ (Matrix.isUnit_nonsing_inv_det U hU) (N i) m
    rw [Matrix.nonsing_inv_nonsing_inv _ hU] at this
    rw [this, hm, Matrix.mul_zero, Matrix.zero_mul]

private theorem pow_pred_eq_zero_of_not_cyclic {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : IsNilpotent X) (hc : ∀ v, ¬ IsUnit (krylovN X v).det) : X ^ (n - 1) = 0 := by
  by_contra h
  have : ∃ v, (X ^ (n - 1)) *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact hcon v
  obtain ⟨v, hv⟩ := this
  exact hc v (cyclic_of_pow_ne_zero X (pow_card_eq_zero_of_nilpotent hX) v hv)

-- A non-cyclic nilpotent matrix of size at most four with nonzero square has size four.
private theorem eq_four_of_sq_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsNilpotent X) (hc : ∀ v, ¬ IsUnit (krylovN X v).det)
    (hX2 : X * X ≠ 0) : n = 4 := by
  have h := pow_pred_eq_zero_of_not_cyclic X hX hc
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
  · exact absurd (by simp at h; simp [h]) hX2
  · exact absurd (by simpa [sq] using h) hX2
  · rfl

-- Perturbing a commuting triple along a non-local matrix commuting with two independent
-- combinations of the triple.
private theorem perturb_comb_mem_closure {n : ℕ} (hNL : NonLocalOK n)
    (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i j, N i * N j = N j * N i)
    (x b : Fin 3 → ℂ) (k : Fin 3) (hdet : (Matrix.of ![Pi.single k 1, x, b]).det ≠ 0)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : ∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1))
    (hPx : P * (∑ i, x i • N i) = (∑ i, x i • N i) * P)
    (hPb : P * (∑ i, b i • N i) = (∑ i, b i • N i) * P) : N ∈ closure (simulDiagN n 3) := by
  set M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![Pi.single k 1, x, b] with hMdef
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let W : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun l => ∑ i, M l i • N i
  have hWc : ∀ i j, W i * W j = W j * W i := fun i j => lincomb_comm N hN _ _
  have hW1 : W 1 = ∑ i, x i • N i := by simp [W, hMdef]
  have hW2 : W 2 = ∑ i, b i • N i := by simp [W, hMdef]
  have hWcl := perturb_local_mem_closure hNL W hWc P hP (hW1 ▸ hPx) (hW2 ▸ hPb)
  have h' := closure_simulDiagN_affine (fun j l => M⁻¹ j l) 0 hWcl
  convert h' using 1
  funext j
  simp only [W, Pi.zero_apply, zero_smul, add_zero, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hM
  calc N j = ∑ i, (M⁻¹ * M) j i • N i := by
        simp [hinv, Matrix.one_apply, ite_smul]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]

private theorem exists_det_ne_zero {x b : Fin 3 → ℂ}
    (h : ∀ s t : ℂ, s • x + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ k : Fin 3, (Matrix.of ![Pi.single k 1, x, b]).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, det_fin_three, of_apply, cons_val',
    Pi.single_eq_same, cons_val_fin_one, cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, cons_val_one, one_mul, Fin.reduceEq, cons_val, zero_mul, sub_zero,
    add_zero, zero_ne_one, sub_self, zero_sub, zero_add] at h0 h1 h2
  -- the cross product of `x` and `b` vanishes, so they are dependent
  have key : ∀ i : Fin 3, x i ≠ 0 → b i • x + (-x i) • b = 0 → False := fun i hi hdep =>
    hi (neg_eq_zero.mp (h _ _ hdep).2)
  by_cases hx0 : x 0 ≠ 0
  · refine key 0 hx0 (funext fun j => ?_)
    fin_cases j <;> simp only [Fin.isValue, neg_smul, Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, Pi.zero_apply, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination h1
      | linear_combination -h1 | linear_combination h2 | linear_combination -h2
  by_cases hx1 : x 1 ≠ 0
  · refine key 1 hx1 (funext fun j => ?_)
    fin_cases j <;> simp only [Fin.isValue, neg_smul, Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, Pi.zero_apply, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination h1
      | linear_combination -h1 | linear_combination h2
  by_cases hx2 : x 2 ≠ 0
  · refine key 2 hx2 (funext fun j => ?_)
    fin_cases j <;> simp only [Fin.isValue, neg_smul, Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, Pi.zero_apply, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination h1
      | linear_combination -h1
  push Not at hx0 hx1 hx2
  exact one_ne_zero (h 1 0 (by funext j; fin_cases j <;> simp [hx0, hx1, hx2])).1

-- Three independent matrices killing `K` with range in `K` force `3 ≤ dim K * (n - dim K)`.
private theorem three_le_of_kill_range {n : ℕ} (K : Submodule ℂ (Fin n → ℂ))
    (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hind : LinearIndependent ℂ N)
    (hkill : ∀ i, ∀ k ∈ K, N i *ᵥ k = 0) (hrange : ∀ i x, N i *ᵥ x ∈ K) :
    3 ≤ Module.finrank ℂ K * (n - Module.finrank ℂ K) := by
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  have hdim : Module.finrank ℂ K + Module.finrank ℂ C = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hKC, Module.finrank_fin_fun]
  let T : Fin 3 → (C →ₗ[ℂ] K) := fun i =>
    (LinearMap.codRestrict K (Matrix.toLin' (N i)) (hrange i)).comp C.subtype
  let Ψ : (Fin 3 → ℂ) →ₗ[ℂ] (C →ₗ[ℂ] K) := Fintype.linearCombination ℂ T
  have hzero_of : ∀ c, Ψ c = 0 → c = 0 := by
    intro c hc
    rw [Fintype.linearCombination_apply] at hc
    have hzero : ∑ i, c i • N i = 0 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ K ⊔ C := by
        rw [hKC.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      have hC := congrArg (fun f : C →ₗ[ℂ] K => (f ⟨y, hy⟩ : Fin n → ℂ)) hc
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.coe_sum, Submodule.coe_smul, LinearMap.zero_apply, Submodule.coe_zero] at hC
      rw [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply, Matrix.mulVec_add, Matrix.sum_mulVec,
        Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec, hkill _ k hk, smul_zero, Finset.sum_const_zero, zero_add]
      exact hC
    funext i
    exact Fintype.linearIndependent_iff.mp hind c hzero i
  have hinj : Function.Injective Ψ := by
    intro c c' h
    have h' : Ψ (c - c') = 0 := by
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hzero_of _ h')
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_linearMap] at hle
  have hC : Module.finrank ℂ C = n - Module.finrank ℂ K := by omega
  rw [hC] at hle
  linarith [mul_comm (n - Module.finrank ℂ K) (Module.finrank ℂ K)]

-- In the remaining square-zero case the size is four, the joint image has dimension two, and
-- some combination `N 0`, `N 1`, `N 2` or `N 0 + N 1` has rank two.
private theorem sqZero_structure {n : ℕ} (hn4 : n ≤ 4) (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hprod : ∀ i j, N i * N j = 0) (hind : LinearIndependent ℂ N)
    (hpair : ∀ i j, i ≠ j → ∀ w, N i *ᵥ w = 0 → N j *ᵥ w = 0 →
      w ∈ LinearMap.range (Matrix.toLin' (N i)) ⊔ LinearMap.range (Matrix.toLin' (N j))) :
    n = 4 ∧ ∃ x : Fin 3 → ℂ, (x = ![1, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 0, 1] ∨
      x = ![1, 1, 0]) ∧
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i, x i • N i))) = 2 ∧
      LinearMap.range (Matrix.toLin' (∑ i, x i • N i)) =
        ⨆ i, LinearMap.range (Matrix.toLin' (N i)) := by
  set W := ⨆ i, LinearMap.range (Matrix.toLin' (N i)) with hWdef
  have hrangeW : ∀ i x, N i *ᵥ x ∈ W := fun i x => Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
  have hkillW : ∀ i, ∀ k ∈ W, N i *ᵥ k = 0 := by
    intro i k hk
    have hle : W ≤ LinearMap.ker (Matrix.toLin' (N i)) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        hprod i j, Matrix.zero_mulVec]
    simpa using hle hk
  have h3 := three_le_of_kill_range W N hind hkillW hrangeW
  have hdn : Module.finrank ℂ W ≤ n := by
    simpa using Submodule.finrank_le W
  have hn : n = 4 := by
    by_contra hne
    have : n ≤ 3 := by omega
    interval_cases n <;> interval_cases h : Module.finrank ℂ W <;> omega
  refine ⟨hn, ?_⟩
  subst hn
  -- ranks and kernels
  have hrk : ∀ i, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N i))) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (N i))) = 4 := fun i => by
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (N i))
    rwa [Module.finrank_fin_fun] at this
  have hRW : ∀ i, LinearMap.range (Matrix.toLin' (N i)) ≤ W := fun i => by
    rintro _ ⟨y, rfl⟩
    exact hrangeW i y
  have hWK : ∀ i, W ≤ LinearMap.ker (Matrix.toLin' (N i)) := fun i k hk => by
    simpa using hkillW i k hk
  have hrW : ∀ i, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N i))) ≤
      Module.finrank ℂ W := fun i => Submodule.finrank_mono (hRW i)
  have hWk : ∀ i, Module.finrank ℂ W ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (N i))) := fun i =>
    Submodule.finrank_mono (hWK i)
  -- the pair `0, 1`
  have hp01 : LinearMap.ker (Matrix.toLin' (N 0)) ⊓ LinearMap.ker (Matrix.toLin' (N 1)) ≤
      LinearMap.range (Matrix.toLin' (N 0)) ⊔ LinearMap.range (Matrix.toLin' (N 1)) := by
    intro w hw
    exact hpair 0 1 (by decide) w (by simpa using hw.1) (by simpa using hw.2)
  have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (Matrix.toLin' (N 0))) (LinearMap.ker (Matrix.toLin' (N 1)))
  have hsup4 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (N 0)) ⊔
      LinearMap.ker (Matrix.toLin' (N 1)) : Submodule ℂ (Fin 4 → ℂ)) ≤ 4 := by
    simpa using Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (N 0)) ⊔
      LinearMap.ker (Matrix.toLin' (N 1)))
  have hRR := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (Matrix.toLin' (N 0))) (LinearMap.range (Matrix.toLin' (N 1)))
  have hRRW : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N 0)) ⊔
      LinearMap.range (Matrix.toLin' (N 1)) : Submodule ℂ (Fin 4 → ℂ)) ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono (sup_le (hRW 0) (hRW 1))
  have hinfle := Submodule.finrank_mono hp01
  have hWinf : Module.finrank ℂ W ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (N 0)) ⊓
      LinearMap.ker (Matrix.toLin' (N 1)) : Submodule ℂ (Fin 4 → ℂ)) :=
    Submodule.finrank_mono (le_inf (hWK 0) (hWK 1))
  have hd2 : Module.finrank ℂ W = 2 := by
    have h0 := hrk 0
    have h1 := hrk 1
    have hr0 := hrW 0
    have hr1 := hrW 1
    have hk0 := hWk 0
    have hk1 := hWk 1
    interval_cases h : Module.finrank ℂ W <;> omega
  -- a combination of rank two; its range is then the joint image
  have hfin : ∀ x : Fin 3 → ℂ,
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i, x i • N i))) = 2 →
      LinearMap.range (Matrix.toLin' (∑ i, x i • N i)) = W := by
    intro x hx
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hx, hd2])
    rintro _ ⟨y, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.sum_mulVec]
    exact W.sum_mem fun i _ => by
      rw [Matrix.smul_mulVec]
      exact W.smul_mem _ (hrangeW i y)
  have hsingle : ∀ k : Fin 3, ∑ i, (Pi.single k (1 : ℂ) : Fin 3 → ℂ) i • N i = N k := by
    intro k
    simp [Pi.single_apply]
  by_cases h0 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N 0))) = 2
  · have hs : ∑ i, (![1, 0, 0] : Fin 3 → ℂ) i • N i = N 0 := by
      simp [Fin.sum_univ_three]
    refine ⟨![1, 0, 0], Or.inl rfl, ?_, ?_⟩
    · rw [hs]
      exact h0
    · exact hfin _ (by rw [hs]; exact h0)
  by_cases h1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N 1))) = 2
  · have hs : ∑ i, (![0, 1, 0] : Fin 3 → ℂ) i • N i = N 1 := by
      simp [Fin.sum_univ_three]
    refine ⟨![0, 1, 0], Or.inr (Or.inl rfl), ?_, ?_⟩
    · rw [hs]
      exact h1
    · exact hfin _ (by rw [hs]; exact h1)
  by_cases h2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N 2))) = 2
  · have hs : ∑ i, (![0, 0, 1] : Fin 3 → ℂ) i • N i = N 2 := by
      simp [Fin.sum_univ_three]
    refine ⟨![0, 0, 1], Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · rw [hs]
      exact h2
    · exact hfin _ (by rw [hs]; exact h2)
  -- all ranks are at most one: `N 0 + N 1` has rank two
  have hr0 := hrW 0
  have hr1 := hrW 1
  have hk0 := hrk 0
  have hk1 := hrk 1
  have hR01 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.toLin' (N 0))) (LinearMap.range (Matrix.toLin' (N 1)))
  have hRinf : LinearMap.range (Matrix.toLin' (N 0)) ⊓ LinearMap.range (Matrix.toLin' (N 1)) =
      ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  have hker : LinearMap.ker (Matrix.toLin' (N 0 + N 1)) =
      LinearMap.ker (Matrix.toLin' (N 0)) ⊓ LinearMap.ker (Matrix.toLin' (N 1)) := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.toLin'_apply, Matrix.add_mulVec]
    constructor
    · intro hw
      have hmem : N 0 *ᵥ w ∈ LinearMap.range (Matrix.toLin' (N 0)) ⊓
          LinearMap.range (Matrix.toLin' (N 1)) := by
        refine ⟨⟨w, rfl⟩, ⟨-w, ?_⟩⟩
        rw [Matrix.toLin'_apply, Matrix.mulVec_neg, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero,
          add_comm]
        exact hw
      rw [hRinf, Submodule.mem_bot] at hmem
      refine ⟨hmem, ?_⟩
      rw [hmem, zero_add] at hw
      exact hw
    · rintro ⟨h0', h1'⟩
      rw [h0', h1', add_zero]
  have hrk01 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (N 0 + N 1))
  rw [Module.finrank_fin_fun, hker] at hrk01
  have hX2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (N 0 + N 1))) = 2 := by
    omega
  have hsum01 : ∑ i, (![1, 1, 0] : Fin 3 → ℂ) i • N i = N 0 + N 1 := by
    simp [Fin.sum_univ_three]
  refine ⟨![1, 1, 0], Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · rw [hsum01]
    exact hX2
  · exact hfin _ (by rw [hsum01]; exact hX2)

-- The `4 × 4` matrix with upper-right block `M` and zeros elsewhere.
private def blockM (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, M 0 0, M 0 1; 0, 0, M 1 0, M 1 1; 0, 0, 0, 0; 0, 0, 0, 0]

-- A basis adapted to the joint image puts the square-zero triple in block form.
private theorem sqZero_normal_form (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 3 → ℂ)
    (W : Submodule ℂ (Fin 4 → ℂ)) (hkill : ∀ i, ∀ k ∈ W, N i *ᵥ k = 0)
    (hrangeW : ∀ i y, N i *ᵥ y ∈ W)
    (hX : LinearMap.range (Matrix.toLin' (∑ i, x i • N i)) = W)
    (hX2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i, x i • N i))) = 2) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ, IsUnit U.det ∧ ∃ M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j, U⁻¹ * N j * U = blockM (M j)) ∧ ∑ j, x j • M j = 1 := by
  set X := ∑ i, x i • N i with hXdef
  have hXkill : ∀ k ∈ W, X *ᵥ k = 0 := by
    intro k hk
    rw [hXdef, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [Matrix.smul_mulVec, hkill i k hk, smul_zero]
  let b : Module.Basis (Fin 2) ℂ (LinearMap.range (Matrix.toLin' X)) :=
    Module.finBasisOfFinrankEq ℂ _ hX2
  choose u hu using fun m : Fin 2 => (b m).2
  have hu' : ∀ m, X *ᵥ u m = b m := fun m => by
    rw [← hu m, Matrix.toLin'_apply]
  have hbW : ∀ m, (b m : Fin 4 → ℂ) ∈ W := fun m => hX ▸ (b m).2
  let cols : Fin 4 → Fin 4 → ℂ := ![b 0, b 1, u 0, u 1]
  let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c => cols c r
  have hbli : ∀ s t : ℂ, s • (b 0 : Fin 4 → ℂ) + t • (b 1 : Fin 4 → ℂ) = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have hli := b.linearIndependent
    have := Fintype.linearIndependent_iff.mp hli ![s, t] (by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hst)
    exact ⟨this 0, this 1⟩
  have hU : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    have hcol : U.col = cols := by
      funext k i
      rfl
    rw [hcol, Fintype.linearIndependent_iff]
    intro a ha
    simp only [Fin.sum_univ_four, cols, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ha
    have hXa := congrArg (fun v => X *ᵥ v) ha
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXkill _ (hbW 0), hXkill _ (hbW 1), hu',
      smul_zero, zero_add, Matrix.mulVec_zero] at hXa
    obtain ⟨h2, h3⟩ := hbli _ _ hXa
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at ha
    obtain ⟨h0, h1⟩ := hbli _ _ ha
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have hUe : ∀ c, U *ᵥ Pi.single c 1 = cols c := by
    intro c
    ext r
    simp [U, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcolB : ∀ (B : Matrix (Fin 4) (Fin 4) ℂ) (r c : Fin 4), B r c = (B *ᵥ Pi.single c 1) r := by
    intro B r c
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcolmul : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ) (r c : Fin 4),
      (U⁻¹ * A * U) r c = (U⁻¹ *ᵥ (A *ᵥ cols c)) r := by
    intro A r c
    rw [hcolB (U⁻¹ * A * U) r c, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUe]
  have hUinv : ∀ c, U⁻¹ *ᵥ cols c = Pi.single c 1 := by
    intro c
    rw [← hUe c, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  have hW23 : ∀ w ∈ W, ∀ r : Fin 4, 2 ≤ (r : ℕ) → (U⁻¹ *ᵥ w) r = 0 := by
    intro w hw r hr
    have hw' : w ∈ LinearMap.range (Matrix.toLin' X) := hX ▸ hw
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨w, hw'⟩)
    simp only [Submodule.coe_smul, Fin.sum_univ_two, Submodule.coe_add] at hrepr
    rw [← hrepr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      show (b 0 : Fin 4 → ℂ) = cols 0 from rfl, show (b 1 : Fin 4 → ℂ) = cols 1 from rfl,
      hUinv, hUinv]
    fin_cases r
    · simp at hr
    · simp at hr
    · simp
    · simp
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
    !![(U⁻¹ * N j * U) 0 2, (U⁻¹ * N j * U) 0 3; (U⁻¹ * N j * U) 1 2, (U⁻¹ * N j * U) 1 3]
  have hzero : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ), (∀ k ∈ W, A *ᵥ k = 0) → (∀ y, A *ᵥ y ∈ W) →
      ∀ r c : Fin 4, ((c : ℕ) < 2 ∨ 2 ≤ (r : ℕ)) → (U⁻¹ * A * U) r c = 0 := by
    intro A hAk hAr r c hrc
    rw [hcolmul]
    rcases hrc with hc | hr
    · have hcW : cols c ∈ W := by
        fin_cases c
        · exact hbW 0
        · exact hbW 1
        · simp at hc
        · simp at hc
      rw [hAk _ hcW, Matrix.mulVec_zero, Pi.zero_apply]
    · exact hW23 _ (hAr _) r hr
  have hblock : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ), (∀ k ∈ W, A *ᵥ k = 0) →
      (∀ y, A *ᵥ y ∈ W) → U⁻¹ * A * U = blockM !![(U⁻¹ * A * U) 0 2, (U⁻¹ * A * U) 0 3;
        (U⁻¹ * A * U) 1 2, (U⁻¹ * A * U) 1 3] := by
    intro A hAk hAr
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.isValue, blockM, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one, Fin.mk_one, Fin.reduceFinMk, cons_val] <;>
      exact hzero A hAk hAr _ _ (by simp)
  refine ⟨U, hU, M, fun j => hblock (N j) (hkill j) (hrangeW j), ?_⟩
  -- the block of `X` is the identity
  have hXr : ∀ y, X *ᵥ y ∈ W := fun y => hX ▸ ⟨y, rfl⟩
  have hXb := hblock X hXkill hXr
  have hXsum : U⁻¹ * X * U = ∑ j, x j • (U⁻¹ * N j * U) := by
    rw [hXdef, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hX2c : ∀ r, (U⁻¹ * X * U) r 2 = (Pi.single 0 1 : Fin 4 → ℂ) r := by
    intro r
    rw [hcolmul, show X *ᵥ cols 2 = cols 0 by simp [cols, hu'], hUinv]
  have hX3c : ∀ r, (U⁻¹ * X * U) r 3 = (Pi.single 1 1 : Fin 4 → ℂ) r := by
    intro r
    rw [hcolmul, show X *ᵥ cols 3 = cols 1 by simp [cols, hu'], hUinv]
  ext p q
  have hent : ∀ r c, (U⁻¹ * X * U) r c = ∑ j, x j * (U⁻¹ * N j * U) r c := by
    intro r c
    rw [hXsum, Matrix.sum_apply]
    simp
  have e02 := hX2c 0
  have e12 := hX2c 1
  have e03 := hX3c 0
  have e13 := hX3c 1
  rw [hent] at e02 e12 e03 e13
  fin_cases p <;> fin_cases q
  · simpa [M, Matrix.sum_apply] using e02
  · simpa [M, Matrix.sum_apply] using e03
  · simpa [M, Matrix.sum_apply] using e12
  · simpa [M, Matrix.sum_apply] using e13

-- The discriminant of the characteristic polynomial of a `2 × 2` matrix.
private def disc2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)

-- A three-dimensional space of `2 × 2` matrices containing `1` contains a matrix with two distinct
-- eigenvalues.
private theorem disc2_ne_zero_of_indep (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ α β γ : ℂ, α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • A + γ • B = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0) :
    disc2 A ≠ 0 ∨ disc2 B ≠ 0 ∨ disc2 (A + B) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB, hAB⟩ := hcon
  simp only [disc2, Matrix.add_apply] at hA hB hAB
  -- coordinates of the traceless parts
  obtain ⟨p, hp⟩ : ∃ p, p = A 0 0 - A 1 1 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = B 0 0 - B 1 1 := ⟨_, rfl⟩
  have hA' : p ^ 2 + 4 * (A 0 1 * A 1 0) = 0 := by rw [hp]; exact hA
  have hB' : p' ^ 2 + 4 * (B 0 1 * B 1 0) = 0 := by rw [hp']; exact hB
  have hBil : 2 * p * p' + 4 * (A 0 1 * B 1 0 + B 0 1 * A 1 0) = 0 := by
    rw [hp, hp']
    linear_combination hAB - hA - hB
  have m1 : (p * B 0 1 - p' * A 0 1) ^ 2 = 0 := by
    linear_combination B 0 1 ^ 2 * hA' + A 0 1 ^ 2 * hB' - A 0 1 * B 0 1 * hBil
  have m2 : (p * B 1 0 - p' * A 1 0) ^ 2 = 0 := by
    linear_combination B 1 0 ^ 2 * hA' + A 1 0 ^ 2 * hB' - A 1 0 * B 1 0 * hBil
  have e1 : p * B 0 1 - p' * A 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp m1
  have e2 : p * B 1 0 - p' * A 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp m2
  have m3 : (A 0 1 * B 1 0 - B 0 1 * A 1 0) ^ 2 = 0 := by
    linear_combination (p * B 1 0 - p' * A 1 0) * e1 -
      (1 / 4) * (p' ^ 2 + 4 * (B 0 1 * B 1 0)) * hA' +
      (1 / 16) * (2 * p * p' + 4 * (A 0 1 * B 1 0 + B 0 1 * A 1 0)) * hBil
  have e3 : A 0 1 * B 1 0 - B 0 1 * A 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp m3
  -- `A - λ B` is a scalar for some `λ`, or `B` is a scalar
  have key : ∀ lam : ℂ, p - lam * p' = 0 → A 0 1 - lam * B 0 1 = 0 →
      A 1 0 - lam * B 1 0 = 0 → False := by
    intro lam h1 h2 h3
    have h1' : (A 0 0 - A 1 1) - lam * (B 0 0 - B 1 1) = 0 := by rw [← hp, ← hp']; exact h1
    have hrel : (-(A 0 0 - lam * B 0 0)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • A +
        (-lam) • B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, neg_sub, one_smul, neg_smul, Fin.zero_eta, Matrix.add_apply,
          Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, sub_add_cancel,
          Matrix.neg_apply, add_neg_cancel, Matrix.zero_apply, Fin.mk_one, Nat.reduceAdd, ne_eq,
          zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, zero_add, one_ne_zero]
      all_goals first
        | linear_combination h2 | linear_combination h3 | linear_combination -h1'
    exact one_ne_zero (h _ _ _ hrel).2.1
  by_cases hp0 : p' ≠ 0
  · refine key (p / p') (by field_simp; ring) ?_ ?_
    · rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hp0]
      linear_combination -e1
    · rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hp0]
      linear_combination -e2
  push Not at hp0
  by_cases hq0 : B 0 1 ≠ 0
  · refine key (A 0 1 / B 0 1) ?_ (by field_simp; ring) ?_
    · rw [hp0, mul_zero, sub_zero]
      have := e1
      rw [hp0, zero_mul, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hq0
    · rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hq0]
      linear_combination -e3
  push Not at hq0
  by_cases hr0 : B 1 0 ≠ 0
  · refine key (A 1 0 / B 1 0) ?_ ?_ (by field_simp; ring)
    · rw [hp0, mul_zero, sub_zero]
      have := e2
      rw [hp0, zero_mul, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hr0
    · rw [hq0, mul_zero, sub_zero]
      have := e3
      rw [hq0, zero_mul, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hr0
  push Not at hr0
  -- `B` is a scalar
  have hp0' : B 0 0 - B 1 1 = 0 := by rw [← hp']; exact hp0
  have hrel : (-B 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (0 : ℂ) • A + (1 : ℂ) • B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, neg_smul, zero_smul, add_zero, one_smul, Fin.zero_eta,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one, neg_add_cancel, Matrix.zero_apply, Fin.mk_one, Nat.reduceAdd, ne_eq,
        zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, neg_zero, hq0, one_ne_zero, hr0]
    linear_combination -hp0'
  exact one_ne_zero (h _ _ _ hrel).2.2

-- The block-diagonal `4 × 4` matrix with two equal blocks `M`.
private def blockDiag2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![M 0 0, M 0 1, 0, 0; M 1 0, M 1 1, 0, 0; 0, 0, M 0 0, M 0 1; 0, 0, M 1 0, M 1 1]

private theorem blockDiag2_mul_blockM (M A : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 M * blockM A = blockM (M * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, blockM, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem blockM_mul_blockDiag2 (A M : Matrix (Fin 2) (Fin 2) ℂ) :
    blockM A * blockDiag2 M = blockM (A * M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, blockM, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem blockDiag2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 A * blockDiag2 B = blockDiag2 (A * B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem blockDiag2_one : blockDiag2 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockDiag2]

private theorem blockDiag2_pow (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    blockDiag2 A ^ k = blockDiag2 (A ^ k) := by
  induction k with
  | zero => simp [blockDiag2_one]
  | succ k ih => rw [pow_succ, ih, blockDiag2_mul, pow_succ]

private theorem blockDiag2_sub_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    blockDiag2 M - μ • 1 = blockDiag2 (M - μ • 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockDiag2]

private theorem blockM_sum (a : Fin 3 → ℂ) (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j, a j • blockM (M j) = blockM (∑ j, a j • M j) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [blockM, Matrix.sum_apply, Fin.sum_univ_three]

private theorem disc2_eq_zero_of_nilpotent (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsNilpotent A) :
    (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) = 0 := by
  have htr := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hA)
  have hsq := pow_card_eq_zero_of_nilpotent hA
  have h00 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.trace_fin_two] at htr
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h11 : A 1 1 = -A 0 0 := by linear_combination htr
  rw [h11]
  linear_combination 4 * h00

private theorem blockDiag2_nonlocal (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : disc2 M ≠ 0) :
    ∀ μ : ℂ, ¬ IsNilpotent (blockDiag2 M - μ • 1) := by
  intro μ hμ
  rw [blockDiag2_sub_smul] at hμ
  obtain ⟨k, hk⟩ := hμ
  rw [blockDiag2_pow] at hk
  have hk' : (M - μ • 1) ^ k = 0 := by
    ext i j
    have := congrFun (congrFun hk (Fin.castLE (by norm_num) i)) (Fin.castLE (by norm_num) j)
    fin_cases i <;> fin_cases j <;> simpa [blockDiag2] using this
  apply hM
  have := disc2_eq_zero_of_nilpotent (M - μ • 1) ⟨k, hk'⟩
  simpa [disc2, Matrix.sub_apply, Matrix.one_apply] using this

-- The final step of the remaining square-zero case.
private theorem sqZero_finish (hNL : NonLocalOK 4) (N : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : IsUnit U.det)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ j, U⁻¹ * N j * U = blockM (M j))
    (x b : Fin 3 → ℂ) (hx : ∑ j, x j • M j = 1) (hb : disc2 (∑ j, b j • M j) ≠ 0) :
    N ∈ closure (simulDiagN 4 3) := by
  set MB := ∑ j, b j • M j
  have hconj : ∀ a : Fin 3 → ℂ, U⁻¹ * (∑ j, a j • N j) * U = blockM (∑ j, a j • M j) := by
    intro a
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hM]
    exact blockM_sum a M
  have hback : ∀ a : Fin 3 → ℂ, ∑ j, a j • N j = U * blockM (∑ j, a j • M j) * U⁻¹ := by
    intro a
    rw [← hconj a]
    simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU, Matrix.mul_nonsing_inv _ hU]
  set P := U * blockDiag2 MB * U⁻¹
  have hPcomm : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, MB * A = A * MB →
      P * (U * blockM A * U⁻¹) = (U * blockM A * U⁻¹) * P := by
    intro A hA
    simp only [P, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU]
    rw [← Matrix.mul_assoc (blockDiag2 MB), blockDiag2_mul_blockM, hA, ← blockM_mul_blockDiag2,
      Matrix.mul_assoc]
  have hPx : P * (∑ i, x i • N i) = (∑ i, x i • N i) * P := by
    rw [hback x, hx]
    exact hPcomm 1 (by rw [Matrix.mul_one, Matrix.one_mul])
  have hPb : P * (∑ i, b i • N i) = (∑ i, b i • N i) * P := by
    rw [hback b]
    exact hPcomm MB rfl
  have hind2 : ∀ s t : ℂ, s • x + t • b = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have hcomb : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • MB = 0 := by
      rw [← hx]
      simp only [MB, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
      have : ∀ j, s * x j + t * b j = 0 := fun j => by
        have := congrFun hst j
        simpa using this
      simp [this]
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero, smul_eq_zero] at hcomb
      exact ⟨hcomb.resolve_right one_ne_zero, ht⟩
    · exfalso
      apply hb
      have hMB : MB = (-(s / t)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have := congrArg (fun A => t⁻¹ • A) hcomb
        simp only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero] at this
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, div_eq_inv_mul]
        exact this
      rw [hMB]
      simp [disc2]
  obtain ⟨k, hk⟩ := exists_det_ne_zero hind2
  exact perturb_comb_mem_closure hNL N hN x b k hk P
    (conj_nonlocal U hU _ (blockDiag2_nonlocal MB hb))
    hPx hPb

-- The remaining square-zero case: all products vanish, the common kernel lies in the joint
-- image, and no pair of the matrices has a common kernel vector outside their joint image.
private theorem sqZero_hard_case {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hNL : NonLocalOK n) (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hprod : ∀ i j, N i * N j = 0) (hind : LinearIndependent ℂ N)
    (hpair : ∀ i j, i ≠ j → ∀ w, N i *ᵥ w = 0 → N j *ᵥ w = 0 →
      w ∈ LinearMap.range (Matrix.toLin' (N i)) ⊔ LinearMap.range (Matrix.toLin' (N j))) :
    N ∈ closure (simulDiagN n 3) := by
  obtain ⟨hn, x, hxcases, hX2, hXW⟩ := sqZero_structure hn4 N hprod hind hpair
  subst hn
  set W := ⨆ i, LinearMap.range (Matrix.toLin' (N i)) with hWdef
  have hrangeW : ∀ i y, N i *ᵥ y ∈ W := fun i y => Submodule.mem_iSup_of_mem i ⟨y, rfl⟩
  have hkillW : ∀ i, ∀ k ∈ W, N i *ᵥ k = 0 := by
    intro i k hk
    have hle : W ≤ LinearMap.ker (Matrix.toLin' (N i)) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        hprod i j, Matrix.zero_mulVec]
    simpa using hle hk
  obtain ⟨U, hU, M, hM, hxM⟩ := sqZero_normal_form N x W hkillW hrangeW hXW hX2
  have hN : ∀ i j, N i * N j = N j * N i := fun i j => by rw [hprod, hprod]
  have hMind : ∀ a : Fin 3 → ℂ, ∑ j, a j • M j = 0 → ∀ j, a j = 0 := by
    intro a ha
    have h0 : ∑ j, a j • N j = 0 := by
      have hc : U⁻¹ * (∑ j, a j • N j) * U = 0 := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, hM]
        rw [blockM_sum, ha]
        ext i k
        fin_cases i <;> fin_cases k <;> simp [blockM]
      have := congrArg (fun A => U * A * U⁻¹) hc
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU,
        Matrix.mul_nonsing_inv _ hU] using this
    exact Fintype.linearIndependent_iff.mp hind a h0
  rcases hxcases with rfl | rfl | rfl | rfl
  · have h1 : M 0 = 1 := by simpa [Fin.sum_univ_three] using hxM
    rcases disc2_ne_zero_of_indep (M 1) (M 2) (fun α β γ h => by
      have := hMind ![α, β, γ] (by rw [← h, ← h1]; simp [Fin.sum_univ_three])
      exact ⟨this 0, this 1, this 2⟩) with hd | hd | hd
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 1, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 0, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 1, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)
  · have h1 : M 1 = 1 := by simpa [Fin.sum_univ_three] using hxM
    rcases disc2_ne_zero_of_indep (M 0) (M 2) (fun α β γ h => by
      have := hMind ![β, α, γ] (by rw [← h, ← h1]; simp [Fin.sum_univ_three]; abel)
      exact ⟨this 1, this 0, this 2⟩) with hd | hd | hd
    · exact sqZero_finish hNL N hN U hU M hM _ ![1, 0, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 0, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![1, 0, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)
  · have h1 : M 2 = 1 := by simpa [Fin.sum_univ_three] using hxM
    rcases disc2_ne_zero_of_indep (M 0) (M 1) (fun α β γ h => by
      have := hMind ![β, γ, α] (by rw [← h, ← h1]; simp [Fin.sum_univ_three]; abel)
      exact ⟨this 2, this 0, this 1⟩) with hd | hd | hd
    · exact sqZero_finish hNL N hN U hU M hM _ ![1, 0, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 1, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![1, 1, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
  · have h1 : M 0 + M 1 = 1 := by simpa [Fin.sum_univ_three] using hxM
    rcases disc2_ne_zero_of_indep (M 1) (M 2) (fun α β γ h => by
      have := hMind ![α, α + β, γ] (by
        rw [← h, ← h1]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_add, add_smul]
        abel)
      refine ⟨this 0, ?_, this 2⟩
      have h0 := this 0
      have h01 := this 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h01
      rw [h0, zero_add] at h01
      exact h01) with hd | hd | hd
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 1, 0] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 0, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)
    · exact sqZero_finish hNL N hN U hU M hM _ ![0, 1, 1] hxM
        (by simpa [Fin.sum_univ_three] using hd)

-- Commuting triples of nilpotent `n × n` matrices, `n ≤ 4`, whose matrices are linearly
-- independent and have no cyclic vector.
private theorem indep_nilpotent_mem_closure {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hNL : NonLocalOK n) (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ i j, N i * N j = N j * N i) (hnil : ∀ i, IsNilpotent (N i))
    (hind : LinearIndependent ℂ N) (hcyc : ∀ i v, ¬ IsUnit (krylovN (N i) v).det) :
    N ∈ closure (simulDiagN n 3) := by
  by_cases hsq : ∃ i, N i * N i ≠ 0
  · obtain ⟨i, hi⟩ := hsq
    obtain rfl := eq_four_of_sq_ne_zero hn2 hn4 (N i) (hnil i) (hcyc i) hi
    exact indep_via_X hNL N hN hnil (N i) (fun j => hN i j) (hnil i) hi (hcyc i)
  push Not at hsq
  by_cases hprod : ∃ i j, N i * N j ≠ 0
  · obtain ⟨i, j, hij⟩ := hprod
    set X := N i + N j with hXdef
    have hXN : ∀ k, X * N k = N k * X := fun k => by
      rw [hXdef, add_mul, mul_add, hN i k, hN j k]
    have hX2 : X * X ≠ 0 := by
      intro h
      apply hij
      have h' : X * X = (2 : ℂ) • (N i * N j) := by
        rw [hXdef, add_mul, mul_add, mul_add, hsq i, hsq j, hN j i, two_smul]
        abel
      rw [h', smul_eq_zero] at h
      exact h.resolve_left two_ne_zero
    have hXnil : IsNilpotent X := (Commute.isNilpotent_add (hN i j) (hnil i) (hnil j))
    by_cases hXc : ∃ v, IsUnit (krylovN X v).det
    · obtain ⟨v, hv⟩ := hXc
      exact commute_cyclicN_mem_closure N X v hv fun k => (hXN k).symm
    push Not at hXc
    obtain rfl := eq_four_of_sq_ne_zero hn2 hn4 X hXnil hXc hX2
    exact indep_via_X hNL N hN hnil X hXN hXnil hX2 hXc
  push Not at hprod
  -- all products vanish
  by_cases hKW : ∃ w, (∀ i, N i *ᵥ w = 0) ∧ w ∉ ⨆ i, LinearMap.range (Matrix.toLin' (N i))
  · obtain ⟨w, hwK, hwW⟩ := hKW
    obtain ⟨P, hP, hPc⟩ := rankOne_commuting hn2 w _ hwW
    have hPN : ∀ i, P * N i = N i * P := fun i =>
      hPc (N i) (hwK i) fun x => Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
    exact perturb_local_mem_closure hNL N hN P hP (hPN 1) (hPN 2)
  -- a pair with a common kernel vector outside its joint image
  have hpairP : ∀ i j, (∃ w, N i *ᵥ w = 0 ∧ N j *ᵥ w = 0 ∧
      w ∉ LinearMap.range (Matrix.toLin' (N i)) ⊔ LinearMap.range (Matrix.toLin' (N j))) →
      ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ μ : ℂ, ¬ IsNilpotent (P - μ • 1)) ∧
        P * N i = N i * P ∧ P * N j = N j * P := by
    rintro i j ⟨w, hwi, hwj, hw⟩
    obtain ⟨P, hP, hPc⟩ := rankOne_commuting hn2 w _ hw
    exact ⟨P, hP, hPc (N i) hwi fun x => Submodule.mem_sup_left ⟨x, rfl⟩,
      hPc (N j) hwj fun x => Submodule.mem_sup_right ⟨x, rfl⟩⟩
  by_cases h12 : ∃ w, N 1 *ᵥ w = 0 ∧ N 2 *ᵥ w = 0 ∧
      w ∉ LinearMap.range (Matrix.toLin' (N 1)) ⊔ LinearMap.range (Matrix.toLin' (N 2))
  · obtain ⟨P, hP, h1, h2⟩ := hpairP 1 2 h12
    exact perturb_local_mem_closure hNL N hN P hP h1 h2
  by_cases h02 : ∃ w, N 0 *ᵥ w = 0 ∧ N 2 *ᵥ w = 0 ∧
      w ∉ LinearMap.range (Matrix.toLin' (N 0)) ⊔ LinearMap.range (Matrix.toLin' (N 2))
  · obtain ⟨P, hP, h1, h2⟩ := hpairP 0 2 h02
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    exact simulDiagN_comp_perm σ (perturb_local_mem_closure hNL (N ∘ σ) (fun i j => hN _ _) P hP
      (by rw [Function.comp_apply, show σ 1 = 0 by decide]; exact h1)
      (by rw [Function.comp_apply, show σ 2 = 2 by decide]; exact h2))
  by_cases h01 : ∃ w, N 0 *ᵥ w = 0 ∧ N 1 *ᵥ w = 0 ∧
      w ∉ LinearMap.range (Matrix.toLin' (N 0)) ⊔ LinearMap.range (Matrix.toLin' (N 1))
  · obtain ⟨P, hP, h1, h2⟩ := hpairP 0 1 h01
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    exact simulDiagN_comp_perm σ (perturb_local_mem_closure hNL (N ∘ σ) (fun i j => hN _ _) P hP
      (by rw [Function.comp_apply, show σ 1 = 1 by decide]; exact h2)
      (by rw [Function.comp_apply, show σ 2 = 0 by decide]; exact h1))
  push Not at h01 h02 h12
  refine sqZero_hard_case hn2 hn4 hNL N hprod hind fun i j hij w hwi hwj => ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 w hwi hwj
  · exact h02 w hwi hwj
  · rw [sup_comm]
    exact h01 w hwj hwi
  · exact absurd rfl hij
  · exact h12 w hwi hwj
  · rw [sup_comm]
    exact h02 w hwj hwi
  · rw [sup_comm]
    exact h12 w hwj hwi
  · exact absurd rfl hij

-- Commuting triples of nilpotent `n × n` matrices, `n ≤ 4`.
private theorem nilpotent_triple_mem_closure {n : ℕ} (hn : n ≤ 4)
    (N : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i j, N i * N j = N j * N i)
    (hnil : ∀ i, IsNilpotent (N i)) (hNL : NonLocalOK n) : N ∈ closure (simulDiagN n 3) := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · refine subset_closure ⟨1, by simp, fun _ => 0, fun i => ?_⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact Matrix.ext fun a => Fin.elim0 a
    · have hpow := pow_card_eq_zero_of_nilpotent (hnil i)
      rw [pow_one] at hpow
      simp [hpow]
  by_cases hcyc : ∃ i v, IsUnit (krylovN (N i) v).det
  · obtain ⟨i, v, hv⟩ := hcyc
    exact commute_cyclicN_mem_closure N (N i) v hv fun j => hN j i
  push Not at hcyc
  by_cases hind : LinearIndependent ℂ N
  · exact indep_nilpotent_mem_closure hn2 hn hNL N hN hnil hind hcyc
  obtain ⟨a, ha, hne⟩ := Fintype.not_linearIndependent_iff.mp hind
  simp only [Fin.sum_univ_three] at ha
  by_cases h2 : a 2 ≠ 0
  · refine dep_nilpotent_mem_closure hn2 hn hNL N hN hnil (-(a 0 / a 2)) (-(a 1 / a 2)) ?_
    have : a 2 • N 2 = -(a 0 • N 0 + a 1 • N 1) := by
      rw [← add_eq_zero_iff_eq_neg', ← ha]
    calc N 2 = (a 2)⁻¹ • (a 2 • N 2) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = _ := by
        rw [this, smul_neg, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
        congr 2 <;> field_simp
  push Not at h2
  by_cases h1 : a 1 ≠ 0
  · -- swap the last two matrices
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    refine simulDiagN_comp_perm σ (dep_nilpotent_mem_closure hn2 hn hNL (N ∘ σ)
      (fun i j => hN _ _) (fun i => hnil _) (-(a 0 / a 1)) 0 ?_)
    simp only [Function.comp_apply, σ, Equiv.swap_apply_left, zero_smul, add_zero]
    have hσ0 : σ 0 = 0 := by decide
    rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by
      decide]
    rw [h2, zero_smul, add_zero] at ha
    have : a 1 • N 1 = -(a 0 • N 0) := eq_neg_of_add_eq_zero_right ha
    calc N 1 = (a 1)⁻¹ • (a 1 • N 1) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      _ = _ := by
        rw [this, smul_neg, smul_smul, ← neg_smul]
        congr 1
        ring
  push Not at h1
  have h0 : a 0 ≠ 0 := by
    obtain ⟨k, hk⟩ := hne
    fin_cases k
    · exact hk
    · exact absurd h1 hk
    · exact absurd h2 hk
  rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at ha
  have hN0 : N 0 = 0 := ha.resolve_left h0
  -- `N 0 = 0`: rotate it to the last place
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  refine simulDiagN_comp_perm σ (dep_nilpotent_mem_closure hn2 hn hNL (N ∘ σ)
    (fun i j => hN _ _) (fun i => hnil _) 0 0 ?_)
  simp only [Function.comp_apply, σ]
  rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide, hN0]
  simp

private theorem comm_triple_mem_closure_le (n : ℕ) (hn : n ≤ 4)
    (Z : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (hZ : ∀ i j, Z i * Z j = Z j * Z i) :
    Z ∈ closure (simulDiagN n 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hNL : NonLocalOK n := by
    rintro W hW ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact subset_closure ⟨1, by simp, fun _ => 0, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨a, b, hab, ha, hb, U, hU, Z₁, Z₂, h₁, h₂, hZU⟩ := exists_split W hW i hi hn0
    have hb1 := blockTriple_mem_closure (ih a (by omega) (by omega) Z₁ h₁)
      (ih b (by omega) (by omega) Z₂ h₂)
    subst hab
    have h := closure_simulDiagN_conj U hU hb1
    convert h using 1
    funext j
    rw [hZU j]
    rfl
  by_cases hloc : ∀ i, ∃ μ : ℂ, IsNilpotent (Z i - μ • 1)
  · choose μ hμ using hloc
    have hN := nilpotent_triple_mem_closure hn (fun i => Z i - μ i • 1)
      (fun i j => by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hZ i j, smul_smul, mul_comm (μ i)]
        abel) hμ hNL
    have h := closure_simulDiagN_affine (fun i j => if i = j then 1 else 0) μ hN
    convert h using 1
    funext i
    simp [Finset.sum_ite_eq, ite_smul]
  · simp only [not_forall, not_exists] at hloc
    exact hNL Z hZ hloc

-- Commuting triples of `4 × 4` complex matrices are limits of simultaneously diagonalizable
-- triples.
private theorem commuting_triple_mem_closure (Z : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hZ : ∀ i j, Z i * Z j = Z j * Z i) : Z ∈ closure (simulDiagN 4 3) :=
  comm_triple_mem_closure_le 4 le_rfl Z hZ

private theorem diagonal_affine (c : ℂ) (a : Fin 3 → ℂ) (D : Fin 3 → Fin 4 → ℂ) :
    diagonal (fun r => c * (1 - ∑ i, a i * D i r)) = c • (1 - ∑ i, a i • diagonal (D i)) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [Matrix.sum_apply]
  · simp [diagonal_apply_ne _ hpq, Matrix.sum_apply, Matrix.one_apply_ne hpq]

private theorem commuting_tuple_mem_closure (Y : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (hY : ∀ k l, Y k * Y l = Y l * Y k) (α : Fin 4 → ℂ) (hα : ∑ k, α k • Y k = 1) :
    Y ∈ closure (simulDiagN 4 4) := by
  obtain ⟨k0, hk0⟩ : ∃ k0, α k0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp [hcon] at hα
  let Ψ : (Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) → (Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) := fun W =>
    Fin.insertNth k0 ((α k0)⁻¹ • (1 - ∑ i, α (k0.succAbove i) • W i)) W
  have hΨ : Continuous Ψ := by
    simp only [Ψ]
    fun_prop
  have hZ := commuting_triple_mem_closure (fun i => Y (k0.succAbove i)) fun i j => hY _ _
  have hYk0 : Y k0 = (α k0)⁻¹ • (1 - ∑ i, α (k0.succAbove i) • Y (k0.succAbove i)) := by
    rw [Fin.sum_univ_succAbove _ k0] at hα
    rw [← hα, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  have hΨY : Ψ (fun i => Y (k0.succAbove i)) = Y := by
    conv_rhs => rw [← Fin.insertNth_self_removeNth k0 Y, hYk0]
    rfl
  have himage : Ψ '' simulDiagN 4 3 ⊆ simulDiagN 4 4 := by
    rintro _ ⟨W, ⟨S, hS, D, hD⟩, rfl⟩
    refine ⟨S, hS, Fin.insertNth k0
      (fun r => (α k0)⁻¹ * (1 - ∑ i, α (k0.succAbove i) * D i r)) D, fun k => ?_⟩
    refine Fin.succAboveCases k0 ?_ (fun i => ?_) k
    · simp only [Ψ, Fin.insertNth_apply_same, hD, diagonal_affine, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv _ hS,
        Finset.mul_sum, Finset.sum_mul]
    · simp only [Ψ, Fin.insertNth_apply_succAbove, hD]
  rw [← hΨY]
  exact closure_mono himage (image_closure_subset_closure_image hΨ ⟨_, hZ, rfl⟩)

private theorem slice3_single (T : Table) (k : Fin 4) (i j : Fin 4) :
    slice3 T (Pi.single k 1) i j = T (i, j, k) := by
  simp [slice3, Pi.single_apply]

private theorem generic_case {T : Table} (hT : T ∈ lowDegZero) (α : Fin 4 → ℂ)
    (hα : (slice3 T α).det ≠ 0) : T ∈ closure rankAtMostFour := by
  set P := slice3 T α with hP
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hα
  let M : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun k => slice3 T (Pi.single k 1)
  let Y : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun k => P⁻¹ * M k
  have hadj : adjugate P = P.det • P⁻¹ := by
    calc adjugate P = P⁻¹ * (P * adjugate P) := (nonsing_inv_mul_cancel_left P _ hPu).symm
      _ = P.det • P⁻¹ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hY : ∀ k l, Y k * Y l = Y l * Y k := by
    intro k l
    have h := strassen_of_mem_lowDegZero hT α (Pi.single k 1) (Pi.single l 1)
    rw [← hP, hadj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h
    have h' := smul_right_injective _ hα h
    simp only [Y, Matrix.mul_assoc]
    congr 1
    simpa only [Matrix.mul_assoc] using h'
  have hMsum : ∑ k, α k • M k = P := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, M, slice3_single, smul_eq_mul]
    simp only [hP, slice3, of_apply]
  have hsum : ∑ k, α k • Y k = 1 := by
    simp only [Y, ← Matrix.mul_smul, ← Finset.mul_sum, hMsum]
    exact nonsing_inv_mul _ hPu
  have hcl := commuting_tuple_mem_closure Y hY α hsum
  let Φ : (Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) → Table := fun Z x => (P * Z x.2.2) x.1 x.2.1
  have hΦ : Continuous Φ := by
    refine continuous_pi fun x => ?_
    exact ((continuous_const.matrix_mul (continuous_apply x.2.2)).matrix_elem x.1 x.2.1)
  have hΦY : Φ Y = T := by
    funext x
    obtain ⟨i, j, k⟩ := x
    simp only [Φ, Y, mul_nonsing_inv_cancel_left P _ hPu, M, slice3_single]
  have himage : Φ '' simulDiagN 4 4 ⊆ rankAtMostFour := by
    rintro _ ⟨Z, ⟨S, -, D, hD⟩, rfl⟩
    refine ⟨fun r i => (P * S) i r, fun r j => S⁻¹ r j, fun r k => D k r, fun i j k => ?_⟩
    have e : P * (S * diagonal (D k) * S⁻¹) = P * S * diagonal (D k) * S⁻¹ := by
      simp only [Matrix.mul_assoc]
    simp only [Φ, hD, e]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [← hΦY]
  exact closure_mono himage (image_closure_subset_closure_image hΦ ⟨_, hcl, rfl⟩)

/-! ### Two-dimensional slice spaces -/

private theorem conj_affine_aux (P S : Matrix (Fin 4) (Fin 4) ℂ) (hS : IsUnit S.det) (a c : ℂ)
    (d : Fin 4 → ℂ) :
    P * (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + c • (S * diagonal d * S⁻¹)) =
      P * S * diagonal (fun r => a + c * d r) * S⁻¹ := by
  have hdiag : diagonal (fun r => a + c * d r) =
      a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + c • diagonal d := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
  rw [hdiag, Matrix.mul_add (P * S), Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hS, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

-- Tables whose slices along the third index lie in a two-dimensional space are limits of tables
-- of rank at most four.
private theorem twoTerm_mem_closure (A B : Matrix (Fin 4) (Fin 4) ℂ) (φ ψ : Fin 4 → ℂ) :
    (fun x : Fin 4 × Fin 4 × Fin 4 => A x.1 x.2.1 * φ x.2.2 + B x.1 x.2.1 * ψ x.2.2) ∈
      closure rankAtMostFour := by
  let F : ℂ → Table := fun ε x => (A + ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)) x.1 x.2.1 * φ x.2.2 +
    B x.1 x.2.1 * ψ x.2.2
  have hF : Continuous F := by
    refine continuous_pi fun x => ?_
    simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hF0 : F 0 = fun x => A x.1 x.2.1 * φ x.2.2 + B x.1 x.2.1 * ψ x.2.2 := by
    funext x
    simp [F]
  -- the bad parameters: roots of `det (A + ε • 1)`
  let G : Polynomial ℂ := (-A).charpoly
  have hG : ∀ ε : ℂ, G.eval ε = (A + ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det := by
    intro ε
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, add_comm, Matrix.diagonal_apply]
  have hG0 : G ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  let Bad : Set ℂ := {ε | G.eval ε = 0}
  have hBad : Bad.Countable :=
    (G.roots.toFinset.finite_toSet.subset fun s hs => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hG0]
      exact hs).countable
  have hgood : ∀ ε ∉ Bad, F ε ∈ closure rankAtMostFour := by
    intro ε hε
    set P := A + ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr (by rw [← hG]; exact hε)
    let Y : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := ![P⁻¹ * B, 0, 0]
    have hYc : ∀ i j, Y i * Y j = Y j * Y i := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Y]
    have hcl := commuting_triple_mem_closure Y hYc
    let Φ : (Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) → Table := fun Z x =>
      (P * (φ x.2.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ψ x.2.2 • Z 0)) x.1 x.2.1
    have hΦ : Continuous Φ := by
      refine continuous_pi fun x => ?_
      have hin : Continuous fun Z : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ =>
          φ x.2.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ψ x.2.2 • Z 0 := by fun_prop
      exact (continuous_const.matrix_mul hin).matrix_elem _ _
    have hΦY : Φ Y = F ε := by
      funext x
      simp only [Φ, Y, F, Matrix.cons_val_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_nonsing_inv_cancel_left _ _ hPu, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, P]
      ring
    have himage : Φ '' simulDiagN 4 3 ⊆ rankAtMostFour := by
      rintro _ ⟨Z, ⟨S, hS, D, hD⟩, rfl⟩
      refine ⟨fun r i => (P * S) i r, fun r j => S⁻¹ r j, fun r k => φ k + ψ k * D 0 r,
        fun i j k => ?_⟩
      have e := conj_affine_aux P S hS (φ k) (ψ k) (D 0)
      simp only [Φ, hD, e]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [← hΦY]
    exact closure_mono himage (image_closure_subset_closure_image hΦ ⟨_, hcl, rfl⟩)
  rw [← hF0]
  exact closure_minimal (fun x hx => hx) isClosed_closure
    (mem_closure_of_param F hF Bad hBad hgood)

/-! ### Koszul minors of degree nine -/

-- The Levi-Civita symbol on `Fin 3`.
private def lc (a b c : Fin 3) : ℂ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c

-- The matrix of `v ↦ z × v` (up to sign).
private def crossMat (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => ∑ c, lc a b c * z c

private theorem crossMat_mulVec_self (z : Fin 3 → ℂ) : crossMat z *ᵥ z = 0 := by
  ext a
  fin_cases a <;> simp [crossMat, lc, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem matrix_rank_add_le {m n : Type*} [Fintype n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

private theorem rank_crossMat_le (z : Fin 3 → ℂ) : (crossMat z).rank ≤ 2 := by
  by_cases hz : z = 0
  · have : crossMat z = 0 := by
      ext a b
      simp [crossMat, hz]
    rw [this, Matrix.rank_zero]
    norm_num
  · have hker : z ∈ LinearMap.ker (crossMat z).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, crossMat_mulVec_self]
    have hrk := LinearMap.finrank_range_add_finrank_ker (crossMat z).mulVecLin
    rw [Module.finrank_fin_fun] at hrk
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker (crossMat z).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, hker⟩, fun h => hz (congrArg Subtype.val h)⟩
    unfold Matrix.rank
    omega

-- The Koszul flattening of the restriction of a table along `L : ℂ⁴ → ℂ³` in the third index.
private def koszulMat (L : Matrix (Fin 3) (Fin 4) ℂ) (T : Table) :
    Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ :=
  Matrix.of fun p q => ∑ c, lc p.1 q.1 c * ∑ k, L c k * T (p.2, q.2, k)

private theorem rank_koszulMat_le (L : Matrix (Fin 3) (Fin 4) ℂ) {T : Table}
    (hT : T ∈ rankAtMostFour) : (koszulMat L T).rank ≤ 8 := by
  obtain ⟨a, b, c, h⟩ := hT
  let Nr : Fin 4 → Matrix (Fin 3 × Fin 4) (Fin 3) ℂ := fun r =>
    Matrix.of fun p a' => if p.1 = a' then a r p.2 else 0
  let Qr : Fin 4 → Matrix (Fin 3) (Fin 3 × Fin 4) ℂ := fun r =>
    Matrix.of fun b' q => if b' = q.1 then b r q.2 else 0
  have hsum : koszulMat L T = ∑ r, Nr r * crossMat (L *ᵥ c r) * Qr r := by
    ext p q
    simp only [koszulMat, Matrix.of_apply, h, Matrix.sum_apply, Matrix.mul_apply, Nr, Qr,
      crossMat, Matrix.mulVec, dotProduct, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  have hterm : ∀ r, (Nr r * crossMat (L *ᵥ c r) * Qr r).rank ≤ 2 := fun r =>
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
      (rank_crossMat_le _)
  rw [hsum, Fin.sum_univ_four]
  set A : Fin 4 → Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ := fun r =>
    Nr r * crossMat (L *ᵥ c r) * Qr r with hAdef
  have e1 := matrix_rank_add_le (A 0 + A 1 + A 2) (A 3)
  have e2 := matrix_rank_add_le (A 0 + A 1) (A 2)
  have e3 := matrix_rank_add_le (A 0) (A 1)
  have t0 : (A 0).rank ≤ 2 := hterm 0
  have t1 : (A 1).rank ≤ 2 := hterm 1
  have t2 : (A 2).rank ≤ 2 := hterm 2
  have t3 : (A 3).rank ≤ 2 := hterm 3
  change (A 0 + A 1 + A 2 + A 3).rank ≤ 8
  omega

-- The Koszul flattening with polynomial entries.
private noncomputable def koszulPoly (L : Matrix (Fin 3) (Fin 4) ℂ) :
    Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) (MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ) :=
  Matrix.of fun p q => ∑ c, C (lc p.1 q.1 c) * ∑ k, C (L c k) * X (p.2, q.2, k)

-- Tables whose slices along the third index lie in a space of dimension at most two.
private def twoTermRep (T : Table) : Prop :=
  ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, ∃ φ ψ : Fin 4 → ℂ,
    ∀ i j k, T (i, j, k) = A i j * φ k + B i j * ψ k

-- Tables whose slices along the third index lie in a space of dimension at most three.
private def threeTermRep (T : Table) : Prop :=
  ∃ A : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ, ∃ φ : Fin 3 → Fin 4 → ℂ,
    ∀ i j k, T (i, j, k) = ∑ l, A l i j * φ l k

private theorem twoTermRep_mem_closure {T : Table} (h : twoTermRep T) :
    T ∈ closure rankAtMostFour := by
  obtain ⟨A, B, φ, ψ, hT⟩ := h
  have : T = fun x : Fin 4 × Fin 4 × Fin 4 => A x.1 x.2.1 * φ x.2.2 + B x.1 x.2.1 * ψ x.2.2 := by
    funext x
    obtain ⟨i, j, k⟩ := x
    exact hT i j k
  rw [this]
  exact twoTerm_mem_closure A B φ ψ

private theorem twoTermRep_any_mem_salmonVariety {T : Table}
    (h : twoTermRep T ∨ twoTermRep (T ∘ e13) ∨ twoTermRep (T ∘ e23)) : T ∈ salmonVariety := by
  rcases h with h | h | h
  · exact closure_subset_salmonVariety (twoTermRep_mem_closure h)
  · exact mem_salmonVariety_of_comp e13 (fun S hS => comp_e13_mem hS)
      (closure_subset_salmonVariety (twoTermRep_mem_closure h))
  · exact mem_salmonVariety_of_comp e23 (fun S hS => comp_e23_mem hS)
      (closure_subset_salmonVariety (twoTermRep_mem_closure h))

-- Exchanging the first two indices.
private def e12 : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Tables with two factors of dimension three -/

private abbrev Sq3 := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Rect := Matrix (Fin 4) (Fin 3) ℂ
private abbrev Grid := Fin 4 → Sq3

private def expandGrid (A B : Rect) (Z : Grid) : Table :=
  fun x => (A * Z x.2.2 * Bᵀ) x.1 x.2.1

private def symmetricGrid (Z : Grid) : Prop := ∀ k i j, Z k i j = Z k j i

-- Coefficients of a polynomial restricted to lines through a point depend continuously
-- on the direction of the line.
private theorem lineExpansion (P : Table) (f : MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ) :
    ∃ p : Polynomial C(Table, ℂ), ∀ W : Table, ∀ t : ℂ,
      p.eval (ContinuousMap.const Table t) W = eval (P + t • W) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C (ContinuousMap.const Table a), fun W t => ?_⟩
    rw [Polynomial.eval_C, ContinuousMap.const_apply, eval_C]
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    refine ⟨p + q, fun W t => ?_⟩
    rw [Polynomial.eval_add, ContinuousMap.add_apply, hp, hq, map_add]
  | mul_X f i hf =>
    obtain ⟨p, hp⟩ := hf
    let v : C(Table, ℂ) := ⟨fun W => W i, continuous_apply _⟩
    refine ⟨p * (Polynomial.C (ContinuousMap.const Table (P i)) +
      Polynomial.X * Polynomial.C v), fun W t => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, ContinuousMap.mul_apply, hp, map_mul, eval_X]
    rfl

-- If curves in a set have every direction in S at a point, and their rescaled secants
-- stay in S, then every polynomial vanishing on the curves vanishes along those lines.
private theorem directions_zero (S : Set Table) (p : Polynomial C(Table, ℂ))
    (h : ∀ W ∈ S, ∃ V : ℂ → Table, Continuous V ∧ V 0 = W ∧ ∀ t : ℂ, t ≠ 0 →
      V t ∈ S ∧ p.eval (ContinuousMap.const Table t) (V t) = 0) :
    ∀ W ∈ S, ∀ t : ℂ, p.eval (ContinuousMap.const Table t) W = 0 := by
  have h0 : ∀ W ∈ S, p.coeff 0 W = 0 := by
    intro W hW
    obtain ⟨V, hv, rfl, hV⟩ := h W hW
    have hc : Continuous fun t : ℂ => p.eval (ContinuousMap.const Table t) (V t) := by
      simp only [Polynomial.eval_eq_sum_range, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
        ContinuousMap.pow_apply, ContinuousMap.const_apply]
      fun_prop
    have he := Continuous.ext_on ((Set.countable_singleton (0 : ℂ)).dense_compl ℂ) hc
      (continuous_const (y := (0 : ℂ))) (fun t ht => (hV t ht).2)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using congrFun he 0
  intro W hW t
  by_cases hd : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C, h0 W hW]
  have hq : ∀ W ∈ S, ∃ V : ℂ → Table, Continuous V ∧ V 0 = W ∧ ∀ t : ℂ, t ≠ 0 →
      V t ∈ S ∧ p.divX.eval (ContinuousMap.const Table t) (V t) = 0 := by
    intro Z hZ
    obtain ⟨V, hv, rfl, hV⟩ := h Z hZ
    refine ⟨V, hv, rfl, fun s hs => ⟨(hV s hs).1, ?_⟩⟩
    have he := (hV s hs).2
    conv_lhs at he => rw [← p.divX_mul_X_add]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
      h0 _ (hV s hs).1, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hs
  have hi := directions_zero S p.divX hq W hW t
  conv_lhs => rw [← p.divX_mul_X_add]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, hi, zero_mul, h0 W hW, add_zero]
termination_by p.natDegree
decreasing_by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega

private theorem mem_of_directions (P : Table) (S : Set Table)
    (h : ∀ W ∈ S, ∃ V : ℂ → Table, Continuous V ∧ V 0 = W ∧ ∀ t : ℂ, t ≠ 0 →
      V t ∈ S ∧ P + t • V t ∈ rankAtMostFour) {W : Table} (hW : W ∈ S) :
    P + W ∈ salmonVariety := by
  intro f hf
  obtain ⟨p, hp⟩ := lineExpansion P f
  have hdir : ∀ W ∈ S, ∃ V : ℂ → Table, Continuous V ∧ V 0 = W ∧ ∀ t : ℂ, t ≠ 0 →
      V t ∈ S ∧ p.eval (ContinuousMap.const Table t) (V t) = 0 := by
    intro Z hZ
    obtain ⟨V, hv, he, hV⟩ := h Z hZ
    refine ⟨V, hv, he, fun t ht => ⟨(hV t ht).1, ?_⟩⟩
    rw [hp]
    exact hf _ (hV t ht).2
  have hz := directions_zero S p hdir W hW 1
  rw [hp, one_smul] at hz
  exact hz

-- The squares of a projective frame of four points in the plane.
private def frame3 : Fin 4 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

private def squares (v : Fin 4 → Fin 3 → ℂ) (d : Fin 4 → Fin 4 → ℂ) : Grid :=
  fun k => Matrix.of fun i j => ∑ r, v r i * v r j * d k r

private theorem squares_rank (A B : Rect) (v : Fin 4 → Fin 3 → ℂ) (d : Fin 4 → Fin 4 → ℂ) :
    expandGrid A B (squares v d) ∈ rankAtMostFour := by
  refine ⟨fun r => A *ᵥ v r, fun r => B *ᵥ v r, fun r k => d k r, fun i j k => ?_⟩
  simp only [expandGrid, squares, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by ring

private def frameDir (k : Fin 4) (u : Fin 3 → ℂ) (d : Fin 4 → ℂ) : Sq3 :=
  Matrix.of fun i j => u i * frame3 k j + frame3 k i * u j +
    ∑ r, frame3 r i * frame3 r j * d r

private theorem frameDir_surjective (k : Fin 4) (M : Sq3) (hs : ∀ i j, M i j = M j i) :
    ∃ u d, frameDir k u d = M := by
  let a := M 0 1
  let b := M 0 2
  let c := M 1 2
  let u : Fin 3 → ℂ := ![(a + b - c) / 2, (a + c - b) / 2, (b + c - a) / 2]
  have e10 := hs 1 0
  have e20 := hs 2 0
  have e21 := hs 2 1
  fin_cases k
  case' «0» => refine ⟨![0, a - c, b - c], ![M 0 0 - c, M 1 1 - c, M 2 2 - c, c], ?_⟩
  case' «1» => refine ⟨![a - b, 0, c - b], ![M 0 0 - b, M 1 1 - b, M 2 2 - b, b], ?_⟩
  case' «2» => refine ⟨![b - a, c - a, 0], ![M 0 0 - a, M 1 1 - a, M 2 2 - a, a], ?_⟩
  case' «3» => refine ⟨u, ![M 0 0 - 2 * u 0, M 1 1 - 2 * u 1, M 2 2 - 2 * u 2, 0], ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameDir, frame3, Fin.sum_univ_four, u, a, b, c, e10, e20, e21] <;> ring

private def frameBase : Grid := fun k => Matrix.of fun i j => frame3 k i * frame3 k j

private def frameSecant (u : Fin 4 → Fin 3 → ℂ) (d : Fin 4 → Fin 4 → ℂ) (t : ℂ) : Grid :=
  fun k => Matrix.of fun i j =>
    u k i * frame3 k j + frame3 k i * u k j + t * u k i * u k j +
    ∑ r, (frame3 r i + t * u r i) * (frame3 r j + t * u r j) * d k r

private theorem frameSecant_eq (u : Fin 4 → Fin 3 → ℂ) (d : Fin 4 → Fin 4 → ℂ) (t : ℂ) :
    frameBase + t • frameSecant u d t =
      squares (fun r i => frame3 r i + t * u r i)
        (fun k r => (if k = r then 1 else 0) + t * d k r) := by
  funext k
  ext i j
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    frameBase, frameSecant, squares, Matrix.of_apply]
  conv_rhs =>
    simp only [mul_add _ (ite _ _ _), mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_add t, Finset.mul_sum]
  rw [show (∑ r, t * ((frame3 r i + t * u r i) * (frame3 r j + t * u r j) * d k r)) =
      ∑ r, (frame3 r i + t * u r i) * (frame3 r j + t * u r j) * (t * d k r) from
    Finset.sum_congr rfl fun r _ => by ring]
  ring

private theorem expandGrid_add_smul (A B : Rect) (Z W : Grid) (t : ℂ) :
    expandGrid A B (Z + t • W) = expandGrid A B Z + t • expandGrid A B W := by
  funext x
  simp only [expandGrid, Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply]

private theorem symmetricGrid_mem (A B : Rect) (Z : Grid) (hZ : symmetricGrid Z) :
    expandGrid A B Z ∈ salmonVariety := by
  let S : Set Table := expandGrid A B '' {W | symmetricGrid W}
  have he : expandGrid A B Z = expandGrid A B frameBase + expandGrid A B (Z - frameBase) := by
    simpa using expandGrid_add_smul A B frameBase (Z - frameBase) 1
  rw [he]
  refine mem_of_directions _ S ?_ ⟨Z - frameBase, ?_, rfl⟩
  · rintro _ ⟨W, hW, rfl⟩
    choose u d hd using fun k => frameDir_surjective k (W k) (hW k)
    refine ⟨fun t => expandGrid A B (frameSecant u d t), ?_, ?_, fun t _ => ⟨?_, ?_⟩⟩
    · refine continuous_pi fun x => ?_
      simp only [expandGrid, frameSecant, Matrix.mul_apply, Matrix.of_apply]
      fun_prop
    · apply congrArg (expandGrid A B)
      funext k
      rw [← hd k]
      ext i j
      simp [frameSecant, frameDir]
    · refine ⟨frameSecant u d t, ?_, rfl⟩
      intro k i j
      simp only [frameSecant, Matrix.of_apply]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun r _ => by ring
    · rw [← expandGrid_add_smul, frameSecant_eq]
      exact squares_rank _ _ _ _
  · intro k i j
    simp only [Pi.sub_apply, Matrix.sub_apply, frameBase, Matrix.of_apply, hZ k i j,
      mul_comm (frame3 k i)]

private def rightSym (Z : Grid) (U : Sq3) : Prop := ∀ k, (Z k * U)ᵀ = Z k * U

private def gridGood (Z : Grid) : Prop := ∀ A B, expandGrid A B Z ∈ salmonVariety

private theorem gridGood_curve (F : ℂ → Grid) (hc : Continuous F)
    (h : ∀ t, t ≠ 0 → gridGood (F t)) : gridGood (F 0) := by
  intro A B f hf
  have he : Continuous fun t => expandGrid A B (F t) := by
    refine continuous_pi fun x => ?_
    exact ((continuous_const.matrix_mul ((continuous_apply x.2.2).comp hc)).matrix_mul
      continuous_const).matrix_elem _ _
  have hz := Continuous.ext_on ((Set.countable_singleton (0 : ℂ)).dense_compl ℂ)
    ((MvPolynomial.continuous_eval f).comp he) (continuous_const (y := (0 : ℂ)))
    (fun t ht => h t ht A B f hf)
  exact congrFun hz 0

private theorem gridGood_of_mul (Z : Grid) (L R : Sq3) (hl : IsUnit L.det) (hr : IsUnit R.det)
    (h : gridGood (fun k => L * Z k * R)) : gridGood Z := by
  intro A B
  have he : expandGrid A B Z = expandGrid (A * L⁻¹) (B * R⁻¹ᵀ) (fun k => L * Z k * R) := by
    funext x
    simp only [expandGrid, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hr, Matrix.nonsing_inv_mul_cancel_left _ _ hl]
  rw [he]
  exact h _ _

private theorem gridGood_unit (Z : Grid) (U : Sq3) (hs : rightSym Z U) (hu : IsUnit U.det) :
    gridGood Z := by
  apply gridGood_of_mul Z 1 U (by simp) hu
  simp only [Matrix.one_mul]
  intro A B
  exact symmetricGrid_mem A B _ fun k i j => congrArg (fun M : Sq3 => M j i) (hs k)

private theorem normalFormFin {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) {n m : ℕ}
    (hr : U.rank = n) (hm : k - n = m)
    (e : Fin k ≃ Fin n ⊕ Fin m) :
    ∃ L R : Matrix (Fin k) (Fin k) ℂ, IsUnit L.det ∧ IsUnit R.det ∧
      L * U * R = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
  have h := Matrix.exists_rank_normal_form U
  rw [hr, Fintype.card_fin, hm] at h
  obtain ⟨L, R, f, hl, hr', h⟩ := h
  let σ := e.trans f.symm
  refine ⟨L.submatrix σ id, R.submatrix id σ,
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_submatrix_equiv σ (Equiv.refl _)).mpr hl),
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_submatrix_equiv (Equiv.refl _) σ).mpr hr'),
    ?_⟩
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M.submatrix σ σ) h
  simp only [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.submatrix_submatrix, show (⇑f ∘ ⇑σ) = ⇑e by ext i; simp [σ]] at he
  exact he

private noncomputable def inFrame (L R : Sq3) (Z : Grid) : Grid := fun k => Rᵀ * Z k * L⁻¹

private theorem inFrame_sym (Z : Grid) (U L R : Sq3) (hl : IsUnit L.det) (hs : rightSym Z U) :
    rightSym (inFrame L R Z) (L * U * R) := by
  intro k
  have he : inFrame L R Z k * (L * U * R) = Rᵀ * (Z k * U) * R := by
    simp only [inFrame, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hl]
  rw [he, transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc Rᵀ]

private theorem gridGood_of_inFrame (Z : Grid) (L R : Sq3) (hl : IsUnit L.det)
    (hr : IsUnit R.det) (h : gridGood (inFrame L R Z)) : gridGood Z := by
  exact gridGood_of_mul Z Rᵀ L⁻¹ (by rwa [det_transpose])
    (by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact hl.inv) h

private theorem gridGood_rankTwo (Z : Grid) (U : Sq3) (hs : rightSym Z U) (hr : U.rank = 2) :
    gridGood Z := by
  obtain ⟨L, R, hl, hr', he⟩ := normalFormFin U hr (m := 1) rfl (@finSumFinEquiv 2 1).symm
  have hw := inFrame_sym Z U L R hl hs
  have hd : L * U * R = diagonal ![1, 1, 0] := by
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hd] at hw
  apply gridGood_of_inFrame Z L R hl hr'
  set W := inFrame L R Z
  have e : ∀ k i j, W k i j * ![1, 1, (0 : ℂ)] j = W k j i * ![1, 1, (0 : ℂ)] i := by
    intro k i j
    simpa only [transpose_apply, mul_diagonal] using congrArg (fun M : Sq3 => M j i) (hw k)
  let F : ℂ → Grid := fun t k => Matrix.of fun i j =>
    if i = 2 ∧ j ≠ 2 then t * W k j i else W k i j
  have e0 : F 0 = W := by
    funext k
    ext i j
    simp only [F, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨rfl, hj⟩ := h
      fin_cases j <;> simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ne_eq, not_true_eq_false, zero_mul]
      · simpa using (e k 0 2)
      · simpa using (e k 1 2)
    · rfl
  rw [← e0]
  refine gridGood_curve F ?_ fun t ht => gridGood_unit _ (diagonal ![1, 1, t]) ?_ ?_
  · refine continuous_pi fun k => continuous_matrix fun i j => ?_
    simp only [F, Matrix.of_apply]
    split <;> fun_prop
  · intro k
    ext i j
    have e01 : W k 0 1 = W k 1 0 := by simpa using e k 0 1
    fin_cases i <;> fin_cases j <;> simp [mul_diagonal, F, e01, mul_comm]
  · rw [det_diagonal, Fin.prod_univ_three]
    simpa using isUnit_iff_ne_zero.mpr ht

private theorem gridGood_of_two_le (Z : Grid) (U : Sq3) (hs : rightSym Z U) (hr : 2 ≤ U.rank) :
    gridGood Z := by
  rcases hr.eq_or_lt with h | h
  · exact gridGood_rankTwo Z U hs h.symm
  apply gridGood_unit Z U hs
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact le_antisymm U.rank_le_width h

private def lowerBlock (Z : Grid) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k => ![Z k 1 1, Z k 1 2, Z k 2 1, Z k 2 2]

private def liftBlock (x : Fin 4 → ℂ) (t : ℂ) : Sq3 :=
  !![1, 0, 0; 0, -(t * x 2), t * x 0; 0, -(t * x 3), t * x 1]

private theorem liftBlock_rank {x : Fin 4 → ℂ} (hx : x ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    2 ≤ (liftBlock x t).rank := by
  by_contra! h
  have hz : ∀ i j : Fin 3, ((liftBlock x t).submatrix ![0, i] ![0, j]).det = 0 := by
    intro i j
    by_contra he
    have hr := Matrix.rank_submatrix_le (liftBlock x t) ![0, i] ![0, j]
    rw [Matrix.rank_of_det_ne_zero he, Fintype.card_fin] at hr
    omega
  apply hx
  funext k
  have h11 := hz 1 1
  have h12 := hz 1 2
  have h21 := hz 2 1
  have h22 := hz 2 2
  simp only [Matrix.det_fin_two, submatrix_apply] at h11 h12 h21 h22
  simp [liftBlock, ht] at h11 h12 h21 h22
  fin_cases k <;> simp [h11, h12, h21, h22]

private def liftGrid (Z : Grid) (x : Fin 4 → ℂ) (t : ℂ) : Grid := fun k =>
  Matrix.of fun i j => if j = 0 then (Z k * liftBlock x t) 0 i else Z k i j

private theorem liftGrid_sym (Z : Grid) (x : Fin 4 → ℂ) (hx : lowerBlock Z *ᵥ x = 0) (t : ℂ) :
    rightSym (liftGrid Z x t) (liftBlock x t) := by
  intro k
  have e := congrFun hx k
  simp only [mulVec, dotProduct, lowerBlock, Fin.isValue, of_apply, Fin.sum_univ_four,
    cons_val_zero, cons_val_one, cons_val, Pi.zero_apply] at e
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [liftGrid, Fin.isValue, liftBlock, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, Fin.zero_eta,
      transpose_apply, mul_one, mul_zero, add_zero, ite_mul, ↓reduceIte, one_ne_zero,
      Fin.reduceEq, Fin.mk_one, mul_neg, zero_add, Fin.reduceFinMk]
  all_goals first | linear_combination t * e | linear_combination -t * e

private theorem gridGood_lowerBlock (Z : Grid) (hs : rightSym Z (diagonal ![1, 0, 0]))
    (hd : (lowerBlock Z).det = 0) : gridGood Z := by
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h0 : liftGrid Z x 0 = Z := by
    funext k
    ext i j
    obtain rfl | hj := eq_or_ne j 0
    · have e := congrArg (fun M : Sq3 => M 0 i) (hs k)
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, transpose_apply, Matrix.mul_apply,
        Fin.sum_univ_three, diagonal_apply_eq, cons_val_zero, mul_one, ne_eq, one_ne_zero,
        not_false_eq_true, diagonal_apply_ne, mul_zero, add_zero, Fin.reduceEq, liftGrid,
        liftBlock, zero_mul, neg_zero, of_apply, cons_val', cons_val_fin_one, cons_val_one,
        cons_val, ↓reduceIte, Fin.mk_one, zero_ne_one, Fin.reduceFinMk] at e ⊢ <;> exact e.symm
    · simp [liftGrid, hj]
  rw [← h0]
  refine gridGood_curve _ ?_ fun t ht =>
    gridGood_of_two_le _ _ (liftGrid_sym Z x he t) (liftBlock_rank hx ht)
  refine continuous_pi fun k => continuous_matrix fun i j => ?_
  simp only [liftGrid, Matrix.of_apply]
  split
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, liftBlock]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, mul_one, cons_val_one, mul_zero, add_zero, cons_val, Fin.mk_one, mul_neg,
      zero_add, Fin.reduceFinMk] <;> fun_prop
  · exact continuous_const

private theorem gridGood_rankOne_or_fullBlock (Z : Grid) (U : Sq3) (hs : rightSym Z U)
    (hu : U ≠ 0) : gridGood Z ∨ ∃ L R : Sq3, IsUnit L.det ∧ IsUnit R.det ∧
      rightSym (inFrame L R Z) (diagonal ![1, 0, 0]) ∧
      (lowerBlock (inFrame L R Z)).det ≠ 0 := by
  by_cases h : 2 ≤ U.rank
  · exact Or.inl (gridGood_of_two_le Z U hs h)
  have h0 : U.rank ≠ 0 := fun h0 => hu ((finrank_range_eq_zero_iff U).mp h0)
  have hr : U.rank = 1 := by omega
  obtain ⟨L, R, hl, hr', he⟩ := normalFormFin U hr (m := 2) rfl (@finSumFinEquiv 1 2).symm
  have hw := inFrame_sym Z U L R hl hs
  have hd : L * U * R = diagonal ![1, 0, 0] := by
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hd] at hw
  by_cases he' : (lowerBlock (inFrame L R Z)).det = 0
  · exact Or.inl (gridGood_of_inFrame Z L R hl hr' (gridGood_lowerBlock _ hw he'))
  · exact Or.inr ⟨L, R, hl, hr', hw, he'⟩

private abbrev Small := Fin 3 × Fin 3
private abbrev Large := Fin 3 × Fin 4
private abbrev Cut3 := Matrix (Fin 3) (Fin 4) ℂ

-- Compressing a Koszul matrix on either side by a constant matrix also gives
-- degree-nine equations. A right compression always has a non-trivial kernel.
private theorem koszul_compressed_det {T : Table} (hT : T ∈ lowDegZero) (L : Cut3)
    (P : Matrix Small Large ℂ) (Q : Matrix Large Small ℂ) :
    (P * koszulMat L T * Q).det = 0 := by
  let D := P.map (C (σ := Fin 4 × Fin 4 × Fin 4)) * koszulPoly L * Q.map C
  have hmap : ∀ S : Table, (eval S).mapMatrix D = P * koszulMat L S * Q := by
    intro S
    ext i j
    simp [D, Matrix.mul_apply, koszulPoly, koszulMat]
  have hm : D.det ∈ vanishingIdeal ℂ rankAtMostFour := by
    rw [mem_vanishingIdeal_iff]
    intro S hS
    change eval S D.det = 0
    rw [RingHom.map_det, hmap]
    by_contra h
    have hr := (Matrix.rank_mul_le_left (P * koszulMat L S) Q).trans
      ((Matrix.rank_mul_le_right P _).trans (rank_koszulMat_le L hS))
    rw [Matrix.rank_of_det_ne_zero h] at hr
    norm_num [Small] at hr
  have hd : D.det.totalDegree ≤ 9 := by
    refine (totalDegree_det_le D 1 fun i j => ?_).trans (by simp [Small])
    simp only [D, Matrix.mul_apply, Matrix.map_apply, koszulPoly, Matrix.of_apply]
    refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    refine totalDegree_finsetSum_le fun b _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  have h := hT _ hm hd
  rw [RingHom.map_det, hmap] at h
  exact h

private theorem koszul_compressed_ker {T : Table} (hT : T ∈ lowDegZero) (L : Cut3)
    (Q : Matrix Large Small ℂ) : ∃ x, x ≠ 0 ∧ (koszulMat L T * Q) *ᵥ x = 0 := by
  let K := koszulMat L T * Q
  by_contra! h
  have hinj : Function.Injective K.mulVec := by
    intro x y he
    by_contra hne
    exact h (x - y) (sub_ne_zero.mpr hne) (by change K *ᵥ _ = _; rw [mulVec_sub, he, sub_self])
  obtain ⟨P, hP⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    ((Matrix.mulVec_injective_iff.mp hinj).vecMul_surjective)
  have hz := koszul_compressed_det hT L P Q
  rw [Matrix.mul_assoc, show P * (koszulMat L T * Q) = 1 from hP, Matrix.det_one] at hz
  exact one_ne_zero hz

private def restrictGrid (A B : Cut3) (T : Table) : Grid :=
  fun k => A * (Matrix.of fun i j => T (i, j, k)) * Bᵀ

private def expandCut (B : Cut3) : Matrix Large Small ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then B q.2 p.2 else 0

private theorem expandCut_apply (A B : Cut3) (T : Table) (x : Small → ℂ)
    (a : Fin 3) (k : Fin 4) :
    ((koszulMat A (T ∘ e13) * expandCut B) *ᵥ x) (a, k) =
      ∑ b, ∑ c, lc a b c * (restrictGrid A B T k * (Matrix.of fun i j => x (j, i))) c b := by
  have hmul (b : Fin 3) (j : Fin 3) :
      (koszulMat A (T ∘ e13) * expandCut B) (a, k) (b, j) =
        ∑ i, koszulMat A (T ∘ e13) (a, k) (b, i) * B j i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type_right, expandCut]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hmul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [koszulMat, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply, e13,
    Equiv.coe_fn_mk, restrictGrid, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => by ring

private theorem sym_of_lc (M : Sq3) (h : ∀ a, ∑ b, ∑ c, lc a b c * M c b = 0) : Mᵀ = M := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [lc, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Fin.sum_univ_three, cons_val_one, cons_val, zero_mul, add_zero, one_mul,
    zero_add, neg_mul] at h0 h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
      linear_combination -h1 | linear_combination h2 | linear_combination -h2

private theorem restrictGrid_sym {T : Table} (hT : T ∈ lowDegZero) (A B : Cut3) :
    ∃ U, U ≠ 0 ∧ rightSym (restrictGrid A B T) U := by
  obtain ⟨x, hx, he⟩ := koszul_compressed_ker
    (lowDegZero_comp e13 (fun _ => comp_e13_mem) hT) A (expandCut B)
  refine ⟨Matrix.of fun i j => x (j, i), ?_, fun k => sym_of_lc _ fun a => ?_⟩
  · intro h
    apply hx
    funext p
    exact congrArg (fun M : Sq3 => M p.2 p.1) h
  · rw [← expandCut_apply, he]
    rfl

private theorem rect_section (A : Rect) : ∃ D : Cut3, A * D * A = A := by
  let f := A.toLin'
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨j, hj⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  refine ⟨LinearMap.toMatrix' (g.comp j), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  have e : j (f v) = f.rangeRestrict v := LinearMap.congr_fun hj (f.rangeRestrict v)
  change f (g (j (f v))) = f v
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))

private theorem recoverGrid {T : Table} (h1 : threeTermRep (T ∘ e13))
    (h2 : threeTermRep (T ∘ e23)) :
    ∃ (A B : Rect) (D E : Cut3), T = expandGrid A B (restrictGrid D E T) := by
  obtain ⟨X, φ, hx⟩ := h1
  obtain ⟨Y, ψ, hy⟩ := h2
  let A : Rect := (Matrix.of φ)ᵀ
  let B : Rect := (Matrix.of ψ)ᵀ
  obtain ⟨D, hd⟩ := rect_section A
  obtain ⟨E, he⟩ := rect_section B
  let M : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun k => Matrix.of fun i j => T (i, j, k)
  have hA : ∀ k, A * D * M k = M k := by
    intro k
    have h : M k = A * (Matrix.of fun r j => X r k j) := by
      ext i j
      change T (i, j, k) = _
      rw [show T (i, j, k) = _ from hx k j i]
      simp [A, Matrix.mul_apply, mul_comm]
    rw [h, ← Matrix.mul_assoc, hd]
  have hB : ∀ k, M k * (B * E)ᵀ = M k := by
    intro k
    have h : M k = (Matrix.of fun i r => Y r i k) * Bᵀ := by
      ext i j
      change T (i, j, k) = _
      rw [show T (i, j, k) = _ from hy i k j]
      simp [B, Matrix.mul_apply]
    rw [h, Matrix.mul_assoc, ← Matrix.transpose_mul, he]
  refine ⟨A, B, D, E, ?_⟩
  funext ⟨i, j, k⟩
  change M k i j = (A * (D * M k * Eᵀ) * Bᵀ) i j
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← transpose_mul, hB]

private theorem restrictGrid_inFrame (T : Table) (D E : Cut3) (L R : Sq3) :
    inFrame L R (restrictGrid D E T) = restrictGrid (Rᵀ * D) (L⁻¹ᵀ * E) T := by
  funext k
  simp only [inFrame, restrictGrid, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-! ### The trace equations of degree six -/

private abbrev V3 := Fin 3 → ℂ
private abbrev V4 := Fin 4 → ℂ

private def bracket (M : Sq3) (b a : V3) : ℂ := b ⬝ᵥ (adjugate M *ᵥ a)

private theorem bracket_add_left (M : Sq3) (a b v : V3) :
    bracket (M + vecMulVec a v) b a = bracket M b a := by
  simp [bracket, Matrix.mulVec, dotProduct, adjugate_fin_three, Fin.sum_univ_three, vecMulVec]
  ring

private theorem bracket_add_right (M : Sq3) (a b u : V3) :
    bracket (M + vecMulVec u b) b a = bracket M b a := by
  simp [bracket, Matrix.mulVec, dotProduct, adjugate_fin_three, Fin.sum_univ_three, vecMulVec]
  ring

private theorem bracket_pair (a b u v p q : V3) (x y : ℂ) :
    bracket (x • vecMulVec u v + y • vecMulVec p q) b a =
      x * y * bracket (vecMulVec u v + vecMulVec p q) b a := by
  simp [bracket, Matrix.mulVec, dotProduct, adjugate_fin_three, Fin.sum_univ_three, vecMulVec]
  ring

private def mix (A : Cut3) (B : Rect) (x : V4) : Sq3 := A * diagonal x * B

private theorem mix_eq (A : Cut3) (B : Rect) (x : V4) :
    mix A B x = ∑ i, x i • vecMulVec (A.col i) (B.row i) := by
  ext i j
  rw [mix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.col_apply, Matrix.row_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem mix_bracket (A : Cut3) (B : Rect) (x : V4) (i j p q : Fin 4)
    (hs : ∀ f : Fin 4 → Sq3, ∑ r, f r = f p + f q + f i + f j) :
    (B * adjugate (mix A B x) * A) i j =
      x p * x q * bracket (vecMulVec (A.col p) (B.row p) + vecMulVec (A.col q) (B.row q))
        (B.row i) (A.col j) := by
  have he : ∀ M : Sq3, (B * adjugate M * A) i j = bracket M (B.row i) (A.col j) := by
    intro M
    rw [Matrix.mul_assoc]
    rfl
  have hj : x j • vecMulVec (A.col j) (B.row j) = vecMulVec (A.col j) (x j • B.row j) := by
    rw [Matrix.vecMulVec_smul]
  have hi : x i • vecMulVec (A.col i) (B.row i) = vecMulVec (x i • A.col i) (B.row i) := by
    rw [Matrix.smul_vecMulVec]
  conv_lhs => rw [he, mix_eq, hs]; arg 1; arg 2; rw [hj]
  rw [bracket_add_left]
  conv_lhs => arg 1; arg 2; rw [hi]
  rw [bracket_add_right, bracket_pair]

private theorem mix_exchange (A : Cut3) (B : Rect) (x z : V4) (i j : Fin 4) :
    (B * adjugate (mix A B x) * A) i j * (B * adjugate (mix A B z) * A) j i =
      (B * adjugate (mix A B z) * A) i j * (B * adjugate (mix A B x) * A) j i := by
  by_cases hij : i = j
  · subst j
    exact mul_comm _ _
  obtain ⟨p, q, h⟩ : ∃ p q, ∀ f : Fin 4 → Sq3, ∑ r, f r = f p + f q + f i + f j := by
    let s := (Finset.univ.erase j).erase i
    have hc : s.card = 2 := by
      simp [s, Finset.card_erase_of_mem, hij]
    obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
    refine ⟨p, q, fun f => ?_⟩
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ j),
      ← Finset.sum_erase_add _ f (show i ∈ Finset.univ.erase j by simp [hij]),
      show (Finset.univ.erase j).erase i = {p, q} from he,
      Finset.sum_pair hpq]
  have h' : ∀ f : Fin 4 → Sq3, ∑ r, f r = f p + f q + f j + f i := by
    intro f
    rw [h f, add_right_comm]
  rw [mix_bracket _ _ _ i j p q h, mix_bracket _ _ _ j i p q h',
    mix_bracket _ _ _ i j p q h, mix_bracket _ _ _ j i p q h']
  ring

private def traceFour {R : Type} [CommRing R] (X Y Z W : Matrix (Fin 3) (Fin 3) R) : R :=
  (adjugate X * Y * adjugate Z * W).trace

private theorem trace_mix (A : Cut3) (B : Rect) (x y z w : V4) :
    traceFour (mix A B x) (mix A B y) (mix A B z) (mix A B w) =
      ∑ i, ∑ j, (B * adjugate (mix A B x) * A) i j * y j *
        (B * adjugate (mix A B z) * A) j i * w i := by
  let X := adjugate (mix A B x)
  let Z := adjugate (mix A B z)
  have he : X * mix A B y * Z * mix A B w = (X * A * diagonal y * B * Z * A * diagonal w) * B := by
    simp only [mix, Matrix.mul_assoc]
  change (X * mix A B y * Z * mix A B w).trace = _
  rw [he, Matrix.trace_mul_comm]
  have he' : B * (X * A * diagonal y * B * Z * A * diagonal w) =
      B * X * A * diagonal y * (B * Z * A * diagonal w) := by simp only [Matrix.mul_assoc]
  rw [he', Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.mul_diagonal, X, Z, mul_assoc]

private theorem trace_mix_swap (A : Cut3) (B : Rect) (x y z w : V4) :
    traceFour (mix A B x) (mix A B y) (mix A B z) (mix A B w) =
      traceFour (mix A B z) (mix A B y) (mix A B x) (mix A B w) := by
  rw [trace_mix, trace_mix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination y j * w i * mix_exchange A B x z i j

private abbrev TablePoly := MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ
private abbrev Poly3 := Matrix (Fin 3) (Fin 3) TablePoly

private noncomputable def projectedPoly (D E : Cut3) (α : V4) : Poly3 :=
  D.map C * Xpoly α * Eᵀ.map C

private def projected (D E : Cut3) (T : Table) (α : V4) : Sq3 := D * slice3 T α * Eᵀ

private theorem projectedPoly_eval (D E : Cut3) (α : V4) (T : Table) :
    (eval T).mapMatrix (projectedPoly D E α) = projected D E T α := by
  ext i j
  simp [projectedPoly, projected, Xpoly, slice3, Matrix.mul_apply]

private theorem projectedPoly_deg (D E : Cut3) (α : V4) (i j : Fin 3) :
    (projectedPoly D E α i j).totalDegree ≤ 1 := by
  simp only [projectedPoly, Matrix.mul_apply, Matrix.map_apply]
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact Xpoly_totalDegree _ _ _

private theorem projectedAdj_deg (D E : Cut3) (α : V4) (i j : Fin 3) :
    (adjugate (projectedPoly D E α) i j).totalDegree ≤ 2 := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_pow _ _)
    (totalDegree_det_le _ 1 (fun i j => projectedPoly_deg _ _ _ _ _))).trans ?_)
  simp [totalDegree_neg]

private theorem mul3_deg {M N : Poly3} {m n : ℕ}
    (hM : ∀ i j, (M i j).totalDegree ≤ m) (hN : ∀ i j, (N i j).totalDegree ≤ n) (i j : Fin 3) :
    ((M * N) i j).totalDegree ≤ m + n := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun l _ =>
    (totalDegree_mul _ _).trans (add_le_add (hM _ _) (hN _ _))

private theorem tracePoly_deg (D E : Cut3) (α β γ δ : V4) :
    (traceFour (projectedPoly D E α) (projectedPoly D E β) (projectedPoly D E γ)
      (projectedPoly D E δ)).totalDegree ≤ 6 := by
  rw [traceFour, Matrix.trace]
  exact totalDegree_finsetSum_le fun i _ => mul3_deg (mul3_deg (mul3_deg
    (projectedAdj_deg D E α) (projectedPoly_deg D E β)) (projectedAdj_deg D E γ))
      (projectedPoly_deg D E δ) i i

private theorem tracePoly_eval (D E : Cut3) (α β γ δ : V4) (T : Table) :
    eval T (traceFour (projectedPoly D E α) (projectedPoly D E β) (projectedPoly D E γ)
      (projectedPoly D E δ)) = traceFour (projected D E T α) (projected D E T β)
        (projected D E T γ) (projected D E T δ) := by
  have he : ∀ M : Poly3, eval T M.trace = ((eval T).mapMatrix M).trace := by
    intro M
    simp [Matrix.trace]
  simp only [traceFour, he, map_mul, RingHom.map_adjugate, projectedPoly_eval]

private theorem projected_swap {T : Table} (hT : T ∈ lowDegZero) (D E : Cut3) (α β γ δ : V4) :
    traceFour (projected D E T α) (projected D E T β) (projected D E T γ) (projected D E T δ) =
      traceFour (projected D E T γ) (projected D E T β) (projected D E T α)
        (projected D E T δ) := by
  let f := fun x z => traceFour (projectedPoly D E x) (projectedPoly D E β)
    (projectedPoly D E z) (projectedPoly D E δ)
  have hm : f α γ - f γ α ∈ vanishingIdeal ℂ rankAtMostFour := by
    rw [mem_vanishingIdeal_iff]
    rintro S ⟨a, b, c, hs⟩
    change eval S (f α γ - f γ α) = 0
    have he : ∀ x, projected D E S x =
        mix (D * (Matrix.of a)ᵀ) (Matrix.of b * Eᵀ) (fun r => ∑ k, x k * c r k) := by
      intro x
      rw [projected, slice3_eq_of_mem hs, mix]
      simp only [Matrix.mul_assoc]
    simp only [map_sub, f, tracePoly_eval, he, sub_eq_zero]
    exact trace_mix_swap _ _ _ _ _ _
  have hd : (f α γ - f γ α).totalDegree ≤ 6 :=
    (totalDegree_sub _ _).trans (max_le (tracePoly_deg _ _ _ _ _ _) (tracePoly_deg _ _ _ _ _ _))
  have h := hT _ hm (hd.trans (by decide))
  simpa only [map_sub, f, tracePoly_eval, sub_eq_zero] using h

private theorem firstColumn (Z : Grid) (hs : rightSym Z (diagonal ![1, 0, 0])) (k : Fin 4) :
    Z k 1 0 = 0 ∧ Z k 2 0 = 0 := by
  constructor
  · simpa [mul_diagonal] using congrArg (fun M : Sq3 => M 0 1) (hs k)
  · simpa [mul_diagonal] using congrArg (fun M : Sq3 => M 0 2) (hs k)

private theorem traceFour_block (Z : Grid) (h : ∀ k, Z k 1 0 = 0 ∧ Z k 2 0 = 0) :
    traceFour (Z 0) (Z 1) (Z 2) (Z 3) - traceFour (Z 2) (Z 1) (Z 0) (Z 3) =
      Z 0 0 0 * Z 2 0 0 * (lowerBlock Z).det := by
  have h1 : ∀ k, Z k 1 0 = 0 := fun k => (h k).1
  have h2 : ∀ k, Z k 2 0 = 0 := fun k => (h k).2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [traceFour, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp [adjugate_fin_three,
    lowerBlock, det_fin_three, Fin.succAbove, Fin.lt_def, h1, h2]
  ring

private def gridSum (Z : Grid) (x : V4) : Sq3 := ∑ k, x k • Z k

private theorem projected_eq_gridSum (D E : Cut3) (T : Table) (x : V4) :
    projected D E T x = gridSum (restrictGrid D E T) x := by
  have he : (∑ k, x k • (Matrix.of fun i j => T (i, j, k))) = slice3 T x := by
    ext i j
    simp [slice3, Matrix.sum_apply]
  simp only [projected, ← he, gridSum, restrictGrid, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem trace_block_zero {T : Table} (hT : T ∈ lowDegZero) (D E : Cut3) (Z : Grid)
    (he : Z = restrictGrid D E T) (hs : rightSym Z (diagonal ![1, 0, 0]))
    (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (gridSum Z (P 0)) 0 0 * (gridSum Z (P 2)) 0 0 * (P * lowerBlock Z).det = 0 := by
  let W := fun k => gridSum Z (P k)
  have hz : ∀ k, W k 1 0 = 0 ∧ W k 2 0 = 0 := by
    have h1 : ∀ k, Z k 1 0 = 0 := fun k => (firstColumn Z hs k).1
    have h2 : ∀ k, Z k 2 0 = 0 := fun k => (firstColumn Z hs k).2
    intro k
    simp [W, gridSum, Matrix.sum_apply, h1, h2]
  have hB : P * lowerBlock Z = lowerBlock W := by
    ext i j
    fin_cases j <;> simp [lowerBlock, W, gridSum, Matrix.mul_apply, Matrix.sum_apply]
  rw [hB]
  change W 0 0 0 * W 2 0 0 * (lowerBlock W).det = 0
  rw [← traceFour_block W hz, sub_eq_zero]
  simpa only [W, he, projected_eq_gridSum] using projected_swap hT D E (P 0) (P 1) (P 2) (P 3)

private theorem trace_block_col_zero {T : Table} (hT : T ∈ lowDegZero) (D E : Cut3) (Z : Grid)
    (he : Z = restrictGrid D E T) (hs : rightSym Z (diagonal ![1, 0, 0]))
    (hd : (lowerBlock Z).det ≠ 0) (i : Fin 4) : Z i 0 0 = 0 := by
  let σ := Equiv.swap 0 i
  let P := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix σ id
  have hp : P.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.isUnit_submatrix_equiv σ (Equiv.refl _)).mpr isUnit_one
  have helper : ∀ Q : Matrix (Fin 4) (Fin 4) ℂ, Q.det ≠ 0 →
      (gridSum Z (Q 0)) 0 0 * (gridSum Z (Q 2)) 0 0 = 0 := fun Q hq =>
    (mul_eq_zero.mp (trace_block_zero hT D E Z he hs Q)).resolve_right
      (by rw [Matrix.det_mul]; exact mul_ne_zero hq hd)
  have e1 := helper P hp
  have e2 := helper (P.updateRow 2 (P 2 + P 0))
    (by rw [det_updateRow_add_self _ (by decide)]; exact hp)
  have e0 : gridSum Z (P 0) = Z i := by
    simp [gridSum, P, σ, Matrix.one_apply, ite_smul]
  have es : gridSum Z (P 2 + P 0) = gridSum Z (P 2) + gridSum Z (P 0) := by
    simp [gridSum, add_smul, Finset.sum_add_distrib]
  rw [updateRow_ne (by decide : (0 : Fin 4) ≠ 2), updateRow_self, es, e0,
    Matrix.add_apply, mul_add] at e2
  rw [e0] at e1
  rw [e1, zero_add] at e2
  exact mul_self_eq_zero.mp e2

private theorem gridGood_zeroColumn (Z : Grid) (hz : ∀ k i, Z k i 0 = 0) : gridGood Z := by
  intro A B
  refine twoTermRep_any_mem_salmonVariety (Or.inr (Or.inr ?_))
  refine ⟨Matrix.of fun i j => (A * Z j) i 1, Matrix.of fun i j => (A * Z j) i 2,
    fun k => B k 1, fun k => B k 2, fun i j k => ?_⟩
  change (A * Z j * Bᵀ) i k = _
  have he : (A * Z j) i 0 = 0 := by simp [Matrix.mul_apply, hz]
  rw [Matrix.mul_apply, Fin.sum_univ_three, he, zero_mul, zero_add]
  rfl

private theorem gridGood_restrict {T : Table} (hT : T ∈ lowDegZero) (D E : Cut3) :
    gridGood (restrictGrid D E T) := by
  obtain ⟨U, hu, hs⟩ := restrictGrid_sym hT D E
  rcases gridGood_rankOne_or_fullBlock _ U hs hu with hg | ⟨L, R, hl, hr, hw, hn⟩
  · exact hg
  · apply gridGood_of_inFrame _ _ _ hl hr
    apply gridGood_zeroColumn
    intro k i
    have h0 := trace_block_col_zero hT _ _ _ (restrictGrid_inFrame T D E L R) hw hn k
    have h12 := firstColumn _ hw k
    fin_cases i
    · exact h0
    · exact h12.1
    · exact h12.2

private theorem three_by_three_by_four {T : Table} (hT : T ∈ lowDegZero)
    (h1 : threeTermRep (T ∘ e13)) (h2 : threeTermRep (T ∘ e23)) : T ∈ salmonVariety := by
  obtain ⟨A, B, D, E, he⟩ := recoverGrid h1 h2
  rw [he]
  exact gridGood_restrict hT D E A B

private theorem threeTermRep_flip {T : Table} (h : threeTermRep T) : threeTermRep (T ∘ e12) := by
  obtain ⟨A, φ, h⟩ := h
  exact ⟨fun r => (A r)ᵀ, φ, fun i j k => h j i k⟩

private theorem three_by_three_any {T : Table} (hT : T ∈ lowDegZero)
    (h : threeTermRep T) (hor : threeTermRep (T ∘ e13) ∨ threeTermRep (T ∘ e23)) :
    T ∈ salmonVariety := by
  rcases hor with h1 | h2
  · refine mem_salmonVariety_of_comp e23 (fun _ => comp_e23_mem) ?_
    apply three_by_three_by_four (lowDegZero_comp e23 (fun _ => comp_e23_mem) hT)
    · exact threeTermRep_flip h1
    · exact h
  · refine mem_salmonVariety_of_comp e13 (fun _ => comp_e13_mem) ?_
    apply three_by_three_by_four (lowDegZero_comp e13 (fun _ => comp_e13_mem) hT)
    · exact h
    · exact threeTermRep_flip h2

/-! ### Degenerations supported on a row and a column -/

private abbrev Sq4 := Matrix (Fin 4) (Fin 4) ℂ

private def tangentTable (a b d : V4) (u v c : Fin 3 → V4) : Table :=
  fun p => a p.1 * b p.2.1 * d p.2.2 + ∑ r,
    (u r p.1 * b p.2.1 + a p.1 * v r p.2.1) * c r p.2.2

private theorem tangentTable_mem (a b d : V4) (u v c : Fin 3 → V4) :
    tangentTable a b d u v c ∈ salmonVariety := by
  let F : ℂ → Table := fun t p => a p.1 * b p.2.1 * d p.2.2 + ∑ r,
    (u r p.1 * b p.2.1 + a p.1 * v r p.2.1 + t * u r p.1 * v r p.2.1) * c r p.2.2
  have he : F 0 = tangentTable a b d u v c := by funext p; simp [F, tangentTable]
  rw [← he]
  apply closure_subset_salmonVariety
  refine mem_closure_of_param F ?_ {0} (Set.countable_singleton _) ?_
  · refine continuous_pi fun p => ?_
    unfold F
    fun_prop
  intro t ht
  change t ≠ 0 at ht
  refine ⟨Fin.cons a (fun r i => a i + t * u r i),
    Fin.cons b (fun r j => b j + t * v r j),
    Fin.cons (fun k => d k - ∑ r, c r k / t) (fun r k => c r k / t), fun i j k => ?_⟩
  simp only [F, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, mul_sub,
    Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

private def tangentPlus (a b d : V4) (u v c : Fin 2 → V4) (x y z : V4) : Table :=
  fun p => a p.1 * b p.2.1 * d p.2.2 + (∑ r,
    (u r p.1 * b p.2.1 + a p.1 * v r p.2.1) * c r p.2.2) + x p.1 * y p.2.1 * z p.2.2

private theorem tangentPlus_mem (a b d : V4) (u v c : Fin 2 → V4) (x y z : V4) :
    tangentPlus a b d u v c x y z ∈ salmonVariety := by
  let F : ℂ → Table := fun t p => a p.1 * b p.2.1 * d p.2.2 + (∑ r,
    (u r p.1 * b p.2.1 + a p.1 * v r p.2.1 + t * u r p.1 * v r p.2.1) * c r p.2.2) +
      x p.1 * y p.2.1 * z p.2.2
  have he : F 0 = tangentPlus a b d u v c x y z := by funext p; simp [F, tangentPlus]
  rw [← he]
  apply closure_subset_salmonVariety
  refine mem_closure_of_param F ?_ {0} (Set.countable_singleton _) ?_
  · refine continuous_pi fun p => ?_
    unfold F
    fun_prop
  intro t ht
  change t ≠ 0 at ht
  refine ⟨Fin.cons x (Fin.cons a (fun r i => a i + t * u r i)),
    Fin.cons y (Fin.cons b (fun r j => b j + t * v r j)),
    Fin.cons z (Fin.cons (fun k => d k - ∑ r, c r k / t) (fun r k => c r k / t)),
    fun i j k => ?_⟩
  rw [Fin.sum_univ_succ, add_comm _ (∑ _ : Fin 3, _)]
  simp only [F, Fin.sum_univ_succ (n := 2), Fin.cons_zero, Fin.cons_succ, mul_sub,
    Finset.mul_sum]
  simp only [Fin.sum_univ_two]
  field_simp
  ring

private def rowColumn (T : Table) : Prop :=
  ∃ a b : V4, ∀ α, ∃ u v : V4, slice3 T α = vecMulVec u b + vecMulVec a v

private theorem three_slices {T : Table} (h : threeTermRep T) :
    ∃ c x : Fin 3 → V4, ∀ i j k, T (i, j, k) = ∑ r, slice3 T (x r) i j * c r k := by
  obtain ⟨M, c, hM⟩ := h
  obtain ⟨D, hD⟩ := rect_section (Matrix.of c)ᵀ
  refine ⟨c, D, fun i j k => ?_⟩
  let A : Rect := (Matrix.of c)ᵀ
  let v := fun r => M r i j
  have he : ∀ l, (A *ᵥ v) l = T (i, j, l) := by
    intro l
    simp [Matrix.mulVec, dotProduct, A, v, hM, mul_comm]
  have h' : A *ᵥ D *ᵥ A *ᵥ v = A *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * D * A = A from hD]
  rw [← he k, ← h']
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]
  simp only [Matrix.mulVec, dotProduct] at he
  simp only [A, transpose_apply, Matrix.of_apply, slice3, Matrix.mulVec, dotProduct]
  simp only [A, transpose_apply, Matrix.of_apply] at he
  simp only [he]

private theorem rowColumn_mem {T : Table} (ht : threeTermRep T) (hc : rowColumn T) :
    T ∈ salmonVariety := by
  obtain ⟨a, b, h⟩ := hc
  obtain ⟨c, x, hx⟩ := three_slices ht
  choose u v he using fun r => h (x r)
  have ht : T = tangentTable a b 0 u v c := by
    funext ⟨i, j, k⟩
    simp only [hx i j k, he, tangentTable, Pi.zero_apply, mul_zero, zero_add, Matrix.add_apply,
      vecMulVec_apply]
  rw [ht]
  exact tangentTable_mem _ _ _ _ _ _

/-! ### Matrix spaces of upper rank at most two -/

private abbrev Family := V4 →ₗ[ℂ] Sq4

private def noRightKernel (M : Family) : Prop :=
  ∀ v, (∀ x, M x *ᵥ v = 0) → v = 0

private def noLeftKernel (M : Family) : Prop :=
  ∀ v, (∀ x, v ᵥ* M x = 0) → v = 0

private def rowColSpace (M : Family) : Prop :=
  ∃ a b : V4, ∀ x, ∃ u v : V4, M x = vecMulVec u b + vecMulVec a v

private theorem three_of_dependency {T : Table} {v : V4} (hv : v ≠ 0)
    (h : ∀ i j, ∑ k, v k * T (i, j, k) = 0) : threeTermRep T := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  change v p ≠ 0 at hp
  refine ⟨fun r => Matrix.of fun i j => T (i, j, p.succAbove r),
    fun r k => (if p.succAbove r = k then 1 else 0) -
      (if p = k then v (p.succAbove r) / v p else 0), fun i j k => ?_⟩
  refine Fin.succAboveCases p ?_ (fun r => ?_) k
  · have e := h i j
    rw [Fin.sum_univ_succAbove _ p] at e
    apply mul_left_cancel₀ hp
    rw [Finset.mul_sum]
    have he := eq_neg_of_add_eq_zero_left e
    rw [he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.of_apply, Fin.succAbove_ne, ite_false, ite_true, zero_sub]
    field_simp
  · simp [(Fin.succAbove_ne _ _).symm]

private def sliced (T : Table) (L R : Sq4) : Family where
  toFun x := L * slice3 T x * R
  map_add' x y := by
    have he : slice3 T (x + y) = slice3 T x + slice3 T y := by
      ext i j
      simp [slice3, add_mul, Finset.sum_add_distrib]
    rw [he, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by
    have he : slice3 T (t • x) = t • slice3 T x := by
      ext i j
      simp [slice3, Finset.mul_sum, mul_assoc]
    rw [he, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private theorem sliced_noRight {T : Table} (h : ¬ threeTermRep (T ∘ e23)) (L R : Sq4)
    (hl : IsUnit L.det) (hr : IsUnit R.det) : noRightKernel (sliced T L R) := by
  intro v hv
  by_contra hne
  apply h
  have hn : R *ᵥ v ≠ 0 := fun e => hne (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hr) (e.trans (Matrix.mulVec_zero R).symm))
  refine three_of_dependency hn fun i j => ?_
  have e := hv (Pi.single j 1)
  change (L * slice3 T (Pi.single j 1) * R) *ᵥ v = 0 at e
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
  have e' := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hl)
    (e.trans (Matrix.mulVec_zero L).symm)
  simpa only [Matrix.mulVec, dotProduct, slice3_single, Pi.zero_apply, e23,
    Function.comp_apply, Equiv.coe_fn_mk, mul_comm] using congrFun e' i

private theorem sliced_noLeft {T : Table} (h : ¬ threeTermRep (T ∘ e13)) (L R : Sq4)
    (hl : IsUnit L.det) (hr : IsUnit R.det) : noLeftKernel (sliced T L R) := by
  intro v hv
  by_contra hne
  apply h
  have hn : v ᵥ* L ≠ 0 := fun e => hne (Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hl) (e.trans (Matrix.zero_vecMul L).symm))
  refine three_of_dependency hn fun i j => ?_
  have e := hv (Pi.single i 1)
  change v ᵥ* (L * slice3 T (Pi.single i 1) * R) = 0 at e
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at e
  have e' := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hr)
    (e.trans (Matrix.zero_vecMul R).symm)
  simpa only [Matrix.vecMul, dotProduct, slice3_single, Pi.zero_apply, e13,
    Function.comp_apply, Equiv.coe_fn_mk] using congrFun e' j

private theorem rowColumn_of_sliced (T : Table) (L R : Sq4) (hl : IsUnit L.det)
    (hr : IsUnit R.det) (h : rowColSpace (sliced T L R)) : rowColumn T := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨L⁻¹ *ᵥ a, b ᵥ* R⁻¹, fun x => ?_⟩
  obtain ⟨u, v, he⟩ := h x
  change L * slice3 T x * R = _ at he
  refine ⟨L⁻¹ *ᵥ u, v ᵥ* R⁻¹, ?_⟩
  have he' := congrArg (fun S => L⁻¹ * S * R⁻¹) he
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hl, Matrix.one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hr, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] using he'

private theorem sliced_rank (T : Table) (L R : Sq4) (x : V4) :
    (sliced T L R x).rank ≤ (slice3 T x).rank :=
  (Matrix.rank_mul_le_left _ R).trans (Matrix.rank_mul_le_right L _)

private def tail4 (i : Fin 4) := i = 2 ∨ i = 3
private def top4 (a b : Fin 4) := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

private theorem tail_or_top {a b : Fin 4} (hab : top4 a b) (i : Fin 4) :
    i = a ∨ i = b ∨ tail4 i := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp [tail4]

private theorem prod_vanish (f g : V4 → ℂ) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (h : ∀ x, f x * g x = 0)
    {u : V4} (hu : f u ≠ 0) : ∀ x, g x = 0 := by
  have hgu := (mul_eq_zero.mp (h u)).resolve_left hu
  intro x
  by_cases hx : f x = 0
  · have h' := h (x + u)
    rw [hf, hg, hx, hgu, zero_add, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hu
  · exact (mul_eq_zero.mp (h x)).resolve_left hx

private theorem triple_vanish (f g h : V4 → ℂ) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (hh : ∀ x y, h (x + y) = h x + h y)
    (hp : ∀ x, f x * g x * h x = 0) {u v : V4} (hu : f u ≠ 0) (hv : g v ≠ 0) :
    ∀ x, h x = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, f w * g w ≠ 0 := by
    by_contra! hn
    exact hv (prod_vanish f g hf hg hn hu v)
  have hw' := (mul_eq_zero.mp (hp w)).resolve_left hw
  intro x
  by_contra hx
  have h0 := (mul_eq_zero.mp (hp x)).resolve_right hx
  have h1 := hp (x + w)
  have h2 := hp (x + w + w)
  simp only [hf, hg, hh, hw', add_zero] at h1 h2
  replace h1 := (mul_eq_zero.mp h1).resolve_right hx
  replace h2 := (mul_eq_zero.mp h2).resolve_right hx
  apply hw
  linear_combination h2 / 2 - h1 + h0 / 2

private def Dtwo : Sq4 := diagonal ![1, 1, 0, 0]

private theorem minor_three_zero (M : Sq4) (hM : M.rank ≤ 2) (a b i j : Fin 4) :
    M a a * M b b * M i j - M a a * M b j * M i b - M a b * M b a * M i j +
      M a b * M b j * M i a + M a j * M b a * M i b - M a j * M b b * M i a = 0 := by
  have he : (M.submatrix ![a, b, i] ![a, b, j]).det = 0 := by
    by_contra h
    have h' := (Matrix.rank_submatrix_le M ![a, b, i] ![a, b, j]).trans hM
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at h'
    omega
  rw [Matrix.det_fin_three] at he
  exact he

private theorem rankTwo_block (M : Family) (hr : ∀ x, (M x).rank ≤ 2) {d : V4}
    (hd : M d = Dtwo) {a b i j : Fin 4} (hab : top4 a b) (hi : tail4 i) (hj : tail4 j)
    (x : V4) : M x i j = 0 ∧ M x i a * M x a j + M x i b * M x b j = 0 := by
  have h0 := minor_three_zero (M x) (hr _) a b i j
  have h1 := minor_three_zero (M (x + d)) (hr _) a b i j
  have h2 := minor_three_zero (M (x - d)) (hr _) a b i j
  have H : Dtwo a a = 1 ∧ Dtwo b b = 1 ∧ Dtwo a b = 0 ∧ Dtwo b a = 0 ∧
      Dtwo a j = 0 ∧ Dtwo b j = 0 ∧ Dtwo i a = 0 ∧ Dtwo i b = 0 ∧ Dtwo i j = 0 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;>
      rcases hj with rfl | rfl <;> simp [Dtwo]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := H
  simp only [map_add, map_sub, hd, Matrix.add_apply, Matrix.sub_apply,
    e1, e2, e3, e4, e5, e6, e7, e8, e9,
    add_zero, sub_zero] at h1 h2
  have hz : M x i j = 0 := by linear_combination (h1 + h2) / 2 - h0
  refine ⟨hz, ?_⟩
  rw [hz] at h1 h0
  linear_combination h0 - h1

private theorem tail_row_exists (M : Family) (hL : noLeftKernel M)
    (hz : ∀ x i j, tail4 i → tail4 j → M x i j = 0) :
    ∃ a b, top4 a b ∧ ∃ u, M u 2 a ≠ 0 := by
  by_cases h : ∃ u, M u 2 0 ≠ 0
  · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h⟩
  by_cases h' : ∃ u, M u 2 1 ≠ 0
  · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, h'⟩
  push Not at h h'
  have he := hL (Pi.single 2 1) (fun x => by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
    fin_cases j
    · exact h x
    · exact h' x
    · exact hz x 2 2 (Or.inl rfl) (Or.inl rfl)
    · exact hz x 2 3 (Or.inl rfl) (Or.inr rfl))
  exact False.elim (one_ne_zero (by simpa using congrFun he 2 : (1 : ℂ) = 0))

private theorem pick_tail (c d : ℂ) : ∃ r s : ℂ, (r ≠ 0 ∨ s ≠ 0) ∧ c * r + d * s = 0 := by
  by_cases hc : c = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc]⟩
  · exact ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), by ring⟩

private theorem tail_combo (M : Family) (hR : noRightKernel M) {a b : Fin 4} (hab : top4 a b)
    (hz : ∀ x i j, tail4 i → tail4 j → M x i j = 0) (r s : ℂ) (hrs : r ≠ 0 ∨ s ≠ 0)
    (he : ∀ x, M x a 2 * r + M x a 3 * s = 0)
    (hf : ∀ x, M x b 2 * r + M x b 3 * s = 0) : False := by
  have hv := hR ![0, 0, r, s] (fun x => by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, cons_val_zero, mul_zero,
      cons_val_one, add_zero, cons_val, zero_add, Pi.zero_apply]
    rcases tail_or_top hab i with rfl | rfl | hi
    · exact he x
    · exact hf x
    · rw [hz x i 2 hi (Or.inl rfl), hz x i 3 hi (Or.inr rfl)]; ring)
  rcases hrs with hr | hs
  · exact hr (congrFun hv 2)
  · exact hs (congrFun hv 3)

private theorem ratio_row (M : Family) (hR : noRightKernel M) {a b : Fin 4} (hab : top4 a b)
    (hz : ∀ x i j, tail4 i → tail4 j → M x i j = 0)
    (hp : ∀ x j, tail4 j → M x 2 a * M x a j + M x 2 b * M x b j = 0)
    {u : V4} (hu : M u 2 a ≠ 0) (t : ℂ) (ht : M u 2 b = M u 2 a * t) :
    ∀ x, M x 2 b = M x 2 a * t := by
  obtain ⟨r, s, hrs, he⟩ := pick_tail (M u b 2) (M u b 3)
  let f := fun x => M x a 2 * r + M x a 3 * s
  let g := fun x => M x b 2 * r + M x b 3 * s
  have hfg : ∀ x, M x 2 a * f x + M x 2 b * g x = 0 := by
    intro x
    unfold f g
    linear_combination r * hp x 2 (Or.inl rfl) + s * hp x 3 (Or.inr rfl)
  have hgu : g u = 0 := he
  have hfu : f u = 0 := by
    have h := hfg u
    rw [hgu, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu
  have hf : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    simp only [f, map_add, Matrix.add_apply]; ring
  have hg : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    simp only [g, map_add, Matrix.add_apply]; ring
  have hlin : ∀ x, f x + t * g x = 0 := by
    intro x
    have h := hfg (x + u)
    rw [hf, hg, hfu, hgu, add_zero, add_zero, map_add, Matrix.add_apply, Matrix.add_apply, ht] at h
    apply mul_left_cancel₀ hu
    linear_combination h - hfg x
  obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra! h
    exact tail_combo M hR hab hz r s hrs (fun x => by
      change f x = 0
      simpa only [h x, mul_zero, add_zero] using hlin x) h
  have hr : ∀ x, g x * (M x 2 b - M x 2 a * t) = 0 := by
    intro x
    linear_combination hfg x - M x 2 a * hlin x
  intro x
  exact sub_eq_zero.mp (prod_vanish g _ hg (by
    intro y z
    simp only [map_add, Matrix.add_apply]; ring) hr hv x)

private theorem ratio_col (M : Family) {a b : Fin 4} (t : ℂ) {u : V4} (hu : M u 2 a ≠ 0)
    (hp : ∀ x j, tail4 j → M x 2 a * M x a j + M x 2 b * M x b j = 0)
    (hr : ∀ x, M x 2 b = M x 2 a * t) (j : Fin 4) (hj : tail4 j) :
    ∀ x, M x a j + t * M x b j = 0 := by
  refine prod_vanish (fun x => M x 2 a) _ (by simp) ?_ ?_ hu
  · intro y z
    simp only [map_add, Matrix.add_apply]; ring
  · intro x
    have h := hp x j hj
    rw [hr] at h
    linear_combination h

private theorem compression_formula (M : Sq4) {a b : Fin 4} (hab : top4 a b) (t : ℂ)
    (hz : ∀ i j, tail4 i → tail4 j → M i j = 0)
    (hr : ∀ i, tail4 i → M i b = M i a * t)
    (hc : ∀ j, tail4 j → M a j + t * M b j = 0)
    (hx : M a b - M a a * t + t * (M b b - M b a * t) = 0) :
    let A : V4 := fun i => if i = a then -t else if i = b then 1 else 0
    let B : V4 := fun j => if j = a then 1 else if j = b then t else 0
    M = vecMulVec (M.col a) B + vecMulVec A (fun j => M b j - M b a * B j) := by
  intro A B
  have hba : b ≠ a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ht : ∀ i, tail4 i → i ≠ a ∧ i ≠ b := by
    intro i hi
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;> decide
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.col_apply]
  rcases tail_or_top hab j with rfl | rfl | hj
  · simp [B]
  · simp only [B, hba, ite_false, ite_true]
    rcases tail_or_top hab i with rfl | rfl | hi
    · simp only [A, ite_true]; linear_combination hx
    · simp [A, hba]
    · simp [A, (ht i hi).1, (ht i hi).2, hr i hi]
  · simp only [B, (ht j hj).1, (ht j hj).2, ite_false, mul_zero, sub_zero, zero_add]
    rcases tail_or_top hab i with rfl | rfl | hi
    · simp only [A, ite_true]; linear_combination hc j hj
    · simp [A, hba]
    · simp [A, (ht i hi).1, (ht i hi).2, hz i j hi hj]

private theorem rankTwo_compression (M : Family) (hR : noRightKernel M) (hL : noLeftKernel M)
    (hr : ∀ x, (M x).rank ≤ 2) {d : V4} (hd : M d = Dtwo) : rowColSpace M := by
  have h2 : tail4 2 := Or.inl rfl
  have hz : ∀ x i j, tail4 i → tail4 j → M x i j = 0 := fun x _ _ hi hj =>
    (rankTwo_block M hr hd (a := 0) (b := 1) (Or.inl ⟨rfl, rfl⟩) hi hj x).1
  obtain ⟨a, b, hab, u, hu⟩ := tail_row_exists M hL hz
  let t := M u 2 b / M u 2 a
  have ht : M u 2 b = M u 2 a * t := (mul_div_cancel₀ _ hu).symm
  have hp := fun x j (hj : tail4 j) => (rankTwo_block M hr hd hab h2 hj x).2
  have hrow := ratio_row M hR hab hz hp hu t ht
  have hcol := ratio_col M t hu hp hrow
  obtain ⟨v, hv⟩ : ∃ v, M v b 2 ≠ 0 := by
    by_contra! he
    apply tail_combo M hR hab hz 1 0 (Or.inl one_ne_zero)
    · intro x
      simpa [he] using hcol 2 h2 x
    · simp [he]
  have hrow' : ∀ i, tail4 i → ∀ x, M x i b - M x i a * t = 0 := by
    intro i hi
    refine prod_vanish (fun x => M x b 2) _ (by simp) ?_ ?_ hv
    · intro x y
      simp only [map_add, Matrix.add_apply]; ring
    · intro x
      linear_combination (rankTwo_block M hr hd hab hi h2 x).2 - M x i a * hcol 2 h2 x
  have hX : ∀ x, M x a b - M x a a * t + t * (M x b b - M x b a * t) = 0 := by
    refine triple_vanish (fun x => M x 2 a) (fun x => M x b 2) _ (by simp) (by simp) ?_ ?_ hu hv
    · intro x y
      simp only [map_add, Matrix.add_apply]; ring
    · intro x
      have he := minor_three_zero _ (hr x) a b 2 2
      have h' : M x a 2 = -(t * M x b 2) := eq_neg_of_add_eq_zero_left (hcol 2 h2 x)
      rw [hz x 2 2 h2 h2, h', hrow] at he
      linear_combination he
  refine ⟨fun i => if i = a then -t else if i = b then 1 else 0,
    fun j => if j = a then 1 else if j = b then t else 0, fun x => ?_⟩
  exact ⟨_, _, compression_formula (M x) hab t (hz x) (fun i hi => sub_eq_zero.mp (hrow' i hi x))
    (fun j hj => hcol j hj x) (hX x)⟩

private theorem rankTwo_rowColumn {T : Table} (h1 : ¬ threeTermRep (T ∘ e13))
    (h2 : ¬ threeTermRep (T ∘ e23)) (hr : ∀ x, (slice3 T x).rank ≤ 2)
    (d : V4) (hd : (slice3 T d).rank = 2) : rowColumn T := by
  obtain ⟨L, R, hl, hr', he⟩ := normalFormFin _ hd (m := 2) rfl (@finSumFinEquiv 2 2).symm
  apply rowColumn_of_sliced T L R hl hr'
  apply rankTwo_compression _ (sliced_noRight h2 _ _ hl hr') (sliced_noLeft h1 _ _ hl hr')
    (fun x => (sliced_rank T L R x).trans (hr x)) (d := d)
  change L * slice3 T d * R = Dtwo
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem rankOne_rowColumn {T : Table} (hr : ∀ x, (slice3 T x).rank ≤ 1) : rowColumn T := by
  by_cases he : ∃ d, (slice3 T d).rank = 1
  · obtain ⟨d, hd⟩ := he
    obtain ⟨L, R, hl, hr', hn⟩ := normalFormFin _ hd (m := 3) rfl (@finSumFinEquiv 1 3).symm
    apply rowColumn_of_sliced T L R hl hr'
    let M := sliced T L R
    have hM : M d = diagonal ![1, 0, 0, 0] := by
      change L * slice3 T d * R = _
      rw [hn]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hmin : ∀ x i j, M x 0 0 * M x i j - M x 0 j * M x i 0 = 0 := by
      intro x i j
      have h : ((M x).submatrix ![0, i] ![0, j]).det = 0 := by
        by_contra h'
        have h := (Matrix.rank_submatrix_le (M x) ![0, i] ![0, j]).trans
          ((sliced_rank T L R x).trans (hr x))
        rw [Matrix.rank_of_det_ne_zero h', Fintype.card_fin] at h
        omega
      rw [det_fin_two] at h
      exact h
    have hz : ∀ x i j, i ≠ 0 → j ≠ 0 → M x i j = 0 := by
      intro x i j hi hj
      have h := hmin (x + d) i j
      have h0 : diagonal ![1, 0, 0,(0 : ℂ)] i j = 0 := by
        fin_cases i <;> simp_all only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ne_eq, not_true_eq_false] <;> simp [diagonal_apply]
      rw [map_add, hM, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        h0, diagonal_apply_ne _ hi, diagonal_apply_ne _ (Ne.symm hj), diagonal_apply_eq] at h
      change (M x 0 0 + 1) * (M x i j + 0) - (M x 0 j + 0) * (M x i 0 + 0) = 0 at h
      linear_combination h - hmin x i j
    refine ⟨Pi.single 0 1, Pi.single 0 1, fun x =>
      ⟨(M x).col 0, fun j => if j = 0 then 0 else M x 0 j, ?_⟩⟩
    ext i j
    change M x i j = _
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [hi, hj, Matrix.col_apply, vecMulVec_apply, hz]
  · push Not at he
    refine ⟨0, 0, fun x => ⟨0, 0, ?_⟩⟩
    have hx : (slice3 T x).rank = 0 := by have := hr x; have := he x; omega
    rw [(finrank_range_eq_zero_iff _).mp hx]
    simp

private theorem small_rank_rowColumn {T : Table} (h1 : ¬ threeTermRep (T ∘ e13))
    (h2 : ¬ threeTermRep (T ∘ e23)) (hr : ∀ x, (slice3 T x).rank ≤ 2) : rowColumn T := by
  by_cases he : ∃ d, (slice3 T d).rank = 2
  · obtain ⟨d, hd⟩ := he
    exact rankTwo_rowColumn h1 h2 hr d hd
  · push Not at he
    exact rankOne_rowColumn fun x => by have := hr x; have := he x; omega

private theorem ker_orthogonal (M : Sq4) (hr : M.rank ≤ 2) (b : V4) :
    ∃ v : V4, v ≠ 0 ∧ M *ᵥ v = 0 ∧ b ⬝ᵥ v = 0 := by
  let K := LinearMap.ker M.mulVecLin
  have he := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at he
  have hK : 1 < Module.finrank ℂ K := by
    unfold Matrix.rank at hr
    unfold K
    omega
  let f : K →ₗ[ℂ] ℂ := {
    toFun := fun v => b ⬝ᵥ (v : V4)
    map_add' := fun x y => by simp [dotProduct_add]
    map_smul' := fun t x => by simp [dotProduct_smul] }
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using hK))
  exact ⟨v, fun h => hn (Subtype.ext h), v.property, hv⟩

private theorem small_rank_two_axes {T : Table} (hc : rowColumn T)
    (hr : ∀ x, (slice3 (T ∘ e13) x).rank ≤ 2) : threeTermRep (T ∘ e23) := by
  obtain ⟨a, b, h⟩ := hc
  choose u v he using fun k => h (Pi.single k 1)
  have e : ∀ i j k, T (i, j, k) = u k i * b j + a i * v k j := by
    intro i j k
    rw [← slice3_single T k i j, he]
    rfl
  by_cases ha : a = 0
  · obtain ⟨w, hw, -, hb⟩ := ker_orthogonal 0 (by simp) b
    refine three_of_dependency hw fun i j => ?_
    simp only [Function.comp_apply, e23, Equiv.coe_fn_mk, e, ha, Pi.zero_apply, zero_mul,
      add_zero, mul_left_comm (w _), ← Finset.mul_sum]
    rw [← dotProduct, dotProduct_comm, hb, mul_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  obtain ⟨w, hw, hm, hb⟩ := ker_orthogonal _ (hr (Pi.single i 1)) b
  have h' : ∀ k, v k ⬝ᵥ w = 0 := by
    intro k
    have h0 := congrFun hm k
    simp only [Matrix.mulVec, dotProduct, slice3_single, Function.comp_apply, e13,
      Equiv.coe_fn_mk, e, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      Pi.zero_apply] at h0
    rw [← dotProduct, hb, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hi
  refine three_of_dependency hw fun l k => ?_
  change w ⬝ᵥ (fun j => T (l, j, k)) = 0
  rw [dotProduct_comm]
  simp only [dotProduct, e, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← dotProduct, hb, ← dotProduct, h', mul_zero, mul_zero, add_zero]

/-! ### A singular slice of rank three -/

private def Dthree : Sq4 := diagonal ![1, 1, 1, 0]

private def strassenSpace (M : Family) : Prop :=
  ∀ x y z, M y * adjugate (M x) * M z = M z * adjugate (M x) * M y

private theorem strassen_sliced {T : Table} (hT : T ∈ lowDegZero) (L R : Sq4) :
    strassenSpace (sliced T L R) := by
  have he : ∀ A B C : Sq4, L * A * R * adjugate (L * B * R) * (L * C * R) =
      (L.det * R.det) • (L * (A * adjugate B * C) * R) := by
    intro A B C
    rw [adjugate_mul_distrib, adjugate_mul_distrib]
    have h : L * A * R * (adjugate R * (adjugate B * adjugate L)) * (L * C * R) =
        L * A * (R * adjugate R) * adjugate B * (adjugate L * L) * C * R := by
      simp only [Matrix.mul_assoc]
    rw [h, mul_adjugate, adjugate_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
  intro x y z
  change L * slice3 T y * R * adjugate (L * slice3 T x * R) * (L * slice3 T z * R) =
    L * slice3 T z * R * adjugate (L * slice3 T x * R) * (L * slice3 T y * R)
  rw [he, he, strassen_of_mem_lowDegZero hT]

private theorem rankThree_outer (M : Family) (hs : strassenSpace M) {d : V4}
    (hd : M d = Dthree) (x y : V4) (i j : Fin 4) :
    M x i 3 * M y 3 j = M y i 3 * M x 3 j := by
  have ha : adjugate Dthree = diagonal ![0, 0, 0, 1] := by
    rw [Dthree, adjugate_diagonal]
    congr 1
    funext k
    by_cases hk : k = 3
    · subst k
      rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
      simp
    · have hz : ![0, 0, 0,(1 : ℂ)] k = 0 := by fin_cases k <;> simp_all
      rw [hz]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩) rfl
  have h := hs d x y
  rw [hd, ha] at h
  have h' := congrArg (fun A : Sq4 => A i j) h
  change (_ * M y) i j = (_ * M x) i j at h'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h'
  simpa [Matrix.mul_diagonal] using h'

private theorem rankThree_pivot (M : Family) (hs : strassenSpace M) {d : V4} (hd : M d = Dthree)
    (hr : noRightKernel M) (hl : noLeftKernel M) :
    ∃ (u : V4) (i j : Fin 4), M u i 3 ≠ 0 ∧ M u 3 j ≠ 0 ∧
      ∀ x, ∃ t : ℂ, (∀ k, M x k 3 = t * M u k 3) ∧ (∀ k, M x 3 k = t * M u 3 k) := by
  obtain ⟨u, i, hi⟩ : ∃ u i, M u i 3 ≠ 0 := by
    by_contra! hn
    have e := hr (Pi.single 3 1) (fun x => by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hn])
    exact one_ne_zero (by simpa using congrFun e 3 : (1 : ℂ) = 0)
  obtain ⟨v, j, hj⟩ : ∃ v j, M v 3 j ≠ 0 := by
    by_contra! hn
    have e := hl (Pi.single 3 1) (fun x => by
      ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply, hn])
    exact one_ne_zero (by simpa using congrFun e 3 : (1 : ℂ) = 0)
  have huj : M u 3 j ≠ 0 := fun h => mul_ne_zero hi hj
    ((rankThree_outer M hs hd u v i j).trans (by rw [h, mul_zero]))
  refine ⟨u, i, j, hi, huj, fun x => ⟨M x i 3 / M u i 3, ?_, ?_⟩⟩
  · intro k
    apply mul_right_cancel₀ huj
    rw [rankThree_outer M hs hd x u k j, mul_assoc]
    have he : M x 3 j = M x i 3 / M u i 3 * M u 3 j := by
      field_simp
      linear_combination rankThree_outer M hs hd u x i j
    rw [he]; ring
  · intro k
    field_simp
    linear_combination rankThree_outer M hs hd u x i k

private def borderPair (A : Sq4) : ℂ := A 3 0 * A 0 3 + A 3 1 * A 1 3 + A 3 2 * A 2 3

private def diagCofactorSum (A : Sq4) : ℂ :=
  adjugate A 0 0 + adjugate A 1 1 + adjugate A 2 2

private theorem pencil_det (A : Sq4) (t : ℂ) :
    (A + t • Dthree).det = A.det + t * diagCofactorSum A + t ^ 2 *
      ((A 0 0 + A 1 1 + A 2 2) * A 3 3 - borderPair A) + t ^ 3 * A 3 3 := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero A, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [diagCofactorSum, adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [Dthree, borderPair, Fin.succAbove, Fin.lt_def]
  ring

private theorem pencil_boundary (M : Family) (hz : ∀ x, (M x).det = 0) {d : V4}
    (hd : M d = Dthree) (x : V4) :
    M x 3 3 = 0 ∧ borderPair (M x) = 0 ∧ diagCofactorSum (M x) = 0 := by
  have h : ∀ t : ℂ, t * diagCofactorSum (M x) + t ^ 2 *
      ((M x 0 0 + M x 1 1 + M x 2 2) * M x 3 3 - borderPair (M x)) + t ^ 3 * M x 3 3 = 0 := by
    intro t
    have h' := hz (x + t • d)
    rwa [map_add, map_smul, hd, pencil_det, hz, zero_add] at h'
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h33 : M x 3 3 = 0 := by linear_combination (h3 - 3 * h1 - h2) / 6
  rw [h33] at h1 h2
  refine ⟨h33, ?_, ?_⟩
  · linear_combination -(h1 + h2) / 2
  · linear_combination (h1 - h2) / 2

private theorem sliced_singular {T : Table} (h : ∀ x, (slice3 T x).det = 0) (L R : Sq4) (x : V4) :
    (sliced T L R x).det = 0 := by
  change (L * slice3 T x * R).det = 0
  rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]

private def basis4 (i : Fin 4) : V4 := Pi.single i 1

private theorem flag_frame (p q : V4) (hp : p ≠ 0) (hq : q ≠ 0) (hp3 : p 3 = 0)
    (hq3 : q 3 = 0) (hpq : q ⬝ᵥ p = 0) :
    ∃ U : Sq4, IsUnit U.det ∧ U *ᵥ basis4 0 = p ∧ q ᵥ* U = basis4 2 ∧
      U *ᵥ basis4 3 = basis4 3 ∧ basis4 3 ᵥ* U = basis4 3 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  change q j ≠ 0 at hj
  have hj3 : j ≠ 3 := fun e => hj (e.symm ▸ hq3)
  obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ p i ≠ 0 := by
    by_contra! h
    have h0 : q j * p j = 0 := by
      rw [← hpq, dotProduct, Fintype.sum_eq_single j]
      intro l hl
      rw [h l hl, mul_zero]
    apply hp
    funext k
    by_cases hk : k = j
    · subst k
      exact (mul_eq_zero.mp h0).resolve_left hj
    · exact h k hk
  have hi3 : i ≠ 3 := fun e => hi (e.symm ▸ hp3)
  obtain ⟨k, hk3, hki, hkj⟩ : ∃ k : Fin 4, k ≠ 3 ∧ k ≠ i ∧ k ≠ j :=
    (show ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ 3 ∧ k ≠ a ∧ k ≠ b by decide) i j
  let w := basis4 k - (q k / q j) • basis4 j
  let z := (q j)⁻¹ • basis4 j
  let U : Sq4 := (Matrix.of ![p, w, z, basis4 3])ᵀ
  have h3 : basis4 3 ᵥ* U = basis4 3 := by
    ext l
    fin_cases l <;> simp [U, Matrix.vecMul, dotProduct, w, z, basis4, Pi.single_apply,
      hp3, hj3, Ne.symm hj3, Ne.symm hk3]
  refine ⟨U, ?_, ?_, ?_, ?_, h3⟩
  · rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hV : ∀ l, p l * x 0 + w l * x 1 + z l * x 2 + basis4 3 l * x 3 = 0 := by
      intro l
      simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun he l
    have h0 : x 0 = 0 := by
      simpa [w, z, basis4, Pi.single_apply, hij, Ne.symm hki, hi3, hi] using hV i
    have h1 : x 1 = 0 := by
      simpa [w, z, basis4, Pi.single_apply, hkj, hk3, h0] using hV k
    have h2 : x 2 = 0 := by
      simpa [z, basis4, Pi.single_apply, hj3, h0, h1, hj] using hV j
    have h3' : x 3 = 0 := by simpa [basis4, h0, h1, h2] using hV 3
    apply hx
    ext l
    fin_cases l <;> simp [h0, h1, h2, h3']
  · ext l
    simp [U, Matrix.mulVec, dotProduct, basis4, Pi.single_apply]
  · have hw : q ⬝ᵥ w = 0 := by
      rw [show w = _ from rfl, dotProduct_sub, dotProduct_smul]
      simp [basis4, smul_eq_mul, hj]
    have hz : q ⬝ᵥ z = 1 := by simp [z, dotProduct_smul, basis4, hj]
    ext l
    change q ⬝ᵥ (fun r => U r l) = basis4 2 l
    fin_cases l
    · exact hpq
    · exact hw
    · exact hz
    · change q ⬝ᵥ basis4 3 = 0
      simp [basis4, hq3]
  · ext l
    simp [U, Matrix.mulVec, dotProduct, basis4, Pi.single_apply]

private theorem frame_comm_Dthree (U : Sq4) (hc : U *ᵥ basis4 3 = basis4 3)
    (hr : basis4 3 ᵥ* U = basis4 3) : Dthree * U = U * Dthree := by
  have he : Dthree = 1 - vecMulVec (basis4 3) (basis4 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dthree, vecMulVec_apply, basis4]
  rw [he, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hc, hr]

private def canonicalBorder (M : Family) (u : V4) : Prop :=
  (M u 0 3 = 1) ∧ ∀ x, M x *ᵥ basis4 3 = M x 0 3 • basis4 0 ∧
    basis4 3 ᵥ* M x = M x 0 3 • basis4 2

private theorem standard_frame_exists {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ x, (slice3 T x).det = 0)
    (hfull1 : ¬ threeTermRep (T ∘ e13)) (hfull2 : ¬ threeTermRep (T ∘ e23))
    (d : V4) (hd : (slice3 T d).rank = 3) :
    ∃ L R : Sq4, IsUnit L.det ∧ IsUnit R.det ∧ sliced T L R d = Dthree ∧
      ∃ u, canonicalBorder (sliced T L R) u := by
  obtain ⟨L, R, hl, hr, he⟩ := normalFormFin _ hd (m := 1) rfl (@finSumFinEquiv 3 1).symm
  let M := sliced T L R
  have hm : M d = Dthree := by
    change L * slice3 T d * R = _
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨u, i, j, hi, hj, hx⟩ := rankThree_pivot M (strassen_sliced hT L R) hm
    (sliced_noRight hfull2 L R hl hr) (sliced_noLeft hfull1 L R hl hr)
  let p := (M u).col 3
  let q := (M u).row 3
  have hp : p ≠ 0 := fun h => hi (congrFun h i)
  have hq : q ≠ 0 := fun h => hj (congrFun h j)
  obtain ⟨h33, hpq, -⟩ := pencil_boundary M (sliced_singular h3 L R) hm u
  have hqp : q ⬝ᵥ p = 0 := by
    simpa [q, p, dotProduct, Fin.sum_univ_four, h33, borderPair] using hpq
  obtain ⟨U, hu, he0, he2, he3, he3'⟩ := flag_frame p q hp hq h33 h33 hqp
  let N := sliced T (U⁻¹ * L) (R * U)
  have hn : ∀ x, N x = U⁻¹ * M x * U := by
    intro x
    change U⁻¹ * L * slice3 T x * (R * U) = U⁻¹ * (L * slice3 T x * R) * U
    simp only [Matrix.mul_assoc]
  refine ⟨U⁻¹ * L, R * U, ?_, ?_, ?_, u, ?_⟩
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact hu.inv.mul hl
  · rw [det_mul]
    exact hr.mul hu
  · change N d = _
    rw [hn, hm, Matrix.mul_assoc, frame_comm_Dthree U he3 he3',
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hv : basis4 3 ᵥ* U⁻¹ = basis4 3 := by
    conv_lhs => lhs; rw [← he3']
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have hscale : ∀ x t, (∀ k, M x k 3 = t * M u k 3) →
      N x *ᵥ basis4 3 = t • basis4 0 ∧ N x 0 3 = t := by
    intro x t ht
    have hp' : M x *ᵥ basis4 3 = t • p := by
      ext k
      simp [basis4, Matrix.mulVec, dotProduct, Pi.single_apply, ht, p]
    have ee : N x *ᵥ basis4 3 = t • basis4 0 := by
      rw [hn, ← Matrix.mulVec_mulVec, he3, ← Matrix.mulVec_mulVec, hp', ← he0,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    exact ⟨ee, by simpa [basis4, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun ee 0⟩
  change canonicalBorder N u
  constructor
  · exact (hscale u 1 (fun k => by rw [one_mul])).2
  intro x
  obtain ⟨t, hp', hq'⟩ := hx x
  obtain ⟨e1, e2⟩ := hscale x t hp'
  rw [e2]
  refine ⟨e1, ?_⟩
  have hq'' : basis4 3 ᵥ* M x = t • q := by
    ext k
    simp [basis4, Matrix.vecMul, dotProduct, Pi.single_apply, hq', q]
  rw [hn, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hv, hq'', Matrix.smul_vecMul, he2]

private theorem canonicalEntries (M : Family) {u : V4} (h : canonicalBorder M u) (x : V4) :
    M x 1 3 = 0 ∧ M x 2 3 = 0 ∧ M x 3 3 = 0 ∧
      M x 3 0 = 0 ∧ M x 3 1 = 0 ∧ M x 3 2 = M x 0 3 := by
  obtain ⟨hc, hr⟩ := h.2 x
  have hc' := fun i => congrFun hc i
  have hr' := fun j => congrFun hr j
  simp only [mulVec, dotProduct, basis4, Fin.isValue, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    vecMul, ite_mul, one_mul, zero_mul] at hc' hr'
  exact ⟨by simpa using hc' 1, by simpa using hc' 2, by simpa using hc' 3,
    by simpa using hr' 0, by simpa using hr' 1, by simpa using hr' 2⟩

private theorem canonical_minor (M : Family) {u : V4} (h : canonicalBorder M u) (x : V4) :
    diagCofactorSum (M x) = M x 0 3 * M x 0 3 * M x 2 0 := by
  obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M h x
  simp only [diagCofactorSum, adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def, h13, h23, h33, h30, h31, h32]
  ring

private theorem canonical_det (M : Family) {u : V4} (h : canonicalBorder M u) (x : V4)
    (hz : M x 2 0 = 0) : (M x).det = -(M x 0 3 * M x 0 3 * M x 1 0 * M x 2 1) := by
  obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M h x
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, Fin.succAbove, Fin.lt_def, h13, h23, h33, h30, h31, h32, hz]
  ring

private theorem canonical_shape (M : Family) {u d : V4} (h : canonicalBorder M u)
    (hd : M d = Dthree) (hz : ∀ x, (M x).det = 0) :
    (∀ x, M x 2 0 = 0) ∧ ((∀ x, M x 1 0 = 0) ∨ (∀ x, M x 2 1 = 0)) := by
  have h20 : ∀ x, M x 2 0 = 0 := by
    refine triple_vanish (fun x => M x 0 3) (fun x => M x 0 3) _ (by simp) (by simp)
      (by simp) ?_ (u := u) (v := u) (by simp [h.1]) (by simp [h.1])
    intro x
    rw [← canonical_minor M h x]
    exact (pencil_boundary M hz hd x).2.2
  refine ⟨h20, ?_⟩
  by_cases h10 : ∀ x, M x 1 0 = 0
  · exact Or.inl h10
  push Not at h10
  obtain ⟨v, hv⟩ := h10
  refine Or.inr (triple_vanish (fun x => M x 0 3) (fun x => M x 1 0) _ (by simp) (by simp)
    (by simp) ?_ (u := u) (by simp [h.1]) hv)
  intro x
  by_cases hx : M x 0 3 = 0
  · rw [hx, zero_mul, zero_mul]
  have he := hz x
  rw [canonical_det M h x (h20 x), neg_eq_zero, mul_assoc, mul_assoc] at he
  rw [mul_assoc]
  exact (mul_eq_zero.mp he).resolve_left hx

private theorem canonical_strassen_entries (M : Family) (hs : strassenSpace M)
    {u d : V4} (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (x z : V4) (hx : M x 0 3 = 1) (he : M z 0 3 = 0) :
    M x 1 1 * (M z 0 0 - M z 2 2) = M x 1 0 * M z 0 1 ∧
    M x 1 1 * M z 1 0 = M x 1 0 * (M z 1 1 - M z 2 2) := by
  obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M h x
  obtain ⟨e13', e23', e33, e30, e31, e32⟩ := canonicalEntries M h z
  have ht := hs x d z
  rw [hd] at ht
  have h0 := congrArg (fun A : Sq4 => A 0 2) ht
  have h1 := congrArg (fun A : Sq4 => A 1 2) ht
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Dthree] at h0 h1
  simp only [Fin.isValue, diagonal_apply_eq, cons_val_zero, one_mul, ne_eq, zero_ne_one,
    not_false_eq_true, diagonal_apply_ne, zero_mul, add_zero, Fin.reduceEq, e32, he, mul_zero,
    cons_val, mul_one, zero_add, one_ne_zero, cons_val_one, e13'] at h0 h1
  simp only [adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three] at h0 h1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    add_zero, pow_zero, Fin.succAbove_zero, submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, h33, mul_zero, h23, h32, hx, mul_one, sub_self, hw,
    h31, h13, zero_mul, Nat.one_mod, pow_one, Fin.succAbove, Fin.castSucc_zero, zero_lt_one,
    ↓reduceIte, Fin.castSucc_one, lt_self_iff_false, Fin.reduceCastSucc, Fin.lt_def,
    Nat.reduceMod, Nat.not_ofNat_lt_one, one_mul, even_two, Even.neg_pow, one_pow,
    Order.lt_two_iff, zero_le, Std.le_refl, zero_add, sub_zero, h30, hz] at h0 h1
  constructor
  · first | linear_combination h0 | linear_combination -h0
  · first | linear_combination h1 | linear_combination -h1

private theorem canonical_strassen_kernel (M : Family) (hs : strassenSpace M)
    {u d : V4} (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (z : V4) (he : M z 0 3 = 0) :
    M z 0 0 = M z 2 2 ∧ M z 1 0 = 0 ∧
      (M u 1 0 = 0 ∨ (M z 0 1 = 0 ∧ M z 1 1 = M z 2 2)) := by
  have hx : M (u + d) 0 3 = 1 := by simp [hd, Dthree, h.1]
  obtain ⟨h0, h1⟩ := canonical_strassen_entries M hs h hd hz hw u z h.1 he
  obtain ⟨e0, e1⟩ := canonical_strassen_entries M hs h hd hz hw (u + d) z hx he
  simp only [Fin.isValue, map_add, hd, Dthree, Matrix.add_apply, diagonal_apply_eq, cons_val_one,
    cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true, diagonal_apply_ne, add_zero] at e0 e1
  have ha : M z 0 0 = M z 2 2 := by linear_combination e0 - h0
  have hy : M z 1 0 = 0 := by linear_combination e1 - h1
  refine ⟨ha, hy,?_⟩
  by_cases hu : M u 1 0 = 0
  · exact Or.inl hu
  rw [ha, sub_self, mul_zero] at h0
  rw [hy, mul_zero] at h1
  exact Or.inr ⟨(mul_eq_zero.mp h0.symm).resolve_left hu,
    sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hu)⟩

/-! ### Four moving points on a plane conic -/

private def conicTable (A B X Y P Q U V d e f g : V4) : Table := fun p =>
  A p.1 * X p.2.2 * d p.2.1 + B p.1 * Y p.2.2 * e p.2.1 +
  (A p.1 * Y p.2.2 + B p.1 * X p.2.2) * f p.2.1 +
  (P p.1 * X p.2.2 + Q p.1 * Y p.2.2 + A p.1 * U p.2.2 + B p.1 * V p.2.2) * g p.2.1

private theorem conicTable_mem (A B X Y P Q U V d e f g : V4) :
    conicTable A B X Y P Q U V d e f g ∈ salmonVariety := by
  let F : ℂ → Table := fun t p =>
    (A p.1 + t * P p.1) * (X p.2.2 + t * U p.2.2) * d p.2.1 +
    (B p.1 + t * Q p.1) * (Y p.2.2 + t * V p.2.2) * e p.2.1 +
    (A p.1 * Y p.2.2 + B p.1 * X p.2.2) * f p.2.1 +
    (P p.1 * X p.2.2 + Q p.1 * Y p.2.2 + A p.1 * U p.2.2 + B p.1 * V p.2.2 +
      t * (P p.1 * U p.2.2 + Q p.1 * V p.2.2)) * g p.2.1
  have he : F 0 = conicTable A B X Y P Q U V d e f g := by funext p; simp [F, conicTable]
  rw [← he]
  apply closure_subset_salmonVariety
  refine mem_closure_of_param F (continuous_pi fun p => by unfold F; fun_prop)
    {0} (Set.countable_singleton _) ?_
  intro t ht
  change t ≠ 0 at ht
  refine ⟨![A + t • P, B + t • Q, A + B, A - B],
    ![fun j => d j + g j / t, fun j => e j + g j / t,
      fun j => (f j - g j / t) / 2, fun j => (-f j - g j / t) / 2],
    ![X + t • U, Y + t • V, X + Y, X - Y], fun i j k => ?_⟩
  simp [F, Fin.sum_univ_four]
  field_simp
  ring

private def entry (M : Family) (i j : Fin 4) : V4 := fun k => M (basis4 k) i j

private theorem canonical_relations (M : Family) (hs : strassenSpace M)
    {u d : V4} (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (k : Fin 4) :
    entry M 2 2 k = entry M 0 0 k + (M u 2 2 - M u 0 0) * entry M 0 3 k ∧
    entry M 1 0 k = M u 1 0 * entry M 0 3 k ∧
    (M u 1 0 ≠ 0 → entry M 0 1 k = M u 0 1 * entry M 0 3 k ∧
      entry M 1 1 k = entry M 0 0 k + (M u 1 1 - M u 0 0) * entry M 0 3 k) := by
  let z := basis4 k - (entry M 0 3 k) • u
  have he : M z 0 3 = 0 := by simp [z, h.1, entry]
  obtain ⟨ha, hy, hq⟩ := canonical_strassen_kernel M hs h hd hz hw z he
  simp only [z, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    entry] at ha hy hq ⊢
  refine ⟨?_,?_, fun hu => ?_⟩
  · linear_combination -ha
  · linear_combination hy
  · obtain ⟨hp, hb⟩ := hq.resolve_left hu
    exact ⟨by linear_combination hp, by linear_combination hb - ha⟩

private theorem exists_rank_three {T : Table} (h : ∀ x, (slice3 T x).det = 0)
    (hr : ¬ ∀ x, (slice3 T x).rank ≤ 2) : ∃ x, (slice3 T x).rank = 3 := by
  push Not at hr
  obtain ⟨x, hx⟩ := hr
  have h4 := (slice3 T x).rank_le_width
  have hn : (slice3 T x).rank ≠ 4 := by
    intro he
    have hu : IsUnit (slice3 T x).det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
        Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin, he]
    exact hu.ne_zero (h x)
  exact ⟨x, by omega⟩

private def ofFamily (M : Family) : Table := fun p => entry M p.1 p.2.1 p.2.2

private def actTable (L R : Sq4) (T : Table) : Table := ofFamily (sliced T L R)

private theorem actTable_apply (L R : Sq4) (T : Table) (i j k : Fin 4) :
    actTable L R T (i, j, k) = ∑ m, ∑ n, L i n * T (n, m, k) * R m j := by
  change (L * slice3 T (Pi.single k 1) * R) i j = _
  simp only [Matrix.mul_apply, slice3_single, Finset.sum_mul]

private theorem actTable_rank (L R : Sq4) {T : Table} (h : T ∈ rankAtMostFour) :
    actTable L R T ∈ rankAtMostFour := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun r => L *ᵥ a r, fun r => b r ᵥ* R, c, fun i j k => ?_⟩
  simp only [actTable_apply, h, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring

private theorem actTable_mem (L R : Sq4) {T : Table} (h : T ∈ salmonVariety) :
    actTable L R T ∈ salmonVariety := by
  intro f hf
  let p : Fin 4 × Fin 4 × Fin 4 → TablePoly := fun x =>
    ∑ m, ∑ n, C (L x.1 n) * X (n, m, x.2.2) * C (R m x.2.1)
  have he : ∀ S : Table, aeval S (bind₁ p f) = aeval (actTable L R S) f := by
    intro S
    rw [aeval_bind₁]
    congr 2
    funext ⟨i, j, k⟩
    simp [p, actTable_apply]
  rw [← he]
  apply h
  rw [mem_vanishingIdeal_iff]
  intro S hS
  rw [he]
  exact hf _ (actTable_rank L R hS)

private theorem actTable_recover {T : Table} (L R : Sq4) (hl : IsUnit L.det) (hr : IsUnit R.det)
    (h : ofFamily (sliced T L R) ∈ salmonVariety) : T ∈ salmonVariety := by
  have he : actTable L⁻¹ R⁻¹ (ofFamily (sliced T L R)) = T := by
    funext ⟨i, j, k⟩
    have ha : slice3 (ofFamily (sliced T L R)) (basis4 k) = L * slice3 T (basis4 k) * R := by
      ext m n
      rw [basis4, slice3_single]
      rfl
    change (L⁻¹ * slice3 (ofFamily (sliced T L R)) (basis4 k) * R⁻¹) i j = _
    rw [ha, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hl,
      Matrix.mul_nonsing_inv_cancel_right _ _ hr, basis4, slice3_single]
  rw [← he]
  exact actTable_mem _ _ h

private theorem actTable_first (L R : Sq4) (T : Table) (x : V4) :
    slice3 (actTable L R T ∘ e13) x = slice3 (T ∘ e13) (x ᵥ* L) * R := by
  ext i j
  simp only [slice3, Matrix.of_apply, Function.comp_apply, e13, Equiv.coe_fn_mk,
    actTable_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

private theorem actTable_second (L R : Sq4) (T : Table) (x : V4) :
    slice3 (actTable L R T ∘ e23) x = L * slice3 (T ∘ e23) (R *ᵥ x) := by
  ext i j
  simp only [slice3, Matrix.of_apply, Function.comp_apply, e23, Equiv.coe_fn_mk,
    actTable_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

private theorem conic_case (M : Family) (hs : strassenSpace M) {u d : V4}
    (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (hy : M u 1 0 ≠ 0) : ofFamily M ∈ salmonVariety := by
  let s := M u 1 0
  let v := M u 1 1 - M u 0 0
  let w := M u 2 2 - M u 0 0
  let X := entry M 0 3
  let Y := entry M 0 0 + v • X
  have he : ofFamily M = conicTable (basis4 0) (s • basis4 1) X Y
      (basis4 3 + (w - v) • basis4 2) (basis4 2) (entry M 0 2) (s⁻¹ • entry M 1 2)
      (basis4 3 + M u 0 1 • basis4 1 - v • basis4 0) (s⁻¹ • basis4 1) (basis4 0) (basis4 2) := by
    funext ⟨i, j, k⟩
    obtain ⟨hc, hl, hp⟩ := canonical_relations M hs h hd hz hw k
    obtain ⟨hp, hb⟩ := hp hy
    obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M h (basis4 k)
    simp only [entry] at hc hl hp hb
    have hz' := hz (basis4 k)
    have hw' := hw (basis4 k)
    simp only [basis4] at hc hl hp hb h13 h23 h33 h30 h31 h32 hz' hw'
    fin_cases i <;> fin_cases j <;>
      simp [ofFamily, conicTable, s, v, w, Y, X, entry, basis4,
        hc, hl, hp, hb, h13, h23, h33, h30, h31, h32, hz', hw']
    all_goals field_simp
    all_goals ring
  rw [he]
  exact conicTable_mem _ _ _ _ _ _ _ _ _ _ _ _

private theorem comp_e12_mem {T : Table} (h : T ∈ rankAtMostFour) : T ∘ e12 ∈ rankAtMostFour := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨b, a, c, fun i j k => ?_⟩
  simp only [Function.comp_apply, e12, Equiv.coe_fn_mk, h, mul_comm]

private def rev3 : Equiv.Perm (Fin 4) := Equiv.swap 0 2

private theorem reverse_frame (T : Table) (L R : Sq4) (hl : IsUnit L.det) (hr : IsUnit R.det) :
    ∃ L' R' : Sq4, IsUnit L'.det ∧ IsUnit R'.det ∧ ∀ x,
      sliced (T ∘ e12) L' R' x = (sliced T L R x)ᵀ.submatrix rev3 rev3 := by
  refine ⟨Rᵀ.submatrix rev3 id, Lᵀ.submatrix id rev3, ?_, ?_, fun x => ?_⟩
  · rw [← isUnit_iff_isUnit_det]
    apply (Matrix.isUnit_submatrix_equiv rev3 (Equiv.refl _)).mpr
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose]
  · rw [← isUnit_iff_isUnit_det]
    apply (Matrix.isUnit_submatrix_equiv (Equiv.refl _) rev3).mpr
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose]
  · have he : slice3 (T ∘ e12) x = (slice3 T x)ᵀ := by ext; rfl
    change Rᵀ.submatrix rev3 id * slice3 (T ∘ e12) x * Lᵀ.submatrix id rev3 =
      (L * slice3 T x * R)ᵀ.submatrix rev3 rev3
    rw [he, transpose_mul, transpose_mul, ← Matrix.mul_assoc]
    simp only [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

private theorem reverse_canonical (M N : Family) (d u : V4)
    (hd : M d = Dthree) (hb : canonicalBorder M u) (hz : ∀ x, M x 2 0 = 0)
    (hy : ∀ x, M x 1 0 = 0) (he : ∀ x, N x = (M x)ᵀ.submatrix rev3 rev3) :
    N d = Dthree ∧ canonicalBorder N u ∧ (∀ x, N x 2 0 = 0) ∧ (∀ x, N x 2 1 = 0) := by
  refine ⟨?_, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [he, hd]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [he]
    change M u 3 2 = 1
    rw [(canonicalEntries _ hb u).2.2.2.2.2, hb.1]
  · obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M hb x
    have h0 : rev3 0 = 2 := by decide
    have h1 : rev3 1 = 1 := by decide
    have h2 : rev3 2 = 0 := by decide
    have h3 : rev3 3 = 3 := by decide
    constructor <;> ext i <;> fin_cases i <;>
      simp [he, basis4, Pi.single_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        h0, h1, h2, h3, h13, h23, h33, h30, h31, h32]
  · intro x
    rw [he]
    exact hz x
  · intro x
    rw [he]
    exact hy x

private theorem first_axis_singular {T : Table} (hT : T ∈ lowDegZero)
    (hn : T ∉ salmonVariety) (L R : Sq4) (x : V4) :
    (slice3 (ofFamily (sliced T L R) ∘ e13) x).det = 0 := by
  change (slice3 (actTable L R T ∘ e13) x).det = 0
  rw [actTable_first, Matrix.det_mul]
  by_contra hc
  apply hn
  apply mem_salmonVariety_of_comp e13 (fun _ => comp_e13_mem)
  exact closure_subset_salmonVariety (generic_case (lowDegZero_comp e13 (fun _ => comp_e13_mem) hT)
    _ (left_ne_zero_of_mul hc))

private theorem second_axis_singular {T : Table} (hT : T ∈ lowDegZero)
    (hn : T ∉ salmonVariety) (L R : Sq4) (x : V4) :
    (slice3 (ofFamily (sliced T L R) ∘ e23) x).det = 0 := by
  change (slice3 (actTable L R T ∘ e23) x).det = 0
  rw [actTable_second, Matrix.det_mul]
  by_contra hc
  apply hn
  apply mem_salmonVariety_of_comp e23 (fun _ => comp_e23_mem)
  exact closure_subset_salmonVariety (generic_case (lowDegZero_comp e23 (fun _ => comp_e23_mem) hT)
    _ (right_ne_zero_of_mul hc))

/-! ### Constraints from the other two axes -/

private def onKernel (M : Family) (x : V4) := M x 0 0 = 0 ∧ M x 0 3 = 0

private theorem family_sum (M : Family) (x : V4) : M x = ∑ k, x k • M (basis4 k) := by
  have he : ∑ k, x k • basis4 k = x := by
    ext i
    simp [basis4, Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul] using congrArg M he.symm

private theorem first_kernel (M : Family) (v : V4)
    (h : (slice3 (ofFamily M ∘ e13) v).det = 0) :
    ∃ z : V4, z ≠ 0 ∧ ∀ x, v ⬝ᵥ (M x *ᵥ z) = 0 := by
  obtain ⟨z, hz, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hk : ∀ k, v ⬝ᵥ (M (basis4 k) *ᵥ z) = 0 := by
    intro k
    have h' := congrFun he k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, slice3, Function.comp_apply,
      e13, Equiv.coe_fn_mk, ofFamily, entry, Matrix.of_apply, Finset.sum_mul] at h'
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [mul_assoc] using h'
  refine ⟨z, hz, fun x => ?_⟩
  rw [family_sum M x, Matrix.sum_mulVec, dotProduct_sum]
  simp [Matrix.smul_mulVec, dotProduct_smul, hk]

private theorem second_kernel (M : Family) (v : V4)
    (h : (slice3 (ofFamily M ∘ e23) v).det = 0) :
    ∃ z : V4, z ≠ 0 ∧ ∀ x, z ⬝ᵥ (M x *ᵥ v) = 0 := by
  obtain ⟨z, hz, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((Matrix.det_transpose _).trans h)
  have hk : ∀ k, z ⬝ᵥ (M (basis4 k) *ᵥ v) = 0 := by
    intro k
    have h' := congrFun he k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, slice3, Function.comp_apply,
      e23, Equiv.coe_fn_mk, ofFamily, entry, Matrix.of_apply, Matrix.transpose_apply,
      Finset.sum_mul] at h'
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h'
  refine ⟨z, hz, fun x => ?_⟩
  rw [family_sum M x, Matrix.sum_mulVec, dotProduct_sum]
  simp [Matrix.smul_mulVec, dotProduct_smul, hk]

private def minorPair (a b c d : ℂ) : ℂ := a * d - b * c

private theorem pair_zero_of_ker {a b c d r s : ℂ} (hrs : r ≠ 0 ∨ s ≠ 0)
    (e : a * r + b * s = 0) (e' : c * r + d * s = 0) : minorPair a b c d = 0 := by
  unfold minorPair
  rcases hrs with h | h
  · apply mul_left_cancel₀ h
    linear_combination d * e - b * e'
  · apply mul_left_cancel₀ h
    linear_combination a * e' - c * e

private theorem row_test (M : Family) {u d : V4} (h : canonicalBorder M u) (hd : M d = Dthree)
    (hy : ∀ x, M x 1 0 = 0) (h1 : ∀ v, (slice3 (ofFamily M ∘ e13) v).det = 0)
    {x y : V4} (hx : onKernel M x) (hy' : onKernel M y) (s : ℂ) :
    minorPair (M x 0 1 + s * M x 1 1) (M x 0 2 + s * M x 1 2)
      (M y 0 1 + s * M y 1 1) (M y 0 2 + s * M y 1 2) = 0 := by
  obtain ⟨z, hz, he⟩ := first_kernel M ![1, s, 0, 0] (h1 _)
  have h0 : ∀ w, M w 0 0 * z 0 + (M w 0 1 + s * M w 1 1) * z 1 +
      (M w 0 2 + s * M w 1 2) * z 2 + M w 0 3 * z 3 = 0 := by
    intro w
    have hw := he w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hy, (canonicalEntries M h w).1] at hw
    linear_combination hw
  have hn : z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    by_contra! hc
    have e0 : z 0 = 0 := by simpa [hd, Dthree, hc.1, hc.2] using h0 d
    have e3 : z 3 = 0 := by simpa [h.1, hc.1, hc.2, e0] using h0 u
    exact hz (by funext i; fin_cases i <;> simp [e0, e3, hc.1, hc.2])
  apply pair_zero_of_ker hn
  · simpa [hx.1, hx.2] using h0 x
  · simpa [hy'.1, hy'.2] using h0 y

private theorem column_test (M : Family) (hs : strassenSpace M) {u d : V4}
    (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (h2 : ∀ v, (slice3 (ofFamily M ∘ e23) v).det = 0)
    {x y : V4} (hx : onKernel M x) (hy : onKernel M y) (s : ℂ) :
    minorPair (M x 0 2 + s * M x 0 1) (M x 1 2 + s * M x 1 1)
      (M y 0 2 + s * M y 0 1) (M y 1 2 + s * M y 1 1) = 0 := by
  obtain ⟨z, hn, he⟩ := second_kernel M ![0, s, 1, 0] (h2 _)
  have h0 : ∀ w, (M w 0 2 + s * M w 0 1) * z 0 + (M w 1 2 + s * M w 1 1) * z 1 +
      M w 2 2 * z 2 + M w 0 3 * z 3 = 0 := by
    intro w
    have ht := he w
    obtain ⟨-, -, -, -, h31, h32⟩ := canonicalEntries M h w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hw, h31, h32] at ht
    linear_combination ht
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hc
    have e2 : z 2 = 0 := by simpa [hd, Dthree, hc.1, hc.2] using h0 d
    have e3 : z 3 = 0 := by simpa [h.1, hc.1, hc.2, e2] using h0 u
    exact hn (by funext i; fin_cases i <;> simp [e2, e3, hc.1, hc.2])
  have h22 : ∀ w, onKernel M w → M w 2 2 = 0 := fun w h' =>
    (canonical_strassen_kernel M hs h hd hz hw w h'.2).1.symm.trans h'.1
  apply pair_zero_of_ker hne
  · simpa [h22 x hx, hx.2] using h0 x
  · simpa [h22 y hy, hy.2] using h0 y

private theorem minorPair_leading {a b c d e f g h : ℂ}
    (hp : ∀ s : ℂ, minorPair (a + s * b) (c + s * d) (e + s * f) (g + s * h) = 0) :
    b * h = d * f := by
  unfold minorPair at hp
  linear_combination (hp 1 + hp (-1)) / 2 - hp 0

private theorem middle_on_kernel (M : Family) (hs : strassenSpace M) {u d : V4}
    (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (hy : ∀ x, M x 1 0 = 0)
    (h1 : ∀ v, (slice3 (ofFamily M ∘ e13) v).det = 0)
    (h2 : ∀ v, (slice3 (ofFamily M ∘ e23) v).det = 0) :
    ∃ (Z : V4 → ℂ) (μ ν ρ : ℂ), ∀ x, onKernel M x →
      M x 0 1 = μ * Z x ∧ M x 1 2 = ν * Z x ∧ M x 1 1 = ρ * Z x := by
  by_cases hb : ∃ w, onKernel M w ∧ M w 1 1 ≠ 0
  · obtain ⟨w, he, hb⟩ := hb
    refine ⟨fun x => M x 1 1, M w 0 1 / M w 1 1, M w 1 2 / M w 1 1, 1, fun x hx => ?_⟩
    refine ⟨?_, ?_, (one_mul _).symm⟩
    · have e := minorPair_leading (column_test M hs h hd hz hw h2 he hx)
      field_simp
      linear_combination -e
    · have e := minorPair_leading (row_test M h hd hy h1 he hx)
      field_simp
      linear_combination e
  push Not at hb
  by_cases hp : ∃ w, onKernel M w ∧ M w 0 1 ≠ 0
  · obtain ⟨w, he, hp⟩ := hp
    refine ⟨fun x => M x 0 1, 1, M w 1 2 / M w 0 1, 0, fun x hx => ?_⟩
    refine ⟨(one_mul _).symm, ?_, by rw [hb x hx, zero_mul]⟩
    have e := row_test M h hd hy h1 he hx 1
    have e' := row_test M h hd hy h1 he hx 0
    simp [minorPair, hb w he, hb x hx] at e e'
    field_simp
    linear_combination e - e'
  push Not at hp
  exact ⟨fun x => M x 1 2, 0, 1, 0, fun x hx => by simp [hp x hx, hb x hx]⟩

private theorem middle_entries (M : Family) (hs : strassenSpace M) {u d : V4}
    (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (hy : ∀ x, M x 1 0 = 0)
    (h1 : ∀ v, (slice3 (ofFamily M ∘ e13) v).det = 0)
    (h2 : ∀ v, (slice3 (ofFamily M ∘ e23) v).det = 0) :
    ∃ (z : V4) (μ ν ρ : ℂ), ∀ k,
      entry M 0 1 k = M u 0 1 * entry M 0 3 k + μ * z k ∧
      entry M 1 2 k = M u 1 2 * entry M 0 3 k + ν * z k ∧
      entry M 1 1 k = entry M 0 0 k + (M u 1 1 - M u 0 0) * entry M 0 3 k + ρ * z k := by
  obtain ⟨Z, μ, ν, ρ, he⟩ := middle_on_kernel M hs h hd hz hw hy h1 h2
  let w := fun k => basis4 k - (entry M 0 3 k) • u -
    (entry M 0 0 k - entry M 0 3 k * M u 0 0) • d
  refine ⟨Z ∘ w, μ, ν, ρ, fun k => ?_⟩
  have hk : onKernel M (w k) := by
    simp [onKernel, w, entry, hd, Dthree, h.1]
  obtain ⟨hp, hq, hb⟩ := he _ hk
  set t := Z (w k) with ht
  change entry M 0 1 k = _ + μ * t ∧ entry M 1 2 k = _ + ν * t ∧
    entry M 1 1 k = _ + ρ * t
  simp only [w, entry, map_sub, map_smul, hd, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hp hq hb ⊢
  simp only [Fin.isValue, Dthree, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne,
    mul_zero, sub_zero, Fin.reduceEq, diagonal_apply_eq, cons_val_one, cons_val_zero,
    mul_one] at hp hq hb
  exact ⟨by linear_combination hp, by linear_combination hq, by linear_combination hb⟩

/-! ### Triangular slices and the conclusion -/

private def triangular (a t r z : V4) (α β γ δ μ ν ρ : ℂ) : Table := fun p =>
  let k := p.2.2
  (!![a k, α * t k + μ * z k, r k, t k;
      0, a k + γ * t k + ρ * z k, β * t k + ν * z k, 0;
      0, 0, a k + δ * t k, 0;
      0, 0, t k, 0] : Sq4) p.1 p.2.1

private theorem triangular_nonzero (a t r z : V4) (α β γ δ μ ν ρ : ℂ) (hρ : ρ ≠ 0) :
    triangular a t r z α β γ δ μ ν ρ ∈ salmonVariety := by
  let s := μ / ρ
  let q := ν / ρ
  let b := a + γ • t + ρ • z
  let x := basis4 1 + s • basis4 0
  let y := basis4 1 + q • basis4 2
  let u : Fin 2 → V4 := ![basis4 2 - q • basis4 1,
    basis4 3 + (β - γ * q) • basis4 1 + δ • basis4 2]
  let v : Fin 2 → V4 := ![basis4 0 - s • basis4 1, basis4 3 + (α - γ * s) • basis4 1]
  have he : triangular a t r z α β γ δ μ ν ρ =
      tangentPlus (basis4 0) (basis4 2) (r - (s * q) • b) u v ![a, t] x y b := by
    funext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;>
      simp [triangular, tangentPlus, Fin.sum_univ_two, u, v, x, y, s, q, b, basis4]
    all_goals field_simp; ring
  rw [he]
  exact tangentPlus_mem _ _ _ _ _ _ _ _ _

private theorem triangular_mem (a t r z : V4) (α β γ δ μ ν ρ : ℂ) :
    triangular a t r z α β γ δ μ ν ρ ∈ salmonVariety := by
  intro f hf
  let F := triangular a t r z α β γ δ μ ν
  have hc : Continuous F := by
    refine continuous_pi fun ⟨i, j, k⟩ => ?_
    fin_cases i <;> fin_cases j <;> simp only [F, triangular] <;>
      simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val] <;> fun_prop
  have hz := Continuous.ext_on ((Set.countable_singleton (0 : ℂ)).dense_compl ℂ)
    ((MvPolynomial.continuous_eval f).comp hc) (continuous_const (y := (0 : ℂ)))
    (fun t' ht => triangular_nonzero a t r z α β γ δ μ ν t' ht f hf)
  exact congrFun hz ρ

private theorem triangular_case (M : Family) (hs : strassenSpace M) {u d : V4}
    (h : canonicalBorder M u) (hd : M d = Dthree) (hz : ∀ x, M x 2 0 = 0)
    (hw : ∀ x, M x 2 1 = 0) (hy : M u 1 0 = 0)
    (h1 : ∀ v, (slice3 (ofFamily M ∘ e13) v).det = 0)
    (h2 : ∀ v, (slice3 (ofFamily M ∘ e23) v).det = 0) : ofFamily M ∈ salmonVariety := by
  have hy' : ∀ x, M x 1 0 = 0 := by
    intro x
    let w := x - M x 0 3 • u
    have he : M w 0 3 = 0 := by simp [w, h.1]
    have e := (canonical_strassen_kernel M hs h hd hz hw w he).2.1
    simpa [w, hy] using e
  obtain ⟨z, μ, ν, ρ, he⟩ := middle_entries M hs h hd hz hw hy' h1 h2
  have ht : ofFamily M = triangular (entry M 0 0) (entry M 0 3) (entry M 0 2) z
      (M u 0 1) (M u 1 2) (M u 1 1 - M u 0 0) (M u 2 2 - M u 0 0) μ ν ρ := by
    funext ⟨i, j, k⟩
    obtain ⟨hp, hq, hb⟩ := he k
    obtain ⟨h13, h23, h33, h30, h31, h32⟩ := canonicalEntries M h (basis4 k)
    have hc := (canonical_relations M hs h hd hz hw k).1
    simp only [entry] at hp hq hb hc
    fin_cases i <;> fin_cases j <;>
      simp [ofFamily, triangular, entry, hz, hw, hy', hp, hq, hb, hc, h13, h23, h33, h30, h31, h32]
  rw [ht]
  exact triangular_mem _ _ _ _ _ _ _ _ _ _ _

private theorem canonical_oriented {T : Table} (hT : T ∈ lowDegZero)
    (L R : Sq4) (hl : IsUnit L.det) (hr : IsUnit R.det) (d u : V4)
    (hd : sliced T L R d = Dthree) (hb : canonicalBorder (sliced T L R) u)
    (hz : ∀ x, sliced T L R x 2 0 = 0) (hw : ∀ x, sliced T L R x 2 1 = 0) :
    T ∈ salmonVariety := by
  by_contra hn
  apply hn
  apply actTable_recover L R hl hr
  by_cases hy : sliced T L R u 1 0 = 0
  · exact triangular_case _ (strassen_sliced hT L R) hb hd hz hw hy
      (first_axis_singular hT hn L R) (second_axis_singular hT hn L R)
  · exact conic_case _ (strassen_sliced hT L R) hb hd hz hw hy

private theorem canonical_large {T : Table} (hT : T ∈ lowDegZero)
    (L R : Sq4) (hl : IsUnit L.det) (hr : IsUnit R.det) (d u : V4)
    (hd : sliced T L R d = Dthree) (hb : canonicalBorder (sliced T L R) u)
    (hz : ∀ x, sliced T L R x 2 0 = 0)
    (hor : (∀ x, sliced T L R x 1 0 = 0) ∨ (∀ x, sliced T L R x 2 1 = 0)) :
    T ∈ salmonVariety := by
  rcases hor with hy | hw
  · obtain ⟨L', R', hl', hr', he⟩ := reverse_frame T L R hl hr
    obtain ⟨hd', hb', hz', hw'⟩ := reverse_canonical _ _ d u hd hb hz hy he
    exact mem_salmonVariety_of_comp e12 (fun _ => comp_e12_mem)
      (canonical_oriented (lowDegZero_comp e12 (fun _ => comp_e12_mem) hT)
        L' R' hl' hr' d u hd' hb' hz' hw')
  · exact canonical_oriented hT L R hl hr d u hd hb hz hw

-- Both large factors are full and the slice space has upper rank three.
private theorem singular_large {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ x, (slice3 T x).det = 0)
    (hfull1 : ¬ threeTermRep (T ∘ e13)) (hfull2 : ¬ threeTermRep (T ∘ e23))
    (d : V4) (hd : (slice3 T d).rank = 3) : T ∈ salmonVariety := by
  obtain ⟨L, R, hl, hr, he, u, hb⟩ := standard_frame_exists hT h3 hfull1 hfull2 d hd
  obtain ⟨hz, hor⟩ := canonical_shape _ hb he (sliced_singular h3 L R)
  exact canonical_large hT L R hl hr d u he hb hz hor

private theorem degenerate_three_dir3 {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ α, (slice3 T α).det = 0) (hthree : threeTermRep T) : T ∈ salmonVariety := by
  by_cases h : threeTermRep (T ∘ e13) ∨ threeTermRep (T ∘ e23)
  · exact three_by_three_any hT hthree h
  push Not at h
  by_cases hr : ∀ x, (slice3 T x).rank ≤ 2
  · exact rowColumn_mem hthree (small_rank_rowColumn h.1 h.2 hr)
  obtain ⟨d, hd⟩ := exists_rank_three h3 hr
  exact singular_large hT h3 h.1 h.2 d hd

private theorem degenerate_three_case {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ α, (slice3 T α).det = 0) (h1 : ∀ α, (slice3 (T ∘ e13) α).det = 0)
    (h2 : ∀ α, (slice3 (T ∘ e23) α).det = 0)
    (hthree : threeTermRep T ∨ threeTermRep (T ∘ e13) ∨ threeTermRep (T ∘ e23)) :
    T ∈ salmonVariety := by
  rcases hthree with h | h | h
  · exact degenerate_three_dir3 hT h3 h
  · exact mem_salmonVariety_of_comp e13 (fun _ => comp_e13_mem)
      (degenerate_three_dir3 (lowDegZero_comp e13 (fun _ => comp_e13_mem) hT) h1 h)
  · exact mem_salmonVariety_of_comp e23 (fun _ => comp_e23_mem)
      (degenerate_three_dir3 (lowDegZero_comp e23 (fun _ => comp_e23_mem) hT) h2 h)

private theorem degenerate_concise_case {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ α, (slice3 T α).det = 0) (h1 : ∀ α, (slice3 (T ∘ e13) α).det = 0)
    (hthree : ¬ (threeTermRep T ∨ threeTermRep (T ∘ e13) ∨ threeTermRep (T ∘ e23))) :
    T ∈ salmonVariety := by
  push Not at hthree
  obtain ⟨n3, n1, n2⟩ := hthree
  by_cases hr : ∀ x, (slice3 T x).rank ≤ 2
  · have hn : ¬ ∀ x, (slice3 (T ∘ e13) x).rank ≤ 2 := fun h =>
      n2 (small_rank_two_axes (small_rank_rowColumn n1 n2 hr) h)
    obtain ⟨d, hd⟩ := exists_rank_three h1 hn
    apply mem_salmonVariety_of_comp e13 (fun _ => comp_e13_mem)
    refine singular_large (lowDegZero_comp e13 (fun _ => comp_e13_mem) hT) h1 n3 ?_ d hd
    exact fun h => n2 (threeTermRep_flip h)
  obtain ⟨d, hd⟩ := exists_rank_three h3 hr
  exact singular_large hT h3 n1 n2 d hd

-- The tables at which every slice, in each of the three directions, is singular.
private theorem degenerate_case {T : Table} (hT : T ∈ lowDegZero)
    (h3 : ∀ α, (slice3 T α).det = 0) (h1 : ∀ α, (slice3 (T ∘ e13) α).det = 0)
    (h2 : ∀ α, (slice3 (T ∘ e23) α).det = 0) : T ∈ salmonVariety := by
  by_cases htwo : twoTermRep T ∨ twoTermRep (T ∘ e13) ∨ twoTermRep (T ∘ e23)
  · exact twoTermRep_any_mem_salmonVariety htwo
  by_cases hthree : threeTermRep T ∨ threeTermRep (T ∘ e13) ∨ threeTermRep (T ∘ e23)
  · exact degenerate_three_case hT h3 h1 h2 hthree
  · exact degenerate_concise_case hT h3 h1 hthree

private theorem lowDegZero_subset_salmonVariety : lowDegZero ⊆ salmonVariety := by
  intro T hT
  by_cases h3 : ∃ α, (slice3 T α).det ≠ 0
  · obtain ⟨α, hα⟩ := h3
    exact closure_subset_salmonVariety (generic_case hT α hα)
  by_cases h1 : ∃ α, (slice3 (T ∘ e13) α).det ≠ 0
  · obtain ⟨α, hα⟩ := h1
    refine mem_salmonVariety_of_comp e13 (fun S hS => comp_e13_mem hS) ?_
    exact closure_subset_salmonVariety
      (generic_case (lowDegZero_comp e13 (fun S hS => comp_e13_mem hS) hT) α hα)
  by_cases h2 : ∃ α, (slice3 (T ∘ e23) α).det ≠ 0
  · obtain ⟨α, hα⟩ := h2
    refine mem_salmonVariety_of_comp e23 (fun S hS => comp_e23_mem hS) ?_
    exact closure_subset_salmonVariety
      (generic_case (lowDegZero_comp e23 (fun S hS => comp_e23_mem hS) hT) α hα)
  simp only [not_exists, not_not] at h1 h2 h3
  exact degenerate_case hT h3 h1 h2

/--
Resolved true (set-theoretic version): Friedland and Gross proved that the variety of `4 × 4 × 4`
tensors of border rank at most `4` is the zero set of polynomial equations of degrees `5`, `6` and
`9` vanishing on it (Strassen's commutation conditions, the Landsberg-Manivel polynomials and the
symmetrization conditions). Source: B. Sturmfels, Open problems in algebraic statistics, in Emerging
Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149 (2009), arXiv:0707.4558, Section 2,
Specific Problem; resolution: S. Friedland and E. Gross, A proof of the set-theoretic version of the
salmon conjecture, J. Algebra 356 (2012), 374-379, arXiv:1104.1776, Abstract: the irreducible
variety of 4 × 4 × 4 complex tensors of border rank at most 4 is the zero set of polynomial
equations of degree 5 (the Strassen commutation conditions), of degree 6 (the Landsberg-Manivel
polynomials) and of degree 9 (the symmetrization conditions), https://arxiv.org/abs/1104.1776.
-/
public theorem degreeNineCutsOutSalmonVariety_holds : degreeNineCutsOutSalmonVariety :=
  Set.Subset.antisymm lowDegZero_subset_salmonVariety salmonVariety_subset_lowDegZero

end MathlibExt.AlgebraicGeometry.SalmonSetTheoreticAMR146Problem0001Wanted
