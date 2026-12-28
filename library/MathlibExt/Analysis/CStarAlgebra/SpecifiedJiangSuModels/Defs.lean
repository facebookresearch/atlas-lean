/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`lean/OAI/Analysis/JiangSu/Model.lean` and
`lean/OAI/Analysis/TracialSplitting/FaithfulRepresentations.lean`
(openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import MathlibExt.Analysis.CStarAlgebra.HilbertDirectSum
public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.OperatorFaithfulness

/-! # Dimension-drop, limit and spatial model specifications -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology
open scoped ComplexOrder TensorProduct Kronecker ENNReal CStarAlgebra InnerProductSpace

namespace SpecifiedJiangSuModelsWanted

/-- The closed real interval `[0, 1]`. -/
abbrev Interval := Set.Icc (0 : ℝ) 1
/-- Complex matrices on `Fin p`, with their C*-algebra norm. -/
abbrev Mat (p : ℕ) := CStarMatrix (Fin p) (Fin p) ℂ
/-- Complex matrices on `Fin p × Fin q`, with their C*-algebra norm. -/
abbrev TensorMat (p q : ℕ) := CStarMatrix (Fin p × Fin q) (Fin p × Fin q) ℂ

/-- The endpoint `0` of the interval. -/
def leftEndpoint : Interval := ⟨0, by norm_num⟩
/-- The endpoint `1` of the interval. -/
def rightEndpoint : Interval := ⟨1, by norm_num⟩

/-- The star homomorphism sending a matrix `x` on `Fin p` to `x ⊗ 1` on `Fin p × Fin q`. -/
def leftAmplification (p q : ℕ) : Mat p →⋆ₐ[ℂ] TensorMat p q where
  toFun x := CStarMatrix.ofMatrix
    (CStarMatrix.ofMatrix.symm x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_add' x y := Matrix.add_kronecker _ _ _
  map_mul' x y := by
    change (CStarMatrix.ofMatrix.symm x * CStarMatrix.ofMatrix.symm y) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ) =
      (CStarMatrix.ofMatrix.symm x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (CStarMatrix.ofMatrix.symm y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul
      (CStarMatrix.ofMatrix.symm x) (CStarMatrix.ofMatrix.symm y)
      (1 : Matrix (Fin q) (Fin q) ℂ) 1
  commutes' z := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [CStarMatrix.algebraMap_apply, Matrix.kroneckerMap_apply, hik, hjl]
  map_star' x := by
    change (CStarMatrix.ofMatrix.symm x).conjTranspose ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ) =
      (CStarMatrix.ofMatrix.symm x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)).conjTranspose
    simpa only [Matrix.conjTranspose_one] using
      (Matrix.conjTranspose_kronecker (CStarMatrix.ofMatrix.symm x)
        (1 : Matrix (Fin q) (Fin q) ℂ)).symm

/-- The star homomorphism sending a matrix `x` on `Fin q` to `1 ⊗ x` on `Fin p × Fin q`. -/
def rightAmplification (p q : ℕ) : Mat q →⋆ₐ[ℂ] TensorMat p q where
  toFun x := CStarMatrix.ofMatrix
    ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm x)
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.kronecker_zero _
  map_add' x y := Matrix.kronecker_add _ _ _
  map_mul' x y := by
    change (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ
      (CStarMatrix.ofMatrix.symm x * CStarMatrix.ofMatrix.symm y) =
      ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm x) *
        ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm y)
    simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul
      (1 : Matrix (Fin p) (Fin p) ℂ) 1
      (CStarMatrix.ofMatrix.symm x) (CStarMatrix.ofMatrix.symm y)
  commutes' z := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [CStarMatrix.algebraMap_apply, Matrix.kroneckerMap_apply, hik, hjl]
  map_star' x := by
    change (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ
      (CStarMatrix.ofMatrix.symm x).conjTranspose =
      ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm x).conjTranspose
    simpa only [Matrix.conjTranspose_one] using
      (Matrix.conjTranspose_kronecker (1 : Matrix (Fin p) (Fin p) ℂ)
        (CStarMatrix.ofMatrix.symm x)).symm

/-- Evaluation of a continuous matrix-valued function at `t` as a star homomorphism. -/
def evalHom (p q : ℕ) (t : Interval) :
    C(Interval, TensorMat p q) →⋆ₐ[ℂ] TensorMat p q where
  toFun f := f t
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- The dimension-drop algebra of `p` and `q`: the star subalgebra of continuous maps `f` from `[0,
1]` to the complex matrices indexed by `Fin p × Fin q` with `f 0` in the range of `leftAmplification
p q` (`a ↦ a ⊗ 1`) and `f 1` in the range of `rightAmplification p q` (`b ↦ 1 ⊗ b`). -/
def dimensionDrop (p q : ℕ) : StarSubalgebra ℂ C(Interval, TensorMat p q) :=
  (leftAmplification p q).range.comap (evalHom p q leftEndpoint) ⊓
    (rightAmplification p q).range.comap (evalHom p q rightEndpoint)

instance tensorMatFiniteDimensional (p q : ℕ) : FiniteDimensional ℂ (TensorMat p q) :=
  FiniteDimensional.of_injective (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap
    (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.injective

instance dimensionDropClosed (p q : ℕ) :
    IsClosed (dimensionDrop p q : Set C(Interval, TensorMat p q)) := by
  change IsClosed ((fun f : C(Interval, TensorMat p q) => f leftEndpoint) ⁻¹'
    ((leftAmplification p q).range : Set (TensorMat p q)) ∩
    (fun f : C(Interval, TensorMat p q) => f rightEndpoint) ⁻¹'
    ((rightAmplification p q).range : Set (TensorMat p q)))
  exact IsClosed.inter
    ((leftAmplification p q).range.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.preimage
      (continuous_eval_const leftEndpoint))
    ((rightAmplification p q).range.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.preimage
      (continuous_eval_const rightEndpoint))

instance dimensionDropCStar (p q : ℕ) : CStarAlgebra ↥(dimensionDrop p q) := by
  letI : SubringClass (StarSubalgebra ℂ C(Interval, TensorMat p q))
      C(Interval, TensorMat p q) :=
    @StarSubalgebra.subringClass ℂ C(Interval, TensorMat p q) _ _ _ _ _ _
  exact StarSubalgebra.cstarAlgebra (dimensionDrop p q)

namespace OriginalJiangSu

/-- A pair of coprime natural numbers, both strictly larger than one. -/
structure Pair where
  /-- The first matrix size. -/
  p : ℕ
  /-- The second matrix size. -/
  q : ℕ
  p_gt : 1 < p
  q_gt : 1 < q
  coprime : p.Coprime q

/-- Admissible multiplicity data for the pair `(p, q)`: primes `k ≥ 4 * q` and `l ≥ 4 * p` with `p *
k` and `q * l` coprime; natural numbers `r`, `s`, `gamma` and `delta` with `0 < r < q`, `0 < s < p`,
`p * r + p * q * delta = p * k` and `q * s + p * q * gamma = q * l`; and positive block counts
`lower = l * r`, `upper = k * s` and `middle` with `lower + upper + middle = k * l`, `upper + middle
= q * l * delta` and `lower + middle = p * k * gamma`. -/
structure Multiplicities (p q : ℕ) where
  /-- Prime multiplier of the first size, at least `4 * q`. -/
  k : ℕ
  /-- Prime multiplier of the second size, at least `4 * p`. -/
  l : ℕ
  /-- The positive lower-block parameter `r < q` with `lower = l * r`. -/
  r : ℕ
  /-- The positive upper-block parameter `s < p` with `upper = k * s`. -/
  s : ℕ
  /-- The multiplicity `gamma` with `lower + middle = (p * k) * gamma`. -/
  gamma : ℕ
  /-- The multiplicity `delta` with `upper + middle = (q * l) * delta`. -/
  delta : ℕ
  /-- Number of blocks following the lower eigenpath. -/
  lower : ℕ
  /-- Number of blocks following the upper eigenpath. -/
  upper : ℕ
  /-- Number of blocks fixed at the midpoint. -/
  middle : ℕ
  k_pos : 0 < k
  l_pos : 0 < l
  r_pos : 0 < r
  s_pos : 0 < s
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  middle_pos : 0 < middle
  lower_eq : lower = l * r
  upper_eq : upper = k * s
  total : lower + upper + middle = k * l
  zero_count : upper + middle = (q * l) * delta
  one_count : lower + middle = (p * k) * gamma
  zero_reduced : p * r + (p * q) * delta = p * k
  one_reduced : q * s + (p * q) * gamma = q * l
  target_coprime : (p * k).Coprime (q * l)
  r_lt : r < q
  s_lt : s < p
  k_prime : Nat.Prime k
  l_prime : Nat.Prime l
  k_large : 4 * q ≤ k
  l_large : 4 * p ≤ l

end OriginalJiangSu

/-- The two existence facts the construction's classical choices use: every pair `(p, q)` of coprime
natural numbers with `1 < p` and `1 < q` has admissible multiplicity data
`OriginalJiangSu.Multiplicities p q`, and, for all `p` and `q`, any two unitaries of the complex
matrix algebra indexed by `Fin p × Fin q` are joined by a path of unitaries. -/
structure SourceChoices : Prop where
  multiplicities_exists : ∀ x : OriginalJiangSu.Pair,
    Nonempty (OriginalJiangSu.Multiplicities x.p x.q)
  unitaries_joined : ∀ (p q : ℕ) (u v : unitary (TensorMat p q)), Joined u v

namespace OriginalJiangSu

/-- Classically chosen admissible multiplicities for `x`. -/
def multiplicities (c : SourceChoices) (x : Pair) : Multiplicities x.p x.q :=
  Classical.choice (c.multiplicities_exists x)

/-- The next pair, multiplying the two sizes by the chosen primes `k` and `l`. -/
def Pair.next (c : SourceChoices) (x : Pair) : Pair :=
  let m := multiplicities c x
  ⟨x.p * m.k, x.q * m.l, by nlinarith [x.p_gt, m.k_pos],
    by nlinarith [x.q_gt, m.l_pos], m.target_coprime⟩

/-- The sequence starting at `(2, 3)` and iterating `Pair.next`. -/
def pair (c : SourceChoices) : ℕ → Pair
  | 0 => ⟨2, 3, by decide, by decide, by decide⟩
  | n + 1 => (pair c n).next c

/-- The disjoint sum of the lower, upper and middle block indices. -/
abbrev Index {p q : ℕ} (m : Multiplicities p q) :=
  Fin m.lower ⊕ (Fin m.upper ⊕ Fin m.middle)

/-- The sampling point at `t`: `t / 2`, `(t + 1) / 2` or `1 / 2`, according to the block. -/
def eigenvalue {p q : ℕ} (m : Multiplicities p q) (i : Index m) (t : Interval) :
    Interval :=
  match i with
  | .inl _ => ⟨t.1 / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  | .inr (.inl _) => ⟨(t.1 + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  | .inr (.inr _) => ⟨1 / 2, by norm_num⟩

/-- Swap the first two summands of a right-associated sum of three types. -/
def sumSwapFirst (α β γ : Type*) : (α ⊕ (β ⊕ γ)) ≃ (β ⊕ (α ⊕ γ)) where
  toFun | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)
  invFun | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr c) => .inr (.inr c)
  left_inv := by rintro (a | b | c) <;> rfl
  right_inv := by rintro (b | a | c) <;> rfl

/-- Group the lower blocks separately from the upper and middle blocks, with multiplicities for
the endpoint at zero. -/
def zeroBlockEquiv {p q : ℕ} (m : Multiplicities p q) : Index m ≃
    ((Fin m.r × Fin m.l) ⊕ (Fin m.delta × (Fin q × Fin m.l))) :=
  Equiv.sumCongr
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_prod, Fintype.card_fin,
      Nat.mul_comm] using m.lower_eq))
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_comm] using m.zero_count))

/-- Group the upper blocks separately from the lower and middle blocks, with multiplicities for
the endpoint at one. -/
def oneBlockEquiv {p q : ℕ} (m : Multiplicities p q) : Index m ≃
    ((Fin m.s × Fin m.k) ⊕ (Fin m.gamma × (Fin p × Fin m.k))) :=
  (sumSwapFirst _ _ _).trans (Equiv.sumCongr
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_prod, Fintype.card_fin,
      Nat.mul_comm] using m.upper_eq))
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_comm] using m.one_count)))

/-- Regroup indices to single out the common right factor `κ × ν` at zero. -/
def endpointLeftEquiv (ι κ α β ν : Type*) :
    ((ι × κ) × ((α × ν) ⊕ (β × (κ × ν)))) ≃
      (((ι × α) ⊕ ((ι × κ) × β)) × (κ × ν)) where
  toFun
    | ((i, k), .inl (a, l)) => (.inl (i, a), (k, l))
    | ((i, k), .inr (b, kl)) => (.inr ((i, k), b), kl)
  invFun
    | (.inl (i, a), (k, l)) => ((i, k), .inl (a, l))
    | (.inr ((i, k), b), kl) => ((i, k), .inr (b, kl))
  left_inv := by rintro ⟨⟨i, k⟩, ⟨a, l⟩ | ⟨b, kl⟩⟩ <;> rfl
  right_inv := by rintro ⟨⟨i, a⟩ | ⟨⟨i, k⟩, b⟩, ⟨k', l⟩⟩ <;> rfl

/-- Regroup indices to single out the common left factor `ι × ν` at one. -/
def endpointRightEquiv (ι κ α β ν : Type*) :
    ((ι × κ) × ((α × ν) ⊕ (β × (ι × ν)))) ≃
      ((ι × ν) × ((κ × α) ⊕ ((ι × κ) × β))) where
  toFun
    | ((i, k), .inl (a, l)) => ((i, l), .inl (k, a))
    | ((i, k), .inr (b, il)) => (il, .inr ((i, k), b))
  invFun
    | ((i, l), .inl (k, a)) => ((i, k), .inl (a, l))
    | (il, .inr ((i, k), b)) => ((i, k), .inr (b, il))
  left_inv := by rintro ⟨⟨i, k⟩, ⟨a, l⟩ | ⟨b, il⟩⟩ <;> rfl
  right_inv := by rintro ⟨⟨i, l⟩, ⟨k, a⟩ | ⟨⟨i', k⟩, b⟩⟩ <;> rfl

/-- Index the blocks by the next pair of matrix sizes using the grouping at zero. -/
def zeroIndexEquiv {p q : ℕ} (m : Multiplicities p q) :
    ((Fin p × Fin q) × Index m) ≃ (Fin (p * m.k) × Fin (q * m.l)) :=
  (Equiv.prodCongr (Equiv.refl _) (zeroBlockEquiv m)).trans
    ((endpointLeftEquiv _ _ _ _ _).trans (Equiv.prodCongr
      (Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin] using m.zero_reduced))
      (Fintype.equivOfCardEq (by simp))))

/-- Index the blocks by the next pair of matrix sizes using the grouping at one. -/
def oneIndexEquiv {p q : ℕ} (m : Multiplicities p q) :
    ((Fin p × Fin q) × Index m) ≃ (Fin (p * m.k) × Fin (q * m.l)) :=
  (Equiv.prodCongr (Equiv.refl _) (oneBlockEquiv m)).trans
    ((endpointRightEquiv _ _ _ _ _).trans (Equiv.prodCongr
      (Fintype.equivOfCardEq (by simp))
      (Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin] using m.one_reduced))))

/-- The unitary given by the permutation matrix of the inverse permutation. -/
def permutationUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) : unitary (CStarMatrix ι ι ℂ) :=
  ⟨CStarMatrix.ofMatrix ((e⁻¹).permMatrix ℂ), by
    constructor
    · change ((e⁻¹).permMatrix ℂ).conjTranspose * (e⁻¹).permMatrix ℂ = 1
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
      simp
    · change (e⁻¹).permMatrix ℂ * ((e⁻¹).permMatrix ℂ).conjTranspose = 1
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
      simp⟩

/-- The value at `t ∈ [0, 1]` of the connecting map on `f`: `u t * D * star (u t)`, where `D` is the
block-diagonal matrix with the block `f (eigenvalue m i t)` at each index `i` of `m` (`t / 2` on the
`lower` blocks, `(t + 1) / 2` on the `upper` blocks and `1 / 2` on the `middle` blocks), reindexed
by `e₀ = zeroIndexEquiv m`, and `u` is the path of unitaries, fixed by classical choice, from
`permutationUnitary (e₀.symm.trans e₀)` (the identity) to `permutationUnitary (e₀.symm.trans e₁)`,
with `e₁ = oneIndexEquiv m`. -/
def stepValue (c : SourceChoices) {p q : ℕ} (m : Multiplicities p q)
    (f : C(Interval, TensorMat p q)) (t : Interval) : TensorMat (p * m.k) (q * m.l) :=
  let e₀ := zeroIndexEquiv m
  let e₁ := oneIndexEquiv m
  let u₀ := permutationUnitary (e₀.symm.trans e₀)
  let u₁ := permutationUnitary (e₀.symm.trans e₁)
  let u := (c.unitaries_joined _ _ u₀ u₁).somePath t
  (u : TensorMat (p * m.k) (q * m.l)) *
    CStarMatrix.reindexₐ ℂ ℂ e₀
      (CStarMatrix.ofMatrix (Matrix.blockDiagonal
        (fun i : Index m => CStarMatrix.ofMatrix.symm (f (eigenvalue m i t))))) *
    star (u : TensorMat (p * m.k) (q * m.l))

/-- The dimension-drop algebra at the `n`-th pair. -/
abbrev Stage (c : SourceChoices) (n : ℕ) :=
  ↥(dimensionDrop (pair c n).p (pair c n).q)

instance stageNontrivial (c : SourceChoices) (n : ℕ) : Nontrivial (Stage c n) := by
  let : NeZero (pair c n).p := ⟨by have := (pair c n).p_gt; omega⟩
  let : NeZero (pair c n).q := ⟨by have := (pair c n).q_gt; omega⟩
  infer_instance

end OriginalJiangSu

/-- Bounded families in the stage algebras, with the supremum norm. -/
abbrev BoundedFamilies (c : SourceChoices) : Type := ↥(lp (OriginalJiangSu.Stage c) ∞)

/-- The submodule of bounded families `x` whose stage norms `‖x n‖` tend to `0`. -/
def vanishing (c : SourceChoices) : Submodule ℂ (BoundedFamilies c) where
  carrier := {x | Tendsto (fun n => ‖x n‖) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun n => ‖(0 : OriginalJiangSu.Stage c n)‖) atTop (𝓝 0)
    simpa only [norm_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun n => ‖x n + y n‖) atTop (𝓝 0)
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le _ _)
    simpa only [zero_add] using hx.add hy
  smul_mem' z x hx := by
    change Tendsto (fun n => ‖z • x n‖) atTop (𝓝 0)
    simpa only [norm_smul, mul_zero] using (tendsto_const_nhds (x := ‖z‖)).mul hx

/-- The quotient of bounded stage families by the submodule of norm-null families. -/
def FamilyQuotient (c : SourceChoices) := BoundedFamilies c ⧸ vanishing c

/-- The class of a bounded family modulo the norm-null families. -/
def quotientMk (c : SourceChoices) (x : BoundedFamilies c) : FamilyQuotient c :=
  Submodule.Quotient.mk (p := vanishing c) x

/-- Pointwise product of bounded stage families. -/
def boundedProduct (c : SourceChoices) (x y : BoundedFamilies c) : BoundedFamilies c :=
  ⟨fun n => x n * y n, memℓp_infty ⟨‖x‖ * ‖y‖, by
    rintro _ ⟨n, rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_mul
      (lp.norm_apply_le_norm (by simp) x n) (lp.norm_apply_le_norm (by simp) y n)
      (norm_nonneg _) (norm_nonneg _))⟩⟩

/-- Pointwise adjoint of a bounded stage family. -/
def boundedStar (c : SourceChoices) (x : BoundedFamilies c) : BoundedFamilies c :=
  ⟨fun n => star (x n), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    simpa only [norm_star] using lp.norm_apply_le_norm (by simp) x n⟩⟩

/-- The bounded family of stage units. -/
def boundedOne (c : SourceChoices) : BoundedFamilies c :=
  ⟨fun _ => 1, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩

/-- The composite along `step` from stage `n` to stage `m` for `n ≤ m`. -/
def sequenceHom (c : SourceChoices)
    (step : ∀ n, OriginalJiangSu.Stage c n →⋆ₐ[ℂ] OriginalJiangSu.Stage c (n + 1))
    {n m : ℕ} (h : n ≤ m) : OriginalJiangSu.Stage c n →⋆ₐ[ℂ] OriginalJiangSu.Stage c m :=
  Nat.leRecOn (motive := fun k => OriginalJiangSu.Stage c n →⋆ₐ[ℂ] OriginalJiangSu.Stage c k)
    h (fun {k} f => (step k).comp f) (StarAlgHom.id ℂ _)

/-- For step maps whose composites do not increase norms (`hbound`), the bounded family of an
element `a` of stage `n`: its entry at `m` is the image of `a` under the composed step maps from
stage `n` to stage `m` when `n ≤ m`, and `0` when `m < n`. -/
def stageFamily (c : SourceChoices)
    (step : ∀ n, OriginalJiangSu.Stage c n →⋆ₐ[ℂ] OriginalJiangSu.Stage c (n + 1))
    (hbound : ∀ {n m : ℕ} (h : n ≤ m) (a : OriginalJiangSu.Stage c n),
      ‖sequenceHom c step h a‖ ≤ ‖a‖)
    (n : ℕ) (a : OriginalJiangSu.Stage c n) : BoundedFamilies c :=
  ⟨fun m => if h : n ≤ m then sequenceHom c step h a else 0,
    memℓp_infty ⟨‖a‖, by
      rintro _ ⟨m, rfl⟩
      change ‖if h : n ≤ m then sequenceHom c step h a else 0‖ ≤ ‖a‖
      split_ifs with h
      · exact hbound h a
      · simp⟩⟩

/-- Inductive-limit data over the stages: star-algebra step maps given pointwise by `stepValue`
(`step_apply`), each injective, whose composites preserve norms; a C*-algebra structure on the
quotient of the bounded families by `vanishing c` in which the quotient map preserves zero, sums,
scalar multiples, products, star and unit and the class of `x` has norm `limsup ‖x n‖`; stage maps
sending each `a` to the class of its `stageFamily`; and a star subalgebra `limitAlgebra` whose
carrier is the closure of the union of the stage images. -/
structure InductiveModel (c : SourceChoices) where
  /-- Star homomorphisms from each stage to its successor. -/
  step : ∀ n, OriginalJiangSu.Stage c n →⋆ₐ[ℂ] OriginalJiangSu.Stage c (n + 1)
  step_apply : ∀ (n : ℕ) (a : OriginalJiangSu.Stage c n) (t : Interval),
    (step n a : C(Interval, TensorMat (OriginalJiangSu.pair c (n + 1)).p
      (OriginalJiangSu.pair c (n + 1)).q)) t =
      OriginalJiangSu.stepValue c (OriginalJiangSu.multiplicities c
        (OriginalJiangSu.pair c n)) a t
  step_injective : ∀ n, Function.Injective (step n)
  map_norm : ∀ {n m : ℕ} (h : n ≤ m) (a : OriginalJiangSu.Stage c n),
    ‖sequenceHom c step h a‖ = ‖a‖
  /-- The C*-algebra structure on the quotient by norm-null families. -/
  [quotientCStar : CStarAlgebra (FamilyQuotient c)]
  mk_zero : quotientMk c 0 = 0
  mk_add : ∀ x y : BoundedFamilies c,
    quotientMk c (x + y) =
      quotientMk c x + quotientMk c y
  mk_smul : ∀ (z : ℂ) (x : BoundedFamilies c),
    quotientMk c (z • x) = z • quotientMk c x
  mk_mul : ∀ x y : BoundedFamilies c,
    quotientMk c (boundedProduct c x y) =
      quotientMk c x * quotientMk c y
  mk_star : ∀ x : BoundedFamilies c,
    quotientMk c (boundedStar c x) =
      star (quotientMk c x)
  mk_one : quotientMk c (boundedOne c) = 1
  norm_mk : ∀ x : BoundedFamilies c,
    ‖(quotientMk c x)‖ = limsup (fun n => ‖x n‖) atTop
  /-- Star homomorphisms into the quotient given by the classes of the stage tails. -/
  stage : ∀ n, OriginalJiangSu.Stage c n →⋆ₐ[ℂ] FamilyQuotient c
  stage_apply : ∀ (n : ℕ) (a : OriginalJiangSu.Stage c n),
    stage n a = quotientMk c (stageFamily c step (fun h a => (map_norm h a).le) n a)
  /-- The norm closure of the union of the stage images. -/
  limitAlgebra : StarSubalgebra ℂ (FamilyQuotient c)
  limit_carrier : (limitAlgebra : Set (FamilyQuotient c)) =
    closure {x | ∃ (n : ℕ) (a : OriginalJiangSu.Stage c n), stage n a = x}

namespace OriginalJiangSu

/-- The limit C*-algebra of `m`: the star subalgebra `m.limitAlgebra` of the bounded-family
quotient, the norm closure of the images of all stages. -/
abbrev Algebra {c : SourceChoices} (m : InductiveModel c) := ↥m.limitAlgebra

instance algebraCStar {c : SourceChoices} (m : InductiveModel c) : CStarAlgebra (Algebra m) := by
  letI := m.quotientCStar
  letI : IsClosed (m.limitAlgebra : Set (FamilyQuotient c)) := by
    rw [m.limit_carrier]
    exact isClosed_closure
  exact StarSubalgebra.cstarAlgebra m.limitAlgebra

end OriginalJiangSu

namespace ActualSpatial

universe u v

/-- Positive complex-linear functionals on `A` with value `1` at `1`. -/
abbrev StateIndex (A : Type u) [CStarAlgebra A] [PartialOrder A] :=
  {f : A →ₚ[ℂ] ℂ // f 1 = 1}

/-- The Hilbert direct sum of the GNS spaces of all states on `A`. -/
abbrev StateHilbertSpace (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Type u :=
  ↥(lp (fun f : StateIndex A => f.1.GNS) 2)

/-- The direct sum of the GNS representations of all states on `A`. -/
def representation (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    A →⋆ₐ[ℂ] (StateHilbertSpace A →L[ℂ] StateHilbertSpace A) :=
  StarAlgHom.hilbertDirectSum (fun f : StateIndex A => f.1.gnsStarAlgHom)

/-- The completion of the tensor product of the two state Hilbert spaces. -/
def Hilbert (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :=
  UniformSpace.Completion (StateHilbertSpace A ⊗[ℂ] StateHilbertSpace D)

instance hilbertNormedAddCommGroup (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :
    NormedAddCommGroup (Hilbert A D) :=
  inferInstanceAs (NormedAddCommGroup
    (UniformSpace.Completion (StateHilbertSpace A ⊗[ℂ] StateHilbertSpace D)))

instance hilbertInnerProductSpace (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :
    InnerProductSpace ℂ (Hilbert A D) :=
  inferInstanceAs (InnerProductSpace ℂ
    (UniformSpace.Completion (StateHilbertSpace A ⊗[ℂ] StateHilbertSpace D)))

instance hilbertCompleteSpace (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :
    CompleteSpace (Hilbert A D) :=
  inferInstanceAs (CompleteSpace
    (UniformSpace.Completion (StateHilbertSpace A ⊗[ℂ] StateHilbertSpace D)))

/-- The algebra of bounded operators on the completed tensor product. -/
abbrev Op (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :=
  Hilbert A D →L[ℂ] Hilbert A D

/-- For unital C*-algebras `A` and `D` ordered as star-ordered rings, the linear map from their
algebraic tensor product to the bounded operators on the completion of `H_A ⊗ H_D`, where `H_A` and
`H_D` are the ℓ² direct sums of the GNS spaces of all states (positive linear functionals with value
`1` at `1`): it sends `a ⊗ d` to the completed tensor operator of `π_A a` and `π_D d`, for the
direct-sum GNS representations `π_A` and `π_D`. -/
def tensorAction (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] :
    A ⊗[ℂ] D →ₗ[ℂ] Op A D :=
  TensorProduct.mapLCompletionLinear.comp
    (TensorProduct.map (representation A).toLinearMap (representation D).toLinearMap)

/-- The norm closure of the tensor action range for two star-ordered unital C*-algebras,
with faithful state representations and commuting factor maps. -/
structure UnitalModel (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D] where
  /-- The norm closure of the range of the tensor action. -/
  tensor : StarSubalgebra ℂ (Op A D)
  tensor_carrier : (tensor : Set (Op A D)) = closure (Set.range (tensorAction A D))
  faithful_A : Function.Injective (representation A)
  faithful_D : Function.Injective (representation D)
  /-- The homomorphism corresponding to `a ↦ a ⊗ 1`. -/
  left : A →⋆ₐ[ℂ] tensor
  /-- The homomorphism corresponding to `d ↦ 1 ⊗ d`. -/
  right : D →⋆ₐ[ℂ] tensor
  left_apply : ∀ a : A, (left a : Op A D) = tensorAction A D (a ⊗ₜ[ℂ] (1 : D))
  right_apply : ∀ d : D, (right d : Op A D) = tensorAction A D ((1 : A) ⊗ₜ[ℂ] d)
  commute : ∀ (a : A) (d : D), Commute (left a) (right d)

/-- The carrier of the unital spatial model. -/
abbrev Tensor {A : Type u} {D : Type v} [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D]
    (t : UnitalModel A D) := ↥t.tensor

instance tensorCStar {A : Type u} {D : Type v} [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D]
    (t : UnitalModel A D) : CStarAlgebra (Tensor t) := by
  letI : IsClosed (t.tensor : Set (Op A D)) := by
    rw [t.tensor_carrier]
    exact isClosed_closure
  exact StarSubalgebra.cstarAlgebra t.tensor

/-- A two-sided ideal in the unital spatial model for the unitization of `A` and `D`, equal to the
closed span of products of coefficients from `A` and `D`. -/
structure NonunitalModel (A : Type u) (D : Type v)
    [NonUnitalCStarAlgebra A] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (t : UnitalModel (Unitization ℂ A) D) where
  /-- The closed coefficient ideal in the given unital model. -/
  ideal : NonUnitalStarSubalgebra ℂ (Tensor t)
  ideal_carrier : (ideal : Set (Tensor t)) =
    closure (Submodule.span ℂ (Set.range (fun z : A × D =>
      t.left (Unitization.inr z.1) * t.right z.2)) : Set (Tensor t))
  mul_left : ∀ (x : Tensor t) (y : ideal), x * y.1 ∈ ideal
  mul_right : ∀ (x : Tensor t) (y : ideal), y.1 * x ∈ ideal

/-- The carrier of the closed ideal of the nonunital spatial model. -/
abbrev NonunitalTensor {A : Type u} {D : Type v}
    [NonUnitalCStarAlgebra A] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {t : UnitalModel (Unitization ℂ A) D} (i : NonunitalModel A D t) := ↥i.ideal

instance nonunitalTensorCStar {A : Type u} {D : Type v}
    [NonUnitalCStarAlgebra A] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {t : UnitalModel (Unitization ℂ A) D} (i : NonunitalModel A D t) :
    NonUnitalCStarAlgebra (NonunitalTensor i) := by
  letI : IsClosed (i.ideal : Set (Tensor t)) := by
    rw [i.ideal_carrier]
    exact isClosed_closure
  exact NonUnitalStarSubalgebra.nonUnitalCStarAlgebra i.ideal

end ActualSpatial

universe u v

/-- The data `specifiedJiangSuModels` asks for: the facts `choices`; an `InductiveModel choices`;
for all unital C*-algebras `A` and `D` with partial orders making them star-ordered rings, a
`UnitalModel A D`: the closure of the range of `tensorAction A D`, with `representation A` and
`representation D` faithful and star-algebra maps `a ↦ a ⊗ 1` and `d ↦ 1 ⊗ d` into it whose images
commute; and for every C*-algebra `A`, not necessarily unital, and every such `D`, a
`NonunitalModel`: the closure of the span of the products `left a * right d` with `a ∈ A` and `d ∈
D` in the spatial model of the unitization of `A` with `D`, a two-sided ideal. -/
structure SpecifiedModels where
  choices : SourceChoices
  /-- The dimension-drop inductive system and its limit for the specified choices. -/
  system : InductiveModel choices
  /-- The unital spatial model for each pair of star-ordered unital C*-algebras. -/
  spatial : ∀ (A : Type u) (D : Type v) [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D],
    ActualSpatial.UnitalModel A D
  /-- The coefficient ideal for each possibly nonunital first factor in the spatial model of its
  unitization and the second factor. -/
  nonunital : ∀ (A : Type u) (D : Type v) [NonUnitalCStarAlgebra A] [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D],
    ActualSpatial.NonunitalModel A D (spatial (Unitization ℂ A) D)

/-- Absorption is an isomorphism onto the entire unital spatial product with this limit. -/
def UnitalAbsorbs (m : SpecifiedModels.{u, 0}) (A : Type u) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  let D := OriginalJiangSu.Algebra m.system
  letI : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  Nonempty (A ≃⋆ₐ[ℂ] ActualSpatial.Tensor (m.spatial A D))

/-- A C*-algebra `A`, not necessarily unital, absorbs the limit `D` of `m`, with its spectral order,
when `A` is isomorphic as a complex star algebra to the ideal of `m.nonunital A D`: the closure of
the span of the products `left a * right d` (`a ∈ A`, `d ∈ D`) in the spatial model of the
unitization of `A` with `D`. -/
def NonunitalAbsorbs (m : SpecifiedModels.{u, 0}) (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  let D := OriginalJiangSu.Algebra m.system
  letI : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  Nonempty (A ≃⋆ₐ[ℂ] ActualSpatial.NonunitalTensor (m.nonunital A D))

end SpecifiedJiangSuModelsWanted
