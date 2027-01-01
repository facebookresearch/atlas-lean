/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.ControlTheory.StateSpace.Discrete
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete-time dissipation inequality and an ℓ² gain certificate

A nonpositive block quadratic form controls the change in storage and the Euclidean energy
of the output of a discrete-time realization. Summation keeps both endpoint storage terms;
from zero initial state the same certificate bounds the infinite-horizon ℓ² gain. The scalar
filter with pole `1/2` shows why the gain need not be strictly below the certificate value.

Caverly and Forbes, *LMI Properties and Applications in Systems, Stability, and Control
Theory*, [§4.2.2](https://arxiv.org/abs/1903.08599v5), treats the strict discrete-time
bounded-real lemma. The semidefinite sufficient condition and the sharp example here are
obtained directly from the storage difference, without a converse or stability assumption.
Boyd, El Ghaoui, Feron and Balakrishnan, *Linear Matrix Inequalities in System and Control
Theory*, §2.7.3, gives the continuous-time analogue.
-/

open Matrix WithLp
open scoped BigOperators

namespace ControlTheory.StateSpaceCoeffs

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
variable (P : Matrix n n ℝ) (γ : ℝ)

/-- The discrete-time storage and supply matrix on the joint state and input coordinates: the
block matrix with blocks `Aᵀ P A - P + Cᵀ C` and `Aᵀ P B + Cᵀ D` in its first row and
`Bᵀ P A + Dᵀ C` and `Bᵀ P B + Dᵀ D - γ² I` in its second. Negative semidefiniteness means that
its negation is positive semidefinite. -/
@[expose] public noncomputable def dissipationMatrix : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (Aᵀ * P * A - P + Cᵀ * C) (Aᵀ * P * B + Cᵀ * D)
    (Bᵀ * P * A + Dᵀ * C) (Bᵀ * P * B + Dᵀ * D - γ ^ 2 • 1)

private theorem euclidean_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (toLp 2 v)

/-- Expanding the four blocks gives precisely the one-step change of quadratic storage plus
output energy minus the input allowance. This identity does not need a sign assumption. -/
public theorem dissipationMatrix_quadratic (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (dissipationMatrix A B C D P γ *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        ‖toLp 2 (C *ᵥ x + D *ᵥ u)‖ ^ 2 - γ ^ 2 * ‖toLp 2 u‖ ^ 2 := by
  rw [dissipationMatrix, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change x ⬝ᵥ (_ *ᵥ x + _ *ᵥ u) + u ⬝ᵥ (_ *ᵥ x + _ *ᵥ u) = _
  simp only [euclidean_sq, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec,
    one_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, add_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mulVec]
  simp only [dotProduct_comm]
  ring

variable {A B C D P γ}

local notation "S" => ofMatrix A B C D
local notation "M" => dissipationMatrix A B C D P γ

/-- Discrete-time dissipation inequality: if `dissipationMatrix A B C D P γ` is negative
semidefinite, then for every input `u`, initial state `x₀` and horizon `N`,
`∑_{k<N} ‖y_k‖² ≤ γ² ∑_{k<N} ‖u_k‖² + x₀ᵀ P x₀ - x_Nᵀ P x_N`, where `x` and `y` are the state and
output of the realization `ofMatrix A B C D` and `xᵀ P x` is the quadratic storage. No condition
on `P` or `γ` is needed. -/
public theorem discrete_time_dissipation_inequality (hM : (-M).PosSemidef)
    (u : ℕ → m → ℝ) (x₀ : n → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖toLp 2 ((S).dtOutput u x₀ k)‖ ^ 2 ≤
      γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2 + x₀ ⬝ᵥ (P *ᵥ x₀) -
        (S).dtTraj u x₀ N ⬝ᵥ (P *ᵥ (S).dtTraj u x₀ N) := by
  induction N with
  | zero => simp [dtTraj_zero]
  | succ N ih =>
    let x := (S).dtTraj u x₀ N
    have h := hM.dotProduct_mulVec_nonneg (Sum.elim x (u N))
    rw [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg,
      dissipationMatrix_quadratic] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ, dtOutput_apply, dtTraj_succ,
      ofMatrix_A_apply, ofMatrix_B_apply, ofMatrix_C_apply, ofMatrix_D_apply]
    dsimp only [x] at h
    linarith

/-- If `P` is positive semidefinite and `dissipationMatrix A B C D P γ` is negative
semidefinite, then from zero initial state the output energy up to any horizon `N` is at most
`γ²` times the input energy up to `N`: `∑_{k<N} ‖y_k‖² ≤ γ² ∑_{k<N} ‖u_k‖²`, for arbitrary
inputs, whether or not they have finite total energy. -/
public theorem discrete_time_zero_state_energy (hP : P.PosSemidef) (hM : (-M).PosSemidef)
    (u : ℕ → m → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖toLp 2 ((S).dtOutput u 0 k)‖ ^ 2 ≤
      γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2 := by
  have h := discrete_time_dissipation_inequality hM u 0 N
  have hs := hP.dotProduct_mulVec_nonneg ((S).dtTraj u 0 N)
  rw [star_trivial] at hs
  simpa using h.trans (sub_le_self _ hs)

/-- If `P` is positive semidefinite, `0 ≤ γ` and `dissipationMatrix A B C D P γ` is negative
semidefinite, then a square-summable input gives a square-summable zero-state output, and the
output's ℓ² norm (the square root of its total Euclidean energy) is at most `γ` times the
input's: `√(∑' k, ‖y_k‖²) ≤ γ √(∑' k, ‖u_k‖²)`. -/
public theorem discrete_time_l2_gain (hP : P.PosSemidef) (hγ : 0 ≤ γ) (hM : (-M).PosSemidef)
    (u : ℕ → m → ℝ) (hu : Summable fun k => ‖toLp 2 (u k)‖ ^ 2) :
    Summable (fun k => ‖toLp 2 ((S).dtOutput u 0 k)‖ ^ 2) ∧
      Real.sqrt (∑' k, ‖toLp 2 ((S).dtOutput u 0 k)‖ ^ 2) ≤
        γ * Real.sqrt (∑' k, ‖toLp 2 (u k)‖ ^ 2) := by
  have hb (N : ℕ) := (discrete_time_zero_state_energy hP hM u N).trans
    (mul_le_mul_of_nonneg_left (hu.sum_le_tsum (Finset.range N) (fun i _ => sq_nonneg _))
      (sq_nonneg γ))
  refine ⟨summable_of_sum_range_le (fun k => sq_nonneg _) hb, ?_⟩
  have ht := Real.tsum_le_of_sum_range_le (fun k => sq_nonneg _) hb
  simpa [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ] using Real.sqrt_le_sqrt ht

open scoped lp ENNReal

/-- If `P` is positive semidefinite, `0 ≤ γ` and `dissipationMatrix A B C D P γ` is negative
semidefinite, then for an input `u` in Mathlib's Hilbert sequence space
`ℓ²(ℕ, EuclideanSpace ℝ m)`, the zero-state output lies in `ℓ²(ℕ, EuclideanSpace ℝ p)` and its
norm is at most `γ * ‖u‖`. -/
public theorem discrete_time_hilbert_gain (hP : P.PosSemidef) (hγ : 0 ≤ γ) (hM : (-M).PosSemidef)
    (u : ℓ²(ℕ, EuclideanSpace ℝ m)) :
    ∃ y : ℓ²(ℕ, EuclideanSpace ℝ p),
      (∀ k, ofLp (y k) = (S).dtOutput (fun j => ofLp (u j)) 0 k) ∧ ‖y‖ ≤ γ * ‖u‖ := by
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hu := (memℓp_gen_iff htwo).mp (lp.memℓp u)
  obtain ⟨hs, hb⟩ := discrete_time_l2_gain hP hγ hM (fun j => ofLp (u j))
    (by simpa using hu)
  let y : ℓ²(ℕ, EuclideanSpace ℝ p) := ⟨_, (memℓp_gen_iff htwo).mpr (by simpa using hs)⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  have hy : (∑' k, ‖toLp 2 ((S).dtOutput (fun j => ofLp (u j)) 0 k)‖ ^ 2) = ‖y‖ ^ 2 := by
    simpa using (lp.hasSum_norm htwo y).tsum_eq
  have hn : (∑' k, ‖u k‖ ^ 2) = ‖u‖ ^ 2 := by simpa using (lp.hasSum_norm htwo u).tsum_eq
  simpa only [hy, toLp_ofLp, hn, Real.sqrt_sq (norm_nonneg _)] using hb

section Scalar

local notation "F" => Fin 1
local notation "H" => (Matrix.of (fun (_ _ : F) => (1 / 2 : ℝ)))

/-- The scalar realization `x(k+1) = x(k)/2 + u(k)`, `y(k) = x(k)`. -/
@[expose] public noncomputable def halfPoleSystem : StateSpaceCoeffs ℝ (F → ℝ) (F → ℝ) (F → ℝ) :=
  ofMatrix H 1 1 0

/-- The block matrix for the scalar realization `halfPoleSystem` with storage `2x²` and gain
allowance `2` is `[[-1/2, 1], [1, -2]]`. -/
public theorem half_pole_dissipationMatrix :
    dissipationMatrix H (1 : Matrix F F ℝ) (1 : Matrix F F ℝ) 0 2 2 =
      fromBlocks (-H) (1 : Matrix F F ℝ) 1 (-2) := by
  unfold dissipationMatrix
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.ofNat_apply]

local notation "I₁" => (1 : Matrix F F ℝ)
local notation "M₂" => dissipationMatrix H I₁ I₁ 0 2 2

/-- For the scalar certificate with storage `2x²` and gain allowance `2`, the one-step
surplus is a negative square. -/
public theorem half_pole_surplus (v : F ⊕ F → ℝ) :
    v ⬝ᵥ (M₂ *ᵥ v) = -(v (.inl 0) - 2 * v (.inr 0)) ^ 2 / 2 := by
  rw [half_pole_dissipationMatrix, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.ofNat_apply]
  ring

/-- The scalar block matrix with storage `2x²` and gain allowance `2` is negative
semidefinite. -/
public theorem half_pole_certificate : (-M₂).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => ?_, fun v => ?_⟩
  · rw [half_pole_dissipationMatrix]
    cases i <;> cases j <;> simp [fromBlocks, Matrix.ofNat_apply, Matrix.one_apply, eq_comm]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, half_pole_surplus]
    linarith [sq_nonneg (v (.inl 0) - 2 * v (.inr 0))]

private def unitBlock (N k : ℕ) : F → ℝ := fun _ => if k < N then 1 else 0

private theorem unitBlock_energy (N : ℕ) :
    HasSum (fun k => ‖toLp 2 (unitBlock N k)‖ ^ 2) (N : ℝ) := by
  have h (k : ℕ) : ‖toLp 2 (unitBlock N k)‖ ^ 2 = if k < N then 1 else 0 := by
    rw [euclidean_sq]
    by_cases hk : k < N <;> simp [dotProduct, unitBlock, hk]
  simp only [h]
  have hs : HasSum (fun k => if k < N then 1 else (0 : ℝ)) _ :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range N)
      (fun k hk => ite_eq_right (fun hlt => hk (Finset.mem_range.mpr hlt)))
  simpa [Finset.sum_congr rfl (fun k (hk : k ∈ Finset.range N) =>
    ite_eq_left (Finset.mem_range.mp hk))] using hs

private theorem unitBlock_state (N k : ℕ) (hk : k ≤ N) :
    halfPoleSystem.dtTraj (unitBlock N) 0 k 0 = 2 * (1 - (1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [dtTraj_zero]
  | succ k ih =>
    have hlt : k < N := hk
    rw [dtTraj_succ, halfPoleSystem, ofMatrix_A_apply, ofMatrix_B_apply, one_mulVec,
      Pi.add_apply]
    change (∑ j : F, H 0 j * halfPoleSystem.dtTraj (unitBlock N) 0 k j) + _ = _
    rw [Fin.sum_univ_one, ih hlt.le, pow_succ]
    simp only [Matrix.of_apply, unitBlock, ite_eq_left hlt]
    ring

private theorem unitBlock_prefix (N k : ℕ) (hk : k ≤ N + 1) :
    4 * (k : ℝ) - 16 + 16 * (1 / 2 : ℝ) ^ k ≤
      ∑ j ∈ Finset.range k, ‖toLp 2 (halfPoleSystem.dtOutput (unitBlock N) 0 j)‖ ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk' : k ≤ N := Nat.le_of_succ_le_succ hk
    have hy : ‖toLp 2 (halfPoleSystem.dtOutput (unitBlock N) 0 k)‖ ^ 2 =
        (2 * (1 - (1 / 2 : ℝ) ^ k)) ^ 2 := by
      rw [euclidean_sq, dtOutput_apply, halfPoleSystem, ofMatrix_C_apply, ofMatrix_D_apply,
        one_mulVec, zero_mulVec, add_zero, dotProduct, Fin.sum_univ_one]
      rw [← halfPoleSystem, unitBlock_state N k hk', sq]
    rw [Finset.sum_range_succ, hy, Nat.cast_succ, pow_succ]
    nlinarith [ih (hk'.trans (Nat.le_succ N)), sq_nonneg ((1 / 2 : ℝ) ^ k)]

local notation "energy " v:max => ∑' k, ‖toLp 2 (v k)‖ ^ 2

/-- For the scalar system `halfPoleSystem` from the zero initial state, every proposed gain
`g` strictly below `2` fails on a finite block of ones (for `g < 0` this is immediate, since the
ratio is nonnegative). The ratio uses the
entire output, including the tail after the block. -/
public theorem half_pole_unitBlock_exceeds {g : ℝ} (hlt : g < 2) :
    ∃ N : ℕ, 0 < N ∧
      let u : ℕ → F → ℝ := fun k _ => if k < N then 1 else 0
      HasSum (fun k => ‖toLp 2 (u k)‖ ^ 2) (N : ℝ) ∧
        g < Real.sqrt (energy (halfPoleSystem.dtOutput u 0)) / Real.sqrt (N : ℝ) := by
  wlog hg : 0 ≤ g generalizing g
  · obtain ⟨N, hN, hs, hgt⟩ := this (by norm_num : (0 : ℝ) < 2) le_rfl
    exact ⟨N, hN, hs, (lt_of_not_ge hg).trans hgt⟩
  have hd : 0 < 4 - g ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 2 + g)]
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / (4 - g ^ 2))
  have hN' : (0 : ℝ) < N := (div_pos (by norm_num) hd).trans hN
  refine ⟨N, by exact_mod_cast hN', unitBlock_energy N, ?_⟩
  let y := halfPoleSystem.dtOutput (unitBlock N) 0
  have hs : Summable fun k => ‖toLp 2 (y k)‖ ^ 2 :=
    (discrete_time_l2_gain (.ofNat 2) (by norm_num) half_pole_certificate _
      (unitBlock_energy N).summable).1
  have hlow := (unitBlock_prefix N N (Nat.le_succ N)).trans
    (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have henergy : g ^ 2 * N < energy y := by
    nlinarith [(div_lt_iff₀ hd).mp hN, pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) N]
  change g < Real.sqrt (energy y) / Real.sqrt (N : ℝ)
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr hN')).mpr
  simpa [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg] using
    Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg g) hN'.le) henergy

/-- The supremum of the actual zero-state output/input ℓ² norm ratios over nonzero
finite-energy inputs to the scalar filter is exactly `2`. No maximizer is asserted. -/
public theorem half_pole_sharp_l2_gain :
    IsLUB {r : ℝ | ∃ u : ℕ → F → ℝ, Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) ∧
      0 < energy u ∧ r = Real.sqrt (energy (halfPoleSystem.dtOutput u 0)) /
        Real.sqrt (energy u)} 2 := by
  constructor
  · rintro r ⟨u, hu, hp, rfl⟩
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
      (discrete_time_l2_gain (.ofNat 2) (by norm_num) half_pole_certificate u hu).2
  · intro b hb
    by_contra! h
    obtain ⟨N, hN, hs, hgt⟩ := half_pole_unitBlock_exceeds h
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    have he : energy (unitBlock N) = N := hs.tsum_eq
    have hratio := hb (a := Real.sqrt (energy (halfPoleSystem.dtOutput (unitBlock N) 0)) /
        Real.sqrt (N : ℝ)) ⟨unitBlock N, hs.summable, he.symm ▸ hpos, by rw [he]⟩
    exact (not_lt_of_ge hratio) hgt

/-- On the unit circle the scalar transfer function `1 / (z - 1/2)` has maximum modulus
`2`. This frequency-domain maximum is not an ℓ² input witness. -/
public theorem half_pole_transfer_maximum :
    IsGreatest {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ r = ‖(z - 1 / 2)⁻¹‖} 2 := by
  constructor
  · refine ⟨1, norm_one, ?_⟩
    norm_num
  · rintro r ⟨z, hz, rfl⟩
    have h := norm_sub_norm_le z (1 / 2 : ℂ)
    rw [hz] at h
    norm_num at h
    rw [norm_inv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by norm_num; linarith)

/-- The discrete-time dissipation inequality and ℓ² gain certificate. For any realization
with `P` positive semidefinite, `0 ≤ γ` and `dissipationMatrix A B C D P γ` negative
semidefinite, the finite-horizon bound keeps both endpoint storage terms.
From zero state, every input satisfies the finite-horizon energy bound. If the input is
square-summable, so is the output and `‖y‖₂ ≤ γ ‖u‖₂`. For the scalar filter with pole
`1/2`, the displayed block matrix is nonpositive, `2` is the supremum of the finite-energy
gain ratios, and its transfer modulus attains its unit-circle maximum at `1`. The bundled
statement uses finite coordinate types in `Type`, including `Fin d` for every dimension `d`.
The component lemmas allow arbitrary universes. -/
public theorem discrete_time_dissipation_gain_certificate :
    (∀ {n m p : Type} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]
        {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
        {P : Matrix n n ℝ} {γ : ℝ},
      P.PosSemidef → 0 ≤ γ → (-(dissipationMatrix A B C D P γ)).PosSemidef →
      let s := ofMatrix A B C D
      (∀ (u : ℕ → m → ℝ) (x₀ : n → ℝ) (N : ℕ),
        ∑ k ∈ Finset.range N, ‖toLp 2 (s.dtOutput u x₀ k)‖ ^ 2 ≤
          γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2 + x₀ ⬝ᵥ (P *ᵥ x₀) -
            s.dtTraj u x₀ N ⬝ᵥ (P *ᵥ s.dtTraj u x₀ N)) ∧
      (∀ (u : ℕ → m → ℝ) (N : ℕ), ∑ k ∈ Finset.range N, ‖toLp 2 (s.dtOutput u 0 k)‖ ^ 2 ≤
        γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2) ∧
      (∀ (u : ℕ → m → ℝ), Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) →
        Summable (fun k => ‖toLp 2 (s.dtOutput u 0 k)‖ ^ 2) ∧
          Real.sqrt (energy (s.dtOutput u 0)) ≤ γ * Real.sqrt (energy u)) ∧
      (∀ u : ℓ²(ℕ, EuclideanSpace ℝ m), ∃ y : ℓ²(ℕ, EuclideanSpace ℝ p),
        (∀ k, ofLp (y k) = s.dtOutput (fun j => ofLp (u j)) 0 k) ∧ ‖y‖ ≤ γ * ‖u‖)) ∧
    M₂ = fromBlocks (-H) I₁ I₁ (-2) ∧ (-M₂).PosSemidef ∧
    IsLUB {r : ℝ | ∃ u : ℕ → F → ℝ, Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) ∧
      0 < energy u ∧ r = Real.sqrt (energy (halfPoleSystem.dtOutput u 0)) /
        Real.sqrt (energy u)} 2 ∧
    ‖((1 : ℂ) - 1 / 2)⁻¹‖ = 2 ∧
    IsGreatest {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ r = ‖(z - 1 / 2)⁻¹‖} 2 := by
  refine ⟨?_, half_pole_dissipationMatrix, half_pole_certificate, half_pole_sharp_l2_gain,
    by norm_num, half_pole_transfer_maximum⟩
  intro n m p _ _ _ _ A B C D P γ hP hγ hM
  exact ⟨discrete_time_dissipation_inequality hM, discrete_time_zero_state_energy hP hM,
    discrete_time_l2_gain hP hγ hM, discrete_time_hilbert_gain hP hγ hM⟩

end Scalar

end ControlTheory.StateSpaceCoeffs
