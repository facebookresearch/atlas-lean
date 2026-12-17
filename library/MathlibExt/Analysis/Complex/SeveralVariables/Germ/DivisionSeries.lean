/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeightedL1
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Division by `z₁ᵏ - L` for power series with a small weighted norm

We single out the first variable `z₁` of `ℂⁿ⁺¹ = ℂ × ℂⁿ` and view a power series in `n + 1`
variables as a power series in `z₁` whose coefficients are power series in the remaining `n`
variables `w` (Mathlib's `MvPowerSeries.finSuccEquiv`). In these terms we introduce

* the coefficients `z1Coeff Φ j` of `z₁ʲ`,
* the shift `shiftZ1 Φ k`, dividing by `z₁ᵏ` and discarding the terms of degree `< k` in `z₁`,
* the truncation `truncZ1 Φ k`, keeping exactly those terms, so that
  `Φ = z₁ᵏ shiftZ1 Φ k + truncZ1 Φ k`,
* the embedding `embedTail` of power series in `w` as power series in `(z₁, w)` (Mathlib's
  `MvPowerSeries.rename` along `Fin.succEmb n`),

and we estimate their weighted `ℓ¹` norms. For a polyradius `R` with positive entries and `Φ` of
finite norm, `‖shiftZ1 Φ k‖_R ≤ ‖Φ‖_R / R₀ ^ k`, where `R₀` is the radius in the `z₁`-direction.

The main result is the division step of the classical proof of the Weierstrass division theorem: for
a polyradius `R` with positive entries, if `L` has finite norm and `‖L‖_R < R₀ ^ k`, every `G` with
finite norm can be written as `G = Q (z₁ᵏ - L) + r` with `Q` and `r` of finite norm and `r` a
polynomial in `z₁` of degree `< k` (with coefficients power series in `w`), and such a decomposition
is unique. The quotient is the fixed point of the contraction `Q ↦ shiftZ1 (G + Q L) k`. We also
show how the norm of a series decreases when a polyradius with nonnegative entries is shrunk by a
factor in `[0, 1]` in the `z₁`-direction or in the `w`-directions, which is how the condition
`‖L‖_R < R₀ ^ k` is achieved in the division theorem.

## Main declarations

* `MathlibExt.SeveralComplexVariables.z1Coeff`, `shiftZ1`, `truncZ1`, `embedTail`.
* `MathlibExt.SeveralComplexVariables.l1Norm_shiftZ1_le`, `l1Norm_z1Coeff_le`, `l1Norm_truncZ1_le`
  and `l1Norm_embedTail`, with the corresponding `HasL1Bound` lemmas.
* `MathlibExt.SeveralComplexVariables.l1Norm_shrink_head_le` and `l1Norm_shrink_tail_le`.
* `MathlibExt.SeveralComplexVariables.exists_division_of_l1Norm_lt` and
  `MathlibExt.SeveralComplexVariables.eq_zero_of_mul_X_pow_sub_eq`: existence and uniqueness of
  division by `z₁ᵏ - L`.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Chapter 2, §1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology MvPowerSeries

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-! ### Coefficients in the first variable -/

/-- The coefficient of `z₁ʲ` of a power series in `(z₁, w) ∈ ℂ × ℂⁿ`, a power series in `w`. -/
def z1Coeff (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (j : ℕ) : MvPowerSeries (Fin n) ℂ :=
  PowerSeries.coeff j (finSuccEquiv ℂ n Φ)

@[simp]
theorem coeff_z1Coeff (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (j : ℕ) (x : Fin n →₀ ℕ) :
    coeff x (z1Coeff Φ j) = coeff (Finsupp.cons j x) Φ :=
  coeff_coeff_finSuccEquiv Φ

theorem ext_z1Coeff {Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ} (h : ∀ j, z1Coeff Φ j = z1Coeff Ψ j) :
    Φ = Ψ :=
  (finSuccEquiv ℂ n).injective (PowerSeries.ext h)

@[simp]
theorem z1Coeff_add (Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ) (j : ℕ) :
    z1Coeff (Φ + Ψ) j = z1Coeff Φ j + z1Coeff Ψ j := by
  simp [z1Coeff]

@[simp]
theorem z1Coeff_sub (Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ) (j : ℕ) :
    z1Coeff (Φ - Ψ) j = z1Coeff Φ j - z1Coeff Ψ j := by
  simp [z1Coeff]

@[simp]
theorem z1Coeff_zero (j : ℕ) : z1Coeff (0 : MvPowerSeries (Fin (n + 1)) ℂ) j = 0 := by
  simp [z1Coeff]

theorem z1Coeff_mul (Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ) (j : ℕ) :
    z1Coeff (Φ * Ψ) j = ∑ p ∈ Finset.antidiagonal j, z1Coeff Φ p.1 * z1Coeff Ψ p.2 := by
  rw [z1Coeff, map_mul, PowerSeries.coeff_mul]
  rfl

theorem z1Coeff_X_zero_pow (k j : ℕ) :
    z1Coeff ((X 0 : MvPowerSeries (Fin (n + 1)) ℂ) ^ k) j = if j = k then 1 else 0 := by
  rw [z1Coeff, map_pow, finSuccEquiv_X_zero, PowerSeries.coeff_X_pow]

/-- Power series in the last `n` variables, viewed as power series in all `n + 1` variables:
Mathlib's `MvPowerSeries.rename` along `Fin.succEmb n`, as a ring homomorphism. -/
def embedTail : MvPowerSeries (Fin n) ℂ →+* MvPowerSeries (Fin (n + 1)) ℂ :=
  (rename (Fin.succEmb n)).toRingHom

theorem embedTail_apply (a : MvPowerSeries (Fin n) ℂ) : embedTail a = rename (Fin.succEmb n) a :=
  rfl

private theorem zero_notMem_range_succEmb : (0 : Fin (n + 1)) ∉ Set.range (Fin.succEmb n) :=
  fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi

theorem coeff_embedTail (a : MvPowerSeries (Fin n) ℂ) (m : Fin (n + 1) →₀ ℕ) :
    coeff m (embedTail a) = if m 0 = 0 then coeff (Finsupp.tail m) a else 0 := by
  rw [embedTail_apply]
  split_ifs with h
  · have hm : m = Finsupp.embDomain (Fin.succEmb n) (Finsupp.tail m) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [h, Finsupp.embDomain_of_notMem_range _ _ _ zero_notMem_range_succEmb]
      · exact (Finsupp.embDomain_apply_self (Fin.succEmb n) (Finsupp.tail m) i).symm
    conv_lhs => rw [hm]
    exact coeff_embDomain_rename _ _ _
  · refine coeff_rename_eq_zero _ _ fun ⟨x, hx⟩ => h ?_
    rw [← hx, Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_succEmb]

theorem finSuccEquiv_embedTail (a : MvPowerSeries (Fin n) ℂ) :
    finSuccEquiv ℂ n (embedTail a) = PowerSeries.C a := by
  refine PowerSeries.ext fun j => MvPowerSeries.ext fun x => ?_
  rw [coeff_coeff_finSuccEquiv, coeff_embedTail, Finsupp.cons_zero, Finsupp.tail_cons,
    PowerSeries.coeff_C]
  split_ifs <;> simp

theorem z1Coeff_embedTail (a : MvPowerSeries (Fin n) ℂ) (j : ℕ) :
    z1Coeff (embedTail a) j = if j = 0 then a else 0 := by
  rw [z1Coeff, finSuccEquiv_embedTail, PowerSeries.coeff_C]

theorem z1Coeff_embedTail_mul (a : MvPowerSeries (Fin n) ℂ) (Φ : MvPowerSeries (Fin (n + 1)) ℂ)
    (j : ℕ) : z1Coeff (embedTail a * Φ) j = a * z1Coeff Φ j := by
  rw [z1Coeff, map_mul, finSuccEquiv_embedTail, PowerSeries.coeff_C_mul]
  rfl

@[simp]
theorem embedTail_C (c : ℂ) : embedTail (C c : MvPowerSeries (Fin n) ℂ) = C c :=
  rename_C _ c

/-- Divide by `z₁ᵏ`, discarding the terms of degree `< k` in `z₁`. -/
def shiftZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) : MvPowerSeries (Fin (n + 1)) ℂ :=
  (finSuccEquiv ℂ n).symm (PowerSeries.mk fun i => z1Coeff Φ (i + k))

/-- Keep the terms of degree `< k` in `z₁`. -/
def truncZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) : MvPowerSeries (Fin (n + 1)) ℂ :=
  (finSuccEquiv ℂ n).symm (PowerSeries.trunc k (finSuccEquiv ℂ n Φ) : PowerSeries _)

@[simp]
theorem z1Coeff_shiftZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k j : ℕ) :
    z1Coeff (shiftZ1 Φ k) j = z1Coeff Φ (j + k) := by
  simp [z1Coeff, shiftZ1]

theorem z1Coeff_truncZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k j : ℕ) :
    z1Coeff (truncZ1 Φ k) j = if j < k then z1Coeff Φ j else 0 := by
  rw [z1Coeff, truncZ1, AlgEquiv.apply_symm_apply, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  rfl

theorem eq_X_pow_mul_shiftZ1_add_truncZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) :
    Φ = X 0 ^ k * shiftZ1 Φ k + truncZ1 Φ k := by
  apply (finSuccEquiv ℂ n).injective
  rw [map_add, map_mul, map_pow, finSuccEquiv_X_zero, shiftZ1, truncZ1, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]
  exact PowerSeries.eq_X_pow_mul_shift_add_trunc k _

theorem shiftZ1_add (Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) :
    shiftZ1 (Φ + Ψ) k = shiftZ1 Φ k + shiftZ1 Ψ k :=
  ext_z1Coeff fun j => by simp

theorem shiftZ1_sub (Φ Ψ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) :
    shiftZ1 (Φ - Ψ) k = shiftZ1 Φ k - shiftZ1 Ψ k :=
  ext_z1Coeff fun j => by simp

theorem shiftZ1_mul_X_pow (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) :
    shiftZ1 (Φ * X 0 ^ k) k = Φ := by
  refine ext_z1Coeff fun j => ?_
  rw [z1Coeff_shiftZ1, z1Coeff, map_mul, map_pow, finSuccEquiv_X_zero, PowerSeries.coeff_mul_X_pow]
  rfl

theorem shiftZ1_eq_zero_of_z1Coeff_eq_zero {Φ : MvPowerSeries (Fin (n + 1)) ℂ} {k : ℕ}
    (h : ∀ j, k ≤ j → z1Coeff Φ j = 0) : shiftZ1 Φ k = 0 :=
  ext_z1Coeff fun j => by rw [z1Coeff_shiftZ1, h _ (Nat.le_add_left k j), z1Coeff_zero]

theorem coeff_shiftZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) (m : Fin (n + 1) →₀ ℕ) :
    coeff m (shiftZ1 Φ k) = coeff (Finsupp.cons (m 0 + k) (Finsupp.tail m)) Φ := by
  conv_lhs => rw [← Finsupp.cons_tail m]
  rw [← coeff_z1Coeff, z1Coeff_shiftZ1, coeff_z1Coeff]

theorem coeff_truncZ1 (Φ : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) (m : Fin (n + 1) →₀ ℕ) :
    coeff m (truncZ1 Φ k) = if m 0 < k then coeff m Φ else 0 := by
  conv_lhs => rw [← Finsupp.cons_tail m]
  rw [← coeff_z1Coeff, z1Coeff_truncZ1]
  split_ifs
  · rw [coeff_z1Coeff, Finsupp.cons_tail]
  · simp

/-! ### Weighted norms in the first variable -/

theorem polyradiusWeight_cons (R : Fin (n + 1) → ℝ) (j : ℕ) (x : Fin n →₀ ℕ) :
    polyradiusWeight R (Finsupp.cons j x) = R 0 ^ j * polyradiusWeight (Fin.tail R) x := by
  simp only [polyradiusWeight, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_succ]
  simp [Fin.tail]

theorem polyradiusWeight_eq_mul_tail (R : Fin (n + 1) → ℝ) (m : Fin (n + 1) →₀ ℕ) :
    polyradiusWeight R m = R 0 ^ m 0 * polyradiusWeight (Fin.tail R) (Finsupp.tail m) := by
  conv_lhs => rw [← Finsupp.cons_tail m]
  rw [polyradiusWeight_cons]

theorem polyradiusWeight_mul_const (θ : ℝ) {p : ℕ} (r : Fin p → ℝ) (m : Fin p →₀ ℕ) :
    polyradiusWeight (fun i => θ * r i) m = θ ^ m.degree * polyradiusWeight r m := by
  simp only [polyradiusWeight, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

/-- Comparison of weighted norms along an injective map of multi-indices. -/
private theorem hasL1Bound_and_l1Norm_le_of_injective {p q : ℕ} {Φ : MvPowerSeries (Fin p) ℂ}
    {Ψ : MvPowerSeries (Fin q) ℂ} {r : Fin p → ℝ} {s : Fin q → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, 0 ≤ s i) (hΦ : HasL1Bound r Φ) (e : (Fin q →₀ ℕ) → Fin p →₀ ℕ)
    (he : Function.Injective e) {K : ℝ} (hK : 0 ≤ K)
    (hterm : ∀ m, ‖coeff m Ψ‖ * polyradiusWeight s m ≤
      K * (‖coeff (e m) Φ‖ * polyradiusWeight r (e m))) :
    HasL1Bound s Ψ ∧ l1Norm s Ψ ≤ K * l1Norm r Φ := by
  have hnn : ∀ m, 0 ≤ ‖coeff m Φ‖ * polyradiusWeight r m := fun m =>
    mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg hr m)
  have hcomp : Summable fun m => ‖coeff (e m) Φ‖ * polyradiusWeight r (e m) :=
    Summable.comp_injective hΦ he
  have hΨ : HasL1Bound s Ψ := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg hs m)) hterm (hcomp.mul_left K)
  refine ⟨hΨ, (Summable.tsum_le_tsum hterm hΨ (hcomp.mul_left K)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hΦ hnn he) hK

private theorem hasL1Bound_and_l1Norm_z1Coeff {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (j : ℕ) :
    HasL1Bound (Fin.tail R) (z1Coeff Φ j) ∧
      l1Norm (Fin.tail R) (z1Coeff Φ j) ≤ (R 0 ^ j)⁻¹ * l1Norm R Φ := by
  refine hasL1Bound_and_l1Norm_le_of_injective (fun i => (hR i).le) (fun i => (hR _).le) hΦ
    (Finsupp.cons j) (Finsupp.cons_right_injective j) (inv_nonneg.2 (pow_nonneg (hR 0).le j))
    fun x => le_of_eq ?_
  rw [coeff_z1Coeff, polyradiusWeight_cons]
  field_simp [pow_ne_zero j (hR 0).ne']
  rfl

private theorem hasL1Bound_and_l1Norm_shiftZ1 {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    HasL1Bound R (shiftZ1 Φ k) ∧ l1Norm R (shiftZ1 Φ k) ≤ (R 0 ^ k)⁻¹ * l1Norm R Φ := by
  have he : Function.Injective fun m : Fin (n + 1) →₀ ℕ =>
      Finsupp.cons (m 0 + k) (Finsupp.tail m) := by
    intro m₁ m₂ h
    have h0 := congrArg (fun m : Fin (n + 1) →₀ ℕ => m 0) h
    have ht := congrArg Finsupp.tail h
    simp only [Finsupp.cons_zero, Nat.add_right_cancel_iff, Finsupp.tail_cons] at h0 ht
    rw [← Finsupp.cons_tail m₁, ← Finsupp.cons_tail m₂, h0, ht]
  refine hasL1Bound_and_l1Norm_le_of_injective (fun i => (hR i).le) (fun i => (hR i).le) hΦ _ he
    (inv_nonneg.2 (pow_nonneg (hR 0).le k)) fun m => le_of_eq ?_
  rw [coeff_shiftZ1, polyradiusWeight_eq_mul_tail R m, polyradiusWeight_cons, pow_add]
  field_simp [pow_ne_zero k (hR 0).ne']

private theorem hasL1Bound_and_l1Norm_truncZ1 {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    HasL1Bound R (truncZ1 Φ k) ∧ l1Norm R (truncZ1 Φ k) ≤ l1Norm R Φ := by
  have h := hasL1Bound_and_l1Norm_le_of_injective (Ψ := truncZ1 Φ k) (fun i => (hR i).le)
    (fun i => (hR i).le) hΦ id Function.injective_id zero_le_one fun m => by
      rw [coeff_truncZ1, one_mul, id]
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _) (polyradiusWeight_nonneg (fun i => (hR i).le) m)
  rwa [one_mul] at h

theorem HasL1Bound.z1Coeff {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (j : ℕ) :
    HasL1Bound (Fin.tail R) (z1Coeff Φ j) :=
  (hasL1Bound_and_l1Norm_z1Coeff hR hΦ j).1

/-- For a polyradius `R` with positive entries and `Φ` of finite weighted norm for `R`, the
coefficient of `z₁ʲ` has weighted norm at most `(R₀ ^ j)⁻¹` times that of `Φ`, for the polyradius
`Fin.tail R` of the remaining variables. -/
theorem l1Norm_z1Coeff_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (j : ℕ) :
    l1Norm (Fin.tail R) (z1Coeff Φ j) ≤ (R 0 ^ j)⁻¹ * l1Norm R Φ :=
  (hasL1Bound_and_l1Norm_z1Coeff hR hΦ j).2

theorem HasL1Bound.shiftZ1 {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    HasL1Bound R (shiftZ1 Φ k) :=
  (hasL1Bound_and_l1Norm_shiftZ1 hR hΦ k).1

/-- For a polyradius `R` with positive entries and `Φ` of finite weighted norm for `R`, the shift by
`z₁ᵏ` satisfies `‖shiftZ1 Φ k‖_R ≤ (R₀ ^ k)⁻¹ ‖Φ‖_R`. -/
theorem l1Norm_shiftZ1_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    l1Norm R (shiftZ1 Φ k) ≤ (R 0 ^ k)⁻¹ * l1Norm R Φ :=
  (hasL1Bound_and_l1Norm_shiftZ1 hR hΦ k).2

theorem HasL1Bound.truncZ1 {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    HasL1Bound R (truncZ1 Φ k) :=
  (hasL1Bound_and_l1Norm_truncZ1 hR hΦ k).1

theorem l1Norm_truncZ1_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (k : ℕ) :
    l1Norm R (truncZ1 Φ k) ≤ l1Norm R Φ :=
  (hasL1Bound_and_l1Norm_truncZ1 hR hΦ k).2

/-- The weighted term `‖coeff m (embedTail a)‖ * polyradiusWeight R m` vanishes for every
multi-index `m` that is not of the form `Finsupp.cons 0 x`. -/
private theorem norm_coeff_embedTail_mul_eq_zero (R : Fin (n + 1) → ℝ)
    (a : MvPowerSeries (Fin n) ℂ) :
    ∀ m ∉ Set.range (Finsupp.cons 0 : (Fin n →₀ ℕ) → Fin (n + 1) →₀ ℕ),
      ‖coeff m (embedTail a)‖ * polyradiusWeight R m = 0 := by
  intro m hm
  rw [coeff_embedTail, ite_eq_right fun h => hm ⟨Finsupp.tail m, by rw [← h, Finsupp.cons_tail]⟩,
    norm_zero, zero_mul]

theorem hasL1Bound_embedTail_iff {R : Fin (n + 1) → ℝ} {a : MvPowerSeries (Fin n) ℂ} :
    HasL1Bound R (embedTail a) ↔ HasL1Bound (Fin.tail R) a := by
  rw [HasL1Bound, ← (Finsupp.cons_right_injective 0).summable_iff
    (norm_coeff_embedTail_mul_eq_zero R a)]
  simp [HasL1Bound, Function.comp_def, coeff_embedTail, polyradiusWeight_cons]

@[simp]
theorem l1Norm_embedTail (R : Fin (n + 1) → ℝ) (a : MvPowerSeries (Fin n) ℂ) :
    l1Norm R (embedTail a) = l1Norm (Fin.tail R) a := by
  rw [l1Norm, l1Norm, ← (Finsupp.cons_right_injective 0).tsum_eq
    (Function.support_subset_iff'.2 (norm_coeff_embedTail_mul_eq_zero R a))]
  exact tsum_congr fun x => by simp [coeff_embedTail, polyradiusWeight_cons]

theorem hasL1Bound_X_zero_pow (R : Fin (n + 1) → ℝ) (k : ℕ) :
    HasL1Bound R ((X 0 : MvPowerSeries (Fin (n + 1)) ℂ) ^ k) :=
  hasL1Bound_of_finite_support (s := {Finsupp.single 0 k})
    (fun m hm => by rw [coeff_X_pow, ite_eq_right (by simpa using hm)]) R

/-! ### Shrinking the polyradius -/

private theorem hasL1Bound_and_l1Norm_shrink_tail {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsupp : ∀ m, coeff m Φ ≠ 0 → Finsupp.tail m ≠ 0) :
    HasL1Bound (Fin.cons (R 0) fun i => θ * R i.succ) Φ ∧
      l1Norm (Fin.cons (R 0) fun i => θ * R i.succ) Φ ≤ θ * l1Norm R Φ := by
  refine l1Norm_le_of_polyradiusWeight_le (fun i => Fin.cases (hR 0) (fun j =>
    mul_nonneg hθ0 (hR _)) i) hΦ fun m hm => ?_
  rw [polyradiusWeight_eq_mul_tail, polyradiusWeight_eq_mul_tail R m]
  simp only [Fin.cons_zero]
  rw [show Fin.tail (Fin.cons (R 0) fun i => θ * R i.succ : Fin (n + 1) → ℝ) =
    fun i => θ * Fin.tail R i from rfl, polyradiusWeight_mul_const]
  have hdeg : 1 ≤ (Finsupp.tail m).degree := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
    exact hsupp m hm
  have hpow : θ ^ (Finsupp.tail m).degree ≤ θ := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hdeg
    rw [ht, pow_add, pow_one]
    exact mul_le_of_le_one_right hθ0 (pow_le_one₀ hθ0 hθ1)
  have hw := polyradiusWeight_nonneg (fun i => hR (Fin.succ i)) (Finsupp.tail m)
  calc R 0 ^ m 0 * (θ ^ (Finsupp.tail m).degree * polyradiusWeight (Fin.tail R) (Finsupp.tail m))
      ≤ R 0 ^ m 0 * (θ * polyradiusWeight (Fin.tail R) (Finsupp.tail m)) := by
        gcongr
        exact pow_nonneg (hR 0) _
    _ = θ * (R 0 ^ m 0 * polyradiusWeight (Fin.tail R) (Finsupp.tail m)) := by ring

private theorem hasL1Bound_and_l1Norm_shrink_head {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {s : ℕ} (hsupp : ∀ m, coeff m Φ ≠ 0 → s ≤ m 0) :
    HasL1Bound (Fin.cons (σ * R 0) (Fin.tail R)) Φ ∧
      l1Norm (Fin.cons (σ * R 0) (Fin.tail R)) Φ ≤ σ ^ s * l1Norm R Φ := by
  refine l1Norm_le_of_polyradiusWeight_le (fun i => Fin.cases (mul_nonneg hσ0 (hR 0))
    (fun j => hR _) i) hΦ fun m hm => ?_
  rw [polyradiusWeight_eq_mul_tail, polyradiusWeight_eq_mul_tail R m]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hpow : σ ^ m 0 ≤ σ ^ s := pow_le_pow_of_le_one hσ0 hσ1 (hsupp m hm)
  have hw := polyradiusWeight_nonneg (fun i => hR (Fin.succ i)) (Finsupp.tail m)
  calc (σ * R 0) ^ m 0 * polyradiusWeight (Fin.tail R) (Finsupp.tail m)
      = σ ^ m 0 * (R 0 ^ m 0 * polyradiusWeight (Fin.tail R) (Finsupp.tail m)) := by
        rw [mul_pow]; ring
    _ ≤ σ ^ s * (R 0 ^ m 0 * polyradiusWeight (Fin.tail R) (Finsupp.tail m)) := by
        gcongr
        exact mul_nonneg (pow_nonneg (hR 0) _) hw

theorem hasL1Bound_shrink_tail {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsupp : ∀ m, coeff m Φ ≠ 0 → Finsupp.tail m ≠ 0) :
    HasL1Bound (Fin.cons (R 0) fun i => θ * R i.succ) Φ :=
  (hasL1Bound_and_l1Norm_shrink_tail hR hΦ hθ0 hθ1 hsupp).1

/-- For a polyradius `R` with nonnegative entries and `θ ∈ [0, 1]`, shrinking `R` by the factor `θ`
in the `w`-directions multiplies the norm by at most `θ`, for a series of finite norm for `R` with
no terms that are pure powers of `z₁`. -/
theorem l1Norm_shrink_tail_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsupp : ∀ m, coeff m Φ ≠ 0 → Finsupp.tail m ≠ 0) :
    l1Norm (Fin.cons (R 0) fun i => θ * R i.succ) Φ ≤ θ * l1Norm R Φ :=
  (hasL1Bound_and_l1Norm_shrink_tail hR hΦ hθ0 hθ1 hsupp).2

theorem hasL1Bound_shrink_head {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {s : ℕ} (hsupp : ∀ m, coeff m Φ ≠ 0 → s ≤ m 0) :
    HasL1Bound (Fin.cons (σ * R 0) (Fin.tail R)) Φ :=
  (hasL1Bound_and_l1Norm_shrink_head hR hΦ hσ0 hσ1 hsupp).1

/-- For a polyradius `R` with nonnegative entries and `σ ∈ [0, 1]`, shrinking `R` by the factor `σ`
in the `z₁`-direction multiplies the norm by at most `σ ^ s`, for a series of finite norm for `R`
whose terms all have degree at least `s` in `z₁`. -/
theorem l1Norm_shrink_head_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 ≤ R i)
    {Φ : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {s : ℕ} (hsupp : ∀ m, coeff m Φ ≠ 0 → s ≤ m 0) :
    l1Norm (Fin.cons (σ * R 0) (Fin.tail R)) Φ ≤ σ ^ s * l1Norm R Φ :=
  (hasL1Bound_and_l1Norm_shrink_head hR hΦ hσ0 hσ1 hsupp).2

/-! ### Division by `z₁ᵏ - L` -/

/-- The iteration `Q ↦ shiftZ1 (G + Q L) k`, started at `0`. -/
private def divSeq (G L : MvPowerSeries (Fin (n + 1)) ℂ) (k : ℕ) :
    ℕ → MvPowerSeries (Fin (n + 1)) ℂ
  | 0 => 0
  | t + 1 => shiftZ1 (G + divSeq G L k t * L) k

/-- For a polyradius `R` with positive entries and `Φ`, `L` of finite weighted norm for `R`, the
contraction estimate `‖shiftZ1 (Φ L) k‖_R ≤ (R₀ ^ k)⁻¹ ‖L‖_R ‖Φ‖_R`. -/
private theorem l1Norm_shiftZ1_mul_le {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i)
    {Φ L : MvPowerSeries (Fin (n + 1)) ℂ} (hΦ : HasL1Bound R Φ) (hL : HasL1Bound R L) (k : ℕ) :
    l1Norm R (shiftZ1 (Φ * L) k) ≤ (R 0 ^ k)⁻¹ * l1Norm R L * l1Norm R Φ := by
  have hr0 : ∀ i, 0 ≤ R i := fun i => (hR i).le
  refine (l1Norm_shiftZ1_le hR (hΦ.mul hr0 hL) k).trans ?_
  rw [mul_assoc, mul_comm (l1Norm R L)]
  exact mul_le_mul_of_nonneg_left (l1Norm_mul_le hr0 hΦ hL) (inv_nonneg.2 (pow_pos (hR 0) k).le)

/-- **Division by `z₁ᵏ - L`.** For a polyradius `R` with positive entries, if `L` has finite norm
and `‖L‖_R < R₀ ^ k`, every `G` of finite norm can be written as `G = Q (z₁ᵏ - L) + r` with `Q` and
`r` of finite norm and `r` of degree `< k` in `z₁`. -/
theorem exists_division_of_l1Norm_lt {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i) {k : ℕ}
    {G L : MvPowerSeries (Fin (n + 1)) ℂ} (hG : HasL1Bound R G) (hL : HasL1Bound R L)
    (hsmall : l1Norm R L < R 0 ^ k) :
    ∃ Q r : MvPowerSeries (Fin (n + 1)) ℂ, HasL1Bound R Q ∧ HasL1Bound R r ∧
      (∀ j, k ≤ j → z1Coeff r j = 0) ∧ G = Q * (X 0 ^ k - L) + r := by
  have hr0 : ∀ i, 0 ≤ R i := fun i => (hR i).le
  set ρ : ℝ := R 0 ^ k
  have hρ : 0 < ρ := pow_pos (hR 0) k
  set θ : ℝ := ρ⁻¹ * l1Norm R L
  set C : ℝ := ρ⁻¹ * l1Norm R G
  have hθ0 : 0 ≤ θ := mul_nonneg (inv_nonneg.2 hρ.le) (l1Norm_nonneg hr0 L)
  have hθ1 : θ < 1 := (inv_mul_lt_one₀ hρ).2 hsmall
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.2 hρ.le) (l1Norm_nonneg hr0 G)
  set u := divSeq G L k
  have hu : ∀ t, HasL1Bound R (u t) := by
    intro t
    induction t with
    | zero => exact hasL1Bound_zero R
    | succ t ih => exact (HasL1Bound.shiftZ1 hR (hG.add hr0 (ih.mul hr0 hL)) k)
  have hdiff : ∀ t, l1Norm R (u (t + 1) - u t) ≤ C * θ ^ t := by
    intro t
    induction t with
    | zero =>
      simpa [u, divSeq] using (l1Norm_shiftZ1_le hR hG k)
    | succ t ih =>
      have hstep : u (t + 2) - u (t + 1) = shiftZ1 ((u (t + 1) - u t) * L) k := by
        simp only [u, divSeq]
        rw [← shiftZ1_sub]
        congr 1
        ring
      rw [hstep]
      refine (l1Norm_shiftZ1_mul_le hR ((hu (t + 1)).sub hr0 (hu t)) hL k).trans ?_
      calc θ * l1Norm R (u (t + 1) - u t) ≤ θ * (C * θ ^ t) :=
            mul_le_mul_of_nonneg_left ih hθ0
        _ = C * θ ^ (t + 1) := by ring
  obtain ⟨Q, hQ, hQu⟩ := exists_l1Limit_of_geometric hR u hu hθ1 hdiff
  -- `Q` is a fixed point of the iteration
  have hD : HasL1Bound R (Q - shiftZ1 (G + Q * L) k) :=
    hQ.sub hr0 (HasL1Bound.shiftZ1 hR (hG.add hr0 (hQ.mul hr0 hL)) k)
  have hbound : ∀ t, l1Norm R (Q - shiftZ1 (G + Q * L) k) ≤ (2 * C / (1 - θ)) * θ ^ t := by
    intro t
    have hdecomp : Q - shiftZ1 (G + Q * L) k =
        (Q - u (t + 1)) + shiftZ1 ((u t - Q) * L) k := by
      have hut : u (t + 1) = shiftZ1 (G + u t * L) k := rfl
      have hS : shiftZ1 ((u t - Q) * L) k =
          shiftZ1 (G + u t * L) k - shiftZ1 (G + Q * L) k := by
        rw [← shiftZ1_sub]
        congr 1
        ring
      rw [hut, hS]
      abel
    have h1 := (hQu (t + 1)).2
    have h2 : l1Norm R (u t - Q) ≤ C * θ ^ t / (1 - θ) := by
      rw [← l1Norm_neg, neg_sub]
      exact (hQu t).2
    have h1θ : 0 < 1 - θ := by linarith
    rw [hdecomp]
    refine (l1Norm_add_le hr0 (hQu (t + 1)).1
      (HasL1Bound.shiftZ1 hR (((hu t).sub hr0 hQ).mul hr0 hL) k)).trans ?_
    calc l1Norm R (Q - u (t + 1)) + l1Norm R (shiftZ1 ((u t - Q) * L) k)
        ≤ C * θ ^ (t + 1) / (1 - θ) + θ * (C * θ ^ t / (1 - θ)) :=
          add_le_add h1 ((l1Norm_shiftZ1_mul_le hR ((hu t).sub hr0 hQ) hL k).trans
            (mul_le_mul_of_nonneg_left h2 hθ0))
      _ = 2 * C / (1 - θ) * θ ^ (t + 1) := by field_simp; ring
      _ ≤ 2 * C / (1 - θ) * θ ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le (Nat.le_succ t))
            (div_nonneg (by linarith) h1θ.le)
  have hlim : Tendsto (fun t : ℕ => 2 * C / (1 - θ) * θ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (2 * C / (1 - θ))
  have hfix : Q = shiftZ1 (G + Q * L) k := by
    have h0 : l1Norm R (Q - shiftZ1 (G + Q * L) k) ≤ 0 := ge_of_tendsto' hlim hbound
    exact sub_eq_zero.1 ((l1Norm_eq_zero_iff hR hD).1
      (le_antisymm h0 (l1Norm_nonneg hr0 _)))
  refine ⟨Q, truncZ1 (G + Q * L) k, hQ,
    (HasL1Bound.truncZ1 hR (hG.add hr0 (hQ.mul hr0 hL)) k),
    fun j hj => by rw [z1Coeff_truncZ1, ite_eq_right (not_lt.2 hj)], ?_⟩
  have h := eq_X_pow_mul_shiftZ1_add_truncZ1 (G + Q * L) k
  rw [← hfix] at h
  linear_combination h

/-- **Uniqueness of division by `z₁ᵏ - L`.** For a polyradius `R` with positive entries, if `L` has
finite norm and `‖L‖_R < R₀ ^ k`, `A` has finite norm and `A (z₁ᵏ - L)` has degree `< k` in `z₁`,
then `A = 0`. -/
theorem eq_zero_of_mul_X_pow_sub_eq {R : Fin (n + 1) → ℝ} (hR : ∀ i, 0 < R i) {k : ℕ}
    {L A B : MvPowerSeries (Fin (n + 1)) ℂ} (hL : HasL1Bound R L) (hsmall : l1Norm R L < R 0 ^ k)
    (hA : HasL1Bound R A) (hB : ∀ j, k ≤ j → z1Coeff B j = 0) (h : A * (X 0 ^ k - L) = B) :
    A = 0 := by
  have hr0 : ∀ i, 0 ≤ R i := fun i => (hR i).le
  have hρ : 0 < R 0 ^ k := pow_pos (hR 0) k
  have hfix : A = shiftZ1 (A * L) k := by
    have h1 : A * X 0 ^ k = B + A * L := by linear_combination h
    have h2 := congrArg (fun Φ => shiftZ1 Φ k) h1
    simp only [shiftZ1_mul_X_pow, shiftZ1_add, shiftZ1_eq_zero_of_z1Coeff_eq_zero hB,
      zero_add] at h2
    exact h2
  have hle : l1Norm R A ≤ (R 0 ^ k)⁻¹ * l1Norm R L * l1Norm R A :=
    (congrArg (l1Norm R) hfix).le.trans (l1Norm_shiftZ1_mul_le hR hA hL k)
  have hθ : (R 0 ^ k)⁻¹ * l1Norm R L < 1 := (inv_mul_lt_one₀ hρ).2 hsmall
  have hzero : l1Norm R A = 0 := by
    by_contra hne
    have hpos : 0 < l1Norm R A := lt_of_le_of_ne (l1Norm_nonneg hr0 A) (Ne.symm hne)
    nlinarith
  exact (l1Norm_eq_zero_iff hR hA).1 hzero

end MathlibExt.SeveralComplexVariables
