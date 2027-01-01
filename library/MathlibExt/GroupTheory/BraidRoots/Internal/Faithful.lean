/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Action
public import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Faithfulness
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The action of the braid group on the free group is faithful

The main result is `act_injective`, a theorem of E. Artin. It is obtained here from the faithfulness
of the Lawrence–Krammer representation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup CoxeterMatrix.ArtinGroup.Internal

noncomputable section

/-- The field of rational functions over the reals. -/
private abbrev KK := RatFunc ℝ

/-- The parameter `q = 1 / 2` in the field. -/
private def qq : KK := RatFunc.C (1 / 2 : ℝ)

/-- The parameter `t` in the field. -/
private def tt : KK := RatFunc.X

/-- The Lawrence–Krammer representation at `q = 1 / 2`, acting on column vectors. -/
private def LK (N : ℕ) : BraidGroup N →* Module.End KK (LawrenceKrammerIndex N → KK) :=
  (Matrix.toLinAlgEquiv' : Matrix (LawrenceKrammerIndex N) (LawrenceKrammerIndex N) KK ≃ₐ[KK]
      _).toRingEquiv.toMonoidHom.comp
    ((Units.coeHom _).comp (lawrenceKrammerMatrix N (1 / 2) (by norm_num)))

private theorem LK_injective (N : ℕ) : Function.Injective (LK N) := by
  intro a b h
  have h₁ := (Matrix.toLinAlgEquiv' :
    Matrix (LawrenceKrammerIndex N) (LawrenceKrammerIndex N) KK ≃ₐ[KK]
      _).injective h
  exact lawrenceKrammerMatrix_injective N (1 / 2) (by norm_num) (by norm_num) (Units.ext h₁)

local notation "vv" => lawrenceKrammerVector (R := KK)

private theorem vv_single {N : ℕ} (p : LawrenceKrammerIndex N) :
    vv N p.1.1.val p.1.2.val = Pi.single p (1 : KK) := by
  ext r; simp [lawrenceKrammerVector, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

private theorem LK_vv {N k i j : ℕ} (hk : k < N - 1) (hij : i < j) (hj : j < N) :
    LK N (sg N k) (vv N i j) = lawrenceKrammerColumn N qq tt k i j := by
  let p : LawrenceKrammerIndex N := ⟨(⟨i, hij.trans hj⟩, ⟨j, hj⟩), hij⟩
  have e : vv N i j = Pi.single p (1 : KK) := vv_single p
  rw [e, sg, standardGenerator, dite_eq_left hk]
  change Matrix.toLin' _ _ = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext r
  exact lawrenceKrammerMatrix_of_apply N (1 / 2) (by norm_num) ⟨k, hk⟩ r p

private theorem lin_ext {N : ℕ} {M : Type*} [AddCommMonoid M] [Module KK M]
    {f g : (LawrenceKrammerIndex N → KK) →ₗ[KK] M}
    (h : ∀ i j, i < j → j < N → f (vv N i j) = g (vv N i j)) : f = g := by
  apply LinearMap.pi_ext'
  intro p
  ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
  rw [← vv_single]
  exact h _ _ p.2 p.1.2.isLt

/-- For the prescribed columns of generator `k` with `k + 1 < N` over a commutative ring,
`(f - 1)(f + q)` sends each basis vector `i < j < N` to a multiple of the `(k, k + 1)` vector. -/
private theorem rank_one {R : Type*} [CommRing R] (q t : R) {N k : ℕ} (hk : k + 1 < N)
    (f : (LawrenceKrammerIndex N → R) →ₗ[R] LawrenceKrammerIndex N → R)
    (hf : ∀ i j, i < j → j < N →
      f (lawrenceKrammerVector N i j) = lawrenceKrammerColumn N q t k i j)
    {i j : ℕ} (hij : i < j) (hj : j < N) :
    ∃ c : R, f (f (lawrenceKrammerVector N i j)) + (q - 1) • f (lawrenceKrammerVector N i j) -
      q • lawrenceKrammerVector N i j = c • lawrenceKrammerVector N k (k + 1) := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ → LawrenceKrammerIndex N → R, v = lawrenceKrammerVector N :=
    ⟨_, rfl⟩
  simp only [lawrenceKrammerColumn, ← hv] at hf ⊢
  clear hv
  have h₁ : i < k ∨ i = k ∨ i = k + 1 ∨ k + 1 < i := by omega
  have h₂ : j < k ∨ j = k ∨ j = k + 1 ∨ k + 1 < j := by omega
  have A₀ : f (v k (k + 1)) = (t * q ^ 2) • v k (k + 1) := by
    rw [hf _ _ (by omega) hk, ite_eq_left ⟨rfl, rfl⟩]
  have A₁ : ∀ i < k, f (v i k) = (1 - q) • v i k + q • v i (k + 1) := by
    intro i hi
    rw [hf _ _ hi (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have A₂ : ∀ i < k, f (v i (k + 1)) = v i k + (t * q ^ (k - i + 1) * (q - 1)) • v k (k + 1) := by
    intro i hi
    rw [hf _ _ (by omega) hk, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨rfl, hi⟩]
  have A₃ : ∀ j, k + 1 < j → j < N → f (v k j) = (t * q * (q - 1)) • v k (k + 1) +
    q • v (k + 1) j := by
    intro j h h'
    rw [hf _ _ (by omega) h', ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have A₄ : ∀ j, k + 1 < j → j < N → f (v (k + 1) j) = v k j + (1 - q) • v (k + 1) j := by
    intro j h h'
    rw [hf _ _ (by omega) h', ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have A₅ : ∀ i j, i < k → k + 1 < j → j < N →
      f (v i j) = v i j + (t * q ^ (k - i) * (q - 1) ^ 2) • v k (k + 1) := by
    intro i j h h' h''
    rw [hf _ _ (by omega) h'', ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨h, h'⟩]
  have A₆ : ∀ i j, i < j → j < N → (j < k ∨ k + 1 < i) → f (v i j) = v i j := by
    intro i j h h' h''
    rw [hf _ _ h h', ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rcases h₁ with h₁ | rfl | rfl | h₁
  · rcases h₂ with h₂ | rfl | rfl | h₂
    · exact ⟨0, by rw [A₆ i j hij hj (Or.inl h₂), A₆ i j hij hj (Or.inl h₂)]; module⟩
    · exact ⟨q * (t * q ^ (j - i + 1) * (q - 1)), by
        rw [A₁ i h₁, map_add, map_smul, map_smul, A₁ i h₁, A₂ i h₁]; module⟩
    · exact ⟨(t * q ^ (k - i + 1) * (q - 1)) * (t * q ^ 2 + q - 1), by
        rw [A₂ i h₁, map_add, map_smul, A₁ i h₁, A₀]; module⟩
    · exact ⟨(t * q ^ (k - i) * (q - 1) ^ 2) * (t * q ^ 2 + q), by
        rw [A₅ i j h₁ h₂ hj, map_add, map_smul, A₅ i j h₁ h₂ hj, A₀]; module⟩
  · rcases h₂ with h₂ | rfl | rfl | h₂
    · omega
    · omega
    · exact ⟨(t * q ^ 2 - 1) * (t * q ^ 2 + q), by rw [A₀, map_smul, A₀]; module⟩
    · exact ⟨(t * q * (q - 1)) * (t * q ^ 2 + q - 1), by
        rw [A₃ j h₂ hj, map_add, map_smul, map_smul, A₀, A₄ j h₂ hj]; module⟩
  · rcases h₂ with h₂ | rfl | rfl | h₂
    · omega
    · omega
    · omega
    · exact ⟨t * q * (q - 1), by
        rw [A₄ j h₂ hj, map_add, map_smul, A₃ j h₂ hj, A₄ j h₂ hj]; module⟩
  · exact ⟨0, by rw [A₆ i j hij hj (Or.inr h₁), A₆ i j hij hj (Or.inr h₁)]; module⟩

private theorem qq_ne_zero : qq ≠ 0 := by
  rw [qq, Ne, map_eq_zero]; norm_num

private theorem qq_ne_one : qq ≠ 1 := by
  rw [qq, ← map_one RatFunc.C, Ne, RatFunc.C_injective.eq_iff]; norm_num

private theorem tt_ne_C (c : ℝ) : tt ≠ RatFunc.C c := by
  intro h
  have h₁ : (algebraMap (Polynomial ℝ) (RatFunc ℝ)) Polynomial.X =
      (algebraMap (Polynomial ℝ) (RatFunc ℝ)) (Polynomial.C c) := by
    rw [RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective ℝ h₁)

/-- The eigenvalue `tt * qq ^ 2` differs from every real constant. -/
private theorem ev_ne_C (c : ℝ) : tt * qq ^ 2 ≠ RatFunc.C c := by
  intro h
  apply tt_ne_C (4 * c)
  have h₁ : qq ^ 2 = RatFunc.C (1 / 4 : ℝ) := by rw [qq, ← map_pow]; norm_num
  have h₂ : RatFunc.C (4 : ℝ) * RatFunc.C (1 / 4 : ℝ) = (1 : KK) := by
    rw [← map_mul]; norm_num
  rw [map_mul, ← h, h₁]
  linear_combination (-tt) * h₂

/-- In an algebra over a commutative ring, if `M³ = xM² - yM + z` and `B` commutes with `M²`, then
`x * y - z` annihilates the commutator of `B` and `M`. -/
private theorem comm_cubic {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (B M : A) (x y z : R)
    (hc : M * M * M = x • (M * M) - y • M + z • 1) (h : B * (M * M) = M * M * B) :
    (x * y - z) • (B * M - M * B) = 0 := by
  have h₁ : (B * M - M * B) * (M * M) + y • (B * M - M * B) = 0 := by
    have e₁ : (B * M - M * B) * (M * M) = B * (M * M * M) - M * M * M * B := by
      have : M * B * (M * M) = M * M * M * B := by rw [mul_assoc, h]; simp only [mul_assoc]
      rw [sub_mul, this]; simp only [mul_assoc]
    rw [e₁, hc]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      h]
    module
  have h₂ : ((B * M - M * B) * (M * M) + y • (B * M - M * B)) * (x • 1 - M) = 0 := by
    rw [h₁, zero_mul]
  have h₃ : ((B * M - M * B) * (M * M) + y • (B * M - M * B)) * (x • 1 - M) =
      (B * M - M * B) * (x • (M * M) - y • M - M * M * M + (x * y) • 1) := by
    generalize B * M - M * B = K
    simp only [mul_add, mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      ← mul_assoc]
    module
  have h₄ : x • (M * M) - y • M - M * M * M + (x * y) • 1 = (x * y - z) • (1 : A) := by
    rw [hc]; module
  rw [h₃, h₄, mul_smul_comm, mul_one] at h₂
  exact h₂

/-- For `k < N - 1`, a linear map commuting with the square of `LK N (sg N k)` commutes with that
operator. -/
private theorem comm_of_comm_sq {N k : ℕ} (hk : k < N - 1)
    (B : Module.End KK (LawrenceKrammerIndex N → KK))
    (h : B * LK N (sg N k) ^ 2 = LK N (sg N k) ^ 2 * B) :
    B * LK N (sg N k) = LK N (sg N k) * B := by
  set M := LK N (sg N k) with hM
  set a : KK := tt * qq ^ 2 with ha
  have hv0 : M (vv N k (k + 1)) = a • vv N k (k + 1) := by
    rw [hM, LK_vv hk (by omega) (by omega), lawrenceKrammerColumn, ite_eq_left ⟨rfl, rfl⟩]
  -- the cubic relation, in the form `(M² + e₂)(e₁ - M) = P`
  have cub : M * M * M = (a + 1 - qq) • (M * M) - (a - a * qq - qq) • M + (-a * qq) • 1 := by
    apply lin_ext
    intro i j hij hj
    obtain ⟨c, hc⟩ := rank_one qq tt (N := N) (k := k) (by omega) M
      (fun i j h h' => LK_vv hk h h') hij hj
    have h₁ := congrArg (fun x => M x - a • x) hc
    simp only [map_add, map_sub, map_smul, hv0] at h₁
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    have h₂ : c • a • vv N k (k + 1) - a • c • vv N k (k + 1) = 0 := by
      rw [smul_comm, sub_self]
    rw [h₂] at h₁
    rw [← sub_eq_zero, ← h₁]
    ext r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h₁ := comm_cubic B M _ _ _ cub (by simpa only [pow_two] using h)
  have h₃ : (a + 1 - qq) * (a - a * qq - qq) - (-a * qq) ≠ 0 := by
    have e : (a + 1 - qq) * (a - a * qq - qq) - (-a * qq) = (a + 1) * (a - qq) * (1 - qq) := by ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.mpr qq_ne_one.symm)
    · intro h; apply ev_ne_C (-1)
      rw [map_neg, map_one]; linear_combination h
    · intro h; apply ev_ne_C (1 / 2)
      change _ = qq; linear_combination h
  have h₄ := (smul_eq_zero.mp h₁).resolve_left h₃
  exact sub_eq_zero.mp h₄

/-! ### One more strand -/

/-- The homomorphism adding a strand on the right. -/
private def inc (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  braidLift (fun i => sg (n + 1) i.val)
    (by intro i j h; have := j.isLt; rw [← h]; exact sg_braid (n + 1) i.val (by omega))
    (by intro i j h; exact sg_far (n + 1) i.val j.val h)

private theorem inc_sg {n k : ℕ} (hk : k < n - 1) : inc n (sg n k) = sg (n + 1) k :=
    braidLift_sg _ _ _ hk

/-- For `m ≤ n`, the product of the last `m` generators on `n + 1` strands. -/
private def VV (n : ℕ) : ℕ → BraidGroup (n + 1)
  | 0 => 1
  | m + 1 => sg (n + 1) (n - 1 - m) * VV n m

private theorem VV_far {n m j : ℕ} (h : j + 1 + m < n) : Commute (sg (n + 1) j) (VV n m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    exact Commute.mul_right (sg_far (n + 1) j (n - 1 - m) (by omega)) (ih (by omega))

private theorem VV_shift {n m j : ℕ} (h₁ : n ≤ j + m) (h₂ : j + 1 < n) (hm : m ≤ n) :
    VV n m * sg (n + 1) j = sg (n + 1) (j + 1) * VV n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hj : j = n - 1 - m
    · -- the first two factors move
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e : n - 1 - m = j + 1 := by omega
      have hc := VV_far (n := n) (m := m) (j := j) (by omega)
      rw [VV, ← hj, VV, e]
      calc sg (n + 1) j * (sg (n + 1) (j + 1) * VV n m) * sg (n + 1) j
          = sg (n + 1) j * sg (n + 1) (j + 1) * (VV n m * sg (n + 1) j) := by simp only [mul_assoc]
        _ = (sg (n + 1) j * sg (n + 1) (j + 1) * sg (n + 1) j) * VV n m := by
            rw [← hc.eq]; simp only [mul_assoc]
        _ = _ := by rw [sg_braid (n + 1) j (by omega)]; simp only [mul_assoc]
    · rw [VV, mul_assoc, ih (by omega) (by omega), ← mul_assoc,
        sg_far (n + 1) (n - 1 - m) (j + 1) (by omega), mul_assoc]

/-- For `k < n`, the pure braid of strand `k` around the last strand. -/
private def SS (n k : ℕ) : BraidGroup (n + 1) :=
  (VV n (n - 1 - k))⁻¹ * sg (n + 1) k ^ 2 * VV n (n - 1 - k)

private theorem conj_sq {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * b ^ 2 * a⁻¹ = b⁻¹ * a ^ 2 * b := by
  have h₁ : a * b * a⁻¹ = b⁻¹ * a * b := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,
      ← mul_assoc]
    exact h.symm
  have h₂ : a * b ^ 2 * a⁻¹ = (a * b * a⁻¹) ^ 2 := by simp only [pow_two]; group
  rw [h₂, h₁]; simp only [pow_two]; group

private theorem conj_sq' {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * (b⁻¹ * a ^ 2 * b) * a⁻¹ = (b⁻¹ * a ^ 2 * b)⁻¹ * b ^ 2 * (b⁻¹ * a ^ 2 * b) := by
  have h₁ : b * a * b⁻¹ = a⁻¹ * b * a := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,
      ← mul_assoc]
    exact h
  have h₂ : b * (a * b⁻¹ * a * b * a⁻¹) * b⁻¹ = a⁻¹ * a⁻¹ * b * a * a := by
    have e : b * (a * b⁻¹ * a * b * a⁻¹) * b⁻¹ = (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ := by group
    rw [e, h₁]
    have e' : a⁻¹ * b * a * a * (a⁻¹ * b * a)⁻¹ = a⁻¹ * (b * a * b⁻¹) * a := by group
    rw [e', h₁]; group
  have h₃ : a * b⁻¹ * a * b * a⁻¹ = b⁻¹ * (a⁻¹ * a⁻¹ * b * a * a) * b := by rw [← h₂]; group
  have e₁ : a * (b⁻¹ * a ^ 2 * b) * a⁻¹ = (a * b⁻¹ * a * b * a⁻¹) ^ 2 := by
    simp only [pow_two]; group
  rw [e₁, h₃]; simp only [pow_two]; group

private theorem SS_conj {n j k : ℕ} (hj : j < n - 1) (hk : k < n) :
    sg (n + 1) j * SS n k * (sg (n + 1) j)⁻¹ =
      if k = j then (SS n j)⁻¹ * SS n (j + 1) * SS n j
      else if k = j + 1 then SS n j else SS n k := by
  have hb := sg_braid (n + 1) j (by omega)
  set W := VV n (n - 1 - (j + 1)) with hW
  have hcW : Commute (sg (n + 1) j) W := VV_far (by omega)
  have eV : VV n (n - 1 - j) = sg (n + 1) (j + 1) * W := by
    rw [show n - 1 - j = n - 1 - (j + 1) + 1 by omega, VV,
      show n - 1 - (n - 1 - (j + 1)) = j + 1 by omega]
  have eSj : SS n j = W⁻¹ * ((sg (n + 1) (j + 1))⁻¹ * sg (n + 1) j ^ 2 * sg (n + 1) (j + 1)) *
    W := by
    rw [SS, eV]; group
  have eSj' : SS n (j + 1) = W⁻¹ * sg (n + 1) (j + 1) ^ 2 * W := rfl
  have pull : ∀ x, sg (n + 1) j * (W⁻¹ * x * W) * (sg (n + 1) j)⁻¹ =
      W⁻¹ * (sg (n + 1) j * x * (sg (n + 1) j)⁻¹) * W := by
    intro x
    have e₁ : sg (n + 1) j * W⁻¹ = W⁻¹ * sg (n + 1) j := hcW.inv_right.eq
    have e₂ : W * (sg (n + 1) j)⁻¹ = (sg (n + 1) j)⁻¹ * W := hcW.symm.inv_right.eq
    calc _ = (sg (n + 1) j * W⁻¹) * x * (W * (sg (n + 1) j)⁻¹) := by group
      _ = _ := by rw [e₁, e₂]; group
  by_cases h₁ : k = j
  · rw [ite_eq_left h₁, h₁, eSj, pull, conj_sq' hb, eSj']; group
  · by_cases h₂ : k = j + 1
    · rw [ite_eq_right h₁, ite_eq_left h₂, h₂, eSj', pull, conj_sq hb, eSj]
    · rw [ite_eq_right h₁, ite_eq_right h₂, mul_inv_eq_iff_eq_mul]
      rcases Nat.lt_or_ge j k with h | h
      · have c₁ : Commute (sg (n + 1) j) (VV n (n - 1 - k)) := VV_far (by omega)
        have c₂ : Commute (sg (n + 1) j) (sg (n + 1) k) := sg_far (n + 1) j k (by omega)
        exact (c₁.inv_right.mul_right (c₂.pow_right 2)).mul_right c₁
      · have e₁ : VV n (n - 1 - k) * sg (n + 1) j = sg (n + 1) (j + 1) * VV n (n - 1 - k) :=
          VV_shift (by omega) (by omega) (by omega)
        have c₂ : Commute (sg (n + 1) (j + 1)) (sg (n + 1) k ^ 2) :=
          (Commute.symm (sg_far (n + 1) k (j + 1) (by omega))).pow_right 2
        have e₂ : sg (n + 1) j * (VV n (n - 1 - k))⁻¹ =
          (VV n (n - 1 - k))⁻¹ * sg (n + 1) (j + 1) := by
          rw [← mul_inv_eq_iff_eq_mul.mpr e₁]; group
        rw [SS, ← mul_assoc, ← mul_assoc, e₂]
        calc
          _ = (VV n (n - 1 - k))⁻¹ * (sg (n + 1) (j + 1) * sg (n + 1) k ^ 2) *
              VV n (n - 1 - k) := by
              group
          _ = _ := by rw [c₂.eq, mul_assoc _ _ (sg (n + 1) j), e₁]; group

/-- The homomorphism sending the free generators to the inverses of the pure braids `SS n k`. -/
private def TH (n : ℕ) : Fr n →* BraidGroup (n + 1) := FreeGroup.lift fun k => (SS n k.val)⁻¹

private theorem TH_gx {n k : ℕ} (hk : k < n) : TH n (gx n k) = (SS n k)⁻¹ := by
  rw [gx_of hk]; simp [TH]

/-- The map `TH` intertwines the action on the free group with conjugation by `inc n b`. -/
private theorem TH_act {n : ℕ} (b : BraidGroup n) (x : Fr n) :
    inc n b * TH n x * (inc n b)⁻¹ = TH n (act n b x) := by
  have gen : ∀ j, j < n - 1 → ∀ x : Fr n,
      sg (n + 1) j * TH n x * (sg (n + 1) j)⁻¹ = TH n (act n (sg n j) x) := by
    intro j hj x
    have : (MulAut.conj (sg (n + 1) j)).toMonoidHom.comp (TH n) =
        (TH n).comp (act n (sg n j)).toMonoidHom := by
      apply FreeGroup.ext_hom
      intro k
      change sg (n + 1) j * TH n (of k) * (sg (n + 1) j)⁻¹ = TH n (act n (sg n j) (of k))
      have hk := k.isLt
      have h := SS_conj hj hk
      rw [of_eq_gx, TH_gx hk, act_sg_gx hj]
      have e : sg (n + 1) j * (SS n k.val)⁻¹ * (sg (n + 1) j)⁻¹ =
          (sg (n + 1) j * SS n k.val * (sg (n + 1) j)⁻¹)⁻¹ := by group
      rw [e, h]
      split_ifs with h₁ h₂
      · rw [map_mul, map_mul, map_inv, TH_gx (by omega), TH_gx (by omega)]; group
      · rw [TH_gx (by omega)]
      · rw [TH_gx hk]
    exact DFunLike.congr_fun this x
  induction b using braid_induction generalizing x with
  | h1 => rw [map_one, map_one]; simp
  | hg k hk b ih =>
    rw [map_mul, map_mul, inc_sg hk, MulAut.mul_apply, ← gen k hk, ← ih x]; group
  | hi k hk b ih =>
    rw [map_mul, map_mul, MulAut.mul_apply]
    have h := gen k hk (act n (sg n k)⁻¹ (act n b x))
    have e : ∀ y : Fr n, act n (sg n k) (act n (sg n k)⁻¹ y) = y := by
      intro y
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [e, ← ih x] at h
    have h' : TH n (act n (sg n k)⁻¹ (act n b x)) =
        (sg (n + 1) k)⁻¹ * (inc n b * TH n x * (inc n b)⁻¹) * sg (n + 1) k := by
      rw [← h]; group
    rw [h', map_inv, inc_sg hk]
    group

/-! ### The kernel is central, hence scalar, hence trivial -/

/-- For `0 < n`, if `b` acts trivially, `inc n b` commutes with each generator `k < n`. -/
private theorem ker_comm {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) (b : BraidGroup n)
    (hb : act n b = 1) :
    inc n b * sg (n + 1) k = sg (n + 1) k * inc n b := by
  -- downward induction on `k`
  obtain ⟨m, hm⟩ : ∃ m, m = n - 1 - k := ⟨_, rfl⟩
  induction m generalizing k b with
  | zero =>
    have hk' : k = n - 1 := by omega
    have h := TH_act b (gx n k)
    rw [hb, MulAut.one_apply, TH_gx hk] at h
    have hS : SS n k = sg (n + 1) k ^ 2 := by
      rw [SS, show n - 1 - k = 0 by omega, VV]; group
    rw [hS] at h
    have h₁ : inc n b * sg (n + 1) k ^ 2 = sg (n + 1) k ^ 2 * inc n b := by
      have h₂ : inc n b * (sg (n + 1) k ^ 2)⁻¹ = (sg (n + 1) k ^ 2)⁻¹ * inc n b := by
        rw [mul_inv_eq_iff_eq_mul] at h; exact h
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq] at h₂
      exact h₂.symm
    apply LK_injective (n + 1)
    rw [map_mul, map_mul]
    apply comm_of_comm_sq (by omega)
    rw [← map_pow, ← map_mul, ← map_mul, h₁]
  | succ m ih =>
    have hk₁ : k < n - 1 := by omega
    have h₁ := ih (k + 1) (by omega) b hb (by omega)
    have h₂ := ih (k + 1) (by omega) ((sg n k)⁻¹ * b * sg n k)
      (by rw [map_mul, map_mul, hb, mul_one, ← map_mul, inv_mul_cancel, map_one]) (by omega)
    rw [map_mul, map_mul, map_inv, inc_sg hk₁] at h₂
    have hbr := sg_braid (n + 1) k (by omega)
    set a := sg (n + 1) k
    set c := sg (n + 1) (k + 1)
    set x := inc n b
    -- `x` commutes with `a c a⁻¹`, and `a = c (a c a⁻¹) c⁻¹`
    have h₃ : x * (a * c * a⁻¹) = a * c * a⁻¹ * x := by
      have : a * (a⁻¹ * x * a * c) * a⁻¹ = a * (c * (a⁻¹ * x * a)) * a⁻¹ := by rw [h₂]
      calc x * (a * c * a⁻¹) = a * (a⁻¹ * x * a * c) * a⁻¹ := by group
        _ = a * (c * (a⁻¹ * x * a)) * a⁻¹ := this
        _ = _ := by group
    have h₄ : a = c * (a * c * a⁻¹) * c⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact hbr
    have hc₁ : Commute x c := h₁
    have hc₂ : Commute x (a * c * a⁻¹) := h₃
    have := (hc₁.mul_right hc₂).mul_right hc₁.inv_right
    rw [← h₄] at this
    exact this

private theorem ker_central {n : ℕ} (hn : 0 < n) (b : BraidGroup n) (hb : act n b = 1)
    (g : BraidGroup (n + 1)) : Commute (inc n b) g := by
  induction g using braid_induction with
  | h1 => exact Commute.one_right _
  | hg k hk g ih => exact Commute.mul_right (ker_comm hn k (by omega) b hb) ih
  | hi k hk g ih =>
    exact Commute.mul_right (Commute.inv_right (ker_comm hn k (by omega) b hb)) ih

/-- For `2 ≤ N`, an endomorphism commuting with all `LK N` generator operators is scalar. -/
private theorem scalar_of_central {N : ℕ} (hN : 2 ≤ N)
    (C : Module.End KK (LawrenceKrammerIndex N → KK))
    (hC : ∀ k, k < N - 1 → C * LK N (sg N k) = LK N (sg N k) * C) : ∃ l : KK, C = l • 1 := by
  have hC' : ∀ k, k < N - 1 → ∀ x, C (LK N (sg N k) x) = LK N (sg N k) (C x) :=
    fun k hk x => LinearMap.congr_fun (hC k hk) x
  set M := LK N (sg N 0) with hM
  set a : KK := tt * qq ^ 2 with ha
  have hv0 : M (vv N 0 1) = a • vv N 0 1 := by
    rw [hM, LK_vv (by omega) (by omega) (by omega), lawrenceKrammerColumn, ite_eq_left ⟨rfl, rfl⟩]
  -- the image of `(M - 1)(M + q)` is spanned by the first standard vector
  let S := Submodule.span KK {vv N 0 1}
  let E : Module.End KK (LawrenceKrammerIndex N → KK) := M * M + (qq - 1) • M - qq • 1
  have hE : ∀ x, E x ∈ S := by
    have : S.mkQ.comp E = 0 := by
      apply lin_ext
      intro i j hij hj
      obtain ⟨c, hc⟩ := rank_one qq tt (N := N) (k := 0) (by omega) M
        (fun i j h h' => LK_vv (by omega) h h') hij hj
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have : E (vv N i j) = c • vv N 0 1 := hc
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    intro x
    have h := LinearMap.congr_fun this x
    rwa [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h
  have hCv : M (C (vv N 0 1)) = a • C (vv N 0 1) := by
    rw [hM, ← hC' 0 (by omega), ← hM, hv0, map_smul]
  have hmem : C (vv N 0 1) ∈ S := by
    have h₁ := hE (C (vv N 0 1))
    have h₂ : E (C (vv N 0 1)) = ((a - 1) * (a + qq)) • C (vv N 0 1) := by
      change M (M (C (vv N 0 1))) + (qq - 1) • M (C (vv N 0 1)) - qq • C (vv N 0 1) = _
      rw [hCv, map_smul, hCv, smul_smul, smul_smul, ← add_smul, ← sub_smul]
      congr 1; ring
    rw [h₂] at h₁
    have h₃ : (a - 1) * (a + qq) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · intro h; apply ev_ne_C 1
        rw [map_one]; linear_combination h
      · intro h; apply ev_ne_C (-(1 / 2))
        rw [map_neg]; change _ = -qq; linear_combination h
    exact (Submodule.smul_mem_iff _ h₃).mp h₁
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨l, ?_⟩
  -- the vectors on which `C` is the scalar `l` form an invariant subspace
  let W : Submodule KK (LawrenceKrammerIndex N → KK) := LinearMap.ker (C - l • 1)
  have hW : ∀ x, x ∈ W ↔ C x = l • x := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have hWM : ∀ k, k < N - 1 → ∀ x ∈ W, LK N (sg N k) x ∈ W := by
    intro k hk x hx
    rw [hW] at hx ⊢
    rw [hC' k hk, hx, map_smul]
  have h0 : ∀ j, j + 1 < N → vv N 0 (j + 1) ∈ W := by
    intro j
    induction j with
    | zero => intro _; rw [hW]; exact hl.symm
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := hWM (j + 1) (by omega) _ h₁
      rw [LK_vv (by omega) (by omega) (by omega), lawrenceKrammerColumn, ite_eq_right (by omega),
        ite_eq_left rfl] at h₂
      have h₃ := (Submodule.add_mem_iff_right W (W.smul_mem (1 - qq) h₁)).mp h₂
      exact (Submodule.smul_mem_iff W qq_ne_zero).mp h₃
  have hall : ∀ i j, i < j → j < N → vv N i j ∈ W := by
    intro i
    induction i with
    | zero =>
      intro j hj hj'
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      exact h0 m hj'
    | succ i ih =>
      intro j hj hj'
      have h₁ := hWM i (by omega) _ (ih j (by omega) hj')
      rw [LK_vv (by omega) (by omega) hj', lawrenceKrammerColumn, ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl] at h₁
      have h₃ := (Submodule.add_mem_iff_right W
        (W.smul_mem (tt * qq * (qq - 1)) (ih (i + 1) (by omega) (by omega)))).mp h₁
      exact (Submodule.smul_mem_iff W qq_ne_zero).mp h₃
  apply lin_ext
  intro i j hij hj
  exact (hW _).mp (hall i j hij hj)

/-- A linear form that the braids on the first `n` strands preserve. -/
private def ff (n : ℕ) : (LawrenceKrammerIndex (n + 1) → KK) →ₗ[KK] KK :=
  ∑ i : Fin n, (qq⁻¹) ^ i.val • LinearMap.proj
    (⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨n, by omega⟩), i.isLt⟩ : LawrenceKrammerIndex (n + 1))

private theorem ff_vv {n i j : ℕ} (hij : i < j) :
    ff n (vv (n + 1) i j) = if j = n then (qq⁻¹) ^ i else 0 := by
  simp only [ff, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    lawrenceKrammerVector, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : j = n
  · rw [ite_eq_left h, Finset.sum_eq_single (⟨i, by omega⟩ : Fin n)]
    · rw [ite_eq_left ⟨rfl, h.symm⟩]
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨h₁, _⟩
      exact hb (Fin.ext h₁)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    rintro ⟨_, h₂⟩
    exact h h₂.symm

private theorem ff_inv {n : ℕ} (b : BraidGroup n) (x : LawrenceKrammerIndex (n + 1) → KK) :
    ff n (LK (n + 1) (inc n b) x) = ff n x := by
  have gen : ∀ k, k < n - 1 → ∀ x, ff n (LK (n + 1) (sg (n + 1) k) x) = ff n x := by
    intro k hk x
    have : (ff n).comp (LK (n + 1) (sg (n + 1) k)) = ff n := by
      apply lin_ext
      intro i j hij hj
      rw [LinearMap.comp_apply, LK_vv (by omega) hij hj]
      have hq : qq⁻¹ * qq = 1 := inv_mul_cancel₀ qq_ne_zero
      have e : ∀ m, (qq⁻¹) ^ m = qq * (qq⁻¹) ^ (m + 1) := by
        intro m; rw [pow_succ]; linear_combination (-(qq⁻¹) ^ m) * hq
      have z : ff n (vv (n + 1) k (k + 1)) = 0 := by
        rw [ff_vv (by omega), ite_eq_right (by omega)]
      unfold lawrenceKrammerColumn
      split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
      · rw [map_smul, z, smul_zero, ff_vv hij, ite_eq_right (by omega)]
      · rw [map_add, map_smul, map_smul, ff_vv (by omega), ff_vv (by omega),
          ff_vv hij, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · rw [map_add, map_smul, z, ff_vv (by omega), ff_vv hij, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp
      · rw [map_add, map_smul, map_smul, z, ff_vv (by omega), ff_vv hij, h₄]
        split_ifs with h
        · rw [smul_zero, zero_add, smul_eq_mul, ← e]
        · simp
      · rw [map_add, map_smul, ff_vv (by omega), ff_vv (by omega), ff_vv hij, h₅]
        split_ifs with h
        · rw [smul_eq_mul, e k]; ring
        · simp
      · rw [map_add, map_smul, z, smul_zero, add_zero]
      · rfl
    exact LinearMap.congr_fun this x
  induction b using braid_induction generalizing x with
  | h1 => rw [map_one, map_one]; rfl
  | hg k hk b ih =>
    rw [map_mul, map_mul, inc_sg hk, mul_apply_eq_comp, gen k hk, ih]
  | hi k hk b ih =>
    rw [map_mul, map_mul, mul_apply_eq_comp, map_inv, inc_sg hk, ← gen k hk, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, ih]

/-- Extension of coordinates by zero. -/
private def xt (n : ℕ) :
    (LawrenceKrammerIndex n → KK) →ₗ[KK] (LawrenceKrammerIndex (n + 1) → KK) where
  toFun x p := if h : p.1.2.val < n then
    x ⟨(⟨p.1.1.val, lt_trans p.2 h⟩, ⟨p.1.2.val, h⟩), p.2⟩ else 0
  map_add' x y := by ext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private theorem xt_vv {n i j : ℕ} (hj : j < n) : xt n (vv n i j) = vv (n + 1) i j := by
  ext p
  change (if h : p.1.2.val < n then _ else 0) = _
  by_cases h : p.1.2.val < n
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    simp only [lawrenceKrammerVector]
    rw [ite_eq_right]
    rintro ⟨_, h₂⟩
    omega

private theorem xt_injective (n : ℕ) : Function.Injective (xt n) := by
  intro x y h
  ext p
  have := congrFun h ⟨(⟨p.1.1.val, by have := p.1.1.isLt; omega⟩,
    ⟨p.1.2.val, by have := p.1.2.isLt; omega⟩), p.2⟩
  change (if h : p.1.2.val < n then _ else 0) = (if h : p.1.2.val < n then _ else 0) at this
  rw [dite_eq_left p.1.2.isLt, dite_eq_left p.1.2.isLt] at this
  exact this

private theorem xt_act {n : ℕ} (b : BraidGroup n) (x : LawrenceKrammerIndex n → KK) :
    LK (n + 1) (inc n b) (xt n x) = xt n (LK n b x) := by
  have gen : ∀ k, k < n - 1 → ∀ x, LK (n + 1) (sg (n + 1) k) (xt n x) = xt n (LK n (sg n k) x) := by
    intro k hk x
    have : (LK (n + 1) (sg (n + 1) k)).comp (xt n) = (xt n).comp (LK n (sg n k)) := by
      apply lin_ext
      intro i j hij hj
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xt_vv hj, LK_vv (by omega) hij (by omega),
        LK_vv hk hij hj]
      unfold lawrenceKrammerColumn
      split_ifs <;> (try simp only [map_add, map_smul]) <;>
        simp (disch := omega) only [xt_vv]
    exact LinearMap.congr_fun this x
  induction b using braid_induction generalizing x with
  | h1 => rw [map_one, map_one, map_one]; rfl
  | hg k hk b ih =>
    rw [map_mul, map_mul, map_mul, inc_sg hk, mul_apply_eq_comp, mul_apply_eq_comp, ih, gen k hk]
  | hi k hk b ih =>
    have e : ∀ (N : ℕ) (g : BraidGroup N) y, LK N g (LK N g⁻¹ y) = y := by
      intro N g y
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have e' : ∀ (N : ℕ) (g : BraidGroup N) y, LK N g⁻¹ (LK N g y) = y := by
      intro N g y
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [map_mul, map_mul, map_mul, map_inv, inc_sg hk, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    have h := gen k hk (LK n (sg n k)⁻¹ (LK n b x))
    rw [e] at h
    rw [← h, e']

/-- **The action of the braid group on the free group is faithful.** -/
theorem act_injective (n : ℕ) : Function.Injective (act n) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
  · -- there are no generators
    clear hb
    induction b using braid_induction with
    | h1 => rfl
    | hg k hk b ih => omega
    | hi k hk b ih => omega
  obtain ⟨l, hl⟩ := scalar_of_central (N := n + 1) (by omega) (LK (n + 1) (inc n b)) (by
    intro k hk
    rw [← map_mul, ← map_mul, (ker_central (by omega) b hb (sg (n + 1) k)).eq])
  have h1 : l = 1 := by
    have h := ff_inv b (vv (n + 1) 0 n)
    rw [hl] at h
    change ff n (l • vv (n + 1) 0 n) = _ at h
    rw [map_smul, ff_vv (by omega), ite_eq_left rfl, pow_zero, smul_eq_mul, mul_one] at h
    exact h
  apply LK_injective n
  rw [map_one]
  apply LinearMap.ext
  intro x
  apply xt_injective n
  rw [← xt_act, hl, h1, one_smul]
  rfl

end

end MathlibExt.GroupTheory.BraidRoots.Internal
