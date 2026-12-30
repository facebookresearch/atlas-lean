/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.AdjointModule
public import MathlibExt.Algebra.Lie.E8TensorSquare.ExtremalVectors

/-!
# Coordinate forms on the adjoint module

The coordinates at the roots, the bilinear forms given by the extremal vectors, their behaviour
under the generators, and their values on root vectors.
-/

@[expose] public section

open Module Set Function
open scoped TensorProduct InnerProductSpace
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-! ### Coordinates -/

/-- The coordinate of a vector of the adjoint module at the root `b`. -/
noncomputable def cf (b : Q) : Ad →ₗ[ℂ] ℂ := innerₛₗ ℂ (rvec b)

private theorem cf_apply (b : Q) (x : Ad) : cf b x = ⟪rvec b, x⟫_ℂ := rfl

/-- The coordinate at a root `b` of `rvec r` is `1` if `r = b` and `0` otherwise. -/
theorem cf_rvec {b : Q} (hb : IsRoot b) (r : Q) : cf b (rvec r) = if r = b then 1 else 0 := by
  rw [cf_apply, inner_rvec_rvec hb]
  simp only [eq_comm]

/-- The coordinates of a Cartan vector at the roots vanish. -/
theorem cf_cvec (b : Q) (u : Fin 8 → ℂ) : cf b (cvec u) = 0 := inner_rvec_cvec b u

/-- The root operators of the negative simple roots and the Cartan operators of the simple roots. -/
noncomputable def gen : Fin 8 ⊕ Fin 8 → Module.End ℂ Ad :=
  Sum.elim (fun i => X (-al i)) (fun i => K (vec (al i)))

/-- The scalars of the weight `ν`: `0` at the root operators, `ip (al i) ν` at the Cartan ones. -/
noncomputable def chi (ν : Q) : Fin 8 ⊕ Fin 8 → ℂ := Sum.elim (fun _ => 0) (fun i => ip (al i) ν)

/-- The scalars `chi` are additive in the weight. -/
theorem chi_add (ν ν' : Q) (g) : chi (ν + ν') g = chi ν g + chi ν' g := by
  rcases g with i | i <;> simp [chi, ip_add_right]

private theorem cf_X {α b : Q} (hα : IsRoot α) (x : Ad) :
    cf b (X (-α) x) = - ⟪X α (rvec b), x⟫_ℂ := by
  rw [cf_apply, inner_X hα, neg_neg]

/-- For roots `α` and `b` with nonnegative pairing the coordinate at `b` vanishes on `X (-α) x`. -/
theorem cf_X_nonneg {α b : Q} (hα : IsRoot α) (hb : IsRoot b) (h : 0 ≤ ip α b) (x : Ad) :
    cf b (X (-α) x) = 0 := by
  rw [cf_X hα, X_rvec_nonneg hα hb h, inner_zero_left, neg_zero]

/-- If `ip α b = -1` for roots `α`, `b`, then `cf b (X (-α) x)` is `-eps α b * cf (b + α) x`. -/
theorem cf_X_neg_one {α b : Q} (hα : IsRoot α) (hb : IsRoot b) (h : ip α b = -1) (x : Ad) :
    cf b (X (-α) x) = - eps α b * cf (b + α) x := by
  rw [cf_X hα, X_rvec_neg_one hα hb h, inner_smul_left, conj_eps, cf_apply, neg_mul]

private theorem inner_K (u : Fin 8 → ℂ) (hu : ∀ k, (starRingEnd ℂ) (u k) = u k) (x y : Ad) :
    ⟪K u x, y⟫_ℂ = ⟪x, K u y⟫_ℂ := by
  have hpr : ∀ b, (starRingEnd ℂ) (pr b u) = pr b u := fun b => by
    simp only [pr, map_sum, map_mul, hu, conj_vec]
  induction x using Ad_induction with
  | hadd x x' hx hx' => rw [map_add, inner_add_left, hx, hx', inner_add_left]
  | hsmul c x hx => rw [map_smul, inner_smul_left, hx, inner_smul_left]
  | hc v =>
    rw [K_cvec, inner_zero_left]
    induction y using Ad_induction with
    | hadd y y' hy hy' => rw [map_add, inner_add_right, ← hy, ← hy', add_zero]
    | hsmul c y hy => rw [map_smul, inner_smul_right, ← hy, mul_zero]
    | hc w => rw [K_cvec, inner_zero_right]
    | hr b hb => rw [K_rvec _ hb, inner_smul_right, inner_cvec_rvec, mul_zero]
  | hr a ha =>
    induction y using Ad_induction with
    | hadd y y' hy hy' => rw [map_add, inner_add_right, inner_add_right, hy, hy']
    | hsmul c y hy => rw [map_smul, inner_smul_right, inner_smul_right, hy]
    | hc w => rw [K_cvec, inner_zero_right, K_rvec _ ha, inner_smul_left, inner_rvec_cvec, mul_zero]
    | hr b hb =>
      rw [K_rvec _ ha, K_rvec _ hb, inner_smul_left, inner_smul_right, hpr, inner_rvec_rvec ha]
      split_ifs with h
      · rw [h]
      · simp

/-- The operator `K (vec a)` multiplies the coordinate at a root `b` by `ip a b`. -/
theorem cf_K {b : Q} (hb : IsRoot b) (a : Q) (x : Ad) :
    cf b (K (vec a) x) = (ip a b : ℂ) * cf b x := by
  rw [cf_apply, ← inner_K _ (conj_vec a), K_rvec _ hb, inner_smul_left, pr_vec, cf_apply, ip_comm]
  simp

/-- The bilinear form on the adjoint module given by the vector `qv m` of the tensor square. -/
noncomputable def Qf (m : Q) (x y : Ad) : ℂ := ∑ a : Root, eps a.1 m * (cf a.1 x * cf (m - a.1) y)

private theorem Qf_eq (m : Q) (x y : Ad) : Qf m x y = ⟪qv m, x ⊗ₜ[ℂ] y⟫_ℂ := by
  rw [qv, sum_inner (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), TensorProduct.inner_tmul, conj_eps]
  rfl

private theorem inner_X2 {b : Q} (hb : IsRoot b) (u : Ad ⊗[ℂ] Ad) (x y : Ad) :
    ⟪X2 b u, x ⊗ₜ[ℂ] y⟫_ℂ = - ⟪u, X (-b) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] X (-b) y⟫_ℂ := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add, inner_add_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), hu, hv,
      inner_add_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), neg_add]
  | tmul v w =>
    rw [X2_tmul, inner_add_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad),
      inner_add_right (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad)]
    simp only [TensorProduct.inner_tmul]
    rw [inner_X hb, inner_X hb]
    ring

/-- If `m` has norm `4` and `0 ≤ ip α m` for a root `α`, the form `Qf m` is killed by `X (-α)`. -/
theorem Qf_X_nonneg {α m : Q} (hα : IsRoot α) (hm : ip m m = 4) (h : 0 ≤ ip α m) (x y : Ad) :
    Qf m (X (-α) x) y + Qf m x (X (-α) y) = 0 := by
  rw [Qf_eq, Qf_eq, ← inner_add_right (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), ← neg_eq_zero, ← inner_X2 hα,
    X2_qv_nonneg hα hm h, inner_zero_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad)]

/-- If `m` has norm `4` and `ip α m = -1`, `X (-α)` takes `Qf m` to `-eps α m * Qf (m + α)`. -/
theorem Qf_X_neg_one {α m : Q} (hα : IsRoot α) (hm : ip m m = 4) (h : ip α m = -1) (x y : Ad) :
    Qf m (X (-α) x) y + Qf m x (X (-α) y) = - eps α m * Qf (m + α) x y := by
  rw [Qf_eq, Qf_eq, ← inner_add_right (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), ← neg_inj, ← inner_X2 hα,
    X2_qv_neg_one hα hm h, inner_smul_left (𝕜 := ℂ) (E := Ad ⊗[ℂ] Ad), conj_eps, Qf_eq]
  ring

/-- The operator `K (vec a)` acts on the form `Qf m` by the scalar `ip a m`. -/
theorem Qf_K (a m : Q) (x y : Ad) :
    Qf m (K (vec a) x) y + Qf m x (K (vec a) y) = (ip a m : ℂ) * Qf m x y := by
  simp only [Qf]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : IsRoot (m - b.1)
  · rw [cf_K b.2, cf_K hc, ip_sub_right]
    push_cast
    ring
  · have : ∀ z, cf (m - b.1) z = 0 := fun z => by rw [cf_apply, rvec_of_not hc, inner_zero_left]
    simp [this]

/-- The form `Qf m` is additive in its first argument. -/
theorem Qf_add_left (m : Q) (x x' y : Ad) : Qf m (x + x') y = Qf m x y + Qf m x' y := by
  simp only [Qf, map_add, add_mul, mul_add, Finset.sum_add_distrib]

/-- The form `Qf m` is additive in its second argument. -/
theorem Qf_add_right (m : Q) (x y y' : Ad) : Qf m x (y + y') = Qf m x y + Qf m x y' := by
  simp only [Qf, map_add, mul_add, Finset.sum_add_distrib]

/-- The form `Qf m` is homogeneous in its first argument. -/
theorem Qf_smul_left (m : Q) (c : ℂ) (x y : Ad) : Qf m (c • x) y = c * Qf m x y := by
  simp only [Qf, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The form `Qf m` is homogeneous in its second argument. -/
theorem Qf_smul_right (m : Q) (c : ℂ) (x y : Ad) : Qf m x (c • y) = c * Qf m x y := by
  simp only [Qf, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The sign `(-1) ^ B x y` as an integer, computed from the parity of `B x y`. -/
def epsZ (x y : Q) : ℤ := if B x y % 2 = 0 then 1 else -1

/-- The complex sign `eps` is the cast of the integral sign `epsZ`. -/
theorem eps_eq (x y : Q) : eps x y = (epsZ x y : ℂ) := by
  rw [eps, epsZ]
  split_ifs with h
  · rw [(Int.even_iff.2 h).neg_one_zpow]; simp
  · rw [(Int.odd_iff.2 (by omega)).neg_one_zpow]; simp

/-- A linear integer code of a lattice vector, used to compare vectors quickly. -/
def code (x : Q) : ℤ :=
  x 0 + 100 * (x 1 + 100 * (x 2 + 100 * (x 3 + 100 * (x 4 + 100 * (x 5 +
    100 * (x 6 + 100 * x 7))))))

private theorem code_add (x y : Q) : code (x + y) = code x + code y := by
  simp only [code, Pi.add_apply]; ring

/-- A lattice vector together with its code. -/
def cq (x : Q) : ℤ × Q := (code x, x)

/-- The sum of two lattice vectors carrying integer codes, codes included. -/
def cadd (x y : ℤ × Q) : ℤ × Q := (x.1 + y.1, x.2 + y.2)

/-- The sum of two vectors with their codes is the sum vector with its code. -/
theorem cadd_cq (x y : Q) : cadd (cq x) (cq y) = cq (x + y) := by rw [cadd, cq, cq, cq, code_add]

/-- Equality of two lattice vectors with integer codes, testing the codes first. -/
def same (x y : ℤ × Q) : Bool := x.1 == y.1 && decide (x.2 = y.2)

/-- For vectors with their own codes the test `same` decides equality. -/
theorem same_cq {x y : Q} : same (cq x) (cq y) = true ↔ x = y := by
  rw [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨congrArg code h, h⟩⟩

/-- The integral value of the form `Qf` on two root vectors, for lattice vectors with codes. -/
def QZ (m r s : ℤ × Q) : ℤ :=
  if same (cadd r s) m then if IsRoot r.2 ∧ IsRoot s.2 then epsZ r.2 m.2 else 0 else 0

private theorem QZ_cq (m r s : Q) :
    QZ (cq m) (cq r) (cq s) = if IsRoot r ∧ IsRoot s ∧ r + s = m then epsZ r m else 0 := by
  rw [QZ, cadd_cq]
  simp only [same_cq]
  change (if r + s = m then if IsRoot r ∧ IsRoot s then epsZ r m else 0 else 0) = _
  split_ifs <;> tauto

/-- The form `Qf` on two vectors `rvec r` and `rvec s` is the cast of the integer `QZ`. -/
theorem Qf_rvec (m r s : Q) : Qf m (rvec r) (rvec s) = (QZ (cq m) (cq r) (cq s) : ℂ) := by
  rw [QZ_cq]
  by_cases hr : IsRoot r
  · by_cases hs : IsRoot s
    · rw [Qf, Finset.sum_eq_single ⟨r, hr⟩]
      · rw [cf_rvec hr, ite_eq_left rfl, one_mul]
        by_cases h : r + s = m
        · rw [ite_eq_left ⟨hr, hs, h⟩, ← eps_eq, cf_rvec (by rw [← h]; simpa using hs),
            ite_eq_left (by rw [← h]; simp), mul_one]
        · rw [ite_eq_right (fun h' => h h'.2.2), cf_apply, Int.cast_zero]
          by_cases hc : IsRoot (m - r)
          · rw [inner_rvec_rvec hc, ite_eq_right (fun h' => h (by rw [← h']; abel)), mul_zero]
          · rw [rvec_of_not hc, inner_zero_left, mul_zero]
      · rintro ⟨a, ha⟩ - hne
        rw [cf_rvec ha, ite_eq_right (fun h => hne (Subtype.ext h.symm))]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (fun h => hs h.2.1), rvec_of_not hs]
      simp [Qf]
  · rw [ite_eq_right (fun h => hr h.1), rvec_of_not hr]
    simp [Qf]

end MathlibExt.Algebra.Lie.E8TensorSquare
