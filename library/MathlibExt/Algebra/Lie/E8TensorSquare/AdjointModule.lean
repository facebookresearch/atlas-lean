/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Unitary

/-!
# The adjoint module of `e₈` is unitary

The module structure of `Ad`, the weights of its root vectors, and its unitarity.
-/

@[expose] public section

open Module Set
open scoped InnerProductSpace
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The bracket of `e₈` with vectors of `Ad`, given by the adjoint action. -/
noncomputable scoped instance instLieRingModuleAd : LieRingModule L Ad :=
  LieRingModule.compLieHom Ad act

/-- The space `Ad` is a Lie module over `e₈`. -/
noncomputable scoped instance instLieModuleAd : LieModule ℂ L Ad := LieModule.compLieHom Ad act

private theorem lie_Ad (x : L) (v : Ad) : ⁅x, v⁆ = act x v := rfl

/-- The generator `e i` acts on `Ad` by the root operator of the simple root `i`. -/
theorem gE_Ad (i : Fin 8) (v : Ad) : ⁅gE i, v⁆ = X (al i) v := by rw [lie_Ad, act_gE]

/-- The generator `f i` acts on `Ad` by minus the root operator of the negative simple root `i`. -/
theorem gF_Ad (i : Fin 8) (v : Ad) : ⁅gF i, v⁆ = - X (-al i) v := by rw [lie_Ad, act_gF]; rfl

/-- The generator `h i` acts on `Ad` by the Cartan operator of the simple root `i`. -/
theorem gH_Ad (i : Fin 8) (v : Ad) : ⁅gH i, v⁆ = K (vec (al i)) v := by rw [lie_Ad, act_gH]

/-- The root vector of `b` has weight `b`. -/
theorem rvec_mem_wt {b : Q} (hb : IsRoot b) : rvec b ∈ T.wt Ad b := by
  intro i
  rw [T_h_smul, gH_Ad, K_rvec _ hb, pr_vec, C_mulVec, ip_comm]

/-- For a root `a` the inner product of `rvec a` and `rvec b` is `1` if `a = b`, else `0`. -/
theorem inner_rvec_rvec {a b : Q} (ha : IsRoot a) :
    ⟪rvec a, rvec b⟫_ℂ = if a = b then 1 else 0 := by
  by_cases hb : IsRoot b
  · rw [rvec, dite_eq_left ha, rvec, dite_eq_left hb, EuclideanSpace.inner_single_left]
    simp
  · rw [rvec_of_not hb, inner_zero_right, ite_eq_right]
    rintro rfl; exact hb ha

/-- Root vectors are orthogonal to Cartan vectors. -/
theorem inner_rvec_cvec (a : Q) (u : Fin 8 → ℂ) : ⟪rvec a, cvec u⟫_ℂ = 0 := by
  by_cases ha : IsRoot a
  · rw [rvec, dite_eq_left ha, cvec, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, EuclideanSpace.inner_single_left]
    simp
  · rw [rvec_of_not ha, inner_zero_left]

/-- Cartan vectors are orthogonal to root vectors. -/
theorem inner_cvec_rvec (a : Q) (u : Fin 8 → ℂ) : ⟪cvec u, rvec a⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_rvec_cvec, map_zero]

/-- The inner product of two Cartan vectors is the standard one of their coordinates. -/
theorem inner_cvec_cvec (u v : Fin 8 → ℂ) :
    ⟪cvec u, cvec v⟫_ℂ = ∑ k, (starRingEnd ℂ) (u k) * v k := by
  simp only [cvec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hj; simp [hj.symm]
  · simp

/-- The sign `eps x y` is real. -/
theorem conj_eps (x y : Q) : (starRingEnd ℂ) (eps x y) = eps x y := by
  simp [eps, map_zpow₀]

/-- The standard coordinates of a lattice vector are real. -/
theorem conj_vec (x : Q) (k : Fin 8) : (starRingEnd ℂ) (vec x k) = vec x k := by
  simp [vec, map_div₀, Complex.conj_ofNat]

/-- A linear property that holds for Cartan and root vectors holds on the whole adjoint module. -/
theorem Ad_induction {p : Ad → Prop} (hc : ∀ u, p (cvec u)) (hr : ∀ b, IsRoot b → p (rvec b))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x)) (v : Ad) :
    p v := by
  have hv : v ∈ Submodule.span ℂ (range (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis) := by
    rw [Basis.span_eq]; trivial
  have h0 : p 0 := by simpa [cvec_zero] using hc 0
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k | b, rfl⟩ := hx
    · simpa [cvec_single] using hc (Pi.single k 1)
    · simpa [rvec_coe] using hr b.1 b.2
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

private theorem inner_cvec_vec (u : Fin 8 → ℂ) (a : Q) :
    ⟪cvec u, cvec (vec a)⟫_ℂ = (starRingEnd ℂ) (pr a u) := by
  rw [inner_cvec_cvec, pr, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, conj_vec, mul_comm]

private theorem inner_vec_cvec (u : Fin 8 → ℂ) (a : Q) :
    ⟪cvec (vec a), cvec u⟫_ℂ = pr a u := by
  rw [inner_cvec_cvec, pr]
  exact Finset.sum_congr rfl fun k _ => by rw [conj_vec]

/-- The adjoint of the operator of a root `a` is minus the operator of `-a`. -/
theorem inner_X {a : Q} (ha : IsRoot a) (x y : Ad) : ⟪X a x, y⟫_ℂ = - ⟪x, X (-a) y⟫_ℂ := by
  induction x using Ad_induction with
  | hadd x x' hx hx' => rw [map_add, inner_add_left, hx, hx', inner_add_left, neg_add]
  | hsmul c x hx => rw [map_smul, inner_smul_left, hx, inner_smul_left, mul_neg]
  | hc u =>
    induction y using Ad_induction with
    | hadd y y' hy hy' => rw [map_add, inner_add_right, hy, hy', inner_add_right, neg_add]
    | hsmul c y hy => rw [map_smul, inner_smul_right, hy, inner_smul_right, mul_neg]
    | hc v =>
      rw [X_cvec, X_cvec, inner_smul_left, inner_rvec_cvec, inner_smul_right, inner_cvec_rvec]
      simp
    | hr b hb =>
      rw [X_cvec, X_rvec _ hb, inner_smul_left, inner_rvec_rvec ha, inner_sub_right,
        inner_smul_right, inner_cvec_rvec]
      by_cases h : a = b
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (neg_add_cancel a), vec_neg, cvec_neg, inner_neg_right,
          inner_cvec_vec, map_neg]
        ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (neg_add_eq_zero.1 h'))]
        simp
  | hr b hb =>
    induction y using Ad_induction with
    | hadd y y' hy hy' => rw [map_add, inner_add_right, hy, hy', inner_add_right, neg_add]
    | hsmul c y hy => rw [map_smul, inner_smul_right, hy, inner_smul_right, mul_neg]
    | hc v =>
      rw [X_cvec, X_rvec _ hb, inner_sub_left, inner_smul_left, inner_rvec_cvec, inner_smul_right,
        inner_rvec_rvec hb]
      by_cases h : a + b = 0
      · have h' : b = -a := (neg_eq_of_add_eq_zero_right h).symm
        rw [ite_eq_left h, ite_eq_left h', inner_vec_cvec, pr_neg_left]
        ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', add_neg_cancel]))]
        simp
    | hr c hc =>
      rw [X_rvec _ hb, X_rvec _ hc, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, conj_eps, eps_neg_left]
      have e1 : ⟪(if a + b = 0 then cvec (vec a) else 0 : Ad), rvec c⟫_ℂ = 0 := by
        split_ifs
        · exact inner_cvec_rvec _ _
        · exact inner_zero_left _
      have e2 : ⟪rvec b, (if -a + c = 0 then cvec (vec (-a)) else 0 : Ad)⟫_ℂ = 0 := by
        split_ifs
        · exact inner_rvec_cvec _ _
        · exact inner_zero_right _
      rw [e1, e2, sub_zero, sub_zero]
      by_cases h : a + b = c
      · subst h
        rw [neg_add_cancel_left, inner_rvec_rvec hc, inner_rvec_rvec hb, ite_eq_left rfl,
          ite_eq_left rfl, eps_add_right, eps_self ha]
        ring
      · have h1 : b ≠ -a + c := fun h' => h (by rw [h', add_neg_cancel_left])
        rw [inner_rvec_rvec hb, ite_eq_right h1]
        by_cases h2 : IsRoot (a + b)
        · rw [inner_rvec_rvec h2, ite_eq_right h]; simp
        · rw [rvec_of_not h2]; simp

/-- The adjoint module is unitary. -/
theorem unitary_Ad : IsUnitary Ad := by
  intro i x y
  rw [gE_Ad, gF_Ad, inner_X (isRoot_al i), inner_neg_right]

end MathlibExt.Algebra.Lie.E8TensorSquare
