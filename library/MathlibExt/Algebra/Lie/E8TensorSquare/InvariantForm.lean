/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Forms

/-!
# The bracket and the invariant form of the adjoint module

The Lie bracket of the adjoint module and its invariant symmetric bilinear form, with their
equivariance and their values on root vectors.
-/

@[expose] public section

open Module Set Function
open scoped InnerProductSpace
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-! ### The bracket of the adjoint module -/

/-- The Lie bracket on the adjoint module. -/
noncomputable def adm : Ad →ₗ[ℂ] Module.End ℂ Ad :=
  (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis.constr ℂ
    (Sum.elim (fun k => K (ee k)) (fun b => X b.1))

private theorem adm_rvec {b : Q} (hb : IsRoot b) : adm (rvec b) = X b := by
  rw [rvec, dite_eq_left hb]
  simp [adm]

private theorem adm_cvec (u : Fin 8 → ℂ) : adm (cvec u) = K u := by
  have h : ∀ k, adm (EuclideanSpace.single (Sum.inl k) 1) = K (ee k) := by
    intro k
    simp [adm]
  rw [K_eq_sum]
  simp only [cvec, map_sum, map_smul, h]

private theorem X_adm {a : Q} (ha : IsRoot a) (x y : Ad) :
    X a (adm x y) = adm (X a x) y + adm x (X a y) := by
  induction x using Ad_induction with
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']; abel
  | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
  | hc u =>
    have h := LinearMap.congr_fun (lie_K_X u ha) y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [adm_cvec, X_cvec, map_smul, adm_rvec ha, LinearMap.smul_apply, neg_smul, ← h]
    abel
  | hr b hb =>
    rw [adm_rvec hb]
    have b1 := ip_ge ha hb
    by_cases h1 : ip a b = -1
    · have h := LinearMap.congr_fun (lie_X_X_add ha hb h1) y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [X_rvec_neg_one ha hb h1, map_smul, add_comm b a, adm_rvec ((isRoot_add ha hb).2 h1),
        LinearMap.smul_apply, ← h]
      abel
    · by_cases h2 : ip a b = -2
      · have h3 := eq_neg_of_ip ha hb h2
        subst h3
        have h := LinearMap.congr_fun (lie_X_X_neg ha) y
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at h
        rw [X_rvec _ hb, add_neg_cancel, rvec_zero, smul_zero, ite_eq_left rfl, zero_sub, map_neg,
          adm_cvec, LinearMap.neg_apply, ← h]
        abel
      · have h := LinearMap.congr_fun (lie_X_X_zero ha hb (by omega)) y
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
        rw [X_rvec_nonneg ha hb (by omega), map_zero, LinearMap.zero_apply, zero_add]
        exact sub_eq_zero.1 h

private theorem K_adm (u : Fin 8 → ℂ) (x y : Ad) :
    K u (adm x y) = adm (K u x) y + adm x (K u y) := by
  induction x using Ad_induction with
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']; abel
  | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
  | hc v =>
    have h := LinearMap.congr_fun (K_K u v) y
    simp only [LinearMap.comp_apply] at h
    rw [adm_cvec, K_cvec, map_zero, LinearMap.zero_apply, zero_add, h]
  | hr b hb =>
    have h := LinearMap.congr_fun (lie_K_X u hb) y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [K_rvec _ hb, map_smul, adm_rvec hb, LinearMap.smul_apply, ← h]
    abel

/-- The operators `gen g` are derivations of the bracket `adm`. -/
theorem gen_adm (g : Fin 8 ⊕ Fin 8) (x y : Ad) :
    gen g (adm x y) = adm (gen g x) y + adm x (gen g y) := by
  rcases g with i | i
  · exact X_adm (isRoot_al i).neg x y
  · exact K_adm _ x y

/-- For roots `r`, `s` the bracket has the root coordinates of `epsZ r s • rvec (r + s)`. -/
theorem adm_rvec_rvec {r s : Q} (hr : IsRoot r) (hs : IsRoot s) (b : Q) :
    cf b (adm (rvec r) (rvec s)) = cf b ((epsZ r s : ℂ) • rvec (r + s)) := by
  rw [adm_rvec hr, X_rvec r hs, map_sub, eps_eq]
  split_ifs
  · rw [cf_cvec, sub_zero]
  · rw [map_zero, sub_zero]

/-! ### The invariant bilinear form -/

/-- The invariant bilinear form of the adjoint module. -/
noncomputable def ka (x y : Ad) : ℂ :=
  ∑ a : Root, cf a.1 x * cf (-a.1) y - ∑ k, ⟪cvec (ee k), x⟫_ℂ * ⟪cvec (ee k), y⟫_ℂ

private theorem inner_ee (k : Fin 8) (u : Fin 8 → ℂ) : ⟪cvec (ee k), cvec u⟫_ℂ = u k := by
  rw [inner_cvec_cvec, Finset.sum_eq_single k]
  · simp [ee]
  · intro j _ hj; simp [ee, hj]
  · simp

/-- For a root `b` the form `ka` on `rvec b` and `rvec c` is `1` if `b + c = 0`, else `0`. -/
theorem ka_rvec_rvec {b : Q} (hb : IsRoot b) (c : Q) :
    ka (rvec b) (rvec c) = if b + c = 0 then 1 else 0 := by
  rw [ka, Finset.sum_eq_single ⟨b, hb⟩, Finset.sum_eq_zero, sub_zero]
  · rw [cf_rvec hb, ite_eq_left rfl, one_mul, cf_rvec hb.neg]
    refine if_congr ?_ rfl rfl
    rw [add_eq_zero_iff_eq_neg']
  · intro k _; rw [inner_cvec_rvec, zero_mul]
  · rintro ⟨a, ha⟩ - hne
    rw [cf_rvec ha, ite_eq_right (fun h => hne (Subtype.ext h.symm)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ka_rvec_cvec (b : Q) (u : Fin 8 → ℂ) : ka (rvec b) (cvec u) = 0 := by
  rw [ka, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro k _; rw [inner_cvec_rvec, zero_mul]
  · intro a _; rw [cf_cvec, mul_zero]

private theorem ka_cvec_rvec (b : Q) (u : Fin 8 → ℂ) : ka (cvec u) (rvec b) = 0 := by
  rw [ka, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro k _; rw [inner_cvec_rvec, mul_zero]
  · intro a _; rw [cf_cvec, zero_mul]

private theorem ka_cvec_vec (a : Q) (u : Fin 8 → ℂ) : ka (cvec (vec a)) (cvec u) = - pr a u := by
  rw [ka, Finset.sum_eq_zero, zero_sub, pr]
  · congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [inner_ee, inner_ee]
  · intro a _; rw [cf_cvec, zero_mul]

private theorem ka_comm (x y : Ad) : ka x y = ka y x := by
  rw [ka, ka]
  congr 1
  · refine Fintype.sum_equiv (Function.Involutive.toPerm
      (fun a : Root => (⟨-a.1, a.2.neg⟩ : Root)) (fun a => Subtype.ext (neg_neg a.1))) _ _
      fun a => ?_
    change _ = cf (-a.1) y * cf (- -a.1) x
    rw [neg_neg, mul_comm]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The form `ka` is additive in its first argument. -/
theorem ka_add_left (x x' y : Ad) : ka (x + x') y = ka x y + ka x' y := by
  simp only [ka, map_add, inner_add_right, add_mul, Finset.sum_add_distrib]; ring

/-- The form `ka` is homogeneous in its first argument. -/
theorem ka_smul_left (c : ℂ) (x y : Ad) : ka (c • x) y = c * ka x y := by
  simp only [ka, map_smul, inner_smul_right, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_sub]

/-- The form `ka` is additive in its second argument. -/
theorem ka_add_right (x y y' : Ad) : ka x (y + y') = ka x y + ka x y' := by
  rw [ka_comm, ka_add_left, ka_comm y, ka_comm y']

/-- The form `ka` is homogeneous in its second argument. -/
theorem ka_smul_right (c : ℂ) (x y : Ad) : ka x (c • y) = c * ka x y := by
  rw [ka_comm, ka_smul_left, ka_comm y]
private theorem ka_zero_left (y : Ad) : ka 0 y = 0 := by
  have := ka_smul_left 0 0 y
  rwa [zero_smul, zero_mul] at this
private theorem ka_neg_left (x y : Ad) : ka (-x) y = - ka x y := by
  have := ka_smul_left (-1) x y
  rwa [neg_smul, one_smul, neg_one_mul] at this
private theorem ka_sub_left (x x' y : Ad) : ka (x - x') y = ka x y - ka x' y := by
  rw [sub_eq_add_neg, ka_add_left, ka_neg_left, sub_eq_add_neg]

private theorem ka_X {a : Q} (ha : IsRoot a) (x y : Ad) : ka (X a x) y + ka x (X a y) = 0 := by
  induction x using Ad_induction with
  | hadd x x' hx hx' =>
    rw [map_add, ka_add_left, ka_add_left]; linear_combination hx + hx'
  | hsmul c x hx => rw [map_smul, ka_smul_left, ka_smul_left]; linear_combination c * hx
  | hc u =>
    induction y using Ad_induction with
    | hadd y y' hy hy' =>
      rw [map_add, ka_add_right, ka_add_right]; linear_combination hy + hy'
    | hsmul c y hy => rw [map_smul, ka_smul_right, ka_smul_right]; linear_combination c * hy
    | hc v =>
      rw [X_cvec, X_cvec, ka_smul_left, ka_smul_right, ka_rvec_cvec, ka_cvec_rvec]; ring
    | hr c hc =>
      rw [X_cvec, X_rvec a hc, ka_smul_left, ka_rvec_rvec ha, ka_comm, ka_sub_left, ka_smul_left,
        ka_rvec_cvec]
      split_ifs with h
      · rw [ka_cvec_vec]; ring
      · rw [ka_zero_left]; ring
  | hr b hb =>
    induction y using Ad_induction with
    | hadd y y' hy hy' =>
      rw [map_add, ka_add_right, ka_add_right]; linear_combination hy + hy'
    | hsmul c y hy => rw [map_smul, ka_smul_right, ka_smul_right]; linear_combination c * hy
    | hc v =>
      rw [X_cvec, X_rvec a hb, ka_smul_right, ka_sub_left, ka_smul_left, ka_rvec_cvec,
        ka_comm (rvec b), ka_rvec_rvec ha]
      split_ifs with h
      · rw [ka_cvec_vec]; ring
      · rw [ka_zero_left]; ring
    | hr c hc =>
      have e1 : ka (if a + b = 0 then cvec (vec a) else 0) (rvec c) = 0 := by
        split_ifs
        · exact ka_cvec_rvec _ _
        · exact ka_zero_left _
      have e2 : ka (if a + c = 0 then cvec (vec a) else 0) (rvec b) = 0 := by
        split_ifs
        · exact ka_cvec_rvec _ _
        · exact ka_zero_left _
      rw [X_rvec a hb, X_rvec a hc, ka_sub_left, ka_smul_left, e1, ka_comm (rvec b), ka_sub_left,
        ka_smul_left, e2, sub_zero, sub_zero]
      by_cases h : a + b + c = 0
      · have h1 : a + b = -c := eq_neg_of_add_eq_zero_left h
        have h2 : a + c = -b := by rw [eq_neg_iff_add_eq_zero, ← h]; abel
        have h3 : c = -(a + b) := by rw [h1, neg_neg]
        rw [h1, h2, ka_rvec_rvec hc.neg, ka_rvec_rvec hb.neg, ite_eq_left (neg_add_cancel _),
          ite_eq_left (neg_add_cancel _), h3, eps_neg_right, eps_add_right, eps_self ha]
        ring
      · have e3 : ka (rvec (a + b)) (rvec c) = 0 := by
          by_cases h4 : IsRoot (a + b)
          · rw [ka_rvec_rvec h4, ite_eq_right h]
          · rw [rvec_of_not h4, ka_zero_left]
        have e4 : ka (rvec (a + c)) (rvec b) = 0 := by
          by_cases h4 : IsRoot (a + c)
          · rw [ka_rvec_rvec h4, ite_eq_right (fun h' => h (by rw [← h']; abel))]
          · rw [rvec_of_not h4, ka_zero_left]
        rw [e3, e4]; ring

private theorem ka_K (u : Fin 8 → ℂ) (x y : Ad) : ka (K u x) y + ka x (K u y) = 0 := by
  induction x using Ad_induction with
  | hadd x x' hx hx' =>
    rw [map_add, ka_add_left, ka_add_left]; linear_combination hx + hx'
  | hsmul c x hx => rw [map_smul, ka_smul_left, ka_smul_left]; linear_combination c * hx
  | hc v =>
    rw [K_cvec, ka_zero_left, zero_add]
    induction y using Ad_induction with
    | hadd y y' hy hy' => rw [map_add, ka_add_right, hy, hy', add_zero]
    | hsmul c y hy => rw [map_smul, ka_smul_right, hy, mul_zero]
    | hc w => rw [K_cvec, ka_comm, ka_zero_left]
    | hr c hc => rw [K_rvec _ hc, ka_smul_right, ka_cvec_rvec, mul_zero]
  | hr b hb =>
    rw [K_rvec _ hb, ka_smul_left]
    induction y using Ad_induction with
    | hadd y y' hy hy' =>
      rw [map_add, ka_add_right, ka_add_right]; linear_combination hy + hy'
    | hsmul c y hy => rw [map_smul, ka_smul_right, ka_smul_right]; linear_combination c * hy
    | hc w => rw [K_cvec, ka_rvec_cvec, ka_comm, ka_zero_left]; ring
    | hr c hc =>
      rw [K_rvec _ hc, ka_smul_right, ka_rvec_rvec hb]
      split_ifs with h
      · rw [show c = -b from eq_neg_of_add_eq_zero_right h, pr_neg_left]; ring
      · ring

/-- The form `ka` is invariant under the operators `gen g`. -/
theorem ka_gen (g : Fin 8 ⊕ Fin 8) (x y : Ad) : ka (gen g x) y + ka x (gen g y) = 0 := by
  rcases g with i | i
  · exact ka_X (isRoot_al i).neg x y
  · exact ka_K _ x y

end MathlibExt.Algebra.Lie.E8TensorSquare
