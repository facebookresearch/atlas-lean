/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Forms

/-!
# Forms of fundamental weight

Multilinear forms on powers of the adjoint module that are killed by the lowering generators, of
weights `ω₁`, `ω₂`, `ω₃` and of the sums of the topmost roots.
-/

@[expose] public section

open Module Set Function
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-! ### Forms on powers of the adjoint module -/

/-- A form of weight `ν` that is linear in every argument and killed by the lowering generators. -/
structure InvForm {k : ℕ} (ν : Q) (ψ : (Fin k → Ad) → ℂ) : Prop where
  /-- The form is additive in every argument. -/
  add : ∀ x j u v, ψ (update x j (u + v)) = ψ (update x j u) + ψ (update x j v)
  /-- The form is homogeneous in every argument. -/
  smul : ∀ x j (c : ℂ) u, ψ (update x j (c • u)) = c * ψ (update x j u)
  /-- Applying `gen g` to each argument in turn and summing multiplies the form by `chi ν g`. -/
  act : ∀ g x, ∑ j, ψ (update x j (gen g (x j))) = chi ν g * ψ x

namespace InvForm
variable {k : ℕ} {ν : Q} {ψ : (Fin k → Ad) → ℂ} (h : InvForm ν ψ)
include h

/-- An invariant form as a linear map in its argument `j`, the others being fixed. -/
def lin (x : Fin k → Ad) (j : Fin k) : Ad →ₗ[ℂ] ℂ where
  toFun u := ψ (update x j u)
  map_add' := h.add x j
  map_smul' := h.smul x j

/-- Scaling every argument multiplies an invariant form by the product of the scalars. -/
theorem map_smul_univ (c : Fin k → ℂ) (x : Fin k → Ad) :
    ψ (fun j => c j • x j) = (∏ j, c j) * ψ x := by
  exact (MultilinearMap.mk' ψ h.add h.smul : (Fin k → Ad) →ₘₗ[ℂ] ℂ).map_smul_univ c x

end InvForm

/-- The five highest roots, from the highest one down, and `0` from the index `5` on. -/
def bt : ℕ → Q
  | 0 => ![2, 3, 4, 6, 5, 4, 3, 2]
  | 1 => ![2, 3, 4, 6, 5, 4, 3, 1]
  | 2 => ![2, 3, 4, 6, 5, 4, 2, 1]
  | 3 => ![2, 3, 4, 6, 5, 3, 2, 1]
  | 4 => ![2, 3, 4, 6, 4, 3, 2, 1]
  | _ => 0

/-- The vectors `bt n` with `n < 5` are roots. -/
theorem bt_isRoot : ∀ n ∈ Finset.range 5, IsRoot (bt n) := by decide

private theorem bt_step : ∀ n ∈ Finset.range 5, ∀ i : Fin 8, 0 ≤ ip (al i) (bt n) ∨
    (ip (al i) (bt n) = -1 ∧ 0 < n ∧ bt n + al i = bt (n - 1)) := by decide

/-- The determinant of the coordinates of `k` vectors at the roots `bt 0, …, bt (k - 1)`. -/
noncomputable def wedge (k : ℕ) (x : Fin k → Ad) : ℂ :=
  Matrix.det (Matrix.of fun (l j : Fin k) => cf (bt l) (x j))

private theorem sum_det_updateCol {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℂ) :
    ∑ j, (M.updateCol j ((N * M).col j)).det = N.trace * M.det := by
  have h1 : ∀ j, (M.updateCol j ((N * M).col j)).det = (M.adjugate * (N * M)) j j := by
    intro j
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  change Matrix.trace (M.adjugate * (N * M)) = _
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, mul_comm]

-- The matrix through which a generator acts on the coordinates at the top roots.
private noncomputable def topMat (k : ℕ) (g : Fin 8 ⊕ Fin 8) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun l l' => match g with
    | Sum.inl i => if (l' : ℕ) + 1 = l ∧ ip (al i) (bt l) = -1 then - eps (al i) (bt l) else 0
    | Sum.inr i => if l = l' then (ip (al i) (bt l) : ℂ) else 0

private theorem wedge_updateCol {k : ℕ} (x : Fin k → Ad) (j : Fin k) (u : Ad) :
    wedge k (update x j u) = ((Matrix.of fun (l j : Fin k) => cf (bt l) (x j)).updateCol j
      (fun l => cf (bt l) u)).det := by
  rw [wedge]
  congr 1
  ext l j'
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

private theorem cf_gen_bt {k : ℕ} (hk : k ≤ 5) (g : Fin 8 ⊕ Fin 8) (x : Fin k → Ad) (l j : Fin k) :
    cf (bt l) (gen g (x j)) =
      (topMat k g * Matrix.of fun (l j : Fin k) => cf (bt l) (x j)) l j := by
  have hl : (l : ℕ) ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
  rw [Matrix.mul_apply]
  rcases g with i | i
  · simp only [gen, Sum.elim_inl, topMat, Matrix.of_apply]
    rcases bt_step l hl i with h | ⟨h, h0, h1⟩
    · rw [cf_X_nonneg (isRoot_al i) (bt_isRoot l hl) h, Finset.sum_eq_zero]
      intro l' _
      rw [ite_eq_right (by omega), zero_mul]
    · rw [cf_X_neg_one (isRoot_al i) (bt_isRoot l hl) h, h1,
        Finset.sum_eq_single (⟨(l : ℕ) - 1, by omega⟩ : Fin k)]
      · rw [ite_eq_left ⟨Nat.sub_add_cancel h0, h⟩]
      · intro l' _ hne
        rw [ite_eq_right, zero_mul]
        rintro ⟨h2, -⟩
        exact hne (Fin.ext (by simp only; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [gen, Sum.elim_inr, topMat, Matrix.of_apply]
    rw [cf_K (bt_isRoot l hl), Finset.sum_eq_single l]
    · rw [ite_eq_left rfl]
    · intro l' _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- For `k ≤ 5` the form `wedge k` is invariant, of weight the sum of its `k` roots. -/
theorem invForm_wedge {k : ℕ} (hk : k ≤ 5) : InvForm (∑ l : Fin k, bt l) (wedge k) where
  add x j u v := by
    simp only [wedge_updateCol, map_add]
    exact Matrix.det_updateCol_add _ _ _ _
  smul x j c u := by
    simp only [wedge_updateCol, map_smul]
    exact Matrix.det_updateCol_smul _ _ _ _
  act g x := by
    have h1 : ∀ j, wedge k (update x j (gen g (x j))) =
        ((Matrix.of fun (l j : Fin k) => cf (bt l) (x j)).updateCol j
          ((topMat k g * Matrix.of fun (l j : Fin k) => cf (bt l) (x j)).col j)).det := by
      intro j
      rw [wedge_updateCol]
      congr 2
      funext l
      exact cf_gen_bt hk g x l j
    rw [Finset.sum_congr rfl fun j _ => h1 j, sum_det_updateCol]
    congr 1
    rw [Matrix.trace]
    rcases g with i | i
    · simp only [Matrix.diag_apply, topMat, Matrix.of_apply, chi, Sum.elim_inl]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [ite_eq_right (by omega)]
    · simp only [Matrix.diag_apply, topMat, Matrix.of_apply, chi, Sum.elim_inr, ite_true]
      rw [← Int.cast_sum]
      congr 1
      exact (ip_sum_right _ _ _).symm

/-- The bilinear form on the adjoint module given by the extremal vector of weight `ω₁`. -/
noncomputable def form1 (x : Fin 2 → Ad) : ℂ := Qf (fw 0) (x 0) (x 1)

private theorem gen_Qf_inl {i : Fin 8} {m : Q} (hm : ip m m = 4) (h : 0 ≤ ip (al i) m) (x y : Ad) :
    Qf m (gen (Sum.inl i) x) y + Qf m x (gen (Sum.inl i) y) = 0 :=
  Qf_X_nonneg (isRoot_al i) hm h x y

private theorem gen_Qf_inr (i : Fin 8) (m : Q) (x y : Ad) :
    Qf m (gen (Sum.inr i) x) y + Qf m x (gen (Sum.inr i) y) = (ip (al i) m : ℂ) * Qf m x y :=
  Qf_K (al i) m x y

private theorem dominant_fw0 : ∀ i, 0 ≤ ip (al i) (fw 0) := by decide

/-- The form `form1` is invariant of weight `ω₁`. -/
theorem invForm_form1 : InvForm (fw 0) form1 where
  add x j u v := by fin_cases j <;> simp [form1, Qf_add_left, Qf_add_right]
  smul x j c u := by fin_cases j <;> simp [form1, Qf_smul_left, Qf_smul_right]
  act g x := by
    rw [Fin.sum_univ_two]
    simp only [form1, update_self, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true,
      update_of_ne, one_ne_zero]
    rcases g with i | i
    · rw [gen_Qf_inl (by decide) (dominant_fw0 i)]; simp [chi]
    · rw [gen_Qf_inr]; rfl

/-- The weight `ω₁ - α₁`. -/
def m1 : Q := ![3, 5, 7, 10, 8, 6, 4, 2]

private theorem m1_step :
    ∀ i, 0 ≤ ip (al i) m1 ∨ (ip (al i) m1 = -1 ∧ m1 + al i = fw 0) := by decide

/-- An alternating combination of products of the bilinear forms of weights `ω₁` and `ω₁ - α₁`. -/
noncomputable def form3 (x : Fin 4 → Ad) : ℂ :=
  Qf (fw 0) (x 0) (x 1) * Qf m1 (x 2) (x 3) - Qf m1 (x 0) (x 1) * Qf (fw 0) (x 2) (x 3)

/-- The form `form3` is invariant of weight `ω₃`. -/
theorem invForm_form3 : InvForm (fw 2) form3 where
  add x j u v := by fin_cases j <;> simp [form3, Qf_add_left, Qf_add_right] <;> ring
  smul x j c u := by fin_cases j <;> simp [form3, Qf_smul_left, Qf_smul_right] <;> ring
  act g x := by
    have hsum : ∑ j, form3 (update x j (gen g (x j))) =
        (Qf (fw 0) (gen g (x 0)) (x 1) + Qf (fw 0) (x 0) (gen g (x 1))) * Qf m1 (x 2) (x 3) +
        Qf (fw 0) (x 0) (x 1) * (Qf m1 (gen g (x 2)) (x 3) + Qf m1 (x 2) (gen g (x 3))) -
        (Qf m1 (gen g (x 0)) (x 1) + Qf m1 (x 0) (gen g (x 1))) * Qf (fw 0) (x 2) (x 3) -
        Qf m1 (x 0) (x 1) * (Qf (fw 0) (gen g (x 2)) (x 3) + Qf (fw 0) (x 2) (gen g (x 3))) := by
      rw [Fin.sum_univ_four]
      simp [form3]
      ring
    rw [hsum]
    rcases g with i | i
    · rw [gen_Qf_inl (by decide) (dominant_fw0 i), gen_Qf_inl (by decide) (dominant_fw0 i)]
      rcases m1_step i with h | ⟨h, h1⟩
      · rw [gen_Qf_inl (by decide) h, gen_Qf_inl (by decide) h]; simp [chi]
      · have h2 : ∀ x y, Qf m1 (gen (Sum.inl i) x) y + Qf m1 x (gen (Sum.inl i) y) =
            - eps (al i) m1 * Qf (fw 0) x y := fun x y => by
          rw [← h1]; exact Qf_X_neg_one (isRoot_al i) (by decide) h x y
        rw [h2, h2]; simp [chi]; ring
    · rw [gen_Qf_inr, gen_Qf_inr, gen_Qf_inr, gen_Qf_inr]
      have h : ip (al i) (fw 0) + ip (al i) m1 = ip (al i) (fw 2) := by
        rw [← ip_add_right, show fw 0 + m1 = fw 2 by decide]
      simp only [chi, Sum.elim_inr, form3, ← h]
      push_cast
      ring

/-- The eight weights of norm `4` used in `form2`, and `0` from the index `8` on. -/
def mu2 : ℕ → Q
  | 0 => ![4, 5, 7, 10, 8, 6, 4, 2]
  | 1 => ![3, 5, 7, 10, 8, 6, 4, 2]
  | 2 => ![3, 5, 6, 10, 8, 6, 4, 2]
  | 3 => ![3, 5, 6, 9, 8, 6, 4, 2]
  | 4 => ![3, 5, 6, 9, 7, 6, 4, 2]
  | 5 => ![3, 5, 6, 9, 7, 5, 4, 2]
  | 6 => ![3, 5, 6, 9, 7, 5, 3, 2]
  | 7 => ![3, 5, 6, 9, 7, 5, 3, 1]
  | _ => 0

/-- The complement `ω₂ - mu2 n`, used in `form2`. -/
def be2 (n : ℕ) : Q := fw 1 - mu2 n

/-- For `n < 8` the weight `mu2 n` has norm `4` and `be2 n` is a root. -/
theorem mu2_norm : ∀ n ∈ Finset.range 8, ip (mu2 n) (mu2 n) = 4 ∧ IsRoot (be2 n) := by decide

-- The coefficient by which a lowering generator moves the weights of norm `4`.
private def cm2 (i : Fin 8) (n : ℕ) : ℤ :=
  if ip (al i) (mu2 n) = -1 then - epsZ (al i) (mu2 n) else 0
-- The coefficient by which a lowering generator moves the roots.
private def cb2 (i : Fin 8) (n : ℕ) : ℤ :=
  if ip (al i) (be2 n) = -1 then - epsZ (al i) (be2 n) else 0

private theorem mu2_step : ∀ n ∈ Finset.range 8, ∀ i : Fin 8, 0 ≤ ip (al i) (mu2 n) ∨
    (ip (al i) (mu2 n) = -1 ∧ 0 < n ∧ mu2 n + al i = mu2 (n - 1)) := by decide

private theorem be2_step : ∀ n ∈ Finset.range 8, ∀ i : Fin 8, 0 ≤ ip (al i) (be2 n) ∨
    (ip (al i) (be2 n) = -1 ∧ be2 n + al i = be2 (n + 1)) := by decide

private theorem cm2_cb2 : ∀ i : Fin 8, cm2 i 0 = 0 ∧ cb2 i 7 = 0 ∧
    ∀ n ∈ Finset.range 7, cm2 i (n + 1) = cb2 i n := by decide

private theorem Qf_mu2 {n : ℕ} (hn : n ∈ Finset.range 8) (i : Fin 8) (x y : Ad) :
    Qf (mu2 n) (gen (Sum.inl i) x) y + Qf (mu2 n) x (gen (Sum.inl i) y) =
      cm2 i n * Qf (mu2 (n - 1)) x y := by
  rcases mu2_step n hn i with h | ⟨h, _, h1⟩
  · rw [gen_Qf_inl (mu2_norm n hn).1 h, cm2, ite_eq_right (by omega)]; simp
  · rw [cm2, ite_eq_left h, ← h1, Int.cast_neg, ← eps_eq]
    exact Qf_X_neg_one (isRoot_al i) (mu2_norm n hn).1 h x y

private theorem cf_be2 {n : ℕ} (hn : n ∈ Finset.range 8) (i : Fin 8) (x : Ad) :
    cf (be2 n) (gen (Sum.inl i) x) = cb2 i n * cf (be2 (n + 1)) x := by
  rcases be2_step n hn i with h | ⟨h, h1⟩
  · rw [cb2, ite_eq_right (by omega)]
    rw [show gen (Sum.inl i) x = X (-al i) x from rfl,
      cf_X_nonneg (isRoot_al i) (mu2_norm n hn).2 h]; simp
  · rw [cb2, ite_eq_left h, ← h1, Int.cast_neg, ← eps_eq]
    exact cf_X_neg_one (isRoot_al i) (mu2_norm n hn).2 h x

/-- An alternating sum of eight products of a bilinear form and a coordinate, on three vectors. -/
noncomputable def form2 (x : Fin 3 → Ad) : ℂ :=
  ∑ n ∈ Finset.range 8, (-1) ^ n * (Qf (mu2 n) (x 0) (x 1) * cf (be2 n) (x 2))

/-- The form `form2` is invariant of weight `ω₂`. -/
theorem invForm_form2 : InvForm (fw 1) form2 where
  add x j u v := by
    simp only [form2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    fin_cases j <;> simp [Qf_add_left, Qf_add_right] <;> ring
  smul x j c u := by
    simp only [form2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    fin_cases j <;> simp [Qf_smul_left, Qf_smul_right] <;> ring
  act g x := by
    have hsum : ∑ j, form2 (update x j (gen g (x j))) = ∑ n ∈ Finset.range 8, (-1) ^ n *
        ((Qf (mu2 n) (gen g (x 0)) (x 1) + Qf (mu2 n) (x 0) (gen g (x 1))) * cf (be2 n) (x 2) +
          Qf (mu2 n) (x 0) (x 1) * cf (be2 n) (gen g (x 2))) := by
      rw [Fin.sum_univ_three]
      simp only [form2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp
      ring
    rw [hsum]
    rcases g with i | i
    · obtain ⟨h0, h7, hs⟩ := cm2_cb2 i
      have h1 : ∀ n ∈ Finset.range 8, (-1 : ℂ) ^ n *
          ((Qf (mu2 n) (gen (Sum.inl i) (x 0)) (x 1) + Qf (mu2 n) (x 0) (gen (Sum.inl i) (x 1))) *
            cf (be2 n) (x 2) + Qf (mu2 n) (x 0) (x 1) * cf (be2 n) (gen (Sum.inl i) (x 2))) =
          (-1) ^ n * (cm2 i n * (Qf (mu2 (n - 1)) (x 0) (x 1) * cf (be2 n) (x 2))) +
          (-1) ^ n * (cb2 i n * (Qf (mu2 n) (x 0) (x 1) * cf (be2 (n + 1)) (x 2))) := by
        intro n hn
        rw [Qf_mu2 hn, cf_be2 hn]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ',
        Finset.sum_range_succ (n := 7), h0, h7]
      simp only [Int.cast_zero, zero_mul, mul_zero, add_zero, chi, Sum.elim_inl]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [hs n hn, Nat.add_sub_cancel, pow_succ]
      ring
    · simp only [form2, chi, Sum.elim_inr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h : ip (al i) (mu2 n) + ip (al i) (be2 n) = ip (al i) (fw 1) := by
        rw [be2, ip_sub_right]; ring
      rw [gen_Qf_inr, show gen (Sum.inr i) (x 2) = K (vec (al i)) (x 2) from rfl,
        cf_K (mu2_norm n hn).2, ← h]
      push_cast
      ring

end MathlibExt.Algebra.Lie.E8TensorSquare
