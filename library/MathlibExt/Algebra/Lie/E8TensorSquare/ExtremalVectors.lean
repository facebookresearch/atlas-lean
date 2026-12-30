/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Casimir

/-!
# Extremal vectors in the tensor square of the adjoint module

For a lattice vector `m` of norm `4`, the vector `qv m` of weight `m` in the tensor square of the
adjoint module, and the action of the root operators on it.
-/

@[expose] public section

open Module Set
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The operator of a root kills the root vectors of the roots pairing nonnegatively with it. -/
theorem X_rvec_nonneg {a b : Q} (hb : IsRoot b) (ha : IsRoot a) (h : 0 ≤ ip b a) :
    X b (rvec a) = 0 := by
  rw [X_rvec b ha, rvec_of_not (fun h' => by have := (isRoot_add hb ha).1 h'; omega),
    ite_eq_right (fun h' => by have := (add_eq_zero_iff_ip hb ha).1 h'; omega)]
  simp

/-- For roots `b`, `a` pairing to `-1`, `X b` sends `rvec a` to `eps b a • rvec (a + b)`. -/
theorem X_rvec_neg_one {a b : Q} (hb : IsRoot b) (ha : IsRoot a) (h : ip b a = -1) :
    X b (rvec a) = eps b a • rvec (a + b) := by
  rw [X_rvec b ha, ite_eq_right (fun h' => by have := (add_eq_zero_iff_ip hb ha).1 h'; omega),
    sub_zero, add_comm]

/-- For a root `b` the square of `X b` sends `rvec (-b)` to `2 • rvec b`. -/
theorem X_X_rvec_neg {b : Q} (hb : IsRoot b) : X b (X b (rvec (-b))) = (2 : ℂ) • rvec b := by
  rw [X_rvec b hb.neg, add_neg_cancel, rvec_zero, ite_eq_left rfl, smul_zero, zero_sub, map_neg,
    X_cvec, pr_vec, hb.ip_self, neg_smul, neg_neg]
  norm_num

/-- The action of the operator `X b` on the tensor square of the adjoint module. -/
noncomputable def X2 (b : Q) : (Ad ⊗[ℂ] Ad) →ₗ[ℂ] Ad ⊗[ℂ] Ad :=
  (X b).rTensor Ad + (X b).lTensor Ad

/-- The operator `X2 b` acts on pure tensors by the Leibniz rule. -/
theorem X2_tmul (b : Q) (x y : Ad) : X2 b (x ⊗ₜ y) = X b x ⊗ₜ y + x ⊗ₜ X b y := by
  simp [X2]

/-- The sum of `eps a m • (rvec a ⊗ rvec (m - a))` over the roots `a`. -/
noncomputable def qv (m : Q) : Ad ⊗[ℂ] Ad :=
  ∑ a : Root, eps a.1 m • (rvec a.1 ⊗ₜ[ℂ] rvec (m - a.1))

private theorem srefl_sub (b x y : Q) : srefl b (x - y) = srefl b x - srefl b y := by
  simp only [srefl, ip_sub_right, sub_smul]; abel

private theorem isRoot_srefl {b : Q} (hb : IsRoot b) {a : Q} : IsRoot (srefl b a) ↔ IsRoot a := by
  rw [isRoot_iff, isRoot_iff, ip_srefl hb]

private theorem root_sum_bounds {m a : Q} (ha : IsRoot a) (hc : IsRoot (m - a))
    {b : Q} (hb : IsRoot b) : ip b a + ip b (m - a) = ip b m ∧ ip b a ≤ 2 ∧ ip b (m - a) ≤ 2 ∧
      -2 ≤ ip b a ∧ -2 ≤ ip b (m - a) := by
  exact ⟨by rw [ip_sub_right]; ring, ip_le hb ha, ip_le hb hc, ip_ge hb ha, ip_ge hb hc⟩

/-- Two roots pairing to `2` are equal. -/
theorem eq_of_ip_two {a b : Q} (hb : IsRoot b) (ha : IsRoot a) (h : ip b a = 2) : a = b := by
  have h8 : b + -a = 0 := (add_eq_zero_iff_ip hb ha.neg).2 (by rw [ip_neg_right, h])
  rw [← sub_eq_add_neg, sub_eq_zero] at h8
  exact h8.symm

/-- Two roots pairing to `-2` are opposite. -/
theorem eq_neg_of_ip {a b : Q} (hb : IsRoot b) (ha : IsRoot a) (h : ip b a = -2) : a = -b :=
  (neg_eq_of_add_eq_zero_right ((add_eq_zero_iff_ip hb ha).2 h)).symm

/-- The summand `eps a m • (rvec a ⊗ rvec (m - a))` of the vector `qv m`. -/
noncomputable def qt (m a : Q) : Ad ⊗[ℂ] Ad := eps a m • (rvec a ⊗ₜ[ℂ] rvec (m - a))

/-- The vector `qv m` is the sum of its summands `qt m a` over the roots `a`. -/
theorem qv_eq (m : Q) : qv m = ∑ a : Root, qt m a.1 := rfl

/-- The summand `qt m a` is zero when `m - a` is not a root. -/
theorem qt_of_not {m a : Q} (h : ¬ IsRoot (m - a)) : qt m a = 0 := by
  rw [qt, rvec_of_not h, TensorProduct.tmul_zero, smul_zero]

private theorem X2_qt (b m a : Q) : X2 b (qt m a) =
    eps a m • (X b (rvec a) ⊗ₜ[ℂ] rvec (m - a) + rvec a ⊗ₜ[ℂ] X b (rvec (m - a))) := by
  rw [qt, map_smul, X2_tmul]

private theorem X2_qt_zero {b m a : Q} (hb : IsRoot b) (ha : IsRoot a) (hc : IsRoot (m - a))
    (hp : 0 ≤ ip b a) (hq : 0 ≤ ip b (m - a)) : X2 b (qt m a) = 0 := by
  rw [X2_qt, X_rvec_nonneg hb ha hp, X_rvec_nonneg hb hc hq]
  simp

private theorem X2_qt_left {b m a : Q} (hb : IsRoot b) (ha : IsRoot a) (hc : IsRoot (m - a))
    (hp : ip b a = -1) (hq : 0 ≤ ip b (m - a)) :
    X2 b (qt m a) = (eps a m * eps b a) • (rvec (a + b) ⊗ₜ[ℂ] rvec (m - a)) := by
  rw [X2_qt, X_rvec_neg_one hb ha hp, X_rvec_nonneg hb hc hq, TensorProduct.tmul_zero, add_zero,
    ← TensorProduct.smul_tmul', smul_smul]

private theorem X2_qt_right {b m a : Q} (hb : IsRoot b) (ha : IsRoot a) (hc : IsRoot (m - a))
    (hp : 0 ≤ ip b a) (hq : ip b (m - a) = -1) :
    X2 b (qt m a) = (eps a m * eps b (m - a)) • (rvec a ⊗ₜ[ℂ] rvec (m - a + b)) := by
  rw [X2_qt, X_rvec_neg_one hb hc hq, X_rvec_nonneg hb ha hp, TensorProduct.zero_tmul, zero_add,
    TensorProduct.tmul_smul, smul_smul]

private theorem eps_sub_right (x y z : Q) : eps x (y - z) = eps x y * eps x z := by
  rw [sub_eq_add_neg, eps_add_right, eps_neg_right]

-- Two summands that cancel.
private theorem X2_qt_pair {b m a : Q} (hb : IsRoot b) (h : ip b m = 0) (ha : IsRoot a)
    (hc : IsRoot (m - a)) (hp : ip b a = -1) :
    X2 b (qt m a) + X2 b (qt m (a + b)) = 0 := by
  have hq : ip b (m - a) = 1 := by rw [ip_sub_right, h, hp]; norm_num
  have hab : IsRoot (a + b) := by rw [add_comm]; exact (isRoot_add hb ha).2 hp
  have e1 : m - (a + b) = m - a + -b := by abel
  have hcb : IsRoot (m - (a + b)) := by
    rw [e1]; exact (isRoot_add hc hb.neg).2 (by rw [ip_neg_right, ip_comm, hq])
  have hq' : ip b (m - (a + b)) = -1 := by
    rw [e1, ip_add_right, hq, ip_neg_right, hb.ip_self]; norm_num
  have hp' : 0 ≤ ip b (a + b) := by rw [ip_add_right, hp, hb.ip_self]; norm_num
  rw [X2_qt_left hb ha hc hp (by omega), X2_qt_right hb hab hcb hp' hq',
    show m - (a + b) + b = m - a by abel, ← add_smul]
  have e2 : eps a m * eps b a + eps (a + b) m * eps b (m - (a + b)) = 0 := by
    rw [eps_add_left, eps_sub_right, eps_add_right, eps_self hb]
    linear_combination (- eps a m * eps b a) * eps_mul_self b m
  rw [e2, zero_smul]

/-- For `m` of norm `4` pairing nonnegatively with a root `b` the operator `X2 b` kills `qv m`. -/
theorem X2_qv_nonneg {b m : Q} (hb : IsRoot b) (hm : ip m m = 4) (h : 0 ≤ ip b m) :
    X2 b (qv m) = 0 := by
  rw [qv_eq, map_sum]
  have hn : ∀ x : Q, ip (m - x) (m - x) = 4 - 2 * ip x m + ip x x := fun x => by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, hm, ip_comm m x]; ring
  rcases h.lt_or_eq with h | h
  · -- every summand is killed
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨a, ha⟩ := a
    by_cases hc : IsRoot (m - a)
    · obtain ⟨e, u1, u2, l1, l2⟩ := root_sum_bounds ha hc hb
      have hp : 0 ≤ ip b a := by
        by_contra hneg
        have h2 : ip b (m - a) = 2 := by omega
        have h3 : a = m - b := by rw [← eq_of_ip_two hb hc h2]; abel
        have h4 := ha.ip_self
        have h5 := hn b
        rw [hb.ip_self] at h5
        rw [h3, h5] at h4
        omega
      have hq : 0 ≤ ip b (m - a) := by
        by_contra hneg
        have h2 : ip b a = 2 := by omega
        have h4 := hc.ip_self
        have h5 := hn b
        rw [hb.ip_self] at h5
        rw [eq_of_ip_two hb ha h2, h5] at h4
        omega
      exact X2_qt_zero hb ha hc hp hq
    · rw [qt_of_not hc, map_zero]
  · -- the summands cancel in pairs
    have h0 : ip b m = 0 := h.symm
    have hsm : srefl b m = m := by rw [srefl, h0]; simp
    have hsc : ∀ a, IsRoot (m - srefl b a) ↔ IsRoot (m - a) := fun a => by
      rw [← isRoot_srefl hb (a := m - a), srefl_sub, hsm]
    have hp2 : ∀ a, IsRoot a → IsRoot (m - a) → ip b a ≠ 2 := fun a ha hc hp => by
      have h4 := hc.ip_self
      have h5 := hn b
      rw [hb.ip_self] at h5
      rw [eq_of_ip_two hb ha hp, h5] at h4
      omega
    have hp3 : ∀ a, IsRoot a → IsRoot (m - a) → ip b a ≠ -2 := fun a ha hc hp => by
      have h4 := hc.ip_self
      have h5 := hn (-b)
      rw [hb.neg.ip_self, ip_neg_left] at h5
      rw [eq_neg_of_ip hb ha hp, h5] at h4
      omega
    refine Finset.sum_involution (fun a _ => reflR ⟨b, hb⟩ a) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun a _ => Subtype.ext (srefl_srefl hb a.1))
    · rintro ⟨a, ha⟩ -
      simp only [reflR_apply]
      by_cases hc : IsRoot (m - a)
      · obtain ⟨e, u1, u2, l1, l2⟩ := root_sum_bounds ha hc hb
        have q2 := hp2 a ha hc
        have q3 := hp3 a ha hc
        have : ip b a = -1 ∨ ip b a = 0 ∨ ip b a = 1 := by omega
        rcases this with hp | hp | hp
        · rw [show srefl b a = a + b by rw [srefl, hp]; module]
          exact X2_qt_pair hb h0 ha hc hp
        · rw [show srefl b a = a by rw [srefl, hp]; module,
            X2_qt_zero hb ha hc (by omega) (by omega), add_zero]
        · have e1 : srefl b a = a - b := by rw [srefl, hp]; module
          have h6 : IsRoot (a - b) := by rw [← e1]; exact (isRoot_srefl hb).2 ha
          have h7 : IsRoot (m - (a - b)) := by rw [← e1]; exact (hsc a).2 hc
          have := X2_qt_pair hb h0 h6 h7 (by rw [ip_sub_right, hp, hb.ip_self]; norm_num)
          rw [sub_add_cancel] at this
          rw [e1, add_comm]
          exact this
      · rw [qt_of_not hc, qt_of_not (fun h => hc ((hsc a).1 h)), map_zero, add_zero]
    · rintro ⟨a, ha⟩ - hne heq
      apply hne
      have h1 : srefl b a = a := congrArg Subtype.val heq
      have h2 : ip b a = 0 := by
        have := congrArg (ip b) h1
        rw [srefl, ip_sub_right, ip_zsmul_right, hb.ip_self] at this
        omega
      by_cases hc : IsRoot (m - a)
      · exact X2_qt_zero hb ha hc h2.ge (by rw [ip_sub_right, h0, h2]; norm_num)
      · simp only [qt_of_not hc, map_zero]

/-- If `m` has norm `4` and `ip b m = -1`, `X2 b` sends `qv m` to `eps b m • qv (m + b)`. -/
theorem X2_qv_neg_one {b m : Q} (hb : IsRoot b) (hm : ip m m = 4) (h : ip b m = -1) :
    X2 b (qv m) = eps b m • qv (m + b) := by
  have hsm : srefl b m = m + b := by rw [srefl, h]; module
  rw [qv_eq, map_sum, qv_eq, ← Equiv.sum_comp (reflR ⟨b, hb⟩) (fun a => qt (m + b) a.1),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨a, ha⟩ := a
  simp only [reflR_apply]
  have hsc : m + b - srefl b a = srefl b (m - a) := by rw [srefl_sub, hsm]
  by_cases hc : IsRoot (m - a)
  · obtain ⟨e, u1, u2, l1, l2⟩ := root_sum_bounds ha hc hb
    have hn : ∀ x : Q, ip (m - x) (m - x) = 4 - 2 * ip x m + ip x x := fun x => by
      rw [ip_sub_left, ip_sub_right, ip_sub_right, hm, ip_comm m x]; ring
    have hn1 := hn b
    have hn2 := hn (-b)
    rw [hb.ip_self] at hn1
    rw [hb.neg.ip_self, ip_neg_left] at hn2
    have p1 : ip b a ≠ 1 := fun hp => by
      have h3 : m - a = -b := eq_neg_of_ip hb hc (by omega)
      have h4 : a = m - -b := by rw [← h3]; abel
      have h5 := ha.ip_self
      rw [h4, hn2] at h5; omega
    have p2 : ip b a ≠ -2 := fun hp => by
      have h5 := hc.ip_self
      rw [eq_neg_of_ip hb ha hp, hn2] at h5; omega
    have p3 : ip b a ≠ 2 := by omega
    have : ip b a = -1 ∨ ip b a = 0 := by omega
    rcases this with hp | hp
    · have e1 : srefl b a = a + b := by rw [srefl, hp]; module
      have e2 : m + b - (a + b) = m - a := by abel
      rw [X2_qt_left hb ha hc hp (by omega), e1, qt, e2, smul_smul]
      congr 1
      rw [eps_add_left, eps_add_right, eps_add_right, eps_self hb,
        eps_comm_of_odd (a := b) (b := a) (by rw [hp]; decide)]
      linear_combination (eps a m * eps a b) * eps_mul_self b m
    · have hq : ip b (m - a) = -1 := by omega
      have e1 : srefl b a = a := by rw [srefl, hp]; module
      have e2 : m + b - a = m - a + b := by abel
      rw [X2_qt_right hb ha hc (by omega) hq, e1, qt, e2, smul_smul]
      congr 1
      rw [eps_add_right, eps_sub_right, eps_comm_of_even (a := b) (b := a) (by rw [hp]; decide)]
      ring
  · rw [qt_of_not hc, qt_of_not (by rw [hsc, isRoot_srefl hb]; exact hc), map_zero, smul_zero]

/-- If a root `b` has `ip b m = -2`, applying `X2 b` twice to `qv m` gives `2 • qv (m + 2 • b)`. -/
theorem X2_X2_qv_neg_two {b m : Q} (hb : IsRoot b) (h : ip b m = -2) :
    X2 b (X2 b (qv m)) = (2 : ℂ) • qv (m + (2 : ℤ) • b) := by
  have hsm : srefl b m = m + (2 : ℤ) • b := by rw [srefl, h]; module
  rw [qv_eq, map_sum, map_sum, qv_eq,
    ← Equiv.sum_comp (reflR ⟨b, hb⟩) (fun a => qt (m + (2 : ℤ) • b) a.1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨a, ha⟩ := a
  simp only [reflR_apply]
  have hsc : m + (2 : ℤ) • b - srefl b a = srefl b (m - a) := by rw [srefl_sub, hsm]
  by_cases hc : IsRoot (m - a)
  · obtain ⟨e, u1, u2, l1, l2⟩ := root_sum_bounds ha hc hb
    have h2b : ∀ x, eps x ((2 : ℤ) • b) = 1 := fun x => by
      rw [two_smul, eps_add_right, eps_mul_self]
    have : ip b a = -2 ∨ ip b a = -1 ∨ ip b a = 0 := by omega
    rcases this with hp | hp | hp
    · have h1 : a = -b := eq_neg_of_ip hb ha hp
      have hq : ip b (m - a) = 0 := by omega
      have e1 : srefl b a = b := by rw [srefl, hp, h1]; module
      have e2 : m + (2 : ℤ) • b - b = m - a := by rw [h1]; module
      rw [X2_qt, X_rvec_nonneg hb hc hq.ge, TensorProduct.tmul_zero, add_zero, map_smul, X2_tmul,
        X_rvec_nonneg hb hc hq.ge, TensorProduct.tmul_zero, add_zero, e1, qt, e2, h1,
        X_X_rvec_neg hb, eps_neg_left, eps_add_right, h2b, mul_one, ← TensorProduct.smul_tmul',
        smul_comm]
    · have hq : ip b (m - a) = -1 := by omega
      have hab : IsRoot (a + b) := by rw [add_comm]; exact (isRoot_add hb ha).2 hp
      have hcb : IsRoot (m - a + b) := by rw [add_comm]; exact (isRoot_add hb hc).2 hq
      have e1 : srefl b a = a + b := by rw [srefl, hp]; module
      have e2 : m + (2 : ℤ) • b - (a + b) = m - a + b := by module
      rw [X2_qt, X_rvec_neg_one hb ha hp, X_rvec_neg_one hb hc hq, map_smul, map_add, X2_tmul,
        X2_tmul, map_smul, map_smul, X_rvec_nonneg hb hab (by
          rw [ip_add_right, hp, hb.ip_self]; norm_num), X_rvec_nonneg hb hcb (by
          rw [ip_add_right, hq, hb.ip_self]; norm_num), X_rvec_neg_one hb ha hp,
        X_rvec_neg_one hb hc hq, e1, qt, e2, smul_zero, smul_zero, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, zero_add, add_zero, ← two_smul ℂ, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [eps_add_left, eps_add_right, eps_add_right, h2b, h2b, eps_sub_right]
      linear_combination (2 * eps a m * eps b m) * eps_mul_self b a
    · have hq : ip b (m - a) = -2 := by omega
      have h1 : m - a = -b := eq_neg_of_ip hb hc hq
      have e1 : srefl b a = a := by rw [srefl, hp]; module
      have e2 : m + (2 : ℤ) • b - a = b := by
        have : m + (2 : ℤ) • b - a = m - a + (2 : ℤ) • b := by module
        rw [this, h1]; module
      rw [X2_qt, X_rvec_nonneg hb ha hp.ge, TensorProduct.zero_tmul, zero_add, map_smul, X2_tmul,
        X_rvec_nonneg hb ha hp.ge, TensorProduct.zero_tmul, zero_add, e1, qt, e2, h1,
        X_X_rvec_neg hb, eps_add_right, h2b, mul_one, TensorProduct.tmul_smul, smul_comm]
  · rw [qt_of_not hc, qt_of_not (by rw [hsc, isRoot_srefl hb]; exact hc), map_zero, map_zero,
      smul_zero]

end MathlibExt.Algebra.Lie.E8TensorSquare
