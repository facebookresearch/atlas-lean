/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Lattice

/-!
# The Casimir operator of the adjoint operators

The Casimir operator of a representation of the endomorphisms of `Ad` commutes with the root
operators. Every root has coordinates of one sign, and a root with nonnegative coordinates is simple
or the sum of a simple root and a smaller such root.
-/

@[expose] public section

open Module Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The unit coordinate vectors of the Cartan part. -/
noncomputable def ee (k : Fin 8) : Fin 8 → ℂ := Pi.single k 1

section Casimir

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable (ρ : Module.End ℂ Ad →ₗ⁅ℂ⁆ Module.End ℂ M)

/-- For roots `a`, `b` pairing to `-1` their operators have commutator `eps a b • ρ (X (a + b))`. -/
theorem rho_X_X_add {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : ip a b = -1) :
    ρ (X a) * ρ (X b) - ρ (X b) * ρ (X a) = eps a b • ρ (X (a + b)) := by
  rw [← map_smul, ← brk_X_X_add ha hb hab, LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- For a root `a` the commutator of `ρ (X a)` and `ρ (X (-a))` is `-ρ (K (vec a))`. -/
theorem rho_X_X_neg {a : Q} (ha : IsRoot a) :
    ρ (X a) * ρ (X (-a)) - ρ (X (-a)) * ρ (X a) = - ρ (K (vec a)) := by
  rw [← map_neg, ← brk_X_X_neg ha, LieHom.map_lie, LieRing.of_associative_ring_bracket]

private theorem rho_X_X_zero {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : 0 ≤ ip a b) :
    ρ (X a) * ρ (X b) - ρ (X b) * ρ (X a) = 0 := by
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, brk_X_X_zero ha hb hab, map_zero]

/-- For a root `a` the commutator of `ρ (K u)` and `ρ (X a)` is `pr a u • ρ (X a)`. -/
theorem rho_K_X (u : Fin 8 → ℂ) {a : Q} (ha : IsRoot a) :
    ρ (K u) * ρ (X a) - ρ (X a) * ρ (K u) = pr a u • ρ (X a) := by
  rw [← map_smul, ← brk_K_X u ha, LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- The Cartan operators are additive in their coordinates. -/
theorem K_add (u v : Fin 8 → ℂ) : K (u + v) = K u + K v := by
  refine hom_ext (fun w => ?_) fun c hc => ?_
  · simp only [LinearMap.add_apply, K_cvec, add_zero]
  · simp only [LinearMap.add_apply, K_rvec _ hc, pr_add_right, add_smul]

/-- The Cartan operators are compatible with scalar multiplication of their coordinates. -/
theorem K_smul (r : ℂ) (u : Fin 8 → ℂ) : K (r • u) = r • K u := by
  refine hom_ext (fun w => ?_) fun c hc => ?_
  · simp only [LinearMap.smul_apply, K_cvec, smul_zero]
  · simp only [LinearMap.smul_apply, K_rvec _ hc, smul_smul]
    congr 1
    simp only [pr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The Cartan operators as a linear map in their coordinates. -/
noncomputable def Klin : (Fin 8 → ℂ) →ₗ[ℂ] Module.End ℂ Ad where
  toFun := K
  map_add' := K_add
  map_smul' := K_smul

/-- A Cartan operator is the combination of those of the unit vectors given by its coordinates. -/
theorem K_eq_sum (u : Fin 8 → ℂ) : K u = ∑ k, u k • K (ee k) := by
  have h : u = ∑ k, u k • ee k := by
    funext j
    simp [ee, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  change Klin _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

/-- The pairing with the unit vector `k` is the standard coordinate `k`. -/
theorem pr_ee (a : Q) (k : Fin 8) : pr a (ee k) = vec a k := by
  simp [pr, ee, Pi.single_apply]

/-- The Casimir operator of a representation of the endomorphisms of the adjoint module. -/
noncomputable def cas : Module.End ℂ M :=
  - ∑ a : Root, ρ (X a.1) * ρ (X (-a.1)) + ∑ k, ρ (K (ee k)) * ρ (K (ee k))

/-- The reflection in a root as a permutation of the roots. -/
def reflR (b : Root) : Root ≃ Root :=
  Function.Involutive.toPerm
    (fun a => ⟨srefl b.1 a.1, isRoot_iff.2 (by rw [ip_srefl b.2, a.2.ip_self])⟩)
    (fun a => Subtype.ext (srefl_srefl b.2 a.1))

/-- The permutation `reflR b` is the reflection `srefl b`. -/
theorem reflR_apply (b a : Root) : (reflR b a).1 = srefl b.1 a.1 := rfl

-- The root part of the commutator with the Casimir operator.
private theorem sum_comm_X {b : Q} (hb : IsRoot b) :
    ∑ a : Root, ((ρ (X b) * ρ (X a.1) - ρ (X a.1) * ρ (X b)) * ρ (X (-a.1)) +
      ρ (X a.1) * (ρ (X b) * ρ (X (-a.1)) - ρ (X (-a.1)) * ρ (X b))) =
      - (ρ (K (vec b)) * ρ (X b) + ρ (X b) * ρ (K (vec b))) := by
  have hbb : ¬ IsRoot (b + b) := fun h => by
    have := (isRoot_add hb hb).1 h
    rw [hb.ip_self] at this; omega
  rw [Finset.sum_add_distrib, ← Equiv.sum_comp (reflR ⟨b, hb⟩), ← Finset.sum_add_distrib,
    Finset.sum_eq_single ⟨b, hb⟩]
  · -- the term of `b`
    simp only [reflR_apply]
    have h1 : srefl b b = -b := by rw [srefl, hb.ip_self]; module
    rw [h1, neg_neg, rho_X_X_neg ρ hb]
    noncomm_ring
  · rintro ⟨a, ha⟩ - hab
    simp only [reflR_apply]
    have hab' : a ≠ b := fun h => hab (Subtype.ext h)
    have hr : IsRoot (srefl b a) := isRoot_iff.2 (by rw [ip_srefl hb, ha.ip_self])
    have hipr : ip b (srefl b a) = - ip b a := by
      rw [srefl, ip_sub_right, ip_zsmul_right, hb.ip_self]; ring
    have b1 := ip_ge hb ha
    have b2 := ip_le hb ha
    have b3 : ip b a ≠ 2 := fun h => hab' (by
      have h8 : b + -a = 0 := (add_eq_zero_iff_ip hb ha.neg).2 (by rw [ip_neg_right, h])
      rw [← sub_eq_add_neg, sub_eq_zero] at h8
      exact h8.symm)
    by_cases h1 : ip b a = 1
    · have e1 : srefl b a = a + -b := by rw [srefl, h1]; module
      have e2 : b + srefl b a = a := by rw [e1]; abel
      have e3 : -(srefl b a) = b + -a := by rw [e1]; abel
      rw [rho_X_X_add ρ hb hr (by rw [hipr, h1]), rho_X_X_add ρ hb ha.neg (by
        rw [ip_neg_right, h1]), e2, e3, e1, eps_add_right, eps_neg_right, eps_neg_right,
        eps_self hb, smul_mul_assoc, mul_smul_comm]
      rw [mul_neg_one, neg_smul, neg_add_cancel]
    · rw [rho_X_X_zero ρ hb ha.neg (by rw [ip_neg_right]; omega), mul_zero, add_zero]
      by_cases h2 : ip b a = -2
      · have e1 : srefl b a = b := by
          have h3 : b + a = 0 := (add_eq_zero_iff_ip hb ha).2 h2
          have h4 : a = -b := (neg_eq_of_add_eq_zero_right h3).symm
          rw [srefl, h2, h4]; module
        rw [e1, sub_self, zero_mul]
      · rw [rho_X_X_zero ρ hb hr (by rw [hipr]; omega), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_comm_K {b : Q} (hb : IsRoot b) :
    ∑ k, ((ρ (X b) * ρ (K (ee k)) - ρ (K (ee k)) * ρ (X b)) * ρ (K (ee k)) +
      ρ (K (ee k)) * (ρ (X b) * ρ (K (ee k)) - ρ (K (ee k)) * ρ (X b))) =
      - (ρ (K (vec b)) * ρ (X b) + ρ (X b) * ρ (K (vec b))) := by
  have h : ∀ k, ρ (X b) * ρ (K (ee k)) - ρ (K (ee k)) * ρ (X b) = -(vec b k • ρ (X b)) := by
    intro k
    rw [← neg_sub, rho_K_X ρ _ hb, pr_ee]
  simp only [h]
  rw [K_eq_sum (vec b), map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  abel

private theorem comm_id {R : Type*} [Ring R] (x y z : R) :
    (x * y - y * x) * z + y * (x * z - z * x) = x * (y * z) - y * z * x := by noncomm_ring

private theorem comb_id {R : Type*} [Ring R] {x S T z : R} (h1 : x * S - S * x = z)
    (h2 : x * T - T * x = z) : x * (-S + T) = (-S + T) * x := by
  have : x * (-S + T) - (-S + T) * x = (x * T - T * x) - (x * S - S * x) := by noncomm_ring
  rw [← sub_eq_zero, this, h1, h2, sub_self]

private theorem comm_sum_X {b : Q} (hb : IsRoot b) :
    ρ (X b) * (∑ a : Root, ρ (X a.1) * ρ (X (-a.1))) -
      (∑ a : Root, ρ (X a.1) * ρ (X (-a.1))) * ρ (X b) =
      - (ρ (K (vec b)) * ρ (X b) + ρ (X b) * ρ (K (vec b))) := by
  rw [← sum_comm_X ρ hb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (comm_id (R := Module.End ℂ M) (ρ (X b)) (ρ (X a.1)) (ρ (X (-a.1)))).symm

private theorem comm_sum_K {b : Q} (hb : IsRoot b) :
    ρ (X b) * (∑ k, ρ (K (ee k)) * ρ (K (ee k))) -
      (∑ k, ρ (K (ee k)) * ρ (K (ee k))) * ρ (X b) =
      - (ρ (K (vec b)) * ρ (X b) + ρ (X b) * ρ (K (vec b))) := by
  rw [← sum_comm_K ρ hb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (comm_id (R := Module.End ℂ M) (ρ (X b)) (ρ (K (ee a))) (ρ (K (ee a)))).symm

/-- The Casimir operator commutes with the operators of the roots. -/
theorem cas_comm_X {b : Q} (hb : IsRoot b) : ρ (X b) * cas ρ = cas ρ * ρ (X b) :=
  comb_id (comm_sum_X ρ hb) (comm_sum_K ρ hb)

end Casimir

/-! ### Positive roots -/

/-- The pairing `ip x y` is the sum of the products `x i * ip (al i) y`. -/
theorem ip_eq_sum (x y : Q) : ip x y = ∑ i, x i * ip (al i) y := by
  simp only [Fin.sum_univ_eight]
  simp [ip, B, al]
  ring

/-- A positive root is simple, or a simple root plus a positive root pairing to `-1` with it. -/
theorem pos_root_step {a : Q} (ha : IsRoot a) (hpos : ∀ j, 0 ≤ a j) :
    ∃ i, a = al i ∨ (IsRoot (a - al i) ∧ (∀ j, 0 ≤ (a - al i) j) ∧ ip (al i) (a - al i) = -1) := by
  have h1 := ip_eq_sum a a
  rw [ha.ip_self] at h1
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i * ip (al i) a := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i
    omega
  have h2 : 0 < a i := lt_of_le_of_ne (hpos i) fun h => by rw [← h, zero_mul] at hi; omega
  have h3 : 0 < ip (al i) a := (pos_iff_pos_of_mul_pos hi).1 h2
  have h4 := ip_le (isRoot_al i) ha
  refine ⟨i, ?_⟩
  by_cases h5 : ip (al i) a = 2
  · left
    have h8 : al i + -a = 0 :=
      (add_eq_zero_iff_ip (isRoot_al i) ha.neg).2 (by rw [ip_neg_right, h5])
    rw [← sub_eq_add_neg, sub_eq_zero] at h8
    exact h8.symm
  · right
    have h6 : ip (al i) a = 1 := by omega
    have h7 : IsRoot (a - al i) := by
      rw [sub_eq_add_neg, add_comm]
      exact (isRoot_add (isRoot_al i).neg ha).2 (by rw [ip_neg_left, h6])
    refine ⟨h7, fun j => ?_, by rw [ip_sub_right, h6, (isRoot_al i).ip_self]; norm_num⟩
    by_cases hj : j = i
    · subst hj; simp only [Pi.sub_apply, al, Pi.single_eq_same]; omega
    · simp only [Pi.sub_apply, al, Pi.single_eq_of_ne hj]; have := hpos j; omega

/-- The coordinates of a root are all nonnegative or all nonpositive. -/
theorem root_pos_or_neg {a : Q} (ha : IsRoot a) : (∀ j, 0 ≤ a j) ∨ ∀ j, 0 ≤ (-a) j := by
  set b : Q := fun j => max (a j) 0 with hb
  set c : Q := fun j => max (-a j) 0 with hc
  have h1 : a = b - c := by
    funext j; simp only [hb, hc, Pi.sub_apply]; omega
  have hb0 : ∀ j, 0 ≤ b j := fun j => le_max_right _ _
  have hc0 : ∀ j, 0 ≤ c j := fun j => le_max_right _ _
  have h0 : ∀ j, b j * c j = 0 := fun j => by
    simp only [hb, hc]
    rcases le_total (a j) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (show -a j ≤ 0 by omega), mul_zero]
  have hbc : ip b c ≤ 0 := by
    have p : ∀ i j, 0 ≤ b i * c j := fun i j => mul_nonneg (hb0 i) (hc0 j)
    simp only [ip, B]
    have e := fun j => (mul_comm (c j) (b j)).trans (h0 j)
    rw [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7]
    nlinarith [p 0 2, p 1 3, p 2 3, p 3 4, p 4 5, p 5 6, p 6 7, p 2 0, p 3 1, p 3 2, p 4 3, p 5 4,
      p 6 5, p 7 6]
  have h2 := ha.ip_self
  rw [h1, ip_sub_left, ip_sub_right, ip_sub_right, ip_comm c b] at h2
  have hb1 := ip_self_nonneg b
  have hc1 := ip_self_nonneg c
  have hb2 := ip_self b
  have hc2 := ip_self c
  have h3 : ip b b = 0 ∨ ip c c = 0 := by omega
  rcases h3 with h3 | h3
  · right
    intro j
    have := eq_zero_of_ip_self h3
    rw [h1, this]
    simpa using hc0 j
  · left
    intro j
    have := eq_zero_of_ip_self h3
    rw [h1, this]
    simpa using hb0 j

end MathlibExt.Algebra.Lie.E8TensorSquare
