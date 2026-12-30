/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The adjoint operators of type `E₈`

The root lattice of type `E₈` in simple root coordinates, its bilinear form, and explicit root and
Cartan operators on the space spanned by the roots and an eight-dimensional Cartan part, with the
sign cocycle `(-1) ^ B a b`. The brackets of all these operators are computed.
-/

@[expose] public section

open Module Set

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The root lattice of type `E₈`, in coordinates with respect to the simple roots. -/
abbrev Q := Fin 8 → ℤ

/-- An integral bilinear form on the root lattice whose symmetrization is `ip`. -/
def B (x y : Q) : ℤ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7
    - x 0 * y 2 - x 1 * y 3 - x 2 * y 3 - x 3 * y 4 - x 4 * y 5 - x 5 * y 6 - x 6 * y 7

/-- The symmetric bilinear form of the root lattice, `ip x y = B x y + B y x`. -/
def ip (x y : Q) : ℤ := B x y + B y x

/-- Twice the standard coordinates of a lattice vector. -/
def vec2 (x : Q) : Fin 8 → ℤ :=
  ![x 0 + 2 * x 1 - 2 * x 2, -x 0 + 2 * x 1 + 2 * x 2 - 2 * x 3, -x 0 + 2 * x 3 - 2 * x 4,
    -x 0 + 2 * x 4 - 2 * x 5, -x 0 + 2 * x 5 - 2 * x 6, -x 0 + 2 * x 6 - 2 * x 7,
    -x 0 + 2 * x 7, x 0]

/-- The dot product of the doubled coordinates of two lattice vectors is four times `ip`. -/
theorem vec2_dot (x y : Q) : ∑ k, vec2 x k * vec2 y k = 4 * ip x y := by
  simp only [vec2, ip, B, Fin.sum_univ_eight]
  simp
  ring

/-- Doubled coordinates are additive. -/
theorem vec2_add (x y : Q) (k : Fin 8) : vec2 (x + y) k = vec2 x k + vec2 y k := by
  fin_cases k <;> simp [vec2] <;> ring

/-- Doubled coordinates commute with negation. -/
theorem vec2_neg (x : Q) (k : Fin 8) : vec2 (-x) k = - vec2 x k := by
  fin_cases k <;> simp [vec2] <;> ring

/-- The form `ip` is symmetric. -/
theorem ip_comm (x y : Q) : ip x y = ip y x := by simp only [ip]; ring

private theorem B_add_left (x y z : Q) : B (x + y) z = B x z + B y z := by
  simp only [B, Pi.add_apply]; ring
private theorem B_add_right (x y z : Q) : B x (y + z) = B x y + B x z := by
  simp only [B, Pi.add_apply]; ring
private theorem B_neg_left (x y : Q) : B (-x) y = - B x y := by
  simp only [B, Pi.neg_apply]; ring
private theorem B_neg_right (x y : Q) : B x (-y) = - B x y := by
  simp only [B, Pi.neg_apply]; ring

/-- The form `ip` is additive in its first argument. -/
theorem ip_add_left (x y z : Q) : ip (x + y) z = ip x z + ip y z := by
  simp only [ip, B_add_left, B_add_right]; ring

/-- The form `ip` is additive in its second argument. -/
theorem ip_add_right (x y z : Q) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip, B_add_left, B_add_right]; ring

/-- Negating the first argument negates `ip`. -/
theorem ip_neg_left (x y : Q) : ip (-x) y = - ip x y := by
  simp only [ip, B_neg_left, B_neg_right]; ring

/-- Negating the second argument negates `ip`. -/
theorem ip_neg_right (x y : Q) : ip x (-y) = - ip x y := by
  simp only [ip, B_neg_left, B_neg_right]; ring

/-- The norm `ip x x` is twice `B x x`. -/
theorem ip_self (x : Q) : ip x x = 2 * B x x := by simp only [ip]; ring

/-- A lattice vector whose doubled coordinates all vanish is zero. -/
theorem eq_zero_of_vec2 {x : Q} (h : ∀ k, vec2 x k = 0) : x = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp [vec2] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  fin_cases i <;> simp <;> omega

/-- The norm `ip x x` is nonnegative. -/
theorem ip_self_nonneg (x : Q) : 0 ≤ ip x x := by
  have h := vec2_dot x x
  have : 0 ≤ ∑ k, vec2 x k * vec2 x k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  omega

/-- A lattice vector of norm `0` is zero. -/
theorem eq_zero_of_ip_self {x : Q} (h : ip x x = 0) : x = 0 := by
  have h1 := vec2_dot x x
  rw [h, mul_zero, Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _] at h1
  exact eq_zero_of_vec2 fun k => mul_self_eq_zero.1 (h1 k (Finset.mem_univ _))

/-- A lattice vector is a root if `B x x = 1`, that is, if its norm `ip x x` is `2`. -/
def IsRoot (x : Q) : Prop := B x x = 1

/-- Being a root is decidable. -/
instance instDecidablePredIsRoot : DecidablePred IsRoot :=
  fun x => inferInstanceAs (Decidable (B x x = 1))

/-- A root has norm `2`. -/
theorem IsRoot.ip_self {x : Q} (h : IsRoot x) : ip x x = 2 := by
  rw [E8TensorSquare.ip_self, h]; norm_num

/-- The negative of a root is a root. -/
theorem IsRoot.neg {x : Q} (h : IsRoot x) : IsRoot (-x) := by
  simpa [IsRoot, B_neg_left, B_neg_right] using h

private theorem not_isRoot_zero : ¬ IsRoot 0 := by simp [IsRoot, B]

/-- The norm of a sum is the sum of the norms plus twice the pairing. -/
theorem ip_add_self (x y : Q) : ip (x + y) (x + y) = ip x x + ip y y + 2 * ip x y := by
  rw [ip_add_left, ip_add_right, ip_add_right, ip_comm y x]; ring

/-- A lattice vector is a root exactly when its norm is `2`. -/
theorem isRoot_iff {x : Q} : IsRoot x ↔ ip x x = 2 := by
  rw [ip_self]; unfold IsRoot; omega

/-- The sum of two roots is a root exactly when their pairing is `-1`. -/
theorem isRoot_add {x y : Q} (hx : IsRoot x) (hy : IsRoot y) : IsRoot (x + y) ↔ ip x y = -1 := by
  rw [isRoot_iff, ip_add_self, hx.ip_self, hy.ip_self]; omega

/-- Two roots add up to zero exactly when their pairing is `-2`. -/
theorem add_eq_zero_iff_ip {x y : Q} (hx : IsRoot x) (hy : IsRoot y) :
    x + y = 0 ↔ ip x y = -2 := by
  constructor
  · intro h
    have : y = -x := (neg_eq_of_add_eq_zero_right h).symm
    rw [this, ip_neg_right, hx.ip_self]
  · intro h
    apply eq_zero_of_ip_self
    rw [ip_add_self, hx.ip_self, hy.ip_self, h]; norm_num

/-- Two roots pair to at least `-2`. -/
theorem ip_ge {x y : Q} (hx : IsRoot x) (hy : IsRoot y) : -2 ≤ ip x y := by
  have := ip_self_nonneg (x + y)
  rw [ip_add_self, hx.ip_self, hy.ip_self] at this
  omega

/-- Two roots pair to at most `2`. -/
theorem ip_le {x y : Q} (hx : IsRoot x) (hy : IsRoot y) : ip x y ≤ 2 := by
  have := ip_ge hx hy.neg
  rw [ip_neg_right] at this
  omega

/-- The sign `(-1) ^ B x y` as a complex number. -/
noncomputable def eps (x y : Q) : ℂ := (-1 : ℂ) ^ (B x y)

/-- The sign `eps` is multiplicative in its first argument. -/
theorem eps_add_left (x y z : Q) : eps (x + y) z = eps x z * eps y z := by
  rw [eps, B_add_left, zpow_add₀ (by norm_num)]; rfl

/-- The sign `eps` is multiplicative in its second argument. -/
theorem eps_add_right (x y z : Q) : eps x (y + z) = eps x y * eps x z := by
  rw [eps, B_add_right, zpow_add₀ (by norm_num)]; rfl

/-- The square of the sign `eps x y` is `1`. -/
theorem eps_mul_self (x y : Q) : eps x y * eps x y = 1 := by
  rw [eps, ← mul_zpow]; norm_num

/-- Negating the first argument does not change `eps`. -/
theorem eps_neg_left (x y : Q) : eps (-x) y = eps x y := by
  rw [eps, B_neg_left, zpow_neg, ← inv_zpow, inv_neg_one]; rfl

/-- Negating the second argument does not change `eps`. -/
theorem eps_neg_right (x y : Q) : eps x (-y) = eps x y := by
  rw [eps, B_neg_right, zpow_neg, ← inv_zpow, inv_neg_one]; rfl

/-- For a root `x` the sign `eps x x` is `-1`. -/
theorem eps_self {x : Q} (hx : IsRoot x) : eps x x = -1 := by
  rw [eps, show B x x = 1 from hx, zpow_one]
private theorem eps_comm (x y : Q) : eps x y = (-1 : ℂ) ^ (ip x y) * eps y x := by
  rw [ip, zpow_add₀ (by norm_num), mul_assoc]
  change _ = eps x y * (eps y x * eps y x)
  rw [eps_mul_self, mul_one]

/-- The sign `eps x y` is nonzero. -/
theorem eps_ne_zero (x y : Q) : eps x y ≠ 0 := zpow_ne_zero _ (by norm_num)

/-- The type of roots. -/
abbrev Root := {x : Q // IsRoot x}

/-- There are finitely many roots. -/
instance instFiniteRoot : Finite Root := by
  let φ : Root → (Fin 8 → Finset.Icc (-2 : ℤ) 2) := fun x k => ⟨vec2 x.1 k, by
    have h1 := vec2_dot x.1 x.1
    rw [x.2.ip_self] at h1
    have h2 : vec2 x.1 k * vec2 x.1 k ≤ ∑ k, vec2 x.1 k * vec2 x.1 k :=
      Finset.single_le_sum (f := fun k => vec2 x.1 k * vec2 x.1 k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [h1] at h2
    rw [Finset.mem_Icc]
    constructor <;> nlinarith⟩
  refine Finite.of_injective φ fun x y hxy => ?_
  have h : ∀ k, vec2 (x.1 + -y.1) k = 0 := fun k => by
    have := congrArg Subtype.val (congrFun hxy k)
    simp only [φ] at this
    rw [vec2_add, vec2_neg, this]; ring
  have := eq_zero_of_vec2 h
  exact Subtype.ext (by rwa [← sub_eq_add_neg, sub_eq_zero] at this)

/-- The roots form a `Fintype`. -/
noncomputable instance instFintypeRoot : Fintype Root := Fintype.ofFinite _

/-- The space of the adjoint module: eight Cartan coordinates and one coordinate for every root. -/
abbrev Ad := EuclideanSpace ℂ (Fin 8 ⊕ Root)

/-- The basis vector of the root `x`, and zero if `x` is not a root. -/
noncomputable def rvec (x : Q) : Ad :=
  if h : IsRoot x then EuclideanSpace.single (Sum.inr ⟨x, h⟩) 1 else 0

/-- The vector of the Cartan part with coordinates `u`. -/
noncomputable def cvec (u : Fin 8 → ℂ) : Ad := ∑ k, u k • EuclideanSpace.single (Sum.inl k) 1

/-- The standard coordinates of a lattice vector, as complex numbers. -/
noncomputable def vec (x : Q) : Fin 8 → ℂ := fun k => (vec2 x k : ℂ) / 2

/-- The pairing of a lattice vector with a vector of Cartan coordinates. -/
noncomputable def pr (x : Q) (u : Fin 8 → ℂ) : ℂ := ∑ k, vec x k * u k

/-- The vector `rvec x` is zero when `x` is not a root. -/
theorem rvec_of_not {x : Q} (h : ¬ IsRoot x) : rvec x = 0 := by simp [rvec, h]

/-- The vector `rvec 0` is zero. -/
theorem rvec_zero : rvec 0 = 0 := rvec_of_not not_isRoot_zero

private theorem cvec_add (u v : Fin 8 → ℂ) : cvec (u + v) = cvec u + cvec v := by
  simp [cvec, add_smul, Finset.sum_add_distrib]

/-- The map `cvec` commutes with negation. -/
theorem cvec_neg (u : Fin 8 → ℂ) : cvec (-u) = - cvec u := by
  simp [cvec, neg_smul]

/-- The map `cvec` sends zero to zero. -/
theorem cvec_zero : cvec 0 = 0 := by simp [cvec]

/-- The Cartan vector of a unit coordinate vector is the corresponding basis vector. -/
theorem cvec_single (k : Fin 8) :
    cvec (Pi.single k 1) = EuclideanSpace.single (Sum.inl k) 1 := by
  rw [cvec, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- The vector `rvec` of an element of `Root` is the corresponding basis vector. -/
theorem rvec_coe (b : Root) : rvec b.1 = EuclideanSpace.single (Sum.inr b) 1 := by
  rw [rvec, dite_eq_left b.2]

private theorem vec_add (x y : Q) : vec (x + y) = vec x + vec y := by
  funext k; simp only [vec, vec2_add, Pi.add_apply]; push_cast; ring

/-- Standard coordinates commute with negation. -/
theorem vec_neg (x : Q) : vec (-x) = - vec x := by
  funext k; simp only [vec, vec2_neg, Pi.neg_apply]; push_cast; ring

/-- Pairing with the standard coordinates of `y` gives `ip x y`. -/
theorem pr_vec (x y : Q) : pr x (vec y) = ip x y := by
  have h := vec2_dot x y
  have h' : (∑ k, (vec2 x k : ℂ) * vec2 y k) = 4 * ip x y := by exact_mod_cast h
  have : pr x (vec y) = (∑ k, (vec2 x k : ℂ) * vec2 y k) / 4 := by
    rw [pr, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [vec]; ring
  rw [this, h']; ring

private theorem pr_add_left (x y : Q) (u : Fin 8 → ℂ) : pr (x + y) u = pr x u + pr y u := by
  simp [pr, vec_add, add_mul, Finset.sum_add_distrib]

/-- Negating the lattice vector negates `pr`. -/
theorem pr_neg_left (x : Q) (u : Fin 8 → ℂ) : pr (-x) u = - pr x u := by
  simp [pr, vec_neg]

/-- The pairing `pr` is additive in the Cartan coordinates. -/
theorem pr_add_right (x : Q) (u v : Fin 8 → ℂ) : pr x (u + v) = pr x u + pr x v := by
  simp [pr, mul_add, Finset.sum_add_distrib]

/-- The operator of `a` on the adjoint module, given on the basis of Cartan and root vectors. -/
noncomputable def X (a : Q) : Ad →ₗ[ℂ] Ad :=
  (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis.constr ℂ
    (Sum.elim (fun k => -(vec a k) • rvec a)
      (fun b => eps a b.1 • rvec (a + b.1) - if a + b.1 = 0 then cvec (vec a) else 0))

/-- The operator `X a` sends the Cartan vector of `u` to `-(pr a u)` times `rvec a`. -/
theorem X_cvec (a : Q) (u : Fin 8 → ℂ) : X a (cvec u) = -(pr a u) • rvec a := by
  have h : ∀ k, X a (EuclideanSpace.single (Sum.inl k) 1) = -(vec a k) • rvec a := by
    intro k
    simp [X]
  simp only [cvec, map_sum, map_smul, h, pr, smul_smul, ← Finset.sum_smul, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The value of `X a` on the root vector of `b`, with a Cartan correction when `a + b = 0`. -/
theorem X_rvec (a : Q) {b : Q} (hb : IsRoot b) :
    X a (rvec b) = eps a b • rvec (a + b) - if a + b = 0 then cvec (vec a) else 0 := by
  rw [rvec, dite_eq_left hb]
  simp [X]

/-- Two linear maps on the adjoint module agreeing on Cartan and root vectors are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {φ ψ : Ad →ₗ[ℂ] M}
    (h1 : ∀ u, φ (cvec u) = ψ (cvec u)) (h2 : ∀ b, IsRoot b → φ (rvec b) = ψ (rvec b)) :
    φ = ψ := by
  refine (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis.ext fun i => ?_
  rcases i with k | b
  · simpa [cvec_single] using h1 (Pi.single k 1)
  · simpa [rvec_coe] using h2 b.1 b.2

/-- The Cartan operator of `u`: zero on the Cartan part and the scalar `pr b u` on `rvec b`. -/
noncomputable def K (u : Fin 8 → ℂ) : Ad →ₗ[ℂ] Ad :=
  (EuclideanSpace.basisFun (Fin 8 ⊕ Root) ℂ).toBasis.constr ℂ
    (Sum.elim (fun _ => 0) (fun b => pr b.1 u • rvec b.1))

/-- The Cartan operators vanish on the Cartan part. -/
theorem K_cvec (u v : Fin 8 → ℂ) : K u (cvec v) = 0 := by
  have h : ∀ k, K u (EuclideanSpace.single (Sum.inl k) 1) = 0 := by
    intro k
    simp [K]
  simp only [cvec, map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

/-- The Cartan operator of `u` multiplies the root vector of `b` by `pr b u`. -/
theorem K_rvec (u : Fin 8 → ℂ) {b : Q} (hb : IsRoot b) : K u (rvec b) = pr b u • rvec b := by
  conv_lhs => rw [rvec, dite_eq_left hb]
  simp [K]

private theorem isRoot_add3 {a b c : Q} (ha : IsRoot a) (hb : IsRoot b) (hc : IsRoot c) :
    IsRoot (a + b + c) ↔ ip a b + ip b c + ip a c = -2 := by
  rw [isRoot_iff, ip_add_self, ip_add_self, ha.ip_self, hb.ip_self, hc.ip_self, ip_add_left]
  omega

private theorem add3_eq_zero {a b c : Q} (ha : IsRoot a) (hb : IsRoot b) (hc : IsRoot c) :
    a + b + c = 0 ↔ ip a b + ip b c + ip a c = -3 := by
  constructor
  · intro h
    have h1 : ip (a + b + c) (a + b + c) = 0 := by rw [h]; simp [ip, B]
    rw [ip_add_self, ip_add_self, ha.ip_self, hb.ip_self, hc.ip_self, ip_add_left] at h1
    omega
  · intro h
    apply eq_zero_of_ip_self
    rw [ip_add_self, ip_add_self, ha.ip_self, hb.ip_self, hc.ip_self, ip_add_left]
    omega

private theorem X_X_cvec (a : Q) {b : Q} (hb : IsRoot b) (u : Fin 8 → ℂ) :
    X a (X b (cvec u)) =
      -(pr b u) • (eps a b • rvec (a + b) - if a + b = 0 then cvec (vec a) else 0) := by
  rw [X_cvec, map_smul, X_rvec a hb]

private theorem X_X_rvec {a b c : Q} (hb : IsRoot b) (hc : IsRoot c) :
    X a (X b (rvec c)) =
      if ip b c = -1 then
        (eps b c * eps a (b + c)) • rvec (a + b + c) -
          (if a + b + c = 0 then eps b c • cvec (vec a) else 0)
      else if b + c = 0 then (ip a b : ℂ) • rvec a else 0 := by
  rw [X_rvec b hc]
  by_cases h1 : ip b c = -1
  · have h2 : IsRoot (b + c) := (isRoot_add hb hc).2 h1
    have h3 : b + c ≠ 0 := fun h => not_isRoot_zero (h ▸ h2)
    rw [ite_eq_left h1, ite_eq_right h3, sub_zero, map_smul, X_rvec a h2, smul_sub, smul_smul,
      add_assoc]
    split_ifs <;> simp
  · rw [ite_eq_right h1, rvec_of_not (fun h => h1 ((isRoot_add hb hc).1 h)), smul_zero, zero_sub]
    split_ifs with h2
    · rw [map_neg, X_cvec, pr_vec, neg_smul, neg_neg]
    · simp

/-- The sign `eps` is symmetric at two vectors whose pairing is even. -/
theorem eps_comm_of_even {a b : Q} (h : Even (ip a b)) : eps a b = eps b a := by
  rw [eps_comm, h.neg_one_zpow, one_mul]

/-- The sign `eps` is antisymmetric at two vectors whose pairing is odd. -/
theorem eps_comm_of_odd {a b : Q} (h : Odd (ip a b)) : eps a b = - eps b a := by
  rw [eps_comm, h.neg_one_zpow, neg_one_mul]

/-- A root is nonzero. -/
theorem IsRoot.ne_zero {a : Q} (ha : IsRoot a) : a ≠ 0 := fun h => not_isRoot_zero (h ▸ ha)

private theorem lie_X_X_add_aux1 {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : ip a b = -1) :
    X a (X b (rvec (-b))) - X b (X a (rvec (-b))) = eps a b • X (a + b) (rvec (-b)) := by
  have hab' : IsRoot (a + b) := (isRoot_add ha hb).2 hab
  have h1 : ¬ IsRoot (a + -b) := fun h => by
    have := (isRoot_add ha hb.neg).1 h
    rw [ip_neg_right, hab] at this
    omega
  have h2 : a + -b ≠ 0 := fun h => by
    have := (add_eq_zero_iff_ip ha hb.neg).1 h
    rw [ip_neg_right, hab] at this
    omega
  rw [X_rvec b hb.neg, X_rvec a hb.neg, X_rvec _ hb.neg, add_neg_cancel, add_neg_cancel_right,
    ite_eq_left rfl, ite_eq_right h2, ite_eq_right ha.ne_zero, rvec_of_not h1, rvec_zero, smul_zero,
    smul_zero, sub_zero, map_zero, sub_zero, zero_sub, sub_zero, map_neg, X_cvec, pr_vec, hab,
    eps_neg_right, eps_add_left, eps_self hb, smul_smul, mul_neg_one, mul_neg, eps_mul_self]
  simp

private theorem lie_X_X_add_aux2 {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : ip a b = -1) :
    X a (X b (rvec (-a))) - X b (X a (rvec (-a))) = eps a b • X (a + b) (rvec (-a)) := by
  have hba : ip b a = -1 := by rw [ip_comm]; exact hab
  have h := lie_X_X_add_aux1 hb ha hba
  rw [eps_comm_of_odd (a := a) (b := b) (by rw [hab]; decide), add_comm a b, neg_smul, ← h,
    neg_sub]

private theorem lie_X_X_add_aux3 {a b c : Q} (ha : IsRoot a) (hb : IsRoot b) (hc : IsRoot c)
    (hab : ip a b = -1) (p2 : ip b c ≠ -2) (q2 : ip a c ≠ -2) :
    X a (X b (rvec c)) - X b (X a (rvec c)) = eps a b • X (a + b) (rvec c) := by
  have hs : eps a b = - eps b a := eps_comm_of_odd (by rw [hab]; decide)
  have e1 : b + a + c = a + b + c := by abel
  have r3 := isRoot_add3 ha hb hc
  have z3 := add3_eq_zero ha hb hc
  have b1 := ip_ge hb hc
  have b2 := ip_ge ha hc
  have zb' : b + c ≠ 0 := fun h => p2 ((add_eq_zero_iff_ip hb hc).1 h)
  have za' : a + c ≠ 0 := fun h => q2 ((add_eq_zero_iff_ip ha hc).1 h)
  rw [hab] at r3 z3
  rw [X_X_rvec hb hc, X_X_rvec ha hc, X_rvec _ hc, e1, ite_eq_right zb', ite_eq_right za',
    eps_add_left, eps_add_right, eps_add_right]
  by_cases p1 : ip b c = -1
  · rw [ite_eq_left p1]
    by_cases q1 : ip a c = -1
    · have h0 : a + b + c = 0 := z3.2 (by rw [p1, q1]; norm_num)
      have hc' : c = -(a + b) := (neg_eq_of_add_eq_zero_right h0).symm
      rw [ite_eq_left q1, ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, h0, rvec_zero, smul_zero,
        smul_zero, smul_zero, zero_sub, zero_sub, zero_sub]
      have e2 : eps b c = eps a b := by
        rw [hc', eps_neg_right, eps_add_right, eps_self hb, hs]; ring
      have e3 : eps a c = - eps a b := by
        rw [hc', eps_neg_right, eps_add_right, eps_self ha]; ring
      rw [e2, e3, vec_add, cvec_add, neg_smul, neg_neg, smul_neg, smul_add, neg_add,
        sub_eq_add_neg]
    · have h0 : a + b + c ≠ 0 := fun h => by have := z3.1 h; omega
      rw [ite_eq_right q1, ite_eq_right h0, ite_eq_right h0, sub_zero, sub_zero, sub_zero,
        smul_smul, show eps b c * (eps a b * eps a c) = eps a b * (eps a c * eps b c) by ring]
  · rw [ite_eq_right p1]
    by_cases q1 : ip a c = -1
    · have h0 : a + b + c ≠ 0 := fun h => by have := z3.1 h; omega
      rw [ite_eq_left q1, ite_eq_right h0, ite_eq_right h0, sub_zero, sub_zero, zero_sub, smul_smul,
        ← neg_smul, hs,
        show -(eps a c * (eps b a * eps b c)) = -eps b a * (eps a c * eps b c) by ring]
    · have h0 : a + b + c ≠ 0 := fun h => by have := z3.1 h; omega
      have h1 : ¬ IsRoot (a + b + c) := fun h => by have := r3.1 h; omega
      rw [ite_eq_right q1, ite_eq_right h0, rvec_of_not h1, smul_zero, sub_zero, smul_zero]

/-- For roots `a`, `b` pairing to `-1` the commutator of `X a`, `X b` is `eps a b • X (a + b)`. -/
theorem lie_X_X_add {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : ip a b = -1) :
    X a ∘ₗ X b - X b ∘ₗ X a = eps a b • X (a + b) := by
  have hs : eps a b = - eps b a := eps_comm_of_odd (by rw [hab]; decide)
  have hab' : IsRoot (a + b) := (isRoot_add ha hb).2 hab
  have hne : a + b ≠ 0 := hab'.ne_zero
  refine hom_ext (fun u => ?_) fun c hc => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [X_X_cvec a hb, X_X_cvec b ha, X_cvec, ite_eq_right hne, ite_eq_right (by rwa [add_comm]),
      pr_add_left, hs, add_comm b a]
    module
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    by_cases p2 : ip b c = -2
    · have hc' : c = -b := (neg_eq_of_add_eq_zero_right ((add_eq_zero_iff_ip hb hc).2 p2)).symm
      rw [hc']; exact lie_X_X_add_aux1 ha hb hab
    · by_cases q2 : ip a c = -2
      · have hc' : c = -a := (neg_eq_of_add_eq_zero_right ((add_eq_zero_iff_ip ha hc).2 q2)).symm
        rw [hc']; exact lie_X_X_add_aux2 ha hb hab
      · exact lie_X_X_add_aux3 ha hb hc hab p2 q2

/-- For a root `a` the commutator of `X a` and `X (-a)` is `-K (vec a)`. -/
theorem lie_X_X_neg {a : Q} (ha : IsRoot a) :
    X a ∘ₗ X (-a) - X (-a) ∘ₗ X a = - K (vec a) := by
  refine hom_ext (fun u => ?_) fun c hc => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
    rw [X_X_cvec a ha.neg, X_X_cvec (-a) ha, K_cvec, ite_eq_left (by abel), ite_eq_left (by abel),
      add_neg_cancel, neg_add_cancel, rvec_zero, pr_neg_left, vec_neg, cvec_neg]
    module
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
    rw [K_rvec _ hc, pr_vec]
    by_cases p2 : c = a
    · subst p2
      have h1 : ¬ IsRoot (c + c) := fun h => by
        have := (isRoot_add ha ha).1 h
        rw [ha.ip_self] at this; omega
      have h2 : c + c ≠ 0 := fun h => by
        have := (add_eq_zero_iff_ip ha ha).1 h
        rw [ha.ip_self] at this; omega
      rw [X_rvec _ ha, X_rvec _ ha, neg_add_cancel, ite_eq_left rfl, ite_eq_right h2, rvec_zero,
        rvec_of_not h1, smul_zero, smul_zero, sub_zero, map_zero, zero_sub, map_neg, X_cvec,
        pr_vec, ip_neg_right, ha.ip_self]
      simp
    by_cases q2 : c = -a
    · subst q2
      have h1 : ¬ IsRoot (-a + -a) := fun h => by
        have := (isRoot_add ha.neg ha.neg).1 h
        rw [ha.neg.ip_self] at this; omega
      have h2 : -a + -a ≠ 0 := fun h => by
        have := (add_eq_zero_iff_ip ha.neg ha.neg).1 h
        rw [ha.neg.ip_self] at this; omega
      rw [X_rvec _ ha.neg, X_rvec _ ha.neg, add_neg_cancel, ite_eq_left rfl, ite_eq_right h2,
        rvec_zero, rvec_of_not h1, smul_zero, smul_zero, sub_zero, map_zero, zero_sub, zero_sub,
        map_neg, X_cvec, pr_vec, ip_neg_left, ha.ip_self]
      simp
    have p3 : -a + c ≠ 0 := fun h => p2 (by rwa [neg_add_eq_zero, eq_comm] at h)
    have q3 : a + c ≠ 0 := fun h => q2 (eq_neg_of_add_eq_zero_right h)
    have p4 : ip a c ≠ 2 := fun h => p3 ((add_eq_zero_iff_ip ha.neg hc).2 (by
      rw [ip_neg_left, h]))
    have q4 : ip a c ≠ -2 := fun h => q3 ((add_eq_zero_iff_ip ha hc).2 h)
    have b1 := ip_ge ha hc
    have b2 := ip_le ha hc
    have e1 : a + -a + c = c := by abel
    have e2 : -a + a + c = c := by abel
    rw [X_X_rvec ha.neg hc, X_X_rvec ha hc, e1, e2, ite_eq_right p3, ite_eq_right q3,
      ite_eq_right hc.ne_zero, ite_eq_right hc.ne_zero, ip_neg_left, sub_zero, sub_zero,
      eps_neg_left, eps_neg_left, eps_add_right, eps_add_right, eps_neg_right, eps_self ha,
      ip_comm c a]
    have h5 : eps a c * (-1 * eps a c) = -1 := by
      rw [neg_one_mul, mul_neg, eps_mul_self]
    rw [h5]
    have : ip a c = -1 ∨ ip a c = 0 ∨ ip a c = 1 := by omega
    rcases this with h | h | h <;> rw [h] <;> norm_num

/-- The operators `X a` and `X b` of two roots with nonnegative pairing commute. -/
theorem lie_X_X_zero {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : 0 ≤ ip a b) :
    X a ∘ₗ X b - X b ∘ₗ X a = 0 := by
  have hab' : ¬ IsRoot (a + b) := fun h => by have := (isRoot_add ha hb).1 h; omega
  have hne : a + b ≠ 0 := fun h => by have := (add_eq_zero_iff_ip ha hb).1 h; omega
  have hba : ip b a = ip a b := ip_comm b a
  refine hom_ext (fun u => ?_) fun c hc => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [X_X_cvec a hb, X_X_cvec b ha, ite_eq_right hne, ite_eq_right (by rwa [add_comm]),
      add_comm b a, rvec_of_not hab']
    simp
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    have e1 : b + a + c = a + b + c := by abel
    have r3 := isRoot_add3 ha hb hc
    have z3 := add3_eq_zero ha hb hc
    have b1 := ip_ge hb hc
    have b2 := ip_ge ha hc
    have b3 := ip_le ha hb
    rw [X_X_rvec hb hc, X_X_rvec ha hc, e1, hba]
    have h0 : a + b + c ≠ 0 := fun h => hab' (by
      rw [eq_neg_of_add_eq_zero_left h]; exact hc.neg)
    rw [ite_eq_right h0, ite_eq_right h0, sub_zero, sub_zero, eps_add_right, eps_add_right]
    by_cases p2 : b + c = 0
    · have hc' : c = -b := (neg_eq_of_add_eq_zero_right p2).symm
      have p1 : ip b c = -2 := (add_eq_zero_iff_ip hb hc).1 p2
      have q : ip a c = - ip a b := by rw [hc', ip_neg_right]
      rw [ite_eq_right (by rw [p1]; decide), ite_eq_left p2, q]
      have : ip a b = 0 ∨ ip a b = 1 ∨ ip a b = 2 := by omega
      rcases this with h | h | h
      · have : a + c ≠ 0 := fun h' => by have := (add_eq_zero_iff_ip ha hc).1 h'; omega
        rw [h, ite_eq_right (by decide), ite_eq_right this]; simp
      · have h6 : a + b + c = a := by rw [hc']; abel
        rw [h, ite_eq_left rfl, h6, hc', eps_neg_right, eps_neg_right, eps_self hb,
          eps_comm_of_odd (a := a) (b := b) (by rw [h]; decide), mul_neg_one, neg_mul, mul_neg,
          eps_mul_self]
        simp
      · have h7 : a = b := by
          have h8 : a + -b = 0 := (add_eq_zero_iff_ip ha hb.neg).2 (by rw [ip_neg_right, h])
          rwa [← sub_eq_add_neg, sub_eq_zero] at h8
        rw [h, ite_eq_right (by decide), h7, ite_eq_left p2, sub_self]
    · by_cases q2 : a + c = 0
      · have hc' : c = -a := (neg_eq_of_add_eq_zero_right q2).symm
        have q1 : ip a c = -2 := (add_eq_zero_iff_ip ha hc).1 q2
        have p : ip b c = - ip a b := by rw [hc', ip_neg_right, hba]
        rw [ite_eq_right (show ¬ ip a c = -1 by rw [q1]; decide), ite_eq_left q2, p,
          ite_eq_right p2]
        have : ip a b = 0 ∨ ip a b = 1 ∨ ip a b = 2 := by omega
        rcases this with h | h | h
        · rw [h, ite_eq_right (by decide)]; simp
        · have h6 : a + b + c = b := by rw [hc']; abel
          rw [h, ite_eq_left (by decide), h6, hc', eps_neg_right, eps_neg_right, eps_self ha,
            eps_comm_of_odd (a := a) (b := b) (by rw [h]; decide), mul_neg_one, neg_neg,
            eps_mul_self]
          simp
        · exfalso
          have : b + c = 0 := (add_eq_zero_iff_ip hb hc).2 (by rw [p, h])
          exact p2 this
      · rw [ite_eq_right p2, ite_eq_right q2]
        have p1 : ip b c ≠ -2 := fun h => p2 ((add_eq_zero_iff_ip hb hc).2 h)
        have q1 : ip a c ≠ -2 := fun h => q2 ((add_eq_zero_iff_ip ha hc).2 h)
        by_cases h1 : IsRoot (a + b + c)
        · have h2 := r3.1 h1
          have h3 : ip a b = 0 := by omega
          rw [ite_eq_left (by omega), ite_eq_left (by omega),
            eps_comm_of_even (a := a) (b := b) (by rw [h3]; decide), ← sub_smul]
          rw [show eps b c * (eps b a * eps a c) - eps a c * (eps b a * eps b c) = 0 by ring,
            zero_smul]
        · rw [rvec_of_not h1]; simp

/-- The Cartan operators commute with each other. -/
theorem K_K (u v : Fin 8 → ℂ) : K u ∘ₗ K v = K v ∘ₗ K u := by
  refine hom_ext (fun w => ?_) fun c hc => ?_
  · simp only [LinearMap.comp_apply, K_cvec, map_zero]
  · simp only [LinearMap.comp_apply, K_rvec _ hc, map_smul, smul_smul]
    rw [mul_comm]

/-- For a root `a` the commutator of `K u` and `X a` is `pr a u • X a`. -/
theorem lie_K_X (u : Fin 8 → ℂ) {a : Q} (ha : IsRoot a) :
    K u ∘ₗ X a - X a ∘ₗ K u = pr a u • X a := by
  refine hom_ext (fun w => ?_) fun c hc => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, K_cvec, X_cvec,
      map_smul, K_rvec _ ha, map_zero, sub_zero, smul_smul]
    rw [mul_comm]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, K_rvec _ hc,
      X_rvec _ hc, map_smul, map_sub]
    by_cases h0 : a + c = 0
    · have hc' : c = -a := (neg_eq_of_add_eq_zero_right h0).symm
      rw [ite_eq_left h0, h0, rvec_zero, K_cvec, hc', pr_neg_left]
      simp
    · rw [ite_eq_right h0]
      by_cases h1 : IsRoot (a + c)
      · rw [K_rvec _ h1, pr_add_left, map_zero]
        module
      · rw [rvec_of_not h1]; simp

end MathlibExt.Algebra.Lie.E8TensorSquare
