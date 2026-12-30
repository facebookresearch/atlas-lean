/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TreeAction.FiniteEdges
public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Generators
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# A bound on successive splittings over finite edge groups
-/

universe v

open MonoidAlgebra Matrix
open scoped Matrix

namespace MathlibExt.GroupTheory.TreeAction.Internal.Regular

/-! ## The identity coefficient and the regular norm -/

variable {G : Type*} [Group G]

/-- The involution induced by inversion in the group. -/
noncomputable local instance groupStar : StarRing ℝ[G] where
  star x := mapDomain Inv.inv x
  star_involutive := by
    intro x
    change mapDomain Inv.inv (mapDomain Inv.inv x) = x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, mapDomain_add, hx, hy]
    | single g r => simp [mapDomain_single]
  star_mul := by
    intro x y
    change mapDomain Inv.inv (x * y) = mapDomain Inv.inv y * mapDomain Inv.inv x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x z hx hz => rw [add_mul, mapDomain_add, mapDomain_add, hx, hz, mul_add]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => rw [mul_add, mapDomain_add, mapDomain_add, hy, hz, add_mul]
      | single h s => simp only [single_mul_single, mapDomain_single, mul_inv_rev, mul_comm r s]
  star_add := mapDomain_add _

/-- Inversion of indices commutes with real scalar multiplication. -/
local instance groupStarModule : StarModule ℝ ℝ[G] where
  star_smul r x := by
    rw [star_trivial r]
    change mapDomain Inv.inv (r • x) = r • mapDomain Inv.inv x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, mapDomain_add, mapDomain_add, hx, hy, smul_add]
    | single g s => simp [mapDomain_single, MonoidAlgebra.smul_single]

/-- Coefficients of the adjoint are read at inverse group elements. -/
theorem coeff_star (x : ℝ[G]) (g : G) : (star x).coeff g = x.coeff g⁻¹ := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single h r =>
    change (mapDomain Inv.inv (MonoidAlgebra.single h r)).coeff g = _
    simp [mapDomain_single, Finsupp.single_apply, inv_eq_iff_eq_inv]

/-- Evaluation at the group identity. -/
noncomputable def tr : ℝ[G] →ₗ[ℝ] ℝ where
  toFun x := x.coeff 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity coefficient is a trace. -/
theorem tr_mul (x y : ℝ[G]) : tr (x * y) = tr (y * x) := by
  change (x * y).coeff 1 = (y * x).coeff 1
  rw [coeff_mul_apply_left, coeff_mul_apply_right]
  simp only [mul_one, one_mul, mul_comm]

/-- The identity coefficient of the ring unit is one. -/
@[simp] theorem tr_one : tr (1 : ℝ[G]) = 1 := by
  change (MonoidAlgebra.single (1 : G) (1 : ℝ)).coeff 1 = 1
  simp

/-- The squared regular norm of a group ring element. -/
noncomputable def sq (x : ℝ[G]) : ℝ := tr (star x * x)

/-- The squared regular norm is nonnegative. -/
theorem sq_nonneg (x : ℝ[G]) : 0 ≤ sq x := by
  change 0 ≤ (star x * x).coeff 1
  rw [coeff_mul_apply_right, Finsupp.sum]
  exact Finset.sum_nonneg fun g _ => by
    simp only [one_mul, coeff_star, inv_inv]; exact mul_self_nonneg _

/-- A two-term bound for the squared norm of a sum. -/
theorem sq_add_le (x y : ℝ[G]) : sq (x + y) ≤ 2 * sq x + 2 * sq y := by
  have h := sq_nonneg (x - y)
  unfold sq at *
  simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, map_add, map_sub] at *
  linarith

/-- Real scaling multiplies the squared norm by the square of the scale. -/
theorem sq_smul (r : ℝ) (x : ℝ[G]) : sq (r • x) = r ^ 2 * sq x := by
  unfold sq
  rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]; ring

/-- Left multiplication by a group element preserves the squared regular norm. -/
theorem sq_translate (g : G) (x : ℝ[G]) : sq (MonoidAlgebra.of ℝ G g * x) = sq x := by
  have he : star (MonoidAlgebra.of ℝ G g) = MonoidAlgebra.of ℝ G g⁻¹ :=
    mapDomain_single
  unfold sq
  rw [star_mul, he, mul_assoc, ← mul_assoc (MonoidAlgebra.of ℝ G g⁻¹), ← map_mul,
    inv_mul_cancel, map_one, one_mul]

/-! ## Multiplication bounds for matrices -/

section

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

/-- Sum of the identity coefficients on the diagonal. -/
noncomputable def tau (X : Matrix n n ℝ[G]) : ℝ := tr X.trace

/-- The trace is cyclic on rectangular products. -/
theorem tau_mul (X : Matrix m n ℝ[G]) (Y : Matrix n m ℝ[G]) : tau (X * Y) = tau (Y * X) := by
  simp only [tau, trace, diag_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => tr_mul _ _

/-- The trace is additive. -/
private theorem tau_add (X Y : Matrix n n ℝ[G]) : tau (X + Y) = tau X + tau Y := by
  rw [tau, trace_add, map_add]; rfl

/-- The trace commutes with subtraction. -/
theorem tau_sub (X Y : Matrix n n ℝ[G]) : tau (X - Y) = tau X - tau Y := by
  rw [tau, trace_sub, map_sub]; rfl

/-- The trace commutes with real scaling. -/
theorem tau_smul (r : ℝ) (X : Matrix n n ℝ[G]) : tau (r • X) = r * tau X := by
  rw [tau, trace_smul, map_smul, smul_eq_mul]; rfl

/-- The squared regular norm of a rectangular matrix. -/
noncomputable def mass (X : Matrix m n ℝ[G]) : ℝ := tau (Xᴴ * X)

/-- The squared regular norm is the sum of the entrywise squared norms. -/
theorem mass_eq (X : Matrix m n ℝ[G]) : mass X = ∑ i, ∑ j, sq (X i j) := by
  simp only [mass, tau, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum, sq]
  rw [Finset.sum_comm]

/-- The squared regular norm is nonnegative. -/
theorem mass_nonneg (X : Matrix m n ℝ[G]) : 0 ≤ mass X := by
  rw [mass_eq]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared regular norm of the identity is its size. -/
@[simp] theorem mass_one [DecidableEq n] : mass (1 : Matrix n n ℝ[G]) = Fintype.card n := by
  rw [mass, conjTranspose_one, Matrix.one_mul, tau, trace, map_sum]
  simp

/-- The squared regular norm of the zero matrix vanishes. -/
@[simp] theorem mass_zero : mass (0 : Matrix m n ℝ[G]) = 0 := by simp [mass, tau]

/-- A two-term bound for the squared regular norm of a sum. -/
theorem mass_add (X Y : Matrix m n ℝ[G]) : mass (X + Y) ≤ 2 * mass X + 2 * mass Y := by
  have h := mass_nonneg (X - Y)
  simp only [mass, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, tau_add, tau_sub] at *
  linarith

/-- A two-term bound for the squared regular norm of a difference. -/
theorem mass_sub (X Y : Matrix m n ℝ[G]) : mass (X - Y) ≤ 2 * mass X + 2 * mass Y := by
  simpa only [sub_eq_add_neg, mass, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    using mass_add X (-Y)

/-- A uniform multiplication bound for the squared norm on matrices of any finite width. -/
def Bound (X : Matrix m n ℝ[G]) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (p : Type) [Fintype p] (Z : Matrix n p ℝ[G]), mass (X * Z) ≤ C * mass Z

/-- Addition preserves a squared-norm multiplication bound with a factor of two. -/
theorem Bound.add {X Y : Matrix m n ℝ[G]} {C D : ℝ} (hx : Bound X C) (hy : Bound Y D) :
    Bound (X + Y) (2 * C + 2 * D) := by
  refine ⟨by linarith [hx.1, hy.1], fun p _ Z => ?_⟩
  rw [Matrix.add_mul]
  linarith [mass_add (X * Z) (Y * Z), hx.2 p Z, hy.2 p Z]

/-- Scaling the multiplier scales the bound by the square. -/
theorem Bound.smul {X : Matrix m n ℝ[G]} {C : ℝ} (h : Bound X C) (r : ℝ) :
    Bound (r • X) (r ^ 2 * C) := by
  refine ⟨mul_nonneg (_root_.sq_nonneg r) h.1, fun p _ Z => ?_⟩
  rw [Matrix.smul_mul, mass_eq, mass_eq, mul_assoc]
  simp only [Matrix.smul_apply, sq_smul, ← Finset.mul_sum]
  rw [← mass_eq, ← mass_eq]
  exact mul_le_mul_of_nonneg_left (h.2 p Z) (_root_.sq_nonneg r)

private theorem bound_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (g : G) :
    Bound (Matrix.single i j (MonoidAlgebra.of ℝ G g)) 1 := by
  refine ⟨zero_le_one, fun p _ Z => ?_⟩
  rw [one_mul, mass_eq, mass_eq, Finset.sum_eq_single i]
  · simp only [Matrix.single_mul_apply_same, sq_translate]
    exact Finset.single_le_sum (f := fun k => ∑ l, sq (Z k l))
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · intro k _ hki
    simp only [Matrix.single_mul_apply_of_ne _ _ _ _ _ hki, sq, star_zero, zero_mul, map_zero,
      Finset.sum_const_zero]
  · simp

/-- Every finite matrix over the real group ring has a squared-norm multiplication bound. -/
theorem exists_bound (X : Matrix m n ℝ[G]) : ∃ C, Bound X C := by
  classical
  induction X using Matrix.induction_on' with
  | h_zero => exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
  | h_add _ _ hp hq =>
    obtain ⟨C, hc⟩ := hp
    obtain ⟨D, hd⟩ := hq
    exact ⟨_, hc.add hd⟩
  | h_std_basis i j x =>
    induction x using MonoidAlgebra.induction_on with
    | of g => exact ⟨1, bound_single _ _ g⟩
    | add _ _ hp hq =>
      obtain ⟨C, hc⟩ := hp
      obtain ⟨D, hd⟩ := hq
      rw [Matrix.single_add]; exact ⟨_, hc.add hd⟩
    | smul r _ h =>
      obtain ⟨C, hc⟩ := h
      rw [← Matrix.smul_single]; exact ⟨_, hc.smul r⟩

end

/-! ## A dimension bound for a product -/

section

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

private theorem energy (X : Matrix m n ℝ[G]) (Z : Matrix n p ℝ[G]) (r : ℝ) :
    mass (Z - r • (Xᴴ * (X * Z))) = mass Z - 2 * r * mass (X * Z) +
      r ^ 2 * mass (Xᴴ * (X * Z)) := by
  simp only [mass, conjTranspose_sub, conjTranspose_smul, star_trivial r, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, tau_sub, tau_smul]
  ring

variable [DecidableEq n]

private theorem decrease (X : Matrix m n ℝ[G]) {C r : ℝ} (hc : Bound Xᴴ C)
    (hr : 0 < r) (hsmall : r * C ≤ 1) (Z : Matrix n p ℝ[G]) :
    mass ((1 - r • (Xᴴ * X)) * Z) + r * mass (X * Z) ≤ mass Z := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, energy]
  have h₁ := mul_le_mul_of_nonneg_left (hc.2 _ (X * Z)) (_root_.sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hr.le (mass_nonneg (X * Z)))
  linarith

private theorem power_bound (X : Matrix m n ℝ[G]) {C r : ℝ} (hc : Bound Xᴴ C)
    (hr : 0 < r) (hsmall : r * C ≤ 1) (k : ℕ) :
    mass ((1 - r • (Xᴴ * X)) ^ k) ≤ Fintype.card n := by
  induction k with
  | zero => rw [pow_zero, mass_one]
  | succ k ih =>
    rw [pow_succ']
    have ht := decrease X hc hr hsmall ((1 - r • (Xᴴ * X)) ^ k)
    exact (le_add_of_nonneg_right (mul_nonneg hr.le (mass_nonneg _))).trans (ht.trans ih)

private theorem exists_small (X : Matrix m n ℝ[G]) {C r ε : ℝ} (hc : Bound Xᴴ C)
    (hr : 0 < r) (hsmall : r * C ≤ 1) (he : 0 < ε) :
    ∃ k : ℕ, mass (X * (1 - r • (Xᴴ * X)) ^ k) < ε := by
  let S : Matrix n n ℝ[G] := 1 - r • (Xᴴ * X)
  by_contra! h
  have hdec (k : ℕ) : mass (S ^ k) + k * (r * ε) ≤ Fintype.card n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.cast_succ]
      have h₁ : mass (S * S ^ k) + r * mass (X * S ^ k) ≤ mass (S ^ k) :=
        decrease X hc hr hsmall _
      have h₂ : r * ε ≤ r * mass (X * S ^ k) := mul_le_mul_of_nonneg_left (h k) hr.le
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (Fintype.card n / (r * ε))
  have hgt := (div_lt_iff₀ (mul_pos hr he)).mp hk
  linarith [hdec k, mass_nonneg (S ^ k)]

variable [DecidableEq m]

private theorem defects (X : Matrix m n ℝ[G]) (r : ℝ) (k : ℕ) :
    ∃ D : Matrix m n ℝ[G], 1 - (1 - r • (Xᴴ * X)) ^ k = Xᴴ * D ∧
      1 - (1 - r • (X * Xᴴ)) ^ k = D * Xᴴ := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨D, h₁, h₂⟩ := ih
    refine ⟨r • X + D - r • (D * Xᴴ * X), ?_, ?_⟩
    · have he : (1 - r • (Xᴴ * X)) ^ k = 1 - Xᴴ * D := by rw [← h₁, sub_sub_cancel]
      rw [pow_succ, he]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_assoc, smul_sub]
      abel
    · have he : (1 - r • (X * Xᴴ)) ^ k = 1 - D * Xᴴ := by rw [← h₂, sub_sub_cancel]
      rw [pow_succ, he]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_sub]
      abel

private theorem mass_defect (X : Matrix m n ℝ[G]) (r : ℝ) (k : ℕ) :
    mass (1 - (1 - r • (Xᴴ * X)) ^ k) = mass (1 - (1 - r • (X * Xᴴ)) ^ k) := by
  have hs : (1 - (1 - r • (Xᴴ * X)) ^ k)ᴴ = 1 - (1 - r • (Xᴴ * X)) ^ k := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_pow, conjTranspose_smul,
      star_trivial r, conjTranspose_mul, conjTranspose_conjTranspose]
  have ht : (1 - (1 - r • (X * Xᴴ)) ^ k)ᴴ = 1 - (1 - r • (X * Xᴴ)) ^ k := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_pow, conjTranspose_smul,
      star_trivial r, conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨D, h₁, h₂⟩ := defects X r k
  rw [mass, mass, hs, ht, h₁, h₂, Matrix.mul_assoc, tau_mul Xᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq m] in
private theorem defect_bound (X : Matrix m n ℝ[G]) {C r : ℝ} (hc : Bound X C)
    (hr : 0 < r) (hsmall : r * C ≤ 1) (k : ℕ) :
    mass (1 - (1 - r • (Xᴴ * X)) ^ k) ≤ 4 * Fintype.card m := by
  classical
  have h := power_bound Xᴴ (C := C) (by rwa [conjTranspose_conjTranspose]) hr hsmall k
  rw [conjTranspose_conjTranspose] at h
  rw [mass_defect]
  refine (mass_sub _ _).trans ?_
  rw [mass_one]; linarith

omit [DecidableEq m] [DecidableEq n] in
/-- Multiplication through `m` columns bounds the squared norm in terms of the product's bound. -/
theorem rank_bound (A : Matrix p m ℝ[G]) (X : Matrix m n ℝ[G]) {B : ℝ} (hb : Bound (A * X) B) :
    mass (A * X) ≤ 8 * B * Fintype.card m := by
  classical
  obtain ⟨C, hc⟩ := exists_bound X
  obtain ⟨D, hd⟩ := exists_bound Xᴴ
  obtain ⟨L, hl⟩ := exists_bound A
  have hc' := hc.1
  have hd' := hd.1
  have hl' := hl.1
  let r := (C + D + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r * C ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < C + D + 1)).mpr (by linarith)
  have hr₂ : r * D ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < C + D + 1)).mpr (by linarith)
  by_contra! hgt
  let ε := (mass (A * X) - 8 * B * Fintype.card m) / (2 * (L + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  obtain ⟨k, hk⟩ := exists_small X hd hr hr₂ hε
  let Z := (1 - r • (Xᴴ * X)) ^ k
  have h₁ : mass (A * X * (1 - Z)) ≤ B * (4 * Fintype.card m) :=
    (hb.2 _ _).trans (mul_le_mul_of_nonneg_left (defect_bound X hc hr hr₁ k) hb.1)
  have h₂ : mass (A * X * Z) ≤ L * ε := by
    rw [Matrix.mul_assoc]; exact (hl.2 _ _).trans (mul_le_mul_of_nonneg_left hk.le hl')
  have h₃ := mass_add (A * X * (1 - Z)) (A * X * Z)
  have he : A * X * (1 - Z) + A * X * Z = A * X := by
    rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  rw [he] at h₃
  have hε' : ε * (2 * (L + 1)) = mass (A * X) - 8 * B * Fintype.card m :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end

/-! ## Triangular matrices -/

section

variable {m : Type} [Fintype m] {n : ℕ}

/-- A larger constant is still a bound on left multiplication. -/
private theorem Bound.mono {p : Type} [Fintype p] {X : Matrix m p ℝ[G]} {C D : ℝ}
    (h : Bound X C) (hle : C ≤ D) : Bound X D :=
  ⟨h.1.trans hle, fun _ _ Z => (h.2 _ Z).trans (mul_le_mul_of_nonneg_right hle (mass_nonneg Z))⟩

private noncomputable def upper (t : ℝ) (X : Matrix (Fin n) (Fin n) ℝ[G]) :=
  Matrix.of fun i j => if i < j then t ^ (j.val - i.val - 1) • X i j else 0

private theorem upper_bound (X : Matrix (Fin n) (Fin n) ℝ[G]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Bound (upper t X) C := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    refine ⟨0, le_rfl, fun t _ _ => ?_⟩
    have he : upper t (0 : Matrix (Fin n) (Fin n) ℝ[G]) = 0 := by ext; simp [upper]
    rw [he]; exact ⟨le_rfl, fun _ _ _ => by simp⟩
  | h_add X Y hx hy =>
    obtain ⟨C, hc, hC⟩ := hx
    obtain ⟨D, hd, hD⟩ := hy
    refine ⟨2 * C + 2 * D, by positivity, fun t ht hl => ?_⟩
    have he : upper t (X + Y) = upper t X + upper t Y := by
      ext i j; by_cases h : i < j <;> simp [upper, h, smul_add]
    rw [he]; exact (hC t ht hl).add (hD t ht hl)
  | h_std_basis i j x =>
    obtain ⟨C, hc⟩ := exists_bound (Matrix.single i j x)
    refine ⟨C, hc.1, fun t ht hl => ?_⟩
    let a := if i < j then t ^ (j.val - i.val - 1) else 0
    have ha : a ^ 2 ≤ 1 := by
      unfold a
      split
      · exact pow_le_one₀ (by positivity) (pow_le_one₀ ht hl)
      · norm_num
    have he : upper t (Matrix.single i j x) = a • Matrix.single i j x := by
      ext u v
      by_cases h : i = u ∧ j = v
      · obtain ⟨rfl, rfl⟩ := h
        by_cases hij : i < j <;> simp [upper, Matrix.single_apply, a, hij]
      · simp [upper, Matrix.single_apply, h]
    rw [he]; exact (hc.smul a).mono (mul_le_of_le_one_left hc.1 ha)

private theorem diagonal_bound {C : ℝ} (hC : 0 ≤ C) (a : Fin n → ℝ[G])
    (ha : ∀ i z, sq (a i * z) ≤ C * sq z) : Bound (diagonal a) C := by
  refine ⟨hC, fun p _ Z => ?_⟩
  rw [mass_eq, mass_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [diagonal_mul]; exact ha i _

private noncomputable def scaleRows (t : ℝ) (A : Matrix (Fin n) m ℝ[G]) :=
  Matrix.of fun i j => (t ^ i.val)⁻¹ • A i j

private noncomputable def scaleColumns (t : ℝ) (X : Matrix m (Fin n) ℝ[G]) :=
  Matrix.of fun i j => t ^ j.val • X i j

private theorem scale_eq (A : Matrix (Fin n) m ℝ[G]) (X : Matrix m (Fin n) ℝ[G])
    (h : ∀ i j, j < i → (A * X) i j = 0) (t : ℝ) (ht : 0 < t) :
    scaleRows t A * scaleColumns t X = diagonal (A * X).diag + t • upper t (A * X) := by
  apply Matrix.ext
  intro i j
  have he : (scaleRows t A * scaleColumns t X) i j =
      ((t ^ i.val)⁻¹ * t ^ j.val) • (A * X) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [scaleRows, scaleColumns, Matrix.of_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (t ^ j.val)]
  rw [he, Matrix.add_apply, Matrix.smul_apply, upper, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hh : (t ^ i.val)⁻¹ * t ^ j.val = t * t ^ (j.val - i.val - 1) := by
      have hne : t ^ i.val ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← pow_succ', ← pow_add,
        show i.val + (j.val - i.val - 1 + 1) = j.val by omega]
    rw [hh, diagonal_apply_ne _ hij.ne, zero_add, ite_eq_left hij, smul_smul]
  · simp [ne_of_gt ht]
  · simp [h _ _ hji, hji.not_gt, diagonal_apply_ne _ hji.ne']

private theorem diag_mass (Y : Matrix (Fin n) (Fin n) ℝ[G]) :
    ∑ i, sq (Y i i) ≤ mass Y := by
  rw [mass_eq]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => sq (Y i j))
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- Triangular factorizations with bounded pivots of positive mass have bounded size. -/
theorem triangular_bound (A : Matrix (Fin n) m ℝ[G]) (X : Matrix m (Fin n) ℝ[G])
    (h : ∀ i j, j < i → (A * X) i j = 0) {B d : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i z, sq ((A * X) i i * z) ≤ B * sq z) (hd : ∀ i, d ≤ sq ((A * X) i i)) :
    n * d ≤ 8 * (2 * B + 2) * Fintype.card m := by
  classical
  obtain ⟨C, hc, hC⟩ := upper_bound (A * X)
  let t := (C + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; exact inv_le_one_of_one_le₀ (by linarith)
  have htC : t * C ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < C + 1)).mpr (by linarith)
  have hle : t ^ 2 * C ≤ 1 := by
    rw [pow_two, mul_assoc]
    exact (mul_le_of_le_one_right ht.le htC).trans ht'
  have hu := ((hC t ht.le ht').smul t).mono hle
  have hm := (diagonal_bound hB (A * X).diag hp).add hu
  let Y := scaleRows t A * scaleColumns t X
  have hY : Bound Y (2 * B + 2) := by
    unfold Y; rw [scale_eq A X h t ht]; simpa using hm
  have hy (i : Fin n) : Y i i = (A * X) i i := by
    unfold Y; rw [scale_eq A X h t ht]; simp [upper]
  refine le_trans ?_ ((diag_mass Y).trans (rank_bound _ _ hY))
  have hh : ∑ _ : Fin n, d ≤ ∑ i, sq (Y i i) :=
    Finset.sum_le_sum fun i _ => by rw [hy]; exact hd i
  simpa using hh

end

/-! ## Diagonal entries from finite subgroups -/

section

variable {B : ℕ}

/-- The basis element of the real group ring indexed by `g`. -/
noncomputable abbrev basis (g : G) := MonoidAlgebra.of ℝ G g

/-- A sum of basis elements, without normalization. -/
noncomputable def lump (S : Finset G) : ℝ[G] := ∑ g ∈ S, basis g

/-- Translation by a member of a finite subgroup preserves the sum over that subgroup. -/
theorem lump_fixed (E : Subgroup G) [Fintype E] (g : G) (hg : g ∈ E) :
    basis g * lump (Set.toFinset (E : Set G)) = lump (Set.toFinset (E : Set G)) := by
  classical
  rw [lump, Finset.mul_sum]
  refine Finset.sum_bij' (fun x _ => g * x) (fun x _ => g⁻¹ * x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Set.mem_toFinset.mpr (E.mul_mem hg (Set.mem_toFinset.mp hx))
  · intro x hx
    exact Set.mem_toFinset.mpr (E.mul_mem (E.inv_mem hg) (Set.mem_toFinset.mp hx))
  · exact fun x _ => inv_mul_cancel_left g x
  · exact fun x _ => mul_inv_cancel_left g x
  · exact fun x _ => (map_mul _ _ _).symm

private theorem lump_bound (S : Finset G) (z : ℝ[G]) :
    sq (lump S * z) ≤ (4 : ℝ) ^ S.card * sq z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [lump, sq] using sq_nonneg z
  | @insert g S hg ih =>
    have hl : lump (insert g S) = basis g + lump S := by rw [lump, Finset.sum_insert hg, lump]
    rw [hl, add_mul, Finset.card_insert_of_notMem hg, pow_succ]
    have hs : sq z ≤ (4 : ℝ) ^ S.card * sq z :=
      le_mul_of_one_le_left (sq_nonneg z) (one_le_pow₀ (by norm_num))
    have hh := sq_add_le (basis g * z) (lump S * z)
    rw [sq_translate] at hh
    linarith

private theorem tr_lump (S : Finset G) (h : (1 : G) ∈ S) : tr (lump S) = 1 := by
  classical
  rw [lump, map_sum, Finset.sum_eq_single_of_mem 1 h]
  · rw [basis, map_one, tr_one]
  · intro g _ hg
    change (MonoidAlgebra.single g (1 : ℝ)).coeff 1 = 0
    simp [hg]

private theorem tr_translate (S : Finset G) (g : G) (h : g⁻¹ ∉ S) :
    tr (basis g * lump S) = 0 := by
  classical
  rw [lump, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hn : g * x ≠ 1 := fun he => h ((eq_inv_of_mul_eq_one_right he) ▸ hx)
  rw [basis, basis, ← map_mul]
  change (MonoidAlgebra.single (g * x) (1 : ℝ)).coeff 1 = 0
  simp [hn]

private theorem one_le_sq {z : ℝ[G]} (h : tr z = 1) : 1 ≤ sq z := by
  have h₀ : z.coeff 1 = 1 := h
  change 1 ≤ (star z * z).coeff 1
  rw [coeff_mul_apply_right, Finsupp.sum]
  simp only [one_mul, coeff_star, inv_inv]
  have hm : (1 : G) ∈ z.coeff.support := Finsupp.mem_support_iff.mpr (by rw [h₀]; exact one_ne_zero)
  simpa only [h₀, one_mul] using Finset.single_le_sum (s := z.coeff.support)
    (f := fun g => z.coeff g * z.coeff g) (fun i _ => mul_self_nonneg _) hm

/-- Lower and upper estimates for a diagonal entry of a triangular matrix of cocycles. -/
def Pivot (B : ℕ) (x : ℝ[G]) : Prop :=
  1 ≤ sq x ∧ ∀ z, sq (x * z) ≤ (4 : ℝ) ^ (B + 1) * sq z

/-- A sum over a set containing one is a pivot if the set has at most `B` elements. -/
theorem pivot_lump {S : Finset G} (hs : (1 : G) ∈ S) (hb : S.card ≤ B) : Pivot B (lump S) := by
  refine ⟨one_le_sq (tr_lump S hs), fun z => (lump_bound S z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)

/-- Subtracting a translate whose support misses one still gives a pivot. -/
theorem pivot_difference {S : Finset G} (hs : (1 : G) ∈ S) (hb : S.card ≤ B) {g : G}
    (hg : g⁻¹ ∉ S) : Pivot B (lump S - basis g * lump S) := by
  refine ⟨one_le_sq (by rw [map_sub, tr_lump _ hs, tr_translate _ _ hg, sub_zero]), fun z => ?_⟩
  rw [sub_mul, mul_assoc, sub_eq_add_neg]
  have h := sq_add_le (lump S * z) (-(basis g * (lump S * z)))
  have he (x : ℝ[G]) : sq (-x) = sq x := by simp [sq]
  rw [he, sq_translate] at h
  have hh := (lump_bound S z).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hb) (sq_nonneg z))
  rw [pow_succ]
  linarith

end

/-! ## Crossed homomorphisms and generators -/

section

open Set

variable {m n B : ℕ}

/-- The crossed homomorphism identity for the left regular representation on a subgroup. -/
def Crossed (H : Subgroup G) (f : G → ℝ[G]) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + basis g * f h

/-- A crossed homomorphism vanishes at one. -/
private theorem Crossed.one {H : Subgroup G} {f : G → ℝ[G]} (h : Crossed H f) : f 1 = 0 := by
  have he := h 1 H.one_mem 1 H.one_mem
  rw [basis, map_one, one_mul, one_mul] at he
  simpa using he.symm

private theorem eval_generator {s : Fin m → G} (hs : Subgroup.closure (range s) = ⊤)
    (c : Fin n → G → ℝ[G]) (hc : ∀ j, Crossed ⊤ (c j)) (g : G) :
    ∃ a : Fin m → ℝ[G], ∀ j, c j g = ∑ i, a i * c j (s i) := by
  have hg : g ∈ Subgroup.closure (range s) := hs.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i, rfl⟩ := h
    refine ⟨fun k => if k = i then 1 else 0, fun j => ?_⟩
    simp [ite_mul]
  | one => exact ⟨0, fun j => by simp [(hc j).one]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb⟩ := hh
    refine ⟨fun i => a i + basis g * b i, fun j => ?_⟩
    rw [hc j g (Subgroup.mem_top _) h (Subgroup.mem_top _), ha, hb, Finset.mul_sum]
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib]
  | inv g _ hg =>
    obtain ⟨a, ha⟩ := hg
    refine ⟨fun i => -(basis g⁻¹ * a i), fun j => ?_⟩
    have he := hc j g⁻¹ (Subgroup.mem_top _) g (Subgroup.mem_top _)
    rw [inv_mul_cancel, (hc j).one, ha, Finset.mul_sum] at he
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left he.symm

/-- The bound for a triangular family evaluated on arbitrary elements of an `m`-generated group. -/
theorem crossed_bound {s : Fin m → G} (hs : Subgroup.closure (range s) = ⊤)
    (c : Fin n → G → ℝ[G]) (hc : ∀ j, Crossed ⊤ (c j)) (g : Fin n → G)
    (ht : ∀ i j, j < i → c j (g i) = 0) (hp : ∀ i, Pivot B (c i (g i))) :
    n ≤ 8 * (2 * 4 ^ (B + 1) + 2) * m := by
  choose a ha using fun i => eval_generator hs c hc (g i)
  let A := Matrix.of a
  let X := Matrix.of fun i j => c j (s i)
  have h (i j : Fin n) : (A * X) i j = c j (g i) := (ha i j).symm
  have hle := triangular_bound A X (fun i j hij => (h i j).trans (ht i j hij))
    (show 0 ≤ (4 : ℝ) ^ (B + 1) by positivity)
    (fun i z => by rw [h]; exact (hp i).2 z)
    (d := 1) (fun i => by rw [h]; exact (hp i).1)
  rw [Fintype.card_fin, mul_one] at hle
  exact_mod_cast hle

end

/-! ## Affine maps of the regular representation -/

section

noncomputable def regularAction (G : Type*) [Group G] : G →* MulAut (Multiplicative ℝ[G]) where
  toFun g := {
    toFun := fun x => Multiplicative.ofAdd (basis g * x.toAdd)
    invFun := fun x => Multiplicative.ofAdd (basis g⁻¹ * x.toAdd)
    left_inv := fun x => by
      change basis g⁻¹ * (basis g * x.toAdd) = x.toAdd
      rw [← mul_assoc, basis, basis, ← map_mul, inv_mul_cancel, map_one, one_mul]
    right_inv := fun x => by
      change basis g * (basis g⁻¹ * x.toAdd) = x.toAdd
      rw [← mul_assoc, basis, basis, ← map_mul, mul_inv_cancel, map_one, one_mul]
    map_mul' := fun x y => congrArg Multiplicative.ofAdd (mul_add (basis g) x.toAdd y.toAdd) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change basis (1 : G) * x.toAdd = x.toAdd
    rw [basis, map_one, one_mul]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro x
    change basis (g * h) * x.toAdd = basis g * (basis h * x.toAdd)
    rw [basis, map_mul, mul_assoc]

noncomputable abbrev Affine (G : Type*) [Group G] :=
  Multiplicative ℝ[G] ⋊[regularAction G] G

namespace Affine

abbrev vec (u : Affine G) := u.left.toAdd

theorem ext {u v : Affine G} (hl : u.right = v.right) (hw : u.vec = v.vec) : u = v :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd hw) hl

/-- The vector component of a composite uses the first linear action. -/
@[simp] theorem vec_mul (a b : Affine G) : (a * b).vec = a.vec + basis a.right * b.vec := rfl

private theorem avg_relation {H : Type*} [Group H] [Fintype H] (f : H → Affine G)
    (hf : ∀ g h, f (g * h) = f g * f h) (g : H) :
    let v := (Fintype.card H : ℝ)⁻¹ • ∑ h, (f h).vec
    v = (f g).vec + basis (f g).right * v := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ x, (f (g * x)).vec = ∑ x, (f x).vec :=
    Equiv.sum_comp (Equiv.mulLeft g) (fun x => (f x).vec)
  simp only [hf, vec_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.mul_sum] at h
  dsimp only
  conv_lhs => rw [← h]
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul,
    mul_smul_comm]

/-- Two affine actions of a finite group with the same linear parts differ by a translation. -/
theorem intertwine {H : Type*} [Group H] [Finite H] (f k : H → Affine G)
    (hf : ∀ g h, f (g * h) = f g * f h) (hk : ∀ g h, k (g * h) = k g * k h)
    (he : ∀ g, (f g).right = (k g).right) :
    ∃ d : Affine G, d.right = 1 ∧ ∀ g, d * k g = f g * d := by
  let _ := Fintype.ofFinite H
  let avg (b : H → Affine G) := (Fintype.card H : ℝ)⁻¹ • ∑ h, (b h).vec
  let d : Affine G := ⟨Multiplicative.ofAdd (avg f - avg k), 1⟩
  refine ⟨d, rfl, fun g => Affine.ext ?_ ?_⟩
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, show d.right = 1 from rfl,
      one_mul, mul_one, he]
  · have h₁ : avg f = (f g).vec + basis (f g).right * avg f := avg_relation f hf g
    have h₂ : avg k = (k g).vec + basis (k g).right * avg k := avg_relation k hk g
    rw [he] at h₁
    rw [vec_mul, vec_mul, show d.right = 1 from rfl, show d.vec = avg f - avg k from rfl,
      he, mul_sub, show basis (1 : G) = 1 from map_one _, one_mul]
    rw [← sub_eq_of_eq_add' h₁, ← sub_eq_of_eq_add' h₂]
    abel

end Affine

end

/-! ## Extension from a vertex stabilizer -/

section

open MulAction Set

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

private theorem affine_cocycle (x : X) {c : G → ℝ[G]} (hc : Crossed (vertex A x) c) :
    ∃ B : A → X → Affine G, Cocycle B ∧ (∀ g y, (B g y).right = g.val) ∧
      ∀ g : A, g • x = x → (B g x).vec = c g := by
  classical
  let R (y : X) := ∃ a : A, a • x = y
  have ht (y : X) : ∃ k : A, (R y → k • x = y) ∧ (x = y → k = 1) := by
    by_cases he : x = y
    · exact ⟨1, fun _ => (one_smul A x).trans he, fun _ => rfl⟩
    by_cases hr : R y
    · exact ⟨hr.choose, fun _ => hr.choose_spec, fun h => (he h).elim⟩
    · exact ⟨1, fun h => (hr h).elim, fun _ => rfl⟩
  choose t ht ht₁ using ht
  let k (g : A) (y : X) := (t (g • y))⁻¹ * g * t y
  have hr (g : A) (y : X) : R (g • y) ↔ R y := by
    constructor
    · rintro ⟨a, ha⟩; exact ⟨g⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul]⟩
    · rintro ⟨a, ha⟩; exact ⟨g * a, by rw [mul_smul, ha]⟩
  have hm (g : A) (y : X) (hy : R y) : (k g y : G) ∈ vertex A x := by
    refine mem_vertex.mpr ?_
    unfold k
    rw [mul_smul, ht _ hy, mul_smul, inv_smul_eq_iff, ht _ ((hr g y).mpr hy)]
  let v (g : A) (y : X) := if R y then basis (t (g • y)).val * c (k g y) else 0
  refine ⟨fun g y => ⟨Multiplicative.ofAdd (v g y), g.val⟩, fun g h y => Affine.ext rfl ?_,
    fun _ _ => rfl, ?_⟩
  · change v (g * h) y = v g (h • y) + basis g.val * v h y
    by_cases hy : R y
    · have hh := (hr h y).mpr hy
      have he : k (g * h) y = k g (h • y) * k h y := by unfold k; rw [mul_smul]; group
      have hmul : basis (t (g • h • y)).val * basis (k g (h • y)).val =
          basis g.val * basis (t (h • y)).val := by
        unfold basis
        rw [← map_mul, ← map_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
        unfold k
        rw [← mul_assoc, mul_inv_cancel_left]
      unfold v
      rw [ite_eq_left hy, ite_eq_left hh, ite_eq_left hy, he, Subgroup.coe_mul,
        hc _ (hm g _ hh) _ (hm h _ hy), mul_smul, mul_add, ← mul_assoc, hmul, mul_assoc]
    · simp only [v, hr, ite_eq_right hy, mul_zero, zero_add]
  · intro g hg
    change v g x = c g
    have he : R x := ⟨1, one_smul _ _⟩
    unfold v k
    rw [ite_eq_left he, hg, ht₁ x rfl, inv_one, one_mul, mul_one, Subgroup.coe_one,
      basis, map_one, one_mul]

private theorem affine_glue (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : ∀ x y, T.Adj x y → Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A))
    {B : A → X → Affine G} (hc : Cocycle B) (hl : ∀ g y, (B g y).right = g.val) (x : X) :
    ∃ φ : A →* Affine G, (∀ g, (φ g).right = g.val) ∧ ∀ g : A, g • x = x → φ g = B g x := by
  have hh (u v : X) (h : T.Adj u v) : ∃ d : Affine G, d.right = 1 ∧
      ∀ k : A, k • u = u → k • v = v → d * B k v = B k u * d := by
    let E := stabilizer A u ⊓ stabilizer A v
    have : Finite E := hf u v h
    obtain ⟨d, hd, he⟩ := Affine.intertwine (fun k : E => B k u) (fun k : E => B k v)
      (fun g k => by rw [Subgroup.coe_mul, hc, show k.val • u = u from k.2.1])
      (fun g k => by rw [Subgroup.coe_mul, hc, show k.val • v = v from k.2.2])
      (fun g => by rw [hl, hl])
    exact ⟨d, hd, fun k hu hv => he ⟨k, hu, hv⟩⟩
  obtain ⟨ψ, a, he, hd⟩ := hc.glue_with hT hact hni (fun _ _ d => d.right = 1)
    (fun g u v d _ h => by simp [hl, h]) (fun _ _ d h => by simp [h]) hh
  have hlin (y : X) : (a y).right = (a x).right := by
    obtain ⟨w⟩ := hT.connected y x
    induction w with
    | nil => rfl
    | cons huv _ ih =>
      have ht := hd _ _ huv
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, inv_mul_eq_one] at ht
      exact ht.trans ih
  let φ := (MulAut.conj (a x)⁻¹).toMonoidHom.comp ψ
  have hφ (g : A) : φ g = (a x)⁻¹ * a (g • x) * B g x := by
    change (a x)⁻¹ * ψ g * ((a x)⁻¹)⁻¹ = _
    rw [he g x]; group
  refine ⟨φ, fun g => ?_, fun g hg => ?_⟩
  · rw [hφ, SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      hlin (g • x), inv_mul_cancel, one_mul, hl]
  · rw [hφ, hg, inv_mul_cancel, one_mul]

/-- Crossed homomorphisms extend from vertex stabilizers across finite-edge tree actions. -/
theorem extend_crossed (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : ∀ x y, T.Adj x y → Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A))
    (x : X) {c : G → ℝ[G]} (hc : Crossed (vertex A x) c) :
    ∃ b : G → ℝ[G], Crossed A b ∧ ∀ g ∈ vertex A x, b g = c g := by
  classical
  obtain ⟨B, hB, hl, hx⟩ := affine_cocycle x hc
  obtain ⟨φ, hφ, he⟩ := affine_glue hT hact hni hf hB hl x
  let b (g : G) := if h : g ∈ A then (φ ⟨g, h⟩).vec else 0
  have hb (g : G) (hg : g ∈ A) : b g = (φ ⟨g, hg⟩).vec := dite_eq_left hg
  refine ⟨b, fun g hg k hk => ?_, ?_⟩
  · rw [hb _ (A.mul_mem hg hk), hb _ hg, hb _ hk]
    change (φ ((⟨g, hg⟩ : A) * ⟨k, hk⟩)).vec = _
    rw [map_mul, Affine.vec_mul, hφ]
  · rintro _ ⟨g, hg, rfl⟩
    exact (hb g g.2).trans ((congrArg Affine.vec (he g hg)).trans (hx g hg))

end

/-! ## A crossed homomorphism supported on an edge orbit -/

section

open MulAction Set

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

/-- The edge weight obtained by a chosen transport of `a`, zero off the orbit of `(x,y)`. -/
noncomputable def weight (A : Subgroup G) [MulAction A X] (x y : X) (a : ℝ[G])
    (u v : X) : ℝ[G] := by
  classical
  exact if h : ∃ g : A, g • x = u ∧ g • y = v then basis h.choose.val * a else 0

private theorem weight_at {x y : X} {a : ℝ[G]}
    (ha : ∀ g ∈ vertex A x ⊓ vertex A y, basis g * a = a) (g : A) :
    weight A x y a (g • x) (g • y) = basis g.val * a := by
  classical
  have hh : ∃ h : A, h • x = g • x ∧ h • y = g • y := ⟨g, rfl, rfl⟩
  rw [weight, dite_eq_left hh]
  let t := hh.choose
  have he : ((g⁻¹ * t : A) : G) ∈ vertex A x ⊓ vertex A y := by
    refine ⟨mem_vertex.mpr ?_, mem_vertex.mpr ?_⟩
    · rw [mul_smul, show t • x = g • x from hh.choose_spec.1, inv_smul_smul]
    · rw [mul_smul, show t • y = g • y from hh.choose_spec.2, inv_smul_smul]
  conv_rhs => rw [← ha _ he, ← mul_assoc, basis, basis, ← map_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, mul_inv_cancel_left]

private theorem weight_none {x y u v : X} (a : ℝ[G])
    (h : ¬ ∃ g : A, g • x = u ∧ g • y = v) : weight A x y a u v = 0 := by
  classical
  rw [weight, dite_eq_right h]

private theorem weight_smul {x y : X} {a : ℝ[G]}
    (ha : ∀ g ∈ vertex A x ⊓ vertex A y, basis g * a = a) (g : A) (u v : X) :
    weight A x y a (g • u) (g • v) = basis g.val * weight A x y a u v := by
  by_cases h : ∃ t : A, t • x = u ∧ t • y = v
  · obtain ⟨t, rfl, rfl⟩ := h
    rw [← mul_smul, ← mul_smul, weight_at ha, weight_at ha, Subgroup.coe_mul, basis, map_mul,
      mul_assoc]
  · rw [weight_none a h, mul_zero]
    apply weight_none
    rintro ⟨t, ht, ht'⟩
    exact h ⟨g⁻¹ * t, by rw [mul_smul, ht, inv_smul_smul], by rw [mul_smul, ht', inv_smul_smul]⟩

/-- The gradient of a vertex function realizing the signed translates of one edge weight. -/
private def Gradient (A : Subgroup G) [MulAction A X] (T : SimpleGraph X) (x y : X) (a : ℝ[G])
    (p : X → ℝ[G]) : Prop := ∀ u v, T.Adj u v →
      p v - p u = weight A x y a u v - weight A x y a v u

/-- Signed translates of one oriented edge weight on a tree have an additive potential. -/
private theorem potential (A : Subgroup G) [MulAction A X] (hT : T.IsTree) (x y : X) (a : ℝ[G]) :
    ∃ p, Gradient A T x y a p := by
  let d u v := Multiplicative.ofAdd (weight A x y a u v - weight A x y a v u)
  have hd (u v : X) (_ : T.Adj u v) : d v u = (d u v)⁻¹ := by
    change Multiplicative.ofAdd (weight A x y a v u - weight A x y a u v) =
      Multiplicative.ofAdd (-(weight A x y a u v - weight A x y a v u))
    rw [neg_sub]
  obtain ⟨f, hf⟩ := exists_potential hT d hd
  refine ⟨fun z => (f z).toAdd, fun u v h => ?_⟩
  have he : (f u).toAdd + (weight A x y a u v - weight A x y a v u) = (f v).toAdd :=
    congrArg Multiplicative.toAdd (hf u v h)
  dsimp only
  rw [← he]; abel

/-- Extending the difference of potential values on an orbit by zero outside its acting group. -/
private noncomputable def derivative (A : Subgroup G) [MulAction A X] (x : X) (p : X → ℝ[G])
    (g : G) : ℝ[G] := by
  classical
  exact if h : g ∈ A then p ((⟨g, h⟩ : A) • x) - p x else 0

/-- Evaluation of a potential difference on a group element in its domain. -/
private theorem derivative_apply (x : X) (p : X → ℝ[G]) (g : A) :
    derivative A x p g = p (g • x) - p x := by
  classical
  rw [derivative, dite_eq_left g.2]

/-- The potential difference is crossed for an invariant edge weight. -/
private theorem Gradient.crossed {x y : X} {a : ℝ[G]} {p : X → ℝ[G]} (hp : Gradient A T x y a p)
    (hc : T.Connected) (hact : ∀ g : A, ∀ u v, T.Adj u v → T.Adj (g • u) (g • v))
    (ha : ∀ g ∈ vertex A x ⊓ vertex A y, basis g * a = a) : Crossed A (derivative A x p) := by
  have hd (g : A) (u v : X) (h : T.Adj u v) :
      p (g • v) - p (g • u) = basis g.val * (p v - p u) := by
    rw [hp _ _ (hact g u v h), hp u v h, weight_smul ha, weight_smul ha, mul_sub]
  have hall (g : A) (u v : X) : p (g • v) - p (g • u) = basis g.val * (p v - p u) := by
    obtain ⟨w⟩ := hc u v
    induction w with
    | nil => simp
    | @cons u v z huv w ih =>
      rw [← sub_add_sub_cancel (p (g • z)) (p (g • v)) (p (g • u)), ih, hd g u v huv,
        ← mul_add, sub_add_sub_cancel]
  intro g hg h hh
  let r : A := ⟨g, hg⟩
  let t : A := ⟨h, hh⟩
  change derivative A x p (r * t : A) = derivative A x p r + basis r.val * derivative A x p t
  rw [derivative_apply x p (r * t), derivative_apply x p r, derivative_apply x p t,
    mul_smul, ← hall r x (t • x)]
  abel

private theorem first_return {x y : X} {a : ℝ[G]} {p : X → ℝ[G]} (hp : Gradient A T x y a p)
    {B : ℕ} (ha : Pivot B a) (hd : ∀ t : A, t • x ≠ x → Pivot B (a - basis t.val * a))
    {u v : X} (w : T.Walk u v) (hv : ∃ g : A, g • x = v) (hx : x ∉ w.support)
    (hu : p u - p x = a) : ∃ g : A, Pivot B (p (g • x) - p x) := by
  have finish (z : X) (hz : ∃ g : A, g • x = z) (he : p z - p x = a) :
      ∃ g : A, Pivot B (p (g • x) - p x) := by
    obtain ⟨g, rfl⟩ := hz
    exact ⟨g, he.symm ▸ ha⟩
  induction w with
  | nil => exact finish _ hv hu
  | @cons u v z huv w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx
    by_cases h : ∃ g : A, g • x = u
    · exact finish u h hu
    have h₁ : weight A x y a u v = 0 := weight_none _ fun ⟨g, h₁, _⟩ => h ⟨g, h₁⟩
    have he := hp u v huv
    rw [h₁, zero_sub] at he
    classical
    by_cases hm : ∃ t : A, t • x = v ∧ t • y = u
    · let t := hm.choose
      have ht : t • x ≠ x := fun he => hx.2 (he ▸ (show t • x ∈ w.support from
        hm.choose_spec.1.symm ▸ w.start_mem_support))
      have hh : weight A x y a v u = basis t.val * a := dite_eq_left hm
      rw [hh] at he
      refine ⟨t, ?_⟩
      rw [show t • x = v from hm.choose_spec.1, ← sub_add_sub_cancel (p v) (p u) (p x), he, hu,
        add_comm, ← sub_eq_add_neg]
      exact hd t ht
    · rw [weight_none a hm, neg_zero, sub_eq_zero] at he
      exact ih hv hx.2 (by rwa [he])

/-- A moving vertex gives a crossed homomorphism vanishing on its stabilizer with a pivot value. -/
theorem exists_crossed_edge (hT : T.IsTree)
    (hact : ∀ g : A, ∀ u v, T.Adj u v → T.Adj (g • u) (g • v))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    {B : ℕ} (hb : ∀ x y, T.Adj x y → Finite (vertex A x ⊓ vertex A y : Subgroup G) ∧
      Nat.card (vertex A x ⊓ vertex A y : Subgroup G) ≤ B)
    {x : X} {g : A} (hg : g • x ≠ x) : ∃ c : G → ℝ[G], Crossed A c ∧
      (∀ u ∈ vertex A x, c u = 0) ∧ ∃ t ∈ A, Pivot B (c t) := by
  classical
  obtain ⟨w, hw⟩ := (hT.existsUnique_path x (g • x)).exists
  have key (z : X) (w : T.Walk x z) (hw : w.IsPath) (hz : g • x = z) :
      ∃ c : G → ℝ[G], Crossed A c ∧ (∀ u ∈ vertex A x, c u = 0) ∧ ∃ t ∈ A, Pivot B (c t) := by
    cases w with
    | nil => exact (hg hz).elim
    | cons hxy w =>
      rename_i y
      let E := vertex A x ⊓ vertex A y
      obtain ⟨hf, hcard⟩ := hb x y hxy
      let _ := Fintype.ofFinite E
      let S := Set.toFinset (E : Set G)
      have hs : (1 : G) ∈ S := Set.mem_toFinset.mpr E.one_mem
      have hsize : S.card ≤ B := by
        rw [show S.card = Nat.card E from by
          rw [Nat.card_eq_fintype_card]; exact Set.toFinset_card _]
        exact hcard
      let a := lump S
      obtain ⟨p, hp⟩ := potential A hT x y a
      have ha : ∀ k ∈ E, basis k * a = a := lump_fixed E
      refine ⟨derivative A x p, hp.crossed hT.connected hact ha, ?_, ?_⟩
      · rintro _ ⟨k, hk, rfl⟩
        change derivative A x p (k : G) = 0
        rw [derivative_apply, show k • x = x from hk, sub_self]
      · have hd (t : A) (ht : t • x ≠ x) : Pivot B (a - basis t.val * a) := by
          refine pivot_difference hs hsize fun hm => ht ?_
          have he : t.val ∈ E := E.inv_mem_iff.mp (Set.mem_toFinset.mp hm)
          exact mem_vertex.mp he.1
        have h₁ : weight A x y a x y = a := by
          have h := weight_at (A := A) (x := x) (y := y) ha 1
          rw [one_smul, one_smul, Subgroup.coe_one, basis, map_one, one_mul] at h
          exact h
        have h₂ := weight_none (x := x) (y := y) (u := y) (v := x) (A := A) a
          (fun ⟨t, h₁, h₂⟩ => hni t x y hxy h₁ h₂)
        have hy := hp x y hxy
        rw [h₁, h₂, sub_zero] at hy
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
        obtain ⟨t, ht⟩ := first_return hp (pivot_lump hs hsize) hd w ⟨g, hz⟩ hw.1 hy
        exact ⟨t, t.property, by rw [derivative_apply]; exact ht⟩
  exact key _ w hw rfl

end

/-! ## Induction through vertex groups -/

section

open MulAction Set

variable {G : Type v} [Group G] {A H : Subgroup G} {B n : ℕ}

private def Table (A : Subgroup G) (B n : ℕ) : Prop :=
  ∃ (c : Fin n → G → ℝ[G]) (g : Fin n → G), (∀ i, Crossed A (c i)) ∧
    (∀ i, g i ∈ A) ∧ (∀ i j, j < i → c j (g i) = 0) ∧ ∀ i, Pivot B (c i (g i))

private theorem extend_table (h : Table H B n) (hle : H ≤ A)
    (he : ∀ d : G → ℝ[G], Crossed H d → ∃ e, Crossed A e ∧ ∀ x ∈ H, e x = d x)
    {b : G → ℝ[G]} (hb : Crossed A b) (hz : ∀ x ∈ H, b x = 0)
    {x : G} (hx : x ∈ A) (hp : Pivot B (b x)) : Table A B (n + 1) := by
  obtain ⟨c, g, hc, hg, ht, hdiag⟩ := h
  choose d hd hd' using fun i => he (c i) (hc i)
  refine ⟨Fin.cons b d, Fin.cons x g, ?_, ?_, ?_, ?_⟩
  · intro i; cases i using Fin.cases <;> simp [hb, hd]
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hle (hg i)
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa using hz (g i) (hg i)
      | succ j =>
        simp only [Fin.cons_succ, hd' j _ (hg i)]
        exact ht i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hp
    | succ i =>
      simp only [Fin.cons_succ, hd' i _ (hg i)]
      exact hdiag i

private theorem lift_table (hbound : ∀ E : Subgroup G, Finite E → Nat.card E ≤ B)
    {X : Type v} [MulAction A X] {D : SimpleGraph X} (hs : IsFiniteEdgeSplitting A X D)
    {x : X} (hx : ∃ g : A, g • x ≠ x) (h : Table (vertex A x) B n) : Table A B (n + 1) := by
  obtain ⟨-, ht, hact, hni, hf⟩ := hs
  have he (x y : X) (h : D.Adj x y) : Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A) :=
    hf _ ⟨x, y, h, rfl⟩
  have hb (x y : X) (h : D.Adj x y) : Finite (vertex A x ⊓ vertex A y : Subgroup G) ∧
      Nat.card (vertex A x ⊓ vertex A y : Subgroup G) ≤ B := by
    let E := stabilizer A x ⊓ stabilizer A y
    have : Finite E := he x y h
    rw [vertex, vertex, ← Subgroup.map_inf _ _ _ A.subtype_injective]
    have hm : Finite (E.map A.subtype) :=
      Finite.of_surjective _ (E.equivMapOfInjective A.subtype A.subtype_injective).surjective
    exact ⟨hm, hbound _ hm⟩
  obtain ⟨g, hg⟩ := hx
  obtain ⟨b, h₁, h₂, t, h₃, h₄⟩ := exists_crossed_edge ht hact hni hb hg
  exact extend_table h (vertex_le _ _) (fun _ => extend_crossed ht hact hni he x) h₁ h₂ h₃ h₄

/-- In a finitely generated group with uniformly bounded finite subgroup orders, `P` holds at `⊤`
if each subgroup failing `P` has a finite-edge splitting with a proper vertex group failing `P`. -/
public theorem splitting_induction [Group.FG G] (hb : HasBoundedFiniteSubgroups G)
    (P : Subgroup G → Prop)
    (h : ∀ A, ¬ P A → ∃ (X : Type v) (_ : MulAction A X) (D : SimpleGraph X),
      IsFiniteEdgeSplitting A X D ∧ ∃ x : X, (∃ g : A, g • x ≠ x) ∧ ¬ P (vertex A x)) : P ⊤ := by
  obtain ⟨B, hB⟩ := hb
  have hh (n : ℕ) : ∀ A, ¬ P A → Table A B n := by
    induction n with
    | zero =>
      intro A _
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro A hn
      obtain ⟨X, hX, D, hs, x, hx, hnot⟩ := h A hn
      exact lift_table hB hs hx (ih _ hnot)
  by_contra hn
  obtain ⟨m, ⟨s⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG G)
  let n := 8 * (2 * 4 ^ (B + 1) + 2) * m
  obtain ⟨c, g, hc, -, ht, hp⟩ := hh (n + 1) ⊤ hn
  exact Nat.not_succ_le_self _ (crossed_bound s.closure_eq_top c hc g ht hp)

end

end MathlibExt.GroupTheory.TreeAction.Internal.Regular
