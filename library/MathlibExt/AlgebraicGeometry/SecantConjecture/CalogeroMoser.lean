/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# Joint eigenvectors attached to a nilpotent Calogero–Moser matrix

Let `z, κ : Fin n → ℂ` with `z` injective. The *Calogero–Moser matrix* `Λ` of `(z, κ)` has
diagonal entries `κ i` and off-diagonal entries `(z i - z j)⁻¹`; it satisfies `Λ D - D Λ = 1 - J`,
where `D = diagonal z` and `J` is the all-ones matrix (`calogeroMoserMatrix_mul_diagonal_sub`).

For `a : Fin p → ℂ`, the *colouring weight* of a permutation `σ` of `Fin n` is the sum, over the
partial colourings of `Fin n` by `Fin p` which are constant on the orbits of `σ` and leave only
fixed points of `σ` uncoloured, of the product of `a j` over the points of colour `j` and of `z l`
over the uncoloured points `l`.

If `Λ` is nilpotent, there is a nonzero function `φ` on the symmetric group such that, for all
`p`, `a` and `w`, the sum `∑ σ, colouringWeight z a σ * φ (σ * w)` equals
`det (D + ∑ j, a j • (1 - a j • Λ)⁻¹) * φ w` (`exists_calogeroMoser_eigenvector`).
-/

noncomputable section

open Equiv Polynomial Matrix

namespace SecantConjecture

variable {n : ℕ} (z κ : Fin n → ℂ)

/-- Complex functions on the symmetric group of `Fin n`. -/
abbrev PermFun (n : ℕ) := Perm (Fin n) → ℂ

/-- The operator `x i`: multiplication by the function `w ↦ z (w i)`. -/
def x (i : Fin n) : Module.End ℂ (PermFun n) where
  toFun φ w := z (w i) * φ w
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

/-- Right translation by `u`. -/
def R (u : Perm (Fin n)) : Module.End ℂ (PermFun n) where
  toFun φ w := φ (w * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Dunkl-type operator `y i`, which sends `φ` to the function
`w ↦ κ (w i) * φ w + ∑ j ≠ i, (z (w i) - z (w j))⁻¹ * φ (w * swap i j)`. -/
def y (i : Fin n) : Module.End ℂ (PermFun n) where
  toFun φ w := κ (w i) * φ w + ∑ j ∈ Finset.univ.erase i, (z (w i) - z (w j))⁻¹ * φ (w * swap i j)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1; · ring
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma x_apply (i φ w) : x z i φ w = z (w i) * φ w := rfl
@[simp] lemma R_apply (u : Perm (Fin n)) (φ w) : R u φ w = φ (w * u) := rfl
lemma y_apply (i φ w) : y z κ i φ w = κ (w i) * φ w +
  ∑ j ∈ Finset.univ.erase i, (z (w i) - z (w j))⁻¹ * φ (w * swap i j) := rfl

lemma R_mul (u v : Perm (Fin n)) : R u * R v = R (u * v) := by
  ext; simp [mul_assoc]

lemma x_comm (i j : Fin n) : x z i * x z j = x z j * x z i := by
  ext; simp; ring

lemma R_x (u : Perm (Fin n)) (i) : R u * x z i = x z (u i) * R u := by
  ext; simp

lemma R_y (u : Perm (Fin n)) (i) : R u * y z κ i = y z κ (u i) * R u := by
  apply LinearMap.ext; intro φ; funext w
  simp only [mul_apply_eq_comp, R_apply, y_apply, Perm.mul_apply]
  congr 1
  refine Finset.sum_bij (fun j _ => u j) ?_ ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact u.injective h
  · intro b hb; exact ⟨u.symm b, by simpa [Equiv.symm_apply_eq] using hb, by simp⟩
  · intro j _
    congr 2
    rw [mul_assoc, mul_assoc]; congr 1
    ext t; simp [Equiv.swap_apply_def]
    split_ifs <;> simp_all

lemma y_x (hz : Function.Injective z) {i j : Fin n} (hij : i ≠ j) :
    y z κ i * x z j = x z j * y z κ i + R (swap i j) := by
  apply LinearMap.ext; intro φ; funext w
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Pi.add_apply, R_apply, y_apply, x_apply,
    Perm.mul_apply]
  have hne : z (w i) - z (w j) ≠ 0 := sub_ne_zero.mpr fun h => hij (w.injective (hz h))
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj, swap_apply_right, mul_add,
    mul_add, Finset.mul_sum]
  have : ∀ l ∈ (Finset.univ.erase i).erase j,
      (z (w i) - z (w l))⁻¹ * (z (w (swap i l j)) * φ (w * swap i l)) =
        z (w j) * ((z (w i) - z (w l))⁻¹ * φ (w * swap i l)) := by
    intro l hl
    have h1 : l ≠ j := (Finset.mem_erase.mp hl).1
    rw [swap_apply_of_ne_of_ne hij.symm h1.symm]; ring
  rw [Finset.sum_congr rfl this]
  field_simp
  ring

lemma y_x_self (hz : Function.Injective z) (i : Fin n) :
    y z κ i * x z i = x z i * y z κ i - ∑ j ∈ Finset.univ.erase i, R (swap i j) := by
  apply LinearMap.ext; intro φ; funext w
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, Pi.sub_apply, y_apply, x_apply,
    Perm.mul_apply, LinearMap.sum_apply, Finset.sum_apply, R_apply, swap_apply_left, mul_add,
    Finset.mul_sum]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1; · ring
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : j ≠ i := by simpa using hj
  have hne : z (w i) - z (w j) ≠ 0 := sub_ne_zero.mpr fun h => hij (w.injective (hz h)).symm
  field_simp
  ring


lemma x_single (k : Fin n) (w : Perm (Fin n)) :
    x z k (Pi.single w 1) = z (w k) • (Pi.single w 1 : PermFun n) := by
  ext v
  rcases eq_or_ne v w with rfl | h
  · simp
  · simp [h]

lemma single_eq_zero_of_comm (hz : Function.Injective z) (T : Module.End ℂ (PermFun n))
    (hT : ∀ k, T * x z k = x z k * T) {w v : Perm (Fin n)} (h : v ≠ w) :
    T (Pi.single w 1) v = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ w k := by
    by_contra hcon; push Not at hcon; exact h (Equiv.ext hcon)
  have h1 := congrFun (LinearMap.congr_fun (hT k) (Pi.single w 1)) v
  simp only [mul_apply_eq_comp, x_single, map_smul, Pi.smul_apply, smul_eq_mul, x_apply] at h1
  have h2 : z (w k) - z (v k) ≠ 0 := sub_ne_zero.mpr fun h => hk (hz h).symm
  have h3 : (z (w k) - z (v k)) * T (Pi.single w 1) v = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left h2

lemma apply_of_comm (hz : Function.Injective z) (T : Module.End ℂ (PermFun n))
    (hT : ∀ k, T * x z k = x z k * T) (φ : PermFun n) (w : Perm (Fin n)) :
    T φ w = T (Pi.single w 1) w * φ w := by
  conv_lhs => rw [pi_eq_sum_univ' φ]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · intro v _ hv
    rw [map_smul, Pi.smul_apply, smul_eq_mul, single_eq_zero_of_comm z hz T hT hv.symm, mul_zero]
  · simp

lemma y_y_single {i j : Fin n} (hij : i ≠ j) (w : Perm (Fin n)) :
    (y z κ i * y z κ j) (Pi.single w 1) w =
      κ (w i) * κ (w j) + (z (w i) - z (w j))⁻¹ * (z (w i) - z (w j))⁻¹ := by
  have key : ∀ i j : Fin n, i ≠ j → w * swap i j ≠ w := by
    intro i j h h'
    have := mul_left_cancel (h'.trans (mul_one w).symm)
    exact h (by simpa using congrArg (fun p => p i) this.symm)
  rw [mul_apply_eq_comp, y_apply]
  congr 1
  · rw [y_apply, Finset.sum_eq_zero]
    · simp
    · intro m hm
      rw [Pi.single_eq_of_ne (key j m (by simpa [eq_comm] using hm)), mul_zero]
  · rw [Finset.sum_eq_single j]
    · rw [y_apply, Pi.single_eq_of_ne (key i j hij), Finset.sum_eq_single i]
      · simp [mul_assoc, swap_comm j i]
      · intro m hm hmi
        rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        rw [mul_assoc] at h
        have h2 := mul_left_cancel (h.trans (mul_one w).symm)
        have h3 := congrArg (fun p => p m) h2
        have hmj : m ≠ j := by simpa using hm
        simp at h3
        exact hmi h3.symm
      · simp [hij]
    · intro l hl hlj
      have hli : l ≠ i := by simpa using hl
      rw [y_apply, Pi.single_eq_of_ne (key i l hli.symm), Finset.sum_eq_zero, mul_zero, zero_add,
        mul_zero]
      intro m hm
      have hmj : m ≠ j := by simpa using hm
      rw [Pi.single_eq_of_ne, mul_zero]
      intro h
      rw [mul_assoc] at h
      have h2 := mul_left_cancel (h.trans (mul_one w).symm)
      have h3 := congrArg (fun p => p j) h2
      simp only [Perm.mul_apply, swap_apply_left, Perm.one_apply] at h3
      rw [swap_apply_def] at h3
      split_ifs at h3 <;> simp_all
    · simp [hij.symm]

lemma ring_aux₁ {A : Type*} [Ring A] {a b x s S : A} (e1 : a * x = x * a + s)
    (e2 : b * x = x * b - S) (e3 : s * b = a * s) (e4 : s * a = b * s)
    (e5 : S * a - a * S = s * a - a * s) :
    (a * b - b * a) * x = x * (a * b - b * a) := by
  have h1 : a * (x * b) = x * (a * b) + a * s := by
    rw [← mul_assoc, e1, add_mul, e3, mul_assoc]
  have h2 : b * (x * a) = x * (b * a) - S * a := by
    rw [← mul_assoc, e2, sub_mul, mul_assoc]
  have h3 : a * S = S * a - (s * a - a * s) := by rw [← e5]; abel
  rw [sub_mul, mul_assoc, mul_assoc, e1, e2, mul_sub, mul_add, h1, h2, h3, ← e4, mul_sub]
  abel

lemma ring_aux₂ {A : Type*} [Ring A] {a b x s t : A} (e1 : a * x = x * a + s)
    (e2 : b * x = x * b + t) (e3 : s * b = b * s) (e4 : t * a = a * t) :
    (a * b - b * a) * x = x * (a * b - b * a) := by
  have h1 : a * (x * b) = x * (a * b) + b * s := by
    rw [← mul_assoc, e1, add_mul, e3, mul_assoc]
  have h2 : b * (x * a) = x * (b * a) + a * t := by
    rw [← mul_assoc, e2, add_mul, e4, mul_assoc]
  rw [sub_mul, mul_assoc, mul_assoc, e1, e2, mul_add, mul_add, h1, h2, mul_sub]
  abel

lemma ring_aux₃ {A : Type*} [Ring A] {a b x : A}
    (h : (b * a - a * b) * x = x * (b * a - a * b)) :
    (a * b - b * a) * x = x * (a * b - b * a) := by
  rw [← neg_sub (b * a), neg_mul, mul_neg, h]

lemma ring_aux₄ {A : Type*} [Ring A] {a : A} {n : ℕ} (h : 0 = (-a) ^ n) : a ^ n = 0 := by
  rw [neg_pow] at h
  have h2 : (-1 : A) ^ n * (-1) ^ n = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
  rw [← one_mul (a ^ n), ← h2, mul_assoc, ← h, mul_zero]

lemma y_comm_aux (hz : Function.Injective z) {i j : Fin n} (hij : i ≠ j) :
    (y z κ i * y z κ j - y z κ j * y z κ i) * x z j =
      x z j * (y z κ i * y z κ j - y z κ j * y z κ i) := by
  refine ring_aux₁ (y_x z κ hz hij) (y_x_self z κ hz j) ?_ ?_ ?_
  · rw [R_y, swap_apply_right]
  · rw [R_y, swap_apply_left]
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [Equiv.swap_comm]
    · intro l hl hli
      have hlj : l ≠ j := by simpa using hl
      rw [R_y, swap_apply_of_ne_of_ne hij hli.symm, sub_self]
    · simp [hij]

lemma y_comm (hz : Function.Injective z) (i j : Fin n) :
    y z κ i * y z κ j = y z κ j * y z κ i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hT : ∀ k, (y z κ i * y z κ j - y z κ j * y z κ i) * x z k =
      x z k * (y z κ i * y z κ j - y z κ j * y z κ i) := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · exact ring_aux₃ (y_comm_aux z κ hz hij.symm)
    · rcases eq_or_ne k j with rfl | hkj
      · exact y_comm_aux z κ hz hij
      · refine ring_aux₂ (y_x z κ hz hki.symm) (y_x z κ hz hkj.symm) ?_ ?_
        · rw [R_y, swap_apply_of_ne_of_ne hij.symm hkj.symm]
        · rw [R_y, swap_apply_of_ne_of_ne hij hki.symm]
  rw [← sub_eq_zero]
  apply LinearMap.ext; intro φ; funext w
  rw [apply_of_comm z hz _ hT, LinearMap.sub_apply, Pi.sub_apply, y_y_single z κ hij,
    y_y_single z κ hij.symm]
  have : (z (w j) - z (w i))⁻¹ = -(z (w i) - z (w j))⁻¹ := by rw [← neg_sub, inv_neg]
  rw [this, show κ (w i) * κ (w j) + (z (w i) - z (w j))⁻¹ * (z (w i) - z (w j))⁻¹ -
    (κ (w j) * κ (w i) + -(z (w i) - z (w j))⁻¹ * -(z (w i) - z (w j))⁻¹) = 0 by ring, zero_mul]
  rfl

/-! ### Powers -/

lemma y_pow_x (hz : Function.Injective z) {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    y z κ i ^ k * x z j = x z j * y z κ i ^ k +
      (∑ a ∈ Finset.range k, y z κ i ^ a * y z κ j ^ (k - 1 - a)) * R (swap i j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e3 : R (swap i j) * y z κ i = y z κ j * R (swap i j) := by
      rw [R_y, swap_apply_left]
    rw [pow_succ, mul_assoc, y_x z κ hz hij, mul_add, ← mul_assoc, ih, add_mul,
      mul_assoc (Finset.sum _ _), e3, Finset.sum_range_succ, add_mul, ← mul_assoc (Finset.sum _ _),
      Finset.sum_mul, ← mul_assoc (x z j), add_assoc]
    congr 3
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [mul_assoc, ← pow_succ]
      congr 3
      omega
    · simp

/-- The operator `x i + Q (y i)`. -/
def shiftedX (Q : ℂ[X]) (i : Fin n) : Module.End ℂ (PermFun n) := x z i + aeval (y z κ i) Q

lemma commute_aeval {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (h : Commute a b) (Q : ℂ[X]) :
    Commute a (aeval b Q) := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

/-- The divided difference of `Q` at the commuting operators `y i` and `y j`. -/
def divDiff (Q : ℂ[X]) (i j : Fin n) : Module.End ℂ (PermFun n) :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k •
    ∑ a ∈ Finset.range k, y z κ i ^ a * y z κ j ^ (k - 1 - a)

lemma divDiff_symm (hz : Function.Injective z) (Q : ℂ[X]) (i j : Fin n) :
    divDiff z κ Q i j = divDiff z κ Q j i := by
  unfold divDiff
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have h : Commute (y z κ i) (y z κ j) := y_comm z κ hz i j
  rw [(h.pow_pow _ _).eq]
  congr 2; omega

lemma aeval_y_x (hz : Function.Injective z) (Q : ℂ[X]) {i j : Fin n} (hij : i ≠ j) :
    aeval (y z κ i) Q * x z j = x z j * aeval (y z κ i) Q + divDiff z κ Q i j * R (swap i j) := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, divDiff, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, y_pow_x z κ hz hij, smul_add, mul_smul_comm, smul_mul_assoc]

lemma shiftedX_comm (hz : Function.Injective z) (Q : ℂ[X]) (i j : Fin n) :
    shiftedX z κ Q i * shiftedX z κ Q j = shiftedX z κ Q j * shiftedX z κ Q i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h : Commute (y z κ i) (y z κ j) := y_comm z κ hz i j
  have h1 : aeval (y z κ i) Q * aeval (y z κ j) Q = aeval (y z κ j) Q * aeval (y z κ i) Q :=
    commute_aeval (commute_aeval h.symm Q).symm Q
  unfold shiftedX
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, aeval_y_x z κ hz Q hij,
    aeval_y_x z κ hz Q hij.symm, h1, x_comm z i j, divDiff_symm z κ hz Q i j, Equiv.swap_comm i j]
  abel

lemma y_shiftedX (hz : Function.Injective z) (Q : ℂ[X]) {i j : Fin n} (hij : i ≠ j) :
    y z κ i * shiftedX z κ Q j = shiftedX z κ Q j * y z κ i + R (swap i j) := by
  have h : Commute (y z κ i) (y z κ j) := y_comm z κ hz i j
  unfold shiftedX
  rw [mul_add, add_mul, y_x z κ hz hij, (commute_aeval h Q).eq]
  abel

lemma y_shiftedX_self (hz : Function.Injective z) (Q : ℂ[X]) (i : Fin n) :
    y z κ i * shiftedX z κ Q i =
      shiftedX z κ Q i * y z κ i - ∑ j ∈ Finset.univ.erase i, R (swap i j) := by
  unfold shiftedX
  rw [mul_add, add_mul, y_x_self z κ hz, (commute_aeval (Commute.refl (y z κ i)) Q).eq]
  abel

lemma R_pow_y (u : Perm (Fin n)) (i : Fin n) (k : ℕ) :
    R u * y z κ i ^ k = y z κ (u i) ^ k * R u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, R_y, ← mul_assoc, ← pow_succ]

lemma R_shiftedX (Q : ℂ[X]) (u : Perm (Fin n)) (i : Fin n) :
    R u * shiftedX z κ Q i = shiftedX z κ Q (u i) * R u := by
  unfold shiftedX
  rw [mul_add, add_mul, R_x]
  congr 1
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, R_pow_y, smul_mul_assoc]

/-! ### Commuting families and Newton's identities -/

lemma exists_hom {A : Type*} [Ring A] [Algebra ℂ A] (T : Fin n → A)
    (hT : ∀ i j, T i * T j = T j * T i) :
    ∃ Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, ∀ i, Φ (MvPolynomial.X i) = T i := by
  let S : Subalgebra ℂ A := Algebra.adjoin ℂ (Set.range T)
  have hS : IsMulCommutative S :=
    Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hT i j)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hS.is_comm.comm }
  let g : Fin n → S := fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let Φ₀ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] S := MvPolynomial.aeval g
  refine ⟨S.val.comp Φ₀, fun i => ?_⟩
  have : Φ₀ (MvPolynomial.X i) = g i := MvPolynomial.aeval_X _ _
  rw [AlgHom.comp_apply, this]; rfl

lemma eq_smul_of_newton {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ M) (v : M) (r : Fin n → ℂ)
    (h : ∀ k, 0 < k → Φ (MvPolynomial.psum (Fin n) ℂ k) v = (∑ i, r i ^ k) • v) (j : ℕ) :
    Φ (MvPolynomial.esymm (Fin n) ℂ j) v =
      MvPolynomial.eval r (MvPolynomial.esymm (Fin n) ℂ j) • v := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have key := MvPolynomial.mul_esymm_eq_sum (σ := Fin n) (R := ℂ) (k := j)
  set c : ℕ → ℂ := fun a => MvPolynomial.eval r (MvPolynomial.esymm (Fin n) ℂ a) with hc
  have h2 : (j : ℂ) * c j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
        (-1) ^ a.1 * c a.1 * ∑ i, r i ^ a.2 := by
    have := congrArg (fun P => MvPolynomial.eval r P) key
    simpa [MvPolynomial.psum, hc] using this
  have h1 : (j : ℂ) • Φ (MvPolynomial.esymm (Fin n) ℂ j) v =
      (-1 : ℂ) ^ (j + 1) • ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
        ((-1 : ℂ) ^ a.1 * c a.1 * ∑ i, r i ^ a.2) • v := by
    have h3 : (j : ℂ) • Φ (MvPolynomial.esymm (Fin n) ℂ j) v =
        Φ (((-1) ^ (j + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
          (-1) ^ a.1 * MvPolynomial.esymm (Fin n) ℂ a.1 * MvPolynomial.psum (Fin n) ℂ a.2)) v := by
      rw [← key, map_mul, map_natCast, mul_apply_eq_comp, natCast_apply_eq_smul,
        Nat.cast_smul_eq_nsmul]
    rw [h3]
    have h4 : ∀ k : ℕ, Φ ((-1) ^ k) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ M) := by
      intro k; rw [map_pow, map_neg, map_one, ← neg_one_smul ℂ, _root_.smul_pow, one_pow]
    rw [map_mul, h4, map_sum, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [one_apply_eq_self]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    rw [map_mul, mul_apply_eq_comp, h a.2 (by omega), map_smul, map_mul, h4, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, ih a.1 ha.2, smul_smul, smul_smul]
    congr 1; ring
  apply smul_right_injective M hj'
  change (j : ℂ) • _ = (j : ℂ) • _
  rw [h1, ← Finset.sum_smul, smul_smul, smul_smul, h2]

/-! ### Action on functions of `w i` -/

/-- The Calogero–Moser matrix: diagonal entries `κ i`, off-diagonal entries `(z i - z j)⁻¹`. -/
@[expose] public def calogeroMoserMatrix : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then κ i else (z i - z j)⁻¹

/-- The function `w ↦ v (w i)`. -/
def coordFun (i : Fin n) (v : Fin n → ℂ) : PermFun n := fun w => v (w i)

lemma x_coordFun (i : Fin n) (v : Fin n → ℂ) :
    x z i (coordFun i v) = coordFun i (diagonal z *ᵥ v) := by
  ext w; simp [coordFun, mulVec_diagonal]

lemma y_coordFun (i : Fin n) (v : Fin n → ℂ) :
    y z κ i (coordFun i v) = coordFun i (calogeroMoserMatrix z κ *ᵥ v) := by
  ext w
  rw [y_apply]
  simp only [coordFun, Perm.mul_apply, swap_apply_left, mulVec, dotProduct, calogeroMoserMatrix,
    of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (w i))]
  simp only [ite_true]
  congr 1
  refine Finset.sum_bij (fun j _ => w j) ?_ ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact w.injective h
  · intro b hb; exact ⟨w.symm b, by simpa [Equiv.symm_apply_eq] using hb, by simp⟩
  · intro j hj
    have : j ≠ i := by simpa using hj
    rw [ite_eq_right (fun h => this (w.injective h).symm)]

lemma y_pow_coordFun (i : Fin n) (k : ℕ) (v : Fin n → ℂ) :
    (y z κ i ^ k) (coordFun i v) = coordFun i ((calogeroMoserMatrix z κ ^ k) *ᵥ v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, y_coordFun, ih, pow_succ, mulVec_mulVec]

lemma coordFun_add (i : Fin n) (v v' : Fin n → ℂ) :
    coordFun i (v + v') = coordFun i v + coordFun i v' := rfl
lemma coordFun_smul (i : Fin n) (c : ℂ) (v : Fin n → ℂ) :
    coordFun i (c • v) = c • coordFun i v := rfl

lemma coordFun_sum {ι : Type*} (s : Finset ι) (i : Fin n) (v : ι → Fin n → ℂ) :
    coordFun i (∑ k ∈ s, v k) = ∑ k ∈ s, coordFun i (v k) := by
  ext w; simp [coordFun]

/-- The matrix `D + Q(Λ)`, with `D = diagonal z` and `Λ` the Calogero–Moser matrix. -/
def shiftedMatrix (Q : ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal z + aeval (calogeroMoserMatrix z κ) Q

lemma shiftedX_coordFun (Q : ℂ[X]) (i : Fin n) (v : Fin n → ℂ) :
    shiftedX z κ Q i (coordFun i v) = coordFun i (shiftedMatrix z κ Q *ᵥ v) := by
  rw [shiftedX, LinearMap.add_apply, x_coordFun, shiftedMatrix, add_mulVec, coordFun_add]
  congr 1
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, sum_mulVec, coordFun_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, y_pow_coordFun, smul_mulVec, coordFun_smul]

lemma shiftedX_pow_coordFun (Q : ℂ[X]) (i : Fin n) (k : ℕ) (v : Fin n → ℂ) :
    (shiftedX z κ Q i ^ k) (coordFun i v) = coordFun i ((shiftedMatrix z κ Q ^ k) *ᵥ v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, shiftedX_coordFun, ih, pow_succ, mulVec_mulVec]

lemma sum_coordFun (v : Fin n → ℂ) : ∑ i, coordFun i v = (∑ i, v i) • (1 : PermFun n) := by
  ext w
  simp only [Finset.sum_apply, coordFun, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact Equiv.sum_comp w v

/-- For injective `z`, its commutator with `diagonal z` is `1` minus the all-ones matrix. -/
public lemma calogeroMoserMatrix_mul_diagonal_sub (hz : Function.Injective z) :
    calogeroMoserMatrix z κ * diagonal z - diagonal z * calogeroMoserMatrix z κ =
      1 - Matrix.of fun _ _ => 1 := by
  ext i j
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, calogeroMoserMatrix, of_apply,
    Matrix.one_apply]
  split_ifs with h
  · subst h; ring
  · have : z i - z j ≠ 0 := sub_ne_zero.mpr fun h' => h (hz h')
    field_simp; ring

lemma sum_mulVec_one_eq_trace (hz : Function.Injective z) (Q : ℂ[X]) (k : ℕ) :
    ∑ i, ((shiftedMatrix z κ Q ^ k) *ᵥ 1) i = (shiftedMatrix z κ Q ^ k).trace := by
  set B := shiftedMatrix z κ Q with hB
  set L := calogeroMoserMatrix z κ with hL
  have h1 : (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℂ) = 1 - (L * B - B * L) := by
    have h2 : L * aeval L Q = aeval L Q * L := (commute_aeval (Commute.refl L) Q).eq
    rw [hB, shiftedMatrix, mul_add, add_mul, h2, add_sub_add_right_eq_sub,
      calogeroMoserMatrix_mul_diagonal_sub z κ hz]; abel
  have h3 : ∑ i, ((B ^ k) *ᵥ 1) i = ((B ^ k) * (Matrix.of fun _ _ => 1)).trace := by
    simp [mulVec, dotProduct, trace, Matrix.mul_apply]
  rw [h3, h1, mul_sub, mul_sub, mul_one, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
    trace_mul_comm (B ^ k * L) B, ← mul_assoc, ← pow_succ', pow_succ, sub_self, sub_zero]

lemma exists_trace_pow_eq_sum (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ r : Fin n → ℂ, (∀ k, ∑ i, r i ^ k = (B ^ k).trace) ∧ ∏ i, r i = B.det := by
  have hcard : B.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = B.charpoly.roots := Quot.exists_rep _
  have hlen : l.length = n := by rw [← hcard, ← hl, Multiset.coe_card]
  subst hlen
  have hr : (Finset.univ.val.map fun i : Fin l.length => l[i]) = B.charpoly.roots := by
    rw [← hl]
    simp
  refine ⟨fun i => l[i], fun k => ?_, ?_⟩
  · have h := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ (Matrix.toLin' B) k
    rw [Algebra.algebraMap_self, Polynomial.map_id, RingHom.id_apply,
      Matrix.charpoly_toLin', ← hr, Multiset.map_map, ← Matrix.toLin'_pow,
      Matrix.trace_toLin'_eq] at h
    exact h
  · rw [Matrix.det_eq_prod_roots_charpoly, ← hr]; rfl

lemma one_eq_coordFun (i : Fin n) : (1 : PermFun n) = coordFun i 1 := rfl

section Product

variable (hz : Function.Injective z) (Q : ℂ[X])
  (Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (PermFun n))
  (hΦ : ∀ i, Φ (MvPolynomial.X i) = shiftedX z κ Q i)

include hz hΦ

lemma prod_one : Φ (∏ i, MvPolynomial.X i) 1 = (shiftedMatrix z κ Q).det • (1 : PermFun n) := by
  obtain ⟨r, hr, hdet⟩ := exists_trace_pow_eq_sum (shiftedMatrix z κ Q)
  have h := eq_smul_of_newton Φ (1 : PermFun n) r (fun k _ => by
    rw [MvPolynomial.psum, map_sum, LinearMap.sum_apply, hr, ← sum_mulVec_one_eq_trace z κ hz,
      ← sum_coordFun]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, hΦ, one_eq_coordFun i, shiftedX_pow_coordFun]) n
  have h2 : MvPolynomial.esymm (Fin n) ℂ n = ∏ i, MvPolynomial.X i := by
    have h3 := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at h3
    rw [MvPolynomial.esymm, h3, Finset.sum_singleton]
  rw [h2] at h
  rw [h, map_prod, ← hdet]
  simp

omit hz in
lemma R_prod (u : Perm (Fin n)) (S : Finset (Fin n)) :
    R u * Φ (∏ j ∈ S, MvPolynomial.X j) =
      Φ (∏ j ∈ S.map u.toEmbedding, MvPolynomial.X j) * R u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.map_insert, Finset.prod_insert (by simpa using hi), map_mul,
      map_mul, hΦ, ← mul_assoc, R_shiftedX, mul_assoc, ih, ← mul_assoc]
    congr 2
    rw [Equiv.coe_toEmbedding, hΦ]

lemma y_prod {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    y z κ i * Φ (∏ j ∈ S, MvPolynomial.X j) = Φ (∏ j ∈ S, MvPolynomial.X j) * y z κ i +
      ∑ j ∈ S, Φ (∏ l ∈ S.erase j, MvPolynomial.X l) * R (swap i j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert l S hl ih =>
    have hil : i ≠ l := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
    have hmap : S.map (swap i l).toEmbedding = S := by
      ext t
      rw [Finset.mem_map_equiv, Equiv.symm_swap, swap_apply_def]
      split_ifs with h1 h2 <;> simp_all
    rw [Finset.prod_insert hl, map_mul, ← mul_assoc, hΦ, y_shiftedX z κ hz Q hil, add_mul,
      mul_assoc, ih hiS, R_prod z κ Q Φ hΦ, hmap, Finset.sum_insert hl, Finset.erase_insert hl,
      mul_add, Finset.mul_sum, ← mul_assoc]
    rw [add_assoc, add_comm (Finset.sum _ _)]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≠ l := fun h => hl (h ▸ hj)
    rw [Finset.erase_insert_of_ne hjl.symm, Finset.prod_insert (by simp [hl]), map_mul, hΦ,
      mul_assoc]

lemma y_prod_univ (i : Fin n) :
    y z κ i * Φ (∏ j, MvPolynomial.X j) = Φ (∏ j, MvPolynomial.X j) * y z κ i := by
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase _ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, ← mul_assoc, hΦ,
    y_shiftedX_self z κ hz Q, sub_mul, mul_assoc, y_prod z κ hz Q Φ hΦ hi, mul_add, ← mul_assoc,
    add_sub_assoc, add_eq_left, sub_eq_zero, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  rw [R_prod z κ Q Φ hΦ, ← mul_assoc]
  congr 1
  rw [← hΦ, ← map_mul]
  congr 1
  rw [← Finset.prod_insert (by simp)]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map_equiv,
    Equiv.symm_swap, swap_apply_def]
  split_ifs with h1 h2 <;> simp_all

lemma prod_eq_det (φ : PermFun n) :
    Φ (∏ i, MvPolynomial.X i) φ = (shiftedMatrix z κ Q).det • φ := by
  have hcomm : ∀ i, Φ (∏ j, MvPolynomial.X j) * x z i = x z i * Φ (∏ j, MvPolynomial.X j) := by
    intro i
    have h1 : Commute (Φ (∏ j, MvPolynomial.X j)) (y z κ i) := (y_prod_univ z κ hz Q Φ hΦ i).symm
    have h2 : Commute (Φ (∏ j, MvPolynomial.X j)) (shiftedX z κ Q i) := by
      rw [← hΦ]; exact (Commute.all _ _).map Φ
    have h3 : x z i = shiftedX z κ Q i - aeval (y z κ i) Q := by rw [shiftedX]; abel
    rw [h3]
    exact h2.sub_right (commute_aeval h1 Q)
  have h1 := prod_one z κ hz Q Φ hΦ
  ext w
  rw [apply_of_comm z hz _ hcomm, Pi.smul_apply, smul_eq_mul]
  congr 1
  have h2 := apply_of_comm z hz _ hcomm 1 w
  rw [h1] at h2
  simpa using h2.symm

end Product

/-! ### Nilpotency of the `y i` and their common kernel -/

lemma y_sum_x (hz : Function.Injective z) (i : Fin n) :
    y z κ i * ∑ j, x z j = (∑ j, x z j) * y z κ i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, add_mul, y_x_self z κ hz,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun j hj => y_x z κ hz
      (show i ≠ j by simpa [eq_comm] using hj), Finset.sum_add_distrib]
  abel

lemma sum_y_pow_x (hz : Function.Injective z) (k : ℕ) (j : Fin n) :
    (∑ i, y z κ i ^ k) * x z j = x z j * ∑ i, y z κ i ^ k := by
  have h1 : y z κ j ^ k * ∑ i, x z i = (∑ i, x z i) * y z κ j ^ k :=
    ((show Commute (y z κ j) _ from y_sum_x z κ hz j).pow_left k).eq
  have h2 : ∀ i ∈ Finset.univ.erase j, y z κ i ^ k * x z j - x z j * y z κ i ^ k =
      y z κ j ^ k * x z i - x z i * y z κ j ^ k := by
    intro i hi
    have hij : i ≠ j := by simpa using hi
    rw [y_pow_x z κ hz hij, y_pow_x z κ hz hij.symm, add_sub_cancel_left, add_sub_cancel_left,
      Equiv.swap_comm]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have h : Commute (y z κ i) (y z κ j) := y_comm z κ hz i j
    rw [(h.pow_pow _ _).eq]
    congr 2; omega
  rw [← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl h2,
    Finset.add_sum_erase _ (fun i => y z κ j ^ k * x z i - x z i * y z κ j ^ k) (Finset.mem_univ j),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, sub_self]

lemma sum_y_pow_eq_zero (hz : Function.Injective z) (hnil : IsNilpotent (calogeroMoserMatrix z κ))
    {k : ℕ} (hk : 0 < k) : ∑ i, y z κ i ^ k = 0 := by
  have h1 : (∑ i, y z κ i ^ k) 1 = 0 := by
    have h2 : ∑ i, ((calogeroMoserMatrix z κ ^ k) *ᵥ 1) i =
        (calogeroMoserMatrix z κ ^ k).trace := by
      have h1 : (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℂ) =
          1 - (calogeroMoserMatrix z κ * diagonal z - diagonal z * calogeroMoserMatrix z κ) := by
        rw [calogeroMoserMatrix_mul_diagonal_sub z κ hz]; abel
      have h3 : ∑ i, ((calogeroMoserMatrix z κ ^ k) *ᵥ 1) i =
          ((calogeroMoserMatrix z κ ^ k) * (Matrix.of fun _ _ => 1)).trace := by
        simp [mulVec, dotProduct, trace, Matrix.mul_apply]
      rw [h3, h1, mul_sub, mul_sub, mul_one, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
        trace_mul_comm (calogeroMoserMatrix z κ ^ k * diagonal z), ← mul_assoc, ← pow_succ',
        pow_succ, sub_self, sub_zero]
    have h3 : (calogeroMoserMatrix z κ ^ k).trace = 0 := by
      have := (hnil.pow_of_pos hk.ne')
      exact (Matrix.isNilpotent_trace_of_isNilpotent this).eq_zero
    rw [LinearMap.sum_apply]
    have : ∀ i, (y z κ i ^ k) 1 = coordFun i ((calogeroMoserMatrix z κ ^ k) *ᵥ 1) := fun i => by
      rw [one_eq_coordFun i, y_pow_coordFun]
    simp only [this]
    rw [sum_coordFun, h2, h3, zero_smul]
  apply LinearMap.ext; intro φ; funext w
  have h4 := apply_of_comm z hz _ (sum_y_pow_x z κ hz k)
  have h5 := h4 1 w
  rw [h1] at h5
  have h6 : (∑ i, y z κ i ^ k) (Pi.single w 1) w = 0 := by simpa using h5.symm
  rw [h4, h6, zero_mul]; rfl

lemma y_pow_card (hz : Function.Injective z) (hnil : IsNilpotent (calogeroMoserMatrix z κ))
    (i : Fin n) : y z κ i ^ n = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_hom (y z κ) (y_comm z κ hz)
  have h1 : ∀ j, 0 < j → Φ (MvPolynomial.esymm (Fin n) ℂ j) = 0 := by
    intro j hj
    apply LinearMap.ext; intro v
    rw [eq_smul_of_newton Φ v 0 (fun k hk => ?_) j]
    · have : MvPolynomial.eval (0 : Fin n → ℂ) (MvPolynomial.esymm (Fin n) ℂ j) = 0 := by
        rw [MvPolynomial.esymm, map_sum]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
        rw [map_prod]
        exact Finset.prod_eq_zero ha (by simp)
      rw [this, zero_smul]; rfl
    · rw [MvPolynomial.psum, map_sum]
      simp only [map_pow, hΦ]
      rw [sum_y_pow_eq_zero z κ hz hnil hk]
      simp [hk.ne']
  have h2 := congrArg (Polynomial.eval (-MvPolynomial.X i))
    (MvPolynomial.prod_C_add_X_eq_sum_esymm ℂ (Fin n))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
    Polynomial.eval_finsetSum] at h2
  have h3 := congrArg Φ h2
  rw [map_zero, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero] at h3
  · simp only [Fintype.card_fin, MvPolynomial.esymm_zero, Polynomial.C_1, one_mul, tsub_zero,
      Polynomial.eval_pow, Polynomial.eval_X, map_pow, map_neg, hΦ, zero_add] at h3
    exact ring_aux₄ h3
  · intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, h1 _ (Nat.succ_pos j), zero_mul]

lemma exists_common_ker {M ι : Type*} [AddCommGroup M] [Module ℂ M] [Nontrivial M] [Finite ι]
    (T : ι → Module.End ℂ M) (hT : ∀ i j, T i * T j = T j * T i) (hn : ∀ i, IsNilpotent (T i)) :
    ∃ v : M, v ≠ 0 ∧ ∀ i, T i v = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, ∃ v : M, v ≠ 0 ∧ ∀ i ∈ S, T i v = 0 by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => obtain ⟨v, hv⟩ := exists_ne (0 : M); exact ⟨v, hv, by simp⟩
  | insert l S _ ih =>
    obtain ⟨v, hv, hS⟩ := ih
    obtain ⟨N, hN⟩ := hn l
    have hex : ∃ m, (T l ^ m) v = 0 := ⟨N, by rw [hN]; rfl⟩
    classical
    set m := Nat.find hex with hm
    have hm0 : m ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [← hm, h0] at this
      exact hv (by simpa using this)
    refine ⟨(T l ^ (m - 1)) v, Nat.find_min hex (by omega), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      exact Nat.find_spec hex
    · rw [← mul_apply_eq_comp, ((show Commute (T i) (T l) from hT i l).pow_right _).eq,
        mul_apply_eq_comp, hS i hi, map_zero]

/-! ### Colourings -/

section Colour

variable {p : ℕ} (a : Fin p → ℂ)

/-- The product of the parameters `a j` over the points of colour `j`. -/
def colourProd (g : Fin n → Option (Fin p)) : ℂ := ∏ l, (g l).elim 1 a

lemma colourProd_update (g : Fin n → Option (Fin p)) (i : Fin n) (c : Option (Fin p)) :
    colourProd a (Function.update g i c) =
      c.elim 1 a * ∏ l ∈ Finset.univ.erase i, (g l).elim 1 a := by
  rw [colourProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (by simpa using hl)]

lemma colourProd_eq (g : Fin n → Option (Fin p)) (i : Fin n) :
    colourProd a g = (g i).elim 1 a * ∏ l ∈ Finset.univ.erase i, (g l).elim 1 a := by
  rw [colourProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- The permutation `P.1` is compatible with the partial colouring `P.2`: the colouring is constant
on the orbits, uncoloured points are fixed, and only points of `S` are coloured. -/
def IsCompatible (S : Finset (Fin n)) (P : Perm (Fin n) × (Fin n → Option (Fin p))) : Prop :=
  (∀ l, P.2 (P.1 l) = P.2 l) ∧ (∀ l, P.2 l = none → P.1 l = l) ∧ ∀ l, l ∉ S → P.2 l = none

instance instDecidablePredIsCompatible (S : Finset (Fin n)) :
    DecidablePred (IsCompatible (p := p) S) := fun _ => by
  unfold IsCompatible; infer_instance

variable (Ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (PermFun n)) (φ : PermFun n)

/-- The term of a pair (permutation, colouring) in the expansion of the product of the operators
`x i + Q (y i)`. -/
def colourTerm (S : Finset (Fin n)) (P : Perm (Fin n) × (Fin n → Option (Fin p))) : PermFun n :=
  colourProd a P.2 • Ψ (∏ l ∈ S.filter fun l => P.2 l = none, MvPolynomial.X l) (R P.1 φ)

/-- The sum of the terms of the compatible pairs whose coloured points lie in `S`. -/
def colourSum (S : Finset (Fin n)) : PermFun n :=
  ∑ P ∈ Finset.univ.filter (IsCompatible (p := p) S), colourTerm a Ψ φ S P

lemma colourSum_empty : colourSum a Ψ φ ∅ = φ := by
  have : Finset.univ.filter (IsCompatible (n := n) (p := p) ∅) = {(1, fun _ => none)} := by
    ext ⟨σ, g⟩
    simp only [IsCompatible, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      not_false_eq_true, forall_true_left, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨Equiv.ext fun l => h2 l (h3 l), funext h3⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [colourSum, this, Finset.sum_singleton, colourTerm]
  simp only [colourProd, Option.elim_none, Finset.prod_const_one, one_smul, Finset.filter_empty,
    Finset.prod_empty, map_one, one_apply_eq_self]
  ext w; simp

/-- The part of `colourSum` over `insert i S` in which `i` has colour `j`. -/
def colourSumAt (S : Finset (Fin n)) (i : Fin n) (j : Fin p) : PermFun n :=
  ∑ P ∈ Finset.univ.filter (fun P => IsCompatible (p := p) (insert i S) P ∧ P.2 i = some j),
    colourTerm a Ψ φ S P

lemma filter_none_update {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (g : Fin n → Option (Fin p)) (c : Option (Fin p)) :
    (S.filter fun l => Function.update g i c l = none) = S.filter fun l => g l = none := by
  refine Finset.filter_congr fun l hl => ?_
  have hli : l ≠ i := by rintro rfl; exact hi hl
  rw [Function.update_of_ne hli]

lemma colourSumAt_fixed {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (j : Fin p) :
    ∑ P ∈ (Finset.univ.filter
        (fun P => IsCompatible (p := p) (insert i S) P ∧ P.2 i = some j)).filter
      (fun P => P.1 i = i), colourTerm a Ψ φ S P = a j • colourSum a Ψ φ S := by
  rw [colourSum, Finset.smul_sum]
  refine Finset.sum_nbij' (fun P => (P.1, Function.update P.2 i none))
    (fun P => (P.1, Function.update P.2 i (some j))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, g⟩ h
    obtain ⟨h, h5⟩ := Finset.mem_filter.mp h
    obtain ⟨-, ⟨h1, h2, h3⟩, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3 h4 h5
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> dsimp only <;> intro l
    · rcases eq_or_ne l i with rfl | hl
      · rw [h5]
      · rw [Function.update_of_ne hl, Function.update_of_ne, h1]
        intro h; exact hl (σ.injective (h.trans h5.symm))
    · rcases eq_or_ne l i with rfl | hl
      · exact fun _ => h5
      · rw [Function.update_of_ne hl]; exact h2 l
    · intro hl
      rcases eq_or_ne l i with rfl | hli
      · simp
      · rw [Function.update_of_ne hli]
        exact h3 l (by simp [hli, hl])
  · rintro ⟨σ, g⟩ h
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3
    have h5 : σ i = i := h2 i (h3 i hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩, h5⟩
    · dsimp only; intro l
      rcases eq_or_ne l i with rfl | hl
      · rw [h5]
      · rw [Function.update_of_ne hl, Function.update_of_ne, h1]
        intro h; exact hl (σ.injective (h.trans h5.symm))
    · dsimp only; intro l
      rcases eq_or_ne l i with rfl | hl
      · exact fun _ => h5
      · rw [Function.update_of_ne hl]; exact h2 l
    · dsimp only; intro l hl
      rw [Finset.mem_insert, not_or] at hl
      rw [Function.update_of_ne hl.1]; exact h3 l hl.2
    · dsimp only; rw [Function.update_self]
  · rintro ⟨σ, g⟩ h
    obtain ⟨h, h5⟩ := Finset.mem_filter.mp h
    obtain ⟨-, -, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h4 ⊢
    rw [Function.update_idem, ← h4, Function.update_eq_self]
  · rintro ⟨σ, g⟩ h
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp h
    dsimp only at h3 ⊢
    rw [Function.update_idem, ← h3 i hi, Function.update_eq_self]
  · rintro ⟨σ, g⟩ h
    obtain ⟨h, h5⟩ := Finset.mem_filter.mp h
    obtain ⟨-, -, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h4
    simp only [colourTerm]
    rw [filter_none_update hi, colourProd_update, colourProd_eq a g i, h4, smul_smul]
    simp

lemma colourSumAt_moved
    (Ψy : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S → ∀ v, y z κ i v = 0 →
      y z κ i (Ψ (∏ j ∈ S, MvPolynomial.X j) v) =
        ∑ j ∈ S, Ψ (∏ l ∈ S.erase j, MvPolynomial.X l) (R (swap i j) v))
    (hφ : ∀ i, y z κ i φ = 0) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (j : Fin p) :
    ∑ P ∈ (Finset.univ.filter
        (fun P => IsCompatible (p := p) (insert i S) P ∧ P.2 i = some j)).filter
      (fun P => ¬ P.1 i = i), colourTerm a Ψ φ S P = a j • y z κ i (colourSumAt a Ψ φ S i j) := by
  have hker : ∀ σ : Perm (Fin n), y z κ i (R σ φ) = 0 := by
    intro σ
    have := LinearMap.congr_fun (R_y z κ σ (σ.symm i)) φ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, Equiv.apply_symm_apply, hφ, map_zero] at this
    exact this.symm
  have h1 : a j • y z κ i (colourSumAt a Ψ φ S i j) =
      ∑ P ∈ Finset.univ.filter (fun P => IsCompatible (p := p) (insert i S) P ∧ P.2 i = some j),
        ∑ l ∈ S.filter (fun l => P.2 l = none), (a j * colourProd a P.2) •
          Ψ (∏ t ∈ (S.filter fun l => P.2 l = none).erase l, MvPolynomial.X t)
            (R (swap i l * P.1) φ) := by
    rw [colourSumAt, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [colourTerm, map_smul, Ψy _ _ (fun h => hi (Finset.mem_filter.mp h).1) _ (hker P.1),
      smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_apply_eq_comp (R _) (R _), R_mul]
  rw [h1, Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun P => (swap i P.2 * P.1.1, Function.update P.1.2 P.2 (some j)))
    (fun P => ⟨(swap i (P.1.symm i) * P.1, Function.update P.2 (P.1.symm i) none), P.1.symm i⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨σ, g⟩, l⟩ h
    obtain ⟨h, hl⟩ := Finset.mem_sigma.mp h
    obtain ⟨hlS, hl⟩ := Finset.mem_filter.mp hl
    obtain ⟨-, ⟨h1, h2, h3⟩, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3 h4 hl hlS
    have hli : l ≠ i := by rintro rfl; exact hi hlS
    have hσl : σ l = l := h2 l hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only; intro t
      rw [Perm.mul_apply]
      rcases eq_or_ne t l with rfl | ht
      · rw [hσl, swap_apply_right, Function.update_of_ne hli.symm, Function.update_self, h4]
      · have h5 : σ t ≠ l := fun h => ht (σ.injective (h.trans hσl.symm))
        rw [Function.update_of_ne ht]
        rcases eq_or_ne (σ t) i with h6 | h6
        · rw [h6, swap_apply_left, Function.update_self, ← h1, h6, h4]
        · rw [swap_apply_of_ne_of_ne h6 h5, Function.update_of_ne h5, h1]
    · dsimp only; intro t
      rw [Perm.mul_apply]
      rcases eq_or_ne t l with rfl | ht
      · rw [Function.update_self]; simp
      · rw [Function.update_of_ne ht]
        intro h5
        rw [h2 t h5, swap_apply_of_ne_of_ne _ ht]
        rintro rfl; rw [h4] at h5; simp at h5
    · dsimp only; intro t ht
      have h5 : t ≠ l := by rintro rfl; exact ht (Finset.mem_insert_of_mem hlS)
      rw [Function.update_of_ne h5]; exact h3 t ht
    · dsimp only; rw [Function.update_of_ne hli.symm, h4]
    · dsimp only; rw [Perm.mul_apply]
      intro h5
      have h6 : σ i = l := by
        have := congrArg (swap i l) h5
        rwa [swap_apply_self, swap_apply_left] at this
      exact hli.symm (σ.injective (h6.trans hσl.symm))
  · rintro ⟨σ, g⟩ h
    obtain ⟨h, h5⟩ := Finset.mem_filter.mp h
    obtain ⟨-, ⟨h1, h2, h3⟩, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3 h4 h5 ⊢
    set l := σ.symm i with hl
    have hσl : σ l = i := σ.apply_symm_apply i
    have hli : l ≠ i := by intro h; rw [h] at hσl; exact h5 hσl
    have hgl : g l = some j := by rw [← h1, hσl, h4]
    have hlS : l ∈ S := by
      by_contra h
      have := h3 l (by simp [hli, h])
      rw [this] at hgl; simp at hgl
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩,
      Finset.mem_filter.mpr ⟨hlS, ?_⟩⟩
    · dsimp only; intro t
      rw [Perm.mul_apply]
      rcases eq_or_ne t l with ht | ht
      · rw [ht, hσl, swap_apply_left]
      · have h6 : σ t ≠ i := fun h => ht (σ.injective (h.trans hσl.symm))
        rw [Function.update_of_ne ht]
        rcases eq_or_ne (σ t) l with h7 | h7
        · rw [h7, swap_apply_right, Function.update_of_ne hli.symm, ← h1 t, h7, h4, hgl]
        · rw [swap_apply_of_ne_of_ne h6 h7, Function.update_of_ne h7, h1]
    · dsimp only; intro t
      rw [Perm.mul_apply]
      rcases eq_or_ne t l with ht | ht
      · intro _; rw [ht, hσl, swap_apply_left]
      · rw [Function.update_of_ne ht]
        intro h6
        rw [h2 t h6, swap_apply_of_ne_of_ne _ ht]
        intro h7; rw [h7, h4] at h6; simp at h6
    · dsimp only; intro t ht
      have h6 : t ≠ l := by intro h; rw [h] at ht; exact ht (Finset.mem_insert_of_mem hlS)
      rw [Function.update_of_ne h6]; exact h3 t ht
    · dsimp only; rw [Function.update_of_ne hli.symm, h4]
    · dsimp only; rw [Function.update_self]
  · rintro ⟨⟨σ, g⟩, l⟩ h
    obtain ⟨h, hl⟩ := Finset.mem_sigma.mp h
    obtain ⟨hlS, hl⟩ := Finset.mem_filter.mp hl
    obtain ⟨-, ⟨h1, h2, h3⟩, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3 h4 hl hlS ⊢
    have hσl : σ l = l := h2 l hl
    have h5 : (swap i l * σ).symm i = l := by
      rw [Equiv.symm_apply_eq, Perm.mul_apply, hσl, swap_apply_right]
    rw [h5, ← mul_assoc, Equiv.swap_mul_self, one_mul, Function.update_idem, ← hl,
      Function.update_eq_self]
  · rintro ⟨σ, g⟩ h
    obtain ⟨h, h5⟩ := Finset.mem_filter.mp h
    obtain ⟨-, ⟨h1, h2, h3⟩, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2 h3 h4 h5 ⊢
    have hσl : σ (σ.symm i) = i := σ.apply_symm_apply i
    have hgl : g (σ.symm i) = some j := by rw [← h1, hσl, h4]
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul, Function.update_idem, ← hgl,
      Function.update_eq_self]
  · rintro ⟨⟨σ, g⟩, l⟩ h
    obtain ⟨h, hl⟩ := Finset.mem_sigma.mp h
    obtain ⟨hlS, hl⟩ := Finset.mem_filter.mp hl
    dsimp only at hl hlS ⊢
    simp only [colourTerm]
    rw [colourProd_update, colourProd_eq a g l, hl]
    have h5 : (S.filter fun t => Function.update g l (some j) t = none) =
        (S.filter fun t => g t = none).erase l := by
      ext t
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      rcases eq_or_ne t l with rfl | ht
      · simp
      · rw [Function.update_of_ne ht]; simp [ht]
    rw [h5]
    simp

lemma colourSumAt_eq
    (Ψy : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S → ∀ v, y z κ i v = 0 →
      y z κ i (Ψ (∏ j ∈ S, MvPolynomial.X j) v) =
        ∑ j ∈ S, Ψ (∏ l ∈ S.erase j, MvPolynomial.X l) (R (swap i j) v))
    (hφ : ∀ i, y z κ i φ = 0) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (j : Fin p) :
    colourSumAt a Ψ φ S i j =
      a j • colourSum a Ψ φ S + a j • y z κ i (colourSumAt a Ψ φ S i j) := by
  rw [← colourSumAt_fixed a Ψ φ hi j, ← colourSumAt_moved z κ a Ψ φ Ψy hφ hi j, colourSumAt,
    Finset.sum_filter_add_sum_filter_not]

lemma colourSum_insert (Ψx : ∀ i, Ψ (MvPolynomial.X i) = x z i) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) :
    colourSum a Ψ φ (insert i S) = x z i (colourSum a Ψ φ S) + ∑ j, colourSumAt a Ψ φ S i j := by
  rw [colourSum,
    ← Finset.sum_fiberwise (s := Finset.univ.filter (IsCompatible (p := p) (insert i S)))
      (g := fun P => P.2 i),
    Fintype.sum_option]
  congr 1
  · rw [colourSum, map_sum]
    have : (Finset.univ.filter (IsCompatible (p := p) (insert i S))).filter
        (fun P => P.2 i = none) = Finset.univ.filter (IsCompatible (p := p) S) := by
      ext ⟨σ, g⟩
      constructor
      · intro h
        obtain ⟨h, h4⟩ := Finset.mem_filter.mp h
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun l hl => ?_⟩
        rcases eq_or_ne l i with rfl | hli
        · exact h4
        · exact h3 l (by simp [hli, hl])
      · intro h
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2,
          fun l hl => h3 l fun h => hl (Finset.mem_insert_of_mem h)⟩, h3 i hi⟩
    rw [this]
    refine Finset.sum_congr rfl fun P hP => ?_
    have h4 : P.2 i = none := (Finset.mem_filter.mp hP).2.2.2 i hi
    rw [colourTerm, colourTerm, Finset.filter_insert, ite_eq_left h4,
      Finset.prod_insert (by simp [hi]), map_mul, mul_apply_eq_comp, Ψx, map_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [colourSumAt, Finset.filter_filter]
    refine Finset.sum_congr rfl fun P hP => ?_
    have h4 : P.2 i = some j := (Finset.mem_filter.mp hP).2.2
    rw [colourTerm, colourTerm, Finset.filter_insert, ite_eq_right (by rw [h4]; simp)]

end Colour

/-- The truncation of the power series `∑ j, a j / (1 - a j X)` to degree less than `N`. -/
def truncSeries {p : ℕ} (a : Fin p → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ j, C (a j) * ∑ k ∈ Finset.range N, (C (a j) * X) ^ k

lemma aeval_truncSeries {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (a : Fin p → ℂ) (N : ℕ) (t : A) :
    aeval t (truncSeries a N) = ∑ j, a j • ∑ k ∈ Finset.range N, (a j • t) ^ k := by
  simp only [truncSeries, map_sum, map_mul, map_pow, aeval_C, aeval_X, Algebra.smul_def]

lemma colourSum_eq_prod (hz : Function.Injective z) {p : ℕ} (a : Fin p → ℂ) {N : ℕ}
    (hN : ∀ i, y z κ i ^ N = 0) (Φ Ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (PermFun n))
    (hΦ : ∀ i, Φ (MvPolynomial.X i) = shiftedX z κ (truncSeries a N) i)
    (hΨ : ∀ i, Ψ (MvPolynomial.X i) = x z i) (φ : PermFun n) (hφ : ∀ i, y z κ i φ = 0)
    (S : Finset (Fin n)) :
    Φ (∏ i ∈ S, MvPolynomial.X i) φ = colourSum a Ψ φ S := by
  have hΨ0 : ∀ i, Ψ (MvPolynomial.X i) = shiftedX z κ 0 i := fun i => by
      rw [hΨ, shiftedX, map_zero, add_zero]
  have Ψy : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S → ∀ v, y z κ i v = 0 →
      y z κ i (Ψ (∏ j ∈ S, MvPolynomial.X j) v) =
        ∑ j ∈ S, Ψ (∏ l ∈ S.erase j, MvPolynomial.X l) (R (swap i j) v) := by
    intro S i hi v hv
    have h := LinearMap.congr_fun (y_prod z κ hz 0 Ψ hΨ0 hi) v
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hv, map_zero, zero_add,
      LinearMap.sum_apply] at h
    exact h
  induction S using Finset.induction_on with
  | empty => rw [colourSum_empty]; simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, map_mul, mul_apply_eq_comp, ih, hΦ, shiftedX, LinearMap.add_apply,
      colourSum_insert z a Ψ φ hΨ hi, aeval_truncSeries, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := colourSumAt_eq z κ a Ψ φ Ψy hφ hi j
    have h2 : (1 - a j • y z κ i) (colourSumAt a Ψ φ S i j) = a j • colourSum a Ψ φ S := by
      rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, sub_eq_iff_eq_add]
      exact h1
    have h3 : (∑ k ∈ Finset.range N, (a j • y z κ i) ^ k) * (1 - a j • y z κ i) = 1 := by
      rw [geom_sum_mul_neg, _root_.smul_pow, hN, smul_zero, sub_zero]
    rw [LinearMap.smul_apply, ← map_smul, ← h2, ← mul_apply_eq_comp, h3, one_apply_eq_self]

/-- The sum of the weights of the partial colourings of the module docstring, for `σ`. -/
@[expose] public def colouringWeight {p : ℕ} (a : Fin p → ℂ) (σ : Perm (Fin n)) : ℂ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin n → Option (Fin p) =>
    (∀ l, g (σ l) = g l) ∧ ∀ l, g l = none → σ l = l), ∏ l, (g l).elim (z l) a

lemma prod_x_apply (Ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ (PermFun n))
    (hΨ : ∀ i, Ψ (MvPolynomial.X i) = x z i) (T : Finset (Fin n)) (ψ : PermFun n)
    (w : Perm (Fin n)) : Ψ (∏ l ∈ T, MvPolynomial.X l) ψ w = (∏ l ∈ T, z (w l)) * ψ w := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert l T hl ih =>
    rw [Finset.prod_insert hl, Finset.prod_insert hl, map_mul, mul_apply_eq_comp, hΨ, x_apply, ih,
      mul_assoc]

/-- A joint eigenvector, for injective `z` and a nilpotent Calogero–Moser matrix. -/
public theorem exists_calogeroMoser_eigenvector (hz : Function.Injective z)
    (hnil : IsNilpotent (calogeroMoserMatrix z κ)) :
    ∃ φ : Perm (Fin n) → ℂ, φ ≠ 0 ∧ ∀ (p : ℕ) (a : Fin p → ℂ) (w : Perm (Fin n)),
      ∑ σ, colouringWeight z a σ * φ (σ * w) =
        (diagonal z + ∑ j, a j • (1 - a j • calogeroMoserMatrix z κ)⁻¹).det * φ w := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_common_ker (y z κ) (y_comm z κ hz)
    (fun i => ⟨n, y_pow_card z κ hz hnil i⟩)
  refine ⟨φ, hφ0, fun p a w => ?_⟩
  obtain ⟨N, hN⟩ := hnil
  obtain ⟨Φ, hΦ⟩ := exists_hom (shiftedX z κ (truncSeries a (N + n))) (shiftedX_comm z κ hz _)
  obtain ⟨Ψ, hΨ⟩ := exists_hom (x z) (x_comm z)
  have hy : ∀ i, y z κ i ^ (N + n) = 0 := fun i => by
    rw [pow_add, y_pow_card z κ hz ⟨N, hN⟩, mul_zero]
  have h1 := prod_eq_det z κ hz _ Φ hΦ φ
  rw [colourSum_eq_prod z κ hz a hy Φ Ψ hΦ hΨ φ hφ] at h1
  have h2 : shiftedMatrix z κ (truncSeries a (N + n)) = diagonal z + ∑ j, a j •
      (1 - a j • calogeroMoserMatrix z κ)⁻¹ := by
    rw [shiftedMatrix, aeval_truncSeries]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    symm
    apply Matrix.inv_eq_right_inv
    have hL : calogeroMoserMatrix z κ ^ (N + n) = 0 := by rw [pow_add, hN, zero_mul]
    rw [mul_neg_geom_sum, _root_.smul_pow, hL, smul_zero, sub_zero]
  rw [← h2]
  have h3 := congrFun h1 w
  rw [Pi.smul_apply, smul_eq_mul] at h3
  rw [← h3, colourSum, Finset.sum_apply]
  simp only [colouringWeight, Finset.sum_mul]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun P => ⟨w * P.1 * w⁻¹, fun l => P.2 (w⁻¹ l)⟩)
    (fun P => (w⁻¹ * P.1 * w, fun l => P.2 (w l))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, g⟩ h
    obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro l; simp [h1]
    · intro l hl
      dsimp only at hl
      rw [Perm.mul_apply, Perm.mul_apply, h2 _ hl]
      exact w.apply_symm_apply l
  · rintro ⟨σ, g⟩ h
    obtain ⟨-, h⟩ := Finset.mem_sigma.mp h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro l; simp [h1]
    · intro l hl
      dsimp only at hl
      simp [Perm.mul_apply, h2 _ hl]
    · intro l hl; exact absurd (Finset.mem_univ l) hl
  · rintro ⟨σ, g⟩ _
    simp [mul_assoc]
  · rintro ⟨σ, g⟩ _
    simp [mul_assoc]
  · rintro ⟨σ, g⟩ _
    simp only [colourTerm, Pi.smul_apply, smul_eq_mul, prod_x_apply z Ψ hΨ, R_apply,
      inv_mul_cancel_right]
    rw [← mul_assoc]
    congr 1
    rw [colourProd, Finset.prod_filter, ← Finset.prod_mul_distrib,
      ← Equiv.prod_comp w (fun l => (g (w⁻¹ l)).elim (z l) a)]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [show (w⁻¹ : Perm (Fin n)) (w l) = l from w.symm_apply_apply l]
    cases g l <;> simp

end SecantConjecture
