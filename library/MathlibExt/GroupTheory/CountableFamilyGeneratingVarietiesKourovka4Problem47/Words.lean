/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Bilinear
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Groups separating word identities

The projection group acts on a central extension of its regular module. The
bilinear forms give the correction to multiplication, one value at each
coordinate of the projection group. For bits with the bit at three set, the
word at three fails to be a law. On each assignment the value at any odd
natural index is that same word value raised to the character of the index.
-/

@[expose] public noncomputable section

namespace GroupLawSeparation

attribute [local instance] commutatorElement

/-- Coordinates of the witness group for a choice of bits. The projection acts
by left translation on both the finitely supported vector and the unrestricted function. -/
@[ext] structure Witness (b : ℕ → F) where
  /-- Projection to the affine and triangle symmetry group. -/
  q : Q
  /-- Finitely supported vector. -/
  v : V
  /-- Function on the projection group with values in the two-element field. -/
  z : Q → F

namespace Witness

variable {b : ℕ → F}

/-- Product using the action on both coordinates and the translated bilinear forms. -/
instance instMulWitness : Mul (Witness b) where
  mul x y := ⟨x.q * y.q, x.v + act x.q y.v,
    fun k => x.z k + y.z (x.q⁻¹ * k) + β b k x.v (act x.q y.v)⟩

/-- Identity projection with zero vector and zero function. -/
instance instOneWitness : One (Witness b) := ⟨⟨1, 0, 0⟩⟩

/-- Group structure with inverse obtained by translating the vector and
the function corrected by the diagonal of the form. -/
instance instGroupWitness : Group (Witness b) where
  inv x := ⟨x.q⁻¹, act x.q⁻¹ x.v, fun k => x.z (x.q * k) + β b (x.q * k) x.v x.v⟩
  mul_assoc x y w := by
    apply Witness.ext
    · exact mul_assoc _ _ _
    · change x.v + act x.q y.v + act (x.q * y.q) w.v =
        x.v + act x.q (y.v + act y.q w.v)
      rw [map_add, act_act, add_assoc]
    · funext k
      change x.z k + y.z (x.q⁻¹ * k) + β b k x.v (act x.q y.v) +
          w.z ((x.q * y.q)⁻¹ * k) + β b k (x.v + act x.q y.v) (act (x.q * y.q) w.v) =
        x.z k + (y.z (x.q⁻¹ * k) + w.z (y.q⁻¹ * (x.q⁻¹ * k)) +
          β b (x.q⁻¹ * k) y.v (act y.q w.v)) + β b k x.v (act x.q (y.v + act y.q w.v))
      rw [mul_inv_rev, mul_assoc, ← act_act, map_add (act x.q), map_add, LinearMap.add_apply,
        map_add, β_act]
      ac_rfl
  one_mul x := by
    change Witness.mk (1 * x.q) (0 + act 1 x.v)
      (fun k => 0 + x.z (1⁻¹ * k) + β b k 0 (act 1 x.v)) = x
    simp
  mul_one x := by
    change Witness.mk (x.q * 1) (x.v + act x.q 0)
      (fun k => x.z k + 0 + β b k x.v (act x.q 0)) = x
    simp
  inv_mul_cancel x := by
    apply Witness.ext
    · exact inv_mul_cancel _
    · exact add_twice (act x.q⁻¹ x.v)
    · funext k
      change x.z (x.q * k) + β b (x.q * k) x.v x.v + x.z ((x.q⁻¹)⁻¹ * k) +
        β b k (act x.q⁻¹ x.v) (act x.q⁻¹ x.v) = 0
      rw [β_act, inv_inv, add_assoc]
      exact CharTwo.add_self_eq_zero _

/-- Homomorphism taking each witness group element to its projection coordinate. -/
def proj : Witness b →* Q where
  toFun := q
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem mul_v (x y : Witness b) : (x * y).v = x.v + act (proj x) y.v := rfl

private theorem mul_z (x y : Witness b) (k : Q) :
    (x * y).z k = x.z k + y.z ((proj x)⁻¹ * k) + β b k x.v (act (proj x) y.v) := rfl

private def central (b : ℕ → F) (z : Q → F) : Witness b := ⟨1, 0, z⟩

private theorem central_diff (z w : Q → F) :
    central b z * (central b w)⁻¹ = central b (fun k => z k + w k) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Witness.ext
  · exact (one_mul (1 : Q)).symm
  · rw [mul_v]
    simp [central]
  · funext k
    rw [mul_z]
    simp [central, proj, CharTwo.add_cancel_right]

private theorem comm_kernel (x y : Witness b) (hx : proj x = 1) (hy : proj y = 1) :
    ⁅x, y⁆ = central b (fun k => β b k x.v y.v + β b k y.v x.v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  apply Witness.ext
  · simp only [show ∀ w : Witness b, w.q = proj w from fun _ => rfl]
    simp only [map_mul, hx, hy, show ∀ z, proj (central b z) = 1 from fun _ => rfl, one_mul]
  · simp only [mul_v, hx, hy, show ∀ z, proj (central b z) = 1 from fun _ => rfl,
      act_one, show ∀ z, (central b z).v = 0 from fun _ => rfl, add_zero, add_comm]
  · funext k
    simp only [mul_z, hx, hy, show ∀ z, proj (central b z) = 1 from fun _ => rfl, act_one,
      inv_one, one_mul, show ∀ z, (central b z).v = 0 from fun _ => rfl, map_zero,
      LinearMap.zero_apply, add_zero, show ∀ z, (central b z).z = z from fun _ => rfl]
    rw [add_comm (y.z k), add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, add_comm]

private theorem conj_v (h u : Witness b) (hu : proj u = 1) :
    (h * u * h⁻¹).v = act (proj h) u.v := by
  have he := congrArg Witness.v (mul_inv_cancel_right (h * u) h⁻¹)
  rw [inv_inv, mul_v, map_mul, map_mul, hu, mul_one, map_inv, mul_inv_cancel, act_one,
    mul_v h u] at he
  apply add_right_cancel (b := h.v)
  exact he.trans (add_comm _ _)

private theorem translated_comm (u h : Witness b) (a : A) (hu : proj u = 1)
    (hh : proj h = translate a) :
    ⁅u, h * u * h⁻¹⁆ = central b (fun k => parity k u.v * observe b a) := by
  rw [comm_kernel u _ hu (by simp [hu]), conj_v h u hu, hh]
  simp_rw [translated_diag]

end Witness

/-- With $[x,y]=xyx^{-1}y^{-1}$, put $u=[[x_0,x_1]^2,[x_2,x_3]^3]$ and
$h_n=[x_6^n,[x_4,x_5]^3]$ on the first seven free generators. For each
natural $m$ the word is $D_m D_1^{-1}$, where $D_n=[u,h_n u h_n^{-1}]$. -/
def E (m : ℕ) : FreeGroup ℕ :=
  let x := @FreeGroup.of ℕ
  let u := ⁅⁅x 0, x 1⁆ ^ 2, ⁅x 2, x 3⁆ ^ 3⁆
  let h := fun n : ℕ => ⁅x 6 ^ n, ⁅x 4, x 5⁆ ^ 3⁆
  let D := fun n => ⁅u, h n * u * (h n)⁻¹⁆
  D m * (D 1)⁻¹

/-- The reference word, the seven-generator word at index three. -/
def W : FreeGroup ℕ := E 3

namespace Witness

variable {b : ℕ → F} (φ : FreeGroup ℕ →* Witness b)

private def u : Witness b :=
  ⁅⁅φ (FreeGroup.of 0), φ (FreeGroup.of 1)⁆ ^ 2, ⁅φ (FreeGroup.of 2), φ (FreeGroup.of 3)⁆ ^ 3⁆

private def pair : A := ⁅proj (φ (FreeGroup.of 4)), proj (φ (FreeGroup.of 5))⁆.a

private def index : ℤ := (proj (φ (FreeGroup.of 6))).d

private def h (n : ℕ) : Witness b :=
  ⁅φ (FreeGroup.of 6) ^ n, ⁅φ (FreeGroup.of 4), φ (FreeGroup.of 5)⁆ ^ 3⁆

private theorem eval_comm (n : ℕ) :
    ⁅u φ, h φ n * u φ * (h φ n)⁻¹⁆ =
      central b (fun k => parity k (u φ).v * observe b (H (n * index φ) (pair φ))) := by
  apply translated_comm
  · simp only [u, map_commutatorElement, map_pow, comm_powers]
  · simp only [h, map_commutatorElement, map_pow, comm_cube, comm_translate, index, pair]

private theorem eval_E {m : ℕ} (hm : Odd m) :
    φ (E m) = central b (fun k => parity k (u φ).v * (χ b m * gate (index φ) (pair φ))) := by
  have em := eval_comm φ m
  have e1 := eval_comm φ 1
  unfold h u at em e1
  simp only [E, u, map_mul, map_inv, map_commutatorElement, map_pow, em, e1, central_diff]
  simp only [Nat.cast_one, one_mul, ← mul_add, jet b hm]

end Witness

/-- If the bit at three is one, then on every assignment to the witness group
and at every odd natural index, the indexed word is the reference word raised
to the value (zero or one) of the character at that index. -/
theorem separation {b : ℕ → F} (hb : b 3 = 1) {m : ℕ} (hm : Odd m)
    (φ : FreeGroup ℕ →* Witness b) : φ (E m) = φ W ^ (χ b m).val := by
  rw [W, Witness.eval_E φ hm, Witness.eval_E φ (show Odd 3 from ⟨1, rfl⟩),
    χ_prime b (show Nat.Prime 3 by decide), hb]
  rcases (by decide +kernel : ∀ x : ZMod 2, x = 0 ∨ x = 1) (χ b m) with h | h
  · simp [h]
    rfl
  · simp [h, show (1 : ZMod 2).val = 1 by decide]

/-- If the bit at three is one, the indexed word at any odd prime agrees on
every assignment to the witness group with the reference word raised to the
assigned bit at that prime. -/
theorem prime_identity {b : ℕ → F} (hb : b 3 = 1) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (φ : FreeGroup ℕ →* Witness b) : φ (E p) = φ W ^ (b p).val := by
  rw [separation hb ho, χ_prime b hp]

namespace Witness

variable {b : ℕ → F}

private theorem comm_v (x y : Witness b) (hxy : proj ⁅x, y⁆ = 1) :
    ⁅x, y⁆.v = (x.v + act (proj x) y.v) + (y.v + act (proj y) x.v) := by
  have h : ⁅x, y⁆ * (y * x) = x * y := by simp [commutatorElement_def, mul_assoc]
  have hv := congrArg Witness.v h
  rw [mul_v, hxy, act_one, mul_v y x, mul_v x y] at hv
  rw [← hv, add_assoc, add_twice, add_zero]

private theorem cube_v (x : Witness b) (hx : proj x = 1) : (x ^ 3).v = x.v := by
  rw [pow_succ, sq, mul_v, mul_v, map_mul, hx, one_mul, act_one, add_twice, zero_add]

private def reflection (b : ℕ → F) (n : ZMod 3) : Witness b :=
  ⟨⟨0, 0, DihedralGroup.sr n⟩, 0, 0⟩

private def move (b : ℕ → F) : Witness b := ⟨⟨0, 1, 1⟩, 0, 0⟩

private def letters (b : ℕ → F) : ℕ → Witness b
  | 0 => reflection b 0
  | 1 => reflection b 1
  | 2 => ⟨1, basis 1, 0⟩
  | 3 => reflection b 0
  | 4 => move b
  | 5 => ⟨translate (1, 0), 0, 0⟩
  | 6 => move b
  | _ => 1

private theorem pair_fst (b : ℕ → F) : (pair (FreeGroup.lift (letters b))).1 ≠ 0 := by
  simp only [pair, FreeGroup.lift_apply_of, letters]
  have hh := comm_translate (proj (move b)) 1 (1, 0)
  rw [pow_one, Nat.cast_one, one_mul] at hh
  change ⁅proj (move b), translate (1, 0)⁆.a.1 ≠ 0
  rw [hh]
  exact H_one_fst

private theorem parity_u (b : ℕ → F) : parity 1 (u (FreeGroup.lift (letters b))).v = 1 := by
  let x := reflection b 0
  let y := reflection b 1
  let z : Witness b := ⟨1, basis 1, 0⟩
  let c := ⁅x, y⁆ ^ 2
  let j := ⁅z, x⁆ ^ 3
  have hz : proj z = 1 := rfl
  have hj : proj ⁅z, x⁆ = 1 := by rw [map_commutatorElement, hz, commutatorElement_one_left]
  have hj' : proj j = 1 := by rw [show j = ⁅z, x⁆ ^ 3 from rfl, map_pow, hj, one_pow]
  have hv : j.v = basis 1 + basis (proj x) := by
    rw [show j = ⁅z, x⁆ ^ 3 from rfl, cube_v _ hj, comm_v _ _ hj, hz, act_one,
      show x.v = 0 from rfl, show z.v = basis 1 from rfl, zero_add, add_zero, act_basis, mul_one]
  have hs : (proj c).s = DihedralGroup.r 1 := by
    simp only [c, sq, map_mul, map_inv, commutatorElement_def, Q.mul_s, Q.inv_s,
      show (proj x).s = DihedralGroup.sr 0 from rfl,
      show (proj y).s = DihedralGroup.sr 1 from rfl]
    decide +kernel
  simp only [u, FreeGroup.lift_apply_of, letters]
  change parity 1 ⁅c, j⁆.v = 1
  rw [comm_v c j (by rw [map_commutatorElement, hj', commutatorElement_one_right]),
    hj', act_one, hv, add_comm _ c.v, add_add_add_comm, add_twice, zero_add]
  simp only [map_add, act_basis, mul_one, parity_basis, Q.mul_s, Q.one_s, hs,
    show (proj x).s = DihedralGroup.sr 0 from rfl]
  decide +kernel

end Witness

/-- There is a substitution with translation coordinates zero or `(1,0)` and
vectors zero or the identity basis vector on generators. The auxiliary bracket
has parity one at the identity, the commutator of letters four and five has
translation `H 1 (1,0)`, and the last shift index is one. -/
theorem exists_calibration (b : ℕ → F) :
    ∃ φ : FreeGroup ℕ →* Witness b,
      (∀ i, (φ (.of i)).q.a = 0 ∨ (φ (.of i)).q.a = (1, 0)) ∧
      (∀ i, (φ (.of i)).v = 0 ∨ (φ (.of i)).v = basis 1) ∧
      parity 1 ⁅⁅φ (.of 0), φ (.of 1)⁆ ^ 2, ⁅φ (.of 2), φ (.of 3)⁆ ^ 3⁆.v = 1 ∧
      ⁅(φ (.of 4)).q, (φ (.of 5)).q⁆.a = H 1 (1, 0) ∧ (φ (.of 6)).q.d = 1 := by
  refine ⟨FreeGroup.lift (Witness.letters b), ?_, ?_, Witness.parity_u b, ?_, ?_⟩
  · intro i
    rw [FreeGroup.lift_apply_of]
    unfold Witness.letters
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro i
    rw [FreeGroup.lift_apply_of]
    unfold Witness.letters
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  · have h := comm_translate (Witness.move b).q 1 (1, 0)
    rw [pow_one, Nat.cast_one, one_mul] at h
    simp only [FreeGroup.lift_apply_of, Witness.letters, h]
    rfl
  · rw [FreeGroup.lift_apply_of]; rfl

/-- For every bit assignment with bit one at three, some evaluation into the
corresponding witness group sends the reference word to a nonidentity element. -/
theorem W_not_law {b : ℕ → F} (hb : b 3 = 1) :
    ∃ φ : FreeGroup ℕ →* Witness b, φ W ≠ 1 := by
  let φ := FreeGroup.lift (Witness.letters b)
  refine ⟨φ, ?_⟩
  have hi : Witness.index φ = 1 := by
    simp only [φ, Witness.index, FreeGroup.lift_apply_of, Witness.letters]
    rfl
  rw [W, Witness.eval_E φ (show Odd 3 from ⟨1, rfl⟩)]
  intro he
  have h := congrArg (fun w : Witness b => w.z 1) he
  change parity 1 (Witness.u φ).v * (χ b 3 * gate (Witness.index φ) (Witness.pair φ)) = 0 at h
  rw [hi, gate_one (Witness.pair_fst b), Witness.parity_u b, χ_prime b (show Nat.Prime 3 by decide),
    hb, one_mul, one_mul] at h
  exact one_ne_zero h

end GroupLawSeparation
