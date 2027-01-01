/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Tags
public import MathlibExt.GroupTheory.SpecificGroups.Dihedral.Commutators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Affine shifts with square symmetries

The affine group with translations in the rational function field and shifts in
the integers acts on the first coordinate of a pair. The symmetries of a square
act on the second. After translating the second vector by `c`, applying `k⁻¹` to
both vectors and symmetrizing the ordered pairing, the diagonal at `v` equals
`parity k v * l.val c`. The parity sums the coefficients labeled `k.face` modulo two.
-/

noncomputable section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

attribute [local instance] commutatorElement

/-- The symmetry group of the square. -/
public abbrev D := DihedralGroup 4

/-- An affine translation and shift together with a square symmetry. -/
@[ext] public structure Q where
  pos : K
  deg : ℤ
  face : D

/-- Compose the affine maps and multiply the square symmetries. -/
public instance instGroupQ : Group Q where
  mul x y := ⟨x.pos + RatFunc.X ^ x.deg * y.pos, x.deg + y.deg, x.face * y.face⟩
  one := ⟨0, 0, 1⟩
  inv x := ⟨RatFunc.X ^ (-x.deg) * x.pos, -x.deg, x.face⁻¹⟩
  mul_assoc x y z := by
    apply Q.ext
    · change x.pos + RatFunc.X ^ x.deg * y.pos +
          RatFunc.X ^ (x.deg + y.deg) * z.pos =
        x.pos + RatFunc.X ^ x.deg * (y.pos + RatFunc.X ^ y.deg * z.pos)
      rw [zpow_add₀ RatFunc.X_ne_zero, mul_assoc, mul_add, add_assoc]
    · exact add_assoc x.deg y.deg z.deg
    · exact mul_assoc x.face y.face z.face
  one_mul x := by
    apply Q.ext
    · change (0 : K) + RatFunc.X ^ (0 : ℤ) * x.pos = x.pos
      simp
    · exact zero_add x.deg
    · exact one_mul x.face
  mul_one x := by
    apply Q.ext
    · change x.pos + RatFunc.X ^ x.deg * 0 = x.pos
      simp
    · exact add_zero x.deg
    · exact mul_one x.face
  inv_mul_cancel x := by
    apply Q.ext
    · exact CharTwo.add_self_eq_zero (RatFunc.X ^ (-x.deg) * x.pos)
    · exact neg_add_cancel x.deg
    · exact inv_mul_cancel x.face

/-- Translation by `a`, fixing the label. -/
@[expose] public def trans (a : K) : Q := ⟨a, 0, 1⟩

/-- The shift of a product is the sum of the shifts. -/
public theorem deg_mul (x y : Q) : (x*y).deg = x.deg + y.deg := rfl

/-- Natural powers scale the shift. -/
public theorem deg_pow (x : Q) (n : ℕ) : (x^n).deg = n * x.deg := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih => rw [pow_succ, deg_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- By `DihedralGroup.commutator_eq_zpowers_r_one_sq`, commutators of square
symmetries are powers of the half-turn, so they square to one and commute with `z`. -/
private theorem symmetries (x y z : D) :
    ⁅x,y⁆ * ⁅x,y⁆ = 1 ∧ z * ⁅x,y⁆ = ⁅x,y⁆ * z := by
  have h : ⁅x,y⁆ ∈ Subgroup.zpowers (DihedralGroup.r 1 ^ 2 : D) := by
    change ⁅x,y⁆ ∈ (Subgroup.zpowers (DihedralGroup.r 1 ^ 2 : D) : Set D)
    rw [← (DihedralGroup.commutator_eq_zpowers_r_one_sq 4).2]
    exact ⟨x, y, rfl⟩
  obtain ⟨m, hm⟩ := h
  change (DihedralGroup.r 1 ^ 2 : D) ^ m = ⁅x,y⁆ at hm
  rw [← hm, DihedralGroup.r_pow, DihedralGroup.r_zpow]
  generalize (m : ZMod 4) = i
  cases z <;> rename_i j <;> revert i j <;> decide +kernel

private theorem comm_deg (x y : Q) : ⁅x,y⁆.deg = 0 := by
  change x.deg + y.deg + -x.deg + -y.deg = 0
  omega

/-- The square of any commutator in the affine and dihedral product is trivial. -/
public theorem comm_square (x y : Q) : ⁅x,y⁆ ^ 2 = 1 := by
  rw [sq]
  apply Q.ext
  · change ⁅x,y⁆.pos + RatFunc.X ^ ⁅x,y⁆.deg * ⁅x,y⁆.pos = 0
    simp [comm_deg, CharTwo.add_self_eq_zero]
  · rw [deg_mul, comm_deg, zero_add]; rfl
  · exact (symmetries x.face y.face 1).1

private theorem commute_zero (s t : Q) (ht : t.deg = 0)
    (hs : s.face * t.face = t.face * s.face) :
    ⁅s,t⁆ = trans (bin s.deg * t.pos) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Q.ext
  · change s.pos + RatFunc.X ^ s.deg * t.pos =
      bin s.deg * t.pos + RatFunc.X ^ (0 : ℤ) * t.pos + RatFunc.X ^ (0 + t.deg) * s.pos
    simp [ht, bin, add_mul, add_comm, CharTwo.add_cancel_left]
  · simp [deg_mul, trans, ht]
  · change s.face * t.face = 1 * t.face * s.face
    rw [one_mul, hs]

/-- Commuting with a pure translation multiplies its displacement by the shift binomial. -/
public theorem comm_trans (s : Q) (a : K) : ⁅s,trans a⁆ = trans (bin s.deg * a) :=
  commute_zero s (trans a) rfl (by simp [trans])

/-- Two further commutators turn an arbitrary commutator into a translation,
multiplying its displacement by the corresponding binomials. -/
public theorem nested (s t x y : Q) :
    ⁅s,⁅t,⁅x,y⁆⁆⁆ = trans (bin s.deg * (bin t.deg * ⁅x,y⁆.pos)) := by
  rw [commute_zero t _ (comm_deg x y) (symmetries x.face y.face t.face).2, comm_trans]

/-- A basis index records a position and a square symmetry. -/
public abbrev Index := K × D

/-- Binary vectors of finite support on the labeled positions. -/
public abbrev Vec := Index →₀ F

/-- Apply an affine shift and left multiply the label. -/
@[expose] public def act (g : Q) (i : Index) : Index :=
  (g.pos + RatFunc.X ^ g.deg * i.1, g.face * i.2)

/-- The permutation action on finite vectors. -/
@[expose] public def move (g : Q) : Vec →ₗ[F] Vec := Finsupp.lmapDomain F F (act g)

/-- A single coefficient moves with its index by `Finsupp.mapDomain_single`. -/
public theorem move_single (g : Q) (i : Index) (a : F) :
    move g (Finsupp.single i a) = Finsupp.single (act g i) a := Finsupp.mapDomain_single

/-- The identity fixes every finite vector. -/
public theorem move_one (v : Vec) : move 1 v = v := by
  have h : act 1 = id := by
    funext i
    change ((0 : K) + RatFunc.X ^ (0 : ℤ) * i.1, (1 : D) * i.2) = i
    simp
  rw [move, h, Finsupp.lmapDomain_id, LinearMap.id_apply]

/-- Multiplication in `Q` composes its actions on vectors. -/
public theorem move_mul (g h : Q) (v : Vec) : move (g*h) v = move g (move h v) := by
  have e : act (g*h) = act g ∘ act h := by
    funext i
    change (g.pos + RatFunc.X ^ g.deg * h.pos + RatFunc.X ^ (g.deg + h.deg) * i.1,
      g.face * h.face * i.2) = act g (act h i)
    simp [act, zpow_add₀ (RatFunc.X_ne_zero (K := AlgebraicClosure F)),
      mul_add, mul_assoc, add_assoc]
  rw [move, e, Finsupp.lmapDomain_comp]; rfl

private local instance orderK : LinearOrder K := by
  classical
  exact linearOrderOfSTO WellOrderingRel

private def weight (l : Lamp) (i j : Index) : F :=
  if i.2 = 1 ∧ j.2 = 1 ∧ i.1 < j.1 then l.val (i.1 + j.1) else 0

/-- The bilinear extension of the ordered lamp pairing on identity-labeled positions. -/
public def form (l : Lamp) : Vec →ₗ[F] Vec →ₗ[F] F :=
  Finsupp.linearCombination F fun i => Finsupp.linearCombination F (weight l i)

/-- Parity of the coefficients labeled by the square symmetry of `k`. -/
@[expose] public def parity (k : Q) : Vec →ₗ[F] F :=
  Finsupp.linearCombination F fun i => if i.2 = k.face then 1 else 0

private theorem weights (l : Lamp) (i j : Index) :
    weight l i j + weight l j i =
      if i.2 = 1 ∧ j.2 = 1 then l.val (i.1 + j.1) else 0 := by
  by_cases hi : i.2 = 1
  · by_cases hj : j.2 = 1
    · rcases lt_trichotomy i.1 j.1 with h | h | h
      · simp [weight, hi, hj, h, not_lt_of_ge h.le]
      · simp [weight, hi, hj, h, CharTwo.add_self_eq_zero, l.off]
      · simp [weight, hi, hj, h, not_lt_of_ge h.le, add_comm]
    · simp [weight, hj]
  · simp [weight, hi]

private def cross (l : Lamp) (k : Q) (c : K) (v w : Vec) : F :=
  form l (move k⁻¹ v) (move k⁻¹ (move (trans c) w)) +
    form l (move k⁻¹ (move (trans c) w)) (move k⁻¹ v)

private theorem cross_basis (l : Lamp) (k : Q) (c : K) (i j : Index) (a b : F) :
    cross l k c (Finsupp.single i a) (Finsupp.single j b) =
      a * b * (if i.2 = k.face ∧ j.2 = k.face then l.val (i.1 + j.1 + c) else 0) := by
  simp only [cross, move_single, form, Finsupp.linearCombination_single, LinearMap.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_comm b a, ← mul_add, weights]
  have h : (k⁻¹).face = k.face⁻¹ := rfl
  have e : (act k⁻¹ i).1 + (act k⁻¹ (act (trans c) j)).1 =
      RatFunc.X ^ (k⁻¹).deg * (i.1 + j.1 + c) := by
    simp only [act, trans, zpow_zero, one_mul, mul_add]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    abel
  rw [e, l.shift]
  simp [act, trans, h, inv_mul_eq_one, eq_comm]

private theorem cross_left (l : Lamp) (k : Q) (c : K) (v w z : Vec) :
    cross l k c (v + w) z = cross l k c v z + cross l k c w z := by
  simp only [cross, map_add, LinearMap.add_apply]
  abel

private theorem cross_right (l : Lamp) (k : Q) (c : K) (v w z : Vec) :
    cross l k c z (v + w) = cross l k c z v + cross l k c z w := by
  simp only [cross, map_add, LinearMap.add_apply]
  abel

private theorem cross_symm (l : Lamp) (k : Q) (c : K) (v w : Vec) :
    cross l k c v w = cross l k c w v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [cross]
  | add v z hv hz => rw [cross_left, cross_right, hv, hz]
  | single i a =>
    induction w using Finsupp.induction_linear with
    | zero => simp [cross]
    | add v z hv hz => rw [cross_left, cross_right, hv, hz]
    | single j b => simp only [cross_basis, mul_comm a b, add_comm i.1 j.1, and_comm]

/-- In the symmetrized pairing of a binary vector with its translate by `c`, after
applying `k⁻¹` to both, only the parity at the square label of `k` contributes. -/
public theorem translated_parity (l : Lamp) (k : Q) (c : K) (v : Vec) :
    form l (move k⁻¹ v) (move k⁻¹ (move (trans c) v)) +
      form l (move k⁻¹ (move (trans c) v)) (move k⁻¹ v) = parity k v * l.val c := by
  change cross l k c v v = _
  induction v using Finsupp.induction_linear with
  | zero => simp [cross]
  | single i a =>
    have e : a*a = a := (by decide : ∀ x : F, x*x = x) a
    rw [cross_basis, e, CharTwo.add_self_eq_zero, zero_add]
    by_cases hi : i.2 = k.face <;> simp [parity, hi]
  | add v w hv hw =>
    rw [cross_left, cross_right, cross_right, cross_symm l k c w v, hv, hw, map_add, add_mul]
    rw [add_assoc, CharTwo.add_cancel_left]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
