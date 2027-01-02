/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.OddInvolution.OddImages

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

/-!
# Integer constraints for a central extension

A translation acts on two functions on a finite group. Their dot product contributes
to a central coordinate in the multiplication law. We first compute the function
coordinates over the integers, where they depend linearly on the generator values.

For a prescribed power that is trivial in the translation group, one scalar equation
per cyclic orbit suffices. When the translation group has odd order and the earlier
relations already vanish in the translation and integer function coordinates, a power
forced by those relations in every finite odd-order group requires no new equations.
A nonzero integer value would survive reduction modulo some odd number, contradicting
the forced relation in a finite group of odd order.
-/

namespace MathlibExt.GroupTheory.OddInvolution

open Matrix

variable {P R : Type} [Group P] [Ring R]

/-- Translation on functions from a group to an additive monoid, as an action by additive
endomorphisms. The action of `g` sends `x` to `h ↦ x (g⁻¹ * h)`. -/
@[expose] public def shift {A : Type} [AddMonoid A] : P →* AddMonoid.End (P → A) :=
  let : DistribMulAction P (P → A) :=
    { arrowAction with
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  DistribMulAction.toAddMonoidEnd P (P → A)

variable [Fintype P]

/-- Simultaneous translation preserves the dot product of functions on a finite group
with values in a ring, by `comp_equiv_dotProduct_comp_equiv`. -/
private lemma shift_dot (g : P) (x y : P → R) : shift g x ⬝ᵥ shift g y = x ⬝ᵥ y :=
  comp_equiv_dotProduct_comp_equiv x y (Equiv.mulLeft g⁻¹)

/-- A point of `P`, two functions from `P` to `R`, and a value in `R`. When `P` is a finite
group and `R` a ring, the first entry acts by translation and the last records a central term. -/
@[ext] public structure Lamps (P R : Type) where
  g : P
  x : P → R
  y : P → R
  t : R

/-- For a finite group `P` and a ring `R`, the product `a * b` multiplies the group entries
and adds the functions of `b` translated by `a.g` to those of `a`. The central coordinate is
`a.t + b.t` plus the dot product of `a.x` with the translate of `b.y` by `a.g`. -/
@[simps -fullyApplied] public instance instMulLamps : Mul (Lamps P R) :=
  ⟨fun a b => ⟨a.g * b.g, a.x + shift a.g b.x, a.y + shift a.g b.y,
    a.t + b.t + a.x ⬝ᵥ shift a.g b.y⟩⟩

/-- For a group `P` and a ring `R`, the unit of `Lamps P R` has group entry `1`, two zero
functions, and central coordinate `0`. -/
@[simps -fullyApplied] public instance instOneLamps : One (Lamps P R) := ⟨⟨1, 0, 0, 0⟩⟩

/-- For a finite group `P` and a ring `R`, the inverse of `a` has group entry `a.g⁻¹` and
the negatives of both functions translated by `a.g⁻¹`. Its central coordinate is the dot product
of `a.x` and `a.y` minus `a.t`. -/
public instance instInvLamps : Inv (Lamps P R) :=
  ⟨fun a => ⟨a.g⁻¹, -shift a.g⁻¹ a.x, -shift a.g⁻¹ a.y, -a.t + a.x ⬝ᵥ a.y⟩⟩

/-- For a finite group `P` and a ring `R`, the operations `instMulLamps`, `instOneLamps`,
and `instInvLamps` make `Lamps P R` a group. -/
public instance instGroupLamps : Group (Lamps P R) where
  mul_assoc a b c := by
    apply Lamps.ext <;>
      simp [mul_assoc, add_dotProduct, dotProduct_add, shift_dot, add_assoc]
    abel
  one_mul a := by apply Lamps.ext <;> simp
  mul_one a := by apply Lamps.ext <;> simp
  inv_mul_cancel a := by
    change (⟨a.g⁻¹, -shift a.g⁻¹ a.x, -shift a.g⁻¹ a.y, -a.t + a.x ⬝ᵥ a.y⟩ : Lamps P R) * a = 1
    apply Lamps.ext <;> simp [neg_dotProduct, shift_dot]

private lemma central_bit (a : Lamps P (ZMod 2)) (hg : a.g = 1) (hx : a.x = 0) (hy : a.y = 0) :
    a ^ 2 = 1 ∧ ∀ b, a * b = b * a := by
  have h : a.t + a.t = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  constructor
  · rw [pow_two]
    apply Lamps.ext <;> simp [hg, hx, hy, h]
  · intro b
    apply Lamps.ext <;> simp [hg, hx, hy, add_comm]

private abbrev F := FreeGroup (Fin 3)
private abbrev Input (P : Type) := Fin 3 → P → ℤ

/-- The product of the squares of the three free generators, in order. -/
@[expose] public def threeSquares : FreeGroup (Fin 3) :=
  FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2 * FreeGroup.of 2 ^ 2

/-- In a finite group `P` with ring coefficients `R`, map the three free generators to
the lamps with translations `g`, function coordinates `x` and `y`, and central coordinate zero. -/
@[expose] public def mark (g : Fin 3 → P) (x y : Fin 3 → P → R) :
    FreeGroup (Fin 3) →* Lamps P R :=
  FreeGroup.lift (fun i => ⟨g i, x i, y i, 0⟩)

private def lamp (g : Fin 3 → P) (x : Input P) (w : F) := (mark g x 0 w).x

/-- For three marked generators over a finite group and a ring, projection to the
translation coordinate recovers the original evaluation, by `FreeGroup.lift_unique`. -/
private lemma projection (g : Fin 3 → P) (x y : Fin 3 → P → R) (w : F) :
    (mark g x y w).g = FreeGroup.lift g w := by
  let pr : Lamps P R →* P := ⟨⟨Lamps.g, rfl⟩, fun _ _ => rfl⟩
  exact FreeGroup.lift_unique (pr.comp (mark g x y)) (fun i => by simp [pr, mark])

private lemma cocycle (g : Fin 3 → P) (x : Input P) (w v : F) :
    lamp g x (w * v) = lamp g x w + shift (FreeGroup.lift g w) (lamp g x v) := by
  simp [lamp, projection]

private lemma lamp_add (g : Fin 3 → P) (w : F) (x y : Input P) :
    lamp g (x + y) w = lamp g x w + lamp g y w := by
  induction w using FreeGroup.induction_on with
  | one => simp [lamp]
  | of i => simp [lamp, mark]
  | inv_of i _ =>
    have e (z : Input P) : lamp g z (FreeGroup.of i)⁻¹ = -shift (g i)⁻¹ (z i) := by
      simp [lamp, mark]
      rfl
    rw [e, e, e, Pi.add_apply, map_add, neg_add]
  | mul a b ha hb => rw [cocycle, ha, hb, map_add, cocycle, cocycle]; abel

private def lampMap (g : Fin 3 → P) (w : F) : Input P →ₗ[ℤ] (P → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => lamp g x w
      map_zero' := by simpa using (lamp_add g w 0 0).symm
      map_add' := lamp_add g w }

private lemma shift_power (g : Fin 3 → P) (w : F) (m : ℕ) (he : (FreeGroup.lift g w) ^ m = 1)
    (x : Input P) : shift (FreeGroup.lift g w) (lamp g x (w ^ m)) = lamp g x (w ^ m) := by
  have e := congrArg (lamp g x) ((pow_succ' w m).symm.trans (pow_succ w m))
  rw [cocycle, cocycle, map_pow, he, map_one, AddMonoid.End.one_apply,
    add_comm (lamp _ _ (w ^ m))] at e
  exact add_left_cancel e

private def reduce (m : ℕ) (x : Input P) : Fin 3 → P → ZMod m := fun i a => x i a

private lemma coordinates (g : Fin 3 → P) (m : ℕ) (x y : Input P) (w : F) :
    (mark g (reduce m x) (reduce m y) w).x = (fun i => (lamp g x w i : ZMod m)) ∧
    (mark g (reduce m x) (reduce m y) w).y = (fun i => (lamp g y w i : ZMod m)) := by
  induction w using FreeGroup.induction_on with
  | one => simp [lamp, funext_iff]
  | of i => simp [mark, lamp, reduce, funext_iff]
  | inv_of i _ =>
    simp only [lamp, mark, map_inv, FreeGroup.lift_apply_of]
    constructor <;> ext z <;>
      change -(_ : ZMod m) = ((-(_ : ℤ) : ℤ) : ZMod m) <;> rw [Int.cast_neg] <;> rfl
  | mul a b ha hb =>
    constructor <;> ext z <;> simp [projection, ha, hb, cocycle] <;> rfl

private lemma zero_second (g : Fin 3 → P) (x : Fin 3 → P → R) (w : F) :
    (mark g x 0 w).y = 0 ∧ (mark g x 0 w).t = 0 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp [mark]
  | inv_of i _ =>
    simp only [mark, map_inv, FreeGroup.lift_apply_of]
    change (-shift (g i)⁻¹ (0 : P → R) = 0) ∧ -(0 : R) + x i ⬝ᵥ (0 : P → R) = 0
    simp
  | mul a b ha hb => simp [ha, hb]

private def prodEquiv (P R : Type) : Lamps P R ≃ P × (P → R) × (P → R) × R where
  toFun a := (a.g, a.x, a.y, a.t)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Use the full universal property in a new target, with modulus depending on a coordinate.
private lemma automatic (g : Fin 3 → P) (hp : Odd (Nat.card P)) (s : Set F) (w : F)
    (hg : ∀ v ∈ s, FreeGroup.lift g v = 1) (x : Input P) (hx : ∀ v ∈ s, lamp g x v = 0)
    (hb : ∀ (Q : Type) [Group Q] [Finite Q], Odd (Nat.card Q) → ∀ φ : F →* Q,
      (∀ v ∈ s, φ v = 1) → φ w = 1) : lamp g x w = 0 := by
  classical
  funext a
  let k := 2 * (lamp g x w a).natAbs + 1
  have hk : Odd k := ⟨_, rfl⟩
  let : NeZero k := ⟨by unfold k; omega⟩
  let : Fintype (Lamps P (ZMod k)) := Fintype.ofEquiv _ (prodEquiv P (ZMod k)).symm
  have hw : Odd (Nat.card (Lamps P (ZMod k))) := by
    rw [Nat.card_congr (prodEquiv P (ZMod k))]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [Nat.card_eq_fintype_card] at hp
    exact hp.mul (hk.pow.mul (hk.pow.mul hk))
  have first (v : F) : (mark g (reduce k x) 0 v).x = fun i => (lamp g x v i : ZMod k) := by
    have h := (coordinates g k x 0 v).1
    rw [show reduce k (0 : Input P) = 0 by ext; simp [reduce]] at h
    exact h
  have he := hb _ hw (mark g (reduce k x) 0) (by
    intro v hv
    apply Lamps.ext
    · rw [projection, hg _ hv]; rfl
    · rw [first, hx v hv]; ext; simp
    · exact (zero_second g _ v).1
    · exact (zero_second g _ v).2)
  have hz : (lamp g x w a : ZMod k) = 0 := by
    have e := first w
    rw [he] at e
    exact congrFun e.symm a
  have hdiv := (CharP.intCast_eq_zero_iff (ZMod k) k (lamp g x w a)).mp hz
  by_contra hn
  have hl : k ≤ (lamp g x w a).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
  unfold k at hl
  omega

-- Inverses of representatives are needed since the function is invariant under left translation.
omit [Fintype P] in
private lemma vanish (a : P) (f : P → ℤ) (hf : shift a f = f)
    (h : ∀ q : P ⧸ Subgroup.zpowers a, f q.out⁻¹ = 0) : f = 0 := by
  let H : Subgroup P :=
    { carrier := {g | ∀ y, f (g * y) = f y}
      one_mem' := by intro y; simp
      mul_mem' := by
        intro g h hg hh y
        rw [mul_assoc, hg (h * y), hh y]
      inv_mem' := by
        intro g hg y
        simpa using (hg (g⁻¹ * y)).symm }
  have hh : Subgroup.zpowers a ≤ H := by
    apply Subgroup.zpowers_le.mpr
    intro y
    have ha : f (a⁻¹ * (a * y)) = f (a * y) := congrFun hf (a * y)
    simpa using ha.symm
  funext y
  let q := (↑(y⁻¹) : P ⧸ Subgroup.zpowers a)
  have he : (↑q.out : P ⧸ Subgroup.zpowers a) = ↑(y⁻¹) := Quotient.out_eq q
  have hg : q.out⁻¹ * y⁻¹ ∈ H := hh (QuotientGroup.eq.mp he)
  have hz : f ((q.out⁻¹ * y⁻¹) * y) = f y := hg y
  simpa [mul_assoc, h q] using hz.symm

private lemma cost (N : ℕ) (c : ℕ → ℕ) (h : ∀ i, c i * 2 ^ (i + 3) ≤ N) (n : ℕ) :
    4 * (∑ i ∈ Finset.range n, c i) * 2 ^ n + N ≤ N * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    rw [pow_add] at hn
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Suppose a homomorphism from the free group on three generators to a finite odd-order
group `P` kills the product of three squares and the first `n` prescribed powers. For each
`i < n`, assume the image of word `i` has order at least `2 ^ (i + 3)` or its power is forced
by the product of squares and the preceding powers in all finite odd-order targets.
There is a system of integer linear equations on triples of functions on `P`, with twice
the number of equations strictly less than `3 * |P|`. Marking the generators with any two
solutions reduced modulo two sends the product of squares and all these powers to central
elements of square one. -/
public theorem exists_constraints (g : Fin 3 → P) (w : ℕ → FreeGroup (Fin 3)) (m : ℕ → ℕ) (n : ℕ)
    (hp : Odd (Nat.card P)) (hr : FreeGroup.lift g threeSquares = 1)
    (hk : ∀ i < n, FreeGroup.lift g (w i ^ m i) = 1)
    (hs : ∀ i < n, 2 ^ (i + 3) ≤ orderOf (FreeGroup.lift g (w i)) ∨ Forced threeSquares w m i) :
    ∃ (J : Type) (_ : Fintype J) (d : (Fin 3 → P → ℤ) →ₗ[ℤ] (J → ℤ)),
      2 * Fintype.card J < 3 * Fintype.card P ∧
      ∀ x y, d x = 0 → d y = 0 →
        ∀ v ∈ insert threeSquares ((fun i => w i ^ m i) '' Set.Iio n),
          let a := mark g (fun i p => (x i p : ZMod 2)) (fun i p => (y i p : ZMod 2)) v
          a ^ 2 = 1 ∧ ∀ b, a * b = b * a := by
  classical
  let A (i : ℕ) := FreeGroup.lift g (w i)
  let big (i : ℕ) := 2 ^ (i + 3) ≤ orderOf (A i)
  let T (i : ℕ) := {q : P ⧸ Subgroup.zpowers (A i) // big i}
  let : ∀ i, Fintype (T i) := fun _ => Fintype.ofFinite _
  let c (i : ℕ) := Fintype.card (T i)
  have hc (i : ℕ) : c i * 2 ^ (i + 3) ≤ Fintype.card P := by
    by_cases h : big i
    · have hl : c i ≤ Nat.card (P ⧸ Subgroup.zpowers (A i)) := by
        unfold c
        rw [← Nat.card_eq_fintype_card (α := T i)]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      refine (Nat.mul_le_mul hl h).trans ?_
      rw [← Subgroup.index_eq_card, ← Nat.card_zpowers, Subgroup.index_mul_card,
        Nat.card_eq_fintype_card]
    · have : IsEmpty (T i) := ⟨fun q => h q.property⟩
      simp [c]
  let J := P ⊕ (Σ i : Fin n, T i.val)
  let : Fintype J := inferInstanceAs (Fintype (P ⊕ (Σ i : Fin n, T i.val)))
  have ht : 2 * Fintype.card J < 3 * Fintype.card P := by
    have hb := cost (Fintype.card P) c hc n
    have hpos : 0 < Fintype.card P := Fintype.card_pos
    have hh : 4 * (∑ i ∈ Finset.range n, c i) < Fintype.card P := by
      by_contra! h
      have h' := Nat.mul_le_mul_right (2 ^ n) h
      omega
    change 2 * Fintype.card (P ⊕ (Σ i : Fin n, T i.val)) < _
    rw [Fintype.card_sum, Fintype.card_sigma]
    rw [← Fin.sum_univ_eq_sum_range] at hh
    unfold c at hh
    omega
  let d : Input P →ₗ[ℤ] (J → ℤ) := LinearMap.pi fun t => match t with
    | .inl a => (LinearMap.proj a).comp (lampMap g threeSquares)
    | .inr ⟨i, y⟩ => (LinearMap.proj y.val.out⁻¹).comp (lampMap g (w i ^ m i))
  let S (k : ℕ) := insert threeSquares ((fun i => w i ^ m i) '' Set.Iio k)
  have hg (k : ℕ) (hkn : k ≤ n) : ∀ v ∈ S k, FreeGroup.lift g v = 1 := by
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact hr
    · exact hk j (lt_of_lt_of_le hj hkn)
  have kill (x : Input P) (hx : d x = 0) : ∀ v ∈ S n, lamp g x v = 0 := by
    have hrel : lamp g x threeSquares = 0 := funext fun a => congrFun hx (.inl a)
    have hpow (i : ℕ) (hi : i < n) : lamp g x (w i ^ m i) = 0 := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        rcases hs i hi with h | h
        · apply vanish (A i)
          · exact shift_power g (w i) (m i) (by rw [← map_pow]; exact hk i hi) x
          · exact fun q => congrFun hx (.inr ⟨⟨i, hi⟩, ⟨q, h⟩⟩)
        · apply automatic g hp (S i) _ (hg i hi.le) x
          · rintro _ (rfl | ⟨j, hj, rfl⟩)
            · exact hrel
            · exact ih j hj (lt_trans hj hi)
          · intro Q _ _ ho φ hφ
            exact h Q ho φ (hφ _ (Or.inl rfl)) (fun j hj => hφ _ (Or.inr ⟨j, hj, rfl⟩))
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact hrel
    · exact hpow i hi
  refine ⟨J, inferInstance, d, ht, ?_⟩
  intro x y hx hy v hv
  have e := coordinates g 2 x y v
  apply central_bit (mark g (reduce 2 x) (reduce 2 y) v)
  · rw [projection]; exact hg n le_rfl v hv
  · rw [e.1, kill x hx v hv]; ext; simp
  · rw [e.2, kill y hy v hv]; ext; simp

end MathlibExt.GroupTheory.OddInvolution
