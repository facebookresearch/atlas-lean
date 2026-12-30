/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Action
import Mathlib.Tactic.Abel

/-!
# A group realizing mixed differences

We extend the vector action by a function on the affine and dihedral product.
Its multiplication records the ordered pairing in each translated coordinate.
Commuting a squared commutator with a conjugate symmetrizes that pairing.
-/

noncomputable section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

attribute [local instance] commutatorElement

/-- The extension associated with `l`, with a finite vector, an unrestricted
binary function and a base group element. -/
@[ext] public structure G (l : Lamp) where
  vec : Vec
  out : Q → F
  base : Q

variable {l : Lamp}

/-- The ordered pairing viewed from coordinate `k`. -/
@[expose] public def twist (l : Lamp) (v w : Vec) (k : Q) : F :=
  form l (move k⁻¹ v) (move k⁻¹ w)

private theorem twist_move (l : Lamp) (x : Q) (v w : Vec) (k : Q) :
    twist l (move x v) (move x w) k = twist l v w (x⁻¹ * k) := by
  simp only [twist, mul_inv_rev, inv_inv, move_mul]

private theorem twist_left (l : Lamp) (v w z : Vec) (k : Q) :
    twist l (v + w) z k = twist l v z k + twist l w z k := by
  simp [twist]

private theorem twist_right (l : Lamp) (v w z : Vec) (k : Q) :
    twist l z (v + w) k = twist l z v k + twist l z w k := by
  simp [twist]

/-- Multiply by transporting the second vector and adding the ordered pairing. -/
public instance instMulG : Mul (G l) where
  mul x y := ⟨x.vec + move x.base y.vec,
    fun k => x.out k + y.out (x.base⁻¹ * k) + twist l x.vec (move x.base y.vec) k,
    x.base * y.base⟩

/-- Zero in the two additive coordinates over the base identity. -/
public instance instOneG : One (G l) := ⟨⟨0, 0, 1⟩⟩

/-- Inversion transports the vector back and corrects the function by its self-pairing. -/
public instance instInvG : Inv (G l) where
  inv x :=
    let v := move x.base⁻¹ x.vec
    ⟨v, fun k => x.out (x.base * k) + twist l v v k, x.base⁻¹⟩

/-- The product vector is the first vector plus the transported second one. -/
public theorem vec_mul (x y : G l) : (x*y).vec = x.vec + move x.base y.vec := rfl

private theorem out_mul (x y : G l) (k : Q) :
    (x*y).out k = x.out k + y.out (x.base⁻¹ * k) + twist l x.vec (move x.base y.vec) k := rfl

private theorem base_mul (x y : G l) : (x*y).base = x.base * y.base := rfl

private theorem base_one : (1 : G l).base = 1 := rfl

private theorem vec_one : (1 : G l).vec = 0 := rfl

private theorem out_one (k : Q) : (1 : G l).out k = 0 := rfl

/-- The bilinear pairing gives an associative extension of the affine and dihedral product. -/
public instance instGroupG : Group (G l) where
  mul_assoc x y z := by
    apply G.ext
    · simp only [vec_mul, base_mul, move_mul, map_add, add_assoc]
    · funext k
      simp only [out_mul, vec_mul, base_mul, move_mul, mul_inv_rev, mul_assoc, map_add,
        twist_left, twist_right, twist_move]
      abel
    · simp only [base_mul, mul_assoc]
  one_mul x := by
    apply G.ext
    · simp [vec_mul, vec_one, base_one, move_one]
    · funext k
      simp [out_mul, vec_one, out_one, base_one, twist]
    · simp [base_mul, base_one]
  mul_one x := by
    apply G.ext
    · simp [vec_mul, vec_one]
    · funext k
      simp [out_mul, vec_one, out_one, twist]
    · simp [base_mul, base_one]
  inv_mul_cancel x := by
    apply G.ext
    · rw [vec_mul, vec_one]
      change move x.base⁻¹ x.vec + move x.base⁻¹ x.vec = 0
      ext i
      simp [CharTwo.add_self_eq_zero]
    · funext k
      rw [out_mul, out_one]
      let v := move x.base⁻¹ x.vec
      change x.out (x.base * k) + twist l v v k + x.out ((x.base⁻¹)⁻¹ * k) +
        twist l v v k = 0
      rw [inv_inv, add_assoc, CharTwo.add_self_eq_zero]
    · exact inv_mul_cancel x.base

/-- Projection onto the affine and dihedral product. -/
@[expose] public def proj (l : Lamp) : G l →* Q where
  toFun := G.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The squared commutator seed always projects to the identity. -/
public theorem seed_proj (x y : G l) : (⁅x,y⁆ ^ 2).base = 1 := by
  change proj l (⁅x,y⁆ ^ 2) = 1
  rw [map_pow, map_commutatorElement, comm_square]

/-- Embed a binary function with trivial vector and base. -/
@[expose] public def emit (l : Lamp) (z : Q → F) : G l := ⟨0, z, 1⟩

/-- The zero function gives the identity. -/
public theorem emit_zero (l : Lamp) : emit l 0 = 1 := rfl

private theorem emit_mul (l : Lamp) (z w : Q → F) : emit l z * emit l w = emit l (z+w) := by
  apply G.ext
  · simp [vec_mul, emit]
  · funext k
    simp [out_mul, emit, twist]
  · simp [base_mul, emit]

private theorem kernel_comm (x y : G l) (hx : x.base = 1) (hy : y.base = 1) :
    ⁅x,y⁆ = emit l (fun k => twist l x.vec y.vec k + twist l y.vec x.vec k) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply G.ext
  · simp [vec_mul, base_mul, emit, hx, hy, move_one, add_comm]
  · funext k
    simp only [out_mul, vec_mul, base_mul, emit, hx, hy, one_mul, inv_one, move_one, zero_add]
    have hz : twist l 0 y.vec k = 0 := by simp [twist]
    rw [hz, add_zero]
    generalize twist l x.vec y.vec k = a
    generalize twist l y.vec x.vec k = b
    calc
      _ = x.out k + y.out k + a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by abel
  · simp [base_mul, emit, hx, hy]

private theorem conjugate (h x : G l) (hx : x.base = 1) :
    (h*x*h⁻¹).base = 1 ∧ (h*x*h⁻¹).vec = move h.base x.vec := by
  have hb : (h*x*h⁻¹).base = 1 := by
    change proj l (h*x*h⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show proj l x = 1 from hx, mul_one, mul_inv_cancel]
  refine ⟨hb, ?_⟩
  have e := congrArg G.vec (show h*x*h⁻¹*h = h*x by simp)
  rw [vec_mul, hb, move_one, vec_mul h x, add_comm h.vec] at e
  exact add_right_cancel e

variable {H : Type} [Group H]

/-- Commute the squared commutator seed with its conjugate by a nested commutator. -/
@[expose] public def pulse (x y v w s t : H) : H :=
  let u := ⁅x,y⁆ ^ 2
  let h := ⁅s,⁅t,⁅v,w⁆⁆⁆
  ⁅u,h*u*h⁻¹⁆

/-- Multiply the four pulses obtained by cubing either, both or neither of `s,t`. -/
@[expose] public def mixed (x y v w s t : H) : H :=
  pulse x y v w s t * pulse x y v w s (t^3) *
    pulse x y v w (s^3) t * pulse x y v w (s^3) (t^3)

private theorem pulse_eval (x y v w s t : G l) :
    pulse x y v w s t = emit l (fun k => parity k (⁅x,y⁆ ^ 2).vec *
      l.val (bin s.base.deg * (bin t.base.deg * ⁅v.base,w.base⁆.pos))) := by
  let h := ⁅s,⁅t,⁅v,w⁆⁆⁆
  have hh : h.base = trans (bin s.base.deg * (bin t.base.deg * ⁅v.base,w.base⁆.pos)) := by
    change proj l ⁅s,⁅t,⁅v,w⁆⁆⁆ = _
    simp only [map_commutatorElement, nested]
    rfl
  obtain ⟨hc, hv⟩ := conjugate h _ (seed_proj x y)
  rw [hh] at hv
  unfold pulse
  rw [kernel_comm _ _ (seed_proj x y) hc, hv]
  exact congrArg (emit l) (funext fun k => translated_parity l k _ _)

private theorem power_base (x : G l) (n : ℕ) : (x^n).base = x.base^n := map_pow (proj l) x n

/-- For every shift-invariant lamp and arbitrary six elements in its extension, the
mixed word emits the four-term difference multiplied by the seed parity at each coordinate. -/
public theorem mixed_eval (x y v w s t : G l) :
    mixed x y v w s t = emit l (fun k => parity k (⁅x,y⁆ ^ 2).vec *
      delta l s.base.deg t.base.deg ⁅v.base,w.base⁆.pos) := by
  simp only [mixed, pulse_eval, emit_mul, power_base s, power_base t, deg_pow, Nat.cast_ofNat]
  apply congrArg (emit l)
  funext k
  simp only [Pi.add_apply, delta, mul_add]

/-- For every lamp, two elements have a squared commutator with odd parity at the
identity square label. -/
public theorem seed_parity (l : Lamp) : ∃ x y : G l, parity 1 (⁅x,y⁆ ^ 2).vec = 1 := by
  let x : G l := ⟨Finsupp.single (0, 1) 1, 0, ⟨0, 0, DihedralGroup.sr 0⟩⟩
  let y : G l := ⟨0, 0, ⟨0, 0, DihedralGroup.r 1⟩⟩
  have vi (a : G l) : (a⁻¹).vec = move a.base⁻¹ a.vec := rfl
  have bi (a : G l) : (a⁻¹).base = a.base⁻¹ := rfl
  refine ⟨x, y, ?_⟩
  simp only [sq, commutatorElement_def, vec_mul, base_mul, vi, bi, x, y, map_zero, add_zero,
    map_add, move_single, parity, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  decide +kernel

/-- The state word uses the first shift scaled by five and the second tagged by `q,N`. -/
@[expose] public def config (N q : ℕ) (x y v w s t : H) : H :=
  mixed x y v w (s^5) (s^(1+30*q) * t^(30*N))

private theorem config_eval (N q : ℕ) (x y v w s t : G l) :
    config N q x y v w s t = emit l (fun k => parity k (⁅x,y⁆ ^ 2).vec *
      delta l (5*s.base.deg) (tag N q s.base.deg t.base.deg) ⁅v.base,w.base⁆.pos) := by
  simp [config, mixed_eval, base_mul, power_base, deg_pow, deg_mul, tag]

/-- For any `N` and bit table `b` with `∀ q z, b q z ≠ 0 → 0 < z`, there is a lamp `l`
such that each assignment in `G l` admits an integer `z` and a common response function
sending zero to the group identity. For all `q < N` and natural `p, r`, using `t^p * s^r`
as the last argument of `config` gives the response to `b q (p*z+r)`. A single assignment of
`x, y, v, w, s` with `s^k` in place of `t` recovers `b q k` at coordinate `1` for every
`q < N` and natural `k`. -/
public theorem realize (N : ℕ) (b : ℕ → ℤ → F) (hb : ∀ q z, b q z ≠ 0 → 0 < z) :
    ∃ l : Lamp, (∀ x y v w s t : G l, ∃ (z : ℤ) (response : F → G l),
      response 0 = 1 ∧ ∀ q, q < N → ∀ p r : ℕ,
        config N q x y v w s (t^p * s^r) = response (b q (p*z+r))) ∧
      ∃ x y v w s : G l, ∀ q, q < N → ∀ k : ℕ,
        (config N q x y v w s (s^k)).out 1 = b q k := by
  classical
  obtain ⟨l, hl⟩ := guard N b hb
  refine ⟨l, ?_, ?_⟩
  · intro x y v w s t
    let ok := ⁅v.base,w.base⁆.pos ≠ 0 ∧ s.base.deg.natAbs = 1
    refine ⟨s.base.deg * t.base.deg, fun a =>
      emit l (fun k => parity k (⁅x,y⁆ ^ 2).vec * (if ok then a else 0)), ?_, ?_⟩
    · simp; rfl
    · intro q hq p r
      rw [config_eval]
      apply congrArg (emit l)
      funext k
      rw [hl q hq, base_mul, deg_mul, power_base, power_base, deg_pow, deg_pow]
      by_cases h : ok
      · have hd : s.base.deg = 1 ∨ s.base.deg = -1 := by have := h.2; omega
        rcases hd with hd | hd <;> simp [ok, hd, h.1, add_comm]
      · rw [ite_eq_right h, ite_eq_right h]
  · obtain ⟨x, y, hxy⟩ := seed_parity l
    let s : G l := ⟨0, 0, ⟨0, 1, 1⟩⟩
    let w : G l := ⟨0, 0, trans 1⟩
    have hd : s.base.deg = 1 := rfl
    have ha : ⁅s.base,w.base⁆.pos ≠ 0 := by
      change ⁅s.base,trans 1⁆.pos ≠ 0
      rw [comm_trans, hd, mul_one]
      exact bin_ne (by decide : (1 : ℤ) ≠ 0)
    refine ⟨x, y, s, w, s, fun q hq k => ?_⟩
    rw [config_eval, power_base, deg_pow]
    simp only [emit, hxy, hl q hq]
    simp [hd, ha]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
