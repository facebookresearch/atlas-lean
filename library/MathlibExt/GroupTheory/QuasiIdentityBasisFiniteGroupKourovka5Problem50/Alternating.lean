/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel

/-!
# Ternary groups from alternating maps

Alternating bilinear maps give a convenient coordinate system for class-two groups of exponent
three. In these coordinates group homomorphisms preserve vector addition because addition is a
group word.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

open scoped commutatorElement

/-- **Alternating bilinear data.** A bilinear map $b:V\times V\to W$ over the field of three
elements is alternating when $b(v,v)=0$ for every $v$. -/
structure Twist (V W : Type) [AddCommGroup V] [Module (ZMod 3) V] [AddCommGroup W]
    [Module (ZMod 3) W] where
  /-- **Bilinear map.** The map $b:V\times V\to W$ that supplies the twist. -/
  op : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W
  /-- **Vanishing diagonal.** For every $x\in V$, the value $b(x,x)$ is zero. -/
  alt (x : V) : op x x = 0

namespace Twist

variable {V W V' W' : Type} [AddCommGroup V] [Module (ZMod 3) V]
  [AddCommGroup W] [Module (ZMod 3) W] [AddCommGroup V'] [Module (ZMod 3) V']
  [AddCommGroup W'] [Module (ZMod 3) W']

/-- **Twisted group.** Points are pairs $(v,z)$, with product
$(v+v',z+z'+b(v,v'))$. -/
structure Space (B : Twist V W) where
  /-- **Vector coordinate.** The component $v\in V$ of the pair $(v,z)$. -/
  top : V
  /-- **Central coordinate.** The component $z\in W$ of the pair $(v,z)$. -/
  bot : W

variable (B : Twist V W) (C : Twist V' W')

/-- **Skew symmetry.** $b(v,u)=-b(u,v)$ for an alternating bilinear map. -/
theorem skew (x y : V) : B.op y x = -B.op x y := by
  have h := B.alt (x + y)
  apply eq_neg_of_add_eq_zero_left
  simpa [map_add, B.alt, add_comm] using h

instance spaceGroup : Group B.Space where
  one := ⟨0, 0⟩
  mul a b := ⟨a.top + b.top, a.bot + b.bot + B.op a.top b.top⟩
  inv a := ⟨-a.top, -a.bot⟩
  mul_assoc a b c := by
    change Space.mk (B := B) ((a.top + b.top) + c.top)
      (a.bot + b.bot + B.op a.top b.top + c.bot + B.op (a.top + b.top) c.top) =
      Space.mk (a.top + (b.top + c.top))
        (a.bot + (b.bot + c.bot + B.op b.top c.top) + B.op a.top (b.top + c.top))
    simp [add_assoc, add_comm, add_left_comm]
  one_mul a := by change Space.mk (0 + a.top) (0 + a.bot + B.op 0 a.top) = a; simp
  mul_one a := by change Space.mk (a.top + 0) (a.bot + 0 + B.op a.top 0) = a; simp
  inv_mul_cancel a := by
    change Space.mk (-a.top + a.top) (-a.bot + a.bot + B.op (-a.top) a.top) = Space.mk 0 0
    simp [B.alt]

/-- **Finite coordinate group.** Finite vector and central spaces give a finite group. -/
instance spaceFinite [Finite V] [Finite W] : Finite B.Space :=
  Finite.of_injective (fun a : B.Space => (a.top, a.bot)) (by rintro ⟨x, z⟩ ⟨y, w⟩ h; simpa using h)

private theorem triple_zero (z : W) : z + z + z = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  have ht : (3 : ℕ) • z = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), Nat.cast_ofNat, h, zero_smul]
  simpa only [succ_nsmul, zero_nsmul, zero_add] using ht

/-- **Commutator in coordinates.** Its central coordinate is the negative of $b(x,y)$ since
$2=-1$ in the field of three elements. -/
theorem space_comm (a b : B.Space) : ⁅a,b⁆ = ⟨0, -B.op a.top b.top⟩ := by
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  change Space.mk (B := B) _ _ = Space.mk _ _
  congr 1
  · change a.top + b.top = 0 + (b.top + a.top)
    abel
  · change a.bot + b.bot + B.op a.top b.top =
      -B.op a.top b.top + (b.bot + a.bot + B.op b.top a.top) + B.op 0 _
    rw [B.skew a.top b.top, map_zero, LinearMap.zero_apply, add_zero]
    have h := triple_zero (B.op a.top b.top)
    abel_nf at h ⊢
    grind

/-- **Compatible pairs give homomorphisms.** Linear maps on the two coordinates give a group
homomorphism when they preserve the alternating maps. -/
def map (A : V →ₗ[ZMod 3] V') (L : W →ₗ[ZMod 3] W')
    (h : ∀ v w, L (B.op v w) = C.op (A v) (A w)) : B.Space →* C.Space where
  toFun a := ⟨A a.top, L a.bot⟩
  map_one' := by change Space.mk (A 0) (L 0) = Space.mk 0 0; simp
  map_mul' a b := by
    change Space.mk (A (_ + _)) (L (_ + _ + _)) = Space.mk _ _
    simp [map_add, h]

/-- **Underlying coordinates.** Forgetting the twisted product identifies the carrier with
$V\times W$. -/
def coords (B : Twist V W) : B.Space ≃ V × W :=
  ⟨fun a => (a.top, a.bot), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

private lemma plus_word (a b : B.Space) : (coords B).symm (coords B a + coords B b) =
    a * b * ⁅a, b⁆ := by
  rw [space_comm]
  change Space.mk (a.top + b.top) (a.bot + b.bot) =
    Space.mk (a.top + b.top + 0)
      (a.bot + b.bot + B.op a.top b.top + -B.op a.top b.top + B.op (a.top + b.top) 0)
  simp

/-- **Linearity of group homomorphisms.** Passing to vector coordinates turns a homomorphism
between twisted groups into a linear map of the underlying product spaces. -/
def linearize (f : B.Space →* C.Space) : V × W →ₗ[ZMod 3] V' × W' :=
  AddMonoidHom.toZModLinearMap 3
    { toFun := fun p => coords C (f ((coords B).symm p))
      map_zero' := by change coords C (f 1) = 0; rw [map_one]; rfl
      map_add' := by
        rintro ⟨x, z⟩ ⟨y, w⟩
        let a : B.Space := ⟨x, z⟩
        let b : B.Space := ⟨y, w⟩
        change coords C (f ((coords B).symm (coords B a + coords B b))) = _
        rw [plus_word, f.map_mul, f.map_mul, map_commutatorElement, ← plus_word]
        rfl }

/-- **Preservation of the alternating term.** The linear map underlying a group homomorphism
sends the alternating term of the source to that of the images of its arguments. -/
theorem linearize_op (f : B.Space →* C.Space) (v w : V) :
    linearize B C f (0, B.op v w) =
      (0, C.op (linearize B C f (v, 0)).1 (linearize B C f (w, 0)).1) := by
  let a : B.Space := ⟨v, 0⟩
  let b : B.Space := ⟨w, 0⟩
  have h := congrArg (coords C) (map_commutatorElement f a b)
  rw [space_comm, space_comm] at h
  have hneg : linearize B C f (-(0, B.op v w)) =
      -(0, C.op (linearize B C f (v, 0)).1 (linearize B C f (w, 0)).1) := by
    change (coords C (f ((coords B).symm (-(0, B.op v w))))) = _
    rw [Prod.neg_mk, neg_zero, Prod.neg_mk, neg_zero]
    exact h
  rwa [map_neg, neg_inj] at hneg

end Twist

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
