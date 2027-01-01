/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.QuarticTagDetector
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A conjugate commutator and a binary sum over pairs

Extend a group acting by left translation on binary functions and
two-variable arrays. The commutator of a kernel element with its
conjugate is an array determined by the function and the projection
of the conjugator. For commuting elements of square one in a finite group,
with the first nonidentity, the sum over pairs is zero if they differ.
It equals the sum of the function when they agree.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open scoped commutatorElement

/-- Binary arrays indexed by pairs. -/
abbrev Array₂ (H : Type) := H → H → K

/-- The two coordinates of a class-at-most-two group with prescribed
cross term in its multiplication. -/
@[ext] structure Layer (H : Type) where
  /-- The function coordinate. -/
  m : H → K
  /-- The array coordinate. -/
  t : Array₂ H

namespace Layer

variable {H : Type}

instance : One (Layer H) := ⟨⟨0, 0⟩⟩
instance : Mul (Layer H) := ⟨fun a b =>
  ⟨a.m + b.m, fun i j => a.t i j + b.t i j + a.m i * b.m j⟩⟩
instance : Inv (Layer H) := ⟨fun a => ⟨-a.m, fun i j => -a.t i j + a.m i * a.m j⟩⟩

private theorem one_def : (1 : Layer H) = ⟨0, 0⟩ := rfl
private theorem mul_def (a b : Layer H) :
    a * b = ⟨a.m + b.m, fun i j => a.t i j + b.t i j + a.m i * b.m j⟩ := rfl
private theorem inv_def (a : Layer H) :
    a⁻¹ = ⟨-a.m, fun i j => -a.t i j + a.m i * a.m j⟩ := rfl

instance : Group (Layer H) where
  mul_assoc a b c := by ext <;> simp [mul_def, add_assoc]; ring
  one_mul a := by ext <;> simp [mul_def, one_def]
  mul_one a := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel a := by
    ext <;> simp only [mul_def, inv_def, one_def, Pi.add_apply, Pi.zero_apply, Pi.neg_apply] <;>
      ring

private theorem bracket (a b : Layer H) :
    ⁅a, b⁆ = ⟨0, fun i j => a.m i * b.m j - b.m i * a.m j⟩ := by
  rw [commutatorElement_def]
  ext <;> simp only [mul_def, inv_def, Pi.add_apply, Pi.zero_apply, Pi.neg_apply] <;> ring

variable [Group H]

/-- Translating the indices by one element gives a group automorphism. -/
def transport (s : H) : MulAut (Layer H) where
  toFun a := ⟨fun i => a.m (s⁻¹ * i), fun i j => a.t (s⁻¹ * i) (s⁻¹ * j)⟩
  invFun a := ⟨fun i => a.m (s * i), fun i j => a.t (s * i) (s * j)⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := rfl

/-- The group translates both coordinates on the left. -/
def action : H →* MulAut (Layer H) where
  toFun := transport
  map_one' := by ext <;> simp [transport]
  map_mul' a b := by ext <;> simp [transport, mul_assoc]

end Layer

open SemidirectProduct

/-- The extension by the translation action. -/
abbrev Extension (H : Type) [Group H] := Layer H ⋊[Layer.action] H

namespace Extension

variable {H : Type} [Group H]

/-- Embed arrays with zero function coordinate and identity projection. -/
def embed (t : Array₂ H) : Extension H := inl ⟨0, t⟩

/-- The array embedding is injective, by `SemidirectProduct.inl_injective`. -/
theorem embed_injective : Function.Injective (embed (H := H)) :=
  fun _ _ h => congrArg Layer.t (inl_injective h)

/-- The zero array maps to one. -/
theorem embed_zero : embed (0 : Array₂ H) = 1 := map_one inl

/-- Adding arrays corresponds to multiplication in the extension. -/
theorem embed_add (t u : Array₂ H) : embed (t + u) = embed t * embed u := by
  rw [embed, embed, embed, ← map_mul]
  apply congrArg inl
  ext <;> simp [Layer.mul_def]

/-- The commutator array for function `m` and translation `s`. -/
def cross (m : H → K) (s : H) : Array₂ H :=
  fun i j => m i * m (s⁻¹ * j) + m (s⁻¹ * i) * m j

/-- For a kernel element and any conjugator, the commutator with the
conjugate depends only on the function and the projection of the
conjugator, by `SemidirectProduct.inl_aut`. -/
theorem conjugate (x : Layer H) (g : Extension H) :
    ⁅(inl x : Extension H), g * inl x * g⁻¹⁆ = embed (cross x.m g.right) := by
  obtain ⟨y, z⟩ := g
  change ⁅inl x, (⟨y, z⟩ : Extension H) * inl x * _⁆ = embed (cross x.m z)
  rw [mk_eq_inl_mul_inr, mul_inv_rev, mul_assoc (inl y), mul_assoc (inl y),
    ← mul_assoc _ (inr z)⁻¹, ← map_inv inr, ← inl_aut, ← mul_assoc, ← map_mul,
    ← map_inv, ← map_mul, ← map_commutatorElement, Layer.bracket]
  apply congrArg inl
  have e : (y * Layer.action z x * y⁻¹).m = fun i => x.m (z⁻¹ * i) := by
    change y.m + (fun i => x.m (z⁻¹ * i)) + -y.m = _
    abel
  simp only [e, CharTwo.sub_eq_add]
  rfl

end Extension

variable {G : Type} [Group G] [Fintype G] [LinearOrder G]

private theorem sum_pairs (s : G) (h : s * s = 1) (hs : s ≠ 1) (f : G → K) :
    (∑ x : G, if x < x * s then f x + f (x * s) else 0) = ∑ x : G, f x := by
  let a := fun x => if x < x * s then f x else 0
  let b := fun x => if x * s < x then f x else 0
  have hswap : (∑ x, b (x * s)) = ∑ x, b x := Equiv.sum_comp (Equiv.mulRight s) b
  have split (x : G) : (if x < x * s then f x + f (x * s) else 0) = a x + b (x * s) := by
    simp [a, b, mul_assoc, h, ite_add_zero]
  simp_rw [split]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : x * s ≠ x := fun e => hs (mul_left_cancel (e.trans (mul_one x).symm))
  rcases hx.lt_or_gt with lt | gt
  · simp [a, b, lt, lt.not_gt]
  · simp [a, b, gt, gt.not_gt]

/-- In a finite group with any linear order, let `s` be a nonidentity
involution and `t` a commuting element with square one. The sum of
the indicated binary products over one representative of each `s`-pair
vanishes unless the elements coincide, when it sums the function. -/
theorem pair_detect (s t : G) (h : s * s = 1) (hs : s ≠ 1) (k : t * t = 1)
    (hc : Commute s t) (m : G → K) :
    (∑ x : G, if x < x * s then m x * m (x * s * t) + m (x * t) * m (x * s) else 0) =
      if s = t then ∑ x, m x else 0 := by
  let f : G → K := fun x => m x * m (x * s * t)
  have step (x : G) : m (x * t) * m (x * s) = f (x * s) := by
    simp [f, mul_assoc, ← mul_assoc s s t, h, mul_comm (m (x * t))]
  simp_rw [step]
  change (∑ x, if x < x * s then f x + f (x * s) else 0) = _
  rw [sum_pairs s h hs f]
  split_ifs with he
  · subst t
    have sq : ∀ v : K, v * v = v := by decide
    simp [f, mul_assoc, h, sq]
  · have ht : s * t * s * t = 1 := by rw [mul_assoc s t s, ← hc.eq, ← mul_assoc s, h, one_mul, k]
    have hne : s * t ≠ 1 := fun eq => he (by simpa [mul_assoc, k] using congrArg (· * t) eq)
    rw [← sum_pairs (s * t) (by rwa [← mul_assoc]) hne f]
    apply Finset.sum_eq_zero
    intro x _
    have e : f (x * (s * t)) = f x := by
      simp only [f, ← mul_assoc]
      rw [mul_assoc x, mul_assoc x, mul_assoc x, ht, mul_one, mul_comm]
    rw [e, CharTwo.add_self_eq_zero, ite_self]

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
