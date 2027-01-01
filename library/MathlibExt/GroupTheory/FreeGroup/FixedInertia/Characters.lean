/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FixedLoops
public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# From prime-field characters to real crossed maps

On a free group, a character into a prime field lifts to the integers. If the
characters realize all assignments on a finite family, their lifts include an
evaluation matrix which reduces to the identity, hence is invertible over the reals.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {G I J K : Type} [Group G] {p : ℕ} [Fact p.Prime]

private theorem lift_character (a : FreeGroupBasis J G) (f : G → ZMod p)
    (hf : ∀ x y, f (x * y) = f x + f y) :
    ∃ c : G → ℤ, (∀ x y, c (x * y) = c x + c y) ∧ ∀ x, (c x : ZMod p) = f x := by
  let u := a.lift (fun j => Multiplicative.ofAdd ((f (a j)).val : ℤ))
  let c (x : G) := (u x).toAdd
  have hc (x y : G) : c (x * y) = c x + c y := by simp [c]
  let g : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (c x : ZMod p))
      (fun x y => by simp [hc])
  let h : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) (fun x y => by simp [hf])
  have he : g = h := by
    apply a.ext_hom
    intro j
    change Multiplicative.ofAdd (c (a j) : ZMod p) = Multiplicative.ofAdd (f (a j))
    simp [c, u]
  exact ⟨c, hc, fun x => congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)⟩

/-- For a finite family in a group with a free basis, if every tuple of values in
the field of prime order `p` extends to an additive character, then the family has
arbitrarily small normalized defect for real representations. -/
public theorem smallDefect_of_characters [Finite I] (a : FreeGroupBasis J G) (w : I → G)
    (h : ∀ v : I → ZMod p, ∃ f : G → ZMod p,
      (∀ x y, f (x * y) = f x + f y) ∧ ∀ i, f (w i) = v i) : SmallDefect w := by
  classical
  let := Fintype.ofFinite I
  choose f hf he using fun j => h (fun i => if i = j then 1 else 0)
  choose c hc hv using fun j => lift_character a (f j) (hf j)
  let M : Matrix I I ℤ := Matrix.of fun i j => c j (w i)
  have hm : (Int.castRingHom (ZMod p)).mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact (hv j (w i)).trans (he j i)
  have hd : M.det ≠ 0 := by
    intro e
    have hh := (Int.castRingHom (ZMod p)).map_det M
    rw [hm, Matrix.det_one, e, map_zero] at hh
    exact zero_ne_one hh
  let N := (Int.castRingHom ℝ).mapMatrix M
  have hn : IsUnit N.det := by
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hd
  let ρ := Representation.trivial ℝ G (Unit → ℝ)
  have htop : values ρ w = ⊤ := by
    apply top_unique
    intro v _
    let z := N⁻¹.mulVec (fun i => v i ())
    have hz : N.mulVec z = fun i => v i () := by
      rw [show N.mulVec z = _ from Matrix.mulVec_mulVec _ _ _, Matrix.mul_nonsing_inv N hn,
        Matrix.one_mulVec]
    refine ⟨fun x _ => ∑ j, (c j x : ℝ) * z j, ?_, ?_⟩
    · intro x y
      ext
      simp [ρ, hc, add_mul, Finset.sum_add_distrib]
    · intro i
      funext t
      exact congrFun hz i
  intro k
  refine ⟨Unit, inferInstance, ρ, ?_⟩
  rw [defect, htop, finrank_top, Nat.sub_self, Nat.zero_mul, Fintype.card_unit]
  exact Nat.one_pos

/-- For a free basis and an automorphism killed by the prime `p`, assume that
every one-boundary on the twisted flag orbits supported on rotation-fixed orbits
is zero over the prime field. Every finite subfamily of any free basis of the
fixed subgroup then has small ambient defect. -/
public theorem Twist.fixed_smallDefect [Finite I] (A : Twist J G p)
    (hw : ∀ x, (∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) → A.d 1 x = 0)
    (b : FreeGroupBasis K (MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id G)))
    (i : I ↪ K) : SmallDefect (fun t => (b (i t)).val) := by
  apply smallDefect_of_characters (p := p) A.basis
  intro v
  obtain ⟨χ, hχ, hv⟩ := exists_crossed b (Representation.trivial (ZMod p) _ (ZMod p))
    (Function.extend i v 0)
  obtain ⟨f, hf, he⟩ := A.extend_character hw χ hχ
  exact ⟨f, hf, fun t => (he _).trans ((hv _).trans (i.injective.extend_apply v 0 t))⟩

end FreeGroup.FixedInertia
