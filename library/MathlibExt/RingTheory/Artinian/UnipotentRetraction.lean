/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# The unipotent part of a unit of a finite commutative algebra

Let `A` be a finite commutative algebra over a perfect field `F`. Every element of `A` is, in
exactly one way, the sum of a nilpotent element and of an element whose multiplication operator is
semisimple. The second summand depends multiplicatively on the element. Dividing a unit by it gives
an endomorphism of the group of units of `A` onto the subgroup of the units `u` with `u - 1`
nilpotent. It is the identity on that subgroup, and it is trivial on the units that are roots of
separable polynomials over `F` (`Algebra.exists_unipotent_retraction`).

The two summands come from the additive Jordan–Chevalley decomposition of the multiplication
operator of the element (`Module.End.exists_isNilpotent_isSemisimple`): its two parts are
polynomials in that operator, hence again multiplication operators.

## References

* [J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*
  (Theorem 9.11, p. 168; §16.b, pp. 327–328)][milne2022algebraicgroups], for the multiplicative
  Jordan decomposition of an automorphism, and for its compatibility with products in commutative
  algebraic groups.
-/

public section

namespace Algebra

/-- **The unipotent part of a unit.** For a finite commutative algebra `A` over a perfect field `F`
there is an endomorphism `π` of the group of units of `A` such that `π u - 1` is nilpotent for every
unit `u`, `π u = u` for every unit `u` with `u - 1` nilpotent, and `π τ = 1` for every unit `τ` that
is a root of a separable polynomial over `F`.

Source: [J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*
(§16.b, pp. 327–328)][milne2022algebraicgroups], where, over a perfect field, taking unipotent parts
is multiplicative on the points of a commutative algebraic group. The units of `A` are the points of
such a group; the statement for them is formalized here. -/
theorem exists_unipotent_retraction (F A : Type*) [Field F] [PerfectField F] [CommRing A]
    [Algebra F A] [Module.Finite F A] :
    ∃ π : Aˣ →* Aˣ, (∀ u : Aˣ, IsNilpotent ((π u : A) - 1)) ∧
      (∀ u : Aˣ, IsNilpotent ((u : A) - 1) → π u = u) ∧
      ∀ (τ : Aˣ) (P : Polynomial F), P.Separable → Polynomial.aeval (τ : A) P = 0 → π τ = 1 := by
  let L := Algebra.lmul F A
  have hL : Function.Injective L := Algebra.lmul_injective
  have hcomm (a b : A) : Commute (L a) (L b) := (Commute.all a b).map L
  -- existence of the semisimple part
  have hex (a : A) : ∃ s : A, IsNilpotent (a - s) ∧ (L s).IsSemisimple := by
    obtain ⟨n, -, s, hs, hn, hss, hns⟩ := (L a).exists_isNilpotent_isSemisimple
    have hle : Algebra.adjoin F {L a} ≤ L.range :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)
    obtain ⟨s, rfl⟩ := hle hs
    refine ⟨s, (IsNilpotent.map_iff hL).mp ?_, hss⟩
    rwa [map_sub, show L a - L s = n from sub_eq_iff_eq_add.mpr hns]
  -- uniqueness of the semisimple part
  have huniq {a s t : A} (hs : IsNilpotent (a - s)) (hLs : (L s).IsSemisimple)
      (ht : IsNilpotent (a - t)) (hLt : (L t).IsSemisimple) : s = t :=
    hL (Module.End.isNilpotent_isSemisimple_unique ((IsNilpotent.map_iff hL).mpr hs) hLs
      ((IsNilpotent.map_iff hL).mpr ht) hLt (hcomm _ _) (hcomm _ _)
      (by simp only [← map_add, sub_add_cancel])).2
  choose S hSn hSs using hex
  -- a root of a separable polynomial is its own semisimple part
  have hSroot (a : A) (P : Polynomial F) (hP : P.Separable) (ha : Polynomial.aeval a P = 0) :
      S a = a := by
    refine huniq (hSn a) (hSs a) (by simp)
      (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP.squarefree ?_)
    rw [Polynomial.aeval_algHom_apply, ha, map_zero]
  have hSone : S 1 = 1 := hSroot 1 (Polynomial.X - Polynomial.C 1) Polynomial.separable_X_sub_C
    (by simp)
  have hSmul (a b : A) : S (a * b) = S a * S b := by
    refine huniq (hSn (a * b)) (hSs (a * b)) ?_ ?_
    · rw [show a * b - S a * S b = (a - S a) * b + S a * (b - S b) by ring]
      exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right (hSn a))
        ((Commute.all _ _).isNilpotent_mul_left (hSn b))
    · rw [map_mul]
      exact (hSs a).mul_of_commute (hcomm _ _) (hSs b)
  -- the semisimple part of a unit, and the unit divided by it
  let σ : Aˣ →* Aˣ := Units.map { toFun := S, map_one' := hSone, map_mul' := hSmul }
  have hσ (u : Aˣ) : (σ u : A) = S u := rfl
  refine ⟨MonoidHom.id Aˣ / σ, fun u ↦ ?_, fun u hu ↦ ?_, fun τ P hP hτ ↦ ?_⟩ <;>
    rw [MonoidHom.div_apply, MonoidHom.id_apply]
  · have h : ((u / σ u : Aˣ) : A) - 1 = (u - S u) * ((σ u)⁻¹ : Aˣ) := by
      rw [sub_mul, ← hσ, Units.mul_inv, div_eq_mul_inv, Units.val_mul]
    rw [h]
    exact (Commute.all _ _).isNilpotent_mul_right (hSn u)
  · have hone : (L 1).IsSemisimple := by simpa only [hSone] using hSs 1
    have h : σ u = 1 := Units.ext (huniq (hSn u) (hSs u) hu hone)
    rw [h, div_one]
  · have h : σ τ = τ := Units.ext (hSroot τ P hP hτ)
    rw [h, div_self']

end Algebra
