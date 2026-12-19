/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ModularCoefficients
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open CategoryTheory AlgebraicTopology ModularHomology

noncomputable section

private abbrev H (G : Type) [AddCommGroup G] (n : ℕ) (X : TopCat.{0}) :=
  ((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of G)).obj X

-- In degree zero the one integral generator of a point counts once, not twice.
example (m : ℕ) [NeZero m] : Nat.card (H (ZMod m) 0 (TopCat.of Unit)) = m := by
  let X := TopCat.of Unit
  have : PathConnectedSpace X := ⟨⟨()⟩, fun x y ↦ by cases x; cases y; exact Joined.refl _⟩
  let e : H ℤ 0 X ≃+ (Unit → ZMod 0) :=
    (asIso (X.singularHomology₀ε (AddCommGrpCat.of ℤ))).addCommGroupIsoToAddEquiv.trans
      (AddEquiv.funUnique Unit ℤ).symm
  simpa using card_of_cyclic_factors m 0 X (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) e e

-- Free, 2-primary, and 3-primary factors in consecutive degrees: the previous free factor
-- contributes nothing. Test both the group at the prime two and the order at modulus six.
example (X : TopCat.{0}) (n : ℕ)
    (e : H ℤ (n + 1) X ≃+ ∀ i : Fin 3, ZMod (![0, 4, 9] i))
    (d : H ℤ n X ≃+ ∀ j : Fin 3, ZMod (![0, 8, 3] j)) :
    Nonempty (H (ZMod 2) (n + 1) X ≃+ (Fin 3 → ZMod 2)) ∧
      Nat.card (H (ZMod 6) (n + 1) X) = 216 := by
  constructor
  · have h := primeCoefficients_of_cyclic_factors 2 (n + 1) X ![0, 4, 9] ![0, 8, 3] e d
    have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
    have hk : (Finset.univ.filter fun i : Fin 3 ↦ 2 ∣ ![0, 4, 9] i).card +
        (Finset.univ.filter fun j : Fin 3 ↦ ![0, 8, 3] j ≠ 0 ∧ 2 ∣ ![0, 8, 3] j).card = 3 := by
      decide
    have transport {k : ℕ} (iso : Nonempty (H (ZMod 2) (n + 1) X ≃+ (Fin k → ZMod 2)))
        (hsize : k = 3) : Nonempty (H (ZMod 2) (n + 1) X ≃+ (Fin 3 → ZMod 2)) := hsize ▸ iso
    apply transport h
    simpa only [hn, ite_false] using hk
  · have h := card_of_cyclic_factors 6 (n + 1) X ![0, 4, 9] ![0, 8, 3] e d
    refine h.trans ?_
    simp only [show n + 1 ≠ 0 from Nat.succ_ne_zero n, ite_false]
    decide

-- Finite generation alone supplies the cyclic decompositions consumed by the summand rule.
private lemma factors (A : Type) [AddCommGroup A] [AddGroup.FG A] :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ), Nonempty (A ≃+ ∀ i, ZMod (a i)) := by
  classical
  obtain ⟨r, I, hI, p, _, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let d : Fin r ⊕ I → ℕ := Sum.elim (fun _ ↦ 0) (fun i ↦ p i ^ k i)
  refine ⟨Fin r ⊕ I, inferInstance, d, ⟨?_⟩⟩
  exact e.trans ((Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _)).trans
    (LinearEquiv.sumPiEquivProdPi ℤ (Fin r) I (fun i ↦ ZMod (d i))).toAddEquiv.symm)

example (p n : ℕ) [Fact p.Prime] (X : TopCat.{0}) [AddGroup.FG (H ℤ n X)]
    [AddGroup.FG (H ℤ (n - 1) X)] : ∃ k, Nonempty (H (ZMod p) n X ≃+ (Fin k → ZMod p)) := by
  obtain ⟨ι, _, a, ⟨e⟩⟩ := factors (H ℤ n X)
  obtain ⟨κ, _, b, ⟨d⟩⟩ := factors (H ℤ (n - 1) X)
  exact ⟨_, primeCoefficients_of_cyclic_factors p n X a b e d⟩

-- Every degree-one modular class on a path-connected space lifts integrally: its boundary
-- must be torsion in H₀, which the augmentation identifies with the torsion-free integers.
example (m : ℕ) [NeZero m] (X : TopCat.{0}) [PathConnectedSpace X] :
    Function.Surjective (((singularHomologyFunctor AddCommGrpCat.{0} 1).map
      (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))).app X).hom := by
  let b := ((integralBockstein m 0).app X).hom
  let e : H ℤ 0 X ≃+ ℤ :=
    (asIso (X.singularHomology₀ε (AddCommGrpCat.of ℤ))).addCommGroupIsoToAddEquiv
  intro x
  have hx : b x ∈ b.range := ⟨x, rfl⟩
  have h := (reduction_bockstein_exact m 0 X).2
  have ht : m • b x = 0 := (SetLike.ext_iff.mp h.2 (b x)).mp hx
  have hz : e (b x) = 0 := by
    have he := congrArg e ht
    simpa only [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero, Int.natCast_eq_zero,
      NeZero.ne m, false_or] using he
  exact (SetLike.ext_iff.mp h.1 x).mp (e.map_eq_zero_iff.mp hz)

-- Recover an actual modular homology class mapping to a prescribed integral torsion class.
example (X : TopCat.{0}) (a : H ℤ 1 X) (ha : addOrderOf a = 4) :
    ∃ z : H (ZMod 12) 2 X, ((integralBockstein 12 1).app X).hom z = a := by
  have h := (reduction_bockstein_exact 12 1 X).2.2
  apply SetLike.ext_iff.mp h a |>.mpr
  change 12 • a = 0
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [ha]
  decide

end
