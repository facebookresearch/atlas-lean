/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Coefficient sums on conjugacy classes

Pushing coefficients forward from a group to its conjugacy classes takes the same value on
both cyclic orderings of a product. Thus these sums are unchanged by conjugation by a unit.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

private theorem classSums_mul_comm {R G : Type*} [CommSemiring R] [Group G]
    (x y : MonoidAlgebra R G) :
    mapDomain ConjClasses.mk (x * y) = mapDomain ConjClasses.mk (y * x) := by
  induction x using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, mul_add, mapDomain_add, ha, hb]
  | single g r =>
    induction y using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [add_mul, mul_add, mapDomain_add, ha, hb]
    | single h s =>
      have hc : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, by simp [mul_assoc]⟩)
      simp only [single_mul_single, mapDomain_single, hc, mul_comm r s]

/-- **Conjugation preserves class sums.** For a group $G$ and a commutative semiring $R$,
conjugating $x\in R[G]$ by any unit preserves the sum of its coefficients on each conjugacy class.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§2, Propositions 2.2–2.3, for finite groups and torsion units)][eisele-margolis2018zassenhaus]. -/
public theorem classSums_unitsConj {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) (v : (MonoidAlgebra R G)ˣ) :
    mapDomain ConjClasses.mk ((v : MonoidAlgebra R G) * x * (↑v⁻¹ : MonoidAlgebra R G)) =
      mapDomain ConjClasses.mk x := by
  rw [classSums_mul_comm, ← mul_assoc, v.inv_mul, one_mul]

private theorem classSums_map_apply {R S G : Type*} [Semiring R] [Semiring S] [Group G]
    (f : R →+* S) (x : MonoidAlgebra R G) (c : ConjClasses G) :
    (mapDomain ConjClasses.mk (mapRingHom G f x)).coeff c =
      f ((mapDomain ConjClasses.mk x).coeff c) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, mapDomain_add, coeff_add, Finsupp.add_apply, ha, hb]
  | single g r => by_cases h : ConjClasses.mk g = c <;> simp [h]

/-- **A class sum of two obstructs rational conjugacy.** If the coefficients of
$x\in\mathbb Z[G]$ on a conjugacy class $C$ sum to $2$, then no unit of $\mathbb Q[G]$
conjugates $x$ to $\varepsilon g$ for $g\in G$ and $\varepsilon\in\{1,-1\}$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A, the class of $(1,1)$)][eisele-margolis2018zassenhaus]. -/
public theorem not_conjugate_signed_single_of_classSum_two {G : Type*} [Group G]
    (x : MonoidAlgebra ℤ G) (c : ConjClasses G) (hc : (mapDomain ConjClasses.mk x).coeff c = 2)
    (v : (MonoidAlgebra ℚ G)ˣ) (g : G) (ε : ℚ) (hε : ε = 1 ∨ ε = -1) :
    (v : MonoidAlgebra ℚ G) * mapRingHom G (Int.castRingHom ℚ) x * (↑v⁻¹ : MonoidAlgebra ℚ G) ≠
      single g ε := by
  classical
  intro h
  have he := congrArg (fun y : MonoidAlgebra ℚ G ↦ (mapDomain ConjClasses.mk y).coeff c) h
  rw [classSums_unitsConj, classSums_map_apply, hc, mapDomain_single, coeff_single,
    Finsupp.single_apply] at he
  rcases hε with rfl | rfl <;> split at he <;> contradiction

end MathlibExt.GroupTheory.ZassenhausConjecture
