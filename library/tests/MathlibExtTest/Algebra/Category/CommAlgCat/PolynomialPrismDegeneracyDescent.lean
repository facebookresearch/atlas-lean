/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialSplitting
public import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingPrismDegeneracyDescent
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Actual nondegenerate generators and arbitrary-degree epi prism descent

The actual free algebra on a standard r-simplex has a nonzero distinguished
r-generator. Primitive prism maps to the constant integral algebra send it
to i+1 at the i-th prism vertex. The descended maps retain these unequal
nondegenerate prescriptions in every positive degree and satisfy every epi
degeneracy law.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace CommAlgCat.PolynomialPrismDegeneracyDescentTest

abbrev source (r : ℕ) : SimplicialObject (CommAlgCat.{0} ℤ) :=
  SSet.stdSimplex.obj ⦋r⦌ ⋙ free.{0, 0} ℤ

abbrev splitting (r : ℕ) := polynomialSplittingOfSSet ℤ (SSet.stdSimplex.obj ⦋r⦌)

def target : SimplicialObject (CommAlgCat.{0} ℤ) :=
  (SimplicialObject.const (CommAlgCat.{0} ℤ)).obj (CommAlgCat.of ℤ ℤ)

/-- Original primitive generator prescriptions, with no face equations. -/
def prescribed (r n : ℕ) (i : Fin (n + 1)) :
    (splitting r).splitting.N n ⟶ target.obj (op ⦋n + 1⦌) :=
  CommAlgCat.ofHom (MvPolynomial.aeval (fun _ => (i.val + 1 : ℤ)))

def degree {r n : ℕ} (i : Fin (n + 1)) :
    (source r).obj (op ⦋n⦌) ⟶ target.obj (op ⦋n + 1⦌) :=
  (splitting r).splitting.prismDegree (prescribed r) i

def topIndex (r : ℕ) : (splitting r).variables r :=
  ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌),
    SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate r⟩

def topGenerator (r : ℕ) : (source r).obj (op ⦋r⦌) :=
  ((splitting r).splitting.ι r).hom (MvPolynomial.X (topIndex r))

theorem degree_topGenerator (r : ℕ) (i : Fin (r + 1)) :
    (degree (r := r) i).hom (topGenerator r) = (i.val + 1 : ℤ) := by
  have h := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
    ((splitting r).splitting.prismDegree_distinguished (prescribed r) i))
      (MvPolynomial.X (topIndex r))
  change (degree (r := r) i).hom (topGenerator r) =
    (MvPolynomial.aeval (fun _ => (i.val + 1 : ℤ))) (MvPolynomial.X (topIndex r)) at h
  rw [MvPolynomial.aeval_X] at h
  exact h

theorem topGenerator_ne_zero (r : ℕ) : topGenerator r ≠ 0 := by
  intro h
  have hh := degree_topGenerator r (0 : Fin (r + 1))
  rw [h, map_zero] at hh
  change (0 : ℤ) = 1 at hh
  exact (zero_ne_one : (0 : ℤ) ≠ 1) hh

/-- Genuine unequal whole-source operators occur in every positive degree,
including arbitrarily high nondegenerate source degree. -/
theorem top_prescriptions_differ (r : ℕ) (hr : 0 < r) :
    degree (r := r) (0 : Fin (r + 1)) ≠ degree (r := r) (Fin.last r) := by
  intro h
  have hh := congrArg (fun z => z.hom (topGenerator r)) h
  rw [degree_topGenerator, degree_topGenerator] at hh
  simp only [Fin.val_zero, Fin.val_last] at hh
  change (0 : ℤ) + 1 = (r : ℤ) + 1 at hh
  have hr0 : r = 0 := Int.ofNat.inj (add_right_cancel hh.symm)
  exact (Nat.ne_of_gt hr) hr0

theorem every_original_epi {r n m : ℕ} (e : ⦋n⦌ ⟶ ⦋m⦌) [Epi e] (i : Fin (n + 1)) :
    (source r).map e.op ≫ degree i =
      degree (r := r) (e.toOrderHom i) ≫
        target.map (SimplexCategory.PrismMap.map e i).op :=
  (splitting r).splitting.prismDegree_epi (prescribed r) e i

theorem every_first_degeneracy {r n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    (source r).σ i ≫ degree j.succ = degree (r := r) j ≫ target.σ i.castSucc :=
  (splitting r).splitting.prismDegree_degeneracy_castSucc (prescribed r) i j hij

theorem every_second_degeneracy {r n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) :
    (source r).σ i ≫ degree j.castSucc = degree (r := r) j ≫ target.σ i.succ :=
  (splitting r).splitting.prismDegree_degeneracy_succ (prescribed r) i j hji

end CommAlgCat.PolynomialPrismDegeneracyDescentTest

end
