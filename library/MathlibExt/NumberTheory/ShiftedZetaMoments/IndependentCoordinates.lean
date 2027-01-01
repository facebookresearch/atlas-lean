/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.DependsOn
import MathlibExt.Combinatorics.Words.WordCounting
import MathlibExt.Probability.FiniteWeight

/-!
# Averages on disjoint sets of coordinates

For a finite power of a nonempty finite type, uniform averages of real functions on
pairwise disjoint coordinate sets factor. The proof applies the product rule for
finite marginals to complementary sets and normalizes by the number of configurations.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset
open scoped BigOperators

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [Nonempty η]

/-- A real function of a single coordinate on a finite power of a nonempty finite type has
the same average as on the coordinate type, by
`MetaMathlibExt.WordCounting.expect_comp_embedding` for an embedding of one position. -/
theorem expect_coord (i : ι) (f : η → ℝ) : 𝔼 w : ι → η, f (w i) = 𝔼 u, f u := by
  let e := Fintype.equivFin ι
  let j : Fin 1 ↪ Fin (Fintype.card ι) := ⟨fun _ => e i, Function.injective_of_subsingleton _⟩
  refine (Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl η)) _
    (fun w => f (w (e i))) (fun w => by simp)).trans ?_
  exact (MetaMathlibExt.WordCounting.expect_comp_embedding j (fun w => f (w 0))).trans
    (Fintype.expect_equiv (Equiv.funUnique (Fin 1) η) _ f (fun _ => rfl))

/-- For a finite power of a nonempty finite type, the average of two real functions
multiplied together factors if they depend on complementary sets of coordinates.
This normalizes `MetaMathlibExt.FiniteWeight.marginal_mul` at the empty set. -/
theorem expect_mul_compl {s : Set ι} {f g : (ι → η) → ℝ} (hf : DependsOn f s)
    (hg : DependsOn g sᶜ) : 𝔼 w, f w * g w = (𝔼 w, f w) * 𝔼 w, g w := by
  classical
  let x : ι → η := fun _ => Classical.arbitrary η
  have factor {u v : (ι → η) → ℝ} (hu : DependsOn u s) (hv : DependsOn v sᶜ) :
      (∑ w, u w * v w) = MetaMathlibExt.FiniteWeight.marginal u sᶜ x *
        MetaMathlibExt.FiniteWeight.marginal v s x := by
    have h := MetaMathlibExt.FiniteWeight.marginal_mul (U := ∅) hu hv
      (fun i => em (i ∈ s)) (by simp) x
    simpa [MetaMathlibExt.FiniteWeight.marginal] using h
  have h1 (t : Set ι) : DependsOn (fun _ : ι → η => (1 : ℝ)) t := fun _ _ _ => rfl
  have he := congrArg₂ (· * ·) (factor hf hg) (factor (h1 s) (h1 sᶜ))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at he
  have hfn := factor hf (h1 sᶜ)
  have hgn := factor (h1 s) hg
  simp only [mul_one, one_mul] at hfn hgn
  simp only [Fintype.expect_eq_sum_div_card, div_mul_div_comm]
  rw [← mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (ι → η) : ℝ) ≠ 0), he, hfn, hgn]
  ring

/-- On a finite power of a nonempty finite type, products of real functions depending on
pairwise disjoint coordinate sets have average equal to the product of the averages. -/
theorem expect_prod_disjoint {κ : Type*} (s : Finset κ) (f : κ → (ι → η) → ℝ)
    (S : κ → Set ι) (hd : (s : Set κ).PairwiseDisjoint S)
    (hf : ∀ i ∈ s, DependsOn (f i) (S i)) :
    𝔼 w, ∏ i ∈ s, f i w = ∏ i ∈ s, 𝔼 w, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at hd
    have hs (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have hg : DependsOn (fun w => ∏ i ∈ s, f i w) (S a)ᶜ := by
      intro x y h
      refine prod_congr rfl fun i hi => hs i hi fun j hj => h j ?_
      exact Set.disjoint_right.mp (hd.2 i hi (by rintro rfl; contradiction)) hj
    simp only [prod_insert ha]
    rw [expect_mul_compl (hf a (mem_insert_self ..)) hg, ih hd.1 hs]

end MathlibExt.NumberTheory.ShiftedZetaMoments
