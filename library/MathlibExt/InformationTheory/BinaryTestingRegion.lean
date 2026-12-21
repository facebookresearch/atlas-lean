/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Set
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

/-- **Binary testing region.** The binary testing region of two finite laws is the set of pairs of
acceptance probabilities of the same randomized test, first under the null law and then under the
alternative.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §14.1, definition of the Neyman–Pearson region, (14.2).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
@[expose] public noncomputable def binaryTestingRegion {A : Type*} [Fintype A] (p q : PMF A) : Set (ℝ × ℝ) :=
  (fun t : A → ℝ => (∑ x, (p x).toReal * t x, ∑ x, (q x).toReal * t x)) '' Icc 0 1

/-- **Geometry of the binary testing region.** The finite-alphabet testing region is a closed
convex subset of the unit square. It contains the entire diagonal of the square, and a point
belongs to the region exactly when its reflection through $(1/2,1/2)$ does.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §14.1, Theorem 14.2(a)–(c), p. 279, specialized to finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binaryTestingRegion_geometry {A : Type*} [Fintype A] (p q : PMF A) :
    let R := binaryTestingRegion p q
    IsClosed R ∧ Convex ℝ R ∧ R ⊆ Icc (0,0) (1,1) ∧
      (∀ a ∈ Icc (0:ℝ) 1, (a,a) ∈ R) ∧
      ∀ a b : ℝ, (a,b) ∈ R ↔ (1-a,1-b) ∈ R := by
  let L : (A → ℝ) →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun t => (∑ x, (p x).toReal * t x, ∑ x, (q x).toReal * t x)
    map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intro a f; ext <;> simp [Finset.mul_sum, mul_left_comm] }
  change IsClosed (L '' Icc 0 1) ∧ _
  have cont : Continuous L := by dsimp [L]; fun_prop
  have bound (r : PMF A) {t : A → ℝ} (h : t ∈ Icc 0 1) :
      (∑ x, (r x).toReal * t x) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (h.1 x), ?_⟩
    rw [← sum_toReal_eq_one r]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h.2 x)
  have refl' {a b : ℝ} : (a,b) ∈ binaryTestingRegion p q → (1-a,1-b) ∈ binaryTestingRegion p q := by
    rintro ⟨t,ht,h⟩
    refine ⟨1-t, ⟨fun x => sub_nonneg.mpr (ht.2 x), fun x => sub_le_self _ (ht.1 x)⟩, ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [mul_sub, Finset.sum_sub_distrib, sum_toReal_eq_one]
  refine ⟨(isCompact_Icc.image cont).isClosed, (convex_Icc _ _).linear_image L, ?_, ?_, ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨⟨(bound p ht).1,(bound q ht).1⟩, ⟨(bound p ht).2,(bound q ht).2⟩⟩
  · intro a ha
    exact ⟨fun _ => a, ⟨fun _ => ha.1, fun _ => ha.2⟩, by simp [← Finset.sum_mul, sum_toReal_eq_one]⟩
  · intro a b
    exact ⟨refl', fun h => by simpa using refl' h⟩

end InformationTheory
