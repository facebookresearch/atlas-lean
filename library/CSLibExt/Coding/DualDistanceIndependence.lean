/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.GroupTheory.Coset.Basic

/-!
# Independence below the dual distance

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.14, p. 46, asks for uniform projections onto
$d(C^\perp)-1$ coordinates of a finite-field linear code. The projection and fiber arguments here
work over arbitrary fields; the uniform law is proved over finite fields for every coordinate
set below the dual distance, including the zero dual with infinite distance.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix
open scoped ENNReal

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

private def restrictMap (C : LinearCode F ι) (I : Finset ι) : C →ₗ[F] (I → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Full projection below the dual distance.** Every assignment on a coordinate set $I$ with
$|I|<d(C^\perp)$ extends to at least one word of $C$. -/
private theorem surjective_restrict_of_lt_dual_minDist (C : LinearCode F ι) (I : Finset ι)
    (hI : (I.card : ℕ∞) < (dual C).minDist) :
    Function.Surjective (fun (x : C) (i : I) ↦ x.val i.val) := by
  classical
  let R := restrictMap C I
  change Function.Surjective R
  rw [← LinearMap.range_eq_top]
  suffices hbot : dual (LinearMap.range R) = ⊥ by
    rw [← dual_dual (LinearMap.range R), hbot]
    exact eq_top_iff.mpr fun x _ ↦ mem_dual.mpr (by simp)
  apply eq_bot_iff.mpr
  intro z hz
  let y (i : ι) := if hi : i ∈ I then z ⟨i, hi⟩ else 0
  have hwd : hammingNorm y ≤ I.card := by
    apply card_le_card
    intro i hi
    by_contra h
    exact (mem_filter.mp hi).2 (by simp [y, h])
  have hd : y ∈ dual C := by
    apply mem_dual.mpr
    intro c hc
    have h := mem_dual.mp hz (R ⟨c,hc⟩) ⟨⟨c,hc⟩,rfl⟩
    calc y ⬝ᵥ c = ∑ i ∈ I, y i * c i := by
           symm
           exact sum_subset (subset_univ I) fun i _ hi ↦ by simp [y, hi]
         _ = ∑ i : I, z i * c i.val := by
           rw [← I.sum_attach]
           apply sum_congr rfl
           intro i _
           simp [y]
         _ = 0 := h
  have hy : y = 0 := by
    by_contra hn
    have hm := minWeight_le hd hn
    rw [← minDist_eq_minWeight] at hm
    exact hI.not_ge (hm.trans (by exact_mod_cast hwd))
  change z = 0
  funext i
  simpa [y, i.property] using congrFun hy i.val

/-- **Equal fiber counts.** If $|I|<d(C^\perp)$ then, over a finite field, the number of
codewords restricting to a specified tuple on $I$ does not depend on that tuple. -/
private theorem card_restrict_fiber_eq_of_lt_dual_minDist
    (C : LinearCode F ι) (I : Finset ι)
    (hI : (I.card : ℕ∞) < (dual C).minDist) (a b : I → F) :
    Nat.card {x : C // (fun i : I ↦ x.val i.val) = a} =
      Nat.card {x : C // (fun i : I ↦ x.val i.val) = b} := by
  let R := (restrictMap C I).toAddMonoidHom
  have hR : Function.Surjective R := surjective_restrict_of_lt_dual_minDist C I hI
  exact Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective hR a b)

/-- **Uniform coordinates below the dual distance.** Choose a codeword uniformly from a
linear code $C$ over a finite field. If $|I|<d(C^\perp)$, its restriction to $I$ is uniform
on the full set of $|F|^{|I|}$ symbol assignments. In particular the coordinates in $I$ are
jointly independent, not just pairwise independent.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.14, p. 46. The exercise asks for a proof at
strength $d(C^\perp)-1$. The statement for every smaller-than-distance coordinate set,
including the zero-dual convention $d(\{0\})=\infty$, is proved here. -/
theorem map_uniform_restrict_of_lt_dual_minDist [DecidableEq ι] [Fintype F]
    (C : LinearCode F ι) [Fintype C]
    (I : Finset ι) (hI : (I.card : ℕ∞) < (dual C).minDist) :
    (PMF.uniformFintype C).map (fun (x : C) (i : I) ↦ x.val i.val) =
      PMF.uniformFintype (I → F) := by
  classical
  let r (x : C) (i : I) := x.val i.val
  let p := (PMF.uniformFintype C).map r
  have mass (a : I → F) :
      p a = (Nat.card {x : C // r x = a} : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
    simp only [p, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, eq_comm (a := a),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have const (a : I → F) : p a = p 0 := by
    rw [mass, mass, card_restrict_fiber_eq_of_lt_dual_minDist C I hI a 0]
  have ht : (Fintype.card (I → F) : ℝ≥0∞) * p 0 = 1 := by
    simpa only [tsum_fintype, const, sum_const, card_univ, nsmul_eq_mul] using p.tsum_coe
  ext a
  change p a = _
  rw [const, PMF.uniformFintype_apply]
  have hn : (Fintype.card (I → F) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc p 0 = (Fintype.card (I → F) : ℝ≥0∞)⁻¹ * ((Fintype.card (I → F) : ℝ≥0∞) * p 0) := by
         rw [← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
       _ = _ := by rw [ht, mul_one]

end Cslib.CodingTheory.LinearCode
