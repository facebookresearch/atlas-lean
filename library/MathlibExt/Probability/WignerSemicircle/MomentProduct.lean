/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Integration

/-!
# Expectation of a product of entries of an independent array

For an array `X i j` (`i, j ∈ ℕ`) of measurable random variables whose entries `X i j`, `i ≤ j`,
are independent, the expectation of a finite product `∏_t X (e_t)` of entries with
`(e_t).1 ≤ (e_t).2` is the product, over the distinct entries `p` that occur, of `𝔼 [X_p ^ m_p]`,
where `m_p` is the number of factors equal to `X_p`.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Finset

/-- **Expectation of a product of entries of an independent array.** Let `X i j` (`i, j ∈ ℕ`) be
measurable, with the entries `X i j`, `i ≤ j`, independent. For a finite family
`e : ι → ℕ × ℕ` of index pairs with `(e t).1 ≤ (e t).2`, `𝔼 [∏_t X (e t)] = ∏_p 𝔼 [X_p ^ m_p]`,
where `p` ranges over the pairs that occur and `m_p` is the number of `t` with `e t = p`. -/
theorem integral_prod_eq_prod_integral_pow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    {ι : Type*} [Fintype ι] (e : ι → ℕ × ℕ) (he : ∀ t, (e t).1 ≤ (e t).2) :
    ∫ ω, ∏ t, X (e t).1 (e t).2 ω ∂μ =
      ∏ p ∈ univ.image e, ∫ ω, X p.1 p.2 ω ^ (univ.filter fun t => e t = p).card ∂μ := by
  -- The distinct pairs that occur form an independent subfamily.
  have hmem : ∀ q : ↥(univ.image e), q.1.1 ≤ q.1.2 := fun q => by
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 q.2
    exact ht ▸ he t
  have hind : iIndepFun (fun q : ↥(univ.image e) => X q.1.1 q.1.2) μ :=
    hindep.precomp (g := fun q : ↥(univ.image e) => (⟨q.1, hmem q⟩ : {p : ℕ × ℕ // p.1 ≤ p.2}))
      fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
  calc ∫ ω, ∏ t, X (e t).1 (e t).2 ω ∂μ
      = ∫ ω, ∏ q : ↥(univ.image e),
          X q.1.1 q.1.2 ω ^ (univ.filter fun t => e t = q.1).card ∂μ := by
        congr 1
        ext ω
        rw [Finset.prod_comp (fun p : ℕ × ℕ => X p.1 p.2 ω) e]
        exact (Finset.prod_coe_sort (univ.image e)
          (fun p => X p.1 p.2 ω ^ (univ.filter fun t => e t = p).card)).symm
    _ = ∏ q : ↥(univ.image e),
          ∫ ω, X q.1.1 q.1.2 ω ^ (univ.filter fun t => e t = q.1).card ∂μ :=
        iIndepFun.integral_fun_prod_comp (𝕜 := ℝ) (𝓧 := fun _ => ℝ)
          (X := fun (q : ↥(univ.image e)) ω => X q.1.1 q.1.2 ω)
          (f := fun (q : ↥(univ.image e)) (x : ℝ) => x ^ (univ.filter fun t => e t = q.1).card)
          hind (fun _ => (hmeas _ _).aemeasurable)
          (fun _ => (continuous_pow _).aestronglyMeasurable)
    _ = _ := Finset.prod_coe_sort (univ.image e)
          (fun p => ∫ ω, X p.1 p.2 ω ^ (univ.filter fun t => e t = p).card ∂μ)

end MathlibExt.Probability.WignerSemicircle
