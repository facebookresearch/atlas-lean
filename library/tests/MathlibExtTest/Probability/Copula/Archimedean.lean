/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Copula.Archimedean
public import MathlibExt.Probability.Copula.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set MathlibExt.Probability

namespace MathlibExtTest.Probability.Copula.Archimedean

-- The Clayton generator with parameter `1` is continuous on `(0, 1]`.
private theorem clayton_cont : ContinuousOn (fun t : ℝ => t⁻¹ - 1) (Ioc 0 1) :=
  (continuousOn_inv₀.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) => ne_of_gt hx.1).sub
    continuousOn_const

-- The Clayton generator with parameter `1` is strictly decreasing on `(0, 1]`.
private theorem clayton_anti : StrictAntiOn (fun t : ℝ => t⁻¹ - 1) (Ioc 0 1) :=
  fun _ ha _ hb hab => sub_lt_sub_right (inv_strictAntiOn ha.1 hb.1 hab) 1

-- `ψ(u) + ψ(v) < ψ(0) = ∞` for the Clayton generator: a witness `w`.
private theorem clayton_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ w ∈ Ioc (0 : ℝ) 1, (u⁻¹ - 1) + (v⁻¹ - 1) < w⁻¹ - 1 := by
  have hs : 0 < u⁻¹ + v⁻¹ := by positivity
  refine ⟨(u⁻¹ + v⁻¹ + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rw [inv_inv]
  linarith

/-- **Clayton copula with parameter `1`.** For the generator `ψ(t) = t⁻¹ - 1` and
`u, v ∈ (0, 1]`, the Archimedean construction is `C(u, v) = u v / (u + v - u v)`. -/
example {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v = u * v / (u + v - u * v) := by
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu hv
    (clayton_lt hu.1 hv.1)
  set C := archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v
  have h : C⁻¹ = u⁻¹ + v⁻¹ - 1 := by linarith
  have hu0 : u ≠ 0 := hu.1.ne'
  have hv0 : v ≠ 0 := hv.1.ne'
  have h2 : C⁻¹ = (u + v - u * v) / (u * v) := by
    rw [h]
    field_simp
    ring
  rw [← inv_inv C, h2, inv_div]

-- The derivative of the Clayton generator, within `[0, 1]`.
private theorem clayton_derivWithin {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => t⁻¹ - 1) (-(x ^ 2)⁻¹) (Icc 0 1) x ∧
      derivWithin (fun t : ℝ => t⁻¹ - 1) (Icc 0 1) x = -(x ^ 2)⁻¹ := by
  have h := ((hasDerivAt_inv hx.1.ne').sub_const 1).hasDerivWithinAt (s := Icc 0 1)
  exact ⟨h, h.derivWithin (uniqueDiffOn_Icc zero_lt_one x ⟨hx.1.le, hx.2⟩)⟩

/-- **The Clayton conditional distribution function.** For `ψ(t) = t⁻¹ - 1` and `u, v ∈ (0, 1]`,
`h_{C|T}(v | u) = ψ'(u) / ψ'(C(u, v)) = C(u, v)² / u²`, as a derivative within `[0, 1]`, one-sided
at `u = 1`. -/
example {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u' => archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u' v)
      (archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v ^ 2 / u ^ 2) (Icc 0 1) u := by
  obtain ⟨hC, -⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu hv
    (clayton_lt hu.1 hv.1)
  set C := archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v
  obtain ⟨hdu, hdu'⟩ := clayton_derivWithin hu
  obtain ⟨hdC, hdC'⟩ := clayton_derivWithin hC
  have h := (hasDerivWithinAt_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu hv
    (clayton_lt hu.1 hv.1)).1 hdu.differentiableWithinAt hdC.differentiableWithinAt
    (by rw [hdC']; simp [hC.1.ne'])
  rw [hdu', hdC'] at h
  convert h using 1
  field_simp

/-- **At an interior point the derivative is an ordinary one.** For `ψ(t) = t⁻¹ - 1` and
`u, v ∈ (0, 1)`, `u' ↦ C(u', v)` has the ordinary derivative `C(u, v)² / u²` at `u`. -/
example {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u' => archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u' v)
      (archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v ^ 2 / u ^ 2) u := by
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hv' : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  obtain ⟨hC, -⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu' hv'
    (clayton_lt hu.1 hv.1)
  obtain ⟨hdu, hdu'⟩ := clayton_derivWithin hu'
  obtain ⟨hdC, hdC'⟩ := clayton_derivWithin hC
  have h := (hasDerivWithinAt_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu' hv'
    (clayton_lt hu.1 hv.1)).1 hdu.differentiableWithinAt hdC.differentiableWithinAt
    (by rw [hdC']; simp [hC.1.ne'])
  rw [hdu', hdC'] at h
  refine (h.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).congr_deriv ?_
  field_simp

/-- **The edge `v = 1`.** For `ψ(t) = t⁻¹ - 1` and `u ∈ (0, 1]`, `C(u, 1) = u` and
`h_{C|T}(1 | u) = 1`, as a derivative within `[0, 1]`. -/
example {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u' => archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u' 1) 1 (Icc 0 1) u := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu h1
    (clayton_lt hu.1 zero_lt_one)
  have hCu : archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u 1 = u := by
    refine clayton_anti.injOn hC hu ?_
    rw [hψ]
    norm_num
  obtain ⟨hdu, hdu'⟩ := clayton_derivWithin hu
  obtain ⟨hdC, hdC'⟩ := clayton_derivWithin hC
  have h := (hasDerivWithinAt_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu h1
    (clayton_lt hu.1 zero_lt_one)).1 hdu.differentiableWithinAt hdC.differentiableWithinAt
    (by rw [hdC']; simp [hC.1.ne'])
  rw [hdu', hdC', hCu, div_self (by simp [hu.1.ne'])] at h
  exact h

/-- **The independence copula is Archimedean.** For the generator `ψ(t) = -log t` and
`u, v ∈ (0, 1]`, the Archimedean construction is `u v`. -/
example {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    archimedeanCopula (fun t : ℝ => -Real.log t) u v = u * v := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.log t) (Ioc 0 1) :=
    (Real.continuousOn_log.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) =>
      (ne_of_gt hx.1 : x ≠ 0)).neg
  have hanti : StrictAntiOn (fun t : ℝ => -Real.log t) (Ioc 0 1) := fun a ha b hb hab =>
    neg_lt_neg (Real.log_lt_log ha.1 hab)
  have hlt : ∃ w ∈ Ioc (0 : ℝ) 1, -Real.log u + -Real.log v < -Real.log w := by
    have huv : 0 < u * v := mul_pos hu.1 hv.1
    refine ⟨u * v / 2, ⟨div_pos huv two_pos, ?_⟩, ?_⟩
    · nlinarith [hu.1, hu.2, hv.1, hv.2]
    · rw [Real.log_div huv.ne' (by norm_num), Real.log_mul hu.1.ne' hv.1.ne']
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula hcont hanti (by simp) hu hv hlt
  have huv : u * v ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hu.1 hv.1, by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  refine hanti.injOn hC huv ?_
  show -Real.log _ = -Real.log (u * v)
  rw [hψ, Real.log_mul hu.1.ne' hv.1.ne']
  ring

/-- **The lower Fréchet–Hoeffding bound is Archimedean.** For `ψ(t) = 1 - t`, the Clayton generator
with parameter `-1`, whose limit `ψ(0) = 1` is finite, the Archimedean construction is
`max (u + v - 1) 0` on `[0, 1]²`. Where `u, v > 0` and `u + v ≤ 1`, so that
`ψ(u) + ψ(v) ≥ ψ(0)`, it takes the pseudo-inverse's value `0`: the set
`{t ∈ (0, 1] | ψ(u) + ψ(v) ≤ ψ(t)}` is empty, and its supremum is `0`. -/
example {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    archimedeanCopula (fun t : ℝ => 1 - t) u v = max (u + v - 1) 0 := by
  by_cases h0 : 0 < u ∧ 0 < v
  · have hset : {t ∈ Ioc (0 : ℝ) 1 | (1 - u) + (1 - v) ≤ 1 - t} = Ioc 0 (u + v - 1) := by
      ext t
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨⟨ht0, -⟩, h⟩
        exact ⟨ht0, by linarith⟩
      · rintro ⟨ht0, h⟩
        exact ⟨⟨ht0, by linarith [hu.2, hv.2]⟩, by linarith⟩
    simp only [archimedeanCopula, h0.1, h0.2, and_self, ↓reduceIte, generatorPseudoInv]
    rw [hset]
    rcases lt_or_ge 0 (u + v - 1) with hpos | hle
    · rw [csSup_Ioc hpos, max_eq_left hpos.le]
    · rw [Ioc_eq_empty (not_lt.2 hle), Real.sSup_empty, max_eq_right hle]
  · have hle : u + v - 1 ≤ 0 := by
      rcases not_and_or.1 h0 with h | h
      · linarith [not_lt.1 h, hv.2]
      · linarith [not_lt.1 h, hu.2]
    simp only [archimedeanCopula, h0, ↓reduceIte, max_eq_right hle]

/-- **Without convexity the construction need not be a copula.** For `ψ(t) = 1 - t²`, which is
continuous and strictly decreasing on `(0, 1]` with `ψ(1) = 0` but not convex,
`archimedeanCopula ψ` is not a copula: the rectangle `[4/5, 1]²` would get negative mass. -/
example : ¬ IsCopula (archimedeanCopula fun t : ℝ => 1 - t ^ 2) := by
  intro h
  have hcont : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Ioc 0 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hanti : StrictAntiOn (fun t : ℝ => 1 - t ^ 2) (Ioc 0 1) := fun a ha b hb hab => by
    simp only
    nlinarith [ha.1, hb.1]
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula hcont hanti (by norm_num) (u := 4 / 5)
    (v := 4 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨1 / 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h2 := h.two_increasing (u₁ := 4 / 5) (u₂ := 1) (v₁ := 4 / 5) (v₂ := 1) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
  rw [h.one_left 1 ⟨zero_le_one, le_rfl⟩, h.one_left (4 / 5) ⟨by norm_num, by norm_num⟩,
    h.one_right (4 / 5) ⟨by norm_num, by norm_num⟩] at h2
  nlinarith [hC.1]

end MathlibExtTest.Probability.Copula.Archimedean
