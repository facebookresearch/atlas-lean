/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Nullstellensatz

/-!
# The quotient of two regular holomorphic equations for a hypersurface

Let `g₁` and `g₂` be holomorphic on an open set `W ⊆ ℂⁿ`, with the same zeros in `W` and with
complex differentials that are nonzero at every point of `W`. Then `g₁ = h g₂` on `W` for a function
`h` that is holomorphic and nowhere zero on `W`. So two regular equations for the same complex
hypersurface differ by such a factor on the set where both are defined. This does not give one
equation on a larger set.

## Main results

* `MathlibExt.SeveralComplexVariables.exists_differentiableOn_ne_zero_eq_mul_of_fderiv_ne_zero`:
  the statement above.

## Implementation notes

At a common zero `p`, the germ of `g₂` vanishes and has a nonzero differential, so it is not a
product of two germs that vanish at `p`. It is therefore irreducible, and prime because the ring of
germs is a unique factorization domain. The germ of `g₁` vanishes on the zero set of `g₂`, so the
analytic Nullstellensatz for prime ideals makes it a multiple of the germ of `g₂`. This gives a
holomorphic `q` with `g₁ = q g₂` near `p`.

At a common zero `z` near `p` the differentials satisfy `dg₁ = q(z) dg₂`. Since `dg₂` is nonzero,
`q(z)` does not depend on the choice of `q`, so the local quotients define one function `h`. Since
`dg₁` is nonzero, `h` is nonzero at `z`. The proof uses the differentials only at the common zeros.

This formalization makes no claim of independence or priority.
-/

public section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ} {f g q : (Fin n → ℂ) → ℂ}

/-- For `q` and `g` complex differentiable at `z` with `g z = 0`, the differential of `q * g` at `z`
is `q z` times that of `g`. -/
private theorem fderiv_eq_smul_of_eventuallyEq_mul {z : Fin n → ℂ} (hq : DifferentiableAt ℂ q z)
    (hg : DifferentiableAt ℂ g z) (h : f =ᶠ[𝓝 z] q * g) (h0 : g z = 0) :
    fderiv ℂ f z = q z • fderiv ℂ g z := by
  rw [h.fderiv_eq, fderiv_mul hq hg]
  exact ContinuousLinearMap.ext fun v => by simp [h0]

open holomorphicGerms in
/-- The germ at `0` of a function that is holomorphic near `0` and vanishes at `0` with nonzero
differential is prime. -/
private theorem prime_ofAnalyticAt (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0)
    (hd : fderiv ℂ g 0 ≠ 0) : Prime (ofAnalyticAt g hg) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => (isUnit_iff_evalAtZero_ne_zero _).mp hu h0, fun a b hab => ?_⟩
  by_contra! hcon
  obtain ⟨α, hα, rfl⟩ := exists_eq_ofAnalyticAt a
  obtain ⟨β, hβ, rfl⟩ := exists_eq_ofAnalyticAt b
  simp only [isUnit_iff_evalAtZero_ne_zero, evalAtZero_ofAnalyticAt, not_not] at hcon
  have h : g =ᶠ[𝓝 0] α * β := Germ.coe_eq.mp (congrArg Subtype.val hab)
  apply hd
  rw [fderiv_eq_smul_of_eventuallyEq_mul hα.differentiableAt hβ.differentiableAt h hcon.2, hcon.1]
  exact zero_smul ℂ (fderiv ℂ β 0)

open holomorphicGerms in
/-- Let `f` and `g` be holomorphic near `0`. If `f` vanishes on the zero set of `g` near `0`, and
`g` vanishes at `0` with nonzero differential, then `f` is a holomorphic multiple of `g` near
`0`. -/
private theorem exists_eventuallyEq_mul_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h0 : g 0 = 0) (hd : fderiv ℂ g 0 ≠ 0) (hfg : ∀ᶠ z in 𝓝 0, g z = 0 → f z = 0) :
    ∃ q : (Fin n → ℂ) → ℂ, AnalyticAt ℂ q 0 ∧ f =ᶠ[𝓝 0] q * g := by
  have hp := prime_ofAnalyticAt hg h0 hd
  set I := Ideal.span {ofAnalyticAt g hg}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmem : ofAnalyticAt f hf ∈ vanishingIdeal (zeroSet I) := by
    rw [mem_vanishingIdeal, vanishesOn_ofAnalyticAt]
    have hS : (({ofAnalyticAt g hg} : Finset _) : Set (holomorphicGerms n)) ⊆ I.radical := by
      simpa using Ideal.le_radical (Ideal.mem_span_singleton_self _)
    filter_upwards [eventually_mem_zeroSet_imp hS, hfg, analyticRep_ofAnalyticAt g hg]
      with z hz hfz hgz hzI
    exact hfz (hgz ▸ hz hzI _ (Finset.mem_singleton_self _))
  rw [vanishingIdeal_zeroSet_of_isPrime hI, Ideal.mem_span_singleton'] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := exists_eq_ofAnalyticAt Q
  exact ⟨q, hq, Germ.coe_eq.mp (congrArg Subtype.val hQ.symm)⟩

/-- `exists_eventuallyEq_mul_zero` at a point `p` instead of `0`. -/
private theorem exists_eventuallyEq_mul {p : Fin n → ℂ} (hf : AnalyticAt ℂ f p)
    (hg : AnalyticAt ℂ g p) (h0 : g p = 0) (hd : fderiv ℂ g p ≠ 0)
    (hfg : ∀ᶠ z in 𝓝 p, g z = 0 → f z = 0) :
    ∃ q : (Fin n → ℂ) → ℂ, AnalyticAt ℂ q p ∧ f =ᶠ[𝓝 p] q * g := by
  have hadd : Tendsto (fun z => z + p) (𝓝 0) (𝓝 p) :=
    (continuous_id.add continuous_const).tendsto' 0 p (zero_add p)
  have hsub : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' p 0 (sub_self p)
  have hA {k : (Fin n → ℂ) → ℂ} (hk : AnalyticAt ℂ k p) : AnalyticAt ℂ (fun z => k (z + p)) 0 :=
    hk.fun_comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p)
  obtain ⟨q, hq, h⟩ := exists_eventuallyEq_mul_zero (hA hf) (hA hg) (by rwa [zero_add])
    (by rwa [fderiv_comp_add_right, zero_add]) (hadd.eventually hfg)
  refine ⟨fun z => q (z - p),
    hq.fun_comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p), ?_⟩
  filter_upwards [hsub.eventually h] with z hz
  simpa using hz

/-- `exists_differentiableOn_ne_zero_eq_mul_of_fderiv_ne_zero`, with the differentials assumed
nonzero only at the common zeros. -/
private theorem exists_eq_mul_of_fderiv_ne_zero_of_mem {W M : Set (Fin n → ℂ)} (hW : IsOpen W)
    {g₁ g₂ : (Fin n → ℂ) → ℂ} (h₁ : DifferentiableOn ℂ g₁ W) (h₂ : DifferentiableOn ℂ g₂ W)
    (hM₁ : ∀ z ∈ W, g₁ z = 0 ↔ z ∈ M) (hM₂ : ∀ z ∈ W, g₂ z = 0 ↔ z ∈ M)
    (hd₁ : ∀ z ∈ W, z ∈ M → fderiv ℂ g₁ z ≠ 0) (hd₂ : ∀ z ∈ W, z ∈ M → fderiv ℂ g₂ z ≠ 0) :
    ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧ (∀ z ∈ W, h z ≠ 0) ∧
      (∀ z ∈ W \ M, h z = g₁ z / g₂ z) ∧ ∀ z ∈ W, g₁ z = h z * g₂ z := by
  have hA₁ := analyticOnNhd_of_differentiableOn hW h₁
  have hA₂ := analyticOnNhd_of_differentiableOn hW h₂
  -- Near every point of `W` there is a holomorphic quotient `q p`.
  have hloc (p) (hp : p ∈ W) : ∃ q : (Fin n → ℂ) → ℂ, AnalyticAt ℂ q p ∧ g₁ =ᶠ[𝓝 p] q * g₂ := by
    by_cases hpM : p ∈ M
    · refine exists_eventuallyEq_mul (hA₁ p hp) (hA₂ p hp) ((hM₂ p hp).mpr hpM) (hd₂ p hp hpM) ?_
      filter_upwards [hW.mem_nhds hp] with z hz h0
      exact (hM₁ z hz).mpr ((hM₂ z hz).mp h0)
    · have h0 : g₂ p ≠ 0 := fun h => hpM ((hM₂ p hp).mp h)
      refine ⟨g₁ / g₂, (hA₁ p hp).div (hA₂ p hp) h0, ?_⟩
      filter_upwards [(hA₂ p hp).continuousAt.eventually_ne h0] with z hz
      exact (div_mul_cancel₀ _ hz).symm
  choose! q hq he using hloc
  -- The value of a quotient at a point does not depend on the quotient.
  have huniq {p z} (hz : z ∈ W) (hqz : DifferentiableAt ℂ (q p) z)
      (hez : g₁ =ᶠ[𝓝 z] q p * g₂) : q z z = q p z := by
    by_cases hzM : z ∈ M
    · have h0 := (hM₂ z hz).mpr hzM
      have hg := (hA₂ z hz).differentiableAt
      exact smul_left_injective ℂ (hd₂ z hz hzM)
        ((fderiv_eq_smul_of_eventuallyEq_mul (hq z hz).differentiableAt hg (he z hz) h0).symm.trans
          (fderiv_eq_smul_of_eventuallyEq_mul hqz hg hez h0))
    · exact mul_right_cancel₀ (fun h => hzM ((hM₂ z hz).mp h))
        ((he z hz).self_of_nhds.symm.trans hez.self_of_nhds)
  have hmul : ∀ z ∈ W, g₁ z = q z z * g₂ z := fun z hz => (he z hz).self_of_nhds
  refine ⟨fun z => q z z, fun p hp => ?_, fun z hz (h0 : q z z = 0) => ?_, fun z hz => ?_, hmul⟩
  · have h : (fun z => q z z) =ᶠ[𝓝 p] q p := by
      filter_upwards [hW.mem_nhds hp, (hq p hp).eventually_analyticAt,
        (he p hp).eventually_nhds] with z hz hqz hez
      exact huniq hz hqz.differentiableAt hez
    exact (h.differentiableAt_iff.mpr (hq p hp).differentiableAt).differentiableWithinAt
  · have hzM : z ∈ M := (hM₁ z hz).mp (by rw [hmul z hz, h0, zero_mul])
    apply hd₁ z hz hzM
    rw [fderiv_eq_smul_of_eventuallyEq_mul (hq z hz).differentiableAt (hA₂ z hz).differentiableAt
      (he z hz) ((hM₂ z hz).mpr hzM), h0]
    exact zero_smul ℂ (fderiv ℂ g₂ z)
  · exact eq_div_of_mul_eq (fun h => hz.2 ((hM₂ z hz.1).mp h)) (hmul z hz.1).symm

/-- **The quotient of two regular holomorphic equations for a hypersurface.** Let `W ⊆ ℂⁿ` be open,
let `M ⊆ ℂⁿ`, and let `g₁` and `g₂` be holomorphic on `W`. Suppose that `g₁` and `g₂` each vanish at
a point of `W` exactly when the point lies in `M`, and that their complex differentials are nonzero
at every point of `W`. Then there is a function `h`, holomorphic on `W` and nowhere zero there, with
`h = g₁ / g₂` on `W \ M` and `g₁ = h g₂` on all of `W`, common zeros included.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §4.6, Exercise 4.6.4,
p. 155) (not read; unverified)][lebl2026scv]. -/
theorem exists_differentiableOn_ne_zero_eq_mul_of_fderiv_ne_zero {W M : Set (Fin n → ℂ)}
    (hW : IsOpen W) {g₁ g₂ : (Fin n → ℂ) → ℂ} (h₁ : DifferentiableOn ℂ g₁ W)
    (h₂ : DifferentiableOn ℂ g₂ W) (hM₁ : ∀ z ∈ W, g₁ z = 0 ↔ z ∈ M)
    (hM₂ : ∀ z ∈ W, g₂ z = 0 ↔ z ∈ M) (hd₁ : ∀ z ∈ W, fderiv ℂ g₁ z ≠ 0)
    (hd₂ : ∀ z ∈ W, fderiv ℂ g₂ z ≠ 0) :
    ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h W ∧ (∀ z ∈ W, h z ≠ 0) ∧
      (∀ z ∈ W \ M, h z = g₁ z / g₂ z) ∧ ∀ z ∈ W, g₁ z = h z * g₂ z :=
  exists_eq_mul_of_fderiv_ne_zero_of_mem hW h₁ h₂ hM₁ hM₂ (fun z hz _ => hd₁ z hz)
    fun z hz _ => hd₂ z hz

end MathlibExt.SeveralComplexVariables
