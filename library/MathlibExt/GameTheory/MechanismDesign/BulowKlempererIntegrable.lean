/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfareIntegrable

@[expose] public section

/-! # Bulow–Klemperer for integrable densities

`BulowKlemperer` proves the Bulow–Klemperer theorem for a continuous density positive on
`[0, h]`. This file proves it in the independent private values setting of Bulow and Klemperer
(1996), Section II, and of Roughgarden (2013), Lecture 5, Section 1.3: i.i.d. values on a bounded
support `[a, b]` with `0 ≤ a < b` (bounded values, and every bidder serious: no value below the
seller's value `0`), with a density `f` that is integrable on `[a, b]`, positive almost
everywhere there and integrates to `1`. The density need not be continuous or bounded.
Regularity is asked of the almost-everywhere class of the virtual value: some `ψ`, nondecreasing
on the open interval `(a, b)`, equals `t - (1 - F t) / f t` almost everywhere on `[a, b]`; the
virtual value may be unbounded below near `a`, as for the density `2t` on `[0, 1]`. The
paper's strictly downward-sloping marginal revenue is the strictly increasing case; the theorem
here asserts only the weak inequality between expectations.

Not covered: a density whose zero set in `[a, b]` has positive Lebesgue measure (for example a
support with gaps), and the paper's general model with affiliated signals and common values.

## Main results

* `integral_sum_pay_le_integral_vickreyPrice_of_integrable`: the theorem against every
  admissible mechanism, for every number of bidders. With `a = 0` and a continuous positive
  density it contains `integral_sum_pay_le_integral_vickreyPrice`
  (`commonLaw_eq_densityLaw`).
* `integral_vickreyPrice_eq_of_integrable`: with at least two bidders the expected Vickrey price
  is the expected virtual value of the winner. Its proof uses that a bidder reporting the lowest
  value `a` almost surely loses, because the value law has no atoms.
* `integral_sum_pay_le_integral_sum_mul_of_integrable`: Myerson's revenue bound for the
  admissible class.

## References

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *Amer. Econ. Rev.* 86(1) (1996),
  180–194, Section II, assumptions (A.1)–(A.3), Theorems 1 and 2 and the Corollary.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 5,
  Section 1.3, and Lecture 6, Theorem 4.1.
-/

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

open MeasureTheory Set Filter
open SingleParameter (virtualValue interimAlloc interimPayment truthfulUtility
  IsIncentiveCompatibleOn densityLaw)

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The common value law of the bounded-density model is the density law on `[0, h]`, so the
theorems here apply to it with `a = 0`. -/
theorem commonLaw_eq_densityLaw (f : ℝ → ℝ) (h : ℝ) : commonLaw f h = densityLaw f 0 h := rfl

/-- **Myerson's revenue bound for an integrable density.** Let values be i.i.d. with a density
`f` that is integrable on `[a, b]`, `a < b`, positive almost everywhere there and integrates to
`1`, and let `ψ` equal the virtual value almost everywhere on `[a, b]`. Then every admissible
mechanism with legal reports `[a, b]` earns at most its expected `ψ`-surplus. -/
theorem integral_sum_pay_le_integral_sum_mul_of_integrable (hab : a < b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) {ψ : ℝ → ℝ}
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t) {m : ℕ}
    {p x : (Fin m → ℝ) → Fin m → ℝ} (hA : IsAdmissible (densityLaw f a b) a b m p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin m => densityLaw f a b) ≤
      ∫ t, ∑ i, ψ (t i) * p t i ∂(Measure.pi fun _ : Fin m => densityLaw f a b) := by
  have key := SingleParameter.integral_sum_payment_eq_of_integrable hab hfi hf0 hf1 hψ
    hA.measurable_alloc hA.alloc_mem hA.integrable_pay hA.integrable_pay_update
    hA.isIncentiveCompatibleOn
  have hU : 0 ≤ ∑ i, truthfulUtility
      (interimAlloc (Measure.pi fun _ : Fin m => densityLaw f a b) p i)
      (interimPayment (Measure.pi fun _ : Fin m => densityLaw f a b) x i) a :=
    Finset.sum_nonneg fun i _ => hA.utility_nonneg i a ⟨le_rfl, hab.le⟩
  linarith

section VickreyRevenue

open QuasilinearMechanism (vickrey)

/-- **Revenue of the Vickrey auction for an integrable density.** Let there be at least two
bidders with values i.i.d. with a density `f` that is integrable on `[a, b]`, `0 ≤ a < b`,
positive almost everywhere there and integrates to `1`, and let `ψ` equal the virtual value
almost everywhere on `[a, b]`. Then the expected Vickrey price is the expected `ψ` of the
winner's value. -/
theorem integral_vickreyPrice_eq_of_integrable (ha : 0 ≤ a) (hab : a < b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) {ψ : ℝ → ℝ}
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t) {m : ℕ}
    [Nonempty (Fin m)] (hm : 2 ≤ m) :
    ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin m => densityLaw f a b) =
      ∫ t, ψ (t (vickreyWinner t)) ∂(Measure.pi fun _ : Fin m => densityLaw f a b) := by
  set μ := Measure.pi fun _ : Fin m => densityLaw f a b with hμ
  have hf0' : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ f t := hf0.mono fun _ h => h.le
  have := SingleParameter.isProbabilityMeasure_densityLaw hab.le hfi hf0' hf1
  have hIoc : ∀ᵐ s ∂(densityLaw f a b), s ∈ Ioc a b := by
    have hne : ∀ᵐ s ∂(densityLaw f a b), s ≠ a := by
      refine ae_iff.mpr ?_
      simpa using SingleParameter.densityLaw_singleton (f := f) (a := a) (b := b) a
    filter_upwards [SingleParameter.ae_densityLaw_mem_Icc, hne] with s hs hsa
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), hs.2⟩
  have hsupp : ∀ᵐ t ∂μ, ∀ j, t j ∈ Ioc a b := ae_forall_mem _ hIoc
  have hA := isAdmissible_vickrey (m := m) (densityLaw f a b) ha
    SingleParameter.ae_densityLaw_mem_Icc
  have key := SingleParameter.integral_sum_payment_eq_of_integrable hab hfi hf0 hf1 hψ
    hA.measurable_alloc hA.alloc_mem hA.integrable_pay hA.integrable_pay_update
    hA.isIncentiveCompatibleOn
  -- A bidder reporting the lowest value `a` almost surely loses: each opponent's value exceeds
  -- `a` almost surely, since the law has no atoms. (The all-`a` profile still has a winner.)
  have hlow : ∀ i, ∀ᵐ t ∂μ, (vickrey m).alloc (Function.update t i a) i = 0 ∧
      (vickrey m).pay (Function.update t i a) i = 0 := by
    intro i
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    obtain ⟨j, hj⟩ := exists_ne i
    filter_upwards [hsupp] with t ht
    have hw : vickreyWinner (Function.update t i a) ≠ i := by
      intro hw
      have h1 := vickreyWinner_max (Function.update t i a) j
      rw [hw, Function.update_self, Function.update_of_ne hj] at h1
      exact absurd (ht j).1 (not_lt.2 h1)
    rw [vickrey_alloc_apply, vickrey_pay_apply]
    exact ⟨ite_eq_right hw, ite_eq_right hw⟩
  have hU : ∑ i, truthfulUtility (interimAlloc μ (vickrey m).alloc i)
      (interimPayment μ (vickrey m).pay i) a = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold truthfulUtility interimAlloc interimPayment
    rw [integral_eq_zero_of_ae ((hlow i).mono fun _ h => h.1),
      integral_eq_zero_of_ae ((hlow i).mono fun _ h => h.2)]
    ring
  calc ∫ t, vickreyPrice t ∂μ = ∫ t, ∑ i, (vickrey m).pay t i ∂μ := by
        simp_rw [sum_vickrey_pay]
    _ = ∫ t, ∑ i, ψ (t i) * (vickrey m).alloc t i ∂μ := by rw [key, hU, sub_zero]
    _ = ∫ t, ψ (t (vickreyWinner t)) ∂μ := by simp_rw [sum_mul_vickrey_alloc]

end VickreyRevenue

/-- **The Bulow–Klemperer theorem for integrable densities.** Let values be i.i.d. with a
density `f` that is integrable on `[a, b]`, `0 ≤ a < b`, positive almost everywhere there and
integrates to `1`, and let the distribution be regular in the almost-everywhere sense: some
`ψ`, nondecreasing on the open interval `(a, b)`, equals the virtual value
`t - (1 - F t) / f t` almost everywhere on `[a, b]`. Then for every number `n` of bidders and
every admissible mechanism `(p, x)` for `n` bidders with legal reports `[a, b]`, the expected
revenue of the no-reserve Vickrey auction with `n + 1` bidders is at least the expected revenue
of `(p, x)` with `n` bidders. No continuity or boundedness of the density is assumed, and the
virtual value may be unbounded below near `a`. -/
theorem integral_sum_pay_le_integral_vickreyPrice_of_integrable (ha : 0 ≤ a) (hab : a < b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) {ψ : ℝ → ℝ} (hreg : MonotoneOn ψ (Ioo a b))
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t) {n : ℕ}
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsAdmissible (densityLaw f a b) a b n p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin n => densityLaw f a b) ≤
      ∫ t, vickreyPrice t ∂(Measure.pi fun _ : Fin (n + 1) => densityLaw f a b) := by
  have hf0' : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ f t := hf0.mono fun _ h => h.le
  have := SingleParameter.isProbabilityMeasure_densityLaw hab.le hfi hf0' hf1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    simp only [vickreyPrice_fin_one, integral_zero, le_refl]
  -- the law is carried by the open interval: it has no atoms at the endpoints
  have hIoo : ∀ᵐ s ∂(densityLaw f a b), s ∈ Ioo a b := by
    have hna : ∀ᵐ s ∂(densityLaw f a b), s ≠ a := by
      refine ae_iff.mpr ?_
      simpa using SingleParameter.densityLaw_singleton (f := f) (a := a) (b := b) a
    have hnb : ∀ᵐ s ∂(densityLaw f a b), s ≠ b := by
      refine ae_iff.mpr ?_
      simpa using SingleParameter.densityLaw_singleton (f := f) (a := a) (b := b) b
    filter_upwards [SingleParameter.ae_densityLaw_mem_Icc, hna, hnb] with s hs hsa hsb
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hsb⟩
  exact integral_sum_pay_le_of_revenue_bounds (densityLaw f a b) ha hreg hIoo
    (SingleParameter.integrable_of_ae_eq_virtualValue hab.le hfi hf0 hf1 hψ)
    (fun _ _ hA => integral_sum_pay_le_integral_sum_mul_of_integrable hab hfi hf0 hf1 hψ hA)
    (integral_vickreyPrice_eq_of_integrable ha hab hfi hf0 hf1 hψ (by omega)) hM

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
