/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.InformationTheory.ConditionalMutualInformation
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Conditioning a product distribution with side information

Pinsker bounds the squared distances by marginal log likelihoods. Exponentiating their
sum gives a product that can be integrated against the original, conditionally independent
coordinates. Only side-information values in the support of the conditioned law contribute.

## References

* [T. Holenstein, *Parallel Repetition: Simplification and the No-Signaling Case*
  (equation (2.2), Lemmas 4.1–4.2 and Corollary 4.3)][holenstein2009parallel].
-/

namespace InformationTheory

open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open MathlibExt.InformationTheory.MeasurePinsker (ofReal_two_mul_totalVariationDist_sq_le_klDiv)
open MeasureTheory
open scoped ENNReal

-- Real atom masses keep all the finite likelihood calculations in one field.
private noncomputable abbrev mass {α : Type*} (p : PMF α) (x : α) := (p x).toReal

-- A finite law has unit total real mass: none of its atoms can be infinite.
private lemma mass_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ x, mass p x = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x),
    ← tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one]

-- Forgetting the event indicator after conditioning can increase any atom by at most 1/w.
private lemma condition_domination {α : Type*} [Finite α] (P : PMF (α × Bool))
    (h : ∃ a ∈ {a : α × Bool | a.2 = true}, a ∈ P.support) :
    let w := mass (P.map Prod.snd) true
    let Q := (P.filter {a | a.2 = true} h).map Prod.fst
    0 < w ∧ ∀ x, w * mass Q x ≤ mass (P.map Prod.fst) x := by
  classical
  let := Fintype.ofFinite α
  let W := {a : α × Bool | a.2 = true}
  have hw : (P.map Prod.snd) true ≠ 0 := by
    obtain ⟨a, ha, hP⟩ := h
    exact (PMF.mem_support_iff _ _).mp (PMF.mem_support_map_iff _ _ _ |>.mpr ⟨a, hP, ha⟩)
  refine ⟨ENNReal.toReal_pos hw (PMF.apply_ne_top _ _), fun x ↦ ?_⟩
  have hQ : ((P.filter W h).map Prod.fst) x = P (x, true) * ((P.map Prod.snd) true)⁻¹ := by
    simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.filter_apply, W,
      Set.indicator_apply]
  change ((P.map Prod.snd) true).toReal * (((P.filter W h).map Prod.fst) x).toReal ≤ _
  rw [hQ, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_left_comm,
    mul_inv_cancel₀ (ENNReal.toReal_pos hw (PMF.apply_ne_top _ _)).ne', mul_one]
  exact toReal_le_map_apply P Prod.fst (x, true)

-- Pinsker for an observation, expressed as an expectation on the original sample space.
private lemma observed_pinsker {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Q : PMF α) (f : α → β) (R : PMF β)
    (hR : ∀ x, 0 < mass Q x → 0 < mass R (f x)) :
    (totalVariationDist (Q.map f).toMeasure R.toMeasure) ^ 2 * Real.log 2 ≤
      ∑ x, mass Q x * Real.log (mass (Q.map f) (f x) / mass R (f x)) := by
  let := Fintype.ofFinite β
  have hac (b) (hb : R b = 0) : (Q.map f) b = 0 := by
    by_contra h
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff f Q b).mp ((PMF.mem_support_iff _ _).mpr h)
    have := hR x (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (Q.apply_ne_top x))
    simp [mass, hb] at this
  have h := ENNReal.toReal_mono (klDiv_ne_top (toMeasure_absolutelyContinuous hac)
    Integrable.of_finite) (ofReal_two_mul_totalVariationDist_sq_le_klDiv (Q.map f).toMeasure
      R.toMeasure)
  rw [ENNReal.toReal_ofReal (by positivity), toReal_klDiv_toMeasure hac] at h
  rw [sum_toReal_mul_comp Q f (fun b ↦ Real.log (mass (Q.map f) b / mass R b))]
  refine le_trans ?_ h
  rw [mul_comm]
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

-- Jensen turns a bound on the mean product of likelihood ratios into an additive budget.
private lemma likelihood_budget {α β ι : Type*} [Fintype α] [Finite β] [Fintype ι]
    [MeasurableSpace β] [MeasurableSingletonClass β] (Q : PMF α) (f : ι → α → β)
    (R : ι → PMF β) (hR : ∀ x, 0 < mass Q x → ∀ j, 0 < mass (R j) (f j x))
    {C : ℝ} (hC : 0 < C)
    (hbudget : ∑ x, mass Q x * ∏ j, (mass (Q.map (f j)) (f j x) / mass (R j) (f j x)) ≤ C) :
    ∑ j, (totalVariationDist (Q.map (f j)).toMeasure (R j).toMeasure) ^ 2 ≤ Real.logb 2 C := by
  let r j x := mass (Q.map (f j)) (f j x) / mass (R j) (f j x)
  let F x := ∑ j, Real.log (r j x)
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := mass Q) (p := F)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (mass_sum Q) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hexp : ∑ x, mass Q x * Real.exp (F x) = ∑ x, mass Q x * ∏ j, r j x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (ENNReal.toReal_nonneg : 0 ≤ mass Q x).eq_or_lt with hz | hx
    · simp [← hz]
    simp only [F, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (div_pos
      (hx.trans_le (toReal_le_map_apply Q (f j) x)) (hR x hx j))
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), Finset.sum_mul]
  calc
    _ ≤ ∑ j, ∑ x, mass Q x * Real.log (r j x) :=
      Finset.sum_le_sum fun j _ ↦ observed_pinsker Q (f j) (R j) (fun x hx ↦ hR x hx j)
    _ = ∑ x, mass Q x * F x := by rw [Finset.sum_comm]; simp only [F, Finset.mul_sum]
    _ ≤ Real.log C := (Real.le_log_iff_exp_le hC).mpr ((hJ.trans_eq hexp).trans hbudget)

-- Cancel the reference product in a pointwise domination bound, including zero factors.
private lemma mul_prod_ratio_le {ι : Type*} [Fintype ι] {q b : ℝ} (n d : ι → ℝ)
    (hb : 0 ≤ b) (hn : ∀ j, 0 ≤ n j) (hd : ∀ j, 0 ≤ d j) (h : q ≤ b * ∏ j, d j) :
    q * ∏ j, (n j / d j) ≤ b * ∏ j, n j := by
  rw [Finset.prod_div_distrib]
  have hN := Finset.prod_nonneg (s := Finset.univ) (fun j _ ↦ hn j)
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun j _ ↦ hd j)).eq_or_lt with hz | hD
  · simpa [← hz] using mul_nonneg hb hN
  · rw [← mul_div_assoc, div_le_iff₀ hD]
    calc q * ∏ j, n j ≤ (b * ∏ j, d j) * ∏ j, n j := mul_le_mul_of_nonneg_right h hN
         _ = _ := by ring

-- With no side information the product of the observed marginals has total mass one.
private lemma product_budget {U : Type*} [Finite U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {k : ℕ} (Q : PMF (Fin k → U)) (p : Fin k → PMF U)
    {w : ℝ} (hw : 0 < w) (hdom : ∀ u, w * mass Q u ≤ ∏ j, mass (p j) (u j)) :
    ∑ j, (totalVariationDist (Q.map fun u ↦ u j).toMeasure (p j).toMeasure) ^ 2 ≤
      Real.logb 2 (1 / w) := by
  classical
  let := Fintype.ofFinite U
  let f (j : Fin k) (u : Fin k → U) := u j
  refine likelihood_budget Q f p ?_ (one_div_pos.mpr hw) ?_
  · intro u hu j
    have hpos := (mul_pos hw hu).trans_le (hdom u)
    exact lt_of_le_of_ne ENNReal.toReal_nonneg
      ((Finset.prod_ne_zero_iff.mp hpos.ne' j (Finset.mem_univ j)).symm)
  rw [le_div_iff₀ hw, mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ u : Fin k → U, ∏ j, mass (Q.map (f j)) (u j) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← mul_assoc]
      simpa only [one_mul] using mul_prod_ratio_le (b := 1) (fun j ↦ mass (Q.map (f j)) (u j))
        (fun j ↦ mass (p j) (u j)) zero_le_one (fun _ ↦ ENNReal.toReal_nonneg)
        (fun _ ↦ ENNReal.toReal_nonneg) (by simpa only [one_mul] using hdom u)
    _ = 1 := by rw [← Fintype.prod_sum]; simp only [mass_sum, Finset.prod_const_one]

-- Resampling fixes both outside coordinates, so its mass factors at each triple.
private lemma resample_mass {T U V : Type*} [Finite T] [Finite U] [Finite V]
    (q : PMF (T × V)) (r : T → PMF U) (t : T) (z : U) (v : V) :
    mass (q.bind fun tv ↦ (r tv.1).map fun y ↦ (tv.1, y, tv.2)) (t, z, v) =
      mass q (t, v) * mass (r t) z := by
  classical
  let := Fintype.ofFinite T
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  simp [mass, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, mul_ite, ENNReal.toReal_mul]

-- Summing out the middle coordinate gives the mass of the conditioning fiber.
private lemma sum_middle_mass {T U V : Type*} [Finite T] [Fintype U] [Finite V]
    (A : PMF (T × U × V)) (t : T) (v : V) :
    ∑ z, mass A (t, z, v) = mass (A.map fun a ↦ (a.1, a.2.2)) (t, v) := by
  classical
  let := Fintype.ofFinite T
  let := Fintype.ofFinite V
  rw [← ENNReal.toReal_sum (fun z _ ↦ A.apply_ne_top (t, z, v))]
  congr 1
  simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel]

-- A product of conditional marginals has mass at most one in each (t,v) fiber. Counting
-- just the active values of v leaves the cardinality of their support, not of the alphabet.
private lemma sum_fiber_products {T U V : Type*} [Fintype T] [Fintype U] [Fintype V]
    {k : ℕ} (p : PMF T) (S : Set V) [DecidablePred (· ∈ S)] (n : T → V → Fin k → U → ℝ)
    (hn : ∀ t v j z, 0 ≤ n t v j z) (hs : ∀ t v j, ∑ z, n t v j z ≤ 1) :
    ∑ x : T × (Fin k → U) × V,
      (if x.2.2 ∈ S then mass p x.1 * ∏ j, n x.1 x.2.2 j (x.2.1 j) else 0) ≤ S.ncard := by
  classical
  have hf (t : T) (v : V) : (∑ u : Fin k → U, ∏ j, n t v j (u j)) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun j _ ↦ Finset.sum_nonneg fun z _ ↦ hn t v j z)
      (fun j _ ↦ hs t v j)
  have hc : ∑ v : V, (if v ∈ S then (1 : ℝ) else 0) = S.ncard := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext v
    simp
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ t, mass p t * ∑ v : V, (if v ∈ S then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · simp only [ite_eq_left hv, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hf t v) ENNReal.toReal_nonneg
      · simp [hv]
    _ = S.ncard := by rw [hc, ← Finset.sum_mul, mass_sum, one_mul]

-- On a positive (t,v) fiber the observed/reference likelihood ratio is the ratio of the
-- two coordinate laws given this fiber. On a null fiber the normalized masses sum to zero.
private lemma side_budget {T U V : Type*} [Finite T] [Finite U] [Finite V]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace U]
    [MeasurableSingletonClass U] [MeasurableSpace V] [MeasurableSingletonClass V]
    {k : ℕ} (Q : PMF (T × (Fin k → U) × V)) (p : PMF T) (K : T → Fin k → PMF U)
    {w : ℝ} (hw : 0 < w) (hdom : ∀ t u v, w * mass Q (t, u, v) ≤
      mass p t * ∏ j, mass (K t j) (u j)) :
    let TV := Q.map fun a ↦ (a.1, a.2.2)
    let S := (Q.map fun a ↦ a.2.2).support
    ∑ j, (totalVariationDist (Q.map fun a ↦ (a.1, a.2.1 j, a.2.2)).toMeasure
      (TV.bind fun tv ↦ (K tv.1 j).map fun z ↦ (tv.1, z, tv.2)).toMeasure) ^ 2 ≤
        Real.logb 2 (S.ncard / w) := by
  classical
  let := Fintype.ofFinite T
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  intro TV S
  let f (j : Fin k) (a : T × (Fin k → U) × V) := (a.1, a.2.1 j, a.2.2)
  let R (j : Fin k) := TV.bind fun tv ↦ (K tv.1 j).map fun z ↦ (tv.1, z, tv.2)
  let n t v j z := mass (Q.map (f j)) (t, z, v) / mass TV (t, v)
  have hn t v j z : 0 ≤ n t v j z := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hs t v j : ∑ z, n t v j z ≤ 1 := by
    simp only [n, ← Finset.sum_div, sum_middle_mass, PMF.map_comp]
    change mass TV (t, v) / mass TV (t, v) ≤ 1
    exact div_self_le_one _
  have hcard : 0 < (S.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (s := S)).2 (PMF.support_nonempty _)
  have hR j t z v : mass (R j) (t, z, v) = mass TV (t, v) * mass (K t j) z :=
    resample_mass TV (fun t ↦ K t j) t z v
  refine likelihood_budget Q f R ?_ (div_pos hcard hw) ?_
  · rintro ⟨t, u, v⟩ hx j
    have hp := (mul_pos hw hx).trans_le (hdom t u v)
    have hd := right_ne_zero_of_mul hp.ne'
    rw [hR]
    apply mul_pos
    · exact hx.trans_le (toReal_le_map_apply Q (fun a ↦ (a.1, a.2.2)) (t, u, v))
    · exact lt_of_le_of_ne ENNReal.toReal_nonneg
        ((Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ j)).symm)
  rw [le_div_iff₀ hw, mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (sum_fiber_products p S n hn hs)
  rintro ⟨t, u, v⟩ _
  by_cases hv : v ∈ S
  · simp only [f, hR, ← div_div, ite_eq_left hv, ← mul_assoc]
    exact mul_prod_ratio_le (fun j ↦ n t v j (u j)) (fun j ↦ mass (K t j) (u j))
      ENNReal.toReal_nonneg (fun j ↦ hn t v j _) (fun _ ↦ ENNReal.toReal_nonneg) (hdom t u v)
  · have hz : Q (t, u, v) = 0 := by
      by_contra h
      exact hv ((PMF.mem_support_map_iff _ _ _).mpr
        ⟨(t, u, v), (PMF.mem_support_iff _ _).mpr h, rfl⟩)
    simp [hv, mass, hz]

-- The event indicator is part of the joint law. In particular, the event need not be
-- determined by the observations; dropping the indicator recovers their original law.
-- The published statement retains the three Fintype binders of the wanted declaration.
set_option linter.unusedFintypeInType false in
/-- **Holenstein's conditioning lemma.** Given $T=t$, let $U_1,\ldots,U_k$ be independent,
with arbitrary side information $V$. Condition on an event $W$ of positive probability $w$.
Sum over $j$ the statistical distance between the conditional triple $(T,U_j,V)$ and the law
obtained by drawing $(T,V)$ conditionally and sampling $U_j$ afresh given $T$. This is at most
$\sqrt{k}\sqrt{\log_2|V^*|+\log_2(1/w)}$, where $V^*$ is the conditional support.
For a product marginal without side information, $w$ is at most $2^{-\sum_j\delta_j^2}$,
where $\delta_j$ compares the conditional and original $j$th marginal.

Source: T. Holenstein, [*Parallel Repetition: Simplifications and the No-Signaling
Case*](https://theoryofcomputing.org/articles/v005a008/),
Theory of Computing 5 (2009), equation (2.2), Lemmas 4.1–4.2 and Corollary 4.3. -/
public theorem holenstein_conditioning_with_side_information {T U V : Type*}
    [Fintype T] [Fintype U] [Fintype V] [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (k : ℕ) :
    (∀ (p : PMF T) (K : T → Fin k → PMF U) (L : T → (Fin k → U) → PMF V)
      (P : PMF ((T × (Fin k → U) × V) × Bool)),
      (∀ t u v, P.map Prod.fst (t, u, v) = p t * (∏ i, K t i (u i)) * L t u v) →
      let W := {a : (T × (Fin k → U) × V) × Bool | a.2 = true}
      ∀ hW : ∃ a ∈ W, a ∈ P.support,
      let Q := (P.filter W hW).map Prod.fst
      let w := ((P.map Prod.snd) true).toReal
      let Vstar := ((Q.map fun a => a.2.2).support).ncard
      let TV := Q.map fun a => (a.1, a.2.2)
      let δ := fun j : Fin k => totalVariationDist
        (Q.map fun a => (a.1, a.2.1 j, a.2.2)).toMeasure
        (TV.bind fun tv => (K tv.1 j).map fun u => (tv.1, u, tv.2)).toMeasure
      (∑ j, δ j) ≤ Real.sqrt k * Real.sqrt (Real.logb 2 Vstar + Real.logb 2 (1 / w))) ∧
    (∀ (p : Fin k → PMF U) (P : PMF ((Fin k → U) × Bool)),
      (∀ u, P.map Prod.fst u = ∏ j, p j (u j)) →
      let W := {a : (Fin k → U) × Bool | a.2 = true}
      ∀ hW : ∃ a ∈ W, a ∈ P.support,
      let Q := (P.filter W hW).map Prod.fst
      let w := ((P.map Prod.snd) true).toReal
      let S := ∑ j, (totalVariationDist (Q.map fun u => u j).toMeasure (p j).toMeasure) ^ 2
      w ≤ (2 : ℝ) ^ (-S)) := by
  classical
  constructor
  · intro p K L P hfactor W hW Q w Vstar TV δ
    obtain ⟨hw, hQ⟩ := condition_domination P hW
    have hdom t u v : w * mass Q (t, u, v) ≤ mass p t * ∏ j, mass (K t j) (u j) := by
      refine (hQ (t, u, v)).trans ?_
      simp only [mass, hfactor, ENNReal.toReal_mul, ENNReal.toReal_prod]
      exact mul_le_of_le_one_right (by positivity)
        (ENNReal.toReal_le_coe_of_le_coe (b := 1) ((L t u).coe_le_one v))
    have hsum : ∑ j, δ j ^ 2 ≤ Real.logb 2 (Vstar / w) := side_budget Q p K hw hdom
    have hV : 0 < (Vstar : ℝ) := by
      exact_mod_cast (Set.ncard_pos (s := (Q.map fun a ↦ a.2.2).support)).2 (PMF.support_nonempty _)
    rw [Real.logb_div hV.ne' hw.ne'] at hsum
    rw [one_div, Real.logb_inv, ← sub_eq_add_neg, ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    calc
      (∑ j, δ j) ^ 2 ≤ (k : ℝ) * ∑ j, δ j ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := δ)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  · intro p P hfactor W hW Q w S
    obtain ⟨hw, hQ⟩ := condition_domination P hW
    have hdom u : w * mass Q u ≤ ∏ j, mass (p j) (u j) := by
      simpa only [mass, hfactor, ENNReal.toReal_prod] using hQ u
    have hsum : S ≤ Real.logb 2 (1 / w) := product_budget Q p hw hdom
    rw [one_div, Real.logb_inv] at hsum
    exact (Real.logb_le_iff_le_rpow one_lt_two hw).mp (by linarith)

end InformationTheory
