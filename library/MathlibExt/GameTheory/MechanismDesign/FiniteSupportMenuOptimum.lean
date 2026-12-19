/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuRevenue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite-support optimal menu attainment for one additive buyer

`Menu.exists_compress_of_ae_mem` in `MenuSizeRevenue` compresses any *given* realized menu on a
finite carrier `S` of size `K` to at most `K` non-outside offers of equal revenue, and
`FiniteSupportMenuRevenue` identifies the full-domain `MeasurableSellingMechanism` revenue suprema
with `menuRevenue μ S.card`, without proving that an optimal menu or optimal selling mechanism
exists. Here we prove attainment:

1. **Compact finite-dimensional maximum on `S` (`exists_isGreatest_supportRevenue`).** On `↥S`,
   incentive-compatible, individually rational tuples `(alloc, pay)` over item marginals in
   `[0, 1]` (`additiveValue`) with nonnegative payments bounded by `bundleValue` form a nonempty
   closed subset of the compact coordinate box, so the continuous linear `w`-weighted sum of
   payments (`supportRevenue`, which equals expected revenue when the weights on `S` sum to `1`)
   attains its maximum on that feasible subset; shifting any tuple with negative minimum payment up
   by `-min pay` preserves incentive compatibility and individual rationality on `S` while weakly
   raising `supportRevenue`, so the same maximum holds over all signed transfers on `S`. (Global
   zero-extension of an arbitrary on-`S` tuple need not be incentive compatible off `S`, so the
   support-restricted program is distinct from `MeasurableSellingMechanism`.)
2. **Strictly-paid menu attainment and full-domain composition (`exists_optimal_menu_card_le`,
   `exists_optimal_menu_of_ae_mem`, `exists_optimal_menu_finiteSupport`).** Realizing the finite
   maximizer's nonnegative entries as a seller-favored menu and filtering to strictly positive-price
   chosen entries (`paidChosenOffers`) yields a menu `M⋆` of at most `S.card` strictly paid offers
   that attains `IsGreatest` over all finite menus of any size and, composed with
   `FiniteSupportMenuRevenue`, attains `IsGreatest` of both `positiveRevenue` and signed
   `expectedRevenue` over all full-domain `MeasurableSellingMechanism (additiveValue)`. Moreover,
   restricting any optimal menu `M` to its `S`-chosen non-outside entries (`chosenOffers M S`)
   keeps at most `S.card` entries, preserves utilities on `S`, and attains the same optimal revenue.

Scope limits: the bound `S.card` depends on the support of the distribution and does not settle
uniform or polynomial menu-size approximation across general product laws (Babaioff, Gonczarowski,
and Nisan 2022, Open Problem 1.6). Seller-favorable tie-breaking (`IsChoice`) is also required to
prevent revenue loss at indifferences.

## References

* M. Babaioff, Y. A. Gonczarowski, and N. Nisan, *The Menu-Size Complexity of Revenue
  Approximation*, Games and Economic Behavior 134 (2022), 281-307 (arXiv:1604.06580v4).
* S. Hart and N. Nisan, *Selling Multiple Correlated Goods: Revenue Maximization and Menu-Size
  Complexity*, Journal of Economic Theory 183 (2019), 991-1029.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

section MeasureOnly

variable {ι : Type*}

/-! ### Finite-support valuation measures -/

/-- The discrete measure on `Valuation ι` assigning weight `w v` to each atom `v ∈ S`. -/
@[expose] noncomputable def finiteSupportLaw (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0) :
    Measure (Valuation ι) :=
  ∑ v ∈ S, (w v : ℝ≥0∞) • Measure.dirac v

/-- Weights summing to `1` over `S` witness that the carrier `S` is nonempty. -/
theorem nonempty_of_sum_eq_one {S : Finset (Valuation ι)} {w : Valuation ι → ℝ≥0}
    (hw1 : ∑ v ∈ S, w v = 1) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  simp at hw1

variable [Countable ι]

/-- Lebesgue integral against `finiteSupportLaw S w` reduces to a finite weighted sum. -/
theorem lintegral_finiteSupportLaw (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0)
    (f : Valuation ι → ℝ≥0∞) :
    ∫⁻ v, f v ∂finiteSupportLaw S w = ∑ v ∈ S, (w v : ℝ≥0∞) * f v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finiteSupportLaw]
  | @insert a s ha ih =>
    rw [finiteSupportLaw, Finset.sum_insert ha, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Finset.sum_insert ha, ← ih]
    rfl

/-- When weights on `S` sum to `1`, `finiteSupportLaw S w` is a probability measure. -/
theorem isProbabilityMeasure_finiteSupportLaw {S : Finset (Valuation ι)}
    {w : Valuation ι → ℝ≥0} (hw1 : ∑ v ∈ S, w v = 1) :
    IsProbabilityMeasure (finiteSupportLaw S w) := by
  constructor
  have h := lintegral_finiteSupportLaw S w (fun _ => 1)
  simpa only [lintegral_const, one_mul, mul_one, ← ENNReal.ofNNReal_finsetSum, hw1,
    ENNReal.coe_one] using h

/-- Positive weight on `v ∈ S` gives positive singleton mass under `finiteSupportLaw S w`. -/
theorem finiteSupportLaw_singleton_pos {S : Finset (Valuation ι)} {w : Valuation ι → ℝ≥0}
    {v : Valuation ι} (hv : v ∈ S) (hw : 0 < w v) :
    0 < finiteSupportLaw S w {v} := by
  classical
  rw [← lintegral_indicator_one (MeasurableSet.singleton v), lintegral_finiteSupportLaw]
  have hle : (w v : ℝ≥0∞) * ({v} : Set (Valuation ι)).indicator 1 v ≤
      ∑ u ∈ S, (w u : ℝ≥0∞) * ({v} : Set (Valuation ι)).indicator 1 u :=
    Finset.single_le_sum (f := fun u => (w u : ℝ≥0∞) * ({v} : Set (Valuation ι)).indicator 1 u)
      (fun _ _ => zero_le) hv
  have hpos : (0 : ℝ≥0∞) < (w v : ℝ≥0∞) * ({v} : Set (Valuation ι)).indicator 1 v := by
    simp [hw]
  exact hpos.trans_le hle

/-- `finiteSupportLaw S w` is concentrated on `S`. -/
theorem ae_mem_finiteSupportLaw (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0) :
    ∀ᵐ v ∂finiteSupportLaw S w, v ∈ S := by
  rw [ae_iff]
  change finiteSupportLaw S w (S : Set (Valuation ι))ᶜ = 0
  rw [← lintegral_indicator_one S.finite_toSet.measurableSet.compl, lintegral_finiteSupportLaw]
  refine Finset.sum_eq_zero fun v hv => ?_
  simp [hv]

end MeasureOnly

variable {ι : Type*} [Fintype ι]

/-- Menu revenue under `finiteSupportLaw S w` is the finite weighted sum of selected prices. -/
theorem Menu.revenue_finiteSupportLaw (M : Menu ι) (S : Finset (Valuation ι))
    (w : Valuation ι → ℝ≥0) :
    M.revenue (finiteSupportLaw S w) =
      ↑(∑ v ∈ S, w v * price (M.select v) : ℝ≥0) := by
  rw [Menu.revenue, lintegral_finiteSupportLaw, ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_congr rfl fun v _ => (ENNReal.coe_mul _ _).symm

/-! ### Compact finite-dimensional IC/IR program on `S` -/

/-- Support-restricted incentive compatibility and individual rationality on `↥S` over item
marginals in `[0, 1]` (`additiveValue`), allowing signed real transfers `pay : ↥S → ℝ`. -/
@[expose] def IsSupportICIR (S : Finset (Valuation ι))
    (alloc : ↥S → ι → Set.Icc (0 : ℝ) 1) (pay : ↥S → ℝ) : Prop :=
  (∀ x y : ↥S, additiveValue x.1 (alloc y) - pay y ≤ additiveValue x.1 (alloc x) - pay x) ∧
    (∀ x : ↥S, 0 ≤ additiveValue x.1 (alloc x) - pay x)

/-- The `w`-weighted sum of payments `∑ x : ↥S, (w x.1 : ℝ) * pay x` of a support tuple on `S`;
this equals expected seller revenue when the weights on `S` sum to `1`. -/
@[expose] noncomputable def supportRevenue (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0)
    (pay : ↥S → ℝ) : ℝ := by
  classical
  exact ∑ x : ↥S, (w x.1 : ℝ) * pay x

/-- Individual rationality and `[0, 1]` marginals cap every supported type's transfer at its
grand-bundle value. -/
theorem payment_le_bundleValue_of_isSupportICIR {S : Finset (Valuation ι)}
    {alloc : ↥S → ι → Set.Icc (0 : ℝ) 1} {pay : ↥S → ℝ}
    (h : IsSupportICIR S alloc pay) (x : ↥S) :
    pay x ≤ (bundleValue x.1 : ℝ) := by
  have hir := h.2 x
  have h1 : additiveValue x.1 (alloc x) ≤ ∑ i, 1 * (x.1 i : ℝ) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (alloc x i).2.2 (NNReal.coe_nonneg _)
  simp only [one_mul, bundleValue, NNReal.coe_sum] at h1 ⊢
  linarith

private theorem additiveValue_nonneg' (v : Valuation ι) (a : ι → Set.Icc (0 : ℝ) 1) :
    0 ≤ additiveValue v a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (a i).2.1 (NNReal.coe_nonneg _)

/-- Uniformly shifting a support tuple whose minimum transfer is negative up to minimum `0`
preserves `IsSupportICIR` and weakly increases every coordinate's payment (hence `supportRevenue`).
-/
private theorem exists_nonneg_ge_of_isSupportICIR {S : Finset (Valuation ι)}
    {alloc : ↥S → ι → Set.Icc (0 : ℝ) 1} {pay : ↥S → ℝ}
    (h : IsSupportICIR S alloc pay) :
    ∃ pay' : ↥S → ℝ,
      IsSupportICIR S alloc pay' ∧ (∀ x : ↥S, 0 ≤ pay' x) ∧ (∀ x : ↥S, pay x ≤ pay' x) := by
  classical
  by_cases hne : Nonempty ↥S
  · have := hne
    obtain ⟨x0, _, hx0⟩ := Finset.exists_min_image Finset.univ pay Finset.univ_nonempty
    by_cases hmin : 0 ≤ pay x0
    · exact ⟨pay, h, fun x => hmin.trans (hx0 x (Finset.mem_univ x)), fun _ => le_rfl⟩
    · have _hlt : pay x0 < 0 := lt_of_not_ge hmin
      let pay' : ↥S → ℝ := fun x => pay x - pay x0
      refine ⟨pay', ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x y
        have hic := h.1 x y
        dsimp only [pay']
        linarith
      · intro x
        have hic := h.1 x x0
        have hv0 := additiveValue_nonneg' x.1 (alloc x0)
        dsimp only [pay']
        linarith
      · intro x
        have hle := hx0 x (Finset.mem_univ x)
        dsimp only [pay']
        linarith
      · intro x
        dsimp only [pay']
        linarith [_hlt]
  · exact ⟨pay, h, fun x => (hne ⟨x⟩).elim, fun x => (hne ⟨x⟩).elim⟩

/-- **Support-tuple maximum on `S`.** For any finite carrier `S` and nonnegative weights `w`, some
`IsSupportICIR` tuple `(alloc, pay)` on `S` with nonnegative payments (`∀ x : ↥S, 0 ≤ pay x`)
maximizes the weighted sum `supportRevenue S w` over all signed `IsSupportICIR` tuples on `S`. -/
theorem exists_isGreatest_supportRevenue (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0) :
    ∃ (alloc : ↥S → ι → Set.Icc (0 : ℝ) 1) (pay : ↥S → ℝ),
      IsSupportICIR S alloc pay ∧
      (∀ x : ↥S, 0 ≤ pay x) ∧
      IsGreatest {R : ℝ | ∃ q p, IsSupportICIR S q p ∧ R = supportRevenue S w p}
        (supportRevenue S w pay) := by
  classical
  let payBox : Set (↥S → ℝ) := univ.pi fun x => Icc (0 : ℝ) (bundleValue x.1 : ℝ)
  let box : Set ((↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ)) := univ ×ˢ payBox
  have hcomp_box : IsCompact box :=
    isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let icSet : Set ((↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ)) :=
    ⋂ (x : ↥S) (y : ↥S), {d : (↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ) |
      additiveValue x.1 (d.1 y) - d.2 y ≤ additiveValue x.1 (d.1 x) - d.2 x}
  let irSet : Set ((↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ)) :=
    ⋂ (x : ↥S), {d : (↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ) |
      (0 : ℝ) ≤ additiveValue x.1 (d.1 x) - d.2 x}
  have hclosed_ic : IsClosed icSet := by
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le (by unfold additiveValue; fun_prop) (by unfold additiveValue; fun_prop)
  have hclosed_ir : IsClosed irSet := by
    refine isClosed_iInter fun x => ?_
    exact isClosed_le continuous_const (by unfold additiveValue; fun_prop)
  let Kset := box ∩ (icSet ∩ irSet)
  have hcomp : IsCompact Kset := hcomp_box.inter_right (hclosed_ic.inter hclosed_ir)
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let d0 : (↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ) := (fun _ _ => z0, fun _ => 0)
  have hd0 : d0 ∈ Kset := by
    refine ⟨⟨trivial, fun x _ => by simp [d0]⟩, ?_, ?_⟩
    · simp only [icSet, mem_iInter, mem_ofPred_eq, d0, additiveValue, z0, zero_mul,
        Finset.sum_const_zero, sub_zero]
      intro _ _; exact le_rfl
    · simp only [irSet, mem_iInter, mem_ofPred_eq, d0, additiveValue, z0, zero_mul,
        Finset.sum_const_zero, sub_zero]
      intro _; exact le_rfl
  let obj : ((↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ)) → ℝ :=
    fun d => ∑ x : ↥S, (w x.1 : ℝ) * d.2 x
  have hcont_obj : Continuous obj := by unfold obj; fun_prop
  obtain ⟨dStar, hdStar_mem, hdStar_max⟩ :=
    hcomp.exists_isMaxOn ⟨d0, hd0⟩ hcont_obj.continuousOn
  have hadmStar : IsSupportICIR S dStar.1 dStar.2 :=
    ⟨fun x y => mem_iInter.mp (mem_iInter.mp hdStar_mem.2.1 x) y,
      fun x => mem_iInter.mp hdStar_mem.2.2 x⟩
  have hnonnegStar : ∀ x : ↥S, 0 ≤ dStar.2 x := fun x => (hdStar_mem.1.2 x trivial).1
  have hobj_eq : ∀ p : ↥S → ℝ, supportRevenue S w p = ∑ x : ↥S, (w x.1 : ℝ) * p x := by
    intro p; unfold supportRevenue; congr 1
  refine ⟨dStar.1, dStar.2, hadmStar, hnonnegStar, ⟨dStar.1, dStar.2, hadmStar, rfl⟩, ?_⟩
  rintro R ⟨q, p, hp_icir, rfl⟩
  obtain ⟨p', hp'_icir, hp'_nn, hp_le⟩ := exists_nonneg_ge_of_isSupportICIR hp_icir
  let d' : (↥S → ι → Set.Icc (0 : ℝ) 1) × (↥S → ℝ) := (q, p')
  have hd'_mem : d' ∈ Kset := by
    refine ⟨⟨trivial, fun x _ => ⟨hp'_nn x, payment_le_bundleValue_of_isSupportICIR hp'_icir x⟩⟩,
      ?_, ?_⟩
    · simp only [icSet, mem_iInter, mem_ofPred_eq, d']
      exact hp'_icir.1
    · simp only [irSet, mem_iInter, mem_ofPred_eq, d']
      exact hp'_icir.2
  have h1 : supportRevenue S w p ≤ supportRevenue S w p' := by
    rw [hobj_eq p, hobj_eq p']
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp_le x) (NNReal.coe_nonneg _)
  have h2 : obj d' ≤ obj dStar := hdStar_max hd'_mem
  rw [hobj_eq dStar.2]
  rw [hobj_eq p'] at h1
  exact h1.trans h2

/-! ### Internal bridge from a nonnegative on-`S` tuple to a seller-favored menu -/

private noncomputable def tupleOffer (a : ι → Set.Icc (0 : ℝ) 1) (t : ℝ) : Offer ι where
  allocation i := Real.toNNReal (a i : ℝ)
  allocation_le_one i := Real.toNNReal_le_one.mpr (a i).2.2
  price := Real.toNNReal t

private theorem utility_tupleOffer (v : Valuation ι) (a : ι → Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    utility v (some (tupleOffer a t)) = additiveValue v a - t := by
  unfold utility tupleOffer additiveValue
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  have hsum : ∑ i, (Real.toNNReal (a i : ℝ) : ℝ) * (v i : ℝ) = ∑ i, (a i : ℝ) * (v i : ℝ) :=
    Finset.sum_congr rfl fun i _ => by rw [Real.coe_toNNReal _ (a i).2.1]
  rw [hsum, Real.coe_toNNReal _ ht]

private noncomputable def tupleOffers (S : Finset (Valuation ι))
    (alloc : ↥S → ι → Set.Icc (0 : ℝ) 1) (pay : ↥S → ℝ) : Finset (Offer ι) := by
  classical
  exact (Finset.univ.image fun x : ↥S => tupleOffer (alloc x) (pay x)).erase outsideOffer

private theorem exists_menu_ge_of_supportTuple_nonneg {S : Finset (Valuation ι)}
    {alloc : ↥S → ι → Set.Icc (0 : ℝ) 1} {pay : ↥S → ℝ}
    (hicir : IsSupportICIR S alloc pay) (hnn : ∀ x : ↥S, 0 ≤ pay x) :
    ∃ M : Menu ι, ∀ x : ↥S, pay x ≤ (price (M.select x.1) : ℝ) := by
  classical
  obtain ⟨M, hM⟩ := exists_menu_with_offers (tupleOffers S alloc pay)
  refine ⟨M, fun x => ?_⟩
  let ex := tupleOffer (alloc x) (pay x)
  have havail : ∃ d, Available M.offers d ∧
      utility x.1 d = additiveValue x.1 (alloc x) - pay x ∧ (price d : ℝ) = pay x := by
    by_cases hout : ex = outsideOffer
    · refine ⟨none, trivial, ?_, ?_⟩
      · have hu := utility_tupleOffer x.1 (alloc x) (hnn x)
        change utility x.1 (some ex) = _ at hu
        rw [hout, utility_outsideOffer] at hu
        exact hu
      · have hp : (price (some ex) : ℝ) = pay x := Real.coe_toNNReal (pay x) (hnn x)
        rw [hout] at hp
        simpa [outsideOffer, price] using hp
    · refine ⟨some ex, ?_, utility_tupleOffer x.1 (alloc x) (hnn x),
        Real.coe_toNNReal (pay x) (hnn x)⟩
      rw [hM]
      exact Finset.mem_erase.mpr ⟨hout, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  obtain ⟨d, hd_av, hd_u, hd_p⟩ := havail
  have hsel_le : utility x.1 (M.select x.1) ≤ additiveValue x.1 (alloc x) - pay x := by
    have hsel_av := (M.isChoice x.1).1
    cases hs : M.select x.1 with
    | none => simpa [hs, utility] using hicir.2 x
    | some e =>
      rw [hs, hM] at hsel_av
      obtain ⟨_, he_img⟩ := Finset.mem_erase.mp hsel_av
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he_img
      rw [utility_tupleOffer x.1 (alloc y) (hnn y)]
      exact hicir.1 x y
  have heq : utility x.1 d = utility x.1 (M.select x.1) :=
    le_antisymm (((M.isChoice x.1).2 d hd_av).1) (hsel_le.trans_eq hd_u.symm)
  have hple := ((M.isChoice x.1).2 d hd_av).2 heq
  rw [← hd_p]
  exact_mod_cast hple

private theorem Menu.isSupportICIR (M : Menu ι) (S : Finset (Valuation ι)) :
    IsSupportICIR S (fun x => M.toMeasurableSellingMechanism.alloc x.1)
      (fun x => M.toMeasurableSellingMechanism.payment x.1) :=
  ⟨fun x y => M.toMeasurableSellingMechanism.dsic x.1 y.1,
    fun x => M.toMeasurableSellingMechanism.ir x.1⟩

private theorem Menu.supportRevenue_eq_coe (M : Menu ι) (S : Finset (Valuation ι))
    (w : Valuation ι → ℝ≥0) :
    supportRevenue S w (fun x => M.toMeasurableSellingMechanism.payment x.1) =
      ↑(∑ v ∈ S, w v * price (M.select v) : ℝ≥0) := by
  classical
  unfold supportRevenue
  simp only [Menu.toMeasurableSellingMechanism_payment, NNReal.coe_sum, NNReal.coe_mul]
  rw [← Finset.attach_eq_univ]
  exact Finset.sum_attach S fun v => (w v : ℝ) * (price (M.select v) : ℝ)

private theorem Menu.revenue_eq_finiteSupportLaw_of_ae_mem (M : Menu ι) (μ : Measure (Valuation ι))
    [IsFiniteMeasure μ] (S : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ S) :
    M.revenue μ = M.revenue (finiteSupportLaw S fun u => (μ {u}).toNNReal) := by
  classical
  let f (u : Valuation ι) : Valuation ι → ℝ≥0∞ :=
    ({u} : Set (Valuation ι)).indicator fun _ => (price (M.select u) : ℝ≥0∞)
  have hf_meas (u : Valuation ι) : Measurable (f u) :=
    measurable_const.indicator (MeasurableSet.singleton u)
  have hae : (fun v => (price (M.select v) : ℝ≥0∞)) =ᵐ[μ] fun v => ∑ u ∈ S, f u v := by
    filter_upwards [hμ] with v hv
    rw [Finset.sum_eq_single_of_mem v hv]
    · simp [f]
    · intro u _ huv
      simp [f, huv.symm]
  rw [Menu.revenue, lintegral_congr_ae hae, lintegral_finsetSum _ fun u _ => hf_meas u]
  rw [Menu.revenue, lintegral_finiteSupportLaw]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lintegral_indicator_const (MeasurableSet.singleton u),
    ENNReal.coe_toNNReal (measure_ne_top μ {u}), mul_comm]

/-! ### Chosen-entry restrictions and Proposition F.1 attainment -/

/-- Retain only the strictly positive-price offers selected by at least one type in `S`. -/
@[expose] noncomputable def paidChosenOffers (M : Menu ι) (S : Finset (Valuation ι)) :
    Finset (Offer ι) := by
  classical
  exact M.offers.filter fun e => 0 < e.price ∧ ∃ v ∈ S, M.select v = some e

theorem paidChosenOffers_card_le (M : Menu ι) (S : Finset (Valuation ι)) :
    (paidChosenOffers M S).card ≤ S.card := by
  classical
  have hcard : (paidChosenOffers M S).card ≤ (S.image M.select).card := by
    apply Finset.card_le_card_of_injOn some
    · intro e he
      obtain ⟨_, _, v, hv, heq⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨v, hv, heq⟩
    · intro _ _ _ _ hef
      exact Option.some.inj hef
  exact hcard.trans Finset.card_image_le

theorem paidChosenOffers_price_pos {M : Menu ι} {S : Finset (Valuation ι)} {e : Offer ι}
    (he : e ∈ paidChosenOffers M S) : 0 < e.price := by
  classical
  exact (Finset.mem_filter.mp he).2.1

/-- Any realized menu whose offer set is `paidChosenOffers M S` charges every `v ∈ S` at least as
much as `M`. -/
theorem price_le_of_offers_eq_paidChosenOffers {M N : Menu ι} {S : Finset (Valuation ι)}
    (hN : N.offers = paidChosenOffers M S) {v : Valuation ι} (hv : v ∈ S) :
    price (M.select v) ≤ price (N.select v) := by
  classical
  by_cases hp : 0 < price (M.select v)
  · cases hs : M.select v with
    | none => simp [hs, price] at hp
    | some e =>
      rw [hs] at hp
      change 0 < e.price at hp
      have he_mem : e ∈ N.offers := by
        rw [hN]
        have hm := (M.isChoice v).1
        rw [hs] at hm
        exact Finset.mem_filter.mpr ⟨hm, hp, v, hv, hs⟩
      have hsub : N.offers ⊆ M.offers := by
        rw [hN]; exact Finset.filter_subset _ _
      have hcM : IsChoice N.offers v (some e) := by
        have hc := M.isChoice v
        rw [hs] at hc
        exact IsChoice.mono hc hsub he_mem
      have hcN := N.isChoice v
      have hu_eq : utility v (some e) = utility v (N.select v) :=
        le_antisymm ((hcN.2 (some e) he_mem).1) ((hcM.2 (N.select v) hcN.1).1)
      exact (hcN.2 (some e) he_mem).2 hu_eq
  · have hz : price (M.select v) = 0 := le_antisymm (not_lt.mp hp) zero_le
    rw [hz]
    exact zero_le

/-- Any realized menu whose offer set is `paidChosenOffers M S` has `Menu.revenue` under
`finiteSupportLaw S w` at least that of `M`. -/
theorem revenue_le_of_offers_eq_paidChosenOffers {M N : Menu ι} {S : Finset (Valuation ι)}
    (w : Valuation ι → ℝ≥0) (hN : N.offers = paidChosenOffers M S) :
    M.revenue (finiteSupportLaw S w) ≤ N.revenue (finiteSupportLaw S w) := by
  rw [M.revenue_finiteSupportLaw, N.revenue_finiteSupportLaw, ENNReal.coe_le_coe]
  exact Finset.sum_le_sum fun v hv =>
    mul_le_mul_right (price_le_of_offers_eq_paidChosenOffers hN hv) _

/-- Retain all non-outside offers selected by at least one type in `S`. -/
@[expose] noncomputable def chosenOffers (M : Menu ι) (S : Finset (Valuation ι)) :
    Finset (Offer ι) := by
  classical
  exact M.offers.filter fun e => e ≠ outsideOffer ∧ ∃ v ∈ S, M.select v = some e

theorem chosenOffers_card_le (M : Menu ι) (S : Finset (Valuation ι)) :
    (chosenOffers M S).card ≤ S.card := by
  classical
  have hcard : (chosenOffers M S).card ≤ (S.image M.select).card := by
    apply Finset.card_le_card_of_injOn some
    · intro e he
      obtain ⟨_, _, v, hv, heq⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨v, hv, heq⟩
    · intro _ _ _ _ hef
      exact Option.some.inj hef
  exact hcard.trans Finset.card_image_le

theorem outsideOffer_notMem_chosenOffers (M : Menu ι) (S : Finset (Valuation ι)) :
    outsideOffer ∉ chosenOffers M S := by
  classical
  intro he
  exact (Finset.mem_filter.mp he).2.1 rfl

/-- Every realized menu `M'` whose offer set is `chosenOffers M S` gives every `v ∈ S` the same
chosen utility and chosen price as `M`. -/
theorem utility_and_price_eq_of_offers_eq_chosenOffers {M M' : Menu ι}
    {S : Finset (Valuation ι)} (hM' : M'.offers = chosenOffers M S)
    {v : Valuation ι} (hv : v ∈ S) :
    utility v (M'.select v) = utility v (M.select v) ∧
      price (M'.select v) = price (M.select v) := by
  classical
  have hsub : M'.offers ⊆ M.offers := by
    rw [hM']; exact Finset.filter_subset _ _
  let c : Option (Offer ι) :=
    if M.select v = some outsideOffer then none else M.select v
  have hc_av : Available M'.offers c := by
    by_cases h : M.select v = some outsideOffer
    · simp [c, h, Available]
    · simp only [c, ite_eq_right h]
      cases hs : M.select v with
      | none => trivial
      | some e =>
        rw [hM']
        have hm := (M.isChoice v).1
        rw [hs] at hm
        exact Finset.mem_filter.mpr ⟨hm, fun he => h (he ▸ hs), v, hv, hs⟩
  have hc_u : utility v c = utility v (M.select v) := by
    by_cases h : M.select v = some outsideOffer
    · simp [c, h, utility_outsideOffer]
    · simp [c, h]
  have hc_p : price c = price (M.select v) := by
    by_cases h : M.select v = some outsideOffer
    · simp [c, h, price, outsideOffer]
    · simp [c, h]
  have hc_choice_M : IsChoice M.offers v c := by
    refine ⟨?_, fun d hd => ?_⟩
    · cases hc : c with
      | none => trivial
      | some e =>
        rw [hc] at hc_av
        exact hsub hc_av
    · have hh := (M.isChoice v).2 d hd
      rw [← hc_u, ← hc_p] at hh
      exact hh
  have hc_choice : IsChoice M'.offers v c := IsChoice.mono hc_choice_M hsub hc_av
  have hm_choice := M'.isChoice v
  have hu_eq : utility v (M'.select v) = utility v c :=
    le_antisymm ((hc_choice.2 (M'.select v) hm_choice.1).1) ((hm_choice.2 c hc_av).1)
  have hp_eq : price (M'.select v) = price c :=
    le_antisymm ((hc_choice.2 (M'.select v) hm_choice.1).2 hu_eq)
      ((hm_choice.2 c hc_av).2 hu_eq.symm)
  exact ⟨hu_eq.trans hc_u, hp_eq.trans hc_p⟩

/-- Every realized menu `M'` whose offer set is `chosenOffers M S` has the same `Menu.revenue`
under `finiteSupportLaw S w` as `M`. -/
theorem revenue_eq_of_offers_eq_chosenOffers {M M' : Menu ι} {S : Finset (Valuation ι)}
    (w : Valuation ι → ℝ≥0) (hM' : M'.offers = chosenOffers M S) :
    M'.revenue (finiteSupportLaw S w) = M.revenue (finiteSupportLaw S w) := by
  rw [M'.revenue_finiteSupportLaw, M.revenue_finiteSupportLaw]
  congr 1
  exact Finset.sum_congr rfl fun v hv => by
    rw [(utility_and_price_eq_of_offers_eq_chosenOffers hM' hv).2]

/-- **Optimal menu attainment on `finiteSupportLaw S w` (general nonnegative weights).** There
exists a realized menu `M⋆` with at most `S.card` offers, every one of strictly positive price,
that maximizes `Menu.revenue (finiteSupportLaw S w)` over all realized menus (matching
`menuRevenue (finiteSupportLaw S w) m` for every `m ≥ S.card`) and whose payment rule maximizes
the weighted sum `supportRevenue S w` over all signed `IsSupportICIR` tuples on `S`. -/
theorem exists_optimal_menu_card_le (S : Finset (Valuation ι)) (w : Valuation ι → ℝ≥0) :
    ∃ Mstar : Menu ι,
      Mstar.offers.card ≤ S.card ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      IsGreatest (range fun M : Menu ι => M.revenue (finiteSupportLaw S w))
        (Mstar.revenue (finiteSupportLaw S w)) ∧
      (∀ m, S.card ≤ m → menuRevenue (finiteSupportLaw S w) m =
        Mstar.revenue (finiteSupportLaw S w)) ∧
      IsGreatest {R : ℝ | ∃ q p, IsSupportICIR S q p ∧ R = supportRevenue S w p}
        (supportRevenue S w fun x => Mstar.toMeasurableSellingMechanism.payment x.1) := by
  classical
  obtain ⟨alloc0, pay0, hicir0, hnn0, hgreat0⟩ := exists_isGreatest_supportRevenue S w
  obtain ⟨M0, hpay0⟩ := exists_menu_ge_of_supportTuple_nonneg hicir0 hnn0
  obtain ⟨Mstar, hMstar_offers⟩ := exists_menu_with_offers (paidChosenOffers M0 S)
  have h0_le_M0 : supportRevenue S w pay0 ≤
      supportRevenue S w (fun x => M0.toMeasurableSellingMechanism.payment x.1) := by
    unfold supportRevenue
    simp only [Menu.toMeasurableSellingMechanism_payment]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hpay0 x) (NNReal.coe_nonneg _)
  have hM0_le_Mstar :
      supportRevenue S w (fun x => M0.toMeasurableSellingMechanism.payment x.1) ≤
      supportRevenue S w (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) := by
    rw [M0.supportRevenue_eq_coe, Mstar.supportRevenue_eq_coe]
    exact_mod_cast ENNReal.coe_le_coe.mp (by
      simpa only [Menu.revenue_finiteSupportLaw] using
        revenue_le_of_offers_eq_paidChosenOffers w hMstar_offers)
  have hMstar_le_0 :
      supportRevenue S w (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) ≤
      supportRevenue S w pay0 :=
    hgreat0.2 ⟨_, _, Mstar.isSupportICIR S, rfl⟩
  have hrev_eq :
      supportRevenue S w (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) =
      supportRevenue S w pay0 :=
    le_antisymm hMstar_le_0 (h0_le_M0.trans hM0_le_Mstar)
  have hall_menus : ∀ M : Menu ι,
      M.revenue (finiteSupportLaw S w) ≤ Mstar.revenue (finiteSupportLaw S w) := by
    intro M
    rw [M.revenue_finiteSupportLaw, Mstar.revenue_finiteSupportLaw, ENNReal.coe_le_coe]
    have hle : supportRevenue S w (fun x => M.toMeasurableSellingMechanism.payment x.1) ≤
        supportRevenue S w (fun x => Mstar.toMeasurableSellingMechanism.payment x.1) := by
      rw [hrev_eq]
      exact hgreat0.2 ⟨_, _, M.isSupportICIR S, rfl⟩
    rw [M.supportRevenue_eq_coe, Mstar.supportRevenue_eq_coe] at hle
    exact_mod_cast hle
  have hcard : Mstar.offers.card ≤ S.card :=
    hMstar_offers ▸ paidChosenOffers_card_le M0 S
  refine ⟨Mstar, hcard, fun e he => paidChosenOffers_price_pos (hMstar_offers ▸ he),
    ⟨⟨Mstar, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨M, rfl⟩; exact hall_menus M
  · intro m hm
    apply le_antisymm
    · exact iSup_le fun M => iSup_le fun _ => hall_menus M
    · exact le_iSup_of_le Mstar (le_iSup_of_le (hcard.trans hm) le_rfl)
  · rw [hrev_eq]; exact hgreat0

/-- **Optimal menu and full-domain selling-mechanism attainment for any finite measure concentrated
on `S`.** For any finite measure `μ` with `∀ᵐ v ∂μ, v ∈ S`, there exists a realized menu `M⋆` with
at most `S.card` offers, every one of strictly positive price, that maximizes `Menu.revenue μ` over
all realized menus (matching `menuRevenue μ m` for every `m ≥ S.card`) and whose induced direct
rule `M⋆.toMeasurableSellingMechanism` maximizes both `positiveRevenue μ` and signed
`expectedRevenue μ` over all full-domain `MeasurableSellingMechanism (additiveValue)` (including
mechanisms with subsidies). -/
theorem exists_optimal_menu_of_ae_mem (μ : Measure (Valuation ι)) [IsFiniteMeasure μ]
    (S : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ S) :
    ∃ Mstar : Menu ι,
      Mstar.offers.card ≤ S.card ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      IsGreatest (range fun M : Menu ι => M.revenue μ) (Mstar.revenue μ) ∧
      (∀ m, S.card ≤ m → menuRevenue μ m = Mstar.revenue μ) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
        N.positiveRevenue μ) (Mstar.toMeasurableSellingMechanism.positiveRevenue μ) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
        N.expectedRevenue μ) (Mstar.toMeasurableSellingMechanism.expectedRevenue μ) := by
  let w : Valuation ι → ℝ≥0 := fun u => (μ {u}).toNNReal
  obtain ⟨Mstar, hcard, hpos, hgreat_w, _, _⟩ := exists_optimal_menu_card_le S w
  have hrev_all : ∀ M : Menu ι, M.revenue μ ≤ Mstar.revenue μ := by
    intro M
    rw [M.revenue_eq_finiteSupportLaw_of_ae_mem μ S hμ,
      Mstar.revenue_eq_finiteSupportLaw_of_ae_mem μ S hμ]
    exact hgreat_w.2 ⟨M, rfl⟩
  have hmenu_eq : ∀ m, S.card ≤ m → menuRevenue μ m = Mstar.revenue μ := by
    intro m hm
    apply le_antisymm
    · exact iSup_le fun M => iSup_le fun _ => hrev_all M
    · exact le_iSup_of_le Mstar (le_iSup_of_le (hcard.trans hm) le_rfl)
  have hgreat_menu : IsGreatest (range fun M : Menu ι => M.revenue μ) (Mstar.revenue μ) := by
    refine ⟨⟨Mstar, rfl⟩, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact hrev_all M
  refine ⟨Mstar, hcard, hpos, hgreat_menu, hmenu_eq,
    ⟨⟨Mstar.toMeasurableSellingMechanism, rfl⟩, ?_⟩,
    ⟨⟨Mstar.toMeasurableSellingMechanism, rfl⟩, ?_⟩⟩
  · rintro _ ⟨N, rfl⟩
    rw [Mstar.toMeasurableSellingMechanism_positiveRevenue, ← hmenu_eq S.card le_rfl,
      ← optimalRevenue_eq_menuRevenue_of_ae_mem μ S hμ]
    exact le_iSup (fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
      N.positiveRevenue μ) N
  · rintro _ ⟨N, rfl⟩
    rw [Mstar.toMeasurableSellingMechanism_expectedRevenue, ← hmenu_eq S.card le_rfl,
      ← iSup_expectedRevenue_eq_menuRevenue_of_ae_mem μ S hμ]
    exact le_iSup (fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
      N.expectedRevenue μ) N

/-- **Optimal menu attainment and chosen-offer restriction on a positive finite support.**
For a finite carrier `S` with strictly positive weights `w` on `S` summing to `1` (`μ :=
finiteSupportLaw S w`), `S` is nonempty, `μ` is a probability measure assigning positive mass to
every atom of `S`, there exists an optimal menu `M⋆` with at most `S.card` strictly paid entries
attaining the maximum expected revenue against all finite menus, all signed `IsSupportICIR` tuples
on `S`, and all full-domain `MeasurableSellingMechanism (additiveValue)` rules (including signed
transfers), and for **every** optimal menu `M`, restricting to its `S`-chosen non-outside offers
(`chosenOffers M S`) yields a menu of at most `S.card` non-outside entries that preserves utilities
on `S` and attains the same optimal expected revenue. -/
theorem exists_optimal_menu_finiteSupport {S : Finset (Valuation ι)}
    {w : Valuation ι → ℝ≥0} (hw_pos : ∀ v ∈ S, 0 < w v) (hw1 : ∑ v ∈ S, w v = 1) :
    let μ := finiteSupportLaw S w
    S.Nonempty ∧
    IsProbabilityMeasure μ ∧
    (∀ v ∈ S, 0 < μ {v}) ∧
    (∃ Mstar : Menu ι,
      Mstar.offers.card ≤ S.card ∧
      (∀ e ∈ Mstar.offers, 0 < e.price) ∧
      IsGreatest (range fun M : Menu ι => M.revenue μ) (Mstar.revenue μ) ∧
      (∀ m, S.card ≤ m → menuRevenue μ m = Mstar.revenue μ) ∧
      IsGreatest {R : ℝ | ∃ q p, IsSupportICIR S q p ∧ R = supportRevenue S w p}
        (supportRevenue S w fun x => Mstar.toMeasurableSellingMechanism.payment x.1) ∧
      IsGreatest (range fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
        N.expectedRevenue μ) (Mstar.toMeasurableSellingMechanism.expectedRevenue μ)) ∧
    (∀ M : Menu ι, (∀ N : Menu ι, N.revenue μ ≤ M.revenue μ) →
      ∃ M' : Menu ι,
        M'.offers = chosenOffers M S ∧
        M'.offers.card ≤ S.card ∧
        outsideOffer ∉ M'.offers ∧
        (∀ v ∈ S, utility v (M'.select v) = utility v (M.select v)) ∧
        M'.revenue μ = M.revenue μ ∧
        ∀ N : Menu ι, N.revenue μ ≤ M'.revenue μ) := by
  intro μ
  have := isProbabilityMeasure_finiteSupportLaw hw1
  obtain ⟨Mstar, hcard, hpos_price, hgreat_menu, hmenuRev, hgreat_sup⟩ :=
    exists_optimal_menu_card_le S w
  have hgreat_full : IsGreatest
      (range fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) => N.expectedRevenue μ)
      (Mstar.toMeasurableSellingMechanism.expectedRevenue μ) := by
    refine ⟨⟨Mstar.toMeasurableSellingMechanism, rfl⟩, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [Mstar.toMeasurableSellingMechanism_expectedRevenue, ← hmenuRev S.card le_rfl,
      ← iSup_expectedRevenue_eq_menuRevenue_of_ae_mem μ S (ae_mem_finiteSupportLaw S w)]
    exact le_iSup (fun N : MeasurableSellingMechanism (additiveValue (ι := ι)) =>
      N.expectedRevenue μ) N
  refine ⟨nonempty_of_sum_eq_one hw1, inferInstance,
    fun v hv => finiteSupportLaw_singleton_pos hv (hw_pos v hv),
    ⟨Mstar, hcard, hpos_price, hgreat_menu, hmenuRev, hgreat_sup, hgreat_full⟩, ?_⟩
  intro M hMopt
  obtain ⟨M', hM'⟩ := exists_menu_with_offers (chosenOffers M S)
  have hrev_eq : M'.revenue μ = M.revenue μ :=
    revenue_eq_of_offers_eq_chosenOffers w hM'
  exact ⟨M', hM', hM' ▸ chosenOffers_card_le M S,
    hM' ▸ outsideOffer_notMem_chosenOffers M S,
    fun v hv => (utility_and_price_eq_of_offers_eq_chosenOffers hM' hv).1,
    hrev_eq, fun N => (hMopt N).trans_eq hrev_eq.symm⟩

end MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
