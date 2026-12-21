/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-! # Menu-size bounds for one additive buyer

For a joint law of nonnegative values, `menuRevenue μ m` takes the supremum over finite
menus with at most `m` non-outside entries and measurable selections that maximize utility,
breaking ties by highest price. The pointwise outside option is always available. As in the
source, even a non-outside offer at price zero occupies a slot. No independence, bounded
support, or finite first moment is assumed. Individual values and prices are finite, but
there is no uniform cap on either and all revenues and suprema are in `ℝ≥0∞`.

## Reference

* S. Hart and N. Nisan, *Selling Multiple Correlated Goods: Revenue Maximization and
  Menu-Size Complexity*, J. Econom. Theory 183 (2019), 991–1029, §3.3, Proposition 3.1(i),
  (iii) inequality (6), and (iv). <https://doi.org/10.1016/j.jet.2019.07.006>
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

variable {ι : Type*} [Fintype ι]

/-- One additive buyer's vector of nonnegative values. -/
abbrev Valuation (ι : Type*) := ι → ℝ≥0

/-- An offer gives marginal allocation probabilities and a nonnegative payment to the seller.
For one additive buyer these marginals determine expected value; no joint allocation law
on subsets is needed to evaluate utility. -/
structure Offer (ι : Type*) where
  allocation : ι → ℝ≥0
  allocation_le_one : ∀ i, allocation i ≤ 1
  price : ℝ≥0

/-- Total value of the grand bundle. -/
def bundleValue (v : Valuation ι) : ℝ≥0 := ∑ i, v i

/-- The price of an alternative: zero for opting out (`none`), and the offer's price otherwise. -/
def price : Option (Offer ι) → ℝ≥0
  | none => 0
  | some e => e.price

/-- Expected quasilinear utility of an offer, or zero for opting out. -/
def utility (v : Valuation ι) : Option (Offer ι) → ℝ
  | none => 0
  | some e => (↑(∑ i, e.allocation i * v i : ℝ≥0) : ℝ) - e.price

/-- The offered alternatives, including the distinguished outside option. -/
def Available (M : Finset (Offer ι)) : Option (Offer ι) → Prop
  | none => True
  | some e => e ∈ M

/-- A choice is available, maximizes utility (including against opting out), and has
highest price among all utility maximizers. Ties after price do not affect revenue. -/
def IsChoice (M : Finset (Offer ι)) (v : Valuation ι) (c : Option (Offer ι)) : Prop :=
  Available M c ∧ ∀ d, Available M d →
    utility v d ≤ utility v c ∧ (utility v d = utility v c → price d ≤ price c)

/-- A realized menu: a finite set of offers and a measurable pointwise choice.
Measurability of non-outside fibers suffices, since the outside fiber is their complement. -/
structure Menu (ι : Type*) [Fintype ι] where
  offers : Finset (Offer ι)
  select : Valuation ι → Option (Offer ι)
  isChoice : ∀ v, IsChoice offers v (select v)
  measurable_fiber : ∀ e, MeasurableSet {v | select v = some e}

/-- The integral of the selected price against `μ`; when `μ` is a probability measure, this is
the expected payment to the seller. -/
noncomputable def Menu.revenue (M : Menu ι) (μ : Measure (Valuation ι)) : ℝ≥0∞ :=
  ∫⁻ v, (price (M.select v) : ℝ≥0∞) ∂μ

/-- Revenue from posting a finite price `t` for the entire bundle, buying at equality. -/
noncomputable def postedRevenue (μ : Measure (Valuation ι)) (t : ℝ≥0) : ℝ≥0∞ :=
  (t : ℝ≥0∞) * μ {v | t ≤ bundleValue v}

/-- Supremal posted grand-bundle revenue, not assumed to be attained. -/
noncomputable def bundleRevenue (μ : Measure (Valuation ι)) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, postedRevenue μ t

/-- Supremal revenue among realized menus of at most `m` non-outside entries. -/
noncomputable def menuRevenue (μ : Measure (Valuation ι)) (m : ℕ) : ℝ≥0∞ :=
  ⨆ (M : Menu ι) (_ : M.offers.card ≤ m), M.revenue μ

private theorem measurableSet_bundleTail (t : ℝ≥0) :
    MeasurableSet {v : Valuation ι | t ≤ bundleValue v} := by
  apply measurableSet_le measurable_const
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- A selected offer's price is at most the buyer's grand-bundle value. -/
theorem price_le_bundleValue_of_isChoice {M : Finset (Offer ι)} {v : Valuation ι}
    {e : Offer ι} (h : IsChoice M v (some e)) : e.price ≤ bundleValue v := by
  have hir : 0 ≤ (↑(∑ i, e.allocation i * v i : ℝ≥0) : ℝ) - e.price :=
    (h.2 none trivial).1
  have hp : e.price ≤ ∑ i, e.allocation i * v i := by
    exact_mod_cast sub_nonneg.mp hir
  refine hp.trans (Finset.sum_le_sum fun i _ => ?_)
  simpa using mul_le_mul_of_nonneg_right (e.allocation_le_one i) (zero_le : 0 ≤ v i)

/-- Revenue is the finite sum of each price times the mass of its selection fiber. -/
theorem Menu.revenue_eq_sum (M : Menu ι) (μ : Measure (Valuation ι)) :
    M.revenue μ = ∑ e ∈ M.offers, (e.price : ℝ≥0∞) * μ {v | M.select v = some e} := by
  classical
  let f (e : Offer ι) := {v | M.select v = some e}.indicator (fun _ => (e.price : ℝ≥0∞))
  have hf (e : Offer ι) : Measurable (f e) :=
    measurable_const.indicator (M.measurable_fiber e)
  calc
    M.revenue μ = ∫⁻ v, ∑ e ∈ M.offers, f e v ∂μ := by
      apply lintegral_congr
      intro v
      have hc := (M.isChoice v).1
      cases hs : M.select v with
      | none => simp [hs, price, f]
      | some e =>
        rw [hs] at hc
        change e ∈ M.offers at hc
        rw [Finset.sum_eq_single_of_mem e hc]
        · simp [hs, price, f]
        · intro d _ hd
          simp [hs, f, Ne.symm hd]
    _ = _ := by
      rw [lintegral_finsetSum _ fun e _ => hf e]
      exact Finset.sum_congr rfl fun e _ => lintegral_indicator_const (M.measurable_fiber e) _

/-- Each selected entry contributes at most the optimal posted bundle revenue. -/
theorem Menu.entryRevenue_le (M : Menu ι) (μ : Measure (Valuation ι)) (e : Offer ι) :
    (e.price : ℝ≥0∞) * μ {v | M.select v = some e} ≤ bundleRevenue μ := by
  have hs : {v | M.select v = some e} ⊆ {v | e.price ≤ bundleValue v} := by
    intro v hv
    have hc := M.isChoice v
    rw [show M.select v = some e from hv] at hc
    exact price_le_bundleValue_of_isChoice hc
  exact (mul_le_mul_right (measure_mono hs) _).trans
    (le_iSup (postedRevenue μ) e.price)

/-- A realized menu earns at most its number of non-outside entries times bundle revenue. -/
theorem Menu.revenue_le (M : Menu ι) (μ : Measure (Valuation ι)) :
    M.revenue μ ≤ (M.offers.card : ℝ≥0∞) * bundleRevenue μ := by
  rw [M.revenue_eq_sum]
  calc
    _ ≤ ∑ _e ∈ M.offers, bundleRevenue μ :=
      Finset.sum_le_sum fun e _ => M.entryRevenue_le μ e
    _ = _ := by simp [nsmul_eq_mul]

/-- For every `m`, the supremal revenue of menus with at most `m` non-outside offers is at most
`m` times the supremal posted grand-bundle revenue: Hart–Nisan, Proposition 3.1(iii),
inequality (6), combined with (i). This also holds for `m = 0`, with `0 * ∞ = 0`. -/
theorem menuRevenue_le (μ : Measure (Valuation ι)) (m : ℕ) :
    menuRevenue μ m ≤ (m : ℝ≥0∞) * bundleRevenue μ := by
  refine iSup_le fun M => iSup_le fun hM => (M.revenue_le μ).trans ?_
  exact mul_le_mul_left (by exact_mod_cast hM) _

/-- The full allocation offered at a specified price. -/
def bundleOffer (t : ℝ≥0) : Offer ι := ⟨fun _ => 1, fun _ => le_rfl, t⟩

private theorem utility_bundleOffer (v : Valuation ι) (t : ℝ≥0) :
    utility v (some (bundleOffer t)) = (bundleValue v : ℝ) - t := by
  simp [utility, bundleOffer, bundleValue]

/-- Posting one price for the bundle realizes the inclusive tail revenue. -/
noncomputable def postedBundle (t : ℝ≥0) : Menu ι where
  offers := {bundleOffer t}
  select v := if t ≤ bundleValue v then some (bundleOffer t) else none
  isChoice v := by
    by_cases h : t ≤ bundleValue v
    · rw [ite_eq_left h]
      refine ⟨Finset.mem_singleton_self _, ?_⟩
      intro d hd
      cases d with
      | none =>
        refine ⟨?_, fun _ => zero_le⟩
        rw [utility_bundleOffer]
        exact sub_nonneg.mpr (by exact_mod_cast h)
      | some d =>
        have he : d = bundleOffer t := Finset.mem_singleton.mp hd
        subst d
        exact ⟨le_rfl, fun _ => le_rfl⟩
    · rw [ite_eq_right h]
      refine ⟨trivial, ?_⟩
      intro d hd
      cases d with
      | none => exact ⟨le_rfl, fun _ => le_rfl⟩
      | some d =>
        have he : d = bundleOffer t := Finset.mem_singleton.mp hd
        subst d
        have hlt : utility v (some (bundleOffer t)) < utility v none := by
          rw [utility_bundleOffer]
          exact sub_neg.mpr (by exact_mod_cast lt_of_not_ge h)
        exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  measurable_fiber e := by
    classical
    by_cases he : bundleOffer t = e
    · simpa [he] using (measurableSet_bundleTail (ι := ι) t)
    · simp [he]

theorem postedBundle_revenue (μ : Measure (Valuation ι)) (t : ℝ≥0) :
    (postedBundle (ι := ι) t).revenue μ = postedRevenue μ t := by
  rw [Menu.revenue_eq_sum]
  simp [postedBundle, postedRevenue, bundleOffer]

/-- Hart–Nisan, Proposition 3.1(i): one non-outside entry is exactly as powerful as bundling.
Both benchmarks are suprema; the proof does not assume an optimal price exists. -/
theorem menuRevenue_one (μ : Measure (Valuation ι)) : menuRevenue μ 1 = bundleRevenue μ := by
  apply le_antisymm
  · simpa using menuRevenue_le μ 1
  · refine iSup_le fun t => ?_
    rw [← postedBundle_revenue]
    exact le_iSup_of_le (postedBundle t) (le_iSup_of_le (by simp [postedBundle]) le_rfl)

/-- For every `m`, the supremal revenue of menus with at most `m` non-outside offers is at most
`m` times the supremal revenue of menus with at most one offer: Hart–Nisan,
Proposition 3.1(iii), inequality (6). -/
theorem menuRevenue_le_mul_menuRevenue_one (μ : Measure (Valuation ι)) (m : ℕ) :
    menuRevenue μ m ≤ (m : ℝ≥0∞) * menuRevenue μ 1 := by
  rw [menuRevenue_one]
  exact menuRevenue_le μ m

/-- A choice remains optimal after deleting other offers, provided it is still available. -/
theorem IsChoice.mono {M N : Finset (Offer ι)} {v : Valuation ι}
    {c : Option (Offer ι)} (h : IsChoice M v c) (hNM : N ⊆ M) (hc : Available N c) :
    IsChoice N v c := by
  refine ⟨hc, fun d hd => h.2 d ?_⟩
  cases d with
  | none => trivial
  | some d => exact hNM hd

/-- The actual offer equivalent to the distinguished outside option. -/
def outsideOffer : Offer ι := ⟨fun _ => 0, fun _ => zero_le, 0⟩

/-- Explicitly offering zero allocation at price zero is equivalent to opting out. -/
theorem utility_outsideOffer (v : Valuation ι) :
    utility v (some outsideOffer) = utility v none := by
  simp [utility, outsideOffer]

/-- Remove unchosen entries and identify the zero-allocation, zero-price offer with opt-out. -/
noncomputable def Menu.compress (M : Menu ι) : Menu ι := by
  classical
  refine {
    offers := M.offers.filter fun e => e ≠ outsideOffer ∧ ∃ v, M.select v = some e
    select := fun v => if M.select v = some outsideOffer then none else M.select v
    isChoice := ?_
    measurable_fiber := ?_ }
  · intro v
    have hc := M.isChoice v
    by_cases h : M.select v = some outsideOffer
    · have hc' : IsChoice M.offers v none := by
        rw [h] at hc
        refine ⟨trivial, fun d hd => ?_⟩
        have hh := hc.2 d hd
        rw [utility_outsideOffer, show price (some (outsideOffer (ι := ι))) = price none from rfl]
          at hh
        exact hh
      rw [ite_eq_left h]
      exact IsChoice.mono hc' (Finset.filter_subset _ _) trivial
    · rw [ite_eq_right h]
      refine IsChoice.mono hc (Finset.filter_subset _ _) ?_
      cases hs : M.select v with
      | none => trivial
      | some e =>
        have hm := hc.1
        rw [hs] at hm
        exact Finset.mem_filter.mpr ⟨hm, fun he => h (he ▸ hs), v, hs⟩
  · intro e
    by_cases he : e = outsideOffer
    · subst e
      have hs : {v | (if M.select v = some (outsideOffer (ι := ι)) then none else M.select v) =
          some outsideOffer} = ∅ := by
        ext v
        simp
      rw [hs]
      exact MeasurableSet.empty
    · convert M.measurable_fiber e using 1
      ext v
      by_cases hv : M.select v = some outsideOffer <;> simp [hv, Ne.symm he]

/-- Compression preserves the selected price pointwise, not just in expectation. -/
theorem Menu.compress_price (M : Menu ι) (v : Valuation ι) :
    price (M.compress.select v) = price (M.select v) := by
  classical
  simp only [Menu.compress]
  split
  · rename_i h
    simp [h, price, outsideOffer]
  · rfl

/-- Dropping unchosen or opt-out-equivalent options preserves revenue, the integral of the
selected price. -/
theorem Menu.compress_revenue (M : Menu ι) (μ : Measure (Valuation ι)) :
    M.compress.revenue μ = M.revenue μ := by
  exact lintegral_congr fun v => congrArg (fun p : ℝ≥0 => (p : ℝ≥0∞)) (M.compress_price v)

/-- Every offered allocation awards each item with probability zero or one. -/
def Menu.IsDeterministic (M : Menu ι) : Prop :=
  ∀ e ∈ M.offers, ∀ i, e.allocation i = 0 ∨ e.allocation i = 1

private theorem selected_price_le_of_allocation_eq (M : Menu ι) {v : Valuation ι}
    {e f : Offer ι} (he : M.select v = some e) (hf : f ∈ M.offers)
    (h : e.allocation = f.allocation) : e.price ≤ f.price := by
  have hc := M.isChoice v
  rw [he] at hc
  have hu := (hc.2 (some f) hf).1
  simp only [utility, h, sub_le_sub_iff_left] at hu
  exact_mod_cast hu

/-- The compression of a deterministic menu has at most `2^k - 1` offers. -/
theorem Menu.compress_card_le_of_isDeterministic (M : Menu ι) (hM : M.IsDeterministic) :
    M.compress.offers.card ≤ 2 ^ Fintype.card ι - 1 := by
  -- Each retained offer is selected somewhere and allocates a nonempty bundle; two selected
  -- offers with the same allocation have the same price, so offers inject into nonempty bundles.
  classical
  let bundle (e : Offer ι) : Finset ι := Finset.univ.filter fun i => e.allocation i = 1
  have hcard : ((Finset.univ : Finset ι).powerset.erase ∅).card = 2 ^ Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset, Finset.card_univ]
  have unpack {e : Offer ι} (he : e ∈ M.compress.offers) :
      e ∈ M.offers ∧ e ≠ outsideOffer ∧ ∃ v, M.select v = some e := Finset.mem_filter.mp he
  rw [← hcard]
  apply Finset.card_le_card_of_injOn bundle
  · intro e he
    obtain ⟨heM, heO, v, hv⟩ := unpack he
    apply Finset.mem_erase.mpr
    refine ⟨?_, by simp⟩
    intro hz
    have ha : e.allocation = fun _ => 0 := by
      funext i
      rcases hM e heM i with hi | hi
      · exact hi
      · have hm : i ∈ bundle e := by simp [bundle, hi]
        simp [hz] at hm
    have hc := M.isChoice v
    rw [hv] at hc
    have hp := (hc.2 none trivial).1
    have he0 : e.price = 0 := by
      simp only [utility, ha, zero_mul, Finset.sum_const_zero, NNReal.coe_zero, zero_sub,
        Left.nonneg_neg_iff] at hp
      exact nonpos_iff_eq_zero.mp hp
    exact heO (by cases e; simp_all [outsideOffer])
  · intro e he f hf hef
    obtain ⟨heM, _, v, hv⟩ := unpack he
    obtain ⟨hfM, _, w, hw⟩ := unpack hf
    have ha : e.allocation = f.allocation := by
      funext i
      have hi : e.allocation i = 1 ↔ f.allocation i = 1 := by
        have hm : i ∈ bundle e ↔ i ∈ bundle f := by rw [hef]
        simpa [bundle] using hm
      rcases hM e heM i with h | h
      · rcases hM f hfM i with h' | h'
        · exact h.trans h'.symm
        · simpa [h] using hi.mpr h'
      · exact h.trans (hi.mp h).symm
    have hp := (selected_price_le_of_allocation_eq M hv hfM ha).antisymm
      (selected_price_le_of_allocation_eq M hw heM ha.symm)
    cases e
    cases f
    simp_all

/-- Supremal revenue over finite deterministic menus with no exogenous size cap. -/
noncomputable def deterministicRevenue (μ : Measure (Valuation ι)) : ℝ≥0∞ :=
  ⨆ (M : Menu ι) (_ : M.IsDeterministic), M.revenue μ

/-- Supremal deterministic menu revenue is at most `2^k - 1` times the supremal posted
grand-bundle revenue: Hart–Nisan, Proposition 3.1(iv). -/
theorem deterministicRevenue_le (μ : Measure (Valuation ι)) :
    deterministicRevenue μ ≤ ((2 ^ Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * bundleRevenue μ := by
  refine iSup_le fun M => iSup_le fun hM => ?_
  rw [← M.compress_revenue μ]
  exact (M.compress.revenue_le μ).trans
    (mul_le_mul_left (by exact_mod_cast M.compress_card_le_of_isDeterministic hM) _)

private def PrefersLE (v : Valuation ι) (c d : Option (Offer ι)) : Prop :=
  utility v c ≤ utility v d ∧ (utility v c = utility v d → price c ≤ price d)

private theorem prefersLE_trans {v : Valuation ι} {a b c : Option (Offer ι)}
    (hab : PrefersLE v a b) (hbc : PrefersLE v b c) : PrefersLE v a c := by
  refine ⟨hab.1.trans hbc.1, fun h => ?_⟩
  have h' := hab.1.antisymm (h ▸ hbc.1)
  exact (hab.2 h').trans (hbc.2 (h'.symm.trans h))

private theorem prefersLE_of_not {v : Valuation ι} {c d : Option (Offer ι)}
    (h : ¬PrefersLE v c d) : PrefersLE v d c := by
  change ¬(_ ∧ _) at h
  by_cases h' : utility v c ≤ utility v d
  · by_contra hn
    apply h
    refine ⟨h', fun he => ?_⟩
    by_contra hp
    exact hn ⟨he.ge, fun _ => (lt_of_not_ge hp).le⟩
  · exact ⟨(lt_of_not_ge h').le, fun he => (lt_of_not_ge h').ne he |>.elim⟩

private theorem measurable_utility (c : Option (Offer ι)) :
    Measurable (fun v : Valuation ι => utility v c) := by
  cases c with
  | none => exact measurable_const
  | some e =>
    have h : Measurable (fun v : Valuation ι => ∑ i, e.allocation i * v i) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    exact (measurable_coe_nnreal_real.comp h).sub measurable_const

private theorem measurableSet_prefersLE (c d : Option (Offer ι)) :
    MeasurableSet {v : Valuation ι | PrefersLE v c d} := by
  have hc := measurable_utility c
  have hd := measurable_utility d
  change MeasurableSet ({v | utility v c ≤ utility v d} ∩
    {v | utility v c = utility v d → price c ≤ price d})
  refine (measurableSet_le hc hd).inter ?_
  by_cases hp : price c ≤ price d
  · simp [hp]
  · have h : {v : Valuation ι | utility v c = utility v d → price c ≤ price d} =
        {v | utility v c = utility v d}ᶜ := by
      ext v
      simp [hp]
    rw [h]
    exact (measurableSet_eq_fun hc hd).compl

private theorem Menu.measurableSet_selectNone (M : Menu ι) :
    MeasurableSet {v | M.select v = none} := by
  have h : {v | M.select v = none} = (⋃ e : ↥M.offers, {v | M.select v = some ↑e})ᶜ := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    have hc := (M.isChoice v).1
    cases hs : M.select v with
    | none => simp
    | some e =>
      rw [hs] at hc
      simp only [reduceCtorEq, Option.some.injEq, false_iff, not_forall, not_not]
      exact ⟨⟨e, hc⟩, rfl⟩
  rw [h]
  exact (MeasurableSet.iUnion fun e : ↥M.offers => M.measurable_fiber (↑e)).compl

private theorem Menu.measurableSet_prefersLE_select (M : Menu ι) (e : Offer ι) :
    MeasurableSet {v | PrefersLE v (M.select v) (some e)} := by
  have h : {v | PrefersLE v (M.select v) (some e)} =
      ({v | M.select v = none} ∩ {v | PrefersLE v none (some e)}) ∪
        ⋃ d : ↥M.offers, {v | M.select v = some ↑d} ∩ {v | PrefersLE v (some ↑d) (some e)} := by
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
    have hc := (M.isChoice v).1
    cases hs : M.select v with
    | none => simp
    | some d =>
      rw [hs] at hc
      simp only [reduceCtorEq, false_and, false_or, Option.some.injEq]
      exact ⟨fun hd => ⟨⟨d, hc⟩, rfl, hd⟩, fun ⟨_, hh, hd⟩ => hh ▸ hd⟩
  rw [h]
  exact (M.measurableSet_selectNone.inter (measurableSet_prefersLE _ _)).union
    (MeasurableSet.iUnion fun d => (M.measurable_fiber d).inter (measurableSet_prefersLE _ _))

/-- Every finite set of offers is the offer set of a realized menu. Its selector picks, at every
valuation, an offer of the set or the outside option that maximizes utility and, among utility
maximizers, has the highest price (`IsChoice`); each non-outside fiber is measurable. The
statement leaves residual ties between equally priced maximizers unspecified. -/
theorem exists_menu_with_offers (S : Finset (Offer ι)) : ∃ M : Menu ι, M.offers = S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨∅, fun _ => none, fun v => ⟨trivial, ?_⟩, fun e => by simp⟩, rfl⟩
    intro d hd
    cases d with
    | none => exact ⟨le_rfl, fun _ => le_rfl⟩
    | some d => exact (Finset.notMem_empty d hd).elim
  | @insert e S he ih =>
    obtain ⟨M, rfl⟩ := ih
    let A : Set (Valuation ι) := {v | PrefersLE v (M.select v) (some e)}
    have hA : MeasurableSet A := M.measurableSet_prefersLE_select e
    refine ⟨⟨insert e M.offers, A.piecewise (fun _ => some e) M.select, ?_, ?_⟩, rfl⟩
    · intro v
      have hc := M.isChoice v
      have avail {d : Option (Offer ι)} (hd : Available M.offers d) :
          Available (insert e M.offers) d := by
        cases d with
        | none => trivial
        | some d => exact Finset.mem_insert_of_mem hd
      by_cases hv : v ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ hv]
        refine ⟨Finset.mem_insert_self _ _, fun d hd => ?_⟩
        have h : d = some e ∨ Available M.offers d := by
          cases d with
          | none => exact Or.inr trivial
          | some d => exact (Finset.mem_insert.mp hd).imp (congrArg some) id
        rcases h with rfl | hd'
        · exact ⟨le_rfl, fun _ => le_rfl⟩
        · exact prefersLE_trans (hc.2 d hd') hv
      · rw [Set.piecewise_eq_of_notMem _ _ _ hv]
        refine ⟨avail hc.1, fun d hd => ?_⟩
        cases d with
        | none => exact hc.2 none trivial
        | some d =>
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact prefersLE_of_not hv
          · exact hc.2 (some d) hd'
    · intro d
      classical
      by_cases h : e = d
      · subst d
        have hh : {v | A.piecewise (fun _ => some e) M.select v = some e} =
            A ∪ {v | M.select v = some e} := by
          ext v
          by_cases hv : v ∈ A <;> simp [Set.piecewise, hv]
        rw [hh]
        exact hA.union (M.measurable_fiber e)
      · have hh : {v | A.piecewise (fun _ => some e) M.select v = some d} =
            Aᶜ ∩ {v | M.select v = some d} := by
          ext v
          by_cases hv : v ∈ A <;> simp [Set.piecewise, hv, h]
        rw [hh]
        exact hA.compl.inter (M.measurable_fiber d)

/-- On a law concentrated on finitely many types, at most one non-outside entry per type
suffices to reproduce a given menu's revenue. The new menu is admissible on the whole type space,
not just on the support. -/
theorem Menu.exists_compress_of_ae_mem (M : Menu ι) (μ : Measure (Valuation ι))
    (support : Finset (Valuation ι)) (hμ : ∀ᵐ v ∂μ, v ∈ support) :
    ∃ N : Menu ι, N.offers.card ≤ support.card ∧ N.revenue μ = M.revenue μ := by
  classical
  let S := M.offers.filter fun e => ∃ v ∈ support, M.select v = some e
  obtain ⟨N, hN⟩ := exists_menu_with_offers S
  have hmeas : MeasurableSet (support : Set (Valuation ι)) := support.finite_toSet.measurableSet
  let P : Menu ι := {
    offers := S
    select := (support : Set (Valuation ι)).piecewise M.select N.select
    isChoice := by
      intro v
      by_cases hv : v ∈ (support : Set (Valuation ι))
      · rw [Set.piecewise_eq_of_mem _ _ _ hv]
        have hc := M.isChoice v
        refine IsChoice.mono hc (Finset.filter_subset _ _) ?_
        cases hs : M.select v with
        | none => trivial
        | some e =>
          have hm := hc.1
          rw [hs] at hm
          exact Finset.mem_filter.mpr ⟨hm, v, hv, hs⟩
      · rw [Set.piecewise_eq_of_notMem _ _ _ hv, ← hN]
        exact N.isChoice v
    measurable_fiber := by
      intro e
      have hf : {v | (support : Set (Valuation ι)).piecewise M.select N.select v = some e} =
          ((support : Set (Valuation ι)) ∩ {v | M.select v = some e}) ∪
          ((support : Set (Valuation ι))ᶜ ∩ {v | N.select v = some e}) := by
        ext v
        by_cases hv : v ∈ support <;> simp [Set.piecewise, hv]
      rw [hf]
      exact (hmeas.inter (M.measurable_fiber e)).union (hmeas.compl.inter (N.measurable_fiber e)) }
  refine ⟨P, ?_, ?_⟩
  · have hcard : S.card ≤ (support.image M.select).card := by
      apply Finset.card_le_card_of_injOn some
      · intro e he
        obtain ⟨v, hv, heq⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_image.mpr ⟨v, hv, heq⟩
      · intro e _ f _ hef
        exact Option.some.inj hef
    exact hcard.trans Finset.card_image_le
  · apply lintegral_congr_ae
    filter_upwards [hμ] with v hv
    change (price ((support : Set (Valuation ι)).piecewise M.select N.select v) : ℝ≥0∞) = _
    rw [Set.piecewise_eq_of_mem _ _ _ hv]

section Sharpness

/-- A type on one coordinate axis. -/
def axisValue (i : Fin 2) (x : ℝ≥0) : Valuation (Fin 2) := fun j => if j = i then x else 0

private theorem bundleValue_axisValue (i : Fin 2) (x : ℝ≥0) :
    bundleValue (axisValue i x) = x := by
  classical
  simp [bundleValue, axisValue]

/-- The mixture of the Dirac measures at `(1, 0)` and `(0, H)` with weights `H/(H+1)` and
`1/(H+1)`; for `H > 0` these are two atoms with correlated coordinates. -/
noncomputable def twoAxisLaw (H : ℝ≥0) : Measure (Valuation (Fin 2)) :=
  ((H / (H + 1) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (axisValue 0 1) +
    ((1 / (H + 1) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (axisValue 1 H)

private theorem twoAxis_lintegral (H : ℝ≥0) (f : Valuation (Fin 2) → ℝ≥0∞) :
    ∫⁻ v, f v ∂twoAxisLaw H =
      ((H / (H + 1) : ℝ≥0) : ℝ≥0∞) * f (axisValue 0 1) +
        ((1 / (H + 1) : ℝ≥0) : ℝ≥0∞) * f (axisValue 1 H) := by
  simp [twoAxisLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem twoAxis_mass_sum (H : ℝ≥0) : H / (H + 1) + 1 / (H + 1) = 1 := by
  rw [← add_div, div_self (by positivity)]

/-- The two-atom law has total mass one. -/
theorem twoAxisLaw_isProbabilityMeasure (H : ℝ≥0) : IsProbabilityMeasure (twoAxisLaw H) := by
  constructor
  have h := twoAxis_lintegral H (fun _ => 1)
  simpa only [lintegral_const, one_mul, mul_one, ← ENNReal.coe_add, twoAxis_mass_sum,
    ENNReal.coe_one] using h

/-- The two-axis example has bundle benchmark exactly one when `H ≥ 1`. -/
theorem bundleRevenue_twoAxisLaw (H : ℝ≥0) (hH : 1 ≤ H) : bundleRevenue (twoAxisLaw H) = 1 := by
  classical
  have posted (t : ℝ≥0) : postedRevenue (twoAxisLaw H) t =
      ↑(H / (H + 1) * (if t ≤ 1 then t else 0) +
        1 / (H + 1) * (if t ≤ H then t else 0) : ℝ≥0) := by
    rw [postedRevenue, ← lintegral_indicator_const (measurableSet_bundleTail t)]
    rw [twoAxis_lintegral]
    simp only [Set.indicator_apply, mem_ofPred_eq, bundleValue_axisValue, ENNReal.coe_add,
      ENNReal.coe_mul]
    split_ifs <;> simp
  have hp : (1 : ℝ≥0) / (H + 1) * H ≤ 1 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0 < H + 1)).2 (by simp)
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [posted]
    by_cases ht : t ≤ 1
    · rw [ite_eq_left ht, ite_eq_left (ht.trans hH), ← add_mul, twoAxis_mass_sum, one_mul]
      exact_mod_cast ht
    · by_cases ht' : t ≤ H
      · rw [ite_eq_right ht, ite_eq_left ht', mul_zero, zero_add]
        exact_mod_cast (mul_le_mul_of_nonneg_left ht' (zero_le : 0 ≤ 1 / (H + 1))).trans hp
      · simp [ht, ht']
  · refine le_iSup_of_le (1 : ℝ≥0) ?_
    rw [posted, ite_eq_left le_rfl, ite_eq_left hH, mul_one, mul_one, twoAxis_mass_sum]
    exact le_rfl

private def axisOffer (i : Fin 2) (t : ℝ≥0) : Offer (Fin 2) :=
  ⟨axisValue i 1, fun j => by unfold axisValue; split <;> simp, t⟩

private theorem utility_axisOffer (v : Valuation (Fin 2)) (i : Fin 2) (t : ℝ≥0) :
    utility v (some (axisOffer i t)) = (v i : ℝ) - t := by
  simp [utility, axisOffer, axisValue, ite_mul]

open scoped Classical in
private theorem chosen_axisOffer {i j : Fin 2} (hij : i ≠ j) {t s : ℝ≥0}
    (ht : 0 < t) (hs : 0 < s) {M : Finset (Offer (Fin 2))} {c : Option (Offer (Fin 2))}
    (hM : M = {axisOffer i t, axisOffer j s}) (hc : IsChoice M (axisValue i t) c) :
    c = some (axisOffer i t) := by
  classical
  subst M
  have h := hc.2 (some (axisOffer i t)) (Finset.mem_insert_self _ _)
  have hu : utility (axisValue i t) (some (axisOffer i t)) = 0 := by
    simp [utility_axisOffer, axisValue]
  cases c with
  | none => exact (not_le_of_gt ht (h.2 hu)).elim
  | some e =>
    have he := hc.1
    change e ∈ ({axisOffer i t, axisOffer j s} : Finset _) at he
    rcases Finset.mem_insert.mp he with rfl | he
    · rfl
    · have he' := Finset.mem_singleton.mp he
      subst e
      have h' := h.1
      rw [hu, utility_axisOffer] at h'
      have hn : ¬j = i := Ne.symm hij
      change 0 ≤ ((axisValue i t j : ℝ≥0) : ℝ) - (s : ℝ) at h'
      simp only [axisValue, hn, ↓reduceIte, NNReal.coe_zero, zero_sub, Left.nonneg_neg_iff] at h'
      exact (not_le_of_gt hs h').elim

private theorem price_le_value (M : Menu ι) (v : Valuation ι) :
    price (M.select v) ≤ bundleValue v := by
  have h := M.isChoice v
  cases hs : M.select v with
  | none => exact zero_le
  | some e =>
    rw [hs] at h
    exact price_le_bundleValue_of_isChoice h

/-- For `H ≥ 1`, the supremal revenue of menus with at most two non-outside offers under the
two-axis law is `2H/(H+1)`, while its bundle benchmark is `1` (`bundleRevenue_twoAxisLaw`). -/
theorem menuRevenue_twoAxisLaw (H : ℝ≥0) (hH : 1 ≤ H) :
    menuRevenue (twoAxisLaw H) 2 = ↑(2 * H / (H + 1) : ℝ≥0) := by
  -- No menu earns more than the expected bundle value, and the two singleton offers at prices
  -- `1` and `H` earn exactly that.
  classical
  have ht : (0 : ℝ≥0) < 1 := zero_lt_one
  have hs : 0 < H := ht.trans_le hH
  have halg : H / (H + 1) * 1 + 1 / (H + 1) * H = 2 * H / (H + 1) := by
    rw [mul_one, one_div, mul_comm (H + 1)⁻¹ H, ← div_eq_mul_inv, ← add_div, two_mul]
  have hvalue : ∫⁻ v, (bundleValue v : ℝ≥0∞) ∂twoAxisLaw H =
      ↑(2 * H / (H + 1) : ℝ≥0) := by
    rw [twoAxis_lintegral, bundleValue_axisValue, bundleValue_axisValue]
    exact_mod_cast halg
  apply le_antisymm
  · rw [← hvalue]
    exact iSup_le fun M => iSup_le fun _ => lintegral_mono fun v =>
      ENNReal.coe_le_coe.mpr (price_le_value M v)
  · obtain ⟨M, hM⟩ := exists_menu_with_offers {axisOffer 0 1, axisOffer 1 H}
    have ha := chosen_axisOffer (by decide : (0 : Fin 2) ≠ 1) ht hs hM
      (M.isChoice (axisValue 0 1))
    have hb := chosen_axisOffer (by decide : (1 : Fin 2) ≠ 0) hs ht
      (hM.trans (by ext e; simp [or_comm])) (M.isChoice (axisValue 1 H))
    have hrev : M.revenue (twoAxisLaw H) = ↑(2 * H / (H + 1) : ℝ≥0) := by
      rw [Menu.revenue, twoAxis_lintegral, ha, hb]
      exact_mod_cast halg
    rw [← hrev]
    refine le_iSup_of_le M (le_iSup_of_le ?_ le_rfl)
    rw [hM]
    exact (Finset.card_insert_le _ _).trans (by simp)

/-- Every coefficient strictly below two fails to bound `REV[2]` by that multiple of `BREV`.
The comparison is phrased additively since the family has `BREV = 1`. -/
theorem twoAxisLaw_approaches_two (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ H : ℝ≥0, 1 ≤ H ∧ (2 : ℝ≥0∞) < menuRevenue (twoAxisLaw H) 2 + (ε : ℝ≥0∞) := by
  let H : ℝ≥0 := 2 / ε + 1
  have hH : 1 ≤ H := le_add_self
  have hden : 0 < H + 1 := by positivity
  have hgap : 2 / (H + 1) < ε := by
    apply (div_lt_iff₀ hden).mpr
    rw [mul_comm ε]
    calc
      (2 : ℝ≥0) = (2 / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
      _ < (H + 1) * ε := by
        apply mul_lt_mul_of_pos_right _ hε
        exact (lt_add_of_pos_right _ zero_lt_one).trans (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨H, hH, ?_⟩
  rw [menuRevenue_twoAxisLaw H hH, ← ENNReal.coe_add]
  apply ENNReal.coe_lt_coe.mpr
  calc
    (2 : ℝ≥0) = 2 * H / (H + 1) + 2 / (H + 1) := by
      rw [← add_div]
      have he : 2 * H + 2 = (2 : ℝ≥0) * (H + 1) := by simp only [mul_add, mul_one]
      rw [he, mul_div_cancel_right₀ _ hden.ne']
    _ < 2 * H / (H + 1) + ε := add_lt_add_right hgap _

end Sharpness

end MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
