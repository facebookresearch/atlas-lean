/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import MathlibExt.Probability.Distributions.Multinomial
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous offspring production

The model uses fresh independent exponential clocks at each event. Recovery ends the sequence;
a birth adds one child of the winning type. The offspring law counts the births before recovery.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
open MathlibExt.Probability.MultitypeGaltonWatson

namespace MathlibExt.Biology.Epidemiology.ContinuousOffspring

variable {ι : Type*} [Fintype ι]

-- Only positive rates run clocks. A tie contributes to no winning event.
private noncomputable def clockWinMass (q : ι → ℝ) (a : ι) : ℝ≥0∞ :=
  if ha : 0 < q a then
    (Measure.pi fun k : {i // 0 < q i} => expMeasure (q k))
      {t | ∀ k, k ≠ ⟨a, ha⟩ → t ⟨a, ha⟩ < t k}
  else 0

private lemma clockWinMass_eq {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (a : ι) :
    clockWinMass q a = ENNReal.ofReal (q a / ∑ i, q i) := by
  by_cases ha : 0 < q a
  · let A := {i // 0 < q i}
    let b : A := ⟨a, ha⟩
    let P := Measure.pi fun k : A => expMeasure (q k)
    have (i : A) : IsProbabilityMeasure (expMeasure (q i)) := isProbabilityMeasure_expMeasure i.2
    have : IsProbabilityMeasure P := by unfold P; infer_instance
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨b⟩).ne'
    let e : Fin (n + 1) ≃ A := (Fintype.equivFinOfCardEq hn).symm
    have hi : iIndepFun (fun i : A => (Function.eval i : (A → ℝ) → ℝ)) P :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    obtain ⟨J, -, hJ, -, -, hw, -⟩ := competing_exponential_clocks
      (fun i => q (e i)) (fun i => (e i).2) (fun i => measurable_pi_apply (e i))
      (fun i => (measurePreserving_eval (fun k : A => expMeasure (q k)) (e i)).hasLaw)
      (hi.precomp e.injective)
    have he : {t : A → ℝ | ∀ k, k ≠ b → t b < t k} =ᵐ[P] J ⁻¹' {e.symm b} := by
      filter_upwards [hJ] with t ht
      rw [ht.1] at ht
      change (∀ k, k ≠ b → t b < t k) ↔ J t = e.symm b
      rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply]
      constructor
      · intro h
        by_contra hne
        have hne' : e.symm b ≠ J t := fun h' => hne (by rw [← h', Equiv.apply_symm_apply])
        exact (h _ hne).not_ge (by simpa using (ht.2 _ hne').le)
      · intro h k hk
        obtain ⟨l, rfl⟩ := e.surjective k
        rw [← h]
        exact ht.2 l (fun hl => hk (hl ▸ h))
    have hsum : ∑ i, q (e i) = ∑ i, q i := by
      have hz : ∑ k : {i // ¬ 0 < q i}, q k = 0 :=
        sum_eq_zero fun k _ => le_antisymm (not_lt.mp k.2) (hq k)
      rw [e.sum_comp (fun k : A => q k),
        ← Fintype.sum_subtype_add_sum_subtype (fun k => 0 < q k) q, hz, add_zero]
    rw [clockWinMass, dite_eq_left ha, measure_congr he,
      ← ofReal_measureReal (measure_ne_top P _), hw, hsum, Equiv.apply_symm_apply]
  · rw [clockWinMass, dite_eq_right ha, le_antisymm (not_lt.mp ha) (hq a), zero_div,
      ENNReal.ofReal_zero]

private local instance instClockMeasurable : MeasurableSpace (Option ι) := ⊤
private local instance instClockSingleton : MeasurableSingletonClass (Option ι) :=
  ⟨fun _ => trivial⟩

private noncomputable def firstClockLaw (γ : ℝ) (r : ι → ℝ) : Measure (Option ι) :=
  Measure.sum fun a => clockWinMass (fun b => b.elim γ r) a • Measure.dirac a

variable {γ : ℝ} {r : ι → ℝ}

private lemma firstClockLaw_apply (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) (a : Option ι) :
    firstClockLaw γ r {a} = ENNReal.ofReal (a.elim γ r / (γ + ∑ j, r j)) := by
  have hq : ∀ b : Option ι, 0 ≤ b.elim γ r := by
    rintro (_ | j)
    · exact hγ.le
    · exact hr j
  rw [firstClockLaw, Measure.sum_smul_dirac_singleton, clockWinMass_eq hq, Fintype.sum_option]
  rfl

variable [DecidableEq ι]

/-- The count measure for a finite set of child types, real recovery rate $\gamma$ and real
birth rates $r_j$. Each step races independent exponential clocks of the positive rates. Clocks
restart independently after a birth. A count vector $x$ has the mass of $\sum_j x_j$ draws
with histogram $x$ and no recovery, followed by recovery. Nonpositive rates never win; the
measure is zero if $\gamma \le 0$. With no child types the only count vector is empty.

Source: [G. E. Leventhal, A. L. Hill, M. A. Nowak and S. Bonhoeffer, *Evolution and emergence
of infectious diseases in theoretical and real-world networks* (Methods, Branching process
calculations for disease emergence in networks) (not read; unverified)][leventhal2015emergence]. -/
public noncomputable def offspringLawOfClocks (γ : ℝ) (r : ι → ℝ) : Measure (ι → ℕ) :=
  let W := firstClockLaw γ r
  Measure.sum fun x : ι → ℕ =>
    (W {none} * (Measure.pi fun _ : Fin (∑ j, x j) => W)
      {u | (fun a => #{k | u k = a}) = fun a : Option ι => a.elim 0 x}) • Measure.dirac x

private lemma offspringLaw_singleton (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) (x : ι → ℕ) :
    offspringLawOfClocks γ r {x} = ENNReal.ofReal (γ / (γ + ∑ j, r j) *
      multinomialReal (∑ j, x j) (fun j => r j / (γ + ∑ k, r k)) x) := by
  let W := firstClockLaw γ r
  let d := γ + ∑ j, r j
  have hd : 0 < d := add_pos_of_pos_of_nonneg hγ (sum_nonneg fun j _ => hr j)
  have hw (a : Option ι) : 0 ≤ a.elim γ r / d := by
    apply div_nonneg _ hd.le
    cases a with
    | none => exact hγ.le
    | some j => exact hr j
  have : IsProbabilityMeasure W := by
    constructor
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp_rw [show ∀ a, W {a} = ENNReal.ofReal (a.elim γ r / d) from firstClockLaw_apply hγ hr]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a), ← sum_div, Fintype.sum_option]
    exact (congrArg ENNReal.ofReal (div_self hd.ne')).trans ENNReal.ofReal_one
  let m := ∑ j, x j
  let y (a : Option ι) := a.elim 0 x
  have hi : iIndepFun (fun i : Fin m => (Function.eval i : (Fin m → Option ι) → Option ι))
      (Measure.pi fun _ => W) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hh := hi.hasLaw_fin_histogram fun i => (measurePreserving_eval (fun _ : Fin m => W) i).hasLaw
  have hp := hh.measure_eq (p := (· = y)) (measurableSet_singleton _)
  simp only [Set.ofPred_eq_eq_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), multinomial_apply] at hp
  have hw' (a : Option ι) : W.real {a} = a.elim γ r / d := by
    rw [measureReal_def, firstClockLaw_apply hγ hr, ENNReal.toReal_ofReal (hw a)]
  have hy : ∑ a, y a = m := by simp [Fintype.sum_option, y, m]
  rw [offspringLawOfClocks, Measure.sum_smul_dirac_singleton, hp, firstClockLaw_apply hγ hr,
    ← ENNReal.ofReal_mul (hw none), multinomialReal_eq_factorial_div hy,
    multinomialReal_eq_factorial_div (x := x) rfl, Fintype.prod_option, Fintype.prod_option]
  simp [hw', y, d, m]

-- Regroup the nonnegative integral by total offspring, including the empty histogram.
private lemma lintegral_offspringLaw (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j)
    (f : (ι → ℕ) → ℝ) (hf : ∀ x, 0 ≤ f x) {y : ℝ}
    (h : HasSum (fun n => γ / (γ + ∑ k, r k) * ∑ x ∈ piAntidiag univ n,
      f x * multinomialReal n (fun j => r j / (γ + ∑ k, r k)) x) y) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂offspringLawOfClocks γ r = ENNReal.ofReal y := by
  have hd : 0 < γ + ∑ j, r j := add_pos_of_pos_of_nonneg hγ (sum_nonneg fun j _ => hr j)
  have hp := fun j => div_nonneg (hr j) hd.le
  have hc := (div_pos hγ hd).le
  have hnn := fun n (x : ι → ℕ) => mul_nonneg (hf x) (multinomialReal_nonneg (N := n) hp x)
  rw [lintegral_countable', ← tsum_fiberwise _ (fun x : ι → ℕ => ∑ j, x j),
    ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg hc (sum_nonneg fun x _ => hnn n x)) h.summable]
  refine tsum_congr fun n => ?_
  have he : (fun x : ι → ℕ => ∑ j, x j) ⁻¹' {n} = ↑(piAntidiag (Finset.univ : Finset ι) n) := by
    ext; simp
  rw [he]
  refine (Finset.tsum_subtype (piAntidiag univ n)
    (fun x : ι → ℕ => ENNReal.ofReal (f x) * offspringLawOfClocks γ r {x})).trans ?_
  rw [ENNReal.ofReal_mul hc,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn n x), mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [offspringLaw_singleton hγ hr, (mem_piAntidiag.mp hx).1, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul (hf x), mul_left_comm]

private lemma lintegral_offspringPgf (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j)
    {s : ι → ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∫⁻ x, ENNReal.ofReal (∏ j, s j ^ x j) ∂offspringLawOfClocks γ r =
      ENNReal.ofReal (γ / (γ + ∑ j, r j * (1 - s j))) := by
  let d := γ + ∑ j, r j
  let p := fun j => r j / d
  let z := ∑ j, p j * s j
  have hd : 0 < d := add_pos_of_pos_of_nonneg hγ (sum_nonneg fun j _ => hr j)
  have hp (j) : 0 ≤ p j := div_nonneg (hr j) hd.le
  have hz : 0 ≤ z := sum_nonneg fun j _ => mul_nonneg (hp j) (hs.1 j)
  have hz' : z < 1 := by
    refine lt_of_le_of_lt (sum_le_sum fun j _ => mul_le_of_le_one_right (hp j) (hs.2 j)) ?_
    simp only [p, ← sum_div]
    exact (div_lt_one hd).2 (lt_add_of_pos_left _ hγ)
  have he : γ / (γ + ∑ j, r j * (1 - s j)) = γ / d * (1 - z)⁻¹ := by
    have hdz : d * (1 - z) = γ + ∑ j, r j * (1 - s j) := by
      rw [mul_sub, mul_one, show d * z = ∑ j, r j * s j by
        simp only [z, p, mul_sum, ← mul_assoc, mul_div_cancel₀ _ hd.ne']]
      simp only [mul_sub, mul_one, sum_sub_distrib, d, add_sub_assoc]
    rw [← hdz, div_mul_eq_div_div, div_eq_mul_inv (γ / d)]
  rw [he]
  apply lintegral_offspringLaw hγ hr _ (fun x => prod_nonneg fun j _ => pow_nonneg (hs.1 j) _)
  refine ((hasSum_geometric_of_lt_one hz hz').mul_left (γ / d)).congr_fun fun n => ?_
  rw [show z ^ n = _ from (sum_multinomialReal_eq_pow n (fun j => p j * s j)).symm]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  simp only [multinomialReal, (mem_piAntidiag.mp hx).1, ite_true, mul_pow, prod_mul_distrib, p, d]
  ring

private lemma offspringLaw_isProbability (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) :
    IsProbabilityMeasure (offspringLawOfClocks γ r) := by
  have h := lintegral_offspringPgf hγ hr (s := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨by simpa [div_self hγ.ne'] using h⟩

private lemma offspringLaw_total (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) (n : ℕ) :
    offspringLawOfClocks γ r {x | ∑ j, x j = n} =
      ENNReal.ofReal (γ / (γ + ∑ j, r j) * ((∑ j, r j) / (γ + ∑ j, r j)) ^ n) := by
  have hd : 0 < γ + ∑ j, r j := add_pos_of_pos_of_nonneg hγ (sum_nonneg fun j _ => hr j)
  have he : {x : ι → ℕ | ∑ j, x j = n} = ↑(piAntidiag (Finset.univ : Finset ι) n) := by ext; simp
  rw [he, ← sum_measure_singleton, sum_div, ← sum_multinomialReal_eq_pow,
    mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (div_pos hγ hd).le
      (multinomialReal_nonneg (fun j => div_nonneg (hr j) hd.le) x))]
  exact sum_congr rfl fun x hx => by rw [offspringLaw_singleton hγ hr, (mem_piAntidiag.mp hx).1]

private lemma offspringLaw_cond (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) (hΛ : 0 < ∑ j, r j)
    (n : ℕ) (x : ι → ℕ) :
    (offspringLawOfClocks γ r)[{x} | {y | ∑ j, y j = n}] =
      ENNReal.ofReal (multinomialReal n (fun j => r j / ∑ k, r k) x) := by
  rw [cond_apply (Set.to_countable _).measurableSet, offspringLaw_total hγ hr]
  by_cases hx : ∑ j, x j = n
  · let d := γ + ∑ j, r j
    have hd : 0 < d := add_pos hγ hΛ
    have hpos := mul_pos (div_pos hγ hd) (pow_pos (div_pos hΛ hd) n)
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hx),
      offspringLaw_singleton hγ hr, hx]
    refine Eq.trans ?_ (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top)
    rw [← ENNReal.ofReal_mul hpos.le]
    congr 2
    have hmul (j) : r j / d = (∑ k, r k) / d * (r j / ∑ k, r k) := by field_simp
    change γ / d * multinomialReal n (fun j => r j / d) x = _
    simp only [multinomialReal, hx, ite_true, hmul, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, d]
    ring
  · rw [Set.inter_singleton_eq_empty.mpr hx, measure_empty, mul_zero,
      multinomialReal_of_sum_ne hx, ENNReal.ofReal_zero]

private lemma offspringLaw_mean (hγ : 0 < γ) (hr : ∀ j, 0 ≤ r j) (j : ι) :
    ∫⁻ x, (x j : ℝ≥0∞) ∂offspringLawOfClocks γ r = ENNReal.ofReal (r j / γ) := by
  let d := γ + ∑ j, r j
  let z := (∑ j, r j) / d
  have hΛ : 0 ≤ ∑ j, r j := sum_nonneg fun k _ => hr k
  have hd : 0 < d := add_pos_of_pos_of_nonneg hγ hΛ
  have hz : 0 ≤ z := div_nonneg hΛ hd.le
  have hz' : z < 1 := (div_lt_one hd).2 (lt_add_of_pos_left _ hγ)
  simp_rw [← ENNReal.ofReal_natCast]
  apply lintegral_offspringLaw hγ hr _ (fun x => Nat.cast_nonneg _)
  simp_rw [sum_mul_multinomialReal_eq, ← sum_div]
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.add_sub_cancel]
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one (r := z)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hz])).add (hasSum_geometric_of_lt_one hz hz')
  have he : r j / γ = γ / d * (r j / d) * (z / (1 - z) ^ 2 + (1 - z)⁻¹) := by
    have he' : 1 - z = γ / d := by
      dsimp [z]
      rw [← div_self hd.ne', ← sub_div, show d - ∑ k, r k = γ by simp [d]]
    rw [he']
    dsimp [z]
    field_simp
    dsimp [d]
    ring
  rw [he]
  refine (hg.mul_left (γ / d * (r j / d))).congr_fun fun n => ?_
  dsimp [z, d]
  push_cast
  ring

private lemma singleType_fixedPoint {R x : ℝ} (hR : 0 ≤ R) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x = 1 / (1 + R * (1 - x)) ↔ (R * x - 1) * (x - 1) = 0 := by
  have hd := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hR (sub_nonneg.mpr hx.2))
  rw [eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

private lemma singleType_prob {R q : ℝ} (hR : 0 ≤ R)
    (h : IsLeast {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x = 1 / (1 + R * (1 - x))} q) :
    (R = 0 → q = 1 ∧ 1 - q = 0) ∧
    (0 < R → q = min 1 (1 / R) ∧ 1 - q = max 0 (1 - 1 / R)) := by
  obtain ⟨hq, hfix⟩ := h.1
  constructor
  · rintro rfl
    simp at hfix
    simp [hfix]
  intro hpos
  have hqmin : q = min 1 (1 / R) := by
    refine le_antisymm (le_min hq.2 ?_) ?_
    · rcases le_total 1 (1 / R) with hle | hle
      · exact hq.2.trans hle
      have hm : 1 / R ∈ Set.Icc (0 : ℝ) 1 := ⟨(one_div_pos.mpr hpos).le, hle⟩
      exact h.2 ⟨hm, (singleType_fixedPoint hR hm).mpr (by rw [mul_one_div_cancel hpos.ne',
        sub_self, zero_mul])⟩
    · rcases mul_eq_zero.mp ((singleType_fixedPoint hR hq).mp hfix) with hroot | hroot
      · rw [show q = 1 / R from (eq_div_iff hpos.ne').mpr ((mul_comm q R).trans
          (sub_eq_zero.mp hroot))]
        exact min_le_right _ _
      · rw [sub_eq_zero.mp hroot]
        exact min_le_left _ _
  refine ⟨hqmin, ?_⟩
  rw [hqmin]
  rcases le_total 1 (1 / R) with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), sub_self]
  · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]

omit [DecidableEq ι] [Fintype ι] in
private lemma singleType_isLeast {F : (ι → ℝ) → ι → ℝ} {q : ι → ℝ} {R : ℝ}
    (h : IsLeast {s | s ∈ Set.Icc (0 : ι → ℝ) 1 ∧ s = F s} q) (i : ι) [Subsingleton ι]
    (hF : ∀ s, F s i = 1 / (1 + R * (1 - s i))) :
    IsLeast {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x = 1 / (1 + R * (1 - x))} (q i) := by
  refine ⟨⟨⟨h.1.1.1 i, h.1.1.2 i⟩, (congrFun h.1.2 i).trans (hF q)⟩, ?_⟩
  rintro x ⟨hx, he⟩
  have he' : (fun _ : ι => x) = F (fun _ => x) := by
    funext j
    rw [Subsingleton.elim j i, hF]
    exact he
  exact h.2 ⟨⟨fun _ => hx.1, fun _ => hx.2⟩, he'⟩ i

/-- For a finite type set, a positive recovery rate `γ` and nonnegative birth rates `r i j`,
the independent restarted clocks give probability laws with generating functions
`Fᵢ(s) = γ / (γ + ∑ⱼ rᵢⱼ (1 - sⱼ)) = 1 / (1 + ∑ⱼ Rᵢⱼ (1 - sⱼ))` on the unit cube.
The mean numbers are `Rᵢⱼ = rᵢⱼ / γ`. The total is geometric on the naturals with mean `∑ⱼ Rᵢⱼ`;
for positive total rate `Λᵢ = ∑ⱼ rᵢⱼ`, counts conditional on total `n` are multinomial with
weights `rᵢⱼ / Λᵢ`. The extinction vector from single ancestors is the least fixed point of `F`
in the cube. In one type, the fixed point equation factors as `(R x - 1)(x - 1) = 0`.
For `R > 0`, extinction and emergence have probabilities `min(1, 1/R)` and `max(0, 1 - 1/R)`;
for `R = 0` these probabilities are `1` and `0`. The empty type set has no starting type.

Source: [G. E. Leventhal, A. L. Hill, M. A. Nowak and S. Bonhoeffer, *Evolution and emergence
of infectious diseases in theoretical and real-world networks* (Methods, Branching process
calculations for disease emergence in networks) (not read; unverified)][leventhal2015emergence]. -/
public theorem offspringGeneratingFunction (hγ : 0 < γ) {r : ι → ι → ℝ}
    (hr : ∀ i j, 0 ≤ r i j) :
    let ν := fun i => offspringLawOfClocks γ (r i)
    let Λ := fun i => ∑ j, r i j
    let R := fun i j => r i j / γ
    let F := fun (s : ι → ℝ) i => 1 / (1 + ∑ j, R i j * (1 - s j))
    (∀ i, IsProbabilityMeasure (ν i)) ∧
    (∀ s ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i,
      genFun ν s i = γ / (γ + ∑ j, r i j * (1 - s j)) ∧ genFun ν s i = F s i) ∧
    (∀ i j, meanMatrix ν i j = ENNReal.ofReal (R i j)) ∧
    (∀ i, (∫⁻ x, (↑(∑ j, x j) : ℝ≥0∞) ∂ν i) = ENNReal.ofReal (∑ j, R i j)) ∧
    (∀ i n, ν i {x | ∑ j, x j = n} =
      ENNReal.ofReal (γ / (γ + Λ i) * (Λ i / (γ + Λ i)) ^ n)) ∧
    (∀ i, 0 < Λ i → ∀ n x, (ν i)[{x} | {y | ∑ j, y j = n}] =
      ENNReal.ofReal (multinomialReal n (fun j => r i j / Λ i) x)) ∧
    IsLeast {s | s ∈ Set.Icc (0 : ι → ℝ) 1 ∧ s = F s} (extinctionProb ν) ∧
    (Subsingleton ι → ∀ i,
      let R₀ := R i i
      let q := extinctionProb ν i
      (∀ x ∈ Set.Icc (0 : ℝ) 1, x = 1 / (1 + R₀ * (1 - x)) ↔ (R₀ * x - 1) * (x - 1) = 0) ∧
      IsLeast {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x = 1 / (1 + R₀ * (1 - x))} q ∧
      (R₀ = 0 → q = 1 ∧ 1 - q = 0) ∧
      (0 < R₀ → q = min 1 (1 / R₀) ∧ 1 - q = max 0 (1 - 1 / R₀))) := by
  intro ν Λ R F
  have hν (i) : IsProbabilityMeasure (ν i) := offspringLaw_isProbability hγ (hr i)
  have hgen (s : ι → ℝ) (hs : s ∈ Set.Icc 0 1) (i : ι) :
      genFun ν s i = γ / (γ + ∑ j, r i j * (1 - s j)) ∧ genFun ν s i = F s i := by
    have ht : 0 ≤ ∑ j, r i j * (1 - s j) :=
      sum_nonneg fun j _ => mul_nonneg (hr i j) (sub_nonneg.mpr (hs.2 j))
    have he : genFun ν s i = γ / (γ + ∑ j, r i j * (1 - s j)) := by
      rw [genFun, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => prod_nonneg fun j _ => pow_nonneg (hs.1 j) _)
        (measurable_of_countable _).aestronglyMeasurable, lintegral_offspringPgf hγ (hr i) hs,
        ENNReal.toReal_ofReal (div_nonneg hγ.le (add_nonneg hγ.le ht))]
    refine ⟨he, he.trans ?_⟩
    simp only [F, R, div_mul_eq_mul_div, ← sum_div]
    rw [one_add_div hγ.ne', one_div_div]
  have hleast : IsLeast {s | s ∈ Set.Icc (0 : ι → ℝ) 1 ∧ s = F s} (extinctionProb ν) := by
    convert isLeast_extinctionProb ν using 1
    ext s
    refine and_congr_right fun hs => ?_
    rw [show genFun ν s = F s from funext fun i => (hgen s hs i).2, eq_comm]
  refine ⟨hν, hgen, fun i j => offspringLaw_mean hγ (hr i) j, ?_,
    fun i => offspringLaw_total hγ (hr i), fun i => offspringLaw_cond hγ (hr i), hleast, ?_⟩
  · intro i
    simp only [Nat.cast_sum]
    rw [lintegral_finsetSum _ (fun j _ => measurable_of_countable _),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hr i j) hγ.le)]
    exact sum_congr rfl fun j _ => offspringLaw_mean hγ (hr i) j
  · intro hι i
    have hR := div_nonneg (hr i i) hγ.le
    have h := singleType_isLeast (R := R i i) hleast i fun s => by
      simp only [F, sum_eq_single i (fun j _ hne => (hne (hι.elim j i)).elim)
        (fun hi => (hi (mem_univ _)).elim)]
    exact ⟨fun _ hx => singleType_fixedPoint hR hx, h, singleType_prob hR h⟩

end MathlibExt.Biology.Epidemiology.ContinuousOffspring
