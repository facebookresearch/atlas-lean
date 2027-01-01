/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SignalStrengtheningSignalStrengtheningProperties
import Mathlib.Algebra.MvPolynomial.Funext
import all Domains.Economics.SignalStrengthening
import all Domains.Economics.StrongBlackwellDominance

/-!
# Sufficiency and martingale comparisons of partitions

Splitting a realization leaves every decision value unchanged precisely when each piece has
state likelihoods proportional to those of the original realization. The experiment then
redistributes mass only among copies of the same posterior. For martingale dominance this
criterion applies after pooling realizations with the same posterior. To see why the
quantifier over priors matters, clear the denominators in the martingale condition: it becomes
a polynomial identity on the positive orthant. Setting the linear form for one posterior to
zero isolates the contribution from its pool, since distinct normalized forms are not
proportional.

## References

* [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (§III.A–C, Theorem 2
  and Corollary 1)][brooks2024comparisons] (not read; unverified).
-/

open Domains.Economics.SignalStrengthening MathlibExt.Economics.StrongBlackwellDominanceWanted
open MathlibExt.Economics.SignalStrengtheningWanted

namespace MathlibExt.Economics.StrengthenedComparisonsWanted

open MvPolynomial in
section

private noncomputable def linForm {Ω : Type*} [Fintype Ω] (b : Ω → ℝ) : MvPolynomial Ω ℝ :=
  ∑ i, X i * C (b i)

private theorem eval_form {Ω : Type*} [Fintype Ω] (b x : Ω → ℝ) :
    eval x (linForm b) = ∑ i, x i * b i := by simp [linForm]

private theorem form_coordinate {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (b : Ω → ℝ) (i : Ω) :
    eval (Pi.single i 1) (linForm b) = b i := by
  rw [eval_form, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Clearing denominators on the positive orthant identifies a polynomial. Restricting to
one denominator's zero hyperplane leaves exactly its numerator times nonzero factors. -/
private theorem isolate_rows {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (b c : ι → Ω → ℝ)
    (μ : Ω → ℝ) (hnorm : ∀ i ∈ I, ∑ ω, μ ω * b i ω = 1)
    (hpos : ∀ (x : Ω → ℝ), (∀ ω, 0 < x ω) → ∀ i ∈ I, 0 < ∑ ω, x ω * b i ω)
    (hdist : Set.InjOn b I) (y : Ω → ℝ)
    (hbal : ∀ (x : Ω → ℝ), (∀ ω, 0 < x ω) → ∀ ω,
      ∑ i ∈ I, b i ω * (∑ w, x w * c i w) / (∑ w, x w * b i w) = y ω) :
    ∀ i ∈ I, ∀ ω, c i ω = b i ω * ∑ w, μ w * c i w := by
  classical
  have hid (w : Ω) : (∑ j ∈ I, C (b j w) * linForm (c j) *
        ∏ k ∈ I.erase j, linForm (b k)) = C (y w) * ∏ k ∈ I, linForm (b k) := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
    intro x hx
    have hx' (v : Ω) : 0 < x v := hx v (Set.mem_univ _)
    simp only [map_sum, map_mul, map_prod, eval_C, eval_form]
    rw [← hbal x hx' w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_prod_erase I (fun k => ∑ v, x v * b k v) hj]
    field_simp [(hpos x hx' j hj).ne']
  intro i hi
  let h (v : Ω) : MvPolynomial Ω ℝ := X v - C (μ v) * linForm (b i)
  let H := aeval (R := ℝ) h
  have hsub (a : Ω → ℝ) : H (linForm a) = linForm a - linForm (b i) * C (∑ v, μ v * a v) := by
    change aeval h (linForm a) = _
    simp only [linForm, map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, h, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hzero : H (linForm (b i)) = 0 := by simp [hsub, hnorm i hi]
  have hn (j : ι) (hj : j ∈ I.erase i) : H (linForm (b j)) ≠ 0 := by
    obtain ⟨hji, hjI⟩ := Finset.mem_erase.mp hj
    rw [hsub, hnorm j hjI, map_one, mul_one, sub_ne_zero]
    intro heq
    apply hji (hdist hjI hi _)
    funext v
    simpa only [form_coordinate] using congrArg (eval (Pi.single v 1)) heq
  obtain ⟨w, hw⟩ : ∃ w, b i w ≠ 0 := by
    by_contra! hz
    simpa [hz] using hnorm i hi
  have heq := congrArg H (hid w)
  simp only [map_sum, map_mul, map_prod] at heq
  rw [Finset.prod_eq_zero hi hzero, mul_zero, Finset.sum_eq_single i] at heq
  · have hC : H (C (b i w)) ≠ 0 := by simpa [H] using hw
    have hz := (mul_eq_zero.mp heq).resolve_right (Finset.prod_ne_zero_iff.mpr hn)
    have hc := (mul_eq_zero.mp hz).resolve_left hC
    rw [hsub, sub_eq_zero] at hc
    intro v
    simpa only [map_mul, eval_C, form_coordinate] using congrArg (eval (Pi.single v 1)) hc
  · intro j hj hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) hzero, mul_zero]
  · exact fun hnot => (hnot hi).elim

end

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private abbrev Cell (Ω : Type*) := Set (Ω × ℝ)

private theorem sum_join_cells {G : Type*} [AddCommMonoid G] (p q : Signal Ω)
    (f : Cell Ω → G) (hf : f ∅ = 0) :
    ∑ u ∈ (Signal.join Ω p q).realizations, f u =
      ∑ s ∈ p.realizations, ∑ t ∈ q.realizations, f (s ∩ t) := by
  classical
  let cut (i : Cell Ω × Cell Ω) := i.1 ∩ i.2
  change ∑ u ∈ ((p.realizations ×ˢ q.realizations).image cut).filter Set.Nonempty, f u = _
  rw [Finset.sum_filter, ← Finset.sum_product p.realizations q.realizations (fun i => f (cut i))]
  have hcond (u : Cell Ω) : (if u.Nonempty then f u else 0) = f u := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [hf]
    · simp [hu]
  simp only [hcond]
  apply Finset.sum_image_of_pairwise_eq_zero
  intro i hi j hj hij heq
  by_cases hne : (cut i).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hy : x ∈ cut j := heq ▸ hx
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_product.mp hj
    apply (hij (Prod.ext _ _)).elim
    · by_contra h
      exact Set.disjoint_left.mp (p.pairwise_disjoint _ hi₁ _ hj₁ h) hx.1 hy.1
    · by_contra h
      exact Set.disjoint_left.mp (q.pairwise_disjoint _ hi₂ _ hj₂ h) hx.2 hy.2
  · rwa [Set.not_nonempty_iff_eq_empty.mp hne]

private def Proportional (p q : Signal Ω) : Prop :=
  ∀ s ∈ p.realizations, ∀ t ∈ q.realizations, ∃ k : ℝ, 0 ≤ k ∧
    ∀ ω, sectionProbability Ω (s ∩ t) ω = k * sectionProbability Ω s ω

private theorem mass_split (μ : Ω → ℝ) (p q : Signal Ω) {s : Cell Ω}
    (hs : s ∈ p.realizations) :
    eventProbability Ω μ s = ∑ t ∈ q.realizations, eventProbability Ω μ (s ∩ t) := by
  unfold eventProbability
  conv_lhs => arg 2; ext ω; rw [sectionProbability_eq_sum Ω q (p.mem_subset s hs)
    (p.mem_measurable s hs) ω, Finset.mul_sum]
  exact Finset.sum_comm

omit [Nonempty Ω] in
private theorem cellValue_empty (μ : Ω → ℝ) (D : DecisionProblem Ω) : cellValue Ω μ D ∅ = 0 := by
  obtain ⟨a, -, ha⟩ := exists_cellValue_eq Ω μ D ∅
  delta payoff at ha
  simpa only [sectionProbability_empty, mul_zero, zero_mul, Finset.sum_const_zero] using ha

private theorem row_le (μ : Ω → ℝ) (D : DecisionProblem Ω) (p q : Signal Ω) {s : Cell Ω}
    (hs : s ∈ p.realizations) :
    cellValue Ω μ D s ≤ ∑ t ∈ q.realizations, cellValue Ω μ D (s ∩ t) :=
  cellValue_le_sum Ω μ D _ _ _ (sectionProbability_eq_sum Ω q (p.mem_subset s hs)
    (p.mem_measurable s hs))

private theorem row_eq_of_sufficient {μ : Ω → ℝ} {p q : Signal Ω} (h : sufficient Ω μ p q)
    (D : DecisionProblem Ω) {s : Cell Ω} (hs : s ∈ p.realizations) :
    cellValue Ω μ D s = ∑ t ∈ q.realizations, cellValue Ω μ D (s ∩ t) := by
  apply (Finset.sum_eq_sum_iff_of_le fun r hr => row_le μ D p q hr).mp _ s hs
  rw [← sum_join_cells _ _ _ (cellValue_empty μ D)]
  exact (h D).symm

private theorem piece_payoff_nonpos {μ : Ω → ℝ} {p q : Signal Ω} (h : sufficient Ω μ p q)
    {s t : Cell Ω} (hs : s ∈ p.realizations) (ht : t ∈ q.realizations) (a : Ω → ℝ)
    (hz : payoff Ω μ s a = 0) : payoff Ω μ (s ∩ t) a ≤ 0 := by
  classical
  let D : DecisionProblem Ω := ⟨{0, a}, ⟨0, Set.mem_insert _ _⟩, (Set.toFinite _).isCompact⟩
  have hz₀ (c : Cell Ω) : payoff Ω μ c 0 = 0 := by
    delta payoff
    simp
  have hzD (c : Cell Ω) : 0 ≤ cellValue Ω μ D c :=
    (hz₀ c).symm.le.trans (payoff_le_cellValue Ω μ D c (Set.mem_insert _ _))
  have hbase : cellValue Ω μ D s = 0 := by
    apply le_antisymm _ (hzD s)
    apply cellValue_le
    intro b hb
    rcases (Set.mem_insert_iff.mp hb) with rfl | hba
    · exact (hz₀ s).le
    · obtain rfl : b = a := hba
      exact hz.le
  have hsum := (row_eq_of_sufficient h D hs).symm.trans hbase
  have hpiece := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hzD (s ∩ r)).mp hsum t ht
  exact (payoff_le_cellValue Ω μ D _ (Set.mem_insert_of_mem _ rfl)).trans_eq hpiece

omit [Nonempty Ω] in
private theorem mass_posterior {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (s : Cell Ω) (ω : Ω) :
    eventProbability Ω μ s * posterior Ω μ s ω = μ ω * sectionProbability Ω s ω := by
  by_cases hz : eventProbability Ω μ s = 0
  · simp [hz, (eventProbability_eq_zero_iff Ω hm _).mp hz ω]
  · exact mul_div_cancel₀ _ hz

private theorem proportional_of_sufficient {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) {p q : Signal Ω}
    (h : sufficient Ω μ p q) : Proportional p q := by
  classical
  intro s hs t ht
  let m := eventProbability Ω μ
  refine ⟨m (s ∩ t) / m s, div_nonneg (eventProbability_nonneg Ω hm _)
    (eventProbability_nonneg Ω hm _), fun ω => ?_⟩
  let v := posterior Ω μ s ω
  let a (i : Ω) := (if i = ω then 1 else 0) - v
  have hpay (c : Cell Ω) : payoff Ω μ c a = μ ω * sectionProbability Ω c ω - m c * v := by
    delta payoff
    simp [a, m, eventProbability, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      mul_ite]
  have hbase : payoff Ω μ s a = 0 := by rw [hpay, mass_posterior hm, sub_self]
  have hneg (c : Cell Ω) : payoff Ω μ c (-a) = -payoff Ω μ c a := by
    delta payoff
    simp [Finset.sum_neg_distrib]
  have h₁ := piece_payoff_nonpos h hs ht a hbase
  have h₂ := piece_payoff_nonpos h hs ht (-a) (by rw [hneg, hbase, neg_zero])
  rw [hneg] at h₂
  have hz := le_antisymm h₁ (neg_nonpos.mp h₂)
  rw [hpay, sub_eq_zero] at hz
  apply mul_left_cancel₀ (hm ω).ne'
  rw [hz]
  dsimp only [v, m]
  delta posterior
  ring

omit [Nonempty Ω] in
private theorem mass_scale (μ : Ω → ℝ) {c s : Cell Ω} {k : ℝ}
    (h : ∀ ω, sectionProbability Ω c ω = k * sectionProbability Ω s ω) :
    eventProbability Ω μ c = k * eventProbability Ω μ s := by
  simp only [eventProbability, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

private theorem scaled_sum (μ : Ω → ℝ) (p q : Signal Ω) {s : Cell Ω} (hs : s ∈ p.realizations)
    (h : ∀ t ∈ q.realizations, ∃ k : ℝ, 0 ≤ k ∧
      ∀ ω, sectionProbability Ω (s ∩ t) ω = k * sectionProbability Ω s ω) :
    ∑ t ∈ q.realizations, Finsupp.single (posterior Ω μ (s ∩ t)) (eventProbability Ω μ (s ∩ t)) =
      Finsupp.single (posterior Ω μ s) (eventProbability Ω μ s) := by
  classical
  rw [mass_split μ p q hs, Finsupp.single_finsetSum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨k, -, hk⟩ := h t ht
  have hmass := mass_scale μ hk
  by_cases hk0 : k = 0
  · simp [hmass, hk0]
  · have hpost : posterior Ω μ (s ∩ t) = posterior Ω μ s := by
      funext ω
      delta posterior
      simp only [hmass, hk]
      rw [mul_left_comm, mul_div_mul_left _ _ hk0]
    rw [hpost]

private theorem equivalent_of_proportional (μ : Ω → ℝ) {p q : Signal Ω} (h : Proportional p q) :
    blackwellEquivalent Ω μ (Signal.join Ω p q) p := by
  classical
  unfold blackwellEquivalent
  delta experiment
  rw [sum_join_cells _ _ _ (by simp [eventProbability, sectionProbability_empty])]
  exact Finset.sum_congr rfl fun s hs => scaled_sum μ p q hs (h s hs)

omit [Nonempty Ω] in
private theorem cellValue_factor {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (D : DecisionProblem Ω)
    (s : Cell Ω) : cellValue Ω μ D s = eventProbability Ω μ s *
      sSup ((fun a : Ω → ℝ => ∑ ω, posterior Ω μ s ω * a ω) '' D.val) := by
  let f (a : Ω → ℝ) := ∑ ω, posterior Ω μ s ω * a ω
  have hf (a : Ω → ℝ) : payoff Ω μ s a = eventProbability Ω μ s * f a := by
    delta payoff
    simp only [f, Finset.mul_sum, ← mul_assoc, mass_posterior hm]
  have hc : Continuous f :=
    continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_apply ω)
  obtain ⟨a, ha, hopt⟩ := D.2.2.exists_isMaxOn D.2.1 hc.continuousOn
  have hsup : sSup (f '' D.val) = f a :=
    (IsGreatest.csSup_eq ⟨⟨_, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hopt hb⟩)
  change _ = _ * sSup (f '' D.val)
  rw [hsup, ← hf]
  refine le_antisymm (cellValue_le Ω μ D s fun b hb => ?_) (payoff_le_cellValue Ω μ D s ha)
  rw [hf, hf]
  exact mul_le_mul_of_nonneg_left (hopt hb) (eventProbability_nonneg Ω hm _)

private theorem sufficient_of_equivalent {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) {p q : Signal Ω}
    (h : blackwellEquivalent Ω μ (Signal.join Ω p q) p) : sufficient Ω μ p q := by
  intro D
  let f (b : Ω → ℝ) (m : ℝ) := m * sSup ((fun a : Ω → ℝ => ∑ ω, b ω * a ω) '' D.val)
  have hv (r : Signal Ω) : signalValue Ω μ D r = (experiment Ω μ r).sum f := by
    delta experiment
    rw [signalValue_eq, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _)]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finsupp.sum_single_index (zero_mul _)]
    exact cellValue_factor hm D s
  exact (hv _).trans ((congrArg (fun e : (Ω → ℝ) →₀ ℝ => e.sum f) h).trans (hv _).symm)

private noncomputable def ray (μ : Ω → ℝ) (s : Cell Ω) (w : Ω) :=
  sectionProbability Ω s w / eventProbability Ω μ s

omit [Nonempty Ω] in
private theorem mass_ray {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (s : Cell Ω) (w : Ω) :
    eventProbability Ω μ s * ray μ s w = sectionProbability Ω s w := by
  by_cases hz : eventProbability Ω μ s = 0
  · simp [hz, (eventProbability_eq_zero_iff Ω hm s).mp hz w]
  · exact mul_div_cancel₀ _ hz

omit [Nonempty Ω] in
private theorem mass_rebase {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (x : Ω → ℝ) (s : Cell Ω) :
    eventProbability Ω x s = eventProbability Ω μ s * ∑ w, x w * ray μ s w := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [mul_left_comm, mass_ray hm]

omit [Nonempty Ω] in
private theorem ray_rebase {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (x : Ω → ℝ) (s : Cell Ω) (w : Ω) :
    ray x s w = ray μ s w / (∑ v, x v * ray μ s v) := by
  change sectionProbability Ω s w / eventProbability Ω x s = _
  rw [mass_rebase hm x, ← mass_ray hm s w]
  by_cases hz : eventProbability Ω μ s = 0
  · simp [ray, hz]
  · exact mul_div_mul_left _ _ hz

omit [Nonempty Ω] in
private theorem posterior_ray (μ : Ω → ℝ) (s : Cell Ω) (w : Ω) :
    posterior Ω μ s w = μ w * ray μ s w := mul_div_assoc _ _ _

private def Balance (x : Ω → ℝ) (p q : Signal Ω) : Prop :=
  ∀ t ∈ q.realizations, ∀ w,
    ∑ s ∈ p.realizations, ray x s w * eventProbability Ω x (s ∩ t) = sectionProbability Ω t w

private theorem cancel_balance {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) {p : Signal Ω} {t : Cell Ω}
    (ht : 0 < eventProbability Ω μ t) {w : Ω} :
    (∑ s ∈ p.realizations, ((eventProbability Ω μ (s ∩ t) / eventProbability Ω μ t) •
      posterior Ω μ s) w = posterior Ω μ t w) ↔
    ∑ s ∈ p.realizations, ray μ s w * eventProbability Ω μ (s ∩ t) = sectionProbability Ω t w := by
  simp only [Pi.smul_apply, smul_eq_mul, posterior_ray]
  have hrewrite (s : Cell Ω) : eventProbability Ω μ (s ∩ t) / eventProbability Ω μ t *
      (μ w * ray μ s w) = (μ w / eventProbability Ω μ t) *
        (ray μ s w * eventProbability Ω μ (s ∩ t)) := by ring
  simp only [hrewrite, ← Finset.mul_sum]
  rw [show μ w * ray μ t w = (μ w / eventProbability Ω μ t) * sectionProbability Ω t w by
    unfold ray; ring, mul_right_inj' (div_pos (hm w) ht).ne']

private theorem balance_of_normalized {p q : Signal Ω} (h : martingaleDominates Ω p q)
    {μ : Ω → ℝ} (hm : ∀ ω, 0 < μ ω) (hn : ∑ ω, μ ω = 1) : Balance μ p q := by
  intro t ht w
  rcases (eventProbability_nonneg Ω hm t).lt_or_eq with hpos | hz
  · apply (cancel_balance (p := p) (w := w) hm hpos).mp
    simpa only [Finset.sum_apply] using congrFun (h μ hm hn t ht hpos) w
  · rw [(eventProbability_eq_zero_iff Ω hm _).mp hz.symm w]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hle := eventProbability_mono Ω hm (Set.inter_subset_right (s := s) (t := t))
      (q.mem_subset t ht)
    rw [le_antisymm (hle.trans_eq hz.symm) (eventProbability_nonneg Ω hm _), mul_zero]

omit [Nonempty Ω] in
private theorem scale_mass (μ : Ω → ℝ) (k : ℝ) (s : Cell Ω) :
    eventProbability Ω (fun w => k * μ w) s = k * eventProbability Ω μ s := by
  simp only [eventProbability, Finset.mul_sum, mul_assoc]

private theorem balance_iff {p q : Signal Ω} : martingaleDominates Ω p q ↔
    ∀ (x : Ω → ℝ), (∀ w, 0 < x w) → Balance x p q := by
  constructor
  · intro h x hx t ht w
    let k := (∑ w, x w)⁻¹
    have hpos : 0 < ∑ w, x w := Finset.sum_pos (fun v _ => hx v) Finset.univ_nonempty
    have hk : 0 < k := inv_pos.mpr hpos
    have hn : ∑ v, k * x v = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
    have hnorm := balance_of_normalized h (fun v => mul_pos hk (hx v)) hn t ht w
    convert hnorm using 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [ray, scale_mass]
    field_simp [hk.ne']
  · intro h μ hm _ t ht hp
    funext w
    rw [Finset.sum_apply]
    exact (cancel_balance (p := p) (w := w) hm hp).mpr (h μ hm t ht w)

private theorem martingale_of_proportional {p q : Signal Ω} (h : Proportional p q) :
    martingaleDominates Ω p q := by
  apply balance_iff.mpr
  intro μ hm t ht w
  rw [sectionProbability_eq_sum_inter Ω p q ht w]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨k, -, hk⟩ := h s hs t ht
  rw [mass_scale μ hk, hk, mul_left_comm, mul_comm (ray μ s w), mass_ray hm]

private theorem blackwell_of_martingale {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) {p q : Signal Ω}
    (h : martingaleDominates Ω p q) : blackwellDominates Ω μ p q := by
  intro D _
  let F (s : Cell Ω) := sSup ((fun a : Ω → ℝ => ∑ w, posterior Ω μ s w * a w) '' D.val)
  have hpay (s : Cell Ω) (a : Ω → ℝ) (ha : a ∈ D.val) :
      ∑ w, posterior Ω μ s w * a w ≤ F s :=
    le_csSup (D.2.2.bddAbove_image (continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_apply w)).continuousOn) ⟨a, ha, rfl⟩
  have hrow (t : Cell Ω) (ht : t ∈ q.realizations) :
      cellValue Ω μ D t ≤ ∑ s ∈ p.realizations, eventProbability Ω μ (s ∩ t) * F s := by
    apply cellValue_le
    intro a ha
    delta payoff
    calc ∑ w, μ w * sectionProbability Ω t w * a w =
          ∑ w, ∑ s ∈ p.realizations, eventProbability Ω μ (s ∩ t) * (posterior Ω μ s w * a w) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [← balance_iff.mp h μ hm t ht w, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by rw [posterior_ray]; ring
      _ = ∑ s ∈ p.realizations, eventProbability Ω μ (s ∩ t) *
          ∑ w, posterior Ω μ s w * a w := by simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpay s a ha)
        (eventProbability_nonneg Ω hm _)
  rw [signalValue_eq, signalValue_eq]
  apply (Finset.sum_le_sum hrow).trans_eq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_mul, ← mass_split μ p q hs, cellValue_factor hm]

private noncomputable def fiber (μ : Ω → ℝ) (p : Signal Ω) (s : Cell Ω) : Finset (Cell Ω) := by
  classical
  exact p.realizations.filter (fun u => posterior Ω μ u = posterior Ω μ s)

private theorem mem_fiber {μ : Ω → ℝ} {p : Signal Ω} {s u : Cell Ω} :
    u ∈ fiber μ p s ↔ u ∈ p.realizations ∧ posterior Ω μ u = posterior Ω μ s :=
  Finset.mem_filter

private theorem pool_eq_iff {μ : Ω → ℝ} {p : Signal Ω} {s u : Cell Ω} (hu : u ∈ p.realizations) :
    beliefPool Ω μ p u = beliefPool Ω μ p s ↔ posterior Ω μ u = posterior Ω μ s := by
  constructor
  · intro heq
    obtain ⟨x, hx⟩ := p.mem_nonempty u hu
    have hx' := (mem_beliefPool Ω μ p u x).mpr ⟨u, hu, rfl, hx⟩
    obtain ⟨v, hv, hpost, hxv⟩ := (mem_beliefPool Ω μ p s x).mp (heq ▸ hx')
    have huv : u = v := by
      by_contra hn
      exact Set.disjoint_left.mp (p.pairwise_disjoint _ hu _ hv hn) hx hxv
    rwa [huv]
  · intro heq
    ext x
    simp only [mem_beliefPool, heq]

private theorem pool_sections (μ : Ω → ℝ) (p : Signal Ω) (s t : Cell Ω)
    (htm : ∀ w, MeasureTheory.NullMeasurableSet {x : ℝ | (w, x) ∈ t} MeasureTheory.volume)
    (w : Ω) : sectionProbability Ω (beliefPool Ω μ p s ∩ t) w =
      ∑ u ∈ fiber μ p s, sectionProbability Ω (u ∩ t) w := by
  let I := fiber μ p s
  have heq : {x : ℝ | (w, x) ∈ beliefPool Ω μ p s ∩ t} =
      ⋃ u ∈ I, {x : ℝ | (w, x) ∈ u ∩ t} := by
    ext x
    change ((_ ∈ beliefPool Ω μ p s) ∧ (w, x) ∈ t) ↔ _
    simp only [mem_beliefPool, Set.mem_iUnion₂, Set.mem_ofPred_eq, Set.mem_inter_iff, I, mem_fiber]
    grind
  unfold sectionProbability
  rw [heq, MeasureTheory.measureReal_biUnion_finset₀ ?_ ?_ ?_]
  · intro u hu v hv hne
    exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hx hx' =>
      Set.disjoint_left.mp (p.pairwise_disjoint u (mem_fiber.mp hu).1 v (mem_fiber.mp hv).1 hne)
        hx.1 hx'.1)
  · intro u hu
    exact MeasureTheory.NullMeasurableSet.inter (s := {z : ℝ | (w, z) ∈ u})
      (p.mem_measurable u (mem_fiber.mp hu).1 w) (htm w)
  · intro u hu
    exact volume_ne_top Ω (Set.inter_subset_left.trans (p.mem_subset u (mem_fiber.mp hu).1)) w

private theorem pool_mass (x μ : Ω → ℝ) (p : Signal Ω) (s t : Cell Ω)
    (htm : ∀ w, MeasureTheory.NullMeasurableSet {z : ℝ | (w, z) ∈ t} MeasureTheory.volume) :
    eventProbability Ω x (beliefPool Ω μ p s ∩ t) =
      ∑ u ∈ fiber μ p s, eventProbability Ω x (u ∩ t) := by
  simp only [eventProbability, pool_sections μ p s t htm, Finset.mul_sum]
  exact Finset.sum_comm

omit [Nonempty Ω] in
private theorem ray_eq_of_post {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) {s u : Cell Ω}
    (h : posterior Ω μ u = posterior Ω μ s) : ray μ u = ray μ s := by
  funext w
  exact mul_left_cancel₀ (hm w).ne' (by simpa only [posterior_ray] using congrFun h w)

private theorem pool_ray {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) (p : Signal Ω) {s : Cell Ω}
    (hs : s ∈ p.realizations) : ray μ (beliefPool Ω μ p s) = ray μ s := by
  classical
  have htm (w : Ω) : MeasureTheory.NullMeasurableSet {x : ℝ | (w, x) ∈ (Set.univ : Cell Ω)}
      MeasureTheory.volume := MeasurableSet.univ.nullMeasurableSet
  let c := beliefPool Ω μ p s
  have hsum : eventProbability Ω μ c = ∑ u ∈ fiber μ p s, eventProbability Ω μ u := by
    simpa only [Set.inter_univ] using pool_mass μ μ p s Set.univ htm
  funext w
  have hsec : sectionProbability Ω c w = eventProbability Ω μ c * ray μ s w := by
    rw [hsum, Finset.sum_mul]
    apply (show sectionProbability Ω c w = ∑ u ∈ fiber μ p s, sectionProbability Ω u w by
      simpa only [Set.inter_univ] using pool_sections μ p s Set.univ htm w).trans
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← ray_eq_of_post hm (mem_fiber.mp hu).2, mass_ray hm]
  change sectionProbability Ω c w / eventProbability Ω μ c = _
  by_cases hz : eventProbability Ω μ c = 0
  · have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => eventProbability_nonneg Ω hm u).mp
      (hsum.symm.trans hz) s (mem_fiber.mpr ⟨hs, rfl⟩)
    simp [ray, hs0, hz]
  · rw [hsec, mul_div_cancel_left₀ _ hz]

private theorem balance_pool {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) {p q : Signal Ω} {x : Ω → ℝ} :
    Balance x (Signal.beliefCoarsening Ω μ p) q ↔ Balance x p q := by
  classical
  have heq {t : Cell Ω} (ht : t ∈ q.realizations) (w : Ω) :
      ∑ c ∈ (Signal.beliefCoarsening Ω μ p).realizations, ray x c w * eventProbability Ω x (c ∩ t) =
        ∑ u ∈ p.realizations, ray x u w * eventProbability Ω x (u ∩ t) := by
    apply Finset.sum_image'
    intro s hs
    have hI : (p.realizations.filter fun u => beliefPool Ω μ p u = beliefPool Ω μ p s) =
        fiber μ p s := by
      ext u
      rw [Finset.mem_filter, mem_fiber]
      exact and_congr_right fun hu => pool_eq_iff hu
    rw [hI, pool_mass x μ p s t (q.mem_measurable t ht), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ray_rebase hm x, pool_ray hm p hs, ray_rebase hm x u, ray_eq_of_post hm (mem_fiber.mp hu).2]
  exact ⟨fun h t ht w => (heq ht w).symm.trans (h t ht w),
    fun h t ht w => (heq ht w).trans (h t ht w)⟩

private theorem proportional_of_separated {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) {p q : Signal Ω}
    (hd : Set.InjOn (ray μ) p.realizations) (h : martingaleDominates Ω p q) : Proportional p q := by
  classical
  let m := eventProbability Ω μ
  let b := ray μ
  let I := p.realizations.filter (fun s => m s ≠ 0)
  have hnorm (s : Cell Ω) (hs : s ∈ I) : ∑ w, μ w * b s w = 1 := by
    exact mul_left_cancel₀ (Finset.mem_filter.mp hs).2
      ((mass_rebase hm μ s).symm.trans (mul_one (m s)).symm)
  have hpos (x : Ω → ℝ) (hx : ∀ w, 0 < x w) (s : Cell Ω) (hs : s ∈ I) :
      0 < ∑ w, x w * b s w := by
    have hms := (Finset.mem_filter.mp hs).2
    have hmx : eventProbability Ω x s ≠ 0 := fun hz =>
      hms ((eventProbability_eq_zero_iff Ω hm s).mpr ((eventProbability_eq_zero_iff Ω hx s).mp hz))
    have hprod := (eventProbability_nonneg Ω hx s).lt_of_ne (Ne.symm hmx)
    rw [mass_rebase hm x s] at hprod
    exact pos_of_mul_pos_right hprod (eventProbability_nonneg Ω hm s)
  intro s hs t ht
  let c (u : Cell Ω) := sectionProbability Ω (u ∩ t)
  have heq (x : Ω → ℝ) (hx : ∀ w, 0 < x w) (w : Ω) :
      ∑ u ∈ I, b u w * (∑ v, x v * c u v) / (∑ v, x v * b u v) = sectionProbability Ω t w := by
    rw [← balance_iff.mp h x hx t ht w]
    change ∑ u ∈ p.realizations.filter _, _ = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ray_rebase hm]
    split_ifs with hu
    · dsimp [b, c, eventProbability]
      ring
    · have hzero : eventProbability Ω μ u = 0 := not_not.mp hu
      simp only [ray, hzero, div_zero, zero_div, zero_mul]
  refine ⟨m (s ∩ t) / m s, div_nonneg (eventProbability_nonneg Ω hm _)
    (eventProbability_nonneg Ω hm _), fun w => ?_⟩
  by_cases hz : m s = 0
  · have hnull := (eventProbability_eq_zero_iff Ω hm _).mp hz w
    have hle := sectionProbability_mono Ω (c := s ∩ t) (d := s) (ω := w) (fun _ hx => hx.1)
      (p.mem_subset _ hs)
    simp only [hz, div_zero, zero_mul]
    exact le_antisymm (hle.trans_eq hnull) (sectionProbability_nonneg Ω _ _)
  · have hi : s ∈ I := Finset.mem_filter.mpr ⟨hs, hz⟩
    have hid := isolate_rows I b c μ hnorm hpos (hd.mono (Finset.filter_subset _ _))
      (sectionProbability Ω t) heq s hi w
    change sectionProbability Ω (s ∩ t) w = ray μ s w * m (s ∩ t) at hid
    rw [hid]
    unfold ray m
    ring

private theorem coarsening_characterization {μ : Ω → ℝ} (hm : ∀ w, 0 < μ w) {p q : Signal Ω} :
    martingaleDominates Ω p q ↔ sufficient Ω μ (Signal.beliefCoarsening Ω μ p) q := by
  let r := Signal.beliefCoarsening Ω μ p
  have htransfer : martingaleDominates Ω r q ↔ martingaleDominates Ω p q := by
    rw [balance_iff, balance_iff]
    exact forall_congr' fun x => imp_congr_right fun _ => balance_pool (p := p) (q := q) (x := x) hm
  have hinj : Set.InjOn (ray μ) r.realizations := by
    intro a ha b hb heq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    rw [pool_ray hm p hu, pool_ray hm p hv] at heq
    apply (pool_eq_iff hu).mpr
    funext w
    rw [posterior_ray, posterior_ray, heq]
  refine ⟨fun h => sufficient_of_equivalent hm (equivalent_of_proportional μ
    (proportional_of_separated hm hinj (htransfer.mpr h))), fun h => ?_⟩
  exact htransfer.mp (martingale_of_proportional (proportional_of_sufficient hm h))

private theorem oriented_order {α : Type*} (a b : α) :
    ∃ r : α → α → Prop, IsLinearOrder α r ∧ r a b := by
  classical
  let actionOrder : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rcases le_total a b with hab | hba
  · exact ⟨(· ≤ ·), inferInstance, hab⟩
  · exact ⟨(· ≥ ·), inferInstance, hba⟩

omit [Nonempty Ω] [Fintype Ω] in
private theorem separating_cut {le : Ω → Ω → Prop} (hl : IsLinearOrder Ω le) {x y : Ω}
    (hxy : ¬ le y x) : ∃ D ∈ lehmannClass Ω le, ¬ ∃ a ∈ D.val,
      IsMaxOn (fun b => b x) D.val a ∧ IsMaxOn (fun b => b y) D.val a := by
  classical
  let lo (i : Ω) : ℝ := if le i x then 1 else 0
  let hi (i : Ω) : ℝ := if le i x then 0 else 1
  let best (i : Ω) := if le i x then lo else hi
  let D : DecisionProblem Ω := ⟨{lo, hi}, ⟨lo, Set.mem_insert _ _⟩, (Set.toFinite _).isCompact⟩
  obtain ⟨r, hr, hr₁⟩ := oriented_order lo hi
  have hmem (a : Ω → ℝ) : a ∈ D.val ↔ a = lo ∨ a = hi := Set.mem_insert_iff
  have hbest (i : Ω) : best i ∈ D.val ∧ ∀ a ∈ D.val, a ≠ best i → a i < best i i := by
    by_cases h : le i x <;> simp [best, h, hmem, hi, lo]
  have hside (i : Ω) (a z : Ω → ℝ) (ha : a ∈ D.val) (hz : z ∈ D.val)
      (hc : r (best i) a ∧ r a z ∨ r a (best i) ∧ r z a) : z i ≤ a i := by
    by_cases heq : z = a
    · simp [heq]
    by_cases hab : a = best i
    · rw [hab] at heq ⊢
      exact ((hbest i).2 z hz heq).le
    have hzb : z = best i := by
      have hb := (hmem _).mp (hbest i).1
      rcases (hmem a).mp ha with ha | ha <;> rcases (hmem z).mp hz with hz | hz <;> grind
    rw [hzb] at hc
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (hab (antisymm_of r h₂ h₁)).elim
    · exact (hab (antisymm_of r h₁ h₂)).elim
  refine ⟨D, ⟨r, hr, best, hbest, ?_, fun i a ha z hz h₁ h₂ => hside i a z ha hz (.inl ⟨h₁, h₂⟩),
    fun i a ha z hz h₁ h₂ => hside i a z ha hz (.inr ⟨h₁, h₂⟩)⟩, ?_⟩
  · intro i j hij
    by_cases hj : le j x
    · simp [best, hj, trans_of le hij hj, refl_of r]
    · by_cases h₁ : le i x <;> simp [best, hj, h₁, hr₁, refl_of r]
  · rintro ⟨a, ha, h₁, h₂⟩
    rcases (hmem a).mp ha with rfl | rfl
    · have hbad := isMaxOn_iff.mp h₂ hi ((hmem hi).mpr (.inr rfl))
      norm_num [lo, hi, hxy] at hbad
    · have hbad := isMaxOn_iff.mp h₁ lo ((hmem lo).mpr (.inl rfl))
      norm_num [lo, hi, refl_of le] at hbad

omit [Nonempty Ω] [Fintype Ω] in
private theorem discriminating_lehmann (le : Ω → Ω → Prop) (hl : IsLinearOrder Ω le) :
    IsDiscriminating Ω (lehmannClass Ω le) := by
  intro x y hne
  by_cases hyx : le y x
  · obtain ⟨D, hD, hsep⟩ := separating_cut hl (fun hxy => hne (antisymm_of le hxy hyx))
    exact ⟨D, hD, fun ⟨a, ha, hx, hy⟩ => hsep ⟨a, ha, hy, hx⟩⟩
  · exact separating_cut hl hyx

/-- **Strengthened sufficiency, martingale and Lehmann comparisons coincide.** On a nonempty
finite state space, fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use
the signal model of `Domains.Economics.SignalStrengthening`: a signal partitions `Ω × [0, 1]` into
finitely many realizations, `Pr(s | ω)` is the Lebesgue measure of the section of a realization `s`
at `ω` and `Pr(s) = ∑ ω, μ ω * Pr(s | ω)`; a decision problem is a nonempty compact set of payoff
vectors; `B` is value dominance in every decision problem and `V_𝒟` value dominance in every problem
of a class `𝒟`; `O` is reveal-or-refine; and `P̄` is the strengthening of a relation `P`.

For a prior `ν`, the posterior after `s` is `ν ω * Pr(s | ω) / Pr(s)`, which is `0` when
`Pr(s) = 0`. The experiment of a signal is the distribution of its posterior under `μ`, and two
signals are Blackwell equivalent, `π ∼ π'`, when their experiments are equal. The signal `π` is
sufficient for `π'`, written `π S π'`, when `π ∨ π'` has the value of `π` in every decision
problem. It martingale dominates `π'`, written `π M π'`, when for every prior `ν` with
`ν ω > 0` and `∑ ω, ν ω = 1`, and every realization `s'` of `π'` with `Pr(s') > 0`, the sum over
the realizations `s` of `π` of `Pr(s ∩ s') / Pr(s')` times the posterior after `s` is the
posterior after `s'`, with probabilities and posteriors taken under `ν`. The belief coarsening
`C(π)` replaces each realization of `π` by the union of the realizations of `π` with the same
posterior under `μ`, so that the realizations of probability zero form one realization. For a
linear order on `Ω`, Lehmann's class consists of the decision problems that, for some linear
order on their payoff vectors, have a unique optimal action in each state, nondecreasing in the
state, such that moving an action farther from the optimal action of a state, on either side,
never raises its payoff in that state. Then:

1. `π S π'` if and only if `π ∨ π' ∼ π`;
2. `O ⊆ B̄ ⊆ S ⊆ M ⊆ B`;
3. if `P` is a relation on signals with `O ⊆ P ⊆ V_𝒟` for some discriminating class `𝒟`, then
   `P̄ = O`; in particular `S̄ = M̄ = B̄ = O`, and, for each linear order on `Ω`, Lehmann's class
   is discriminating and the strengthening of value dominance in Lehmann's class is `O`;
4. `π M π'` if and only if `C(π) S π'`.

Source: [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (§2, p. 6; §3.2,
Theorem 1, p. 9; §4.1, Remarks 4.1 and 4.3, pp. 11–12; §4.2, Remarks 4.5 to 4.7, pp. 14–15, with
Appendix A.2, Proposition 2, p. 27; §4.3, p. 16; §5, Theorem 1′, Lemma 1, Theorem 2 and
Corollary 1, pp. 17–18)][brooks2024comparisonsauthors]. -/
public theorem strengthenedComparisons_coincide
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ π π' : Signal Ω,
      sufficient Ω μ π π' ↔ blackwellEquivalent Ω μ (Signal.join Ω π π') π) ∧
    ((∀ π π' : Signal Ω,
        revealOrRefine Ω μ π π' → strengthening Ω (blackwellDominates Ω μ) π π') ∧
      (∀ π π' : Signal Ω,
        strengthening Ω (blackwellDominates Ω μ) π π' → sufficient Ω μ π π') ∧
      (∀ π π' : Signal Ω, sufficient Ω μ π π' → martingaleDominates Ω π π') ∧
      (∀ π π' : Signal Ω, martingaleDominates Ω π π' → blackwellDominates Ω μ π π')) ∧
    ((∀ (P : Signal Ω → Signal Ω → Prop) (𝒟 : Set (DecisionProblem Ω)),
        IsDiscriminating Ω 𝒟 →
        (∀ π π' : Signal Ω, revealOrRefine Ω μ π π' → P π π') →
        (∀ π π' : Signal Ω, P π π' → valueDominates Ω μ 𝒟 π π') →
        strengthening Ω P = revealOrRefine Ω μ) ∧
      strengthening Ω (sufficient Ω μ) = revealOrRefine Ω μ ∧
      strengthening Ω (martingaleDominates Ω) = revealOrRefine Ω μ ∧
      strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ ∧
      (∀ (le : Ω → Ω → Prop), IsLinearOrder Ω le → IsDiscriminating Ω (lehmannClass Ω le)) ∧
      (∀ (le : Ω → Ω → Prop), IsLinearOrder Ω le →
        strengthening Ω (valueDominates Ω μ (lehmannClass Ω le)) = revealOrRefine Ω μ)) ∧
    (∀ π π' : Signal Ω,
      martingaleDominates Ω π π' ↔ sufficient Ω μ (Signal.beliefCoarsening Ω μ π) π') := by
  have hstrong := strongBlackwellDominance_iff_revealOrRefine Ω μ hμ_pos hμ_sum
  have hcut {p q : Signal Ω} (h : sufficient Ω μ p q) := proportional_of_sufficient hμ_pos h
  have hOS (p q : Signal Ω) (h : revealOrRefine Ω μ p q) : sufficient Ω μ p q :=
    sufficient_of_equivalent hμ_pos (equivalent_of_proportional μ
      (fun _ hs _ ht => exists_mul_of_revealOrRefine Ω hμ_pos p q h hs ht))
  have hSM (p q : Signal Ω) (h : sufficient Ω μ p q) := martingale_of_proportional (hcut h)
  have hMB (p q : Signal Ω) (h : martingaleDominates Ω p q) := blackwell_of_martingale hμ_pos h
  have hsand (P : Signal Ω → Signal Ω → Prop) (𝒟 : Set (DecisionProblem Ω))
      (hd : IsDiscriminating Ω 𝒟) (lo : ∀ p q, revealOrRefine Ω μ p q → P p q)
      (hi : ∀ p q, P p q → valueDominates Ω μ 𝒟 p q) : strengthening Ω P = revealOrRefine Ω μ := by
    let V := valueDominates Ω μ 𝒟
    have heq : strengthening Ω V = revealOrRefine Ω μ := by
      funext p q
      exact propext ((hstrong.1 𝒟 hd).1 p q)
    rw [← heq]
    exact (signalStrengthening_properties Ω P P V).2.2.2 ⟨heq ▸ lo, hi⟩
  refine ⟨fun p q => ⟨fun h => equivalent_of_proportional μ (hcut h),
    sufficient_of_equivalent hμ_pos⟩,
    ⟨fun p q => hstrong.2 ▸ id, fun p q => hstrong.2 ▸ hOS p q, hSM, hMB⟩,
    ⟨hsand, hsand _ Set.univ (isDiscriminating_univ Ω) hOS (fun p q h => hMB p q (hSM p q h)),
      hsand _ Set.univ (isDiscriminating_univ Ω) (fun p q h => hSM p q (hOS p q h)) hMB,
      hstrong.2, discriminating_lehmann, ?_⟩, fun _ _ => coarsening_characterization hμ_pos⟩
  intro le hl
  funext p q
  exact propext ((hstrong.1 _ (discriminating_lehmann le hl)).1 p q)

end

end MathlibExt.Economics.StrengthenedComparisonsWanted
