/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.ExponentialMemoryless


/-!
# Binomial survival of independently decaying atoms

`WantedExt.Physics.survivingAtoms` counts lifetimes strictly exceeding a threshold.

## Main results

* `WantedExt.Physics.binomial_survival`: survival probabilities, the binomial count law and
  mass formula, mean, variance, relative spread and half-life for `0 ≤ t`; conditional thinning,
  conditional expectation and the binomial law of changes for `0 ≤ s ≤ t` (thinning given a
  positive-probability event `S s = k`), for measurable independent exponential lifetimes on a
  measure space (their independence makes it a probability space) with a positive rate and at
  least one atom.

The private helpers `WantedExt.Physics.subsetLaw` and `WantedExt.Physics.countLaw` prove
thinning on exact survivor subsets and combine their laws on a fixed-count event.

## References

E. Rutherford and F. Soddy, "Radioactive change", *Philosophical Magazine*, Series 6,
5 (1903), 576–591, §4, pp. 580–581, https://doi.org/10.1080/14786440309462960;
"The cause and nature of radioactivity. Part I", Series 6, 4 (1902), 370–396, §IV,
pp. 380–382, https://doi.org/10.1080/14786440209462856.
-/

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Physics

/-- The number of atoms whose lifetimes strictly exceed `t`. -/
public noncomputable def survivingAtoms {Ω : Type*} {N₀ : ℕ}
    (T : Fin N₀ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => t < T i ω)).card

private theorem subsetLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (T : Fin n → Ω → ℝ)
    (hm : ∀ i, Measurable (T i)) (hi : iIndepFun T μ)
    (rate s t : ℝ) (hr : 0 < rate) (hs : 0 ≤ s) (hst : s ≤ t)
    (hprob : ∀ i u, 0 ≤ u → μ.real {ω | u < T i ω} = Real.exp (-(rate * u)))
    (A : Finset (Fin n))
    (hA : μ (⋂ i, T i ⁻¹' (if i ∈ A then Ioi s else Iic s)) ≠ 0) :
    ∃ hq : Real.exp (-(rate * (t - s))) ∈ Icc (0 : ℝ) 1,
      HasLaw (fun ω => {i : Fin n | t < T i ω}.ncard)
        (binomial A.card ⟨_, hq⟩)
        (cond μ (⋂ i, T i ⁻¹' (if i ∈ A then Ioi s else Iic s))) := by
  classical
  let B (i : Fin n) := if i ∈ A then Ioi s else Iic s
  let C := ⋂ i, T i ⁻¹' B i
  have hB (i : Fin n) : MeasurableSet (B i) := by
    dsimp [B]
    split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iic
  have hC : MeasurableSet C := .iInter fun i => hm i (hB i)
  have hBi (i : Fin n) : μ (T i ⁻¹' B i) ≠ 0 :=
    (measure_pos_of_superset (μ := μ) (iInter_subset _ i) hA).ne'
  have hci : iIndepFun T (cond μ C) :=
    iIndepFun.cond hm (hi.comp (fun _ r => (r, r)) (fun _ => measurable_id.prodMk measurable_id))
      hBi hB
  have hq : Real.exp (-(rate * (t - s))) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩
  let e : Fin A.card → Fin n := fun j => (A.equivFin.symm j).val
  have hei : Function.Injective e := Subtype.val_injective.comp A.equivFin.symm.injective
  have hem (j : Fin A.card) : e j ∈ A := (A.equivFin.symm j).property
  have hsurv (j : Fin A.card) : (cond μ C).real {ω | t < T (e j) ω} =
      Real.exp (-(rate * (t - s))) := by
    have h := cond_iInter hm
      (hi.comp (fun _ r => (r, r)) (fun _ => measurable_id.prodMk measurable_id))
      (s := {e j}) (f := fun _ => {ω | t < T (e j) ω})
      (fun i hi => by
        have heq : i = e j := Finset.mem_singleton.1 hi
        subst i
        exact ⟨Ioi t, measurableSet_Ioi, rfl⟩)
      (fun i _ => hBi i) hB
    simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton] at h
    have hrw : (cond μ C).real {ω | t < T (e j) ω} =
        (μ.real {ω | s < T (e j) ω})⁻¹ * μ.real {ω | t < T (e j) ω} := by
      rw [Measure.real, h, cond_apply (hm (e j) (hB (e j)))]
      have heq : (T (e j) ⁻¹' B (e j)) ∩ {ω | t < T (e j) ω} =
          {ω | t < T (e j) ω} := by
        apply inter_eq_right.2
        intro ω hω
        simpa only [B, ite_eq_left (hem j), mem_preimage, mem_Ioi] using hst.trans_lt hω
      rw [heq]
      simp only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [B, ite_eq_left (hem j)]
      rfl
    rw [hrw, hprob _ s hs, hprob _ t (hs.trans hst), ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hE : iIndepSet (fun j : Fin A.card => {ω | t < T (e j) ω}) (cond μ C) := by
    apply (iIndepSet_iff_meas_biInter (fun j => hm (e j) measurableSet_Ioi)).2
    intro a
    exact (hci.precomp hei).meas_biInter fun j _ => ⟨Ioi t, measurableSet_Ioi, rfl⟩
  have hL := hE.hasLaw_ncard_binomial (q := ⟨_, hq⟩)
    (fun j => hm (e j) measurableSet_Ioi) hsurv
  refine ⟨hq, hL.congr ?_⟩
  apply ae_cond_of_forall_mem hC
  intro ω hω
  change {i : Fin n | t < T i ω}.ncard = {j : Fin A.card | t < T (e j) ω}.ncard
  symm
  change (e ⁻¹' {i : Fin n | t < T i ω}).ncard = _
  apply ncard_preimage_of_injective_subset_range hei
  intro i hi
  have hiA : i ∈ A := by
    have h := mem_iInter.1 hω i
    by_contra hiA
    simp only [B, ite_eq_right hiA, mem_preimage, mem_Iic] at h
    exact (not_lt_of_ge h) (hst.trans_lt hi)
  exact ⟨A.equivFin ⟨i, hiA⟩, by simp [e]⟩
private theorem countLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (F : Ω → Finset (Fin n)) (hF : Measurable F) (g : Ω → ℕ) (hg : Measurable g)
    (q : unitInterval)
    (hL : ∀ A, μ (F ⁻¹' {A}) ≠ 0 →
      HasLaw g (binomial A.card q) (cond μ (F ⁻¹' {A})))
    (k : ℕ) (hk : 0 < μ {ω | (F ω).card = k}) :
    HasLaw g (binomial k q) (cond μ {ω | (F ω).card = k}) := by
  classical
  let C := {ω | (F ω).card = k}
  have hC : MeasurableSet C :=
    ((Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => A.card)).comp hF)
      (measurableSet_singleton k)
  let ν := cond μ C
  have := cond_isProbabilityMeasure (μ := μ) hk.ne'
  have htotal := sum_meas_smul_cond_fiber hF ν
  have hterm (A : Finset (Fin n)) :
      ν (F ⁻¹' {A}) • (cond ν (F ⁻¹' {A})).map g =
        ν (F ⁻¹' {A}) • binomial k q := by
    by_cases h0 : ν (F ⁻¹' {A}) = 0
    · simp only [h0, zero_smul]
    have hAk : A.card = k := by
      by_contra hAk
      have heq : C ∩ (F ⁻¹' {A}) = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro hω hFA
        exact hAk (hFA ▸ hω)
      exact h0 (by rw [cond_apply hC, heq]; simp)
    have hA : μ (F ⁻¹' {A}) ≠ 0 := fun h => h0 (cond_absolutelyContinuous h)
    have heq : C ∩ (F ⁻¹' {A}) = F ⁻¹' {A} := by
      apply inter_eq_right.2
      intro ω hω
      change (F ω).card = k
      simpa only [mem_preimage, mem_singleton_iff] using hω ▸ hAk
    have hc : cond ν (F ⁻¹' {A}) = cond μ (F ⁻¹' {A}) := by
      rw [cond_cond_eq_cond_inter hC (hF (measurableSet_singleton A)) μ, heq]
    rw [hc, (hL A hA).map_eq, hAk]
  have hw : ∑ A : Finset (Fin n), ν (F ⁻¹' {A}) = 1 := by
    simpa only [Finset.coe_univ, preimage_univ, measure_univ] using
      (sum_measure_preimage_singleton (μ := ν) Finset.univ
        (fun A _ => hF (measurableSet_singleton A)))
  refine ⟨hg.aemeasurable, ?_⟩
  calc
    ν.map g = (∑ A : Finset (Fin n), ν (F ⁻¹' {A}) • cond ν (F ⁻¹' {A})).map g :=
      congrArg (fun m : Measure Ω => m.map g) htotal.symm
    _ = ∑ A : Finset (Fin n), ν (F ⁻¹' {A}) • (cond ν (F ⁻¹' {A})).map g := by
      rw [Measure.map_finset_sum hg.aemeasurable]
      exact Finset.sum_congr rfl fun A _ => Measure.map_smul _ hg.aemeasurable
    _ = ∑ A : Finset (Fin n), ν (F ⁻¹' {A}) • binomial k q :=
      Finset.sum_congr rfl fun A _ => hterm A
    _ = binomial k q := by rw [← Finset.sum_smul, hw, one_smul]

/-- Let `N₀ ≥ 1` atoms have measurable, mutually independent exponential lifetimes of rate
`rate > 0` on a measure space (their independence makes it a probability space), and let `S(t)`
count those still unchanged at time `t`.
For nonnegative times:

1. Each lifetime has survival probability `exp (-rate t)`, and `S(t)` has the binomial law
   with `N₀` trials and that probability, including its explicit mass formula.
2. Its mean is `N₀ exp (-rate t)`, its variance is `N₀ exp (-rate t) (1 - exp (-rate t))`, and its
   standard deviation divided by its mean is `sqrt ((exp (rate t) - 1) / N₀)`.
3. For `0 ≤ s ≤ t`, given any positive-probability event `S(s) = k`, `S(t)` has the binomial
   law with `k` trials and probability `exp (-rate (t - s))`. Conditional expectation given the
   sigma-algebra generated by `S(s)` equals `S(s) exp (-rate (t - s))` almost everywhere.
4. The changes in `(s, t]`, counted by `S(s) - S(t)`, have the binomial law with `N₀` trials
   and probability `exp (-rate s) - exp (-rate t)`.
5. Shifting time by `halfLife rate = log 2 / rate` halves the expected survivor count.

The independent-lifetime idealization supplies the stochastic refinements of the deterministic
radioactive-change law measured by Rutherford and Soddy; measurability is explicit here.
Sources: E. Rutherford and F. Soddy, "Radioactive change", *Philosophical Magazine*, Series 6,
5 (1903), 576–591, §4, pp. 580–581, https://doi.org/10.1080/14786440309462960;
"The cause and nature of radioactivity. Part I", Series 6, 4 (1902), 370–396, §IV,
pp. 380–382, https://doi.org/10.1080/14786440209462856. -/
public theorem binomial_survival {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (rate : ℝ) (hRate : 0 < rate) (T : Fin N₀ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (T i)) (hIndep : iIndepFun T μ)
    (hLaw : ∀ i, HasLaw (T i) (expMeasure rate) μ) :
    let S : ℝ → Ω → ℕ := survivingAtoms T
    let X : ℝ → Ω → ℝ := fun t ω => (S t ω : ℝ)
    (∀ (i : Fin N₀) (t : ℝ), 0 ≤ t →
      μ.real {ω | t < T i ω} = Real.exp (-(rate * t))) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∃ hp : Real.exp (-(rate * t)) ∈ Icc (0 : ℝ) 1,
        HasLaw (S t) (binomial N₀ ⟨Real.exp (-(rate * t)), hp⟩) μ) ∧
      (∀ k : ℕ, k ≤ N₀ →
        μ.real {ω | S t ω = k} =
          (N₀.choose k : ℝ) * Real.exp (-((k : ℝ) * rate * t)) *
            (1 - Real.exp (-(rate * t))) ^ (N₀ - k)) ∧
      (∫ ω, X t ω ∂μ) = (N₀ : ℝ) * Real.exp (-(rate * t)) ∧
      variance (X t) μ = (N₀ : ℝ) * Real.exp (-(rate * t)) *
        (1 - Real.exp (-(rate * t))) ∧
      Real.sqrt (variance (X t) μ) / (∫ ω, X t ω ∂μ) =
        Real.sqrt ((Real.exp (rate * t) - 1) / (N₀ : ℝ)) ∧
      (∫ ω, X (t + MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife rate) ω ∂μ) =
        (1 / 2 : ℝ) * (∫ ω, X t ω ∂μ)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∀ k : ℕ, 0 < μ {ω | S s ω = k} →
        ∃ hp : Real.exp (-(rate * (t - s))) ∈ Icc (0 : ℝ) 1,
          HasLaw (S t) (binomial k ⟨Real.exp (-(rate * (t - s))), hp⟩)
            (cond μ {ω | S s ω = k})) ∧
      (condExp (MeasurableSpace.comap (S s) inferInstance) μ (X t) =ᵐ[μ]
        fun ω => X s ω * Real.exp (-(rate * (t - s)))) ∧
      (∃ hp : Real.exp (-(rate * s)) - Real.exp (-(rate * t)) ∈ Icc (0 : ℝ) 1,
        HasLaw (fun ω => S s ω - S t ω)
          (binomial N₀ ⟨Real.exp (-(rate * s)) - Real.exp (-(rate * t)), hp⟩) μ))
 := by
  classical
  dsimp only
  -- Mutual independence forces `μ` to be a probability measure.
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hsurv (i : Fin N₀) (t : ℝ) (ht : 0 ≤ t) :
      μ.real {ω | t < T i ω} = Real.exp (-(rate * t)) := by
    have := isProbabilityMeasure_expMeasure hRate
    rw [(hLaw i).measureReal_eq measurableSet_Ioi]
    change (expMeasure rate).real (Ioi t) = _
    rw [survival_eq_one_sub_cdf, cdf_expMeasure_eq hRate, ite_eq_left ht]
    ring
  have hp (t : ℝ) (ht : 0 ≤ t) : Real.exp (-(rate * t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hRate.le ht))⟩
  have hind (t : ℝ) : iIndepSet (fun i => {ω | t < T i ω}) μ := by
    apply (iIndepSet_iff_meas_biInter (fun i => (hMeas i) measurableSet_Ioi)).2
    intro a
    exact hIndep.meas_biInter fun i _ => ⟨Ioi t, measurableSet_Ioi, rfl⟩
  have hncard (t : ℝ) (ω : Ω) :
      {i : Fin N₀ | t < T i ω}.ncard = survivingAtoms T t ω := by
    simp only [survivingAtoms, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hlaw (t : ℝ) (ht : 0 ≤ t) :
      HasLaw (survivingAtoms T t) (binomial N₀ ⟨_, hp t ht⟩) μ := by
    have h := (hind t).hasLaw_ncard_binomial (q := ⟨_, hp t ht⟩)
      (fun i => (hMeas i) measurableSet_Ioi) (fun i => hsurv i t ht)
    change HasLaw (fun ω => {i : Fin N₀ | t < T i ω}.ncard) _ μ at h
    simpa only [hncard] using h
  have hmeas (t : ℝ) : Measurable (survivingAtoms T t) := by
    have heq : survivingAtoms T t = fun ω =>
        ∑ i, ({ω | t < T i ω}).indicator (1 : Ω → ℕ) ω := by
      funext ω
      simp only [survivingAtoms, Finset.card_filter]
      simp [Set.indicator_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator ((hMeas i) measurableSet_Ioi)
  have hreal (t : ℝ) (ht : 0 ≤ t) :
      HasLaw (fun ω => (survivingAtoms T t ω : ℝ))
        ((binomial N₀ ⟨_, hp t ht⟩).map (Nat.cast : ℕ → ℝ)) μ :=
    (hasLaw_map (P := binomial N₀ ⟨_, hp t ht⟩)
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp
      (hlaw t ht)
  have hmean (t : ℝ) (ht : 0 ≤ t) :
      (∫ ω, (survivingAtoms T t ω : ℝ) ∂μ) = (N₀ : ℝ) * Real.exp (-(rate * t)) := by
    simpa only [mul_comm] using integral_of_hasLaw_binomial (hreal t ht)
  have hvar (t : ℝ) (ht : 0 ≤ t) :
      variance (fun ω => (survivingAtoms T t ω : ℝ)) μ =
        (N₀ : ℝ) * Real.exp (-(rate * t)) * (1 - Real.exp (-(rate * t))) :=
    variance_of_hasLaw_binomial (hreal t ht)
  refine ⟨hsurv, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨hp t ht, hlaw t ht⟩, ?_, hmean t ht, hvar t ht, ?_, ?_⟩
    · intro k _
      have h := (hind t).measureReal_ncard_eq
        (fun i => (hMeas i) measurableSet_Ioi)
        (fun i => hsurv i t ht) k
      change μ.real {ω | {i : Fin N₀ | t < T i ω}.ncard = k} =
        _ at h
      simp only [hncard] at h
      rw [h, ← Real.exp_nat_mul]
      congr 2
      ring_nf
    · rw [hvar t ht, hmean t ht]
      have hn : 0 < (N₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN₀)
      have he : 0 < Real.exp (-(rate * t)) := Real.exp_pos _
      have hv : 0 ≤ (N₀ : ℝ) * Real.exp (-(rate * t)) *
          (1 - Real.exp (-(rate * t))) :=
        mul_nonneg (mul_nonneg hn.le he.le) (sub_nonneg.2 (hp t ht).2)
      calc
        _ = Real.sqrt (((N₀ : ℝ) * Real.exp (-(rate * t)) *
            (1 - Real.exp (-(rate * t)))) / ((N₀ : ℝ) * Real.exp (-(rate * t))) ^ 2) := by
          rw [Real.sqrt_div hv, Real.sqrt_sq (mul_nonneg hn.le he.le)]
        _ = _ := by
          congr 1
          rw [Real.exp_neg]
          field_simp
    · have hhalf : 0 ≤ MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife rate :=
        div_nonneg (Real.log_nonneg (by norm_num)) hRate.le
      have hexp : Real.exp (-(rate * (t +
          MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife rate))) =
          Real.exp (-(rate * t)) / 2 := by
        simpa only [MathlibExt.Biology.Biophysics.CompartmentKinetics.amount_bolus,
          one_mul, neg_mul] using
          (MathlibExt.Biology.Biophysics.CompartmentKinetics.amount_bolus_add_halfLife
            hRate.ne' 1 t)
      rw [hmean _ (add_nonneg ht hhalf), hmean t ht, hexp]
      ring
  · intro s t hs hst
    have hclaw : ∀ k : ℕ, 0 < μ {ω | survivingAtoms T s ω = k} →
        ∃ hq : Real.exp (-(rate * (t - s))) ∈ Icc (0 : ℝ) 1,
          HasLaw (survivingAtoms T t) (binomial k ⟨_, hq⟩)
            (cond μ {ω | survivingAtoms T s ω = k}) := by
      intro k hk
      have hq : Real.exp (-(rate * (t - s))) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩
      let F (ω : Ω) := Finset.univ.filter (fun i => s < T i ω)
      have hCF (A : Finset (Fin N₀)) :
          (⋂ i, T i ⁻¹' (if i ∈ A then Ioi s else Iic s)) = F ⁻¹' {A} := by
        ext ω
        simp only [mem_iInter, mem_preimage, mem_singleton_iff]
        rw [Finset.ext_iff]
        constructor
        · intro h i
          by_cases hi : i ∈ A
          · have hu := h i
            rw [ite_eq_left hi] at hu
            simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and, hi,
              mem_Ioi, iff_true] using hu
          · have hu := h i
            rw [ite_eq_right hi] at hu
            simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and, hi,
              mem_Iic, iff_false, not_lt] using hu
        · intro h i
          by_cases hi : i ∈ A
          · have hiF := (h i).2 hi
            simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and,
              ite_eq_left hi, mem_Ioi] using hiF
          · have hiF : ¬ i ∈ F ω := fun hω => hi ((h i).1 hω)
            simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and,
              ite_eq_right hi, mem_Iic, not_lt] using hiF
      have hF : Measurable F := measurable_to_countable' fun A => by
        rw [← hCF A]
        exact .iInter fun i => (hMeas i) (by
          split_ifs
          · exact measurableSet_Ioi
          · exact measurableSet_Iic)
      have hLA (A : Finset (Fin N₀)) (hA : μ (F ⁻¹' {A}) ≠ 0) :
          HasLaw (survivingAtoms T t) (binomial A.card ⟨_, hq⟩) (cond μ (F ⁻¹' {A})) := by
        have hA' : μ (⋂ i, T i ⁻¹' (if i ∈ A then Ioi s else Iic s)) ≠ 0 := by
          rwa [hCF A]
        obtain ⟨_, hL⟩ := subsetLaw μ N₀ T hMeas hIndep rate s t hRate hs hst hsurv A hA'
        rw [hCF A] at hL
        simpa only [hncard] using hL
      refine ⟨hq, ?_⟩
      exact countLaw μ N₀ F hF (survivingAtoms T t) (hmeas t) ⟨_, hq⟩ hLA k hk
    refine ⟨hclaw, ?_, ?_⟩
    · have hint : Integrable (fun ω => (survivingAtoms T t ω : ℝ)) μ :=
        (hlaw t (hs.trans hst)).integrable_fun_comp (integrable_binomial fun n => (n : ℝ))
      have hce := condExp_ae_eq_integral_condDistrib (hmeas s) (hmeas t).aemeasurable
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).stronglyMeasurable hint
      have hpos : ∀ᵐ ω ∂μ, μ {ω' | survivingAtoms T s ω' = survivingAtoms T s ω} ≠ 0 := by
        have hall (k : ℕ) : ∀ᵐ ω ∂μ, survivingAtoms T s ω = k →
            μ {ω' | survivingAtoms T s ω' = k} ≠ 0 := by
          by_cases hk : μ {ω' | survivingAtoms T s ω' = k} = 0
          · have hn : ∀ᵐ ω ∂μ, survivingAtoms T s ω ≠ k := by
              simpa only [ae_iff, not_not] using hk
            filter_upwards [hn] with ω hω heq
            exact (hω heq).elim
          · exact Filter.Eventually.of_forall fun _ _ => hk
        filter_upwards [ae_all_iff.2 hall] with ω hω
        exact hω (survivingAtoms T s ω) rfl
      filter_upwards [hce, hpos] with ω hω hωpos
      obtain ⟨hq, hL⟩ := hclaw (survivingAtoms T s ω) (pos_iff_ne_zero.2 hωpos)
      have hcd : condDistrib (survivingAtoms T t) (survivingAtoms T s) μ
          (survivingAtoms T s ω) = binomial (survivingAtoms T s ω) ⟨_, hq⟩ := by
        ext A hA
        rw [condDistrib_apply_of_ne_zero (hmeas s) (hmeas t) _ (by
          rwa [Measure.map_apply (hmeas s) (measurableSet_singleton _)])]
        rw [← hL.map_eq, Measure.map_apply (hmeas t) hA,
          cond_apply (show MeasurableSet {ω' | survivingAtoms T s ω' =
            survivingAtoms T s ω} from (hmeas s) (measurableSet_singleton _)),
          Measure.map_apply (hmeas s) (measurableSet_singleton _),
          Measure.map_apply ((hmeas s).prodMk (hmeas t))
            ((measurableSet_singleton _).prod hA)]
        congr 1
      rw [hω, hcd]
      simpa only [mul_comm] using integral_of_hasLaw_binomial
        (hasLaw_map (P := binomial (survivingAtoms T s ω) ⟨_, hq⟩)
          (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable)
    · let p := Real.exp (-(rate * s)) - Real.exp (-(rate * t))
      have hprob (i : Fin N₀) : μ.real {ω | s < T i ω ∧ T i ω ≤ t} = p := by
        have heq : {ω | s < T i ω ∧ T i ω ≤ t} =
            {ω | s < T i ω} \ {ω | t < T i ω} := by
          ext ω
          simp only [mem_ofPred_eq, mem_sdiff, not_lt]
        rw [heq]
        have hd := measureReal_sdiff (μ := μ) (s₁ := {ω | s < T i ω})
          (s₂ := {ω | t < T i ω}) (fun ω h => hst.trans_lt h)
          ((hMeas i) measurableSet_Ioi) (measure_ne_top μ _)
        rw [hd, hsurv i s hs, hsurv i t (hs.trans hst)]
      have hi : iIndepSet (fun i => {ω | s < T i ω ∧ T i ω ≤ t}) μ := by
        apply (iIndepSet_iff_meas_biInter
          (fun i => (hMeas i) measurableSet_Ioc)).2
        intro a
        exact hIndep.meas_biInter fun i _ => ⟨Ioc s t, measurableSet_Ioc, rfl⟩
      have hpc : p ∈ Icc (0 : ℝ) 1 := by
        refine ⟨sub_nonneg.2 (Real.exp_le_exp.2 ?_), ?_⟩
        · apply neg_le_neg
          exact mul_le_mul_of_nonneg_left hst hRate.le
        · exact (sub_le_self _ (Real.exp_pos _).le).trans (hp s hs).2
      have heq (ω : Ω) : {i : Fin N₀ | s < T i ω ∧ T i ω ≤ t}.ncard =
          survivingAtoms T s ω - survivingAtoms T t ω := by
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, survivingAtoms]
        have hsub : Finset.univ.filter (fun i => t < T i ω) ⊆
            Finset.univ.filter (fun i => s < T i ω) := by
          intro i h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact hst.trans_lt h
        rw [← Finset.card_sdiff_of_subset hsub]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
      refine ⟨hpc, ?_⟩
      have h := hi.hasLaw_ncard_binomial (q := ⟨p, hpc⟩)
        (fun i => (hMeas i) measurableSet_Ioc) hprob
      change HasLaw (fun ω => {i : Fin N₀ | s < T i ω ∧ T i ω ≤ t}.ncard) _ μ at h
      simpa only [heq] using h

end WantedExt.Physics
