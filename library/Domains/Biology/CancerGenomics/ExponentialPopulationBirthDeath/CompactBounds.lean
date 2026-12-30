/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Clocks
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic

/-!
# Square-integrable bounds on compact time intervals

First bound the sum of all mutation indicators at one individual. Discount
each potential binary descendant by its birth time to control on one event
the individuals and their mutations on every bounded time interval.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν : ℝ}

/-- For a countable family of measurable square-integrable real observables,
summability of their second-moment norms gives almost sure summability by
`summable_norm_of_tsum_eLpNorm_ne_top` and square integrability of the sum. -/
public theorem square_sum {ι : Type} [Countable ι] {u : PMF ℕ} {f : ι → Noise → ℝ}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 (noiseLaw u))
    (hs : Summable (fun i ↦ √(∫ ω, f i ω ^ 2 ∂noiseLaw u))) :
    (∀ᵐ ω ∂noiseLaw u, Summable fun i ↦ f i ω) ∧
      MemLp (fun ω ↦ ∑' i, f i ω) 2 (noiseLaw u) := by
  have hl (i : ι) : lpNorm (f i) 2 (noiseLaw u) = √(∫ ω, f i ω ^ 2 ∂noiseLaw u) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hf i).aestronglyMeasurable, sqrt_eq_rpow]
    norm_num [sq_abs]
  have hfin : ∑' i, eLpNorm (f i) 2 (noiseLaw u) ≠ ⊤ := by
    simp_rw [← ofReal_lpNorm (hf _), hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sqrt_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hae := (summable_norm_of_tsum_eLpNorm_ne_top one_le_two hfin).mono
    fun _ h ↦ h.of_norm
  have ht : AEStronglyMeasurable (fun ω ↦ ∑' i, f i ω) (noiseLaw u) :=
    (Measurable.tsum hm).aestronglyMeasurable
  refine ⟨hae, lt_of_le_of_lt ?_ hfin.lt_top⟩
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := Finset ι))
    (f := fun s ↦ ∑ i ∈ s, f i) _ _ ht
  · filter_upwards [hae] with ω h
    simp only [Finset.sum_apply]
    exact h.hasSum
  · exact Eventually.of_forall fun s ↦
      (eLpNorm_sum_le one_le_two).trans (sum_le_tsum _)
  · intro s
    convert (Finset.measurable_sum s fun i _ ↦ hm i).aestronglyMeasurable (μ := noiseLaw u) using 1
    exact funext fun ω ↦ Finset.sum_apply ω s f

private def marked (a ν : ℝ) (i : ℕ) : Set Noise :=
  {ω | mutationAge ν ω [] i < lifetime a ω []}

private lemma measurable_marked (a ν : ℝ) (i : ℕ) : MeasurableSet (marked a ν i) := by
  have hm : Measurable (fun ω : Noise ↦ mutationAge ν ω [] i) :=
    (measurable_age ν i).comp (measurable_pi_apply ([] : Individual)).snd.snd
  exact measurableSet_lt hm (by unfold lifetime; fun_prop)

private lemma marked_mass (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (i : ℕ) :
    (noiseLaw u).real (marked a ν i) = (ν / (ν + a)) ^ (i + 1) := by
  let := isProbabilityMeasure_expMeasure ha
  let μ := u.toMeasure.prod ((noiseLaw u).prod (noiseLaw u))
  have hvl : HasLaw (fun ω : Noise ↦ ((ω []).2.2, lifetime a ω []))
      (markLaw.prod (expMeasure a)) (noiseLaw u) :=
    (((MeasurePreserving.id markLaw).prod
      (measurePreserving_fst (μ := expMeasure a) (ν := μ))).comp
        (measurePreserving_clocks ha u)).hasLaw
  let S : Set ((ℕ → unitInterval) × ℝ) := {x | age ν x.1 i < x.2}
  have hs : MeasurableSet S := measurableSet_lt ((measurable_age ν i).comp measurable_fst)
    measurable_snd
  have hint : Integrable (S.indicator (1 : (ℕ → unitInterval) × ℝ → ℝ))
      (markLaw.prod (expMeasure a)) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [show (noiseLaw u).real (marked a ν i) = (markLaw.prod (expMeasure a)).real S from
    hvl.measureReal_eq hs, ← integral_indicator_one hs, integral_prod _ hint]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun v ↦ ?_)) (laplace_age hν ha.le i)
  change ∫ t, (Set.Ioi (age ν v i)).indicator (1 : ℝ → ℝ) t ∂expMeasure a =
    exp (-(a * age ν v i))
  rw [integral_indicator_one measurableSet_Ioi, expMeasure_real_Ioi_of_nonneg ha
    (age_nonneg hν v i)]

/-- One unit for the individual and one for each mutation strictly before its
death, using the root's clocks and the usual zero convention for a divergent series. -/
@[expose] public noncomputable def capacity (a ν : ℝ) (ω : Noise) : ℝ :=
  1 + ∑' i, if mutationAge ν ω [] i < lifetime a ω [] then (1 : ℝ) else 0

/-- The root capacity is measurable for any two rate parameters. -/
public theorem measurable_capacity (a ν : ℝ) : Measurable (capacity a ν) :=
  measurable_const.add (Measurable.tsum fun i ↦ Measurable.ite (measurable_marked a ν i)
    measurable_const measurable_const)

/-- The unit contribution to the capacity is always present. -/
public theorem one_le_capacity (a ν : ℝ) (ω : Noise) : 1 ≤ capacity a ν ω :=
  le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by split <;> simp)

/-- For positive lifetime and mutation rates the root has finitely many marks
before death almost surely and the root capacity is square integrable. -/
public theorem capacity_bound (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) :
    (∀ᵐ ω ∂noiseLaw u, {i | mutationAge ν ω [] i < lifetime a ω []}.Finite) ∧
      MemLp (capacity a ν) 2 (noiseLaw u) := by
  let f (i : ℕ) := (marked a ν i).indicator (1 : Noise → ℝ)
  have hm (i : ℕ) : Measurable (f i) :=
    measurable_const.indicator (measurable_marked a ν i)
  have hf (i : ℕ) : MemLp (f i) 2 (noiseLaw u) :=
    (memLp_const (1 : ℝ)).indicator (measurable_marked a ν i).nullMeasurableSet
  have he (i : ℕ) : √(∫ ω, f i ω ^ 2 ∂noiseLaw u) = √(ν / (ν + a)) ^ (i + 1) := by
    have hs (ω : Noise) : f i ω ^ 2 = f i ω := by
      by_cases h : ω ∈ marked a ν i <;> simp [f, h]
    simp_rw [hs]
    rw [integral_indicator_one (measurable_marked a ν i), marked_mass ha hν,
      ← sqrt_sq (pow_nonneg (sqrt_nonneg (ν / (ν + a))) (i + 1)),
      ← pow_mul, mul_comm, pow_mul, sq_sqrt (by positivity)]
  have hr : √(ν / (ν + a)) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    simpa using (div_lt_one (by positivity : 0 < ν + a)).2 (by linarith : ν < ν + a)
  obtain ⟨hs, hl⟩ := square_sum hm hf (by
    simp_rw [he, pow_succ]
    exact (summable_geometric_of_lt_one (sqrt_nonneg _) hr).mul_right _)
  constructor
  · filter_upwards [hs] with ω h
    have he := h.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
    refine (eventually_cofinite.mp he).subset fun i hi ↦ ?_
    have : ω ∈ marked a ν i := hi
    simp [f, this]
  · have he (i : ℕ) (ω : Noise) :
        f i ω = if mutationAge ν ω [] i < lifetime a ω [] then (1 : ℝ) else 0 := by
      simp [f, Set.indicator, marked]
    unfold capacity
    simpa only [Pi.add_def, he] using (memLp_const (1 : ℝ)).add hl

/-- The potential root and the two copies of a finite address set obtained by
appending the first and second child indices. -/
@[expose] public def expand (s : Finset Individual) : Finset Individual :=
  insert [] (s.image (· ++ [0]) ∪ s.image (· ++ [1]))

/-- A sum over the expanded address set splits into the root term and the two
sums indexed by the original addresses. -/
public theorem sum_expand (s : Finset Individual) (f : Individual → ℝ) :
    ∑ d ∈ expand s, f d =
      f [] + ((∑ c ∈ s, f (c ++ [0])) + ∑ c ∈ s, f (c ++ [1])) := by
  have hd : Disjoint (s.image (· ++ [0])) (s.image (· ++ [1])) := by
    refine Finset.disjoint_left.mpr ?_
    intro d h₀ h₁
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₀
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h₁
    simpa using congrArg List.reverse he
  rw [expand, Finset.sum_insert (by simp), Finset.sum_union hd,
    Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h),
    Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h)]

private lemma summable_tree {g : Individual → ℝ} (h : ∀ c, 0 ≤ g c)
    (hr : ∀ c k, g (c ++ [k]) = if k < 2 then g c / 3 else 0) : Summable g := by
  suffices hb : ∀ n : ℕ, ∀ s : Finset Individual, (∀ c ∈ s, c.length ≤ n) →
      ∑ c ∈ s, g c ≤ 3 * g [] from
    summable_of_sum_le h (fun s ↦ hb (s.sup List.length) s (fun _ hc ↦ Finset.le_sup hc))
  intro n
  induction n with
  | zero =>
    intro s hs
    have ht : s ⊆ {[]} := fun c hc ↦ by simpa using hs c hc
    refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ ↦ h i)).trans ?_
    rw [Finset.sum_singleton]
    linarith [h []]
  | succ n ih =>
    intro s hs
    let t := s.image List.dropLast
    have ht : ∑ c ∈ t, g c ≤ 3 * g [] := by
      apply ih
      intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      rw [List.length_dropLast]
      have := hs d hd
      omega
    have hsub : s.filter (fun c ↦ g c ≠ 0) ⊆ expand t := by
      intro c hc
      obtain ⟨hcs, hg⟩ := Finset.mem_filter.mp hc
      induction c using List.reverseRecOn with
      | nil => simp [expand]
      | append_singleton c k _ =>
        have hct : c ∈ t := Finset.mem_image.mpr ⟨_, hcs, by simp⟩
        have hk : k < 2 := by
          by_contra hge
          simp [hr, hge] at hg
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [expand, hct]
    rw [← Finset.sum_filter_of_ne (p := fun c ↦ g c ≠ 0) (fun _ _ hn ↦ hn)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ h i)).trans ?_
    rw [sum_expand]
    simp only [hr, zero_lt_two, one_lt_two, ↓reduceIte, ← Finset.sum_div]
    linarith

/-- The potential birth time at a fixed address is measurable for any rate. -/
public theorem measurable_birthTime (a : ℝ) (c : Individual) :
    Measurable fun ω ↦ birthTime a ω c := by
  induction c with
  | nil => simp [birthTime]
  | cons k c ih =>
    simp only [birthTime]
    exact ih.add (by unfold lifetime; fun_prop)

private noncomputable def weight (a ν : ℝ) (c : Individual) (ω : Noise) : ℝ :=
  if ∀ k ∈ c, k < 2 then
    exp (-(4 * a * birthTime a ω c)) * capacity a ν (subtree c ω)
  else 0

private lemma weight_nonneg (a ν : ℝ) (c : Individual) (ω : Noise) :
    0 ≤ weight a ν c ω := by
  unfold weight
  split
  · exact mul_nonneg (exp_pos _).le (zero_le_one.trans (one_le_capacity ..))
  · exact le_rfl

private lemma measurable_weight (a ν : ℝ) (c : Individual) : Measurable (weight a ν c) := by
  have hm : Measurable (subtree c) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  unfold weight
  split
  · exact (measurable_const.mul (measurable_birthTime a c)).neg.exp.mul
      ((measurable_capacity a ν).comp hm)
  · exact measurable_const

private lemma weight_succ (a ν : ℝ) (c : Individual) (k : ℕ) (hk : k < 2) (ω : Noise) :
    weight a ν (c ++ [k]) ω =
      exp (-(4 * a * lifetime a ω [])) * weight a ν c (subtree [k] ω) := by
  have he : subtree (c ++ [k]) ω = subtree c (subtree [k] ω) := by
    funext e
    simp [subtree, List.append_assoc]
  simp only [weight, List.forall_mem_append, List.forall_mem_singleton, hk, and_true,
    birthTime_append, birthTime, zero_add, he, mul_add, neg_add, exp_add]
  split <;> simp [mul_assoc]

private lemma weight_square (ha : 0 < a) (ν : ℝ) (u : PMF ℕ) (c : Individual) (k : ℕ)
    (hk : k < 2) :
    (∫ ω, weight a ν (c ++ [k]) ω ^ 2 ∂noiseLaw u) =
      (∫ ω, weight a ν c ω ^ 2 ∂noiseLaw u) / 9 := by
  let := isProbabilityMeasure_expMeasure ha
  have hp : MeasurePreserving (fun ω : Noise ↦ (lifetime a ω [], subtree [k] ω))
      (noiseLaw u) ((expMeasure a).prod (noiseLaw u)) := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ((MeasurePreserving.id _).prod
        (measurePreserving_fst.comp measurePreserving_snd)).comp (measurePreserving_split ha u)
    · exact ((MeasurePreserving.id _).prod
        (measurePreserving_snd.comp measurePreserving_snd)).comp (measurePreserving_split ha u)
  let F (x : ℝ × Noise) := exp (-(8 * a * x.1)) * weight a ν c x.2 ^ 2
  have hm : Measurable F := by
    unfold F
    exact (measurable_const.mul measurable_fst).neg.exp.mul
      (((measurable_weight a ν c).comp measurable_snd).pow_const 2)
  have he : (fun ω ↦ weight a ν (c ++ [k]) ω ^ 2) =
      F ∘ (fun ω : Noise ↦ (lifetime a ω [], subtree [k] ω)) := by
    funext ω
    rw [weight_succ a ν c k hk, mul_pow, ← Real.exp_nat_mul]
    simp only [F, Function.comp_apply]
    push_cast
    ring_nf
  rw [he, hp.hasLaw.integral_comp hm.aestronglyMeasurable]
  change (∫ x : ℝ × Noise, exp (-(8 * a * x.1)) * weight a ν c x.2 ^ 2
    ∂(expMeasure a).prod (noiseLaw u)) = _
  rw [integral_prod_mul (fun x ↦ exp (-(8 * a * x))) (fun w ↦ weight a ν c w ^ 2),
    ← DriftDivisionThreshold.cycleLaplace,
    (DriftDivisionThreshold.extinctionThreshold_expMeasure ha).1 _ (by positivity)]
  have he' : a / (a + 8 * a) = 1 / 9 := by field_simp; ring
  rw [he']
  ring

private lemma weight_bound (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) :
    (∀ᵐ ω ∂noiseLaw u, Summable fun c ↦ weight a ν c ω) ∧
      MemLp (fun ω ↦ ∑' c, weight a ν c ω) 2 (noiseLaw u) := by
  apply square_sum (measurable_weight a ν)
  · intro c
    have h := (capacity_bound ha hν u).2.comp_measurePreserving (measurePreserving_subtree u c)
    apply h.mono' (measurable_weight a ν c).aestronglyMeasurable
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..), Function.comp_apply]
    have hc := zero_le_one.trans (one_le_capacity a ν (subtree c ω))
    unfold weight
    split
    · exact mul_le_of_le_one_left hc (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by positivity) (birthTime_nonneg ha ω c))))
    · exact hc
  · apply summable_tree (fun _ ↦ sqrt_nonneg _)
    intro c k
    split
    next hk =>
      rw [weight_square ha ν u c k hk, sqrt_div (integral_nonneg (fun _ ↦ sq_nonneg _))]
      norm_num
    next hk =>
      have hn : ¬∀ i ∈ c ++ [k], i < 2 := fun h ↦ hk (h k (by simp))
      have hz (ω : Noise) : weight a ν (c ++ [k]) ω = 0 := by
        rw [weight, ite_eq_right hn]
      simp [hz]

/-- An upper bound for the total capacity of individuals born by `R`, almost surely
for binary offspring and positive lifetime and mutation rates. It uses all potential
binary addresses with a birth-time discount of rate `4 * a`. -/
public noncomputable def envelope (a ν R : ℝ) (ω : Noise) : ℝ :=
  exp (4 * a * R) * ∑' c, weight a ν c ω

/-- The discounted envelope is nonnegative at every time. -/
public theorem envelope_nonneg (a ν R : ℝ) (ω : Noise) : 0 ≤ envelope a ν R ω :=
  mul_nonneg (exp_pos _).le (tsum_nonneg fun _ ↦ weight_nonneg ..)

/-- With positive lifetime and mutation rates the envelope at a fixed real horizon
has a finite second moment under any offspring law. -/
public theorem memLp_envelope (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (R : ℝ) :
    MemLp (envelope a ν R) 2 (noiseLaw u) :=
  (weight_bound ha hν u).2.const_mul _

/-- Properties of one realization used to count descendants and mutations on compact
intervals. The bounds hold simultaneously for every real horizon. -/
public structure Regular (a ν : ℝ) (ω : Noise) : Prop where
  binary : ∀ c, offspring ω c = 0 ∨ offspring ω c = 2
  marks : ∀ c, {i | mutationAge ν ω c i < lifetime a ω c}.Finite
  births : ∀ R, {c | IsBorn ω c ∧ birthTime a ω c ≤ R}.Finite
  bound : ∀ R (s : Finset Individual), (∀ c ∈ s, IsBorn ω c ∧ birthTime a ω c ≤ R) →
    (∑ c ∈ s, capacity a ν (subtree c ω)) ≤ envelope a ν R ω

private lemma binary_address {ω : Noise} (hb : ∀ c, offspring ω c = 0 ∨ offspring ω c = 2)
    {c : Individual} (hc : IsBorn ω c) : ∀ i ∈ c, i < 2 := by
  induction c with
  | nil => simp
  | cons k c ih =>
    obtain ⟨hc, hk⟩ := hc
    have := hb c
    exact List.forall_mem_cons.mpr ⟨by omega, ih hc⟩

/-- Under an offspring law concentrated on zero and two, with positive lifetime
and mutation rates, almost every realization is regular. -/
public theorem ae_regular (ha : 0 < a) (hν : 0 < ν) {u : PMF ℕ} (hu : u 0 + u 2 = 1) :
    ∀ᵐ ω ∂noiseLaw u, Regular a ν ω := by
  have hm : ∀ᵐ ω ∂noiseLaw u, ∀ c, {i | mutationAge ν ω c i < lifetime a ω c}.Finite :=
    ae_all_iff.mpr fun c ↦ (measurePreserving_subtree u c).quasiMeasurePreserving.ae
      (capacity_bound ha hν u).1
  filter_upwards [ae_binary hu, hm, (weight_bound ha hν u).1] with ω hb hm hs
  have hw (R : ℝ) (c : Individual) (hc : IsBorn ω c ∧ birthTime a ω c ≤ R) :
      exp (-(4 * a * R)) * capacity a ν (subtree c ω) ≤ weight a ν c ω := by
    rw [weight, ite_eq_left (binary_address hb hc.1)]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hc.2 (by positivity))))
      (zero_le_one.trans (one_le_capacity ..))
  refine ⟨hb, hm, fun R ↦ ?_, fun R s ht ↦ ?_⟩
  · have he := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (exp_pos (-(4 * a * R))))
    refine (eventually_cofinite.mp he).subset fun c hc ↦ ?_
    exact not_lt.mpr ((le_mul_of_one_le_right (exp_pos _).le
      (one_le_capacity a ν (subtree c ω))).trans (hw R c hc))
  · rw [envelope, ← inv_mul_le_iff₀ (exp_pos _), ← exp_neg, Finset.mul_sum]
    refine (Finset.sum_le_sum fun c hc ↦ hw R c (ht c hc)).trans ?_
    exact hs.sum_le_tsum s (fun _ _ ↦ weight_nonneg ..)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
