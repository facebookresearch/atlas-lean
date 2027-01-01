/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

/-!
# Waiting time for `k` mutations when later mutations are fast

This file proves Theorem 2 of Chao and Schweinsberg for the spatial mutation model of
`Domains.Biology.CancerGenomics.SpatialMutationModel`
(`tendstoInDistribution_waitingTime_fast`): if `d ≥ 1`, the speed `α` and the rates `μ_i`, `i ≥ 1`,
are positive, the rates increase asymptotically,
`μ_1 ≫ α / N^{(d+1)/d}` and `μ_2 ≫ (N μ_1)^{d+1} / α^d`, then for every `k ≥ 2` the rescaled
waiting time `N μ_1 σ_k` converges in distribution to the exponential law of rate `1`.

## Proof outline

* **Measurability.** Almost every restricted Poisson process is a finite measure carried by its
  atoms, so the event "a type-`k` mutation succeeds before `t`" agrees almost surely with the
  positivity of a measurable functional, built recursively through finite kernels. Hence
  `σ_k` is almost everywhere measurable.
* **First mutation.** For `N ≥ 1` and `t > 0`, almost surely `σ_1 < t` iff the first process charges
  `cube × (-∞, t)`, so `N μ_1 σ_1` has exactly the law `Exp(1)` for every `N ≥ 1`.
* **Fast later mutations.** Use a grid of space-time cells of side `L / M` and length `h`. For
  `N, M ≥ 1`, `h > 0` and `d L / M ≤ α h`, the probability that `σ_1 ≤ σ_k < σ_1 + 2 k h` fails is
  at most `e^{-N μ_1 (n + 1) h} + (n + 2) N μ_1 h ∑_{1 ≤ j < k} e^{-μ_{j+1} (L/M)^d h}`. With
  `h = ε / (2 k N μ_1)`, choose `n` large first, then `N`: the two hypotheses make this
  probability small, so
  `N μ_1 (σ_k - σ_1) → 0` in probability.
* **Slutsky.** Convergence in distribution then follows from
  `tendstoInDistribution_of_tendstoInMeasure_sub`.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180, <https://doi.org/10.1017/jpr.2022.120>; numbering as
  in arXiv:2108.09590v1, Theorem 2.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open Domains.Biology.CancerGenomics.SpatialMutationModel
open MathlibExt.Probability.PoissonPointProcess

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

section Helpers

variable {d : ℕ}

/- Coordinatewise closeness bounds the torus distance. -/
private theorem torusDist_le_of_abs_le (hd : 1 ≤ d) {L ρ : ℝ} (hρ : 0 ≤ ρ) {x y : Fin d → ℝ}
    (h : ∀ i, |x i - y i| ≤ ρ) : torusDist L x y ≤ d * ρ := by
  rw [torusDist_eq]
  have h1 : ∑ i, ‖((x i - y i : ℝ) : AddCircle L)‖ ^ 2 ≤ ∑ _i : Fin d, ρ ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((QuotientAddGroup.norm_mk_le_norm).trans (by rw [Real.norm_eq_abs]; exact h i)) 2
  have h2 : ∑ _i : Fin d, ρ ^ 2 ≤ ((d : ℝ) * ρ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc √(∑ i, ‖((x i - y i : ℝ) : AddCircle L)‖ ^ 2) ≤ √(((d : ℝ) * ρ) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans h2)
    _ = d * ρ := Real.sqrt_sq (by positivity)

/- A torus ball of positive radius meets the cube in positive volume. -/
private theorem volume_ball_cube_pos (hd : 1 ≤ d) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {y : Fin d → ℝ} (hy : y ∈ cube d L) :
    0 < volume {x | x ∈ cube d L ∧ torusDist L x y ≤ r} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ : 0 < r / d := div_pos hr hd'
  have hsub : (Set.univ.pi fun i => Ioo (max 0 (y i - r / d)) (min L (y i + r / d))) ⊆
      {x | x ∈ cube d L ∧ torusDist L x y ≤ r} := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo, max_lt_iff, lt_min_iff] at hx
    refine ⟨fun i _ => ⟨(hx i).1.1.le, (hx i).2.1⟩, ?_⟩
    have := torusDist_le_of_abs_le hd hρ.le (L := L) (x := x) (y := y) fun i => by
      rw [abs_le]; constructor <;> linarith [(hx i).1.2, (hx i).2.2]
    calc torusDist L x y ≤ d * (r / d) := this
      _ = r := by field_simp
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_pi_Ioo]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (ENNReal.ofReal_pos.2 (sub_pos.2 ?_)).ne')
  have hyi := hy i (Set.mem_univ i)
  exact max_lt (lt_min hL (by linarith [hyi.1])) (lt_min (by linarith [hyi.2]) (by linarith))

/- After a type-`(k+1)` event on a type-`k` site, the type-`(k+1)` region has positive volume. -/
private theorem volume_typeAtLeast_succ_pos (hd : 1 ≤ d) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {pts : ℕ → Set (SpaceTime d)} {k : ℕ} {p : SpaceTime d} (hp : p ∈ pts (k + 1))
    (hpk : p.1 ∈ typeAtLeast L a pts k p.2) {s : ℝ} (hs : p.2 < s) :
    0 < volume (typeAtLeast L a pts (k + 1) s) := by
  refine (volume_ball_cube_pos hd hL (mul_pos ha (sub_pos.2 hs))
    (typeAtLeast_subset_cube k _ hpk)).trans_le (measure_mono ?_)
  rintro x ⟨hx, hxd⟩
  exact ⟨hx, p, hp, hs.le, hpk, hxd⟩

private theorem firstTime_nonneg {L a : ℝ} {pts : ℕ → Set (SpaceTime d)} (k : ℕ) :
    0 ≤ firstTime L a pts k :=
  Real.sInf_nonneg fun _ hs => hs.1.le

/- For `t, L, a > 0` and `d ≥ 1`, `σ_{k+1} < t` iff no type-`(k+1)` event ever succeeds, or one
succeeds before `t`. -/
private theorem firstTime_lt_iff (hd : 1 ≤ d) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {pts : ℕ → Set (SpaceTime d)} (k : ℕ) {t : ℝ} (ht : 0 < t) :
    firstTime L a pts (k + 1) < t ↔ (¬ ∃ p ∈ pts (k + 1), p.1 ∈ typeAtLeast L a pts k p.2) ∨
      ∃ p ∈ pts (k + 1), p.2 < t ∧ p.1 ∈ typeAtLeast L a pts k p.2 := by
  set S := {s : ℝ | 0 < s ∧ 0 < volume (typeAtLeast L a pts (k + 1) s)} with hS
  have key : ∀ t, 0 < t → ((∃ s ∈ S, s < t) ↔
      ∃ p ∈ pts (k + 1), p.2 < t ∧ p.1 ∈ typeAtLeast L a pts k p.2) := by
    intro t ht
    constructor
    · rintro ⟨s, ⟨-, hsv⟩, hst⟩
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hsv.ne'
      obtain ⟨-, p, hp, hps, hpk, -⟩ := hx
      exact ⟨p, hp, hps.trans_lt hst, hpk⟩
    · rintro ⟨p, hp, hpt, hpk⟩
      refine ⟨(max p.2 0 + t) / 2, ⟨?_, volume_typeAtLeast_succ_pos hd hL ha hp hpk ?_⟩, ?_⟩
      · linarith [le_max_right p.2 0]
      · linarith [le_max_left p.2 0, max_lt hpt ht]
      · linarith [max_lt hpt ht]
  change sInf S < t ↔ _
  by_cases hne : S.Nonempty
  · have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.le⟩
    have hany : ∃ p ∈ pts (k + 1), p.1 ∈ typeAtLeast L a pts k p.2 := by
      obtain ⟨s, hs⟩ := hne
      obtain ⟨p, hp, -, hpk⟩ := (key (s + 1) (by linarith [hs.1])).1 ⟨s, hs, by linarith⟩
      exact ⟨p, hp, hpk⟩
    rw [csInf_lt_iff hbdd hne, key t ht]
    simp [hany]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sInf_empty]
    simp only [ht, true_iff]
    left
    rintro ⟨p, hp, hpk⟩
    obtain ⟨s, hs, -⟩ := (key (max p.2 0 + 1) (by positivity)).2
      ⟨p, hp, by linarith [le_max_left p.2 0], hpk⟩
    rw [hne] at hs
    exact hs


/- If the region of type `K` has positive volume at some positive time, then `σ_j ≤ σ_K` for
`j ≤ K`. -/
private theorem firstTime_le_of_nonempty {L a : ℝ} {pts : ℕ → Set (SpaceTime d)} {j K : ℕ}
    (hjK : j ≤ K) (hK : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pts K t)}.Nonempty) :
    firstTime L a pts j ≤ firstTime L a pts K := by
  induction K, hjK using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih =>
    have hK' : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pts K t)}.Nonempty := by
      obtain ⟨t, ht0, htv⟩ := hK
      exact ⟨t, ht0, htv.trans_le (measure_mono (typeAtLeast_succ_subset K t))⟩
    exact (ih hK').trans (firstTime_le_firstTime_succ K hK)

/- Events in length-`h` time slots starting `2 h` apart, in a box of diameter at most `a h`, form a
chain of mutations. -/
private theorem chain_exists {L a h τ : ℝ} {pts : ℕ → Set (SpaceTime d)}
    {box : Set (Fin d → ℝ)} {k : ℕ} (hh : 0 ≤ h) (hbox : box ⊆ cube d L)
    (hdist : ∀ x ∈ box, ∀ y ∈ box, torusDist L x y ≤ a * h) (ha : 0 ≤ a)
    (hpts : ∀ j, j < k → ∃ q ∈ pts (j + 1),
      q ∈ box ×ˢ Ico (τ + 2 * (j : ℝ) * h) (τ + 2 * (j : ℝ) * h + h)) :
    ∀ j, j < k → ∃ q ∈ pts (j + 1),
      q ∈ box ×ˢ Ico (τ + 2 * (j : ℝ) * h) (τ + 2 * (j : ℝ) * h + h) ∧
        q.1 ∈ typeAtLeast L a pts j q.2
  | 0, hj => by
    obtain ⟨q, hq, hqR⟩ := hpts 0 hj
    exact ⟨q, hq, hqR, hbox hqR.1⟩
  | j + 1, hj => by
    obtain ⟨p, hp, hpR, hpt⟩ := chain_exists hh hbox hdist ha hpts j (by omega)
    obtain ⟨q, hq, hqR⟩ := hpts (j + 1) hj
    have h1 := hpR.2.2
    have h2 := hqR.2.1
    push_cast at h2
    have hgap : h ≤ q.2 - p.2 := by linarith
    refine ⟨q, hq, hqR, hbox hqR.1, p, hp, by linarith, hpt, ?_⟩
    calc torusDist L q.1 p.1 ≤ a * h := hdist _ hqR.1 _ hpR.1
      _ ≤ a * (q.2 - p.2) := mul_le_mul_of_nonneg_left hgap ha

variable {E : Type*} [MeasurableSpace E]

/- The normalized measure `m / m(E)`, a sub-probability measure. -/
private noncomputable def nrm (m : Measure E) : Measure E := (m univ)⁻¹ • m

private theorem nrm_apply_eq_zero_iff {m : Measure E} (hm : m univ ≠ ⊤) (s : Set E) :
    nrm m s = 0 ↔ m s = 0 := by
  simp [nrm, hm]

private theorem nrm_univ_le (m : Measure E) : nrm m univ ≤ 1 := by
  simp only [nrm, smul_apply, smul_eq_mul]
  rcases eq_or_ne (m univ) 0 with h | h
  · simp [h]
  rcases eq_or_ne (m univ) ⊤ with h' | h'
  · simp [h']
  · rw [ENNReal.inv_mul_cancel h h']

private theorem measurable_nrm : Measurable (nrm : Measure E → Measure E) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [nrm, smul_apply, smul_eq_mul]
  exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hs)

private theorem measurable_nrm_section {α : Type*} [MeasurableSpace α] {f : α → Measure E}
    (hf : Measurable f) {t : Set (α × E)} (ht : MeasurableSet t) :
    Measurable fun a => nrm (f a) (Prod.mk a ⁻¹' t) := by
  let κ : Kernel α E := ⟨fun a => nrm (f a), measurable_nrm.comp hf⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => nrm_univ_le _⟩⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) ht

/- The normalized mass of the non-atoms of `m`. -/
private noncomputable def diffuseMass (m : Measure E) : ℝ≥0∞ := nrm m {x | nrm m {x} = 0}

private theorem measurable_diffuseMass [MeasurableEq E] :
    Measurable (diffuseMass : Measure E → ℝ≥0∞) := by
  have h1 : Measurable fun z : Measure E × E => nrm z.1 {z.2} := by
    have := measurable_nrm_section (f := fun z : Measure E × E => z.1) measurable_fst
      (t := {w : (Measure E × E) × E | w.2 = w.1.2})
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
    have heq : ∀ z : Measure E × E, Prod.mk z ⁻¹' {w : (Measure E × E) × E | w.2 = w.1.2} =
        {z.2} := fun z => by ext y; simp
    simpa only [heq] using this
  exact measurable_nrm_section (f := fun m : Measure E => m) measurable_id
    (t := {z : Measure E × E | nrm z.1 {z.2} = 0}) (h1 (measurableSet_singleton 0))

private theorem exists_atom_of_ne_zero {m : Measure E} (hm : m univ ≠ ⊤)
    (hdiff : diffuseMass m = 0) {s : Set E} (hs : m s ≠ 0) : ∃ x ∈ s, m {x} ≠ 0 := by
  by_contra hcon
  apply hs
  have hZ : m {x | nrm m {x} = 0} = 0 := (nrm_apply_eq_zero_iff hm _).1 hdiff
  refine measure_mono_null (fun x hx => ?_) hZ
  exact (nrm_apply_eq_zero_iff hm _).2 (by by_contra h; exact hcon ⟨x, hx, h⟩)

private theorem countingMeasure_univ_ne_top {n : ℕ} (x : Fin n → E) :
    countingMeasure x univ ≠ ⊤ := by
  simp [countingMeasure]

private theorem countingMeasure_apply' [MeasurableSingletonClass E] {n : ℕ} (x : Fin n → E)
    (s : Set E) : countingMeasure x s = ∑ i, s.indicator 1 (x i) := by
  simp [countingMeasure, Measure.dirac_apply]

private theorem diffuseMass_countingMeasure [MeasurableSingletonClass E] {n : ℕ}
    (x : Fin n → E) : diffuseMass (countingMeasure x) = 0 := by
  have hm := countingMeasure_univ_ne_top x
  rw [diffuseMass, nrm_apply_eq_zero_iff hm, countingMeasure_apply']
  refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem ?_ _
  intro hi
  have hi' : countingMeasure x {x i} = 0 := (nrm_apply_eq_zero_iff hm _).1 hi
  have h1 : (1 : ℝ≥0∞) ≤ countingMeasure x {x i} := by
    rw [countingMeasure_apply']
    calc (1 : ℝ≥0∞) = ({x i} : Set E).indicator 1 (x i) := by simp
      _ ≤ ∑ j, ({x i} : Set E).indicator 1 (x j) :=
        Finset.single_le_sum (f := fun j => ({x i} : Set E).indicator (1 : E → ℝ≥0∞) (x j))
          (fun _ _ => by simp) (Finset.mem_univ i)
  rw [hi'] at h1
  exact absurd h1 (by norm_num)

private theorem ae_poissonPointProcess_of_forall (μ : Measure E) [IsFiniteMeasure μ]
    {p : Measure E → Prop} (hp : MeasurableSet {m | p m})
    (h : ∀ n (x : Fin n → E), p (countingMeasure x)) :
    ∀ᵐ m ∂(poissonPointProcess μ), p m := by
  have hc : MeasurableSet {m | ¬ p m} := hp.compl
  rw [ae_iff, poissonPointProcess, Measure.sum_apply _ hc]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [smul_apply, Measure.map_apply (measurable_countingMeasure n) hc]
  have : countingMeasure ⁻¹' {m | ¬ p m} = (∅ : Set (Fin n → E)) := by
    ext x
    simp [h n x]
  simp [this]

private theorem aemeasurable_of_map_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → β} {ν : Measure β} (h : P.map g = ν)
    {S : Set β} (hS : MeasurableSet S) (h0 : ν S ≠ 0) (h1 : ν S ≠ 1) : AEMeasurable g P := by
  classical
  by_contra hg
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hg (IsProbabilityMeasure.ne_zero P)] at h
  subst h
  rw [Measure.dirac_apply' _ hS, Set.indicator_apply] at h0 h1
  split_ifs at h0 h1 <;> simp_all

/- The chain sets: `(ω, p) ∈ chainSet L a G j` encodes `p.1 ∈ ψ_j(p.2)`. -/
private def chainSet {Ω : Type*} (L a : ℝ) (G : ℕ → Ω → Measure (SpaceTime d)) :
    ℕ → Set (Ω × SpaceTime d)
  | 0 => {z | z.2.1 ∈ cube d L}
  | j + 1 => {z | z.2.1 ∈ cube d L ∧ nrm (G j z.1) {q | (z.1, q) ∈ chainSet L a G j ∧
      q.2 ≤ z.2.2 ∧ torusDist L z.2.1 q.1 ≤ a * (z.2.2 - q.2)} ≠ 0}

private theorem continuous_torusDist (L : ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => torusDist L p.1 p.2 := by
  unfold torusDist
  fun_prop

private theorem measurable_torusDist (L : ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => torusDist L p.1 p.2 :=
  (continuous_torusDist L).measurable

private theorem measurable_torusDist_comp {α : Type*} [MeasurableSpace α] (L : ℝ)
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => torusDist L (f x) (g x) := by
  have := (measurable_torusDist L).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using this

private theorem measurableSet_reach {Ω : Type*} [MeasurableSpace Ω] (L a : ℝ)
    {Q : Set (Ω × SpaceTime d)} (hQ : MeasurableSet Q) :
    MeasurableSet {w : (Ω × SpaceTime d) × SpaceTime d |
        (w.1.1, w.2) ∈ Q ∧ w.2.2 ≤ w.1.2.2 ∧
          torusDist L w.1.2.1 w.2.1 ≤ a * (w.1.2.2 - w.2.2)} := by
  have h1 : Measurable fun w : (Ω × SpaceTime d) × SpaceTime d => (w.1.1, w.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have h3 : Measurable fun w : (Ω × SpaceTime d) × SpaceTime d =>
      torusDist L w.1.2.1 w.2.1 :=
    measurable_torusDist_comp L measurable_fst.snd.fst measurable_snd.fst
  exact (hQ.preimage h1).inter
    ((measurableSet_le measurable_snd.snd measurable_fst.snd.snd).inter
      (measurableSet_le h3 ((measurable_fst.snd.snd.sub measurable_snd.snd).const_mul a)))

private theorem measurableSet_cube (L : ℝ) : MeasurableSet (cube d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem measurableSet_chainSet {Ω : Type*} [MeasurableSpace Ω] (L a : ℝ)
    {G : ℕ → Ω → Measure (SpaceTime d)} (hG : ∀ j, Measurable (G j)) :
    ∀ j, MeasurableSet (chainSet L a G j)
  | 0 => (measurableSet_cube L).preimage (measurable_fst.comp measurable_snd)
  | j + 1 => by
    have hT := measurableSet_reach L a (measurableSet_chainSet L a hG j)
    exact ((measurableSet_cube L).preimage (measurable_fst.comp measurable_snd)).inter
      ((measurable_nrm_section ((hG j).comp measurable_fst) hT)
        (measurableSet_singleton 0).compl)

/- Unfolding the chain sets for a sample whose restricted processes are finite and atomic. -/
private theorem mem_chainSet_iff {Ω : Type*} (L a H : ℝ) (G : ℕ → Ω → Measure (SpaceTime d))
    (η : ℕ → Ω → Measure (SpaceTime d)) (ω : Ω)
    (hG : ∀ j, G j ω = (η (j + 1) ω).restrict {q | q.2 ≤ H}) (hfin : ∀ j, G j ω univ ≠ ⊤)
    (hdiff : ∀ j, diffuseMass (G j ω) = 0) :
    ∀ j (p : SpaceTime d), p.2 ≤ H →
      ((ω, p) ∈ chainSet L a G j ↔ p.1 ∈ typeAtLeast L a (fun i => atoms (η i ω)) j p.2)
  | 0, _, _ => Iff.rfl
  | j + 1, p, hp => by
    have key : ∀ q : SpaceTime d, q.2 ≤ H → (G j ω {q} ≠ 0 ↔ q ∈ atoms (η (j + 1) ω)) := by
      intro q hq
      rw [hG j, Measure.restrict_apply (measurableSet_singleton q),
        Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hq)]
      rfl
    have ih := fun q (hq : q.2 ≤ H) => mem_chainSet_iff L a H G η ω hG hfin hdiff j q hq
    change (p.1 ∈ cube d L ∧ nrm (G j ω) {q | (ω, q) ∈ chainSet L a G j ∧ q.2 ≤ p.2 ∧
      torusDist L p.1 q.1 ≤ a * (p.2 - q.2)} ≠ 0) ↔ (p.1 ∈ cube d L ∧
      ∃ q ∈ atoms (η (j + 1) ω), q.2 ≤ p.2 ∧
        q.1 ∈ typeAtLeast L a (fun i => atoms (η i ω)) j q.2 ∧
          torusDist L p.1 q.1 ≤ a * (p.2 - q.2))
    refine and_congr Iff.rfl ?_
    rw [Ne, nrm_apply_eq_zero_iff (hfin j), ← Ne]
    constructor
    · intro h
      obtain ⟨q, hqS, hq⟩ := exists_atom_of_ne_zero (hfin j) (hdiff j) h
      obtain ⟨hq1, hq2, hq3⟩ := hqS
      exact ⟨q, (key q (hq2.trans hp)).1 hq, hq2, (ih q (hq2.trans hp)).1 hq1, hq3⟩
    · rintro ⟨q, hq, hq2, hq1, hq3⟩
      have hmem : q ∈ {q' : SpaceTime d | (ω, q') ∈ chainSet L a G j ∧ q'.2 ≤ p.2 ∧
          torusDist L p.1 q'.1 ≤ a * (p.2 - q'.2)} := ⟨(ih q (hq2.trans hp)).2 hq1, hq2, hq3⟩
      exact ((pos_iff_ne_zero.2 ((key q (hq2.trans hp)).2 hq)).trans_le
        (measure_mono (Set.singleton_subset_iff.2 hmem))).ne'

/- The measurable form of "a type-`(k+1)` event succeeds before `t`". -/
private theorem hit_iff {Ω : Type*} (L a H : ℝ) (G : ℕ → Ω → Measure (SpaceTime d))
    (η : ℕ → Ω → Measure (SpaceTime d)) (ω : Ω)
    (hG : ∀ j, G j ω = (η (j + 1) ω).restrict {q | q.2 ≤ H}) (hfin : ∀ j, G j ω univ ≠ ⊤)
    (hdiff : ∀ j, diffuseMass (G j ω) = 0) (k : ℕ) {t : ℝ} (ht : t ≤ H) :
    nrm (G k ω) {p | p.2 < t ∧ (ω, p) ∈ chainSet L a G k} ≠ 0 ↔
      ∃ p ∈ atoms (η (k + 1) ω), p.2 < t ∧
        p.1 ∈ typeAtLeast L a (fun i => atoms (η i ω)) k p.2 := by
  have key : ∀ q : SpaceTime d, q.2 ≤ H → (G k ω {q} ≠ 0 ↔ q ∈ atoms (η (k + 1) ω)) := by
    intro q hq
    rw [hG k, Measure.restrict_apply (measurableSet_singleton q),
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hq)]
    rfl
  have ih := fun q (hq : q.2 ≤ H) => mem_chainSet_iff L a H G η ω hG hfin hdiff k q hq
  rw [Ne, nrm_apply_eq_zero_iff (hfin k), ← Ne]
  constructor
  · intro h
    obtain ⟨q, hqS, hq⟩ := exists_atom_of_ne_zero (hfin k) (hdiff k) h
    obtain ⟨hq2, hq1⟩ := hqS
    exact ⟨q, (key q (hq2.le.trans ht)).1 hq, hq2, (ih q (hq2.le.trans ht)).1 hq1⟩
  · rintro ⟨q, hq, hq2, hq1⟩
    have hmem : q ∈ {p : SpaceTime d | p.2 < t ∧ (ω, p) ∈ chainSet L a G k} :=
      ⟨hq2, (ih q (hq2.le.trans ht)).2 hq1⟩
    exact ((pos_iff_ne_zero.2 ((key q (hq2.le.trans ht)).2 hq)).trans_le
      (measure_mono (Set.singleton_subset_iff.2 hmem))).ne'

/- Void probabilities of a Poisson point process. -/
private theorem poissonPointProcess_eq_zero (ν : Measure E) [IsFiniteMeasure ν] {B : Set E}
    (hB : MeasurableSet B) :
    poissonPointProcess ν ((fun m : Measure E => m B) ⁻¹' {0}) =
      ENNReal.ofReal (Real.exp (-(ν B).toReal)) := by
  have h : ((poissonPointProcess ν).map (fun m => m B)) {0} =
      ((poissonMeasure (ν B).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) {0} := by
    rw [map_apply_eq_poissonMeasure ν hB]
  rw [Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton 0),
    Measure.map_apply measurable_from_nat (measurableSet_singleton 0)] at h
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [hpre, poissonMeasure_singleton] at h
  rw [h]
  congr 1
  norm_num
  rfl

/- The horizon intensity of a box times an interval. -/
private theorem horizonIntensity_prod (L c H : ℝ) {A : Fin d → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) {I : Set ℝ} (hI : MeasurableSet I) :
    horizonIntensity d L c H ((Set.univ.pi A) ×ˢ I) =
      c.toNNReal * ((∏ i, volume (A i ∩ Ico 0 L)) * volume (I ∩ Icc 0 H)) := by
  rw [horizonIntensity, smul_apply, Measure.prod_prod, Measure.pi_pi]
  simp only [Measure.restrict_apply (hA _), Measure.restrict_apply hI]
  rfl

/- The torus of index `N ≥ 1` has positive side. -/
private theorem torusSide_pos {N : ℕ} (hN : 1 ≤ N) : 0 < torusSide d N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

private theorem horizonIntensity_univ_toReal_pos {L c H : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hH : 0 < H) : 0 < (horizonIntensity d L c H univ).toReal := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  have huniv : (univ : Set (SpaceTime d)) = (Set.univ.pi fun _ => univ) ×ˢ univ := by
    simp
  rw [huniv, horizonIntensity_prod L c H (fun _ => MeasurableSet.univ) MeasurableSet.univ]
  simp only [univ_inter, Real.volume_Ico, Real.volume_Icc, sub_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · simpa using hc
  · exact pow_ne_zero _ (by simpa using hL)
  · simpa using hH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : ℕ → ℕ → ℝ} {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}

/- The restriction of a mutation process to a finite horizon is almost measurable. -/
private theorem aemeasurable_restrict (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 1 ≤ i) (H : ℕ) :
    AEMeasurable (fun ω => (η N i ω).restrict {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) P := by
  have hpos := horizonIntensity_univ_toReal_pos (d := d) (torusSide_pos (d := d) hN)
    (hμ N i hi) (show (0 : ℝ) < ((H + 1 : ℕ) : ℝ) by positivity)
  refine aemeasurable_of_map_eq (hM.poisson N i hi _)
    (S := (fun m : Measure (SpaceTime d) => m univ) ⁻¹' {0})
    ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)) ?_ ?_
  · rw [poissonPointProcess_eq_zero _ MeasurableSet.univ]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · rw [poissonPointProcess_eq_zero _ MeasurableSet.univ, Ne, ENNReal.ofReal_eq_one,
      Real.exp_eq_one_iff]
    linarith

/- Almost every sample has finite atomic restricted processes. -/
private theorem ae_good (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, ∀ H j : ℕ,
      (η N (j + 1) ω).restrict {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)} =
        (aemeasurable_restrict hμ hM hN (Nat.le_add_left 1 j) H).mk _ ω ∧
      (η N (j + 1) ω).restrict {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)} univ ≠ ⊤ ∧
      diffuseMass ((η N (j + 1) ω).restrict {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) = 0 := by
  rw [ae_all_iff]
  intro H
  rw [ae_all_iff]
  intro j
  have hg := aemeasurable_restrict hμ hM hN (Nat.le_add_left 1 j) H
  have hlaw := hM.poisson N (j + 1) (Nat.le_add_left 1 j) ((H + 1 : ℕ) : ℝ)
  have h1 := ae_of_ae_map hg (p := fun m => m univ ≠ ⊤) (by
    rw [hlaw]
    exact ae_poissonPointProcess_of_forall _
      ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ⊤).compl)
      fun n x => countingMeasure_univ_ne_top x)
  have h2 := ae_of_ae_map hg (p := fun m => diffuseMass m = 0) (by
    rw [hlaw]
    exact ae_poissonPointProcess_of_forall _
      (measurable_diffuseMass (measurableSet_singleton 0))
      fun n x => diffuseMass_countingMeasure x)
  filter_upwards [hg.ae_eq_mk, h1, h2] with ω hω1 hω2 hω3
  exact ⟨hω1, hω2, hω3⟩

/- The waiting times are almost measurable. -/
private theorem aemeasurable_waitingTime (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) : AEMeasurable (fun ω => waitingTime α η N (k + 1) ω) P := by
  have hL := torusSide_pos (d := d) hN
  set L := torusSide d N
  let G : ℕ → ℕ → Ω → Measure (SpaceTime d) := fun H j =>
    (aemeasurable_restrict hμ hM hN (Nat.le_add_left 1 j) H).mk _
  have hGm : ∀ H j, Measurable (G H j) := fun H j =>
    (aemeasurable_restrict hμ hM hN (Nat.le_add_left 1 j) H).measurable_mk
  have hgood := ae_good hμ hM hN
  let hit : ℝ → Set Ω := fun t => {ω | ∃ p ∈ atoms (η N (k + 1) ω), p.2 < t ∧
    p.1 ∈ typeAtLeast L (α N) (fun i => atoms (η N i ω)) k p.2}
  have hnull : ∀ t : ℝ, NullMeasurableSet (hit t) P := by
    intro t
    have htH : t ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil t]
    have hmeas : MeasurableSet {ω | nrm (G ⌈t⌉₊ k ω)
        {p | p.2 < t ∧ (ω, p) ∈ chainSet L (α N) (G ⌈t⌉₊) k} ≠ 0} :=
      (measurable_nrm_section (hGm ⌈t⌉₊ k)
        (t := {z : Ω × SpaceTime d | z.2.2 < t ∧ z ∈ chainSet L (α N) (G ⌈t⌉₊) k})
        ((measurableSet_lt measurable_snd.snd measurable_const).inter
          (measurableSet_chainSet L (α N) (hGm ⌈t⌉₊) k))) (measurableSet_singleton 0).compl
    refine hmeas.nullMeasurableSet.congr ?_
    filter_upwards [hgood] with ω hω
    have hG : ∀ j, G ⌈t⌉₊ j ω = (η N (j + 1) ω).restrict {q | q.2 ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ)} :=
      fun j => (hω ⌈t⌉₊ j).1.symm
    have hfin : ∀ j, G ⌈t⌉₊ j ω univ ≠ ⊤ := fun j => by rw [hG j]; exact (hω ⌈t⌉₊ j).2.1
    have hdiff : ∀ j, diffuseMass (G ⌈t⌉₊ j ω) = 0 := fun j => by
      rw [hG j]; exact (hω ⌈t⌉₊ j).2.2
    exact hit_iff L (α N) _ (G ⌈t⌉₊) (η N) ω hG hfin hdiff k htH
  have hIio : ∀ t : ℝ,
      NullMeasurableSet ((fun ω => waitingTime α η N (k + 1) ω) ⁻¹' Iio t) P := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have : (fun ω => waitingTime α η N (k + 1) ω) ⁻¹' Iio t = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact ht.trans (firstTime_nonneg _)
      rw [this]
      exact nullMeasurableSet_empty
    · have : (fun ω => waitingTime α η N (k + 1) ω) ⁻¹' Iio t = (⋃ n : ℕ, hit n)ᶜ ∪ hit t := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_iUnion, not_exists]
        rw [waitingTime, firstTime_lt_iff hd hL (hα N) k ht]
        refine or_congr ?_ Iff.rfl
        constructor
        · rintro h n ⟨p, hp, -, hpk⟩
          exact h ⟨p, hp, hpk⟩
        · rintro h ⟨p, hp, hpk⟩
          obtain ⟨n, hn⟩ := exists_nat_gt p.2
          exact h n ⟨p, hp, hn, hpk⟩
      rw [this]
      exact (NullMeasurableSet.iUnion fun n : ℕ => hnull n).compl.union (hnull t)
  have hnm : NullMeasurable (fun ω => waitingTime α η N (k + 1) ω) P :=
    measurable_of_Iio (δ := NullMeasurableSpace Ω P) hIio
  exact hnm.aemeasurable

/- Void probabilities of the mutation processes. -/
private theorem prob_void (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η)
    {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 1 ≤ i) (H : ℕ) {B : Set (SpaceTime d)}
    (hB : MeasurableSet B) (hBH : B ⊆ {q | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) :
    P {ω | η N i ω B = 0} = ENNReal.ofReal (Real.exp
      (-(horizonIntensity d (torusSide d N) (μ N i) ((H + 1 : ℕ) : ℝ) B).toReal)) := by
  have hg := aemeasurable_restrict hμ hM hN hi H
  have hset : {ω | η N i ω B = 0} = (fun ω => (η N i ω).restrict
      {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) ⁻¹'
        ((fun m : Measure (SpaceTime d) => m B) ⁻¹' {0}) := by
    ext ω
    change η N i ω B = 0 ↔ (η N i ω).restrict _ B = 0
    rw [Measure.restrict_apply hB, Set.inter_eq_left.2 hBH]
  rw [hset, ← Measure.map_apply_of_aemeasurable hg
    ((Measure.measurable_coe hB) (measurableSet_singleton 0)), hM.poisson N i hi,
    poissonPointProcess_eq_zero _ hB]

private theorem nullMeasurableSet_void (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 1 ≤ i) (H : ℕ)
    {B : Set (SpaceTime d)} (hB : MeasurableSet B) (hBH : B ⊆ {q | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) :
    NullMeasurableSet {ω | η N i ω B = 0} P := by
  have hg := aemeasurable_restrict hμ hM hN hi H
  have hset : {ω | η N i ω B = 0} = (fun ω => (η N i ω).restrict
      {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)}) ⁻¹'
        ((fun m : Measure (SpaceTime d) => m B) ⁻¹' {0}) := by
    ext ω
    change η N i ω B = 0 ↔ (η N i ω).restrict _ B = 0
    rw [Measure.restrict_apply hB, Set.inter_eq_left.2 hBH]
  rw [hset]
  exact hg.nullMeasurable ((Measure.measurable_coe hB) (measurableSet_singleton 0))

/- On almost every sample, a set before a horizon has positive mass iff it contains an atom. -/
private theorem ae_atom_iff (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, ∀ H j : ℕ, ∀ B : Set (SpaceTime d), B ⊆ {q | q.2 ≤ ((H + 1 : ℕ) : ℝ)} →
      (η N (j + 1) ω B ≠ 0 ↔ ∃ q ∈ B, q ∈ atoms (η N (j + 1) ω)) := by
  filter_upwards [ae_good hμ hM hN] with ω hω
  intro H j B hBH
  have hS : MeasurableSet {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)} :=
    measurableSet_le measurable_snd measurable_const
  constructor
  · intro h
    have h' : (η N (j + 1) ω).restrict {q : SpaceTime d | q.2 ≤ ((H + 1 : ℕ) : ℝ)} B ≠ 0 := by
      rwa [Measure.restrict_apply' hS, Set.inter_eq_left.2 hBH]
    obtain ⟨q, hqB, hq⟩ := exists_atom_of_ne_zero (hω H j).2.1 (hω H j).2.2 h'
    refine ⟨q, hqB, fun h0 => hq ?_⟩
    exact measure_mono_null (fun x hx => hx) (le_antisymm
      ((Measure.restrict_apply_le _ _).trans h0.le) (by simp))
  · rintro ⟨q, hqB, hq⟩
    exact ((pos_iff_ne_zero.2 hq).trans_le (measure_mono (Set.singleton_subset_iff.2 hqB))).ne'

private theorem torusSide_pow {N : ℕ} (hd : 1 ≤ d) : torusSide d N ^ d = N :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by omega)

/- The horizon intensity of `cube × (-∞, s)`. -/
private theorem horizonIntensity_cube_Iio_toReal (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N) {c s H : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) (hsH : s ≤ H) :
    (horizonIntensity d (torusSide d N) c H (cube d (torusSide d N) ×ˢ Iio s)).toReal =
      N * c * s := by
  have hL := torusSide_pos (d := d) hN
  rw [cube, horizonIntensity_prod _ c H (fun _ => measurableSet_Ico) measurableSet_Iio]
  have h1 : Iio s ∩ Icc 0 H = Ico 0 s := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [h1, Set.inter_self, Real.volume_Ico, Real.volume_Ico, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal hs.le,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hc, torusSide_pow hd]
  ring

private theorem tendsto_ofReal_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(c * ((n : ℝ) + 1))))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc

/- The first waiting time has the exponential law of rate `N μ_1`. -/
private theorem prob_waitingTime_one_lt (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) :
    P {ω | waitingTime α η N 1 ω < t} =
      ENNReal.ofReal (1 - Real.exp (-((N : ℝ) * μ N 1 * t))) := by
  have hL := torusSide_pos (d := d) hN
  set L := torusSide d N with hLdef
  let hit : ℝ → Set Ω := fun s => {ω | ∃ p ∈ atoms (η N 1 ω), p.2 < s ∧ p.1 ∈ cube d L}
  have hsH : ∀ s : ℝ, s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := fun s => by
    push_cast; linarith [Nat.le_ceil s]
  have hBH : ∀ s : ℝ, cube d L ×ˢ Iio s ⊆ {q : SpaceTime d | q.2 ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ)} :=
    fun s q hq => (le_of_lt hq.2).trans (hsH s)
  have hBm : ∀ s : ℝ, MeasurableSet (cube d L ×ˢ Iio s) :=
    fun s => (measurableSet_cube L).prod measurableSet_Iio
  have hvoid : ∀ s : ℝ, (hit s)ᶜ =ᵐ[P] {ω | η N 1 ω (cube d L ×ˢ Iio s) = 0} := by
    intro s
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_atom_iff hμ hM hN] with ω hω
    have h := hω ⌈s⌉₊ 0 _ (hBH s)
    simp only [zero_add] at h
    have key : ω ∈ hit s ↔ η N 1 ω (cube d L ×ˢ Iio s) ≠ 0 := by
      rw [h]
      constructor
      · rintro ⟨p, hp, hps, hpc⟩
        exact ⟨p, ⟨hpc, hps⟩, hp⟩
      · rintro ⟨p, ⟨hpc, hps⟩, hp⟩
        exact ⟨p, hp, hps, hpc⟩
    rw [Set.mem_compl_iff, key, not_not]
  have hpv : ∀ s : ℝ, 0 < s → P {ω | η N 1 ω (cube d L ×ˢ Iio s) = 0} =
      ENNReal.ofReal (Real.exp (-((N : ℝ) * μ N 1 * s))) := fun s hs => by
    rw [prob_void hμ hM hN le_rfl ⌈s⌉₊ (hBm s) (hBH s),
      horizonIntensity_cube_Iio_toReal hd hN (hμ N 1 le_rfl).le hs (hsH s)]
  have hc : 0 < (N : ℝ) * μ N 1 := mul_pos (by exact_mod_cast hN) (hμ N 1 le_rfl)
  have hnull : P (⋃ n : ℕ, hit n)ᶜ = 0 := by
    have hle : ∀ n : ℕ, P (⋃ n : ℕ, hit n)ᶜ ≤
        ENNReal.ofReal (Real.exp (-((N : ℝ) * μ N 1 * ((n : ℝ) + 1)))) := by
      intro n
      calc P (⋃ n : ℕ, hit n)ᶜ ≤ P (hit ((n + 1 : ℕ) : ℝ))ᶜ :=
            measure_mono (compl_subset_compl.2 (subset_iUnion (fun n : ℕ => hit n) (n + 1)))
        _ = P {ω | η N 1 ω (cube d L ×ˢ Iio ((n + 1 : ℕ) : ℝ)) = 0} := measure_congr (hvoid _)
        _ = _ := by rw [hpv _ (by positivity)]; push_cast; rfl
    exact le_antisymm (ge_of_tendsto' (tendsto_ofReal_exp_neg hc) hle) (by positivity)
  have hset : {ω | waitingTime α η N 1 ω < t} = (⋃ n : ℕ, hit n)ᶜ ∪ hit t := by
    ext ω
    simp only [mem_union, mem_compl_iff, mem_iUnion, not_exists]
    change firstTime L (α N) _ (0 + 1) < t ↔ _
    rw [firstTime_lt_iff hd hL (hα N) 0 ht]
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro h n ⟨p, hp, -, hpk⟩
      exact h ⟨p, hp, hpk⟩
    · rintro h ⟨p, hp, hpk⟩
      obtain ⟨n, hn⟩ := exists_nat_gt p.2
      exact h n ⟨p, hp, hn, hpk⟩
  have hnm : NullMeasurableSet (hit t)ᶜ P :=
    (nullMeasurableSet_void hμ hM hN le_rfl ⌈t⌉₊ (hBm t) (hBH t)).congr (hvoid t).symm
  have hhit : P (hit t) = ENNReal.ofReal (1 - Real.exp (-((N : ℝ) * μ N 1 * t))) := by
    have := prob_compl_eq_one_sub₀ hnm
    rw [compl_compl, measure_congr (hvoid t), hpv t ht] at this
    rw [this, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  rw [hset, ← hhit]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, zero_add]))
    (measure_mono subset_union_right)

private theorem expMeasure_Iio (x : ℝ) :
    expMeasure 1 (Iio x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(1 * x)) else 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hx : expMeasure 1 {x} = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  rw [← Iic_sdiff_right, measure_sdiff_null hx, ← ofReal_cdf, cdf_expMeasure_eq one_pos]

/- The law of `N μ_1 σ_1` is `Exp(1)`. -/
private theorem map_waitingTime_one (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η) {N : ℕ}
    (hN : 1 ≤ N) :
    P.map (fun ω => (N : ℝ) * μ N 1 * waitingTime α η N 1 ω) = expMeasure 1 := by
  have hc : 0 < (N : ℝ) * μ N 1 := mul_pos (by exact_mod_cast hN) (hμ N 1 le_rfl)
  have hX : AEMeasurable (fun ω => (N : ℝ) * μ N 1 * waitingTime α η N 1 ω) P :=
    (aemeasurable_waitingTime hd hα hμ hM hN 0).const_mul _
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ext_of_generate_finite (range Iio)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ (by simp)
  rintro _ ⟨x, rfl⟩
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio, expMeasure_Iio]
  rcases le_or_gt x 0 with hx | hx
  · have : (fun ω => (N : ℝ) * μ N 1 * waitingTime α η N 1 ω) ⁻¹' Iio x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hx.trans (mul_nonneg hc.le (firstTime_nonneg _))
    rw [this, measure_empty]
    split_ifs with h
    · rw [le_antisymm hx h]
      simp
    · simp
  · have : (fun ω => (N : ℝ) * μ N 1 * waitingTime α η N 1 ω) ⁻¹' Iio x =
        {ω | waitingTime α η N 1 ω < x / ((N : ℝ) * μ N 1)} := by
      ext ω
      change (N : ℝ) * μ N 1 * waitingTime α η N 1 ω < x ↔ waitingTime α η N 1 ω < x / _
      rw [lt_div_iff₀ hc, mul_comm]
    rw [this, prob_waitingTime_one_lt hd hα hμ hM hN (div_pos hx hc), ite_eq_left hx.le,
      mul_div_cancel₀ _ hc.ne', one_mul]

/- The horizon intensity of a grid cell. -/
private theorem horizonIntensity_box_toReal {N : ℕ} (hN : 1 ≤ N) {c H u h : ℝ}
    (hc : 0 ≤ c) {M : ℕ} (hM1 : 1 ≤ M) (m : Fin d → Fin M) (hu : 0 ≤ u) (hh : 0 < h)
    (huH : u + h ≤ H) :
    (horizonIntensity d (torusSide d N) c H ((Set.univ.pi fun l =>
      Ico ((m l : ℝ) * (torusSide d N / M)) (((m l : ℝ) + 1) * (torusSide d N / M))) ×ˢ
        Ico u (u + h))).toReal = c * (torusSide d N / M) ^ d * h := by
  have hL := torusSide_pos (d := d) hN
  have hρ : 0 < torusSide d N / M := div_pos hL (by exact_mod_cast hM1)
  rw [horizonIntensity_prod _ c H (fun _ => measurableSet_Ico) measurableSet_Ico]
  have hbox : ∀ l, Ico ((m l : ℝ) * (torusSide d N / M)) (((m l : ℝ) + 1) * (torusSide d N / M)) ∩
      Ico 0 (torusSide d N) =
        Ico ((m l : ℝ) * (torusSide d N / M)) (((m l : ℝ) + 1) * (torusSide d N / M)) := by
    intro l
    refine Set.inter_eq_left.2 (Ico_subset_Ico (by positivity) ?_)
    have hml : (m l : ℝ) + 1 ≤ M := by exact_mod_cast (m l).isLt
    calc ((m l : ℝ) + 1) * (torusSide d N / M) ≤ M * (torusSide d N / M) :=
          mul_le_mul_of_nonneg_right hml hρ.le
      _ = torusSide d N := by field_simp
  have htime : Ico u (u + h) ∩ Icc 0 H = Ico u (u + h) :=
    Set.inter_eq_left.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc hu huH))
  simp only [hbox, htime, Real.volume_Ico]
  have hv : ∀ l : Fin d, ENNReal.ofReal (((m l : ℝ) + 1) * (torusSide d N / M) -
      (m l : ℝ) * (torusSide d N / M)) = ENNReal.ofReal (torusSide d N / M) := fun l => by
    ring_nf
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel_left]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
    ENNReal.toReal_ofReal hh.le, ENNReal.coe_toReal, Real.coe_toNNReal _ hc]
  ring

private theorem one_sub_ofReal_exp_le (x : ℝ) :
    1 - ENNReal.ofReal (Real.exp (-x)) ≤ ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x)])

/- Almost surely the first process has no events at negative times. -/
private theorem ae_no_negative (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, η N 1 ω {q : SpaceTime d | q.2 < 0} = 0 := by
  have hB : MeasurableSet {q : SpaceTime d | q.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  have hBH : {q : SpaceTime d | q.2 < 0} ⊆ {q | q.2 ≤ ((0 + 1 : ℕ) : ℝ)} := fun q hq => by
    have hq' : q.2 < 0 := hq
    change q.2 ≤ ((0 + 1 : ℕ) : ℝ)
    push_cast
    linarith
  have hI : horizonIntensity d (torusSide d N) (μ N 1) ((0 + 1 : ℕ) : ℝ)
      {q : SpaceTime d | q.2 < 0} = 0 := by
    have h1 : {q : SpaceTime d | q.2 < 0} = (Set.univ.pi fun _ => univ) ×ˢ Iio 0 := by
      ext q
      simp
    have h2 : Iio (0 : ℝ) ∩ Icc 0 ((0 + 1 : ℕ) : ℝ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by
        have hx1 : x < 0 := hx.1
        have hx2 : 0 ≤ x := hx.2.1
        linarith
    rw [h1, horizonIntensity_prod _ _ _ (fun _ => MeasurableSet.univ) measurableSet_Iio, h2]
    simp
  have h1 := prob_void hμ hM hN le_rfl 0 hB hBH
  rw [hI, ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
  rw [ae_iff]
  have := prob_compl_eq_one_sub₀ (nullMeasurableSet_void hμ hM hN le_rfl 0 hB hBH)
  rw [h1, tsub_self] at this
  exact this

/- The grid estimate: outside small events, `σ_1 ≤ σ_k < σ_1 + 2 k h`. -/
private theorem prob_bad_le (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η) {N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h) {M : ℕ} (hM1 : 1 ≤ M)
    (hρ : (d : ℝ) * (torusSide d N / M) ≤ α N * h) (n : ℕ) :
    P {ω | ¬ (waitingTime α η N 1 ω ≤ waitingTime α η N k ω ∧
        waitingTime α η N k ω < waitingTime α η N 1 ω + 2 * k * h)} ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ) * μ N 1 * (((n + 1 : ℕ) : ℝ) * h)))) +
      ENNReal.ofReal ((M : ℝ) ^ d * ((n + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k,
        μ N 1 * (torusSide d N / M) ^ d * h *
          Real.exp (-(μ N (j + 1) * (torusSide d N / M) ^ d * h))) := by
  classical
  have hL := torusSide_pos (d := d) hN
  set L := torusSide d N with hLdef
  set ρ := L / M with hρdef
  have hρpos : 0 < ρ := div_pos hL (by exact_mod_cast hM1)
  have hMρ : (M : ℝ) * ρ = L := by rw [hρdef]; field_simp
  have ha := hα N
  have hμ1 := hμ N 1 le_rfl
  let box : (Fin d → Fin M) → Set (Fin d → ℝ) := fun m =>
    Set.univ.pi fun l => Ico ((m l : ℝ) * ρ) (((m l : ℝ) + 1) * ρ)
  let R : (Fin d → Fin M) → ℕ → ℕ → Set (SpaceTime d) := fun m i j =>
    box m ×ˢ Ico ((i : ℝ) * h + 2 * (j : ℝ) * h) ((i : ℝ) * h + 2 * (j : ℝ) * h + h)
  set Hh : ℕ := ⌈((n : ℝ) + 2 * k + 2) * h⌉₊ with hHh
  have hceil := Nat.le_ceil (((n : ℝ) + 2 * k + 2) * h)
  have hRH : ∀ m i j, i < n + 2 → j < k →
      R m i j ⊆ {q : SpaceTime d | q.2 ≤ ((Hh + 1 : ℕ) : ℝ)} := by
    intro m i j hi hj q hq
    have h1 := hq.2.2
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : i ≤ n + 1)
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have e1 := mul_le_mul_of_nonneg_right hi' hh.le
    have e2 := mul_le_mul_of_nonneg_right hj' hh.le
    change q.2 ≤ ((Hh + 1 : ℕ) : ℝ)
    push_cast
    nlinarith
  have hRm : ∀ m i j, MeasurableSet (R m i j) := fun m i j =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod measurableSet_Ico
  have hbox_cube : ∀ m, box m ⊆ cube d L := by
    intro m x hx l _
    have hxl := hx l (mem_univ l)
    have hml : (m l : ℝ) + 1 ≤ M := by exact_mod_cast (m l).isLt
    refine ⟨le_trans (by positivity) hxl.1, hxl.2.trans_le ?_⟩
    calc ((m l : ℝ) + 1) * ρ ≤ M * ρ := mul_le_mul_of_nonneg_right hml hρpos.le
      _ = L := hMρ
  have hbox_dist : ∀ m, ∀ x ∈ box m, ∀ y ∈ box m, torusDist L x y ≤ α N * h := by
    intro m x hx y hy
    refine (torusDist_le_of_abs_le hd hρpos.le fun l => ?_).trans hρ
    have hxl := hx l (mem_univ l)
    have hyl := hy l (mem_univ l)
    rw [abs_le]
    constructor <;> linarith [hxl.1, hxl.2, hyl.1, hyl.2]
  let Bad : Set Ω := ⋃ m : Fin d → Fin M, ⋃ i ∈ Finset.range (n + 2), ⋃ j ∈ Finset.Ico 1 k,
    ({ω | η N 1 ω (R m i 0) ≠ 0} ∩ {ω | η N (j + 1) ω (R m i j) = 0})
  set T : ℝ := ((n + 1 : ℕ) : ℝ) * h with hT
  have hTpos : 0 < T := by positivity
  have hTH : T ≤ ((Hh + 1 : ℕ) : ℝ) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have e1 := mul_le_mul_of_nonneg_right hk' hh.le
    rw [hT]
    push_cast
    nlinarith
  let A0 : Set Ω := {ω | η N 1 ω (cube d L ×ˢ Iio T) = 0}
  have hBH0 : cube d L ×ˢ Iio T ⊆ {q : SpaceTime d | q.2 ≤ ((Hh + 1 : ℕ) : ℝ)} :=
    fun q hq => (le_of_lt hq.2).trans hTH
  have hae := (ae_atom_iff hμ hM hN).and (ae_no_negative hμ hM hN)
  have hZ := ae_iff.1 hae
  have hsub : {ω | ¬ (waitingTime α η N 1 ω ≤ waitingTime α η N k ω ∧
      waitingTime α η N k ω < waitingTime α η N 1 ω + 2 * k * h)} ⊆
      A0 ∪ Bad ∪ {ω | ¬ ((∀ H j : ℕ, ∀ B : Set (SpaceTime d),
        B ⊆ {q | q.2 ≤ ((H + 1 : ℕ) : ℝ)} →
          (η N (j + 1) ω B ≠ 0 ↔ ∃ q ∈ B, q ∈ atoms (η N (j + 1) ω))) ∧
        η N 1 ω {q : SpaceTime d | q.2 < 0} = 0)} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hA0, hBad⟩, hZω⟩ := hcon
    obtain ⟨hgood, hnegω⟩ := not_not.1 hZω
    set pts : ℕ → Set (SpaceTime d) := fun i => atoms (η N i ω) with hpts
    have hA0' : η N (0 + 1) ω (cube d L ×ˢ Iio T) ≠ 0 := hA0
    obtain ⟨p0, hp0B, hp0⟩ := (hgood Hh 0 _ hBH0).1 hA0'
    have hσ1nn : 0 ≤ waitingTime α η N 1 ω := firstTime_nonneg _
    have hσ1T : waitingTime α η N 1 ω < T :=
      (firstTime_lt_iff hd hL ha 0 hTpos (pts := pts)).2 (Or.inr ⟨p0, hp0, hp0B.2, hp0B.1⟩)
    obtain ⟨p, hp, hps, hpc⟩ : ∃ p ∈ pts 1, p.2 < waitingTime α η N 1 ω + h ∧ p.1 ∈ cube d L := by
      rcases (firstTime_lt_iff hd hL ha 0 (t := waitingTime α η N 1 ω + h) (by linarith)
          (pts := pts)).1 (by change waitingTime α η N 1 ω < _; linarith) with h0 | h0
      · exact absurd ⟨p0, hp0, hp0B.1⟩ h0
      · exact h0
    have hp2 : 0 ≤ p.2 := by
      by_contra hneg'
      exact hp (measure_mono_null (Set.singleton_subset_iff.2 (not_le.1 hneg')) hnegω)
    set i : ℕ := ⌊p.2 / h⌋₊ with hi_def
    have hi : i < n + 2 := by
      have hT' : T = ((n : ℝ) + 1) * h := by rw [hT]; push_cast; ring
      rw [hi_def, Nat.floor_lt (div_nonneg hp2 hh.le), div_lt_iff₀ hh]
      push_cast
      linarith
    have hi1 : (i : ℝ) * h ≤ p.2 := by
      have := Nat.floor_le (div_nonneg hp2 hh.le)
      rwa [le_div_iff₀ hh] at this
    have hi2 : p.2 < (i : ℝ) * h + h := by
      have := Nat.lt_floor_add_one (p.2 / h)
      rw [div_lt_iff₀ hh] at this
      linarith
    let m : Fin d → Fin M := fun l => ⟨⌊p.1 l / ρ⌋₊, by
      have hpl := hpc l (mem_univ l)
      rw [Nat.floor_lt (div_nonneg hpl.1 hρpos.le), div_lt_iff₀ hρpos, hMρ]
      exact hpl.2⟩
    have hpm : p.1 ∈ box m := by
      intro l _
      have hpl := hpc l (mem_univ l)
      have h1 := Nat.floor_le (div_nonneg hpl.1 hρpos.le)
      have h2 := Nat.lt_floor_add_one (p.1 l / ρ)
      rw [le_div_iff₀ hρpos] at h1
      rw [div_lt_iff₀ hρpos] at h2
      exact ⟨h1, h2⟩
    have hpR0 : p ∈ R m i 0 := ⟨hpm, by push_cast; linarith, by push_cast; linarith⟩
    have hc0 : η N 1 ω (R m i 0) ≠ 0 :=
      ((pos_iff_ne_zero.2 hp).trans_le (measure_mono (Set.singleton_subset_iff.2 hpR0))).ne'
    have hRj : ∀ j, j < k → ∃ q ∈ pts (j + 1), q ∈ R m i j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ⟨p, hp, hpR0⟩
      · have hne : η N (j + 1) ω (R m i j) ≠ 0 := by
          intro h0
          exact hBad (mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi,
            mem_iUnion₂.2 ⟨j, Finset.mem_Ico.2 ⟨hj0, hj⟩, hc0, h0⟩⟩⟩)
        obtain ⟨q, hqR, hq⟩ := (hgood Hh j _ (hRH m i j hi hj)).1 hne
        exact ⟨q, hq, hqR⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, hq, hqR, hqt⟩ := chain_exists (τ := (i : ℝ) * h) hh.le (hbox_cube m)
      (hbox_dist m) ha.le hRj k' (by omega)
    have hlt : waitingTime α η N (k' + 1) ω <
        waitingTime α η N 1 ω + 2 * ((k' + 1 : ℕ) : ℝ) * h := by
      have h1 := hqR.2.2
      exact (firstTime_lt_iff hd hL ha k'
        (t := waitingTime α η N 1 ω + 2 * ((k' + 1 : ℕ) : ℝ) * h)
        (add_pos_of_nonneg_of_pos hσ1nn (by positivity)) (pts := pts)).2
        (Or.inr ⟨q, hq, by push_cast; linarith, hqt⟩)
    have hne : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L (α N) pts (k' + 1) t)}.Nonempty :=
      ⟨max q.2 0 + 1, by positivity,
        volume_typeAtLeast_succ_pos hd hL ha hq hqt (by linarith [le_max_left q.2 0])⟩
    exact hω ⟨firstTime_le_of_nonempty (by omega) hne, hlt⟩
  have hcell : ∀ m i j, i < n + 2 → j < k →
      (horizonIntensity d L (μ N (j + 1)) ((Hh + 1 : ℕ) : ℝ) (R m i j)).toReal =
        μ N (j + 1) * ρ ^ d * h := by
    intro m i j hi hj
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : i ≤ n + 1)
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have e1 := mul_le_mul_of_nonneg_right hi' hh.le
    have e2 := mul_le_mul_of_nonneg_right hj' hh.le
    exact horizonIntensity_box_toReal hN (hμ N (j + 1) (by omega)).le hM1 m (by positivity)
      hh (by push_cast; nlinarith)
  have hterm : ∀ m, ∀ i ∈ Finset.range (n + 2), ∀ j ∈ Finset.Ico 1 k,
      P ({ω | η N 1 ω (R m i 0) ≠ 0} ∩ {ω | η N (j + 1) ω (R m i j) = 0}) ≤
        ENNReal.ofReal (μ N 1 * ρ ^ d * h * Real.exp (-(μ N (j + 1) * ρ ^ d * h))) := by
    intro m i hi j hj
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_Ico.1 hj
    have hind : IndepFun (η N 1) (η N (j + 1)) P :=
      (hM.indep N).indepFun (show (0 : ℕ) ≠ j by omega)
    have hs : MeasurableSet {m' : Measure (SpaceTime d) | m' (R m i 0) ≠ 0} :=
      (Measure.measurable_coe (hRm m i 0)) (measurableSet_singleton 0).compl
    have ht : MeasurableSet {m' : Measure (SpaceTime d) | m' (R m i j) = 0} :=
      (Measure.measurable_coe (hRm m i j)) (measurableSet_singleton 0)
    have h1 : P {ω | η N 1 ω (R m i 0) ≠ 0} ≤ ENNReal.ofReal (μ N 1 * ρ ^ d * h) := by
      have hnm := nullMeasurableSet_void hμ hM hN le_rfl Hh (hRm m i 0)
        (hRH m i 0 hi' (by omega))
      have := prob_compl_eq_one_sub₀ hnm
      rw [show {ω | η N 1 ω (R m i 0) ≠ 0} = {ω | η N 1 ω (R m i 0) = 0}ᶜ from rfl, this,
        prob_void hμ hM hN le_rfl Hh (hRm m i 0) (hRH m i 0 hi' (by omega)),
        hcell m i 0 hi' (by omega)]
      exact one_sub_ofReal_exp_le _
    have h2 : P {ω | η N (j + 1) ω (R m i j) = 0} =
        ENNReal.ofReal (Real.exp (-(μ N (j + 1) * ρ ^ d * h))) := by
      rw [prob_void hμ hM hN (by omega) Hh (hRm m i j) (hRH m i j hi' hj'.2),
        hcell m i j hi' hj'.2]
    calc P ({ω | η N 1 ω (R m i 0) ≠ 0} ∩ {ω | η N (j + 1) ω (R m i j) = 0})
        = P {ω | η N 1 ω (R m i 0) ≠ 0} * P {ω | η N (j + 1) ω (R m i j) = 0} :=
          hind.measure_inter_preimage_eq_mul _ _ hs ht
      _ ≤ ENNReal.ofReal (μ N 1 * ρ ^ d * h) *
          ENNReal.ofReal (Real.exp (-(μ N (j + 1) * ρ ^ d * h))) := by
          rw [h2]
          exact mul_le_mul_left h1 _
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hPBad : P Bad ≤ ENNReal.ofReal ((M : ℝ) ^ d * ((n + 2 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Ico 1 k, μ N 1 * ρ ^ d * h * Real.exp (-(μ N (j + 1) * ρ ^ d * h))) := by
    calc P Bad ≤ ∑ m : Fin d → Fin M, ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.Ico 1 k,
        ENNReal.ofReal (μ N 1 * ρ ^ d * h * Real.exp (-(μ N (j + 1) * ρ ^ d * h))) := by
          refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          exact (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j hj => hterm m i hi j hj)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            mul_assoc]
          push_cast
          ring
  have hPA0 : P A0 = ENNReal.ofReal (Real.exp (-((N : ℝ) * μ N 1 * T))) := by
    rw [prob_void hμ hM hN le_rfl Hh ((measurableSet_cube L).prod measurableSet_Iio) hBH0,
      horizonIntensity_cube_Iio_toReal hd hN hμ1.le hTpos hTH]
  calc _ ≤ P (A0 ∪ Bad ∪ _) := measure_mono hsub
    _ ≤ P A0 + P Bad + _ :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = P A0 + P Bad := by rw [hZ, add_zero]
    _ ≤ _ := add_le_add (le_of_eq hPA0) hPBad

/- Choice of the spatial grid: `M = ⌈D L / (a h)⌉` cells per side. -/
private theorem grid_params {L a h D : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (hD : 0 < D) :
    1 ≤ ⌈D * L / (a * h)⌉₊ ∧ D * (L / ⌈D * L / (a * h)⌉₊) ≤ a * h ∧
      (a * h ≤ D * L → a * h / (2 * D) ≤ L / ⌈D * L / (a * h)⌉₊) := by
  have hx : 0 < D * L / (a * h) := by positivity
  have hM1 : 1 ≤ ⌈D * L / (a * h)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
  have hMpos : (0 : ℝ) < ⌈D * L / (a * h)⌉₊ := by exact_mod_cast hM1
  have hxM := Nat.le_ceil (D * L / (a * h))
  have hMx := Nat.ceil_lt_add_one hx.le
  have hah : 0 < a * h := by positivity
  have hxe : a * h * (D * L / (a * h)) = D * L := by field_simp
  refine ⟨hM1, ?_, fun hsmall => ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hMpos]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hMpos]
    have h1 : 1 ≤ D * L / (a * h) := by rw [le_div_iff₀ hah]; linarith
    nlinarith

/- The higher rates are much larger than the sweep threshold. -/
private theorem tendsto_rate {α : ℕ → ℝ} (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) :
    ∀ j, 1 ≤ j → Tendsto (fun N => μ N (j + 1) / sweepThreshold d α μ N) atTop atTop := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hsweep
  | succ j hj ih =>
    obtain ⟨C, hC⟩ := hinc (j + 1) (by omega)
    have hC' : ∀ᶠ N in atTop, μ N (j + 1) / μ N (j + 1 + 1) ≤ C := Filter.eventually_map.1 hC
    have hCpos : 0 < C := by
      obtain ⟨N, hN⟩ := hC'.exists
      exact lt_of_lt_of_le (div_pos (hμ N (j + 1) (by omega)) (hμ N (j + 1 + 1) (by omega))) hN
    refine tendsto_atTop_mono' atTop ?_ (ih.const_mul_atTop (inv_pos.2 hCpos))
    filter_upwards [hC', eventually_ge_atTop 1] with N hN hN1
    have hsw : 0 < sweepThreshold d α μ N := by
      unfold sweepThreshold
      have := hμ N 1 le_rfl
      have : (0 : ℝ) < N := by exact_mod_cast hN1
      have := hα N
      positivity
    have h2 := hμ N (j + 1 + 1) (by omega)
    rw [div_le_iff₀ h2] at hN
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hsw]
    calc C⁻¹ * μ N (j + 1) ≤ C⁻¹ * (C * μ N (j + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hN (inv_nonneg.2 hCpos.le)
      _ = μ N (j + 1 + 1) := by field_simp

/- The first rate is much larger than the filling threshold, in the form `α / (N μ_1 L) → 0`. -/
private theorem tendsto_fill (hd : 1 ≤ d) {α : ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) :
    Tendsto (fun N => α N / ((N : ℝ) * μ N 1 * torusSide d N)) atTop (𝓝 0) := by
  refine hfill.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (N : ℝ) ^ (((d : ℝ) + 1) / d) = N * torusSide d N := by
    rw [show ((d : ℝ) + 1) / d = 1 + (d : ℝ)⁻¹ by field_simp, Real.rpow_add hNpos,
      Real.rpow_one, torusSide]
  simp only [Pi.inv_apply, fillingThreshold, hpow]
  have := hμ N 1 le_rfl
  rw [inv_div, div_div]
  ring

private theorem rate_identity {c a e D m : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (hD : D ≠ 0) (d : ℕ) :
    e ^ (d + 1) / (2 * D) ^ d * (m / (c ^ (d + 1) / a ^ d)) =
      m * (a * (e / c) / (2 * D)) ^ d * (e / c) := by
  simp only [div_pow, mul_pow]
  field_simp
  ring

/- `N μ_1 (σ_k - σ_1)` tends to `0` in probability. -/
private theorem tendsto_prob_diff (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => P {ω | ε ≤ |(N : ℝ) * μ N 1 * waitingTime α η N k ω -
      (N : ℝ) * μ N 1 * waitingTime α η N 1 ω|}) atTop (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set e : ℝ := ε / (2 * k) with he_def
  have he : 0 < e := by positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set c₁ : ℕ → ℝ := fun N => (N : ℝ) * μ N 1 with hc₁
  set hN' : ℕ → ℝ := fun N => e / c₁ N with hhN'
  set Mg : ℕ → ℕ := fun N => ⌈(d : ℝ) * torusSide d N / (α N * hN' N)⌉₊ with hMg
  set ρ : ℕ → ℝ := fun N => torusSide d N / Mg N with hρ
  have hc1 : ∀ N, 1 ≤ N → 0 < c₁ N := fun N hN =>
    mul_pos (by exact_mod_cast hN) (hμ N 1 le_rfl)
  have hhpos : ∀ N, 1 ≤ N → 0 < hN' N := fun N hN => div_pos he (hc1 N hN)
  have hgrid : ∀ N, 1 ≤ N → 1 ≤ Mg N ∧ (d : ℝ) * ρ N ≤ α N * hN' N ∧
      (α N * hN' N ≤ d * torusSide d N → α N * hN' N / (2 * d) ≤ ρ N) := fun N hN =>
    grid_params (torusSide_pos hN) (hα N) (hhpos N hN) hdpos
  have hev_small : ∀ᶠ N in atTop, α N * hN' N ≤ d * torusSide d N := by
    have h1 := (tendsto_fill hd hμ hfill).eventually (gt_mem_nhds (div_pos hdpos he))
    filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
    have hL := torusSide_pos (d := d) hN1
    have hc := hc1 N hN1
    have heq : α N * hN' N = e * (α N / ((N : ℝ) * μ N 1 * torusSide d N)) * torusSide d N := by
      simp only [hhN', hc₁]
      field_simp
    rw [heq]
    calc e * (α N / ((N : ℝ) * μ N 1 * torusSide d N)) * torusSide d N
        ≤ e * (d / e) * torusSide d N := by gcongr
      _ = d * torusSide d N := by field_simp
  have hterm : ∀ j ∈ Finset.Ico 1 k,
      Tendsto (fun N => Real.exp (-(μ N (j + 1) * ρ N ^ d * hN' N))) atTop (𝓝 0) := by
    intro j hj
    have hj1 := (Finset.mem_Ico.1 hj).1
    have hC : 0 < e ^ (d + 1) / (2 * d) ^ d := by positivity
    have hx : Tendsto (fun N => μ N (j + 1) * ρ N ^ d * hN' N) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_rate hα hμ hinc hsweep j hj1).const_mul_atTop hC)
      filter_upwards [eventually_ge_atTop 1, hev_small] with N hN1 hsmall
      have hρlow := (hgrid N hN1).2.2 hsmall
      have hc := hc1 N hN1
      have ha := hα N
      have hμj := hμ N (j + 1) (by omega)
      have hh := hhpos N hN1
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hμ1ne := (hμ N 1 le_rfl).ne'
      have hdne := hdpos.ne'
      have hane := ha.ne'
      have heq : e ^ (d + 1) / (2 * d) ^ d * (μ N (j + 1) / sweepThreshold d α μ N) =
          μ N (j + 1) * (α N * hN' N / (2 * d)) ^ d * hN' N :=
        rate_identity (mul_ne_zero hNne hμ1ne) hane hdne d
      rw [heq]
      gcongr
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr0, hrpos, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  have hδ' : ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) ≤ δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact hrδ.le
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_ofReal_exp_neg he) _
    (ENNReal.ofReal_pos.2 (half_pos hr))).exists
  have hsum : Tendsto (fun N => ((n + 2 : ℕ) : ℝ) * e *
      ∑ j ∈ Finset.Ico 1 k, Real.exp (-(μ N (j + 1) * ρ N ^ d * hN' N))) atTop (𝓝 0) := by
    have := (tendsto_finsetSum _ hterm).const_mul (((n + 2 : ℕ) : ℝ) * e)
    simpa using this
  have hsum' := hsum.eventually (gt_mem_nhds (half_pos hr))
  filter_upwards [eventually_ge_atTop 1, hsum'] with N hN1 hsumN
  obtain ⟨hM1, hρN, -⟩ := hgrid N hN1
  have hc := hc1 N hN1
  have hh := hhpos N hN1
  have hL := torusSide_pos (d := d) hN1
  have hsub : {ω | ε ≤ |(N : ℝ) * μ N 1 * waitingTime α η N k ω -
      (N : ℝ) * μ N 1 * waitingTime α η N 1 ω|} ⊆
      {ω | ¬ (waitingTime α η N 1 ω ≤ waitingTime α η N k ω ∧
        waitingTime α η N k ω < waitingTime α η N 1 ω + 2 * k * hN' N)} := by
    intro ω hω hcon
    obtain ⟨h1, h2⟩ := hcon
    have hω' : ε ≤ |(N : ℝ) * μ N 1 * waitingTime α η N k ω -
        (N : ℝ) * μ N 1 * waitingTime α η N 1 ω| := hω
    have h3 : (N : ℝ) * μ N 1 * waitingTime α η N k ω -
        (N : ℝ) * μ N 1 * waitingTime α η N 1 ω =
          c₁ N * (waitingTime α η N k ω - waitingTime α η N 1 ω) := by
      simp only [hc₁]
      ring
    rw [h3, abs_of_nonneg (mul_nonneg hc.le (by linarith))] at hω'
    have h4 : c₁ N * (waitingTime α η N k ω - waitingTime α η N 1 ω) <
        c₁ N * (2 * k * hN' N) := mul_lt_mul_of_pos_left (by linarith) hc
    have h5 : c₁ N * (2 * k * hN' N) = ε := by
      simp only [hhN', he_def]
      field_simp
    linarith
  have hfirst : (N : ℝ) * μ N 1 * (((n + 1 : ℕ) : ℝ) * hN' N) = e * ((n : ℝ) + 1) := by
    have : c₁ N * hN' N = e := by simp only [hhN']; field_simp
    simp only [hc₁] at this
    push_cast
    linear_combination ((n : ℝ) + 1) * this
  have hMρ : (Mg N : ℝ) * ρ N = torusSide d N := by
    have : (0 : ℝ) < Mg N := by exact_mod_cast hM1
    simp only [hρ]
    field_simp
  have hsecond : (Mg N : ℝ) ^ d * ((n + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 1 k,
      μ N 1 * ρ N ^ d * hN' N * Real.exp (-(μ N (j + 1) * ρ N ^ d * hN' N)) =
        ((n + 2 : ℕ) : ℝ) * e *
          ∑ j ∈ Finset.Ico 1 k, Real.exp (-(μ N (j + 1) * ρ N ^ d * hN' N)) := by
    rw [← Finset.mul_sum]
    have : μ N 1 * ρ N ^ d * hN' N * (Mg N : ℝ) ^ d = e := by
      calc μ N 1 * ρ N ^ d * hN' N * (Mg N : ℝ) ^ d = μ N 1 * hN' N * ((Mg N : ℝ) * ρ N) ^ d := by
            ring
        _ = μ N 1 * hN' N * N := by rw [hMρ, torusSide_pow hd]
        _ = e := by
          have hNne : (N : ℝ) ≠ 0 := by positivity
          have hμ1ne := (hμ N 1 le_rfl).ne'
          simp only [hhN', hc₁]
          field_simp
    linear_combination (((n + 2 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Ico 1 k, Real.exp (-(μ N (j + 1) * ρ N ^ d * hN' N))) * this
  calc P _ ≤ P _ := measure_mono hsub
    _ ≤ _ := prob_bad_le hd hα hμ hM hN1 hk hh hM1 hρN n
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
      refine add_le_add ?_ ?_
      · rw [hfirst]
        exact hn
      · rw [hsecond]
        exact ENNReal.ofReal_le_ofReal hsumN.le
    _ ≤ δ := hδ'

end Helpers

/-- **Waiting time for `k` mutations when later mutations are fast** (Theorem 2 of the source).
Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial
mutation model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}` and
`μ_2 ≫ (N μ_1)^{d+1} / α^d`. Let `k ≥ 2` and let `W` have the exponential law of rate `1` under
a probability measure `P'`. Then `N μ_1 σ_k` converges in distribution to `W`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 2. -/
public theorem tendstoInDistribution_waitingTime_fast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {k : ℕ} (hk : 2 ≤ k)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N k ω) atTop W
      (fun _ => P) P' := by
  let X : ℕ → Ω → ℝ := fun N ω =>
    ((max N 1 : ℕ) : ℝ) * μ (max N 1) 1 * waitingTime α η (max N 1) 1 ω
  have hlawX : ∀ N, P.map (X N) = expMeasure 1 := fun N =>
    map_waitingTime_one hd hα hμ hM (le_max_right N 1)
  have hXmeas : ∀ N, AEMeasurable (X N) P := fun N =>
    (aemeasurable_waitingTime hd hα hμ hM (le_max_right N 1) 0).const_mul _
  have hXW : TendstoInDistribution X atTop W (fun _ => P) P' :=
    tendstoInDistribution_of_identDistrib 0
      (fun j => ⟨hXmeas 0, hXmeas j, by rw [hlawX, hlawX]⟩)
      ⟨hXmeas 0, hW.aemeasurable, by rw [hlawX, hW.map_eq]⟩
  have hY : ∀ N : ℕ, AEMeasurable (fun ω => (N : ℝ) * μ N 1 * waitingTime α η N k ω) P := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul]
      exact aemeasurable_const
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (aemeasurable_waitingTime hd hα hμ hM hN k').const_mul _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hXW ?_ hY
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (tendsto_prob_diff hd hα hμ hM hinc hfill hsweep hk hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hmax : max N 1 = N := max_eq_left hN
  congr 1
  ext ω
  simp only [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, sub_zero, X, hmax]

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
