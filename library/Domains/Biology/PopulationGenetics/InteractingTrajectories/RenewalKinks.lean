/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Poisson
public import Mathlib.Probability.IdentDistrib
import Domains.Biology.PopulationGenetics.InteractingTrajectories.ExpectedKinks
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Resident
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Renewal.RewardRate
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kinks per unit time in Poissonian interacting trajectories

With independent exponential gaps of a common positive rate and an independent sequence of i.i.d.
positive birth marks, the renewal durations and kink counts form i.i.d. pairs. The kink count per
unit time tends almost surely to the ratio of the finite, strictly positive means.

## References

* [K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*
  (Corollary 3.7 and §4.4, arXiv version 4)][friedlNemkinTobias2026TrajectoriesV4]
-/

namespace WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

-- Bound the first renewal time and reward; identify the limiting rate given i.i.d. cycles.
section FirstCycle

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

variable {t a : ℕ → ℝ} {n q : ℕ} {s : ℝ}

-- Once the first n trajectories are born, a renewal means one new resident's line
-- leads every other line by at least one unit of height.
private lemma renewal_iff_separated (ht : IsOrderedInput n t a) (hs : 0 < s)
    (hb : ∀ i ≤ n, birth t i ≤ s) : IsRenewalAt n t a q s ↔
      ∃ j ≤ n, j ≠ q ∧ ∀ i ≤ n, i ≠ j → (line t a i).eval s + 1 ≤ (line t a j).eval s := by
  let j := topIndex (line t a) n s
  have hj := mem_tops.mp (topIndex_mem (line t a) n s).1
  change j ≤ n ∧ (line t a j).eval s = env (line t a) n s at hj
  have hzero (i : ℕ) (hi : i ≤ n) : height n t a i s = 0 ↔
      (line t a i).eval s + 1 ≤ (line t a j).eval s := by
    rw [height_eq_clHeight ht hi hs.le, clHeight, ite_eq_right (not_lt.mpr (hb i hi)), hj.2]
    constructor
    · intro h
      linarith [le_max_right (0 : ℝ) ((line t a i).eval s - env (line t a) n s + 1)]
    · intro h
      exact max_eq_left (by linarith)
  unfold IsRenewalAt
  rw [residentType_eq_topIndex ht hs]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨j, hj.1, hne, fun i hi hij => (hzero i hi).mp (h i hi hij)⟩
  · rintro ⟨k, hk, hne, h⟩
    have he : j = k := by
      by_contra hij
      have := h j hj.1 hij
      have := eval_le_env (line t a) hk s
      linarith [hj.2]
    subst k
    exact ⟨hne, fun i hi hij => (hzero i hi).mpr (h i hi hij)⟩

variable {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω}

private lemma count_in_gap (hg : ∀ i, 0 ≤ G i ω) {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (h : pitBirth G ω k ≤ s ∧ s < pitBirth G ω (k + 1)) : pitCount G s ω = k := by
  apply PoissonProcess.count_of_gap _ _ _ hg
  rwa [Real.coe_toNNReal s hs]

-- A line that is already one unit below the resident strictly after its own birth
-- cannot be steeper: at birth it was at most one unit below that same line.
private lemma permanent_lead (ht : IsOrderedInput n t a) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hb : birth t i < s) (hle : (line t a i).eval s + 1 ≤ (line t a j).eval s) :
    (line t a i).b ≤ (line t a j).b ∧
      ∀ v ≥ s, (line t a i).eval v + 1 ≤ (line t a j).eval v := by
  have hstart := quantity_birth_nonneg ht hi
  have hmax := eval_le_env (line t a) hj (birth t i)
  have hsub := Line.eval_sub_eval (line t a i) (line t a j) (birth t i) s
  have hsl : (line t a i).b ≤ (line t a j).b := by
    by_contra! h
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hb)]
  refine ⟨hsl, fun v hv => ?_⟩
  linarith [Line.eval_sub_eval (line t a i) (line t a j) s v,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsl) (sub_nonneg.mpr hv)]

-- A fast birth after a long gap clears all earlier births within a further gap.
private lemma renewal_after_fast_birth {k : ℕ} (ht : IsOrderedInput (k + 1) t a)
    {D : ℝ} (hD : 0 < D) (hprev : ∀ i ≤ k, birth t i + D ≤ t (k + 1))
    (hfast : 3 ≤ a (k + 1) * D) (hq : q ≠ k + 1) :
    IsRenewalAt (k + 1) t a q (t (k + 1) + D) := by
  let b := t (k + 1)
  have hb0 : 0 ≤ b := t_nonneg ht (by omega) le_rfl
  have hborn (i : ℕ) (hi : i ≤ k + 1) : birth t i ≤ b + D := by
    by_cases h : i = k + 1
    · subst i; simpa [birth, b] using hD.le
    · have := hprev i (by omega); change birth t i + D ≤ b at this; linarith
  apply (renewal_iff_separated ht (add_pos_of_nonneg_of_pos hb0 hD) hborn).mpr
  refine ⟨k + 1, le_rfl, hq.symm, fun i hi hne => ?_⟩
  have hik : i ≤ k := by omega
  obtain ⟨j, hj, htop, hsl⟩ := exists_top (line t a) k b
  have hstart := quantity_birth_nonneg ht hi
  have hjstart := eval_le_env (line t a) (show j ≤ k + 1 by omega) (birth t i)
  have hmid := (eval_le_env (line t a) hik b).trans_eq htop.symm
  have hgap : D ≤ b - birth t i := by
    have := hprev i hik
    change birth t i + D ≤ b at this
    linarith
  let d := (line t a i).b - (line t a j).b
  have hd : d * D ≤ 1 := by
    rcases le_or_gt d 0 with h | h
    · linarith [mul_nonpos_of_nonpos_of_nonneg h hD.le]
    · apply (mul_le_mul_of_nonneg_left hgap h.le).trans
      change ((line t a i).b - (line t a j).b) * _ ≤ 1
      linarith [Line.eval_sub_eval (line t a i) (line t a j) (birth t i) b]
  have hnew : (line t a (k + 1)).eval (b + D) = (line t a j).eval (b + D) - 1 + a (k + 1) * D := by
    rw [line_succ]
    change env (line t a) k b - 1 + (envSlope (line t a) k b + _) * (b + D - b) = _
    rw [← htop, ← hsl]
    unfold Line.eval; ring
  rw [hnew]
  have he := Line.eval_sub_eval (line t a i) (line t a j) b (b + D)
  change _ = _ + d * _ at he
  rw [add_sub_cancel_left] at he
  linarith

private abbrev Inputs := (ℕ → ℝ) × (ℕ → ℝ)

private noncomputable def inputMeasure (μ ν : Measure ℝ) : Measure Inputs :=
  (Measure.infinitePi (fun _ : ℕ => μ)).prod (Measure.infinitePi (fun _ : ℕ => ν))

private def block (D c : ℝ) (j : ℕ) : Set Inputs :=
  {x | D < x.1 (2 * j) ∧ D < x.1 (2 * j + 1) ∧ c < x.2 (2 * j + 1)}

private lemma measurable_block (D c : ℝ) (j : ℕ) : MeasurableSet (block D c j) :=
  (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)).inter
    ((measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_snd)))

private lemma block_inter (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D c : ℝ) (S : Finset ℕ) : inputMeasure μ ν (⋂ j ∈ S, block D c j) =
      (μ (Ioi D) * μ (Ioi D) * ν (Ioi c)) ^ S.card := by
  let E : ℕ ↪ ℕ := ⟨fun j => 2 * j, fun i j h => by dsimp at h; omega⟩
  let O : ℕ ↪ ℕ := ⟨fun j => 2 * j + 1, fun i j h => by dsimp at h; omega⟩
  let U := S.map E ∪ S.map O
  let V := S.map O
  have hset : (⋂ j ∈ S, block D c j) =
      ((U : Set ℕ).pi fun _ => Ioi D) ×ˢ ((V : Set ℕ).pi fun _ => Ioi c) := by
    ext x
    simp only [mem_iInter, block, mem_ofPred_eq, Set.mem_prod, Set.mem_pi, U, V, Finset.mem_coe,
      Finset.mem_union, Finset.mem_map, Set.mem_Ioi]
    constructor
    · intro h
      constructor
      · rintro i (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact (h j hj).1
        · exact (h j hj).2.1
      · rintro i ⟨j, hj, rfl⟩; exact (h j hj).2.2
    · rintro ⟨hg, ha⟩ j hj
      exact ⟨hg _ (Or.inl ⟨j, hj, rfl⟩), hg _ (Or.inr ⟨j, hj, rfl⟩), ha _ ⟨j, hj, rfl⟩⟩
  have hdis : Disjoint (S.map E) (S.map O) := by
    rw [Finset.disjoint_left]
    intro i hi h'i
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hi
    obtain ⟨l, _, hl⟩ := Finset.mem_map.mp h'i
    change 2 * k = i at hk
    change 2 * l + 1 = i at hl
    omega
  rw [hset, inputMeasure, Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi),
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi)]
  simp only [Finset.prod_const, U, V, Finset.card_union_of_disjoint hdis, Finset.card_map,
    mul_pow, pow_add]

open scoped ENNReal

private lemma blocks_frequent (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D c : ℝ} (hD : 0 < μ (Ioi D)) (hc : 0 < ν (Ioi c)) :
    ∀ᵐ x ∂inputMeasure μ ν, ∃ᶠ k in atTop, x ∈ block D c k := by
  let Q := inputMeasure μ ν
  let p := μ (Ioi D) * μ (Ioi D) * ν (Ioi c)
  have hp : 0 < p := pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hD.ne' hD.ne') hc.ne')
  have he (j : ℕ) : Q (block D c j) = p := by simpa using block_inter μ ν D c {j}
  have hi : iIndepSet (block D c) Q := (iIndepSet_iff_meas_biInter (measurable_block D c)).mpr
    fun S => by simp only [he, prod_const]; exact block_inter μ ν D c S
  have hs : ∑' j, Q (block D c j) = ∞ := by
    simp only [he, ENNReal.tsum_const_eq_top_of_ne_zero hp.ne']
  have hQ : IsProbabilityMeasure Q := hi.isProbabilityMeasure
  have h : ∀ᵐ x ∂Q, x ∈ limsup (block D c) atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup (measurable_block D c))).mpr
      (measure_limsup_eq_one (measurable_block D c) hi hs)
  exact h.mono fun _ hx => mem_limsup_iff_frequently_mem.mp hx

private lemma positive_threshold {γ : Measure ℝ} [IsProbabilityMeasure γ] (hγ : γ (Iic 0) = 0) :
    ∃ c : ℝ, 0 < c ∧ 0 < γ (Ioi c) := by
  by_contra! h
  have hb : ∀ᵐ x ∂γ, ∀ n : ℕ, x ≤ 1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    apply ae_iff.mpr
    simp only [not_le]
    exact nonpos_iff_eq_zero.mp (h _ (by positivity))
  have hp : ∀ᵐ x ∂γ, 0 < x := by
    rw [ae_iff]; simp only [not_lt]; exact hγ
  obtain ⟨x, hx, hpos⟩ := (hb.and hp).exists
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact hn.not_ge (hx n)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0} {γ : Measure ℝ}

private lemma frequent_fast_births [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Iic 0) = 0)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ ω ∂P, ∃ᶠ j in atTop,
      D < G (2 * j) ω ∧ D < G (2 * j + 1) ω ∧ 3 ≤ A (2 * j + 1) ω * D := by
  obtain ⟨c, hc, hp⟩ := positive_threshold hγ
  let D := 3 / c
  have hD : 0 < D := div_pos (by norm_num) hc
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  have htail : 0 < expMeasure r (Ioi D) := by
    have h : 0 < (expMeasure r).real (Ioi D) :=
      (expMeasure_real_Ioi_of_nonneg (show 0 < (r : ℝ) from hr) hD.le).trans_gt (Real.exp_pos _)
    exact (ENNReal.toReal_pos_iff.mp h).1
  let X (ω : Ω) : Inputs := (fun i => G i ω, fun i => A i ω)
  have hleft := hiG.hasLaw_infinitePi hG (.of_eval fun i => (hG i).aemeasurable)
  have hright := hiA.hasLaw_infinitePi hA (.of_eval fun i => (hA i).aemeasurable)
  have hX : HasLaw X (inputMeasure (expMeasure r) γ) P := by
    refine ⟨hleft.aemeasurable.prodMk hright.aemeasurable, ?_⟩
    rw [show P.map X = _ from hi.map_prod_eq_prod_map_map hleft.aemeasurable hright.aemeasurable,
      hleft.map_eq, hright.map_eq]; rfl
  have hfreq := blocks_frequent _ _ htail hp
  have hmem : ∀ᵐ x ∂inputMeasure (expMeasure r) γ, x ∈ limsup (block D c) atTop :=
    hfreq.mono fun _ h => mem_limsup_iff_frequently_mem.mpr h
  refine ⟨D, hD, ?_⟩
  filter_upwards [ae_of_ae_map hX.aemeasurable (hX.map_eq ▸ hmem)] with ω hω
  apply (mem_limsup_iff_frequently_mem.mp hω).mono
  rintro j ⟨hg, hg', ha⟩
  exact ⟨hg, hg', (show 3 = c * D from (mul_div_cancel₀ _ hc.ne').symm).le.trans
    (mul_le_mul_of_nonneg_right ha.le hD.le)⟩

omit [MeasurableSpace Ω] in
private lemma epoch_bounds_from_block (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω)
    {D : ℝ} (hD : 0 < D) {k : ℕ} (hprev : D < G k ω) (hnext : D < G (k + 1) ω)
    (hfast : 3 ≤ A (k + 1) ω * D) :
    G 0 ω ≤ pitRenewalTime G A 1 ω ∧ pitRenewalTime G A 1 ω ≤ pitBirth G ω (k + 1) + D := by
  let t := pitBirth G ω
  let a := fun i => A i ω
  have hz : t 0 = 0 := PoissonProcess.arrivalTime_zero _ _
  have hm : StrictMono t := PoissonProcess.arrivalTime_strictMono hg
  have ht (n : ℕ) : IsOrderedInput n t a :=
    pitBirth_isOrdered hg ha n
  have hb (i : ℕ) : birth t i = t i := by by_cases h : i = 0 <;> simp [birth, h, hz]
  have hs (i : ℕ) : t (i + 1) = t i + G i ω := PoissonProcess.arrivalTime_succ _ _ _
  let u := t (k + 1) + D
  have hku : t (k + 1) ≤ u := le_add_of_nonneg_right hD.le
  have hu : 0 < u := ((hz ▸ hm (show 0 < k + 1 by omega)) : (0 : ℝ) < t (k + 1)).trans_le hku
  have hn : pitCount G u ω = k + 1 := count_in_gap (fun i => (hg i).le) hu.le
    ⟨hku, by change _ < t (_ + 1); rw [hs]; exact add_lt_add_right hnext _⟩
  let Z := {s | 0 < s ∧ IsRenewalAt (pitCount G s ω) t a 0 s}
  have hZ : u ∈ Z := by
    refine ⟨hu, ?_⟩
    rw [hn]
    apply renewal_after_fast_birth (ht _) hD _ hfast (by omega)
    intro i hi; rw [hb, hs]
    exact add_le_add (hm.monotone hi) hprev.le
  have hl : G 0 ω ∈ lowerBounds Z := by
    rintro s ⟨hs0, hr⟩
    by_contra! hlt
    have hn0 := count_in_gap (fun i => (hg i).le) hs0.le (k := 0)
      ⟨hz.le.trans hs0.le, by simpa [pitBirth, PoissonProcess.arrivalTime] using hlt⟩
    rw [hn0] at hr
    have := residentType_eq_topIndex (ht 0) hs0
    exact hr.1 (this.trans (Nat.eq_zero_of_le_zero (topIndex_le _ _ _)))
  have he : pitRenewalTime G A 1 ω = sInf Z := by simp [pitRenewalTime, residentType, Z, t, a]
  rw [he]
  exact ⟨le_csInf ⟨u, hZ⟩ hl, csInf_le ⟨_, hl⟩ hZ⟩

private lemma ae_first_epoch_ge_gap [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Iic 0) = 0)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    ∀ᵐ ω ∂P, 0 < G 0 ω ∧ G 0 ω ≤ pitRenewalTime G A 1 ω := by
  obtain ⟨D, hD, hfreq⟩ := frequent_fast_births hr hγ hG hiG hA hiA hi
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω := by
    rw [ae_all_iff]
    intro i; rw [ae_iff]; simp only [not_lt]
    exact ((hA i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  filter_upwards [PoissonProcess.ae_interarrival_pos hr hG, hpos, hfreq] with ω hg ha hf
  obtain ⟨j, hg₁, hg₂, hfast⟩ := hf.exists
  exact ⟨hg 0, (epoch_bounds_from_block hg ha hD hg₁ hg₂ hfast).1⟩

-- The first possible renewal in a birth interval is computable from the prefix alone.
-- For a proposed resident, only its positive relative slopes impose lower bounds.
private noncomputable def waitFor (L M : Line) (b : ℝ) : ℝ :=
  if 0 < M.b - L.b then max 0 ((L.eval b + 1 - M.eval b) / (M.b - L.b)) else 0

private noncomputable def candidate (L : ℕ → Line) (n j : ℕ) (b : ℝ) : ℝ :=
  b + (range (n + 1)).sup' nonempty_range_add_one fun i => waitFor (L i) (L j) b

private lemma candidate_ge (L : ℕ → Line) (n j : ℕ) (b : ℝ) : b ≤ candidate L n j b := by
  apply le_add_of_nonneg_right
  apply (show 0 ≤ waitFor (L 0) (L j) b by unfold waitFor; split <;> simp).trans
  exact le_sup' (fun i => waitFor (L i) (L j) b) (mem_range.mpr (Nat.zero_lt_succ n))

private lemma earliest_candidate (L : ℕ → Line) (n j : ℕ) {b u : ℝ} (hu : b ≤ u)
    (h : ∀ i ≤ n, i ≠ j → (L i).eval u + 1 ≤ (L j).eval u) :
    candidate L n j b ≤ u ∧ ∀ i ≤ n, i ≠ j →
      (L i).eval (candidate L n j b) + 1 ≤ (L j).eval (candidate L n j b) := by
  let v := candidate L n j b
  have hv : v ≤ u := by
    suffices (range (n + 1)).sup' nonempty_range_add_one (fun i => waitFor (L i) (L j) b) ≤ u - b by
      unfold v candidate; linarith
    refine sup'_le _ _ fun i hi => ?_
    unfold waitFor
    split_ifs with hd
    · apply max_le (sub_nonneg.mpr hu)
      rw [div_le_iff₀ hd]
      have hij : i ≠ j := by rintro rfl; simp at hd
      linarith [h i (Nat.le_of_lt_succ (mem_range.mp hi)) hij, Line.eval_sub_eval (L i) (L j) b u]
    · exact sub_nonneg.mpr hu
  refine ⟨hv, fun i hi hij => ?_⟩
  by_cases hd : 0 < (L j).b - (L i).b
  · have hbound := le_sup' (fun i => waitFor (L i) (L j) b) (mem_range.mpr (Nat.lt_succ_of_le hi))
    have hw : waitFor (L i) (L j) b ≤ v - b := by unfold v candidate; linarith only [hbound]
    rw [waitFor, ite_eq_left hd, max_le_iff, div_le_iff₀ hd] at hw
    linarith [hw.2, Line.eval_sub_eval (L i) (L j) b v]
  · have hp := mul_nonneg (show 0 ≤ (L i).b - (L j).b by linarith) (sub_nonneg.mpr hv)
    linarith [Line.eval_sub_eval (L i) (L j) v u, h i hi hij]

private noncomputable def epoch (x : Inputs) (n : ℕ) := ∑ i ∈ range n, x.1 i
private noncomputable abbrev ls (x : Inputs) := line (epoch x) x.2
private noncomputable abbrev atCandidate (n j : ℕ) (x : Inputs) := candidate (ls x) n j (epoch x n)

private def qualifies (n j : ℕ) (x : Inputs) : Prop :=
  0 < j ∧ j ≤ n ∧ atCandidate n j x < epoch x (n + 1) ∧
    ∀ i ≤ n, i ≠ j → (ls x i).eval (atCandidate n j x) + 1 ≤ (ls x j).eval (atCandidate n j x)

private lemma meas_epoch (i : ℕ) : Measurable (epoch · i) :=
  Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp measurable_fst

private lemma meas_slope_line (i : ℕ) : Measurable fun x => (ls x i).b :=
  (measurable_line meas_epoch (fun j => (measurable_pi_apply j).comp measurable_snd) i).1

private lemma meas_eval_line (i : ℕ) {u : Inputs → ℝ} (hu : Measurable u) :
    Measurable fun x => (ls x i).eval (u x) :=
  (measurable_line meas_epoch (fun j => (measurable_pi_apply j).comp measurable_snd) i).2 u hu

private lemma meas_candidate (n j : ℕ) : Measurable (atCandidate n j) := by
  apply (meas_epoch n).add
  apply Finset.measurable_range_sup''
  intro i _
  let d (x : Inputs) := (ls x j).b - (ls x i).b
  have hd : Measurable d := (meas_slope_line j).sub (meas_slope_line i)
  have hv := ((meas_eval_line i (meas_epoch n)).add (measurable_const (a := (1 : ℝ)))).sub
    (meas_eval_line j (meas_epoch n))
  exact Measurable.ite (measurableSet_lt measurable_const hd) (measurable_const.max (hv.div hd))
    measurable_const

private lemma meas_qualifies (n j : ℕ) : MeasurableSet {x | qualifies n j x} := by
  by_cases hn : 0 < j ∧ j ≤ n
  · simp only [qualifies, hn.1, hn.2, true_and, Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_lt (meas_candidate n j) (meas_epoch _)).inter (MeasurableSet.iInter
      fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
    exact measurableSet_le ((meas_eval_line i (meas_candidate n j)).add measurable_const)
      (meas_eval_line j (meas_candidate n j))
  · have h : {x : Inputs | qualifies n j x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ h => hn ⟨h.1, h.2.1⟩
    rw [h]; exact MeasurableSet.empty

open scoped Classical in
private noncomputable def firstFinite (x : Inputs) : ℝ≥0∞ :=
  ⨅ ij : ℕ × ℕ, if qualifies ij.1 ij.2 x then ENNReal.ofReal (atCandidate ij.1 ij.2 x) else ∞

private lemma meas_firstFinite : Measurable firstFinite :=
  .iInf fun ij => Measurable.ite (meas_qualifies ij.1 ij.2) (meas_candidate _ _).ennreal_ofReal
    measurable_const

private abbrev pathInputs (G A : ℕ → Ω → ℝ) (ω : Ω) : Inputs := (fun i => G i ω, fun i => A i ω)

omit [MeasurableSpace Ω] in
private lemma birth_interval (hg : ∀ i, 0 < G i ω)
    (hm : Monotone (fun t => PoissonProcess.count G t ω)) {s : ℝ} (hs : 0 ≤ s) :
    pitBirth G ω (pitCount G s ω) ≤ s ∧ s < pitBirth G ω (pitCount G s ω + 1) := by
  let N := pitCount G s ω
  have hc := PoissonProcess.isLeast_count_arrivalTime hg N
  constructor
  · have h := @hc.2 s.toNNReal (le_refl N)
    change pitBirth G ω N ≤ (s.toNNReal : ℝ) at h
    rwa [Real.coe_toNNReal s hs] at h
  · by_contra! h
    have hc' := (PoissonProcess.isLeast_count_arrivalTime hg (N + 1)).1
    have hu := hc'.trans (hm (b := s.toNNReal) (NNReal.coe_le_coe.mp
      (by rw [Real.coe_toNNReal s hs]; exact h)))
    exact (Nat.not_succ_le_self N) hu

omit [MeasurableSpace Ω] in
private lemma firstFinite_eq (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω)
    (hm : Monotone (fun t => PoissonProcess.count G t ω)) (hpos : 0 < pitRenewalTime G A 1 ω) :
    (firstFinite (pathInputs G A ω)).toReal = pitRenewalTime G A 1 ω := by
  classical
  let x := pathInputs G A ω
  let t := pitBirth G ω
  let a := fun i => A i ω
  let Z := {s | 0 < s ∧ IsRenewalAt (pitCount G s ω) t a 0 s}
  have he : pitRenewalTime G A 1 ω = sInf Z := by simp [pitRenewalTime, residentType, Z, t, a]
  have hz : t 0 = 0 := PoissonProcess.arrivalTime_zero _ _
  have hmono : StrictMono t := PoissonProcess.arrivalTime_strictMono hg
  have ht (n : ℕ) : IsOrderedInput n t a :=
    pitBirth_isOrdered hg ha n
  have hbirth {i n : ℕ} (hi : i ≤ n) : birth t i ≤ t n := by
    by_cases h : i = 0
    · subst i; simpa [birth, ← hz] using hmono.monotone (Nat.zero_le n)
    · simpa [birth, h] using hmono.monotone hi
  have hlo : BddBelow Z := ⟨0, fun s hs => hs.1.le⟩
  have hne : Z.Nonempty := by
    by_contra! h
    simp [he, h] at hpos
  have hupper (s : ℝ) (hs : s ∈ Z) : firstFinite x ≤ ENNReal.ofReal s := by
    let n := pitCount G s ω
    obtain ⟨hl, hr⟩ := birth_interval hg hm hs.1.le
    obtain ⟨j, hj, hj0, hsep⟩ := (renewal_iff_separated (ht n) hs.1
      (fun i hi => (hbirth hi).trans hl)).mp hs.2
    obtain ⟨hu, hsep'⟩ := earliest_candidate (ls x) n j hl hsep
    have hq : qualifies n j x := ⟨Nat.pos_of_ne_zero hj0, hj, hu.trans_lt hr, hsep'⟩
    refine (iInf_le _ (n, j)).trans ?_
    rw [ite_eq_left hq]; exact ENNReal.ofReal_le_ofReal (show atCandidate n j x ≤ s from hu)
  obtain ⟨s, hs⟩ := hne
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper s hs)
  rw [he]; apply le_antisymm
  · apply le_csInf ⟨s, hs⟩
    intro v hv
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr (hupper v hv)
    simpa only [ENNReal.toReal_ofReal hv.1.le] using this
  · have hle : ENNReal.ofReal (sInf Z) ≤ firstFinite x := by
      refine le_iInf fun ⟨n, j⟩ => ?_
      split_ifs with hq
      · have hv := candidate_ge (ls x) n j (epoch x n)
        obtain ⟨hposj, hjn, hnext, hsep⟩ := hq
        have hp : 0 < atCandidate n j x := lt_of_lt_of_le
          ((hz ▸ hmono (hposj.trans_le hjn)) : 0 < t n) hv
        apply ENNReal.ofReal_le_ofReal (csInf_le hlo _)
        refine ⟨hp, ?_⟩
        rw [count_in_gap (fun i => (hg i).le) hp.le (k := n) ⟨hv, hnext⟩]
        exact (renewal_iff_separated (ht n) hp (fun i hi => (hbirth hi).trans hv)).mpr
          ⟨j, hjn, hposj.ne', hsep⟩
      · exact le_top
    have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hle
    rwa [ENNReal.toReal_ofReal (he ▸ hpos).le] at this

private def failed (D c : ℝ) (k : ℕ) : Set Inputs := ⋂ j ∈ range k, (block D c j)ᶜ

private lemma meas_failed (D c : ℝ) (k : ℕ) : MeasurableSet (failed D c k) :=
  MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_block D c j).compl

private lemma measure_failed (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D c : ℝ) (k : ℕ) : inputMeasure μ ν (failed D c k) =
      (1 - μ (Ioi D) * μ (Ioi D) * ν (Ioi c)) ^ k := by
  let Q := inputMeasure μ ν
  have hQ : IsProbabilityMeasure Q := by unfold Q inputMeasure; infer_instance
  have he (j : ℕ) : Q (block D c j) = μ (Ioi D) * μ (Ioi D) * ν (Ioi c) := by
    simpa using block_inter μ ν D c {j}
  have hi : iIndepSet (block D c) Q := (iIndepSet_iff_meas_biInter (measurable_block D c)).mpr
    fun S => by simp only [he, prod_const]; exact block_inter μ ν D c S
  change iIndep (fun j => MeasurableSpace.generateFrom {block D c j}) Q at hi
  have hh (j : ℕ) : MeasurableSet[MeasurableSpace.generateFrom {block D c j}] (block D c j)ᶜ :=
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  change Q (⋂ j ∈ range k, (block D c j)ᶜ) = _
  rw [hi.meas_biInter (fun j _ => hh j)]
  simp [prob_compl_eq_one_sub (measurable_block D c _), he]

private lemma inputs_law (hr : 0 < r)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    HasLaw (pathInputs G A) (inputMeasure (expMeasure r) γ) P := by
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  have hleft := hiG.hasLaw_infinitePi hG (.of_eval fun i => (hG i).aemeasurable)
  have hright := hiA.hasLaw_infinitePi hA (.of_eval fun i => (hA i).aemeasurable)
  exact ⟨hleft.aemeasurable.prodMk hright.aemeasurable,
    (hi.map_prod_eq_prod_map_map hleft.aemeasurable hright.aemeasurable).trans
      (congrArg₂ Measure.prod hleft.map_eq hright.map_eq)⟩

-- Cauchy–Schwarz requires no independence between the gap and the event.
omit [IsProbabilityMeasure P] in
private lemma truncated_gap_cost {F : Set Ω} (hF : NullMeasurableSet F P)
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure r) P) (hr : 0 < r) :
    (∫⁻ ω, F.indicator (fun y => ENNReal.ofReal (X y)) ω ∂P) ≤
      (ENNReal.ofReal (2 / (r : ℝ) ^ 2)) ^ (1 / 2 : ℝ) * P F ^ (1 / 2 : ℝ) := by
  let f (ω : Ω) := ENNReal.ofReal (X ω)
  let g := F.indicator (1 : Ω → ℝ≥0∞)
  have hf : AEMeasurable f P := hX.aemeasurable.ennreal_ofReal
  have hg : AEMeasurable g P := aemeasurable_const.indicator₀ hF
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg
  have he : ∀ ω, (f * g) ω = F.indicator f ω := by
    intro ω; by_cases hω : ω ∈ F <;> simp [g, hω]
  have hg2 (ω : Ω) : g ω ^ (2 : ℝ) = g ω := by
    by_cases hω : ω ∈ F <;> simp [g, hω]
  simp only [he, hg2, lintegral_indicator_one₀ hF, g] at h
  refine h.trans (mul_le_mul_left ?_ _)
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [show (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) = ∫⁻ y, ENNReal.ofReal y ^ (2 : ℝ) ∂expMeasure r from
    hX.lintegral_comp (f := fun y => ENNReal.ofReal y ^ (2 : ℝ)) (by fun_prop)]
  rw [← integral_sq_expMeasure (show 0 < (r : ℝ) from hr), ofReal_integral_eq_lintegral_ofReal
    (integrable_pow_expMeasure (show 0 < (r : ℝ) from hr) 2) (ae_of_all _ fun y => sq_nonneg y)]
  apply lintegral_mono
  intro y
  by_cases hy : 0 ≤ y
  · simp [ENNReal.ofReal_pow hy]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hy)]

omit [MeasurableSpace Ω] in
private lemma sum_pairs (hg : ∀ i, 0 < G i ω) (n : ℕ) :
    ENNReal.ofReal (pitBirth G ω (2 * n)) = ∑ k ∈ range n,
      (ENNReal.ofReal (G (2 * k) ω) + ENNReal.ofReal (G (2 * k + 1) ω)) := by
  have hnn (k : ℕ) : 0 ≤ pitBirth G ω k := by
    unfold pitBirth PoissonProcess.arrivalTime; exact Finset.sum_nonneg fun i _ => (hg i).le
  have hstep (k : ℕ) : pitBirth G ω (k + 1) = pitBirth G ω k + G k ω :=
    PoissonProcess.arrivalTime_succ _ _ _
  induction n with
  | zero => simp [pitBirth]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, hstep,
      ENNReal.ofReal_add (hnn _) (hg _).le, hstep, ENNReal.ofReal_add (hnn _) (hg _).le,
      ih, Finset.sum_range_succ, add_assoc]

private lemma first_epoch_moments [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Iic 0) = 0)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    Integrable (pitRenewalTime G A 1) P ∧ 0 < ∫ ω, pitRenewalTime G A 1 ω ∂P := by
  classical
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  obtain ⟨c, hc, hcpos⟩ := positive_threshold hγ
  let D := 3 / c
  have hD : 0 < D := div_pos (by norm_num) hc
  let q := 1 - expMeasure r (Ioi D) * expMeasure r (Ioi D) * γ (Ioi c)
  have hgpos : 0 < expMeasure r (Ioi D) := (ENNReal.toReal_pos_iff.mp
    ((expMeasure_real_Ioi_of_nonneg (show 0 < (r : ℝ) from hr) hD.le).trans_gt (Real.exp_pos _))).1
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero (mul_ne_zero hgpos.ne' hgpos.ne') hcpos.ne')
  let X := pathInputs G A
  let F (k : ℕ) := X ⁻¹' failed D c k
  have law := inputs_law hr hG hiG hA hiA hi
  have hF (k : ℕ) : NullMeasurableSet (F k) P := law.aemeasurable.nullMeasurableSet_preimage
    (meas_failed D c k)
  have hp (k : ℕ) : P (F k) = q ^ k :=
    (law.measure_eq (p := fun x => x ∈ failed D c k) (meas_failed D c k)).trans
      (measure_failed _ _ _ _ k)
  have hevent : ∀ᵐ ω ∂P, ∃ k, X ω ∈ block D c k := by
    have h := blocks_frequent _ _ hgpos hcpos
    exact (ae_of_ae_map law.aemeasurable (law.map_eq ▸ h)).mono fun _ hx => hx.exists
  have hg := PoissonProcess.ae_interarrival_pos hr hG
  have ha : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω := by
    rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_lt]
    exact ((hA i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  have hge := ae_first_epoch_ge_gap hr hγ hG hiG hA hiA hi
  have hm : AEMeasurable (pitRenewalTime G A 1) P := by
    apply (meas_firstFinite.ennreal_toReal.comp_aemeasurable law.aemeasurable).congr
    filter_upwards [hg, ha, hge, PoissonProcess.ae_count_monotone hr hG hiG] with ω h1 h2 h3 h4
    exact firstFinite_eq h1 h2 h4 (h3.1.trans_le h3.2)
  let V (k i : ℕ) := (F k).indicator fun ω => ENNReal.ofReal (G i ω)
  let W (k : ℕ) (ω : Ω) := V k (2 * k) ω + V k (2 * k + 1) ω
  have hV (k i : ℕ) : AEMeasurable (V k i) P := (hG i).aemeasurable.ennreal_ofReal.indicator₀ (hF k)
  have hW (k : ℕ) : AEMeasurable (W k) P := (hV _ _).add (hV _ _)
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (pitRenewalTime G A 1 ω) ≤ ∑' k, W k ω := by
    filter_upwards [hevent, hg, ha] with ω h hgω haω
    let k := Nat.find h
    have hk : X ω ∈ block D c k := Nat.find_spec h
    obtain ⟨h₁, h₂, h₃⟩ := hk
    have hfast : 3 ≤ A (2 * k + 1) ω * D :=
      (show 3 = c * D from (mul_div_cancel₀ _ hc.ne').symm).le.trans
      (mul_le_mul_of_nonneg_right h₃.le hD.le)
    have htime := (epoch_bounds_from_block hgω haω hD h₁ h₂ hfast).2
    have hnext : pitBirth G ω (2 * k + 1) + D ≤ pitBirth G ω (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; exact add_le_add_right h₂.le _ |>.trans_eq
        (PoissonProcess.arrivalTime_succ G (2 * k + 1) ω).symm
    apply (ENNReal.ofReal_le_ofReal (htime.trans hnext)).trans
    rw [sum_pairs hgω]
    apply le_trans _ (sum_le_tsum (range (k + 1)))
    apply sum_le_sum
    intro j hj
    have hf : ω ∈ F j := Set.mem_iInter₂.mpr fun l hl =>
      Nat.find_min h (show l < k by have := mem_range.mp hl; have := mem_range.mp hj; omega)
    simp [W, V, hf]
  let C := (ENNReal.ofReal (2 / (r : ℝ) ^ 2)) ^ (1 / 2 : ℝ)
  let z := q ^ (1 / 2 : ℝ)
  have hz : z < 1 := ENNReal.rpow_lt_one hq (by norm_num)
  have hcost (k i : ℕ) : (∫⁻ ω, V k i ω ∂P) ≤ C * z ^ k := by
    have h := truncated_gap_cost (hF k) (hG i) hr
    rw [hp, ← ENNReal.rpow_natCast_mul, mul_comm (k : ℝ) (1 / 2 : ℝ), ENNReal.rpow_mul,
      ENNReal.rpow_natCast] at h
    exact h
  have hsum : (∫⁻ ω, ENNReal.ofReal (pitRenewalTime G A 1 ω) ∂P) ≤
      (C + C) * (1 - z)⁻¹ := by
    apply (lintegral_mono_ae hbound).trans
    rw [lintegral_tsum hW, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    change (∫⁻ ω, V k (2 * k) ω + V k (2 * k + 1) ω ∂P) ≤ _
    rw [lintegral_add_left' (hV _ _), add_mul]
    exact add_le_add (hcost _ _) (hcost _ _)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hI : Integrable (pitRenewalTime G A 1) P := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hge.mono fun _ h => (h.1.trans_le h.2).le)).mpr (hsum.trans_lt
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC, hC⟩)
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hz).ne')).lt_top)⟩
  refine ⟨hI, ?_⟩
  have hle := integral_mono_ae ((hG 0).integrable_of_expMeasure hr) hI (hge.mono fun _ h => h.2)
  rw [(hG 0).integral_eq_inv_of_expMeasure hr] at hle
  exact (inv_pos.mpr (show 0 < (r : ℝ) from hr)).trans_le hle

private noncomputable def clockTimes (n : ℕ) (t a : ℕ → ℝ) : Finset ℝ :=
  (range (fuel n + 1)).image fun m => (state n t a m).time

private lemma change_mem_clock (ht : IsOrderedInput n t a) (hs : IsResidentChangeTime n t a s) :
    s ∈ clockTimes n t a := by
  classical
  obtain ⟨i, _, hi, hh, _⟩ := id hs
  have hne := leftSlope_ne_slope ht hs hi (hh ▸ zero_lt_one)
  by_contra hclock
  have hcmp (m : ℕ) (hm : m ≤ fuel n) : (state n t a m).time < s ↔ (state n t a m).time ≤ s :=
    ⟨le_of_lt, fun h => h.lt_of_ne fun he => hclock (Finset.mem_image.mpr
      ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm), he⟩)⟩
  suffices leftStateIndex n t a s = stateIndex n t a s by
    exact hne (congrArg (fun m => (state n t a m).slope i) this)
  suffices he : ∀ m ≤ fuel n, Nat.findGreatest (fun k => (state n t a k).time < s) m =
      Nat.findGreatest (fun k => (state n t a k).time ≤ s) m from he _ le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih => simp only [Nat.findGreatest, hcmp _ hm, ih (Nat.le_of_succ_le hm)]

private noncomputable def kinkWeight (n : ℕ) (t a : ℕ → ℝ) (s : ℝ) :=
  ((range (n + 1)).filter fun i =>
    0 < height n t a i s ∧ leftSlope n t a i s ≠ slope n t a i s).card

open scoped Classical in
private lemma kinks_clock_sum (ht : IsOrderedInput n t a) (T : ℝ) :
    kinksUpTo n t a T = ∑ s ∈ (clockTimes n t a).filter
      (fun s => IsResidentChangeTime n t a s ∧ s ≤ T),
      kinkWeight n t a s := by
  apply finsum_cond_eq_sum_of_cond_iff
  intro s _
  simp only [mem_filter]
  exact ⟨fun h => ⟨change_mem_clock ht h.1, h⟩, And.right⟩

private lemma kinks_cap (ht : IsOrderedInput n t a) (T : ℝ) :
    kinksUpTo n t a T ≤ (fuel n + 1) * (n + 1) := by
  classical
  rw [kinks_clock_sum ht]
  refine (sum_le_sum (g := fun _ => n + 1) (fun s _ => ?_)).trans ?_
  · simpa [kinkWeight] using card_filter_le (s := range (n + 1))
      (p := fun i => 0 < height n t a i s ∧ leftSlope n t a i s ≠ slope n t a i s)
  · simp only [sum_const, nsmul_eq_mul]
    apply Nat.mul_le_mul_right
    refine (card_filter_le ..).trans (card_image_le.trans ?_)
    simp

omit [MeasurableSpace Ω] in
private lemma kinks_locally_constant_right (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω)
    (hm : Monotone fun t => PoissonProcess.count G t ω) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u > T, ∀ v ∈ Ico T u, pitKinks G A v ω = pitKinks G A T ω := by
  classical
  let n := pitCount G T ω
  let t := pitBirth G ω
  let a := fun j => A j ω
  have ht : IsOrderedInput n t a :=
    pitBirth_isOrdered hg ha n
  obtain ⟨hprev, hnext⟩ := birth_interval hg hm hT
  let E := insert (t (n + 1)) ((clockTimes n t a).filter fun s => T < s)
  have hE : E.Nonempty := Finset.insert_nonempty ..
  let u := E.min' hE
  have hTu : T < u := by
    have := E.min'_mem hE
    rcases mem_insert.mp this with he | he
    · exact hnext.trans_eq he.symm
    · exact (mem_filter.mp he).2
  refine ⟨u, hTu, fun v hv => ?_⟩
  have hn : pitCount G v ω = n := count_in_gap (fun i => (hg i).le) (hT.trans hv.1)
    ⟨hprev.trans hv.1, hv.2.trans_le (E.min'_le _ (mem_insert_self ..))⟩
  change kinksUpTo _ t a v = kinksUpTo n t a T
  rw [hn, kinks_clock_sum ht, kinks_clock_sum ht]
  congr 1
  refine filter_congr fun s hs => and_congr_right fun _ => ?_
  refine ⟨fun h => le_of_not_gt (fun h' => ?_), fun h => h.trans hv.1⟩
  exact (hv.2.trans_le (E.min'_le s (mem_insert_of_mem (mem_filter.mpr ⟨hs, h'⟩)))).not_ge h

-- The rational lower envelope on shrinking intervals computes the right-hand value,
-- even when the random observation is itself a jump time.
omit [IsProbabilityMeasure P] in
private lemma measurable_right_observation {H : Ω → ℝ} (hH : AEMeasurable H P)
    {K : ℝ → Ω → ℝ≥0∞} (hK : ∀ q : ℚ, AEMeasurable (K q) P)
    (hflat : ∀ᵐ ω ∂P, ∃ u > H ω, ∀ v ∈ Ico (H ω) u, K v ω = K (H ω) ω) :
    AEMeasurable (fun ω => K (H ω) ω) P := by
  classical
  let low (q p : ℚ) (ω : Ω) :=
    if H ω < (p : ℝ) ∧ p < q then K p ω else (∞ : ℝ≥0∞)
  let band (q : ℚ) (ω : Ω) := if H ω < (q : ℝ) then ⨅ p : ℚ, low q p ω else 0
  have hm (q p : ℚ) : AEMeasurable (low q p) P := by
    by_cases h : p < q
    · let S := {ω | H ω < (p : ℝ)}
      have hS : NullMeasurableSet S P := nullMeasurableSet_lt hH aemeasurable_const
      apply ((hK p).indicator₀ hS |>.add
        ((aemeasurable_const (b := (∞ : ℝ≥0∞))).indicator₀ hS.compl)).congr
      filter_upwards with ω
      by_cases hp : H ω < (p : ℝ) <;> simp [S, Set.indicator, low, h, hp]
    · simp only [low, h, and_false, ite_false]; exact aemeasurable_const
  have hb (q : ℚ) : AEMeasurable (band q) P := by
    exact (AEMeasurable.iInf (hm q)).indicator₀ (nullMeasurableSet_lt hH aemeasurable_const)
  apply (AEMeasurable.iSup hb).congr
  filter_upwards [hflat] with ω ⟨u, hu, h⟩
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases hq : H ω < (q : ℝ)
    · obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (lt_min hq hu)
      have hpq : p < q := by exact_mod_cast (lt_min_iff.mp hp').1
      apply (show band q ω ≤ low q p ω by simp only [band, ite_eq_left hq]; exact iInf_le _ p).trans
      simp [low, hp, hpq, h _ ⟨hp.le, (lt_min_iff.mp hp').2⟩]
    · simp [band, hq]
  · obtain ⟨q, hq, hqu⟩ := exists_rat_btwn hu
    apply le_trans _ (le_iSup (fun q => band q ω) q)
    simp only [band, ite_eq_left hq]
    refine le_iInf fun p => ?_
    by_cases hp : H ω < (p : ℝ) ∧ p < q
    · have hpu : (p : ℝ) < u := (Rat.cast_lt.mpr hp.2).trans hqu
      simp [low, hp, h _ ⟨hp.1.le, hpu⟩]
    · simp [low, hp]

private lemma square_geometric_finite {q : ℝ≥0∞} (hq : q < 1) :
    (∑' k : ℕ, (27 * (k + 1) ^ 2 : ℕ) * q ^ k) ≠ ∞ := by
  let x := q.toReal
  have hfin := (hq.trans ENNReal.one_lt_top).ne
  have hx : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa [x] using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hq
  let f (k : ℕ) := (27 * (k + 1) ^ 2 : ℝ) * x ^ k
  have hsum : Summable f := by
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hx
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hx
    apply (((h₂.add (h₁.mul_left 2)).add (summable_geometric_of_norm_lt_one hx)).mul_left 27).congr
    intro k; dsimp [f]; ring
  have hpos (k : ℕ) : 0 ≤ f k := by dsimp [f, x]; positivity
  have he (k : ℕ) : ENNReal.ofReal (f k) = (27 * (k + 1) ^ 2 : ℕ) * q ^ k := by
    dsimp [f]; push_cast
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
  simpa only [← he, ← ENNReal.ofReal_tsum_of_nonneg hpos hsum] using
    (ENNReal.ofReal_ne_top (r := ∑' k, f k))

open scoped Classical in
private noncomputable def options (n : ℕ) (x : Inputs) : Finset ℝ :=
  ((range (n + 1)).filter fun j => 0 < j ∧ ∀ i ≤ n, i ≠ j →
    (ls x i).eval (atCandidate n j x) + 1 ≤ (ls x j).eval (atCandidate n j x)).image
    (fun j => atCandidate n j x)

open scoped Classical in
private noncomputable def deadline (n : ℕ) (x : Inputs) : ℝ :=
  if h : (options n x).Nonempty then (options n x).min' h else epoch x n

private def success (n : ℕ) (x : Inputs) := (options n x).Nonempty ∧ deadline n x < epoch x (n + 1)

private lemma deadline_spec {n : ℕ} {x : Inputs} (h : (options n x).Nonempty) :
    IsLeast (↑(options n x) : Set ℝ) (deadline n x) := by
  unfold deadline; rw [dite_eq_left h]
  exact ⟨Finset.min'_mem _ _, fun y hy => Finset.min'_le _ _ hy⟩

private lemma mem_options {n : ℕ} {x : Inputs} {u : ℝ} : u ∈ options n x ↔
    ∃ j, (0 < j ∧ j ≤ n ∧ ∀ i ≤ n, i ≠ j →
      (ls x i).eval (atCandidate n j x) + 1 ≤ (ls x j).eval (atCandidate n j x))
        ∧ atCandidate n j x = u := by
  classical
  unfold options
  grind

private lemma success_iff (n : ℕ) (x : Inputs) : success n x ↔ ∃ j, qualifies n j x := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨j, ⟨hj, hjn, hs⟩, he⟩ := mem_options.mp (deadline_spec h).1
    exact ⟨j, hj, hjn, he.trans_lt hn, hs⟩
  · rintro ⟨j, hj, hjn, hn, hs⟩
    have hu := (mem_options (x := x) (n := n)).mpr ⟨j, ⟨hj, hjn, hs⟩, rfl⟩
    exact ⟨⟨_, hu⟩, ((deadline_spec ⟨_, hu⟩).2 hu).trans_lt hn⟩

omit [MeasurableSpace Ω] in
private lemma first_success (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω)
    (hm : Monotone fun t => PoissonProcess.count G t ω) (hp : 0 < pitRenewalTime G A 1 ω) :
    let x := pathInputs G A ω
    ∃ n, (∀ j < n, ¬success j x) ∧ success n x ∧ pitCount G (pitRenewalTime G A 1 ω) ω = n ∧
      pitRenewalTime G A 1 ω = deadline n x ∧ IsRenewalAt n (epoch x) x.2 0 (deadline n x) := by
  classical
  let x := pathInputs G A ω
  let t := epoch x
  have hmono : StrictMono t := PoissonProcess.arrivalTime_strictMono hg
  have hz : t 0 = 0 := PoissonProcess.arrivalTime_zero G ω
  have hE := firstFinite_eq hg ha hm hp
  have hev : ∃ n, success n x := by
    by_contra! h
    have hn (ij : ℕ × ℕ) : ¬qualifies ij.1 ij.2 x :=
      fun hq => h ij.1 ((success_iff _ _).mpr ⟨_, hq⟩)
    have htop : firstFinite x = ∞ := by simp [firstFinite, hn]
    change (firstFinite x).toReal = _ at hE; rw [htop, ENNReal.toReal_top] at hE
    exact hp.ne' hE.symm
  let n := Nat.find hev
  obtain ⟨ho, hnext⟩ := (Nat.find_spec hev : success n x)
  let u := deadline n x
  obtain ⟨j, ⟨hj, hjn, hs⟩, he⟩ := mem_options.mp (deadline_spec ho).1
  have hmin : ∀ m < n, ¬success m x := fun m hl => Nat.find_min hev hl
  have hl : t n ≤ u := (candidate_ge (ls x) n j _).trans_eq he
  have hu : 0 < u := (hz ▸ hmono (hj.trans_le hjn)).trans_le hl
  have hval : firstFinite x = ENNReal.ofReal u := by
    apply le_antisymm
    · apply (iInf_le _ (n, j)).trans
      have hq : qualifies n j x := ⟨hj, hjn, he.trans_lt hnext, hs⟩
      rw [ite_eq_left hq]; exact ENNReal.ofReal_le_ofReal (show atCandidate n j x ≤ u from he.le)
    · apply le_iInf
      rintro ⟨m, l⟩
      split_ifs with hq
      · have hsu := (success_iff m x).mpr ⟨l, hq⟩
        have hnm : n ≤ m := Nat.find_min' hev hsu
        apply ENNReal.ofReal_le_ofReal
        rcases hnm.lt_or_eq with hlt | rfl
        · exact hnext.le.trans ((hmono.monotone hlt).trans (candidate_ge _ _ _ _))
        · exact (deadline_spec ho).2 (mem_options.mpr ⟨l, ⟨hq.1, hq.2.1, hq.2.2.2⟩, rfl⟩)
      · exact le_top
  have heq : pitRenewalTime G A 1 ω = u := hE.symm.trans (by
    change (firstFinite x).toReal = u; rw [hval, ENNReal.toReal_ofReal hu.le])
  refine ⟨n, hmin, ⟨ho, hnext⟩, heq ▸ count_in_gap (fun i => (hg i).le) hu.le ⟨hl, hnext⟩, heq, ?_⟩
  have ht : IsOrderedInput n t x.2 :=
    pitBirth_isOrdered hg ha n
  apply (renewal_iff_separated ht hu (fun i hi => ?_)).mpr
  · refine ⟨j, hjn, hj.ne', ?_⟩
    change ∀ i ≤ n, i ≠ j → (ls x i).eval (deadline n x) + 1 ≤ (ls x j).eval (deadline n x)
    rw [← (show atCandidate n j x = deadline n x from he)]; exact hs
  · by_cases h : i = 0
    · subst i; simpa [birth] using hu.le
    · simpa [birth, h] using (hmono.monotone hi).trans hl

-- Before the first noninitial line overtakes the horizontal line, the envelope is one.
-- At their first crossing both slopes occur on the envelope, so the initial line kinks.
private lemma positive_reward {n : ℕ} {t a : ℕ → ℝ} (ht : IsOrderedInput n t a) {T : ℝ} (hT : 0 < T)
    (hpass : ∃ j ≤ n, 1 < (line t a j).eval T) : 0 < kinksUpTo n t a T := by
  classical
  let L := line t a
  have he (i : ℕ) (u : ℝ) : (L i).eval u = (L i).eval 0 + (L i).b * u := by unfold Line.eval; ring
  have hstart {i : ℕ} (hi : i ≤ n) (hz : i ≠ 0) : (L i).eval 0 < 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hh := eval_succ_lt_env (ht.2.2 (k + 1) (by omega) hi) (t_nonneg ht (by omega) hi)
    have henv := env_eq_of_le ht (Nat.zero_le k) (Nat.le_of_succ_le hi) (s := 0) (fun hn => ht.1 hn)
    simpa only [henv, env_zero, line_zero, Line.eval, zero_mul, add_zero] using hh
  let S := (Finset.range (n + 1)).filter fun j => j ≠ 0 ∧ 1 ≤ (L j).eval T
  obtain ⟨j, hjn, hj⟩ := hpass
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjn),
    fun hh => by subst j; simp [line_zero, Line.eval] at hj, hj.le⟩⟩
  let root (j : ℕ) := (1 - (L j).eval 0) / (L j).b
  have hpos (i : ℕ) (hi : i ∈ S) : 0 < (L i).b := by
    obtain ⟨hin, hi0, hh⟩ := mem_filter.mp hi
    by_contra! hle
    linarith [he i T, hstart (Nat.le_of_lt_succ (mem_range.mp hin)) hi0,
      mul_nonpos_of_nonpos_of_nonneg hle hT.le]
  obtain ⟨p, hp, hmin⟩ := exists_min_image S root hS
  have hp' := mem_filter.mp hp
  have hpn : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp'.1)
  have hr0 : 0 < root p := div_pos (sub_pos.mpr (hstart hpn hp'.2.1)) (hpos p hp)
  have hroot : (L p).eval (root p) = 1 := by rw [he]; simp [root, mul_div_cancel₀ _ (hpos p hp).ne']
  have hpt : root p ≤ T := (div_le_iff₀ (hpos p hp)).mpr (by linarith [he p T, hp'.2.2])
  have henv : env L n (root p) = 1 := by
    refine le_antisymm (env_le_of_forall L fun i hi => ?_) ?_
    · by_cases h0 : i = 0
      · subst i; simp [L, line_zero, Line.eval]
      · by_contra! hbig
        have hb : 0 < (L i).b := by
          by_contra! hneg
          linarith [he i (root p), hstart hi h0, mul_nonpos_of_nonpos_of_nonneg hneg hr0.le]
        have hhi : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), h0, by
          linarith [he i T, he i (root p), mul_nonneg hb.le (sub_nonneg.mpr hpt)]⟩
        have hh := (le_div_iff₀ hb).mp (hmin i hhi)
        linarith [he i (root p)]
    · exact hroot ▸ eval_le_env L hpn (root p)
  have h0top : 0 ∈ tops L n (root p) :=
    mem_tops.mpr ⟨Nat.zero_le _, by simp [L, henv, line_zero, Line.eval]⟩
  have hptop : p ∈ tops L n (root p) := mem_tops.mpr ⟨hpn, hroot.trans henv.symm⟩
  have hc : IsResidentChangeTime n t a (root p) := ((continuedLines_representation ht).2.1 _).mpr
    ⟨hr0, (envLeftSlope_le h0top).trans_lt ((hpos p hp).trans_le (le_envSlope hptop))⟩
  have hh : height n t a 0 (root p) = 1 := by
    rw [height_eq_clHeight ht (Nat.zero_le n) hr0.le]
    change (if root p < birth t 0 then _
      else max 0 ((L 0).eval (root p) - env L n (root p) + 1)) = _
    simp [birth, hr0.le.not_gt, (mem_tops.mp h0top).2]
  have hp0 : 0 < height n t a 0 (root p) := hh.trans_gt zero_lt_one
  have hw : 0 < kinkWeight n t a (root p) := Finset.card_pos.mpr ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.zero_lt_succ _), hp0, leftSlope_ne_slope ht hc (Nat.zero_le n) hp0⟩⟩
  rw [kinks_clock_sum ht]
  exact hw.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr
    ⟨change_mem_clock ht hc, hc, hpt⟩))

private lemma first_reward_moments [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Iic 0) = 0)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    Integrable (fun ω => (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ)) P ∧
    0 < ∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P := by
  classical
  let H := pitRenewalTime G A 1
  let X := pathInputs G A
  let K (ω : Ω) := pitKinks G A (H ω) ω
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  obtain ⟨c, hc, hcp⟩ := positive_threshold hγ
  let D := 3 / c
  have hD : 0 < D := div_pos (by norm_num) hc
  let p := expMeasure r (Ioi D) * expMeasure r (Ioi D) * γ (Ioi c)
  let q := 1 - p
  have hgpos : 0 < expMeasure r (Ioi D) := (ENNReal.toReal_pos_iff.mp
    ((expMeasure_real_Ioi_of_nonneg (show 0 < (r : ℝ) from hr) hD.le).trans_gt (Real.exp_pos _))).1
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero hgpos.ne' hgpos.ne') hcp.ne'
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  have law := inputs_law hr hG hiG hA hiA hi
  have hev : ∀ᵐ ω ∂P, ∃ k, X ω ∈ block D c k := by
    have h := blocks_frequent _ _ hgpos hcp
    exact (ae_of_ae_map law.aemeasurable (law.map_eq ▸ h)).mono fun _ hx => hx.exists
  have hge := ae_first_epoch_ge_gap hr hγ hG hiG hA hiA hi
  have hgm := PoissonProcess.ae_count_monotone hr hG hiG
  have hg := PoissonProcess.ae_interarrival_pos hr hG
  have ha : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω := by
    rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_lt]
    exact ((hA i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  have hm : AEMeasurable (fun ω => (K ω : ℝ≥0∞)) P := by
    have he := (first_epoch_moments hr hγ hG hiG hA hiA hi).1.aemeasurable
    have hk := (pit_lintegral_kinks_le P hr γ hγ G A hG hiG hA hiA hi).1
    apply measurable_right_observation (H := H)
      (K := fun s ω => (pitKinks G A s ω : ℝ≥0∞)) he (fun q => hk q)
    filter_upwards [hg, ha, hgm, hge] with ω hgω haω hmω h
    obtain ⟨u, hu, heq⟩ := kinks_locally_constant_right hgω haω hmω (h.1.trans_le h.2).le
    exact ⟨u, hu, fun v hv => congrArg Nat.cast (heq v hv)⟩
  let F (k : ℕ) := X ⁻¹' failed D c k
  let V (k : ℕ) := (F k).indicator fun _ => ((27 * (k + 1) ^ 2 : ℕ) : ℝ≥0∞)
  have hF (k : ℕ) : NullMeasurableSet (F k) P := law.aemeasurable.nullMeasurableSet_preimage
    (meas_failed D c k)
  have hmass (k : ℕ) : P (F k) = q ^ k := (law.measure_eq (p := fun x => x ∈ failed D c k)
    (meas_failed D c k)).trans (measure_failed _ _ _ _ k)
  have hbound : ∀ᵐ ω ∂P, (K ω : ℝ≥0∞) ≤ ∑' k, V k ω := by
    filter_upwards [hev, hg, ha, hge, hgm] with ω hw hgω haω hgeω hmω
    let k := Nat.find hw
    obtain ⟨h₁, h₂, h₃⟩ := (Nat.find_spec hw : X ω ∈ block D c k)
    have hfast : 3 ≤ A (2 * k + 1) ω * D :=
      (show 3 = c * D from (mul_div_cancel₀ _ hc.ne').symm).le.trans
      (mul_le_mul_of_nonneg_right h₃.le hD.le)
    have he := (epoch_bounds_from_block hgω haω hD h₁ h₂ hfast).2
    have hnext : H ω < pitBirth G ω ((2 * k + 1) + 1) := he.trans_lt
      ((add_lt_add_right h₂ _).trans_eq (PoissonProcess.arrivalTime_succ _ _ _).symm)
    have hmono : StrictMono (pitBirth G ω) := PoissonProcess.arrivalTime_strictMono hgω
    let n := pitCount G (H ω) ω
    have hn : n < 2 * k + 2 := hmono.lt_iff_lt.mp
      ((birth_interval hgω hmω (hgeω.1.trans_le hgeω.2).le).1.trans_lt hnext)
    have ht : IsOrderedInput n (pitBirth G ω) (fun i => A i ω) :=
      pitBirth_isOrdered hgω haω n
    have hK : K ω ≤ 27 * (k + 1) ^ 2 := (kinks_cap ht (H ω)).trans (by
      unfold fuel
      have h1 : 3 * n + 2 + 1 ≤ 6 * (k + 1) := by omega
      have h2 : n + 1 ≤ 2 * (k + 1) := by omega
      exact (Nat.mul_le_mul h1 h2).trans (by nlinarith))
    have hf : ω ∈ F k := Set.mem_iInter₂.mpr fun j hj => Nat.find_min hw (mem_range.mp hj)
    apply le_trans _ (le_tsum (V · ω) k)
    simpa only [V, Set.indicator_of_mem hf] using Nat.cast_le (α := ℝ≥0∞).mpr hK
  have hI : Integrable (fun ω => (K ω : ℝ)) P := by
    suffices h : (∫⁻ ω, (K ω : ℝ≥0∞) ∂P) ≠ ∞ by
      simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hm h
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae hbound)
    rw [lintegral_tsum (fun k => aemeasurable_const.indicator₀ (hF k) : ∀ k, AEMeasurable (V k) P)]
    simp only [lintegral_indicator_const₀ (hF _), hmass]; exact square_geometric_finite hq
  have hkp : ∀ᵐ ω ∂P, 0 < K ω := by
    filter_upwards [hg, ha, hge, hgm] with ω hgω haω hgeω hmω
    let t := pitBirth G ω
    let e := H ω
    let a := (A · ω)
    have he : 0 < e := hgeω.1.trans_le hgeω.2
    have ho := PoissonProcess.arrivalTime_strictMono hgω
    obtain ⟨n, _, _, hn, hd, hr⟩ := first_success hgω haω hmω he
    have ht : IsOrderedInput n t a :=
      pitBirth_isOrdered hgω haω n
    have htn := (birth_interval hgω hmω he.le).1
    change t (pitCount G e ω) ≤ e at htn
    change pitCount G e ω = n at hn
    rw [hn] at htn
    have hb (i : ℕ) (hi : i ≤ n) : birth t i ≤ e := by
      by_cases hi0 : i = 0
      · simp [hi0, birth, he.le]
      · rw [birth, ite_eq_right hi0]; exact (ho.monotone hi).trans htn
    obtain ⟨j, hj, hj0, hs⟩ := (renewal_iff_separated ht he hb).mp (hd ▸ hr)
    change 0 < kinksUpTo (pitCount G e ω) t a e
    rw [hn]; apply positive_reward ht he
    have hlead := hs 0 (Nat.zero_le n) hj0.symm
    simp only [line_zero, Line.eval, zero_mul, add_zero] at hlead
    exact ⟨j, hj, by unfold Line.eval; linarith only [hlead]⟩
  refine ⟨hI, (integral_pos_iff_support_of_nonneg (fun ω => Nat.cast_nonneg (K ω)) hI).mpr ?_⟩
  have heq : Function.support (fun ω => (K ω : ℝ)) =ᵐ[P] Set.univ := hkp.mono fun ω hp => by
    simp [Function.mem_support, hp.ne']
  rw [measure_congr heq, measure_univ]; exact zero_lt_one

private lemma prefix_tops {n m : ℕ} (hn : n ≤ m) (t a : ℕ → ℝ) {u : ℝ}
    (hb : ∀ i, n < i → i ≤ m → u < t i) (ha : ∀ i, 0 < a i) :
    tops (line t a) m u = tops (line t a) n u := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [tops_succ_of_lt (line t a) (eval_succ_lt_env (ha (k + 1)) (hb _ (by omega) le_rfl).le)]
    exact ih fun i h₁ h₂ => hb i h₁ (Nat.le_succ_of_le h₂)

private lemma kinks_prefix {n m : ℕ} (hn : n ≤ m) {T : ℝ} (t a : ℕ → ℝ)
    (htn : IsOrderedInput n t a) (htm : IsOrderedInput m t a) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, n < i → i ≤ m → T < t i) : kinksUpTo m t a T = kinksUpTo n t a T := by
  classical
  have htop {s : ℝ} (hs : s ≤ T) := prefix_tops hn t a (fun i h₁ h₂ => hs.trans_lt (hb i h₁ h₂)) ha
  have hc {s : ℝ} (hs : s ≤ T) : IsResidentChangeTime m t a s ↔ IsResidentChangeTime n t a s := by
    rw [(continuedLines_representation htm).2.1, (continuedLines_representation htn).2.1]
    unfold envLeftSlope envSlope; simp only [htop hs]
  let Z := {s | IsResidentChangeTime n t a s ∧ s ≤ T}
  have he : {s | IsResidentChangeTime m t a s ∧ s ≤ T} = Z := by
    ext s; exact and_congr_left hc
  change ∑ᶠ s ∈ {s | IsResidentChangeTime m t a s ∧ s ≤ T}, kinkWeight m t a s =
    ∑ᶠ s ∈ Z, kinkWeight n t a s
  rw [he]
  refine finsum_congr fun s => finsum_congr fun (hs : s ∈ Z) => ?_
  have hpos := (((continuedLines_representation htn).2.1 s).mp hs.1).1
  have henv : env (line t a) m s = env (line t a) n s := env_eq_of_le htm hn le_rfl
    (fun h => hs.2.trans (hb _ (Nat.lt_succ_self _) h).le)
  have hh (i : ℕ) (hi : i ≤ n) : height m t a i s = height n t a i s := by
    rw [height_eq_clHeight htm (hi.trans hn) hpos.le, height_eq_clHeight htn hi hpos.le]
    simp [clHeight, henv]
  unfold kinkWeight; congr 1; ext i
  simp only [mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨him, hp, _⟩
    have hin : i ≤ n := by
      by_contra! hi
      rw [height_eq_clHeight htm him hpos.le, clHeight, ite_eq_left (show s < birth t i by
        simp [birth, Nat.ne_zero_of_lt hi, hs.2.trans_lt (hb i hi him)])] at hp
      exact hp.false
    rw [hh i hin] at hp
    exact ⟨hin, hp, leftSlope_ne_slope htn hs.1 hin hp⟩
  · rintro ⟨hin, hp, _⟩
    rw [← hh i hin] at hp
    exact ⟨hin.trans hn, hp, leftSlope_ne_slope htm ((hc hs.2).mpr hs.1) (hin.trans hn) hp⟩

omit [MeasurableSpace Ω] in
private lemma kinks_mono (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω)
    (hm : Monotone fun t => PoissonProcess.count G t ω) :
    MonotoneOn (fun T => pitKinks G A T ω) (Ici 0) := by
  classical
  intro T hT S _ hTS
  let n := pitCount G T ω
  let m := pitCount G S ω
  let t := pitBirth G ω
  let a := fun i => A i ω
  have ht : StrictMono t := PoissonProcess.arrivalTime_strictMono hg
  have ho (k : ℕ) : IsOrderedInput k t a :=
    pitBirth_isOrdered hg ha k
  have hn : n ≤ m := hm (Real.toNNReal_mono hTS)
  have hgap := (birth_interval hg hm hT).2
  change kinksUpTo n t a T ≤ kinksUpTo m t a S
  rw [← kinks_prefix hn t a (ho n) (ho m) ha (fun i h _ => hgap.trans_le (ht.monotone h)),
    kinks_clock_sum (ho m), kinks_clock_sum (ho m)]
  apply Finset.sum_le_sum_of_subset
  intro s hs
  have h := mem_filter.mp hs
  exact mem_filter.mpr ⟨h.1, h.2.1, h.2.2.trans hTS⟩

-- The count from the renewal library brackets each nonnegative time when the epochs diverge.
omit [MeasurableSpace Ω] in
private lemma bracket {B : ℕ → Ω → ℝ} (hn : ∀ i, 0 ≤ B i ω)
    (hd : Tendsto (fun n => PoissonProcess.arrivalTime B n ω) atTop atTop) (s : ℝ≥0) :
    let n := PoissonProcess.count B s ω
    PoissonProcess.arrivalTime B n ω ≤ s ∧ s < PoissonProcess.arrivalTime B (n + 1) ω := by
  obtain ⟨k, _, hk⟩ := hd.exists_le_lt_succ (a := 0) (x := (s : ℝ)) (by simp)
  dsimp only
  rwa [PoissonProcess.count_of_gap B s ω hn k hk]

private lemma kink_rate_of_iid [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Iic 0) = 0)
    (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hiG : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hiA : iIndepFun A P)
    (hi : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P)
    (hind : iIndepFun (pitCycle G A) P)
    (hid : ∀ n, IdentDistrib (pitCycle G A n) (pitCycle G A 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun T => (pitKinks G A T ω : ℝ) / T) atTop
      (𝓝 ((∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P)
        / ∫ ω, pitRenewalTime G A 1 ω ∂P)) := by
  classical
  let E := pitRenewalTime G A
  let K (t : ℝ) (ω : Ω) := (pitKinks G A t ω : ℝ)
  let C (k : ℕ) (ω : Ω) := K (E k ω) ω
  let d (k : ℕ) (ω : Ω) := (pitCycle G A k ω).1
  let R (k : ℕ) (ω : Ω) := (pitCycle G A k ω).2
  have hg := PoissonProcess.ae_interarrival_pos hr hG
  have hzero : C 0 =ᵐ[P] 0 := by
    filter_upwards [hg] with ω hgω
    have hcount : pitCount G 0 ω = 0 := count_in_gap (fun i => (hgω i).le) le_rfl (k := 0)
      ⟨(PoissonProcess.arrivalTime_zero G ω).le,
        by simpa [pitBirth, PoissonProcess.arrivalTime] using hgω 0⟩
    change (pitKinks G A 0 ω : ℝ) = 0
    simp [pitKinks, hcount, kinksUpTo, IsResidentChangeTime]
  have d0 (ω : Ω) : d 0 ω = E 1 ω := sub_zero _
  have R0 : R 0 =ᵐ[P] C 1 := hzero.mono fun ω h => sub_eq_self.mpr h
  have hgapid (k : ℕ) : IdentDistrib (d k) (d 0) P P := (hid k).comp measurable_fst
  have hpos := (ae_first_epoch_ge_gap hr hγ hG hiG hA hiA hi).mono fun _ h => h.1.trans_le h.2
  have hdpos (k : ℕ) : ∀ᵐ ω ∂P, 0 < d k ω := (hgapid k).symm.ae_snd measurableSet_Ioi
    (hpos.mono fun ω h => (d0 ω).symm ▸ h)
  let dm (k : ℕ) := (hgapid k).aemeasurable_fst
  let b (k : ℕ) (ω : Ω) := max 0 ((dm k).mk (d k) ω)
  have hmb (k : ℕ) : Measurable (b k) := measurable_const.max (dm k).measurable_mk
  have hdb (k : ℕ) : d k =ᵐ[P] b k := by
    filter_upwards [(dm k).ae_eq_mk, hdpos k] with ω h h'
    simp [b, ← h, h'.le]
  have hpair (k : ℕ) : pitCycle G A k =ᵐ[P] fun ω => (b k ω, R k ω) := (hdb k).mono
    fun ω h => Prod.ext h rfl
  have hpairid (k : ℕ) := IdentDistrib.of_ae_eq (hid k).aemeasurable_fst (hpair k)
  have hbp : ∀ᵐ ω ∂P, 0 < b 0 ω := by
    filter_upwards [hdb 0, hdpos 0] with ω he hp using he ▸ hp
  let p : RenewalProcess P := {
    gap := b, measurable_gap := hmb, gap_nonneg := fun i ω => le_max_left ..
    indep_gap := (hind.comp _ (fun _ => measurable_fst)).congr hdb
    identDistrib_gap := fun k =>
      ((hpairid k).symm.trans ((hid k).trans (hpairid 0))).comp measurable_fst
    measure_gap_pos := by
      have h := (ae_iff_measure_eq
        (measurableSet_lt measurable_const (hmb 0)).nullMeasurableSet).mp hbp
      rw [h, measure_univ]; exact zero_lt_one }
  have hb0 : p.gap 0 =ᵐ[P] E 1 := (hdb 0).symm.trans (ae_of_all _ d0)
  have hE := (first_epoch_moments hr hγ hG hiG hA hiA hi).1
  have hR := (first_reward_moments hr hγ hG hiG hA hiA hi).1
  let N (t : ℝ≥0) := PoissonProcess.count p.gap t
  let l (t : ℝ≥0) (ω : Ω) := K t ω - C (N t ω) ω
  have htime : ∀ᵐ ω ∂P, ∀ n, PoissonProcess.arrivalTime p.gap n ω = E n ω := by
    filter_upwards [ae_all_iff.mpr hdb] with ω hd n
    induction n with
    | zero => exact PoissonProcess.arrivalTime_zero _ _
    | succ k ih =>
      rw [PoissonProcess.arrivalTime_succ, ih]; change _ + b k ω = _
      rw [← hd]; exact add_sub_cancel _ _
  have hsl := p.ae_tendsto_reward_div
    (p.isPositiveRecurrent_iff_integrable.mpr (hE.congr hb0.symm)) R
    (hind.congr hpair) (fun k => (hpairid k).symm.trans ((hid k).trans (hpairid 0)))
      (hR.congr R0.symm) l
  have ha : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω := by
    rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_lt]
    exact ((hA i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  have hpart : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |l t ω| ≤ |R (N t ω) ω| := by
    filter_upwards [htime, p.ae_tendsto_arrivalTime, hg, ha,
      PoissonProcess.ae_count_monotone hr hG hiG]
      with ω hEω hd hgω haω hmω t
    let k := N t ω
    have h := bracket (fun i => p.gap_nonneg i ω) hd t
    change PoissonProcess.arrivalTime p.gap k ω ≤ t
      ∧ (t : ℝ) < PoissonProcess.arrivalTime p.gap (k + 1) ω at h
    simp only [hEω] at h
    have hnonneg : 0 ≤ E k ω := hEω k ▸ Finset.sum_nonneg fun i _ => p.gap_nonneg i ω
    have hm := kinks_mono hgω haω hmω
    have h1 : C k ω ≤ K t ω := Nat.cast_le.mpr (hm hnonneg t.coe_nonneg h.1)
    have h2 : K t ω ≤ C (k + 1) ω :=
      Nat.cast_le.mpr (hm t.coe_nonneg (t.coe_nonneg.trans h.2.le) h.2.le)
    change |K t ω - C k ω| ≤ |C (k + 1) ω - C k ω|
    rwa [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2)),
      sub_le_sub_iff_right]
  have ht := (hsl hpart).1
  rw [integral_congr_ae hb0, integral_congr_ae R0] at ht
  filter_upwards [ht, hzero] with ω htω h0
  refine (htω.comp Real.tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t htn
  change ((∑ i ∈ range (N t.toNNReal ω), (C (i + 1) ω - C i ω)) +
    (K t.toNNReal ω - C (N t.toNNReal ω) ω)) / ↑t.toNNReal = K t ω / t
  rw [Finset.sum_range_sub (fun i => C i ω), show C 0 ω = 0 from h0, sub_zero, add_sub_cancel,
    Real.coe_toNNReal t htn]

end FirstCycle

-- Remove extinct lines and translate the surviving line to the initial resident.
section Rebase

open Domains.Biology.PopulationGenetics.InteractingTrajectories
open Finset

private def liftBirth (n r : ℕ) : ℕ → ℕ
  | 0 => r
  | j + 1 => n + (j + 1)

private lemma lift_strict {n r : ℕ} (hr : r ≤ n) : StrictMono (liftBirth n r) := by
  apply strictMono_nat_of_lt_succ
  rintro (i|i) <;> simp [liftBirth]; omega

private lemma lift_le {n r i k : ℕ} (hr : r ≤ n) (hi : i ≤ k) : liftBirth n r i ≤ n + k := by
  cases i <;> simp only [liftBirth] <;> omega

private lemma cover_lift {n r k i : ℕ} (hi : i ≤ n + k) :
    (i ≤ n ∧ i ≠ r) ∨ ∃ j ≤ k, liftBirth n r j = i := by
  by_cases h : i ≤ n
  · by_cases he : i = r
    · exact Or.inr ⟨0, Nat.zero_le _, he.symm⟩
    · exact Or.inl ⟨h, he⟩
  · exact Or.inr ⟨(i - n - 1) + 1, by omega, by simp only [liftBirth]; omega⟩

private structure Frame (L M : ℕ → Line) (n r k : ℕ) (s v b d : ℝ) : Prop where
  resident : r ≤ n
  below : ∀ i ≤ n, i ≠ r → (L i).eval s + 1 ≤ (L r).eval s
  eval : ∀ j ≤ k, (L (liftBirth n r j)).eval s = b + (M j).eval v
  slope : ∀ j ≤ k, (L (liftBirth n r j)).b = d + (M j).b

variable {L M : ℕ → Line} {n r k : ℕ} {s v b d : ℝ}

private lemma Frame.envelope (h : Frame L M n r k s v b d) : env L (n + k) s = b + env M k v := by
  have hup (j : ℕ) (hj : j ≤ k) : (L (liftBirth n r j)).eval s ≤ b + env M k v := by
    rw [h.eval _ hj]; exact add_le_add_right (eval_le_env M hj v) b
  apply le_antisymm (env_le_of_forall L (fun i hi => ?_))
  · obtain ⟨j, hj, he, -⟩ := exists_top M k v
    rw [← he, ← h.eval _ hj]; exact eval_le_env _ (lift_le h.resident hj) s
  · rcases cover_lift (r := r) hi with ⟨hi, hn⟩ | ⟨j, hj, rfl⟩
    · have := h.below i hi hn
      have h0 : (L r).eval s ≤ b + env M k v := hup 0 (Nat.zero_le _)
      linarith
    · exact hup j hj

private lemma Frame.top_iff (h : Frame L M n r k s v b d) {j : ℕ} (hj : j ≤ k) :
    liftBirth n r j ∈ tops L (n + k) s ↔ j ∈ tops M k v := by
  simp only [mem_tops, lift_le h.resident hj, hj, true_and, h.eval j hj, h.envelope, add_right_inj]

private lemma Frame.lift_of_top (h : Frame L M n r k s v b d) {i : ℕ} (hi : i ∈ tops L (n + k) s) :
    ∃ j ∈ tops M k v, liftBirth n r j = i := by
  rcases cover_lift (r := r) (mem_tops.mp hi).1 with ⟨hi', hn⟩ | ⟨j, hj, rfl⟩
  · have h₁ := h.below i hi' hn
    have h₂ := eval_le_env L (Nat.le_trans h.resident (Nat.le_add_right n k)) s
    rw [(mem_tops.mp hi).2] at h₁
    linarith
  · exact ⟨j, (h.top_iff hj).mp hi, rfl⟩

private lemma Frame.rightSlope (h : Frame L M n r k s v b d) :
    envSlope L (n + k) s = d + envSlope M k v := by
  obtain ⟨i, hi, hei, hsi⟩ := exists_top L (n + k) s
  obtain ⟨j, hj, rfl⟩ := h.lift_of_top (mem_tops.mpr ⟨hi, hei⟩)
  obtain ⟨p, hp, hep, hsp⟩ := exists_top M k v
  apply le_antisymm
  · rw [← hsi, h.slope _ (mem_tops.mp hj).1]; exact add_le_add_right (le_envSlope hj) d
  · rw [← hsp, ← h.slope _ hp]; exact le_envSlope ((h.top_iff hp).mpr (mem_tops.mpr ⟨hp, hep⟩))

private lemma Frame.leftSlope (h : Frame L M n r k s v b d) :
    envLeftSlope L (n + k) s = d + envLeftSlope M k v := by
  obtain ⟨i, hi, hei⟩ := Finset.exists_mem_eq_inf' (tops_nonempty L (n + k) s) (fun i => (L i).b)
  obtain ⟨p, hp, hep⟩ := Finset.exists_mem_eq_inf' (tops_nonempty M k v) (fun i => (M i).b)
  obtain ⟨j, hj, rfl⟩ := h.lift_of_top hi
  change envLeftSlope L (n + k) s = _ at hei
  change envLeftSlope M k v = _ at hep
  apply le_antisymm
  · rw [hep, ← h.slope _ (mem_tops.mp hp).1]
    exact envLeftSlope_le ((h.top_iff (mem_tops.mp hp).1).mpr hp)
  · rw [hei, h.slope _ (mem_tops.mp hj).1]; exact add_le_add_right (envLeftSlope_le hj) d

private def later (t : ℕ → ℝ) (n : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => t (n + (j + 1)) - e
private def marks (a : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => a 0
  | j + 1 => a (n + (j + 1))

-- In the fresh run the surviving line is horizontal at one. Adding back the
-- survivor's affine displacement recovers the old line of every new birth.
private lemma rebase_frame (t a : ℕ → ℝ) {e : ℝ} (hr : r ≤ n)
    (hlater : ∀ i > n, e ≤ t i)
    (hdead : ∀ i ≤ n, i ≠ r → ∀ u ≥ e, (line t a i).eval u + 1 ≤ (line t a r).eval u)
    (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Frame (line t a) (line (later t n e) (marks a n)) n r k (e + v) v
      ((line t a r).eval (e + v) - 1) (line t a r).b := by
  let L := line t a
  let M := line (later t n e) (marks a n)
  let z := L r
  have hd (u) (hu : 0 ≤ u) (i : ℕ) (hi : i ≤ n) (h : i ≠ r) :=
    hdead i hi h (e + u) (le_add_of_nonneg_right hu)
  have hline (j : ℕ) : (L (liftBirth n r j)).b = z.b + (M j).b ∧
      ∀ u : ℝ, (L (liftBirth n r j)).eval (e + u) = z.eval (e + u) - 1 + (M j).eval u := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simp [L, z, M, liftBirth, line_zero, Line.eval]
      | succ j =>
        let b := t (n + (j + 1)) - e
        have hb : 0 ≤ b := sub_nonneg.mpr (hlater _ (by omega))
        have hs : e + b = t (n + j + 1) := by dsimp [b]; rw [Nat.add_assoc]; ring
        have hF : Frame L M n r j (e + b) b (z.eval (e + b) - 1) z.b :=
          ⟨hr, hd b hb, fun i hi => (ih i (by omega)).2 b, fun i hi => (ih i (by omega)).1⟩
        have hLo : L (liftBirth n r (j + 1)) = ⟨e + b, env L (n + j) (e + b) - 1,
            envSlope L (n + j) (e + b) + a (n + (j + 1))⟩ := by
          simp only [L, liftBirth, hs, ← Nat.add_assoc]; exact line_succ t a (n + j)
        have hMo : M (j + 1) = ⟨b, env M j b - 1, envSlope M j b + a (n + (j + 1))⟩ :=
          line_succ (later t n e) (marks a n) j
        rw [hLo, hMo, hF.envelope, hF.rightSlope]
        constructor
        · dsimp; ring
        · intro u; unfold Line.eval; ring
  exact ⟨hr, hd v hv, fun j _ => (hline j).2 v, fun j _ => (hline j).1⟩

private lemma Frame.residentIndex (h : Frame L M n r k s v b d) :
    topIndex L (n + k) s = liftBirth n r (topIndex M k v) := by
  classical
  let S (L : ℕ → Line) (n : ℕ) (s : ℝ) := (tops L n s).filter fun i => (L i).b = envSlope L n s
  have mine (L : ℕ → Line) (m : ℕ) (u : ℝ) {i : ℕ} (hi : i ∈ S L m u) : topIndex L m u ≤ i :=
    Finset.min'_le _ _ hi
  have htop := topIndex_mem L (n + k) s
  obtain ⟨j, hj, he⟩ := h.lift_of_top htop.1
  have hsj : (M j).b = envSlope M k v := by
    have hz := htop.2; rw [← he, h.slope _ (mem_tops.mp hj).1, h.rightSlope] at hz; linarith
  have hnew := topIndex_mem M k v
  have hsn := h.slope _ (mem_tops.mp hnew.1).1
  rw [he.symm]
  apply le_antisymm
  · rw [he]
    exact mine L (n + k) s (mem_filter.mpr ⟨(h.top_iff (mem_tops.mp hnew.1).1).mpr hnew.1,
      hsn.trans ((congrArg (d + ·) hnew.2).trans h.rightSlope.symm)⟩)
  · exact (lift_strict h.resident).monotone (mine M k v (mem_filter.mpr ⟨hj, hsj⟩))

section Transfer

variable {t a : ℕ → ℝ} {e v : ℝ} {n r k : ℕ}
  (h : Frame (line t a) (line (later t n e) (marks a n)) n r k (e + v) v
    ((line t a r).eval (e + v) - 1) (line t a r).b)
  (ho : IsOrderedInput (n + k) t a) (hn : IsOrderedInput k (later t n e) (marks a n))
  (hb : ∀ i ≤ n, birth t i ≤ e) (he : 0 ≤ e) (hv : 0 ≤ v)

include h ho hn hb he hv in
private lemma rebased_height {j : ℕ} (hj : j ≤ k) :
    height (n + k) t a (liftBirth n r j) (e + v) = height k (later t n e) (marks a n) j v := by
  rw [height_eq_clHeight ho (lift_le h.resident hj) (add_nonneg he hv), height_eq_clHeight hn hj hv]
  unfold clHeight
  have heq : e + v < birth t (liftBirth n r j) ↔ v < birth (later t n e) j := by
    cases j with
    | zero =>
      exact iff_of_false (not_lt_of_ge ((hb r h.resident).trans (le_add_of_nonneg_right hv)))
        (by simp [birth, hv.not_gt])
    | succ j =>
      have hi : n + (j + 1) ≠ 0 := by omega
      simp only [liftBirth, birth, hi, Nat.succ_ne_zero, ite_false, later]
      constructor <;> intro hh <;> linarith
  by_cases hbefore : v < birth (later t n e) j
  · simp only [ite_eq_left hbefore, ite_eq_left (heq.mpr hbefore)]
  · rw [ite_eq_right hbefore, ite_eq_right (mt heq.mp hbefore), h.envelope, h.eval _ hj]
    congr 1; ring

include h ho hb he hv in
private lemma old_height_zero {i : ℕ} (hi : i ≤ n) (hi' : i ≠ r) :
    height (n + k) t a i (e + v) = 0 := by
  rw [height_eq_clHeight ho (hi.trans (Nat.le_add_right n k)) (add_nonneg he hv), clHeight,
    ite_eq_right (not_lt_of_ge ((hb i hi).trans (le_add_of_nonneg_right hv)))]
  apply max_eq_left
  linarith [h.below i hi hi',
    eval_le_env (line t a) (h.resident.trans (Nat.le_add_right n k)) (e + v)]

include h ho hn in
private lemma new_change (hvp : 0 < v) (hes : 0 < e + v) :
    IsResidentChangeTime (n + k) t a (e + v) ↔
      IsResidentChangeTime k (later t n e) (marks a n) v := by
  rw [(continuedLines_representation ho).2.1, (continuedLines_representation hn).2.1,
    and_iff_right hes, and_iff_right hvp, h.leftSlope, h.rightSlope, add_lt_add_iff_left]

include h ho hn in
private lemma new_resident (hvp : 0 < v) (hes : 0 < e + v) : residentType (n + k) t a (e + v) =
    liftBirth n r (residentType k (later t n e) (marks a n) v) := by
  rw [residentType_eq_topIndex ho hes, residentType_eq_topIndex hn hvp, h.residentIndex]

include h ho hn hb he hv in
private lemma new_renewal {q : ℕ} (hvp : 0 < v) :
    IsRenewalAt (n + k) t a (liftBirth n r q) (e + v) ↔
      IsRenewalAt k (later t n e) (marks a n) q v := by
  unfold IsRenewalAt
  rw [new_resident h ho hn hvp (add_pos_of_nonneg_of_pos he hvp),
    (lift_strict h.resident).injective.ne_iff]
  apply and_congr_right; intro _
  constructor
  · intro hall i hi hneq
    rw [← rebased_height h ho hn hb he hv hi]
    exact hall _ (lift_le h.resident hi) ((lift_strict h.resident).injective.ne hneq)
  · intro hall i hi hneq
    rcases cover_lift (r := r) hi with ⟨hi, hother⟩ | ⟨j, hj, rfl⟩
    · exact old_height_zero h ho hb he hv hi hother
    · rw [rebased_height h ho hn hb he hv hj]
      exact hall j hj (fun h' => hneq (congrArg _ h'))

end Transfer

private noncomputable def afterGap {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (e : ℝ) : ℕ → Ω → ℝ
  | 0, ω => pitBirth G ω (n + 1) - e
  | j + 1, ω => G (n + (j + 1)) ω

private def afterMark {Ω : Type*} (A : ℕ → Ω → ℝ) (n : ℕ) (j : ℕ) (ω : Ω) := marks (A · ω) n j

private lemma after_birth {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (e : ℝ) (ω : Ω) :
    pitBirth (afterGap G n e) ω = later (pitBirth G ω) n e := by
  funext k
  induction k with
  | zero => exact ProbabilityTheory.PoissonProcess.arrivalTime_zero _ _
  | succ k ih =>
    change ProbabilityTheory.PoissonProcess.arrivalTime _ (k + 1) ω = _
    rw [ProbabilityTheory.PoissonProcess.arrivalTime_succ, ← pitBirth, ih]
    cases k with
    | zero => simp [later, afterGap]
    | succ k =>
      change pitBirth G ω (n + (k + 1)) - e + G (n + (k + 1)) ω
        = pitBirth G ω (n + ((k + 1) + 1)) - e
      rw [← Nat.add_assoc n (k + 1) 1]; unfold pitBirth
      rw [ProbabilityTheory.PoissonProcess.arrivalTime_succ]; ring

open ProbabilityTheory
open scoped NNReal

private lemma after_count {Ω : Type*} {G : ℕ → Ω → ℝ} {ω : Ω}
    (hg : ∀ i, 0 < G i ω) (hm : Monotone fun t => PoissonProcess.count G t ω)
    {n : ℕ} {e v : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v)
      (hl : pitBirth G ω n ≤ e) (hu : e < pitBirth G ω (n + 1)) :
    pitCount G (e + v) ω = n + pitCount (afterGap G n e) v ω := by
  let t := pitBirth G ω
  let m := pitCount G (e + v) ω
  have hpos : 0 ≤ e + v := add_nonneg he hv
  have hbefore : t m ≤ e + v := by
    have h := @(PoissonProcess.isLeast_count_arrivalTime hg m).2 (e + v).toNNReal (le_refl m)
    change t m ≤ ((e + v).toNNReal : ℝ) at h; rwa [Real.coe_toNNReal _ hpos] at h
  have hafter : e + v < t (m + 1) := by
    by_contra! hge
    have h := (PoissonProcess.isLeast_count_arrivalTime hg (m + 1)).1.trans
      (hm (b := (e + v).toNNReal)
      (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hpos]; exact hge)))
    exact (Nat.not_succ_le_self m) h
  have hnm : n ≤ m := by
    by_contra! h
    have := (PoissonProcess.arrivalTime_strictMono hg).monotone (Nat.succ_le_of_lt h)
    change t (m + 1) ≤ t n at this; change t n ≤ e at hl; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
  have hnew : pitCount (afterGap G n e) v ω = k := by
    apply PoissonProcess.count_of_gap
    · rintro (_|i)
      · exact sub_nonneg.mpr hu.le
      · exact (hg _).le
    · change pitBirth (afterGap G n e) ω k ≤ (v.toNNReal : ℝ)
      ∧ _ < pitBirth (afterGap G n e) ω (k + 1)
      rw [after_birth, Real.coe_toNNReal _ hv]; change later t n e k ≤ v ∧ v < t (n + (k + 1)) - e
      constructor
      · cases k with
        | zero => exact hv
        | succ j => change t (n + (j + 1)) - e ≤ v; rw [← hk]; linarith
      · rw [← Nat.add_assoc, ← hk]; linarith
  rw [hnew]; exact hk

end Rebase

-- Integrate the residual gap and iterate the independent restart.
section Regeneration

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private lemma exp_tail_all {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (expMeasure r).real (Ioi u) = Real.exp (-(r * max 0 u)) := by
  have hμ := isProbabilityMeasure_expMeasure hr
  rcases le_or_gt 0 u with h | h
  · simpa only [max_eq_right h] using expMeasure_real_Ioi_of_nonneg hr h
  · rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq hr, ite_eq_right h.not_ge, max_eq_left h.le]; simp

-- Restricting an exponential gap to survival, then subtracting the elapsed time,
-- leaves its original law scaled by the survival probability.
private lemma residual_measure {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    ((expMeasure r).restrict (Ioi w)).map (fun x => x - w) =
      expMeasure r (Ioi w) • expMeasure r := by
  let μ := expMeasure r
  have hμ := isProbabilityMeasure_expMeasure hr
  let ν := (μ.restrict (Ioi w)).map (fun x => x - w)
  have sm : Measurable (fun x : ℝ => x - w) := measurable_id.sub_const w
  have whole : ν univ = μ (Ioi w) := by simp [ν, Measure.map_apply sm]
  have tail (y : ℝ) : ν (Ioi y) = μ (Ioi w) * μ (Ioi y) := by
    have he : (fun x : ℝ => x - w) ⁻¹' Ioi y ∩ Ioi w = Ioi (w + max 0 y) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, add_max, add_zero, max_lt_iff]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [show ν (Ioi y) = μ (Ioi (w + max 0 y)) by
      simp only [ν, Measure.map_apply sm measurableSet_Ioi,
        Measure.restrict_apply (sm measurableSet_Ioi), he]]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    change μ.real _ = μ.real _ * μ.real _
    simp only [μ, exp_tail_all hr, max_eq_right (add_nonneg hw (le_max_left ..)), max_eq_right hw,
      ← Real.exp_add]
    congr 1; ring
  change ν = μ (Ioi w) • μ
  apply Measure.ext_of_Iic
  intro y
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), whole, tail,
    smul_apply, smul_eq_mul, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_univ, ENNReal.mul_sub, mul_one]
  exact fun _ _ => measure_ne_top _ _

private lemma residual_section {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) [IsProbabilityMeasure σ]
    {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) {D : Set (ℝ × Y)} (hD : MeasurableSet D) :
    (expMeasure r).prod σ {u | w < u.1 ∧ (u.1 - w, u.2) ∈ D} =
      expMeasure r (Ioi w) * (expMeasure r).prod σ D := by
  have hμ := isProbabilityMeasure_expMeasure hr
  let f (u : ℝ × Y) := (u.1 - w, u.2)
  have hf : Measurable f := (measurable_fst.sub_const w).prodMk measurable_snd
  have he : {u : ℝ × Y | w < u.1 ∧ (u.1 - w, u.2) ∈ D} = f ⁻¹' D ∩ (Ioi w ×ˢ univ) := by
    ext u; simp [f, and_comm]
  rw [he, ← Measure.restrict_apply (hf hD), ← Measure.map_apply hf hD, ← Measure.prod_restrict,
    Measure.restrict_univ]
  change (((expMeasure r).restrict (Ioi w)).prod σ).map (Prod.map (fun x => x - w) id) D = _
  rw [← Measure.map_prod_map (f := fun x : ℝ => x - w) (g := id) _ σ
    (measurable_id.sub_const w) measurable_id, Measure.map_id,
    residual_measure hr hw, Measure.prod_smul_left, smul_apply, smul_eq_mul]

-- Add up the rectangle identities on the disjoint stopping-index cells.
private lemma sum_cells {Ω U Y : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Y)
    (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) (hcover : ∀ᵐ x ∂P, ∃ n, x ∈ F n)
    {C : Ω → U} {Z : Ω → Y} (hC : AEMeasurable C P) (hZ : AEMeasurable Z P)
    (hc : ∀ n B D, MeasurableSet B → MeasurableSet D →
      P (F n ∩ (C ⁻¹' B ∩ Z ⁻¹' D)) = P (F n ∩ (C ⁻¹' B)) * ν D) :
    HasLaw Z ν P ∧ IndepFun C Z P := by
  have split {S : Set Ω} (hs : NullMeasurableSet S P) : P S = ∑' n, P (F n ∩ S) := by
    have he : S =ᵐ[P] ⋃ n, F n ∩ S := hcover.mono fun x hx => by
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right, hx, true_and]
    rw [measure_congr he, measure_iUnion₀
      (fun i j h => ((hd h).mono inter_subset_left inter_subset_left).aedisjoint)
      (fun n => (hF n).nullMeasurableSet.inter hs)]
  have joint B D (hB : MeasurableSet B) (hD : MeasurableSet D) :
      P (C ⁻¹' B ∩ Z ⁻¹' D) = P (C ⁻¹' B) * ν D := by
    rw [split ((hC.nullMeasurableSet_preimage hB).inter (hZ.nullMeasurableSet_preimage hD)),
      split (hC.nullMeasurableSet_preimage hB)]
    simp_rw [hc _ _ _ hB hD]; exact ENNReal.tsum_mul_right
  have hz D (hD : MeasurableSet D) : P (Z ⁻¹' D) = ν D := by
    simpa using joint univ D MeasurableSet.univ hD
  refine ⟨⟨hZ, Measure.ext fun D hD => (Measure.map_apply_of_aemeasurable hZ hD).trans (hz D hD)⟩,
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun B D hB hD => ?_⟩
  rw [hz D hD, joint B D hB hD]

private lemma iid_of_restart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {f : X → X} (hf : MeasurePreserving f P P)
    {c : X → Y} (hc : Measurable c) (hcf : IndepFun c f P) :
    let C (i : ℕ) := c ∘ f^[i]
    iIndepFun C P ∧ ∀ i, IdentDistrib (C i) (C 0) P P := by
  classical
  let C (i : ℕ) := c ∘ f^[i]
  have hC (i : ℕ) : Measurable (C i) := hc.comp (hf.iterate i).measurable
  have hmap (i : ℕ) : P.map (C i) = P.map c := by
    change P.map (c ∘ f^[i]) = P.map c
    rw [← Measure.map_map hc (hf.iterate i).measurable, (hf.iterate i).map_eq]
  have hd i : IdentDistrib (C i) (C 0) P P :=
    ⟨(hC i).aemeasurable, (hC 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have boxes (k : ℕ) (B : ℕ → Set Y) (hB : ∀ i, MeasurableSet (B i)) :
      P (⋂ i ∈ Finset.range k, C i ⁻¹' B i) = ∏ i ∈ Finset.range k, P (c ⁻¹' B i) := by
    induction k generalizing B with
    | zero => simp
    | succ k ih =>
      let S := ⋂ i ∈ Finset.range k, C i ⁻¹' B (i + 1)
      have hs : MeasurableSet S :=
        MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hC i (hB _)
      have he : (⋂ i ∈ Finset.range (k + 1), C i ⁻¹' B i) = c ⁻¹' B 0 ∩ f ⁻¹' S := by
        ext x
        simp only [S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_range]
        constructor
        · intro h
          exact ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i + 1) (by omega)⟩
        · rintro ⟨h₀, h⟩ (_|i) hi
          · exact h₀
          · exact h i (by omega)
      rw [he, hcf.measure_inter_preimage_eq_mul _ _ (hB 0) hs,
        hf.measure_preimage hs.nullMeasurableSet,
        ih _ (fun i => hB (i + 1)), Finset.prod_range_succ', mul_comm]
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr (fun S {B} hB => ?_), hd⟩
  let k := S.sup id + 1
  have hS : S ⊆ Finset.range k := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.le_sup (f := id) hi))
  let A i := if i ∈ S then B i else univ
  have hA i : MeasurableSet (A i) := by by_cases hi : i ∈ S <;> simp [A, hi, hB i]
  have hset : (⋂ i ∈ Finset.range k, C i ⁻¹' A i) = ⋂ i ∈ S, C i ⁻¹' B i := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h i hi => ?_, fun h i _ => ?_⟩
    · simpa only [A, ite_eq_left hi] using h i (hS hi)
    · by_cases hi : i ∈ S
      · simpa only [A, ite_eq_left hi] using h i hi
      · simp [A, hi]
  rw [← hset, boxes k A hA, ← Finset.prod_subset hS (fun i _ hi => by simp [A, hi])]
  exact Finset.prod_congr rfl fun i hi => by
    rw [show A i = B i from ite_eq_left hi]
    exact ((hd i).measure_mem_eq (hB i hi)).symm

end Regeneration

-- Match all kinks after a cut, including the contribution of the surviving resident.
section KinkShift

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private lemma live_weight {k : ℕ} {t a : ℕ → ℝ} {s : ℝ} (ho : IsOrderedInput k t a)
    (hs : IsResidentChangeTime k t a s) : kinkWeight k t a s =
      ((Finset.range (k + 1)).filter (fun i => 0 < height k t a i s)).card := by
  unfold kinkWeight
  congr 1
  apply filter_congr
  intro i hi
  exact and_iff_left_of_imp (leftSlope_ne_slope ho hs (Nat.le_of_lt_succ (mem_range.mp hi)))

private structure Cut {Ω : Type*} (G A : ℕ → Ω → ℝ) (ω : Ω) (n r : ℕ) (e : ℝ) : Prop where
  gaps : ∀ i, 0 < G i ω
  slopes : ∀ i, 0 < A i ω
  monoCount : Monotone (fun t => PoissonProcess.count G t ω)
  lower : pitBirth G ω n < e
  upper : e < pitBirth G ω (n + 1)
  rid : r ≤ n
  separated : ∀ i ≤ n, i ≠ r → ∀ u ≥ e,
    (line (pitBirth G ω) (A · ω) i).eval u + 1 ≤ (line (pitBirth G ω) (A · ω) r).eval u

variable {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω} {n r : ℕ} {e : ℝ}

private lemma Cut.positive (h : Cut G A ω n r e) : 0 < e := by
  have hn : 0 ≤ pitBirth G ω n := by
    unfold pitBirth PoissonProcess.arrivalTime
    exact sum_nonneg fun i _ => (h.gaps i).le
  exact hn.trans_lt h.lower

private lemma Cut.later_order (h : Cut G A ω n r e) (k : ℕ) :
    IsOrderedInput k (later (pitBirth G ω) n e) (marks (A · ω) n) := by
  let t := pitBirth G ω
  have hm : StrictMono t := PoissonProcess.arrivalTime_strictMono h.gaps
  refine ⟨fun _ => sub_nonneg.mpr h.upper.le, fun i j hi hij _ => ?_, fun i hpos _ => ?_⟩
  · cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact sub_lt_sub_right (hm (show n + (i + 1) < n + (j + 1) by omega)) e
  · cases i with
    | zero => omega
    | succ i => exact h.slopes _

private lemma Cut.later_birth (h : Cut G A ω n r e) {i : ℕ} (hi : n < i) : e < pitBirth G ω i :=
  h.upper.trans_le ((PoissonProcess.arrivalTime_strictMono h.gaps).monotone hi)

private lemma Cut.old_birth (h : Cut G A ω n r e) (i : ℕ) (hi : i ≤ n) :
    birth (pitBirth G ω) i ≤ e := by
  by_cases h0 : i = 0
  · simp [h0, birth, h.positive.le]
  · rw [birth, ite_eq_right h0]
    exact ((PoissonProcess.arrivalTime_strictMono h.gaps).monotone hi).trans h.lower.le

private lemma Cut.frame (h : Cut G A ω n r e) (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Frame (line (pitBirth G ω) (A · ω)) (line (later (pitBirth G ω) n e) (marks (A · ω) n))
      n r k (e + v) v
        ((line (pitBirth G ω) (A · ω) r).eval (e + v) - 1) (line (pitBirth G ω) (A · ω) r).b :=
  rebase_frame (pitBirth G ω) (A · ω) h.rid (fun _ hi => (h.later_birth hi).le) h.separated k hv

private lemma Cut.weight (h : Cut G A ω n r e) (k : ℕ) {v : ℝ} (hv : 0 < v)
    (hc : IsResidentChangeTime k (later (pitBirth G ω) n e) (marks (A · ω) n) v) :
    kinkWeight (n + k) (pitBirth G ω) (A · ω) (e + v) =
      kinkWeight k (later (pitBirth G ω) n e) (marks (A · ω) n) v := by
  let F := h.frame k hv.le
  have ho := pitBirth_isOrdered h.gaps h.slopes (n + k)
  have hn := h.later_order k
  have hc' := (new_change F ho hn hv (add_pos h.positive hv)).mpr hc
  rw [live_weight ho hc', live_weight hn hc, eq_comm]
  apply card_bij (fun i _ => liftBirth n r i)
  · intro i hi
    obtain ⟨him, hp⟩ := mem_filter.mp hi
    have hil := Nat.le_of_lt_succ (mem_range.mp him)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (lift_le h.rid hil)),
      (rebased_height F ho hn h.old_birth h.positive.le hv.le hil).symm ▸ hp⟩
  · exact fun _ _ _ _ heq => (lift_strict h.rid).injective heq
  · intro i hi
    obtain ⟨him, hp⟩ := mem_filter.mp hi
    rcases cover_lift (r := r) (Nat.le_of_lt_succ (mem_range.mp him)) with ⟨hil, hi'⟩ | ⟨j, hj, rfl⟩
    · exact (hp.ne' (old_height_zero F ho h.old_birth h.positive.le hv.le hil hi')).elim
    · exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
        (rebased_height F ho hn h.old_birth h.positive.le hv.le hj) ▸ hp⟩, rfl⟩

open scoped Classical in
private noncomputable def jumps (k : ℕ) (t a : ℕ → ℝ) (T : ℝ) : Finset ℝ :=
  (clockTimes k t a).filter fun s => IsResidentChangeTime k t a s ∧ s ≤ T

private lemma mem_jumps {k : ℕ} {t a : ℕ → ℝ} {T s : ℝ} (ho : IsOrderedInput k t a) :
    s ∈ jumps k t a T ↔ IsResidentChangeTime k t a s ∧ s ≤ T := by
  classical
  simp only [jumps, mem_filter]
  exact ⟨And.right, fun h => ⟨change_mem_clock ho h.1, h⟩⟩

set_option maxHeartbeats 600000 in
-- The sum identity compares three independently elaborated finite event grids.
private lemma Cut.kinks_add (h : Cut G A ω n r e) (v : ℝ) (hv : 0 ≤ v) :
    pitKinks G A (e + v) ω = pitKinks G A e ω + pitKinks (afterGap G n e) (afterMark A n) v ω := by
  classical
  let g := afterGap G n e
  let k := pitCount g v ω
  let t := pitBirth G ω
  let a := (A · ω)
  let u := later t n e
  let z := marks a n
  have ho := pitBirth_isOrdered h.gaps h.slopes (n + k)
  have hn := h.later_order k
  have h₁ := after_count h.gaps h.monoCount h.positive.le hv h.lower.le h.upper
  have h₀ := count_in_gap (fun i => (h.gaps i).le) h.positive.le (k := n) ⟨h.lower.le, h.upper⟩
  have heprefix := kinks_prefix (Nat.le_add_right n k) t a (pitBirth_isOrdered h.gaps h.slopes n) ho
    h.slopes (fun _ hi _ => h.later_birth hi)
  change kinksUpTo _ t a _ = kinksUpTo _ t a e + kinksUpTo k (pitBirth g ω) z v
  rw [h₁, h₀, ← heprefix, show pitBirth g ω = u from after_birth G n e ω]
  let old := jumps (n + k) t a e
  let fresh := jumps k u z v
  let shift (y : ℝ) := e + y
  have hu : jumps (n + k) t a (e + v) = old ∪ fresh.image shift := by
    ext s
    rw [mem_jumps ho, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hc, hsv⟩
      by_cases hse : s ≤ e
      · exact Or.inl ((mem_jumps ho).mpr ⟨hc, hse⟩)
      · have hpos := sub_pos.mpr (lt_of_not_ge hse)
        have hs : e + (s - e) = s := by ring
        have hc' := (new_change (h.frame k hpos.le) ho hn hpos
          (add_pos h.positive hpos)).mp (by rwa [hs])
        exact Or.inr ⟨s - e, (mem_jumps hn).mpr ⟨hc', by linarith⟩, hs⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · have hh := (mem_jumps ho).mp hx; exact ⟨hh.1, hh.2.trans (le_add_of_nonneg_right hv)⟩
      · have hh := (mem_jumps hn).mp hy
        have hp := (((continuedLines_representation hn).2.1 y).mp hh.1).1
        exact ⟨(new_change (h.frame k hp.le) ho hn hp (add_pos h.positive hp)).mpr hh.1,
          add_le_add_right hh.2 e⟩
  have hd : Disjoint old (fresh.image shift) := by
    rw [Finset.disjoint_left]
    rintro s hs hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    have hh := ((mem_jumps ho).mp hs).2
    have hp := (((continuedLines_representation hn).2.1 y).mp ((mem_jumps hn).mp hy).1).1
    change e + y ≤ e at hh; linarith
  rw [kinks_clock_sum ho, kinks_clock_sum ho, kinks_clock_sum hn]
  change ∑ s ∈ jumps (n + k) t a (e + v), _ = (∑ s ∈ old, _) + ∑ s ∈ fresh, _
  rw [hu, sum_union hd, sum_image (fun _ _ _ _ he => add_left_cancel he)]
  congr 1
  apply sum_congr rfl
  intro y hy
  have hh := ((mem_jumps hn).mp hy).1
  exact h.weight k ((((continuedLines_representation hn).2.1 y).mp hh).1) hh

end KinkShift

-- Translate the infima defining successive renewal times.
section EpochShift

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private lemma Cut.resident_shift {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω} {n r : ℕ} {e : ℝ}
    (h : Cut G A ω n r e) (hr : residentType n (pitBirth G ω) (A · ω) e = r) {u : ℝ} (hu : 0 ≤ u) :
    residentType (pitCount G (e + u) ω) (pitBirth G ω) (A · ω) (e + u) = liftBirth n r
      (residentType (pitCount (afterGap G n e) u ω)
        (pitBirth (afterGap G n e) ω) (afterMark A n · ω) u) := by
  rcases hu.eq_or_lt with hh | hp
  · subst u
    rw [add_zero, count_in_gap (fun i => (h.gaps i).le) h.positive.le (k := n)
      ⟨h.lower.le, h.upper⟩, hr]
    simp [residentType, liftBirth]
  · rw [after_count h.gaps h.monoCount h.positive.le hu h.lower.le h.upper, after_birth]
    exact new_resident (h.frame _ hu) (pitBirth_isOrdered h.gaps h.slopes _) (h.later_order _)
      hp (add_pos h.positive hp)

private lemma Cut.renewal_shift {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω} {n r : ℕ} {e : ℝ}
    (h : Cut G A ω n r e) (q : ℕ) {u : ℝ} (hu : 0 < u) :
    IsRenewalAt (pitCount G (e + u) ω) (pitBirth G ω) (A · ω) (liftBirth n r q) (e + u) ↔
      IsRenewalAt (pitCount (afterGap G n e) u ω)
        (pitBirth (afterGap G n e) ω) (afterMark A n · ω) q u := by
  rw [after_count h.gaps h.monoCount h.positive.le hu.le h.lower.le h.upper, after_birth]
  exact new_renewal (h.frame _ hu.le) (pitBirth_isOrdered h.gaps h.slopes _) (h.later_order _)
    h.old_birth h.positive.le hu.le hu

private def UnboundedRenewals {Ω : Type*} (G A : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ (q : ℕ) (T : ℝ), ∃ s > T, IsRenewalAt (pitCount G s ω) (pitBirth G ω) (A · ω) q s

private lemma Cut.epoch_shift {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω} {n r : ℕ} {e : ℝ}
    (h : Cut G A ω n r e) (hf : pitRenewalTime G A 1 ω = e)
    (hr : residentType n (pitBirth G ω) (A · ω) e = r) (hu : UnboundedRenewals G A ω) (i : ℕ) :
    pitRenewalTime G A (i + 1) ω = e + pitRenewalTime (afterGap G n e) (afterMark A n) i ω ∧
      0 ≤ pitRenewalTime (afterGap G n e) (afterMark A n) i ω := by
  let g := afterGap G n e
  let a := afterMark A n
  induction i with
  | zero =>
    change pitRenewalTime G A 1 ω = e + 0 ∧ (0 : ℝ) ≤ 0
    simpa only [add_zero, le_refl, and_true] using hf
  | succ i ih =>
    let v := pitRenewalTime g a i ω
    let q := residentType (pitCount g v ω) (pitBirth g ω) (a · ω) v
    let S := {u | v < u ∧ IsRenewalAt (pitCount g u ω) (pitBirth g ω) (a · ω) q u}
    let Z := {s | e + v < s ∧ IsRenewalAt (pitCount G s ω) (pitBirth G ω)
      (A · ω) (liftBirth n r q) s}
    have hi : Z = (e+·) '' S := by
      ext s
      constructor
      · rintro ⟨hs, hr'⟩
        have hv : v < s - e := by linarith
        have he' : e + (s - e) = s := by ring
        refine ⟨s - e, ⟨hv, (h.renewal_shift q (ih.2.trans_lt hv)).mp ?_⟩, he'⟩
        rwa [he']
      · rintro ⟨u, ⟨hu', hs⟩, rfl⟩
        exact ⟨add_lt_add_right hu' e, (h.renewal_shift q (ih.2.trans_lt hu')).mpr hs⟩
    have hz : Z.Nonempty := hu (liftBirth n r q) (e + v)
    have hne : S.Nonempty := Set.Nonempty.of_image (hi ▸ hz)
    have hb : BddBelow S := ⟨v, fun s hs => hs.1.le⟩
    have heq : pitRenewalTime G A (i + 1 + 1) ω = sInf Z := by
      rw [pitRenewalTime, ih.1]; change sInf {s | e + v < s ∧ IsRenewalAt _ _ _ _ s} = _
      rw [h.resident_shift hr ih.2]
    change pitRenewalTime G A (i + 1 + 1) ω = e + sInf S ∧ 0 ≤ sInf S
    rw [heq, hi]
    exact ⟨((OrderIso.addLeft e).map_csInf' hne hb).symm,
      le_csInf hne fun _ hx => ih.2.trans hx.1.le⟩

private lemma Cut.cycle_shift {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω} {n r : ℕ} {e : ℝ}
    (h : Cut G A ω n r e) (hf : pitRenewalTime G A 1 ω = e)
    (hr : residentType n (pitBirth G ω) (A · ω) e = r) (hu : UnboundedRenewals G A ω) (i : ℕ) :
    pitCycle G A (i + 1) ω = pitCycle (afterGap G n e) (afterMark A n) i ω := by
  obtain ⟨h₁, hp₁⟩ := h.epoch_shift hf hr hu i
  obtain ⟨h₂, hp₂⟩ := h.epoch_shift hf hr hu (i + 1)
  rw [pitCycle, pitCycle, h₂, h₁, h.kinks_add _ hp₂, h.kinks_add _ hp₁]
  push_cast; congr 1 <;> ring

end EpochShift

-- Compute the earliest feasible renewal from the observed prefix.
section Prefix

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private def PrefixEq (n : ℕ) (x y : Inputs) : Prop :=
  (∀ i < n, x.1 i = y.1 i) ∧ ∀ i, 0 < i → i ≤ n → x.2 i = y.2 i

private lemma PrefixEq.mono {n m : ℕ} {x y : Inputs} (h : PrefixEq n x y) (hm : m ≤ n) :
    PrefixEq m x y := ⟨fun i hi => h.1 i (hi.trans_le hm), fun i hi him => h.2 i hi (him.trans hm)⟩

private lemma PrefixEq.epoch_eq {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) {k : ℕ} (hk : k ≤ n) :
    epoch x k = epoch y k := sum_congr rfl fun i hi => h.1 i ((mem_range.mp hi).trans_le hk)

private lemma env_of_lines {L M : ℕ → Line} {n : ℕ} (h : ∀ i ≤ n, L i = M i) (s : ℝ) :
    env L n s = env M n s ∧ tops L n s = tops M n s ∧ envSlope L n s = envSlope M n s := by
  have he : env L n s = env M n s :=
    sup'_congr _ rfl fun i hi =>
      congrArg (Line.eval · s) (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have ht : tops L n s = tops M n s := by
    ext i; rw [mem_tops, mem_tops, he]; exact and_congr_right fun hi => by rw [h i hi]
  exact ⟨he, ht, sup'_congr _ ht (fun i hi => congrArg Line.b (h i (mem_tops.mp hi).1))⟩

private lemma PrefixEq.lines {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) (i : ℕ) (hi : i ≤ n) :
    ls x i = ls y i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have he := env_of_lines (L := ls x) (M := ls y) (n := i)
        (fun j hj => ih j (by omega) (by omega)) (epoch y (i + 1))
      rw [ls, line_succ, ls, line_succ, h.epoch_eq hi, h.2 _ (by omega) hi, he.1, he.2.2]

private lemma PrefixEq.candidate_eq {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) {j : ℕ}
    (hj : j ≤ n) :
    atCandidate n j x = atCandidate n j y := by
  unfold atCandidate candidate
  rw [h.epoch_eq le_rfl]
  congr 1
  apply sup'_congr _ rfl
  intro i hi; rw [h.lines _ (Nat.le_of_lt_succ (mem_range.mp hi)), h.lines _ hj]

private def eligible (n j : ℕ) (x : Inputs) : Prop :=
  (0 < j ∧ j ≤ n) ∧ ∀ i ≤ n, i ≠ j →
    (ls x i).eval (atCandidate n j x) + 1 ≤ (ls x j).eval (atCandidate n j x)

private lemma PrefixEq.eligible_eq {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) (j : ℕ) :
    eligible n j x ↔ eligible n j y := by
  apply and_congr_right; intro hj
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ => ?_
  rw [h.candidate_eq hj.2, h.lines _ hi, h.lines _ hj.2]

private lemma PrefixEq.options_eq {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) :
    options n x = options n y := by
  have hop {x : Inputs} {u : ℝ} : u ∈ options n x ↔
    ∃ j, eligible n j x ∧ atCandidate n j x = u := by
    rw [mem_options]; simp only [eligible, and_assoc]
  ext u
  rw [hop, hop]; apply exists_congr; intro j
  rw [h.eligible_eq j]; apply and_congr_right; intro hj; rw [h.candidate_eq hj.1.2]

private lemma PrefixEq.deadline_eq {n : ℕ} {x y : Inputs} (h : PrefixEq n x y) :
    deadline n x = deadline n y := by
  simp only [deadline, h.options_eq, h.epoch_eq le_rfl]

private lemma PrefixEq.success_lt {n k : ℕ} {x y : Inputs} (h : PrefixEq n x y) (hk : k < n) :
    success k x ↔ success k y := by
      simp only [success, (h.mono hk.le).options_eq, (h.mono hk.le).deadline_eq, h.epoch_eq hk]

private lemma meas_eligible (n j : ℕ) : MeasurableSet {x | eligible n j x} := by
  by_cases h : 0 < j ∧ j ≤ n
  · simp only [eligible, h, true_and, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le ((meas_eval_line i (meas_candidate n j)).add measurable_const)
        (meas_eval_line j (meas_candidate n j))
  · simp [eligible, h]

private lemma meas_hasOption (n : ℕ) : MeasurableSet {x | (options n x).Nonempty} := by
  have he : {x | (options n x).Nonempty} = ⋃ j, {x | eligible n j x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, Finset.Nonempty, mem_options, eligible]
    constructor
    · rintro ⟨_, j, ⟨hj, hjn, hs⟩, _⟩; exact ⟨j, ⟨hj, hjn⟩, hs⟩
    · rintro ⟨j, ⟨hj, hjn⟩, hs⟩; exact ⟨_, j, ⟨hj, hjn, hs⟩, rfl⟩
  rw [he]; exact MeasurableSet.iUnion (meas_eligible n)

private lemma meas_deadline (n : ℕ) : Measurable (deadline n) := by
  apply measurable_of_Iio
  intro z
  have he : deadline n ⁻¹' Iio z =
      ({x | (options n x).Nonempty}ᶜ ∩ (fun x => epoch x n) ⁻¹' Iio z) ∪
        ⋃ j, {x | eligible n j x} ∩ atCandidate n j ⁻¹' Iio z := by
    ext x; change deadline n x < z ↔ _
    simp only [Set.mem_union, Set.mem_compl_iff, mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    by_cases hn : (options n x).Nonempty
    · simp only [hn, not_true_eq_false, false_and, false_or]
      constructor
      · intro h
        obtain ⟨j, ⟨hp, hl, hs⟩, he⟩ := mem_options.mp (deadline_spec hn).1
        exact ⟨j, ⟨⟨hp, hl⟩, hs⟩, he.trans_lt h⟩
      · rintro ⟨j, hj, hl⟩
        exact ((deadline_spec hn).2 (mem_options.mpr ⟨j, ⟨hj.1.1, hj.1.2, hj.2⟩, rfl⟩)).trans_lt hl
    · have hj (j : ℕ) : ¬eligible n j x :=
      fun h => hn ⟨_, mem_options.mpr ⟨j, ⟨h.1.1, h.1.2, h.2⟩, rfl⟩⟩
      simp [hn, hj, deadline]
  rw [he]
  exact ((meas_hasOption n).compl.inter (meas_epoch n measurableSet_Iio)).union
    (MeasurableSet.iUnion
    fun j => (meas_eligible n j).inter (meas_candidate n j measurableSet_Iio))

private lemma meas_success (n : ℕ) : MeasurableSet {x | success n x} :=
  (meas_hasOption n).inter (measurableSet_lt (meas_deadline n) (meas_epoch _))

private lemma PrefixEq.ordered {n : ℕ} {x y : Inputs} (h : PrefixEq n x y)
    (ho : IsOrderedInput n (epoch x) x.2) : IsOrderedInput n (epoch y) y.2 := by
  refine ⟨fun hn => (ho.1 hn).trans_eq (h.epoch_eq hn), fun i j hi hij hj => ?_, fun i hi hin => ?_⟩
  · rw [← h.epoch_eq hj, ← h.epoch_eq (hij.le.trans hj)]; exact ho.2.1 i j hi hij hj
  · rw [← h.2 i hi hin]; exact ho.2.2 i hi hin

private lemma PrefixEq.kinks {n : ℕ} {x y : Inputs} (h : PrefixEq n x y)
    (ho : IsOrderedInput n (epoch x) x.2) (T : ℝ) :
    kinksUpTo n (epoch x) x.2 T = kinksUpTo n (epoch y) y.2 T := by
  classical
  have hn := h.ordered ho
  have henv (s) := env_of_lines h.lines s
  have hc (s) : IsResidentChangeTime n (epoch x) x.2 s ↔
    IsResidentChangeTime n (epoch y) y.2 s := by
    have ht := (henv s).2.1
    have hl : envLeftSlope (ls x) n s = envLeftSlope (ls y) n s :=
      inf'_congr _ ht fun i hi => congrArg Line.b (h.lines i (mem_tops.mp hi).1)
    rw [(continuedLines_representation ho).2.1, (continuedLines_representation hn).2.1,
      hl, (henv s).2.2]
  have he : {s | IsResidentChangeTime n (epoch x) x.2 s ∧ s ≤ T} =
    {s | IsResidentChangeTime n (epoch y) y.2 s ∧ s ≤ T} := by
    ext s; exact and_congr (hc s) Iff.rfl
  change (∑ᶠ s ∈ {s | IsResidentChangeTime n (epoch x) x.2 s ∧ s ≤ T}, kinkWeight _ _ _ _) =
    ∑ᶠ s ∈ {s | IsResidentChangeTime n (epoch y) y.2 s ∧ s ≤ T}, kinkWeight _ _ _ _
  rw [he]; apply finsum_congr; intro s; apply finsum_congr; intro hs
  have hsc : IsResidentChangeTime n (epoch y) y.2 s := hs.1
  have hp := (((continuedLines_representation hn).2.1 s).mp hsc).1
  rw [live_weight ho ((hc s).mpr hsc), live_weight hn hsc]; congr 1; apply filter_congr
  intro i hi
  have hil := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [height_eq_clHeight ho hil hp.le, height_eq_clHeight hn hil hp.le]
  have hb : birth (epoch x) i = birth (epoch y) i := by simp only [birth, h.epoch_eq hil]
  simp only [clHeight, hb, (henv s).1, h.lines i hil]

end Prefix

-- Split off the pending gap and keep the unused mark at index zero with the tail.
section InputSplit

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private abbrev Key := ℕ ⊕ ℕ
private abbrev Raw := Key → ℝ
private noncomputable abbrev rawLaw (μ γ : Measure ℝ) : Measure Raw :=
  Measure.infinitePi (Sum.elim (fun _ : ℕ => μ) (fun _ : ℕ => γ))
private abbrev encode (y : Raw) : Inputs := (fun i => y (.inl i), fun j => y (.inr j))
private abbrev decode (x : Inputs) : Raw := Sum.elim x.1 x.2

private lemma picks_indep {ι U V : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hy : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (u : U → ι) (v : V → ι) (h : ∀ i j, u i ≠ v j) :
    IndepFun (fun x i => Y (u i) x) (fun x j => Y (v j) x) P := by
  have hdis : Disjoint (range u) (range v) := Set.disjoint_left.mpr (by
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact h i j hj.symm)
  have hu : Measurable (fun (z : range u → ℝ) (i : U) => z ⟨u i, ⟨i, rfl⟩⟩) := by fun_prop
  have hv : Measurable (fun (z : range v → ℝ) (j : V) => z ⟨v j, ⟨j, rfl⟩⟩) := by fun_prop
  exact (hy.indepFun_set _ _ hdis hm).comp hu hv

private lemma pick_law {ι J : Type*} (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {u : J → ι} (hu : Function.Injective u) :
    HasLaw (fun (x : ι → ℝ) (j : J) => x (u j))
      (Measure.infinitePi (μ ∘ u)) (Measure.infinitePi μ) := by
  have hi : iIndepFun (fun i (x : ι → ℝ) => x i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  exact (hi.precomp hu).hasLaw_infinitePi (fun j => ⟨(measurable_pi_apply _).aemeasurable,
    Measure.infinitePi_map_eval μ (u j)⟩)
      ((Measurable.of_eval fun j => measurable_pi_apply (u j)).aemeasurable)

private lemma encode_law (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    HasLaw encode (inputMeasure μ γ) (rawLaw μ γ) := by
  let m : Key → Measure ℝ := Sum.elim (fun _ => μ) (fun _ => γ)
  have hm (i : Key) : IsProbabilityMeasure (m i) := by cases i <;> assumption
  have hg := pick_law m (u := Sum.inl) Sum.inl_injective
  have ha := pick_law m (u := Sum.inr) Sum.inr_injective
  have hi : iIndepFun (fun i (x : Raw) => x i) (rawLaw μ γ) :=
    iIndepFun_infinitePi (P := m) (X := fun _ x => x) (fun _ => measurable_id)
  have hip := picks_indep hi measurable_pi_apply (Sum.inl : ℕ → Key) Sum.inr
    (fun _ _ => Sum.inl_ne_inr)
  exact ⟨hg.aemeasurable.prodMk ha.aemeasurable, (hip.map_prod_eq_prod_map_map hg.aemeasurable
    ha.aemeasurable).trans (congrArg₂ Measure.prod hg.map_eq ha.map_eq)⟩

private abbrev Past (n : ℕ) := (Fin n ⊕ Fin n) → ℝ
private def previousKey (n : ℕ) : Fin n ⊕ Fin n → Key :=
    Sum.elim (fun i => .inl i.val) (fun j => .inr (j.val + 1))
private def remainingKey (n : ℕ) : Key → Key
  | .inl i => .inl (n + 1 + i)
  | .inr 0 => .inr 0
  | .inr (j + 1) => .inr (n + (j + 1))
private def unopenedKey (n : ℕ) : Option Key → Key
  | none => .inl n
  | some i => remainingKey n i
private abbrev obs (n : ℕ) (x : Raw) : Past n := x ∘ previousKey n
private abbrev tailAt (n : ℕ) (x : Raw) : Raw := x ∘ remainingKey n
private abbrev splitAt (n : ℕ) (x : Raw) := (obs n x, (x (.inl n), tailAt n x))
private def prepend (z : ℝ × Raw) : Inputs :=
  (fun i => match i with | 0 => z.1 | j + 1 => z.2 (.inl j), fun i => z.2 (.inr i))
private lemma meas_prepend : Measurable prepend := by
  apply Measurable.prodMk _
    (Measurable.of_eval fun i => (measurable_pi_apply (Sum.inr i)).comp measurable_snd)
  apply Measurable.of_eval; rintro (_|j)
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

private lemma remaining_inj (n : ℕ) : Function.Injective (remainingKey n) := by
  rintro (i|(_|i)) (j|(_|j)) h <;> simp [remainingKey] at h ⊢ <;> omega

private lemma prev_disjoint (n : ℕ) : ∀ i j, previousKey n i ≠ unopenedKey n j := by
  rintro (i|i) (_| (j|(_|j))) <;> simp [previousKey, unopenedKey, remainingKey] <;> omega

private lemma frontier_disjoint (n : ℕ) (j : Key) : Sum.inl n ≠ remainingKey n j := by
  rcases j with j|(_|j) <;> simp [remainingKey]; omega

private lemma split_law (μ γ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] (n : ℕ) :
    HasLaw (splitAt n) (((rawLaw μ γ).map (obs n)).prod (μ.prod (rawLaw μ γ))) (rawLaw μ γ) := by
  let m : Key → Measure ℝ := Sum.elim (fun _ => μ) (fun _ => γ)
  have hm (i : Key) : IsProbabilityMeasure (m i) := by cases i <;> assumption
  have hi : iIndepFun (fun i (x : Raw) => x i) (rawLaw μ γ) :=
    iIndepFun_infinitePi (P := m) (X := fun _ x => x) (fun _ => measurable_id)
  have hrest : HasLaw (tailAt n) (rawLaw μ γ) (rawLaw μ γ) := by
    have he : m ∘ remainingKey n = m := by funext j; rcases j with i|(_|i) <;> rfl
    have hh := pick_law m (remaining_inj n); rw [he] at hh; exact hh
  have hgap : HasLaw (fun x : Raw => x (.inl n)) μ (rawLaw μ γ) :=
    ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval m _⟩
  have hgr : IndepFun (fun x : Raw => x (.inl n)) (tailAt n) (rawLaw μ γ) :=
    (picks_indep hi measurable_pi_apply (fun _ : Unit => Sum.inl n) (remainingKey n)
      (fun _ j => frontier_disjoint n j)).comp (measurable_pi_apply ()) measurable_id
  have hr : HasLaw (fun x : Raw => (x (.inl n), tailAt n x)) (μ.prod (rawLaw μ γ)) (rawLaw μ γ) :=
    ⟨hgap.aemeasurable.prodMk hrest.aemeasurable, (hgr.map_prod_eq_prod_map_map hgap.aemeasurable
      hrest.aemeasurable).trans (congrArg₂ Measure.prod hgap.map_eq hrest.map_eq)⟩
  have ho : Measurable (obs n) := Measurable.of_eval fun j => measurable_pi_apply (previousKey n j)
  have met : Measurable (fun z : Option Key → ℝ => (z none, fun j => z (some j))) := by fun_prop
  have hir : IndepFun (obs n) (fun x : Raw => (x (.inl n), tailAt n x)) (rawLaw μ γ) :=
    (picks_indep hi measurable_pi_apply (previousKey n) (unopenedKey n)
      (prev_disjoint n)).comp measurable_id met
  exact ⟨ho.aemeasurable.prodMk hr.aemeasurable, (hir.map_prod_eq_prod_map_map ho.aemeasurable
    hr.aemeasurable).trans (congrArg _ hr.map_eq)⟩

private def reconstruct (n : ℕ) (z : Past n × ℝ × Raw) : Raw
  | .inl i => if hi : i < n then z.1 (.inl ⟨i, hi⟩)
    else if i = n then z.2.1 else z.2.2 (.inl (i - (n + 1)))
  | .inr 0 => z.2.2 (.inr 0)
  | .inr (i + 1) => if hi : i < n then z.1 (.inr ⟨i, hi⟩) else z.2.2 (.inr (i - n + 1))

private lemma meas_reconstruct (n : ℕ) : Measurable (reconstruct n) := by
  apply Measurable.of_eval
  rintro (i|(_|j))
  · by_cases hi : i < n
    · simp only [reconstruct, dite_eq_left hi]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [reconstruct, dite_eq_right hi]; split
      · exact measurable_fst.comp measurable_snd
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · by_cases hj : j < n
    · simp only [reconstruct, dite_eq_left hj]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [reconstruct, dite_eq_right hj]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

private lemma join_split (n : ℕ) (x : Raw) : reconstruct n (splitAt n x) = x := by
  funext i; rcases i with i|(_|i)
  · by_cases hi : i < n
    · simp [reconstruct, hi, obs, previousKey]
    · by_cases he : i = n
      · simp [reconstruct, he]
      · simp [reconstruct, hi, he, tailAt, remainingKey, show n + 1 + (i - (n + 1)) = i by omega]
  · rfl
  · by_cases hi : i < n
    · simp [reconstruct, hi, obs, previousKey]
    · simp [reconstruct, hi, tailAt, remainingKey, show n + (i - n + 1) = i + 1 by omega]

private lemma split_join (n : ℕ) (z : Past n × ℝ × Raw) : splitAt n (reconstruct n z) = z := by
  apply Prod.ext
  · funext k; rcases k with i|j <;> simp [obs, previousKey, reconstruct]
  · apply Prod.ext
    · simp [reconstruct]
    · funext k; rcases k with i|(_|i)
      · simp [tailAt, remainingKey, reconstruct, show ¬ n + 1 + i < n by omega,
          show n + 1 + i ≠ n by omega]
      · rfl
      · change (if h : n + i < n then z.1 (.inr ⟨_, h⟩) else z.2.2 (.inr (n + i - n + 1))) = _
        simp

private noncomputable abbrev splitLaw (μ γ : Measure ℝ) (n : ℕ) :=
  ((rawLaw μ γ).map (obs n)).prod (μ.prod (rawLaw μ γ))

private lemma join_law (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] (n : ℕ) :
    MeasurePreserving (reconstruct n) (splitLaw μ γ n) (rawLaw μ γ) := by
  refine ⟨meas_reconstruct n, ?_⟩
  unfold splitLaw
  rw [← (split_law μ γ n).map_eq, Measure.map_map (meas_reconstruct _) (by
    apply Measurable.prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)
    exact (measurable_pi_apply _).prodMk (.of_eval fun _ => measurable_pi_apply _)),
    show reconstruct n ∘ splitAt n = id from funext (join_split n), Measure.map_id]

private lemma prepend_law (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    HasLaw prepend (inputMeasure μ γ) (μ.prod (rawLaw μ γ)) := by
  have hm (i : Key) : IsProbabilityMeasure ((Sum.elim (fun _ : ℕ => μ) (fun _ : ℕ => γ)) i) := by
    cases i <;> assumption
  have hQ : IsProbabilityMeasure (rawLaw μ γ) := inferInstance
  have ho : Measurable (obs 0) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hP : IsProbabilityMeasure ((rawLaw μ γ).map (obs 0)) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr hQ
  have hs : HasLaw (fun x : Raw => (x (.inl 0), tailAt 0 x)) (μ.prod (rawLaw μ γ)) (rawLaw μ γ) :=
    (measurePreserving_snd (μ := (rawLaw μ γ).map (obs 0)) (ν := μ.prod (rawLaw μ γ))).hasLaw.comp
      (split_law _ _ 0)
  refine ⟨meas_prepend.aemeasurable, ?_⟩
  rw [← hs.map_eq, meas_prepend.aemeasurable.map_map_of_aemeasurable hs.aemeasurable]
  have he : prepend ∘ (fun x : Raw => (x (.inl 0), tailAt 0 x)) = encode := by
    funext x; apply Prod.ext
    · funext j; cases j with
      | zero => rfl
      | succ j => simp [prepend, tailAt, remainingKey, add_comm]
    · funext j; cases j <;> simp [prepend, tailAt, remainingKey]
  rw [he, (encode_law μ γ).map_eq]

end InputSplit

-- Identify the disjoint events on which each gap contains the first renewal.
section Cells

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private abbrev gCoord (i : ℕ) (x : Raw) := x (.inl i)
private abbrev aCoord (i : ℕ) (x : Raw) := x (.inr i)
private noncomputable abbrev output (i : ℕ) (x : Raw) := pitCycle gCoord aCoord i x

private structure Sampling (μ γ : Measure ℝ) (Q : Measure Raw) : Prop where
  gaps : ∀ i, HasLaw (gCoord i) μ Q
  gapInd : iIndepFun gCoord Q
  marks : ∀ i, HasLaw (aCoord i) γ Q
  markInd : iIndepFun aCoord Q
  independent : IndepFun (fun x i => gCoord i x) (fun x i => aCoord i x) Q

private lemma raw_sampling (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    Sampling μ γ (rawLaw μ γ) := by
  let m : Key → Measure ℝ := Sum.elim (fun _ => μ) (fun _ => γ)
  have hm (i : Key) : IsProbabilityMeasure (m i) := by cases i <;> assumption
  have hi : iIndepFun (fun i (x : Raw) => x i) (rawLaw μ γ) :=
    iIndepFun_infinitePi (P := m) (X := fun _ x => x) (fun _ => measurable_id)
  exact ⟨fun i => ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval m (.inl i)⟩,
    hi.precomp (g := Sum.inl) Sum.inl_injective,
      fun i => ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval m (.inr i)⟩,
    hi.precomp (g := Sum.inr) Sum.inr_injective,
      picks_indep hi measurable_pi_apply Sum.inl Sum.inr (fun _ _ => Sum.inl_ne_inr)⟩

private lemma raw_prob (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (rawLaw μ γ) := (raw_sampling μ γ).gapInd.isProbabilityMeasure

private lemma cycle_coords {Ω Ω' : Type*} {G A : ℕ → Ω → ℝ} {G' A' : ℕ → Ω' → ℝ} {ω : Ω} {ω' : Ω'}
    (hg : ∀ i, G i ω = G' i ω') (ha : ∀ i, A i ω = A' i ω')
      (k : ℕ) : pitCycle G A k ω = pitCycle G' A' k ω' := by
  have hb : pitBirth G ω = pitBirth G' ω' := by
    funext n
    unfold pitBirth PoissonProcess.arrivalTime
    exact sum_congr rfl fun i _ => hg i
  have hc (s : ℝ) : pitCount G s ω = pitCount G' s ω' := by
    unfold pitCount PoissonProcess.count
    congr 1; ext n; change pitBirth G ω (n + 1) ≤ _ ↔ pitBirth G' ω' (n + 1) ≤ _; rw [hb]
  have ht (i : ℕ) : pitRenewalTime G A i ω = pitRenewalTime G' A' i ω' := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [pitRenewalTime, ih, hb, funext ha, hc]
  simp only [pitCycle, ht, pitKinks, hc, hb, funext ha]

private lemma encoded_agree {n : ℕ} {x y : Raw} (h : obs n x = obs n y) :
    PrefixEq n (encode x) (encode y) := by
  constructor
  · intro i hi; exact congrFun h (Sum.inl (⟨i, hi⟩ : Fin n))
  · rintro (_|j) hj hjn
    · omega
    · exact congrFun h (Sum.inr (⟨j, by omega⟩ : Fin n))

private def complete (n : ℕ) (p : Past n) := encode (reconstruct n (p, 1, fun _ => 1))
private lemma meas_encode : Measurable encode :=
  (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i))
private lemma meas_complete (n : ℕ) : Measurable (complete n) :=
  meas_encode.comp ((meas_reconstruct n).comp (measurable_id.prodMk measurable_const))
private lemma restored_agree (n : ℕ) (p : Past n) (g : ℝ) (y : Raw) :
    PrefixEq n (complete n p) (encode (reconstruct n (p, g, y))) := by
  apply encoded_agree
  change (splitAt n (reconstruct n (p, 1, fun _ => 1))).1 = (splitAt n (reconstruct n (p, g, y))).1
  rw [split_join, split_join]

private noncomputable def waiting (n : ℕ) (p : Past n) : ℝ :=
    deadline n (complete n p) - epoch (complete n p) n
private lemma meas_waiting (n : ℕ) : Measurable (waiting n) :=
  ((meas_deadline n).sub (meas_epoch n)).comp (meas_complete n)

private def selectable (n : ℕ) (p : Past n) : Prop :=
  (options n (complete n p)).Nonempty ∧ ∀ j < n, ¬success j (complete n p)
private def cell (n : ℕ) : Set Raw := {x | success n (encode x) ∧ ∀ j < n, ¬success j (encode x)}
private lemma meas_cell (n : ℕ) : MeasurableSet (cell n) := by
  change MeasurableSet ({x : Raw | success n (encode x)} ∩ {x | ∀ j < n, ¬success j (encode x)})
  refine (meas_encode (meas_success n)).inter ?_
  simp only [Set.ofPred_forall]; exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (meas_encode (meas_success j)).compl
private lemma cell_disjoint : Pairwise fun i j => Disjoint (cell i) (cell j) := by
  intro i j h; apply Set.disjoint_left.mpr; intro x hx hy
  rcases lt_or_gt_of_ne h with hlt|hlt
  · exact hy.2 i hlt hx.1
  · exact hx.2 j hlt hy.1
private lemma wait_nn (n : ℕ) (p : Past n) : 0 ≤ waiting n p := by
  unfold waiting; apply sub_nonneg.mpr
  by_cases h : (options n (complete n p)).Nonempty
  · obtain ⟨j, _, he⟩ := mem_options.mp (deadline_spec h).1
    exact (candidate_ge _ _ _ _).trans_eq he
  · simp [deadline, h]

private lemma cell_iff_prefix (n : ℕ) (p : Past n) (g : ℝ) (y : Raw) :
    reconstruct n (p, g, y) ∈ cell n ↔ selectable n p ∧ waiting n p < g := by
  let z := encode (reconstruct n (p, g, y))
  have he := restored_agree n p g y
  have hg : z.1 n = g := by simp [z, reconstruct]
  have hend : epoch z (n + 1) = epoch (complete n p) n + g := by
    unfold epoch; rw [sum_range_succ, hg]; exact congrArg (·+g) (he.epoch_eq le_rfl).symm
  change ((options n z).Nonempty ∧ deadline n z < epoch z (n + 1)) ∧ _ ↔ _
  rw [hend, ← he.options_eq, ← he.deadline_eq]
  have hs : (∀ j < n, ¬success j z) ↔ ∀ j < n, ¬success j (complete n p) :=
    forall_congr' fun j => forall_congr' fun hj => not_congr (he.success_lt hj).symm
  rw [hs]; unfold selectable waiting; constructor
  · rintro ⟨⟨h, hw⟩, hp⟩; exact ⟨⟨h, hp⟩, by linarith⟩
  · rintro ⟨⟨h, hp⟩, hw⟩; exact ⟨⟨h, by linarith⟩, hp⟩

end Cells

-- Exclude coincidences between a prefix deadline and the next birth.
section Regular

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private structure Regular (x : Raw) : Prop where
  gaps : ∀ i, 0 < gCoord i x
  slopes : ∀ i, 0 < aCoord i x
  monoCount : Monotone (fun t => PoissonProcess.count gCoord t x)
  pos : 0 < pitRenewalTime gCoord aCoord 1 x
  future : UnboundedRenewals gCoord aCoord x
  distinct : ∀ k, deadline k (encode x) ≠ epoch (encode x) (k + 1)

private lemma recurring_blocks {x : Raw} (hg : ∀ i, 0 < gCoord i x) (ha : ∀ i, 0 < aCoord i x)
    (hm : Monotone fun t => PoissonProcess.count gCoord t x) {D : ℝ} (hD : 0 < D)
    (hf : ∃ᶠ j in atTop, D < gCoord (2 * j) x ∧
      D < gCoord (2 * j + 1) x ∧ 3 ≤ aCoord (2 * j + 1) x * D) :
    UnboundedRenewals gCoord aCoord x := by
  intro q T
  let U := max T 0
  have hb := (birth_interval hg hm (le_max_right T 0)).2
  obtain ⟨j, hj, hh1, hh2, hfast⟩ := frequently_atTop.mp hf (max q (pitCount gCoord U x))
  let k := 2 * j
  let t := pitBirth gCoord x
  have hm' : StrictMono t := PoissonProcess.arrivalTime_strictMono hg
  have hz : t 0 = 0 := PoissonProcess.arrivalTime_zero _ _
  have ht : IsOrderedInput (k + 1) t (aCoord · x) :=
    pitBirth_isOrdered hg ha (k + 1)
  have hs (i : ℕ) : t (i + 1) = t i + gCoord i x := PoissonProcess.arrivalTime_succ _ _ _
  have hu : 0 < t (k + 1) + D :=
    add_pos_of_nonneg_of_pos (hz.ge.trans (hm'.monotone (Nat.zero_le _))) hD
  have hk : pitCount gCoord U x + 1 ≤ k + 1 := by unfold k; omega
  have htU : U < t (k + 1) := hb.trans_le (hm'.monotone hk)
  refine ⟨t (k + 1) + D, (le_max_left T 0).trans_lt (htU.trans (lt_add_of_pos_right _ hD)), ?_⟩
  rw [count_in_gap (fun i => (hg i).le) hu.le (k := k + 1) ⟨le_add_of_nonneg_right hD.le,
    (add_lt_add_right hh2 (t (k + 1))).trans_eq (hs (k + 1)).symm⟩]
  apply renewal_after_fast_birth ht hD _ hfast (by unfold k; omega)
  intro i hi
  have he : birth t i = t i := by by_cases h : i = 0 <;> simp [birth, h, hz]
  rw [he, hs]; exact add_le_add (hm'.monotone hi) hh1.le

private lemma no_tie (r : ℝ≥0) (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ] (n : ℕ) :
    ∀ᵐ x ∂rawLaw (expMeasure r) γ, deadline n (encode x) ≠ epoch (encode x) (n + 1) := by
  let μ := expMeasure r
  have hμ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < r from hr)
  have hQ := raw_prob μ γ
  let σ := rawLaw μ γ
  let π := σ.map (obs n)
  have h0 : ∀ w : ℝ, μ {w} = 0 := fun w => by simp [μ, expMeasure, gammaMeasure]
  have ht : ∀ᵐ z ∂π.prod (μ.prod σ), z.2.1 ≠ waiting n z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      ((meas_waiting n).comp measurable_fst)).compl).mpr
    apply ae_of_all; intro p; rw [ae_iff]
    have he : {z : ℝ × Raw | ¬ z.1 ≠ waiting n p} = {waiting n p} ×ˢ Set.univ := by
      ext; simp [Set.mem_prod]
    change (μ.prod σ) {z : ℝ × Raw | ¬ z.1 ≠ waiting n p} = 0
    rw [he, Measure.prod_prod, h0, zero_mul]
  have law := split_law μ γ n
  have he := ae_of_ae_map law.aemeasurable (law.map_eq ▸ ht)
  filter_upwards [he] with x hx
  let z := splitAt n x
  have hs := restored_agree n z.1 z.2.1 z.2.2
  change PrefixEq n (complete n (obs n x)) (encode (reconstruct n (splitAt n x))) at hs
  rw [join_split] at hs
  intro h
  apply hx
  change x (.inl n) = deadline n (complete n (obs n x)) - epoch (complete n (obs n x)) n
  rw [hs.deadline_eq, hs.epoch_eq le_rfl, h]; simp [epoch, sum_range_succ]

private lemma ae_regular {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Iic 0) = 0) : ∀ᵐ x ∂rawLaw (expMeasure r) γ, Regular x := by
  let μ := expMeasure r
  have hμ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < r from hr)
  have hQ := raw_prob μ γ
  have L := raw_sampling μ γ
  have hge := ae_first_epoch_ge_gap hr hγ L.gaps L.gapInd L.marks L.markInd L.independent
  have hgp := PoissonProcess.ae_interarrival_pos hr L.gaps
  have hm := PoissonProcess.ae_count_monotone hr L.gaps L.gapInd
  have ha : ∀ᵐ x ∂rawLaw μ γ, ∀ i, 0 < aCoord i x := by
    rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_lt]
    exact ((L.marks i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  obtain ⟨D, hD, hfreq⟩ := frequent_fast_births hr hγ
    L.gaps L.gapInd L.marks L.markInd L.independent
  filter_upwards [hge, hgp, hm, ha, hfreq, ae_all_iff.mpr (no_tie r hr γ)] with x hge hg hm ha hf hd
  exact ⟨hg, ha, hm, hge.1.trans_le hge.2, recurring_blocks hg ha hm hD hf, hd⟩

private lemma Regular.admitted {x : Raw} (h : Regular x) : ∃ n, x ∈ cell n := by
  obtain ⟨n, hp, hs, _⟩ := first_success h.gaps h.slopes h.monoCount h.pos
  exact ⟨n, hs, hp⟩

private lemma Regular.cell_spec {x : Raw} (h : Regular x) {n : ℕ} (hn : x ∈ cell n) :
    let z := encode x
    let e := pitRenewalTime gCoord aCoord 1 x
    pitCount gCoord e x = n ∧ e = deadline n z ∧ IsRenewalAt n (epoch z) z.2 0 e := by
  obtain ⟨m, hp, hs, hc, he, hr⟩ := first_success h.gaps h.slopes h.monoCount h.pos
  have hmn : m = n := by
    apply le_antisymm (le_of_not_gt fun hlt => hp _ hlt hn.1)
      (le_of_not_gt fun hlt => hn.2 _ hlt hs)
  rw [hmn] at hc he hr
  exact ⟨hc, he, by rwa [he]⟩

private lemma Regular.cut {x : Raw} (h : Regular x) {n : ℕ} (hn : x ∈ cell n) :
    let z := encode x
    let e := deadline n z
    ∃ q, Cut gCoord aCoord x n q e ∧ residentType n (epoch z) z.2 e = q := by
  obtain ⟨hc, he, hr⟩ := h.cell_spec hn
  let z := encode x
  let e := deadline n z
  let t := epoch z
  have he' : pitRenewalTime gCoord aCoord 1 x = e := he
  have hep : 0 < e := he' ▸ h.pos
  have ht : StrictMono t := PoissonProcess.arrivalTime_strictMono h.gaps
  have hz : t 0 = 0 := PoissonProcess.arrivalTime_zero gCoord x
  have ord (m : ℕ) : IsOrderedInput m t z.2 :=
    pitBirth_isOrdered h.gaps h.slopes m
  obtain ⟨hl, hu⟩ := birth_interval h.gaps h.monoCount h.pos.le
  rw [hc, he'] at hl hu
  change t n ≤ e at hl
  have hborn {i : ℕ} (hi : i ≤ n) : birth t i ≤ t n := by
    by_cases h0 : i = 0
    · simpa [birth, h0, hz] using (hz.ge.trans (ht.monotone (Nat.zero_le n)))
    · simpa [birth, h0] using ht.monotone hi
  obtain ⟨q, hqn, hq0, hsep⟩ :=
    (renewal_iff_separated (ord n) hep (fun _ hi => (hborn hi).trans hl)).mp (he' ▸ hr)
  have interior : t n < e := by
    refine hl.lt_of_ne fun hb => ?_
    cases n with
    | zero => omega
    | succ k =>
      have hqk : q ≤ k := by
        by_contra! bad
        obtain rfl : q = k + 1 := by omega
        obtain ⟨j, hj, hval, -⟩ := exists_top (ls z) k e
        have hnew := eval_succ_start (t := t) (a := z.2) k
        change (ls z (k + 1)).eval (t (k + 1)) = env (ls z) k (t (k + 1)) - 1 at hnew
        rw [hb] at hnew
        linarith [hsep j (by omega) (by omega)]
      have hk : t k ≤ e := (ht.monotone (Nat.le_succ k)).trans hl
      obtain ⟨hw, hwsep⟩ := earliest_candidate (ls z) k q hk (fun i hi hn => hsep i (by omega) hn)
      have hop := (mem_options (n := k) (x := z)).mpr ⟨q, ⟨Nat.pos_of_ne_zero hq0, hqk, hwsep⟩, rfl⟩
      have hle : deadline k z ≤ t (k + 1) :=
        ((deadline_spec ⟨_, hop⟩).2 hop).trans (hw.trans_eq hb.symm)
      exact (h.distinct k)
        (le_antisymm hle (le_of_not_gt (fun hh => hn.2 k (Nat.lt_succ_self _) ⟨⟨_, hop⟩, hh⟩)))
  refine ⟨q, ⟨h.gaps, h.slopes, h.monoCount, interior, hu, hqn, ?_⟩, ?_⟩
  · intro i hi hij
    exact (permanent_lead (ord n) hi hqn ((hborn hi).trans_lt interior) (hsep i hi hij)).2
  · rw [residentType_eq_topIndex (ord n) hep]
    by_contra hne
    have hh := mem_tops.mp (topIndex_mem (ls z) n e).1
    have hd := hsep _ hh.1 hne
    change (ls z _).eval e + 1 ≤ (ls z q).eval e at hd
    rw [hh.2] at hd; linarith [eval_le_env (ls z) hqn e]

end Regular

-- Relate the prefix reward and the shifted input to the actual cycle.
section Observe

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private def finalCell (x : Raw) (n : ℕ) := x ∈ cell n ∨ (n = 0 ∧ ¬∃ k, x ∈ cell k)
private lemma hasFinal (x : Raw) : ∃ n, finalCell x n := by
  by_cases he : ∃ n, x ∈ cell n
  · obtain ⟨n, hn⟩ := he; exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, he⟩⟩

open scoped Classical in
private noncomputable def indexOf (x : Raw) : ℕ := Nat.find (hasFinal x)

private lemma index_eq {x : Raw} {n : ℕ} (h : x ∈ cell n) : indexOf x = n := by
  classical
  have hs : finalCell x (indexOf x) := Nat.find_spec (hasFinal x)
  rcases hs with hh | ⟨_, hh⟩
  · by_contra hne; exact Set.disjoint_left.mp (cell_disjoint hne) hh h
  · exact (hh ⟨n, h⟩).elim

private lemma meas_indexOf : Measurable indexOf := by
  classical
  apply measurable_find (hasFinal ·); intro n
  have h : {x | finalCell x n} = cell n ∪ ({x : Raw | n = 0} ∩ (⋃ k, cell k)ᶜ) := by
    ext x
    simp only [finalCell, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion]
  rw [h]
  exact (meas_cell n).union ((MeasurableSet.const _).inter (MeasurableSet.iUnion meas_cell).compl)

private noncomputable def restartAt (n : ℕ) (x : Raw) : Raw :=
  decode (prepend (x (.inl n) - waiting n (obs n x), tailAt n x))
private noncomputable def restart (x : Raw) := restartAt (indexOf x) x
private lemma meas_decode : Measurable decode := by
  apply Measurable.of_eval; rintro (i|i)
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd
private lemma meas_restart : Measurable restart := by
  have hs (n : ℕ) : Measurable (restartAt n) := meas_decode.comp (meas_prepend.comp
    (((measurable_pi_apply _).sub ((meas_waiting n).comp
      (.of_eval fun j => measurable_pi_apply (previousKey n j)))).prodMk
      (.of_eval fun j => measurable_pi_apply (remainingKey n j))))
  exact (measurable_from_prod_countable_left (f := fun z : Raw × ℕ => restartAt z.2 z.1) hs).comp
    (measurable_id.prodMk meas_indexOf)

private lemma restart_on_cell {n : ℕ} {x : Raw} (h : x ∈ cell n) :
    restart x = decode (prepend (x (.inl n) - waiting n (obs n x), tailAt n x)) := by
  rw [restart, index_eq h]; rfl

private lemma before_agree (n : ℕ) (x : Raw) : PrefixEq n (complete n (obs n x)) (encode x) := by
  have h := restored_agree n (splitAt n x).1 (splitAt n x).2.1 (splitAt n x).2.2
  change PrefixEq n _ (encode (reconstruct n (splitAt n x))) at h
  rwa [join_split] at h

private noncomputable def rewardOf (n : ℕ) (p : Past n) : ℝ × ℝ :=
  let z := complete n p
  (deadline n z, kinksUpTo n (epoch z) z.2 (deadline n z))

private lemma Regular.output_zero {x : Raw} (h : Regular x) :
    output 0 x = (pitRenewalTime gCoord aCoord 1 x,
      (pitKinks gCoord aCoord (pitRenewalTime gCoord aCoord 1 x) x : ℝ)) := by
  have hn : pitCount gCoord 0 x = 0 := count_in_gap (fun i => (h.gaps i).le) le_rfl (k := 0)
    ⟨(PoissonProcess.arrivalTime_zero _ _).le,
      by simpa [pitBirth, PoissonProcess.arrivalTime] using h.gaps 0⟩
  have hK : pitKinks gCoord aCoord 0 x = 0 := by
    simp [pitKinks, hn, kinksUpTo, IsResidentChangeTime]
  change (_ - 0, _ - (pitKinks gCoord aCoord 0 x : ℝ)) = _
  rw [hK]; simp

private lemma Regular.cell_cost {x : Raw} (h : Regular x) {n : ℕ} (hn : x ∈ cell n) :
    output 0 x = rewardOf n (obs n x) := by
  obtain ⟨hc, he, _⟩ := h.cell_spec hn
  have hpre := before_agree n x
  have hrev : PrefixEq n (encode x) (complete n (obs n x)) :=
    ⟨fun _ h' => (hpre.1 _ h').symm, fun _ h' h'' => (hpre.2 _ h' h'').symm⟩
  have ho : IsOrderedInput n (epoch (encode x)) (encode x).2 :=
    pitBirth_isOrdered h.gaps h.slopes n
  rw [h.output_zero]; unfold rewardOf pitKinks; rw [hc, he, ← hpre.deadline_eq]
  exact Prod.ext rfl (congrArg Nat.cast (hrev.kinks ho _))

private lemma Regular.shifted {x : Raw} (h : Regular x) (i : ℕ) :
    output (i + 1) x = output i (restart x) := by
  obtain ⟨n, hn⟩ := h.admitted
  obtain ⟨q, hcut, hr⟩ := h.cut hn
  obtain ⟨_, he, _⟩ := h.cell_spec hn
  refine (hcut.cycle_shift he hr h.future i).trans (cycle_coords (fun j => ?_) (fun j => ?_) i)
  · rw [restart_on_cell hn]; cases j with
    | zero =>
      change epoch (encode x) (n + 1) - deadline n (encode x) = x (.inl n) - waiting n (obs n x)
      rw [waiting, (before_agree n x).deadline_eq, (before_agree n x).epoch_eq le_rfl]
      simp [epoch, sum_range_succ]; ring
    | succ j => change x (.inl (n + (j + 1))) = x (.inl (n + 1 + j)); congr 2; omega
  · rw [restart_on_cell hn]; cases j <;> rfl

end Observe

-- Factor the stopped joint law by integrating within each birth interval.
section Factor

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private lemma fresh_law (μ γ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    HasLaw (decode ∘ prepend) (rawLaw μ γ) (μ.prod (rawLaw μ γ)) := by
  have henc := encode_law μ γ
  have hdec : HasLaw decode (rawLaw μ γ) (inputMeasure μ γ) := by
    refine ⟨meas_decode.aemeasurable, ?_⟩
    rw [← henc.map_eq, Measure.map_map meas_decode meas_encode, show decode ∘ encode = id from
      funext fun x => funext fun i => by cases i <;> rfl, Measure.map_id]
  exact hdec.comp (prepend_law μ γ)

private lemma output_meas {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Iic 0) = 0) : AEMeasurable (output 0) (rawLaw (expMeasure r) γ) := by
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  have hQ := raw_prob (expMeasure r) γ
  have L := raw_sampling (expMeasure r) γ
  have he := (first_epoch_moments hr hγ
    L.gaps L.gapInd L.marks L.markInd L.independent).1.aemeasurable
  have hk := (first_reward_moments hr hγ
    L.gaps L.gapInd L.marks L.markInd L.independent).1.aemeasurable
  exact (he.prodMk hk).congr ((ae_regular hr γ hγ).mono fun x hx => hx.output_zero.symm)

private lemma stopped_cell {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Iic 0) = 0) {C : Raw → ℝ × ℝ} (hC : Measurable C)
    (hag : C =ᵐ[rawLaw (expMeasure r) γ] output 0) (n : ℕ) (B : Set (ℝ × ℝ)) (D : Set Raw)
    (hB : MeasurableSet B) (hD : MeasurableSet D) :
    let Q := rawLaw (expMeasure r) γ
    Q (cell n ∩ (C ⁻¹' B ∩ restart ⁻¹' D)) = Q (cell n ∩ C ⁻¹' B) * Q D := by
  let μ := expMeasure r
  let Q := rawLaw μ γ
  let π := Q.map (obs n)
  let ν := μ.prod Q
  let J := reconstruct n
  let F := cell n ∩ C ⁻¹' B
  let H := cell n ∩ (C ⁻¹' B ∩ restart ⁻¹' D)
  let D' := (decode ∘ prepend) ⁻¹' D
  have hD' : MeasurableSet D' := (meas_decode.comp meas_prepend) hD
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  have hQ := raw_prob μ γ
  have hmF : MeasurableSet F := (meas_cell n).inter (hC hB)
  have hmH : MeasurableSet H := (meas_cell n).inter ((hC hB).inter (meas_restart hD))
  have hJ := join_law μ γ n
  have hfull : ∀ᵐ z ∂π.prod ν, Regular (J z) ∧ C (J z) = output 0 (J z) :=
    ae_of_ae_map hJ.measurable.aemeasurable (hJ.map_eq ▸ ((ae_regular hr γ hγ).and hag))
  have hfresh : ν D' = Q D := (fresh_law μ γ).measure_eq hD
  change Q H = Q F * Q D
  rw [← hJ.measure_preimage hmH.nullMeasurableSet, ← hJ.measure_preimage hmF.nullMeasurableSet,
    ← hfresh, Measure.prod_apply (hJ.measurable hmH), Measure.prod_apply (hJ.measurable hmF),
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hfull] with p hp
  let w := waiting n p
  let ok := selectable n p ∧ rewardOf n p ∈ B
  let Fp := Prod.mk p ⁻¹' (J ⁻¹' F)
  let Hp := Prod.mk p ⁻¹' (J ⁻¹' H)
  have hmem : ∀ᵐ u ∂ν, (u ∈ Fp ↔ ok ∧ w < u.1) ∧
      (u ∈ Hp ↔ (ok ∧ w < u.1) ∧ (u.1 - w, u.2) ∈ D') := by
    filter_upwards [hp] with u ⟨hreg, heq⟩
    let z := J (p, u)
    have hsplit : splitAt n z = (p, u) := split_join n _
    have hobs : obs n z = p := congrArg Prod.fst hsplit
    have h := cell_iff_prefix n p u.1 u.2
    by_cases hz : z ∈ cell n
    · have hgood := h.mp hz
      have hc : C z = rewardOf n p := heq.trans
        ((hreg.cell_cost hz).trans (congrArg (rewardOf n) hobs))
      have hr' : restart z = decode (prepend (u.1 - w, u.2)) := by
        rw [restart_on_cell hz]; congr 2
        exact Prod.ext (congrArg₂ (·-·) (congrArg (fun a : Past n × ℝ × Raw => a.2.1) hsplit)
          (congrArg (waiting n) hobs)) (congrArg (fun a : Past n × ℝ × Raw => a.2.2) hsplit)
      change ((z ∈ cell n ∧ C z ∈ B) ↔ _) ∧ ((z ∈ cell n ∧ C z ∈ B ∧ restart z ∈ D) ↔ _)
      simp only [hz, true_and, hc, hr', ok, hgood.1, hgood.2,
        w, D', Set.mem_preimage, Function.comp_apply]
      simp
    · change ((z ∈ cell n ∧ _) ↔ _) ∧ ((z ∈ cell n ∧ _) ↔ _)
      have hbad : ¬(ok ∧ w < u.1) := fun hh => hz (h.mpr ⟨hh.1.1, hh.2⟩)
      simp [hz, hbad]
  by_cases hok : ok
  · have heF : Fp =ᵐ[ν] Ioi w ×ˢ (univ : Set Raw) := hmem.mono fun u h => by
      simpa only [hok, true_and, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Ioi] using h.1
    have heH : Hp =ᵐ[ν] {u : ℝ × Raw | w < u.1 ∧ (u.1 - w, u.2) ∈ D'} := hmem.mono fun u h => by
      simpa only [hok, true_and, Set.mem_ofPred_eq] using h.2
    change ν Hp = ν Fp * ν D'
    rw [measure_congr heF, measure_congr heH, show ν (Ioi w ×ˢ univ) = μ (Ioi w) by simp [ν]]
    exact residual_section Q (show 0 < (r : ℝ) from hr) (wait_nn n p) hD'
  · have heF : Fp =ᵐ[ν] ∅ := hmem.mono fun u h => by
      simpa only [hok, false_and, Set.mem_empty_iff_false] using h.1
    have heH : Hp =ᵐ[ν] ∅ := hmem.mono fun u h => by
      simpa only [hok, false_and, Set.mem_empty_iff_false] using h.2
    change ν Hp = ν Fp * ν D'
    rw [measure_congr heF, measure_congr heH, measure_empty, zero_mul]

end Factor

-- Iterate the restart and transport the joint law back to the original sample space.
section CycleLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories

private lemma cycles_on_raw {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Iic 0) = 0) :
    let Q := rawLaw (expMeasure r) γ
    ∃ ν : Measure (ℝ × ℝ), (∀ i, HasLaw (output i) ν Q) ∧
      HasLaw (fun x i => output i x) (Measure.infinitePi (fun _ : ℕ => ν)) Q := by
  let Q := rawLaw (expMeasure r) γ
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  have hQ := raw_prob (expMeasure r) γ
  let C := (output_meas hr γ hγ).mk (output 0)
  have hm : Measurable C := (output_meas hr γ hγ).measurable_mk
  have he : output 0 =ᵐ[Q] C := (output_meas hr γ hγ).ae_eq_mk
  obtain ⟨hl, hi⟩ := sum_cells Q Q cell meas_cell cell_disjoint
    ((ae_regular hr γ hγ).mono fun _ hx => hx.admitted) hm.aemeasurable meas_restart.aemeasurable
    (stopped_cell hr γ hγ hm he.symm)
  have hf := hl.measurePreserving meas_restart
  let F (i : ℕ) := C ∘ restart^[i]
  obtain ⟨hind, hid⟩ := iid_of_restart hf hm hi
  have hfi (i : ℕ) : Measurable (F i) := hm.comp (hf.iterate i).measurable
  have ho (i : ℕ) : output i =ᵐ[Q] F i := by
    induction i with
    | zero => exact he
    | succ k ih =>
      have hcomp : ∀ᵐ x ∂Q, output k (restart x) = F k (restart x) :=
        ae_of_ae_map hl.aemeasurable (hl.map_eq ▸ ih)
      filter_upwards [ae_regular hr γ hγ, hcomp] with x hreg hc using (hreg.shifted k).trans hc
  let ν := Q.map C
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hQ
  have hfLaw (i : ℕ) : HasLaw (F i) ν Q := ⟨(hfi i).aemeasurable, (hid i).map_eq⟩
  have hout i : HasLaw (output i) ν Q := (hfLaw i).congr (ho i)
  exact ⟨ν, hout, (hind.congr fun i => (ho i).symm).hasLaw_infinitePi hout
    (.of_eval fun i => (hout i).aemeasurable)⟩

private lemma cycle_laws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ] (hγ : γ (Iic 0) = 0)
    (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P) (hGi : iIndepFun G P)
    (hA : ∀ i, HasLaw (A i) γ P) (hAi : iIndepFun A P)
    (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    iIndepFun (pitCycle G A) P ∧ ∀ i, IdentDistrib (pitCycle G A i) (pitCycle G A 0) P P := by
  let μ := expMeasure r
  have hμ := isProbabilityMeasure_expMeasure (show 0 < (r : ℝ) from hr)
  let X := decode ∘ pathInputs G A
  have henc := encode_law μ γ
  have hdec : HasLaw decode (rawLaw μ γ) (inputMeasure μ γ) := by
    refine ⟨meas_decode.aemeasurable, ?_⟩
    rw [← henc.map_eq, Measure.map_map meas_decode meas_encode, show decode ∘ encode = id from
      funext fun x => funext fun i => by cases i <;> rfl, Measure.map_id]
  have hX : HasLaw X (rawLaw μ γ) P := hdec.comp (inputs_law hr hG hGi hA hAi hGA)
  obtain ⟨ν, hν, hjoint⟩ := cycles_on_raw hr γ hγ
  have hsame (i : ℕ) (ω : Ω) : pitCycle G A i ω = output i (X ω) :=
    cycle_coords (G := G) (G' := gCoord) (A := A) (A' := aCoord) (ω := ω) (ω' := X ω)
      (fun _ => rfl) (fun _ => rfl) i
  have hsingle (i : ℕ) : HasLaw (pitCycle G A i) ν P :=
    ((hν i).comp hX).congr (ae_of_all _ (hsame i))
  have hp : HasLaw (fun ω i => pitCycle G A i ω) (Measure.infinitePi (fun _ : ℕ => ν)) P :=
    (hjoint.comp hX).congr (ae_of_all _ fun ω => funext fun i => hsame i ω)
  exact ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hsingle hp.aemeasurable).mpr hp,
    fun i => (hsingle i).identDistrib (hsingle 0)⟩

end CycleLaw

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories
open scoped NNReal ENNReal

/-- **Kinks of Poissonian interacting trajectories per unit time.** Let $G_0, G_1, \ldots$ be
independent exponential random variables of rate $r > 0$, let $A_0, A_1, \ldots$ be independent
random variables with the law $\gamma$, a probability measure on $\mathbb{R}$ with
$\gamma((-\infty, 0]) = 0$, and let $G$ and $A$ be independent. For the system with the birth times
$T_i = G_0 + \cdots + G_{i-1}$ and the initial slopes $A_i$, let $K_T$ be the number of kinks up to
the time $T$ and $E_0 = 0, E_1, E_2, \ldots$ the renewal extinction times. Then the renewal cycles,
the pairs $(E_{i+1} - E_i, K_{E_{i+1}} - K_{E_i})$, are independent and identically distributed;
$E_1$ and $K_{E_1}$ are integrable with positive means; and
$K_T / T \to \mathbb{E}\, K_{E_1} / \mathbb{E}\, E_1$ almost surely as $T \to \infty$.

Source's version: Corollary 3.7 states the limit, in $(0, \infty)$ for every $\gamma$. Its proof
states that the kink counts form a renewal reward process with the renewal times $E_i$, with i.i.d.
increments at the $E_i$ that are independent of the $E_i$; here the cycles are stated in the
pairwise form, the pairs of cycle lengths and cycle kink counts being i.i.d.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Corollary 3.7, Equation (11), and the proofs of Proposition 3.5
and Corollary 3.7 (Section 4.4); numbering of arXiv:2502.11561v4 (the version read). -/
public theorem pit_kinks_div_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Set.Iic 0) = 0) (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hGind : iIndepFun G P) (hA : ∀ i, HasLaw (A i) γ P) (hAind : iIndepFun A P)
    (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    iIndepFun (pitCycle G A) P ∧ (∀ i, IdentDistrib (pitCycle G A i) (pitCycle G A 0) P P) ∧
      Integrable (pitRenewalTime G A 1) P ∧ 0 < ∫ ω, pitRenewalTime G A 1 ω ∂P ∧
      Integrable (fun ω => (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ)) P ∧
      0 < ∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P ∧
      ∀ᵐ ω ∂P, Tendsto (fun T => (pitKinks G A T ω : ℝ) / T) atTop
        (𝓝 ((∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P) /
          ∫ ω, pitRenewalTime G A 1 ω ∂P)) := by
  obtain ⟨hind, hid⟩ := cycle_laws P hr γ hγ G A hG hGind hA hAind hGA
  obtain ⟨ht, htpos⟩ := first_epoch_moments hr hγ hG hGind hA hAind hGA
  obtain ⟨hk, hkpos⟩ := first_reward_moments hr hγ hG hGind hA hAind hGA
  exact ⟨hind, hid, ht, htpos, hk, hkpos, kink_rate_of_iid hr hγ hG hGind hA hAind hGA hind hid⟩

end WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
