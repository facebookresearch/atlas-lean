/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.SeedingMeasure

/-!
# The variance of a seeded population

Fix `t ≥ 0` and a deterministic source `f` that is nonnegative and integrable on `[0, t]`.
Let `Z(t)` be the seeded count and `Y(u)` the count at age `u` from one founder with birth and
death rates `b, d ≥ 0`. Then `Z(t)` is square-integrable and
`Var(Z(t)) = ∫₀ᵗ f(s) E[Y(t - s)²] ds`. The integrand uses the raw second moment of one clone,
not its variance.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive ProbabilityTheory.PoissonFutureReward
open Domains.Biology.CancerGenomics.SequentialMutants MathlibExt.Probability.LinearBirthDeath
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal ENNReal

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MeasureTheory ProbabilityTheory Set Finset Filter Topology Real
open scoped NNReal ENNReal

private abbrev gap (a j : ℕ) (u : ℕ → ℝ) := epoch j (fun l => u (a + l))
private lemma epoch_add (i j : ℕ) (u : ℕ → ℝ) :
    epoch (i + 1 + j) u = epoch i u + gap (i + 1) j u := by
  unfold gap epoch PoissonProcess.arrivalTime
  rw [Nat.add_assoc, sum_range_add]

private lemma measurable_gap (a j : ℕ) : Measurable (gap a j) := by
  unfold gap epoch PoissonProcess.arrivalTime
  fun_prop

/-- The exponential gap law at rate one is a probability measure. -/
local instance expOneProbability : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos

private lemma gap_pair (i j : ℕ) :
    MeasurePreserving (fun u : ℕ → ℝ => (epoch i u, gap (i + 1) j u))
      (Measure.infinitePi fun _ : ℕ => expMeasure 1)
      ((gammaMeasure (i + 1) 1).prod (gammaMeasure (j + 1) 1)) := by
  let P := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let X (n : ℕ) (u : ℕ → ℝ) := u n
  have hX (i : ℕ) : HasLaw (X i) (expMeasure 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw
  have hind : iIndepFun X P := iIndepFun_infinitePi (X := fun _ (v : ℝ) => v) fun _ => measurable_id
  have h1 := PoissonProcess.hasLaw_arrivalTime (r := 1) one_pos hX hind i
  have h2 := PoissonProcess.hasLaw_arrivalTime (r := 1) one_pos (fun k => hX (i + 1 + k))
    (hind.precomp (g := fun k => i + 1 + k) (fun _ _ h => Nat.add_left_cancel h)) j
  have hdis : Disjoint (Set.Iio (i + 1)) (Set.Ici (i + 1)) := Set.disjoint_left.mpr fun x h₁ h₂ =>
    (show x < i + 1 from h₁).not_ge h₂
  have hd := hind.indepFun_set _ _ hdis fun n => measurable_pi_apply n
  let F (u : Set.Iio (i + 1) → ℝ) := ∑ k : Fin (i + 1), u ⟨k.val, k.isLt⟩
  let G (u : Set.Ici (i + 1) → ℝ) := ∑ k ∈ range (j + 1), u ⟨i + 1 + k, by simp⟩
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hi : IndepFun (epoch i) (gap (i + 1) j) P := by
    convert hd.comp hF hG using 1
    · funext u
      simp [epoch, PoissonProcess.arrivalTime, F, X, Fin.sum_univ_eq_sum_range]
    · rfl
  have hm : Measurable (epoch i) := by unfold epoch PoissonProcess.arrivalTime; fun_prop
  exact ⟨hm.prodMk (measurable_gap ..), (IndepFun.hasLaw_prod h1 h2 hi).map_eq⟩

/-- Reward at one arrival, using its own epoch and independent mark. -/
abbrev obs (G : ℝ × Steps 1 → ℝ≥0∞) (k : ℕ) (w : SeedInput) := G (epoch k w.1, w.2 k)
/-- A measurable reward evaluated at an indexed arrival and its mark is measurable. -/
lemma measurable_obs {G : ℝ × Steps 1 → ℝ≥0∞} (hG : Measurable G) (k : ℕ) :
    Measurable (obs G k) := by
  have he : Measurable (epoch k) := by unfold epoch PoissonProcess.arrivalTime; fun_prop
  exact hG.comp ((he.comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- Mean of a nonnegative reward over the mark of a single arrival. -/
abbrev markMean (Q : Measure (Steps 1)) (G : ℝ × Steps 1 → ℝ≥0∞) (u : ℝ) := ∫⁻ y, G (u, y) ∂Q
private abbrev erlang (i : ℕ) := gammaMeasure (i + 1) 1
/-- The law of an indexed arrival epoch is a probability measure. -/
local instance erlangProb (i : ℕ) : IsProbabilityMeasure (gammaMeasure ((i : ℝ) + 1) 1) :=
  isProbabilityMeasure_gammaMeasure (by positivity) one_pos

private lemma pair_term (b d : ℝ≥0) {G H : ℝ × Steps 1 → ℝ≥0∞} (hG : Measurable G) (hH :
    Measurable H)
    (i j : ℕ) : let Q := exactMeasure (cloneRates b d) 1
    (∫⁻ w, obs G i w * obs H (i + 1 + j) w ∂seedInputMeasure b d) =
      ∫⁻ u, ∫⁻ v, markMean Q G u * markMean Q H (u + v) ∂erlang j ∂erlang i := by
  let Q := exactMeasure (cloneRates b d) 1
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  let Y (k : ℕ) (w : ℕ → Steps 1) := w k
  have hi : iIndepFun Y R := iIndepFun_infinitePi (X := fun _ (v : Steps 1) => v) fun _ =>
    measurable_id
  have hY (k : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k).hasLaw
  have hdist : i ≠ i + 1 + j := by omega
  have hmp : MeasurePreserving (fun w : ℕ → Steps 1 => (w i, w (i + 1 + j))) R (Q.prod Q) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),
      (IndepFun.hasLaw_prod (hY _) (hY _) (hi.indepFun hdist)).map_eq⟩
  let J (p : (ℝ × ℝ) × (Steps 1 × Steps 1)) := G (p.1.1, p.2.1) * H (p.1.1 + p.1.2, p.2.2)
  have hJ : Measurable J := (hG.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hH.comp ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd.snd))
  have h := ((gap_pair i j).prod hmp).lintegral_comp hJ
  unfold obs
  simp_rw [epoch_add i j]
  refine h.trans ?_
  rw [lintegral_prod J hJ.aemeasurable, lintegral_prod _ hJ.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro v
  exact lintegral_prod_mul (μ := Q) (ν := Q) (f := fun y => G (u, y))
    (g := fun y => H (u + v, y)) ((hG.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    ((hH.comp (measurable_const.prodMk measurable_id)).aemeasurable)

private lemma integrate_erlang_pair (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∑' i : ℕ, ∑' j : ℕ, ∫⁻ u, ∫⁻ v, F (u, v) ∂erlang j ∂erlang i) =
      ∫⁻ u in Set.Ici 0, ∫⁻ v in Set.Ici 0, F (u, v) := by
  have inner (u : ℝ) : (∑' j : ℕ, ∫⁻ v, F (u, v) ∂erlang j) = ∫⁻ v in Set.Ici 0, F (u, v) := by
    rw [← lintegral_sum_measure, sum_gamma]
  simp_rw [← lintegral_tsum (f := fun j (u : ℝ) => ∫⁻ v, F (u, v) ∂erlang j)
    (fun j => (hF.lintegral_prod_right' (ν := erlang j)).aemeasurable), inner]
  rw [← lintegral_sum_measure, sum_gamma]

private lemma ordered_pairs (b d : ℝ≥0) {G H : ℝ × Steps 1 → ℝ≥0∞} (hG : Measurable G) (hH :
    Measurable H) :
    let Q := exactMeasure (cloneRates b d) 1
    (∫⁻ w, ∑' i : ℕ, ∑' j : ℕ, obs G i w * obs H (i + 1 + j) w ∂seedInputMeasure b d) =
      ∫⁻ u in Set.Ici 0, ∫⁻ v in Set.Ici 0, markMean Q G u * markMean Q H (u + v) := by
  dsimp only
  have hpair (i j : ℕ) := (measurable_obs hG i).mul (measurable_obs hH (i + 1 + j))
  rw [lintegral_tsum (f := fun i (w : SeedInput) => ∑' j, obs G i w * obs H (i + 1 + j) w)
    (fun i => (Measurable.tsum (hpair i)).aemeasurable)]
  let Q := exactMeasure (cloneRates b d) 1
  let F (p : ℝ × ℝ) := markMean Q G p.1 * markMean Q H (p.1 + p.2)
  have hF : Measurable F := (hG.lintegral_prod_right'.comp measurable_fst).mul
    (hH.lintegral_prod_right'.comp (measurable_fst.add measurable_snd))
  refine Eq.trans ?_ (integrate_erlang_pair F hF)
  refine tsum_congr fun i => ?_
  rw [lintegral_tsum (f := fun j w => obs G i w * obs H (i + 1 + j) w)
    (fun j => (hpair i j).aemeasurable)]
  exact tsum_congr fun j => pair_term b d hG hH i j

end

section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal

private abbrev posVol : Measure ℝ := volume.restrict (Ici (0 : ℝ))
private abbrev up (g : ℝ → ℝ≥0∞) (u v : ℝ) := if u < v then g u * g v else 0

private lemma shifted_half (g : ℝ → ℝ≥0∞) (u : ℝ) (hu : 0 ≤ u) :
    (∫⁻ v, g u * g (u + v) ∂posVol) = ∫⁻ v, up g u v ∂posVol := by
  let h (v : ℝ) := g u * g v
  have htrans := lintegral_add_left_eq_self (μ := volume) ((Ici u).indicator h) u
  have hfun : (fun v => (Ici u).indicator h (u + v)) = (Ici 0).indicator (fun v => h (u + v)) := by
    funext v; simp [indicator]
  rw [hfun, lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Ici] at htrans
  refine htrans.trans ?_
  change _ = ∫⁻ v, (Ioi u).indicator h v ∂posVol
  have hsub : Ioi u ⊆ Ici 0 := fun _ hv => hu.trans (le_of_lt hv)
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr hsub, restrict_Ioi_eq_restrict_Ici]

private lemma twice_ordered (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u, ∫⁻ v, g u * g (u + v) ∂posVol ∂posVol) +
    (∫⁻ u, ∫⁻ v, g u * g (u + v) ∂posVol ∂posVol) = (∫⁻ u, g u ∂posVol) ^ 2 := by
  have hshift : (∫⁻ u, ∫⁻ v, g u * g (u + v) ∂posVol ∂posVol) = ∫⁻ u, ∫⁻ v,
    up g u v ∂posVol ∂posVol :=
    lintegral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun u hu => shifted_half g u hu)
  rw [hshift]
  have hm : Measurable (Function.uncurry (up g)) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((hg.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const
  nth_rw 2 [lintegral_lintegral_swap (μ := posVol) (ν := posVol) hm.aemeasurable]
  rw [← lintegral_add_left (f := fun u => ∫⁻ v, up g u v ∂posVol) hm.lintegral_prod_right', sq,
    ← lintegral_lintegral_mul (μ := posVol) (ν := posVol) hg.aemeasurable hg.aemeasurable]
  apply lintegral_congr
  intro u
  rw [← lintegral_add_left (f := fun v => up g u v)
    (hm.comp (measurable_const.prodMk measurable_id))]
  apply lintegral_congr_ae
  have hn : ∀ᵐ v ∂posVol, v ≠ u := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hn] with v hv
  rcases lt_or_gt_of_ne hv with h | h <;> simp [up, h, (not_lt_of_ge h.le), mul_comm]

private lemma square_sum (a : ℕ → ℝ≥0∞) :
    (∑' i, a i) ^ 2 = (∑' i, (a i) ^ 2) + ((∑' i, ∑' j, a i * a (i + 1 + j)) +
      (∑' i, ∑' j, a i * a (i + 1 + j))) := by
  let D (i j : ℕ) := if i=j then a i ^ 2 else 0
  let U (i j : ℕ) := if i<j then a i * a j else 0
  have hsplit (i j : ℕ) : a i * a j = D i j + (U i j + U j i) := by
    rcases lt_trichotomy i j with hl | rfl | hg
    · simp [D, U, hl, hl.ne, not_lt.mpr hl.le]
    · simp [D, U, sq]
    · simp [D, U, hg, hg.ne', not_lt.mpr hg.le, mul_comm]
  have hdiag (i : ℕ) : ∑' j, D i j = a i ^ 2 := tsum_ite_eq' i (fun _ => a i ^ 2)
  have htail (i : ℕ) : ∑' j, U i j = ∑' k, a i * a (i + 1 + k) := by
    have hsub : Function.support (U i) ⊆ Set.range (fun k => i + 1 + k) := by
      intro j hj
      have hl : i < j := by by_contra h; exact hj (by simp [U, h])
      exact ⟨j - (i + 1), Nat.add_sub_of_le hl⟩
    have hi : Function.Injective (fun k => i + 1 + k) := fun _ _ h => Nat.add_left_cancel h
    rw [← hi.tsum_eq hsub]
    exact tsum_congr fun j => ite_eq_left (by omega)
  calc
    (∑' i, a i) ^ 2 = ∑' i, ∑' j, a i * a j := by simp only [sq, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right]
    _ = (∑' i, a i ^ 2) + ((∑' i, ∑' j, U i j) + (∑' i, ∑' j, U j i)) :=
      by simp_rw [hsplit, tsum_add, hdiag]
    _ = _ := by rw [tsum_comm (f := fun i j => U j i)]; simp_rw [htail]

open Domains.Biology.CancerGenomics.SequentialMutants in
private lemma campbell_square (b d : ℝ≥0) {G : ℝ × Steps 1 → ℝ≥0∞} (hG : Measurable G) :
    let μ := seedInputMeasure b d
    (∫⁻ w, (∑' i, obs G i w) ^ 2 ∂μ) = (∫⁻ w, ∑' i, (obs G i w) ^ 2 ∂μ) +
      (∫⁻ w, ∑' i, obs G i w ∂μ) ^ 2 := by
  let μ := seedInputMeasure b d
  let Q := exactMeasure (cloneRates b d) 1
  let F (w : SeedInput) := ∑' i, ∑' j, obs G i w * obs G (i + 1 + j) w
  have hF : Measurable F := Measurable.tsum fun i => Measurable.tsum fun j =>
    (measurable_obs hG i).mul (measurable_obs hG (i + 1 + j))
  have hD : Measurable (fun w : SeedInput => ∑' i, (obs G i w) ^ 2) := Measurable.tsum fun i =>
    (measurable_obs hG i).pow_const 2
  simp_rw [square_sum]
  rw [lintegral_add_left hD]
  congr 1
  change (∫⁻ w, F w + F w ∂μ) = _
  rw [lintegral_add_left hF, show (∫⁻ w, F w ∂μ) = _ from ordered_pairs b d hG hG,
    marked_campbell b d G hG]
  exact twice_ordered (markMean Q G) hG.lintegral_prod_right'

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.LinearBirthDeath
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- Size at observation time of a clone seeded at the marked time. -/
def countMark (b d : ℝ≥0) (t : ℝ) (p : ℝ × Steps 1) : ℝ≥0∞ := cellCount (cloneRates b d) 1 1 p.2
    (t - p.1)
/-- A mark evaluated at physical arrival time, zero for arrivals beyond the observation horizon. -/
def clipped (f : ℝ → ℝ) (t : ℝ) (H : ℝ × Steps 1 → ℝ≥0∞) (p : ℝ × Steps 1) :=
  if p.1 ≤ prim f t then H (cutInv (prim f) t p.1, p.2) else 0
/-- The age-dependent count mark is measurable in the arrival time and the sampled mark. -/
lemma meas_countMark (b d : ℝ≥0) (t : ℝ) : Measurable (countMark b d t) :=
  measurable_from_nat.comp ((measurable_cellCount b d).comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd))
/-- Clipping a measurable reward by the cumulative clock preserves measurability. -/
lemma meas_clipped {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    {H : ℝ × Steps 1 → ℝ≥0∞} (hH : Measurable H) : Measurable (clipped f t H) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) (hH.comp
    (((mono_cutInv ht (cont_prim ht hi)).measurable.comp measurable_fst).prodMk measurable_snd))
      measurable_const

private lemma obs_clipped {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (H : ℝ × Steps 1 → ℝ≥0∞) (k : ℕ) (w : SeedInput) : obs (clipped f t H) k w =
      if epoch k w.1 ≤ prim f t then H (seedTime f w.1 k, w.2 k) else 0 := by
  unfold obs clipped
  split_ifs with hv
  · rw [cutInv_epoch ht (cont_prim ht hi) k w.1 hv]
  · rfl

/-- The nonnegative sum of marked clone counts agrees almost surely with the concrete real
population. -/
lemma count_sum {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t) (b d : ℝ≥0)
    (w : SeedInput) :
    (∑' k, obs (clipped f t (countMark b d t)) k w).toReal = seededClones f b d w t := by
  simp_rw [obs_clipped ht hi]
  rw [ENNReal.tsum_toReal_eq (fun k => by split_ifs <;> simp [countMark])]
  apply tsum_congr
  intro k
  change (if epoch k w.1 ≤ prim f t then countMark b d t _ else 0).toReal =
    if epoch k w.1 ≤ prim f t then (cellCount (cloneRates b d) 1 1 (w.2 k) (t - seedTime f w.1 k) :
      ℝ) else 0
  split_ifs <;> simp [countMark]

private lemma count_power_mean {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi :
    IntervalIntegrable f volume 0 t)
    (hp : ∀ x ∈ Icc 0 t, 0 ≤ f x) (b d : ℝ≥0) (n : ℕ) (hn : n ≠ 0) (m : ℝ → ℝ)
    (hc : Continuous m)
    (hm : ∀ s ∈ Ioc 0 t, let Y := fun y => (cellCount (cloneRates b d) 1 1 y (t - s) : ℝ) ^ n
      let Q := exactMeasure (cloneRates b d) 1
      Integrable Y Q ∧ (∫ y, Y y ∂Q) = m s) :
    (∫⁻ w, ∑' k, obs (clipped f t (countMark b d t)) k w ^ n ∂seedInputMeasure b d) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, f s * m s) := by
  let H (p : ℝ × Steps 1) := countMark b d t p ^ n
  have heq (k : ℕ) (w : SeedInput) : obs (clipped f t (countMark b d t)) k w ^ n =
      (if epoch k w.1 ≤ prim f t then H (seedTime f w.1 k, w.2 k) else 0) := by
    rw [obs_clipped ht hi]; split_ifs <;> simp [H, hn]
  have hinner (s : ℝ) (hs : s ∈ Ioc 0 t) : markMean (exactMeasure (cloneRates b d) 1) H s =
    ENNReal.ofReal (m s) := by
    rw [← (hm s hs).2, ofReal_integral_eq_lintegral_ofReal (hm s hs).1
      (ae_of_all _ fun y => pow_nonneg (Nat.cast_nonneg _) _)]
    simp [markMean, H, countMark]
  have hnon (s : ℝ) (hs : s ∈ Ioc 0 t) : 0 ≤ m s :=
    by rw [← (hm s hs).2]; apply integral_nonneg; intro; positivity
  simp_rw [heq]
  rw [physical_campbell ht hi hp b d H ((meas_countMark b d t).pow_const n),
    intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal (hi.mul_continuousOn hc.continuousOn).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => mul_nonneg (hp _ ⟨hs.1.le, hs.2⟩)
        (hnon s hs))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change ENNReal.ofReal (f s) * markMean _ H s = _
  rw [hinner s hs, ENNReal.ofReal_mul (hp _ ⟨hs.1.le, hs.2⟩)]

/-- Raw second moment of the count of a single founder at age `u`. -/
def cloneSecond (b d : ℝ≥0) (u : ℝ) := exp (((b : ℝ) - d) * u) *
    (1 + 2 * ((b : ℝ) * area ((b : ℝ) - d) u))

/-- The seeded count belongs to `L²`; its variance integrates the single-clone raw second moment
against source intensity. -/
lemma seeded_variance {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t)
    (hp : ∀ x ∈ Icc 0 t, 0 ≤ f x) (b d : ℝ≥0) :
    let Z (w : SeedInput) := seededClones f b d w t
    let μ := seedInputMeasure b d
    MemLp Z 2 μ ∧ Var[Z; μ] = ∫ s in (0 : ℝ)..t, f s * cloneSecond b d (t - s) := by
  let μ := seedInputMeasure b d
  let Z := fun w => seededClones f b d w t
  let G := clipped f t (countMark b d t)
  let S (w : SeedInput) := ∑' i, obs G i w
  let m (s : ℝ) := exp (((b : ℝ) - d) * (t - s))
  let m₂ (s : ℝ) := cloneSecond b d (t - s)
  let A := ∫ s in (0 : ℝ)..t, f s * m s
  let B := ∫ s in (0 : ℝ)..t, f s * m₂ s
  have hG : Measurable G := meas_clipped ht hi (meas_countMark b d t)
  have hS : Measurable S := Measurable.tsum fun i => measurable_obs hG i
  have hZ : (fun w => (S w).toReal) = Z := funext (count_sum ht hi b d)
  have ha : Continuous (area ((b : ℝ) - d)) := continuous_iff_continuousAt.2 fun u =>
    (area_deriv _ u).continuousAt
  have hm : Continuous m := by unfold m; fun_prop
  have hm₂ : Continuous m₂ := by unfold m₂ cloneSecond; fun_prop (disch := assumption)
  have h₁ : (∫⁻ w, S w ∂μ) = ENNReal.ofReal A := by
    have h := count_power_mean ht hi hp b d 1 one_ne_zero m hm (fun s hs => by
      simpa only [pow_one] using single_clone_mean b d (sub_nonneg.mpr hs.2))
    simpa only [S, G, pow_one] using h
  have h₂ := count_power_mean ht hi hp b d 2 (by decide) m₂ hm₂ (fun s hs =>
    single_clone_moment b d (sub_nonneg.mpr hs.2) (fun n : ℕ => sq_nonneg (n : ℝ))
      (hasSum_sq_prob b.coe_nonneg (sub_nonneg.mpr hs.2)))
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hp _ hs)
    (exp_pos _).le
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hp _ hs) (by
    have hage := area_nonneg ((b : ℝ) - d) (sub_nonneg.mpr hs.2); unfold m₂ cloneSecond; positivity)
  have he : (∫⁻ w, S w ^ 2 ∂μ) = ENNReal.ofReal B + ENNReal.ofReal A ^ 2 := by
    refine (campbell_square b d hG).trans ?_
    rw [show (∫⁻ w, ∑' i, obs G i w ^ 2 ∂μ) = ENNReal.ofReal B from h₂, h₁]
  have hfin : (∫⁻ w, S w ^ 2 ∂μ) ≠ ⊤ := by rw [he]; finiteness
  have hae := ae_lt_top (hS.pow_const 2) hfin
  have hz₂ : (fun w => (S w ^ 2).toReal) = fun w => Z w ^ 2 := by
    funext w; rw [ENNReal.toReal_pow, congrFun hZ w]
  have hi₂ := (integrable_toReal_iff (hS.pow_const 2).aemeasurable (hae.mono fun _ h => h.ne)).2
    hfin
  rw [hz₂] at hi₂
  have hmean := seeded_mean ht hi hp b d
  have hL := (memLp_two_iff_integrable_sq hmean.1.aestronglyMeasurable).2 hi₂
  refine ⟨hL, ?_⟩
  rw [variance_eq_sub hL]
  change (∫ w, Z w ^ 2 ∂μ) - (∫ w, Z w ∂μ) ^ 2 = B
  rw [← hz₂, integral_toReal (hS.pow_const 2).aemeasurable hae, he,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB, show (∫ w, Z w ∂μ) = A from hmean.2]
  ring

end

/-- Two observation horizons give the same first hitting time for a clock level already reached
at the earlier horizon. -/
lemma cut_coherent {f : ℝ → ℝ} {s t v : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (his : IntervalIntegrable f volume 0 s) (hit : IntervalIntegrable f volume 0 t) (hA : prim f s ≤
      prim f t)
    (hv : v ≤ prim f s) : cutInv (prim f) s v = cutInv (prim f) t v := by
  have h₁ := cutLeast hs (cont_prim hs his) v
  have h₂ := cutLeast (hs.trans hst) (cont_prim (hs.trans hst) hit) v
  have hle : cutInv (prim f) t v ≤ cutInv (prim f) s v := h₂.2
    ⟨⟨h₁.1.1.1, h₁.1.1.2.trans hst⟩, (min_le_left ..).trans ((min_eq_left hv).ge.trans h₁.1.2)⟩
  exact le_antisymm (h₁.2 ⟨⟨h₂.1.1.1, hle.trans h₁.1.1.2⟩,
    (min_le_left ..).trans ((min_eq_left (hv.trans hA)).ge.trans h₂.1.2)⟩) hle

/-- The count contribution of one arrival by the observation cutoff, in cumulative-clock
coordinates. -/
abbrev populationMark (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ) := clipped f t (countMark b d t)

/-- Seeded population at a fixed time as a real-valued random variable. -/
abbrev populationAt (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ) := fun w => seededClones f b d w t
/-- Nonnegative extended-real sum of the observed count contributions. -/
abbrev populationSum (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ) (w : SeedInput) := ∑' i,
    obs (populationMark f b d t) i w

/-- The expected sum of marks is the population mean; the expected sum of their squares is its
variance. -/
lemma mark_integrals (f : ℝ → ℝ) (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (hi :
    IntervalIntegrable f volume 0 t)
    (hp : ∀ u, 0 ≤ u → 0 ≤ f u) : let μ := seedInputMeasure b d; let Z := populationAt f b d t
    (∫⁻ w, populationSum f b d t w ∂μ) = ENNReal.ofReal (∫ w, Z w ∂μ) ∧
    (∫⁻ w, ∑' i, (obs (populationMark f b d t) i w) ^ 2 ∂μ) = ENNReal.ofReal (Var[Z;μ]) := by
  have hf (u : ℝ) (hu : u ∈ Icc 0 t) := hp u hu.1
  have hc : Continuous (area ((b : ℝ) - d)) := continuous_iff_continuousAt.2
    (fun u => (area_deriv _ u).continuousAt)
  constructor
  · rw [(seeded_mean ht hi hf b d).2]
    have h := count_power_mean ht hi hf b d 1 one_ne_zero (fun s => exp (((b : ℝ) - d) * (t - s)))
      (by fun_prop) (fun s hs => by
        simpa only [pow_one] using single_clone_mean b d (sub_nonneg.mpr hs.2))
    simpa only [pow_one] using h
  · rw [(seeded_variance ht hi hf b d).2]
    exact count_power_mean ht hi hf b d 2 (by decide) (fun s => cloneSecond b d (t - s))
      (by unfold cloneSecond; fun_prop (disch := assumption)) (fun s hs => single_clone_moment b d
        (sub_nonneg.mpr hs.2) (fun n : ℕ => sq_nonneg (n : ℝ))
          (hasSum_sq_prob b.coe_nonneg (sub_nonneg.mpr hs.2)))

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
