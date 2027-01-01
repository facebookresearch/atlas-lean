/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MLSupertree.Risk
import MathlibExt.Topology.MetricSpace.BoxCoveringNumbers
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.HausdorffMeasure
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform concentration of the supertree likelihood risk -/

open Finset MeasureTheory Metric
open scoped NNReal UniformConvergence

namespace Domains.Biology.Phylogenetics.MLSupertree

section Geometry

variable {S : Type} [Fintype S] [DecidableEq S] {g₀ : ℝ}

private abbrev Cube (ι : Type) (g : ℝ) := Set.Icc (0 : ι → ℝ) (fun _ => g)

private theorem cube_net {ι : Type} [Fintype ι] (hg : 0 < g₀) {k : ℕ} (hk : 0 < k) :
    ∃ N : Finset (Cube ι g₀), N.card ≤ k ^ Fintype.card ι ∧
      ∀ x : Cube ι g₀, ∃ z ∈ N, dist x z ≤ g₀ / k := by
  classical
  let r : ℝ≥0 := ⟨g₀ / k, by positivity⟩
  have hr : 0 < r := show 0 < g₀ / (k : ℝ) by positivity
  have hlu : (0 : ι → ℝ) ≤ fun _ => g₀ := fun _ => hg.le
  have hcount : coveringNumber r (Cube ι g₀) ≤ ↑(k ^ Fintype.card ι) := by
    obtain ⟨hi, he, _⟩ := BoxCoveringNumbers.box_counts hlu hr
    rw [Cube, hi, ← he]
    refine (BoxCoveringNumbers.budget_iff hlu hr _).mpr
      ⟨fun _ => k, fun _ => hk, by simp, fun i => ?_⟩
    change g₀ - 0 ≤ 2 * (g₀ / k) * (k : ℝ)
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith
  have hfin := ne_top_of_le_ne_top (by simp) hcount
  let C := minimalCover r (Cube ι g₀)
  let _ : Fintype C := finite_minimalCover.fintype
  let f : C → Cube ι g₀ := fun z => ⟨z.val, minimalCover_subset z.property⟩
  refine ⟨univ.image f, card_image_le.trans ?_, fun x => ?_⟩
  · rw [card_univ]
    have hcard : ENat.card C ≤ ↑(k ^ Fintype.card ι) :=
      (encard_minimalCover hfin).le.trans hcount
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  · obtain ⟨z, hz, hd⟩ := Set.mem_iUnion₂.mp
      (isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover hfin) x.property)
    exact ⟨f ⟨z, hz⟩, mem_image_of_mem _ (mem_univ _), hd⟩

private abbrev Profile (S : Type) := Sym2 (Finset S)

private def support (T : BoundedTree (univ : Finset S) g₀) : Set (Profile S) :=
  {a | 0 < T.val.length a}

private abbrev Faces (S : Type) [Fintype S] [DecidableEq S] (g : ℝ) :=
  Set.range (support (S := S) (g₀ := g))

private noncomputable def chart (s : Faces S g₀) (x : Cube (Profile S) g₀) :
    BoundedTree (univ : Finset S) g₀ := by
  classical
  let l (a : Profile S) := if a ∈ s.val then x.val a else 0
  have hp (a) (h : 0 < l a) : 0 < s.property.choose.val.length a := by
    change a ∈ support s.property.choose
    rw [s.property.choose_spec]
    by_contra ha
    simp [l, ha] at h
  refine ⟨⟨l, ?_, fun a h => s.property.choose.val.split_of_pos a (hp a h),
    fun A B C D h h' => s.property.choose.val.compatible A B C D (hp _ h) (hp _ h')⟩, ?_⟩
  · intro a
    exact ite_nonneg (x.property.1 a) le_rfl
  · intro a
    dsimp only [l]
    split
    · exact x.property.2 a
    · exact (x.property.1 a).trans (x.property.2 a)

private theorem tree_eq {T U : BoundedTree (univ : Finset S) g₀}
    (h : ∀ a, T.val.length a = U.val.length a) : T = U := by
  apply Subtype.ext
  obtain ⟨⟨l, _, _, _⟩, _⟩ := T
  obtain ⟨⟨l', _, _, _⟩, _⟩ := U
  have : l = l' := funext h
  cases this
  rfl

private theorem chart_surjective (T : BoundedTree (univ : Finset S) g₀) :
    ∃ s : Faces S g₀, ∃ x : Cube (Profile S) g₀, chart s x = T := by
  classical
  refine ⟨⟨support T, T, rfl⟩, ⟨T.val.length, T.val.nonneg, T.property⟩, tree_eq fun a => ?_⟩
  change (if a ∈ support T then T.val.length a else 0) = T.val.length a
  exact ite_eq_left_iff.mpr fun h => le_antisymm (T.val.nonneg a) (not_lt.mp h)

private theorem chart_distance (s : Faces S g₀) (x z : Cube (Profile S) g₀) :
    (chart s x).val.bhvDistance (chart s z).val ≤
      Real.sqrt (Fintype.card (Profile S)) * dist x z := by
  classical
  let T := (chart s x).val
  let U := (chart s z).val
  have horth : T.SameOrthant U := by
    refine ⟨s.property.choose.val, fun a h => ?_⟩
    change a ∈ support s.property.choose
    rw [s.property.choose_spec]
    by_contra ha
    simp [T, U, chart, ha] at h
  calc
    _ ≤ T.segmentLength U := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d ⟨n, p, _, _, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      · let p : Fin 2 → Tree (univ : Finset S) := Fin.cases T (fun _ => U)
        refine ⟨1, p, rfl, rfl, fun i => ?_, ?_⟩
        · rw [Subsingleton.elim i 0]
          exact horth
        · rw [Fin.sum_univ_one]
          rfl
    _ ≤ Real.sqrt (∑ _a : Profile S, dist x z ^ 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      by_cases ha : a ∈ s.val
      · simpa [T, U, chart, ha, Real.dist_eq, Subtype.dist_eq] using
          dist_le_pi_dist x.val z.val a
      · simp [T, U, chart, ha]
    _ = _ := by simp [Real.sqrt_mul, Real.sqrt_sq dist_nonneg]

private theorem global_bound {X Y : Type} [MetricSpace X] [CompactSpace X]
    [PreconnectedSpace X] [EMetricSpace Y] {f : X → Y} (h : LocallyLipschitz f) :
    ∃ K, LipschitzWith K f := by
  have hc := isPreconnected_range h.continuous
  let _ : MetricSpace (Set.range f) := EMetricSpace.toMetricSpace
    (fun x y => hc.edist_ne_top x.property y.property)
  have hr : LocallyLipschitz (Set.rangeFactorization f) := by
    intro x
    obtain ⟨K, s, hs, hK⟩ := h x
    exact ⟨K, s, hs, fun _ hu _ hv => hK hu hv⟩
  obtain ⟨K, hK⟩ := hr.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, fun _ _ => lipschitzOnWith_univ.mp hK _ _⟩

end Geometry

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ} (M : Model S g₀)

private theorem chart_lipschitz (hLip : M.LocalLogLipschitz) (s : Faces S g₀) (A : Finset S) :
    ∃ K : ℝ≥0, ∀ y : Tree A, LipschitzWith K (fun x => M.logDensity (chart s x) A y) := by
  let D := Real.sqrt (Fintype.card (Profile S))
  let _ : PreconnectedSpace (Cube (Profile S) g₀) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (𝕜 := ℝ) _ _).isPreconnected
  let F (x : Cube (Profile S) g₀) := UniformFun.ofFun (M.logDensity (chart s x) A)
  have hF : LocallyLipschitz F := by
    intro x
    obtain ⟨ε, C, hε, hC, h⟩ := hLip A (chart s x)
    let V := {z | D * dist x z < ε}
    have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    refine ⟨⟨C * D, mul_nonneg hC.le (Real.sqrt_nonneg _)⟩, V,
      hV.mem_nhds (by simpa [V] using hε), ?_⟩
    apply UniformFun.lipschitzOnWith_ofFun_iff.mpr
    intro y
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    rw [Real.dist_eq]
    refine (h _ _ ((chart_distance s x u).trans_lt hu)
      ((chart_distance s x v).trans_lt hv) y).trans ?_
    change _ ≤ C * D * dist u v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (chart_distance s u v) hC.le
  obtain ⟨K, hK⟩ := global_bound hF
  exact ⟨K, UniformFun.lipschitzWith_ofFun_iff.mp hK⟩

private theorem logDensity_control (hg₀ : 0 < g₀) (hLip : M.LocalLogLipschitz)
    (truth : BoundedTree (univ : Finset S) g₀) :
    ∃ B : ℝ, 0 < B ∧ (∀ T A y, |M.logRatio truth T A y| ≤ B) ∧
      ∃ m d : ℕ, ∀ k : ℕ, 0 < k → ∃ N : Finset (BoundedTree (univ : Finset S) g₀),
        N.card ≤ m * k ^ d ∧ ∀ T, ∃ U ∈ N, ∀ A y,
          |M.logDensity T A y - M.logDensity U A y| ≤ B / k := by
  classical
  let _ : Fintype (Faces S g₀) := Fintype.ofFinite _
  choose K hK using chart_lipschitz M hLip
  let R : ℝ≥0 := univ.sup (fun s => univ.sup (K s)) + 1
  have hR : 0 < (R : ℝ) := by dsimp [R]; positivity
  have hb (s : Faces S g₀) (x z : Cube (Profile S) g₀) (A : Finset S) (y : Tree A) :
      |M.logDensity (chart s x) A y - M.logDensity (chart s z) A y| ≤ R * dist x z := by
    rw [← Real.dist_eq]
    refine ((hK s A y).dist_le_mul x z).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact NNReal.coe_le_coe.mpr (le_trans (le_sup (f := K s) (mem_univ A))
      (le_trans (le_sup (f := fun s => univ.sup (K s)) (mem_univ s))
        (le_add_of_nonneg_right zero_le_one)))
  refine ⟨2 * (R * g₀), by positivity, ?_, Fintype.card (Faces S g₀),
    Fintype.card (Profile S), fun k hk => ?_⟩
  · let o : Cube (Profile S) g₀ := ⟨0, le_rfl, fun _ => hg₀.le⟩
    have ho (x : Cube (Profile S) g₀) : dist x o ≤ g₀ := by
      apply (dist_pi_le_iff hg₀.le).mpr
      intro a
      change dist (x.val a) (0 : ℝ) ≤ g₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (x.property.1 a)]
      exact x.property.2 a
    intro T A y
    obtain ⟨s, x, rfl⟩ := chart_surjective truth
    obtain ⟨u, z, rfl⟩ := chart_surjective T
    have he : chart u o = chart s o := tree_eq fun a => by simp [chart, o]
    have h₁ := (hb s x o A y).trans (mul_le_mul_of_nonneg_left (ho x) hR.le)
    have h₂ := (hb u z o A y).trans (mul_le_mul_of_nonneg_left (ho z) hR.le)
    rw [he, abs_sub_comm] at h₂
    unfold Model.logRatio
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  · obtain ⟨N, hcard, hN⟩ := cube_net (ι := Profile S) hg₀ hk
    let f := fun p : Faces S g₀ × Cube (Profile S) g₀ => chart p.1 p.2
    refine ⟨(univ ×ˢ N).image f, card_image_le.trans ?_, fun T => ?_⟩
    · rw [card_product, card_univ]
      exact Nat.mul_le_mul_left _ hcard
    · obtain ⟨s, x, rfl⟩ := chart_surjective T
      obtain ⟨z, hz, hd⟩ := hN x
      refine ⟨chart s z, mem_image.mpr ⟨(s, z), mem_product.mpr ⟨mem_univ _, hz⟩, rfl⟩,
        fun A y => (hb s x z A y).trans ?_⟩
      refine (mul_le_mul_of_nonneg_left hd hR.le).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [mul_pos hR hg₀]) (Nat.cast_nonneg _)

private theorem centered_close (truth T U : BoundedTree (univ : Finset S) g₀)
    (hpos : M.Positive) {B ε : ℝ} (hB : ∀ V A y, |M.logRatio truth V A y| ≤ B)
    (hTU : ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ ε)
    {L : ℕ → Finset S} {k : ℕ} (hk : 0 < k) (y : Sample L k) :
    |(M.risk truth T y - M.meanRisk truth T L k) -
      (M.risk truth U y - M.meanRisk truth U L k)| ≤ 2 * ε := by
  have hdiff (A : Finset S) (u : Tree A) :
      |M.logRatio truth T A u - M.logRatio truth U A u| ≤ ε := by
    rw [Model.logRatio, Model.logRatio, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hTU A u
  have hi (V) (A : Finset S) : Integrable (M.logRatio truth V A) (M.law truth A) := by
    have hm : Measurable (M.logRatio truth V A) :=
      (M.measurable_density truth A).ennreal_toReal.log.sub
        (M.measurable_density V A).ennreal_toReal.log
    exact (integrable_const B).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hB V A u)
  have hkl (A : Finset S) :
      |(InformationTheory.klDiv (M.law truth A) (M.law T A)).toReal -
        (InformationTheory.klDiv (M.law truth A) (M.law U A)).toReal| ≤ ε := by
    rw [← integral_logRatio_eq_klDiv M truth T hpos, ← integral_logRatio_eq_klDiv M truth U hpos,
      ← integral_sub (hi T A) (hi U A), ← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := M.law truth A) (f := fun u => M.logRatio truth T A u - M.logRatio truth U A u)
      (C := ε) (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hdiff A u)
  have havg (f g : Fin k → ℝ) (h : ∀ i, |f i - g i| ≤ ε) :
      |(1 / (k : ℝ)) * ∑ i, f i - (1 / (k : ℝ)) * ∑ i, g i| ≤ ε := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => h i)) (by positivity : 0 ≤ 1 / (k : ℝ))).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div, inv_mul_cancel₀ (by positivity), one_mul]
  have he : |M.risk truth T y - M.risk truth U y| ≤ ε :=
    havg _ _ fun i => hdiff (L i.val) (y i)
  have hm : |M.meanRisk truth T L k - M.meanRisk truth U L k| ≤ ε := by
    rw [meanRisk_eq_average_kl M truth T hpos, meanRisk_eq_average_kl M truth U hpos]
    exact havg _ _ fun i => hkl (L i.val)
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add he hm)

private theorem tail_threshold {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (m d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∃ t : ℝ, 0 ≤ t ∧
      t + 2 * (B / k) ≤ C * Real.log k / Real.sqrt k ∧
      ((m : ℝ) * k ^ d) * (2 * Real.exp (-2 * k * t ^ 2 / (B - -B) ^ 2)) ≤ δ := by
  let q := 2 * (m : ℝ) / δ
  let A := (d : ℝ) + 2 * q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨2 * B * Real.sqrt A + 4 * B, by positivity, fun k hk => ?_⟩
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hl : 1 / 2 ≤ Real.log k := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hk₀)
    rw [Real.log_inv, ← one_div] at h
    linarith [(div_le_iff₀ hk₀).mpr (show (1 : ℝ) ≤ 1 / 2 * k by linarith)]
  have hl₀ : 0 ≤ Real.log k := by linarith
  let t := 2 * B * Real.sqrt A * Real.log k / Real.sqrt k
  refine ⟨t, by dsimp [t]; positivity, ?_, ?_⟩
  · rw [add_mul, add_div]
    refine add_le_add le_rfl ?_
    have hs : Real.sqrt k ≤ k := (Real.sqrt_le_left hk₀.le).mpr (by nlinarith)
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hs
  · have ht : -2 * k * t ^ 2 / (B - -B) ^ 2 = -2 * A * Real.log k ^ 2 := by
      unfold t
      rw [div_pow, Real.sq_sqrt hk₀.le, mul_pow, mul_pow, Real.sq_sqrt hA, sub_neg_eq_add,
        ← two_mul]
      field_simp
    have hexp : (d : ℝ) * Real.log k + -2 * A * Real.log k ^ 2 ≤ -q := by
      have h₁ : Real.log k ≤ 2 * Real.log k ^ 2 := by nlinarith
      have h₂ : 1 ≤ 4 * Real.log k ^ 2 := by nlinarith
      dsimp [A]
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d),
        mul_le_mul_of_nonneg_left h₂ hq]
    calc
      _ = 2 * m * Real.exp ((d : ℝ) * Real.log k + -2 * A * Real.log k ^ 2) := by
        rw [ht, Real.exp_add, Real.exp_nat_mul, Real.exp_log hk₀]
        ring
      _ ≤ 2 * m * Real.exp (-q) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (by positivity)
      _ ≤ δ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
        exact (div_le_iff₀ hδ).mp (show q ≤ Real.exp q from
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- Uniform risk concentration on bounded BHV space: for every confidence level there is
one constant valid for all `k ≥ 3`, and the bound holds simultaneously for all candidates.

Source: Ho and Dinh, [arXiv:2105.01723v1, Lemma 3.4](https://arxiv.org/abs/2105.01723v1).

The failure bound is stated in real outer probability, so no measurability assumption on the
supremum over candidate trees is needed in the statement. -/
public theorem uniform_risk_tail (M : Model S g₀) (hg₀ : 0 < g₀)
    (truth : BoundedTree (univ : Finset S) g₀) (L : ℕ → Finset S)
    (hpos : M.Positive) (hLip : M.LocalLogLipschitz) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≥ 3,
      (M.sampleLaw truth L k).real {y : Sample L k | ∃ T,
        C * Real.log k / Real.sqrt k < |M.risk truth T y - M.meanRisk truth T L k|} ≤ δ := by
  obtain ⟨B, hB, hb, m, d, hnet⟩ := logDensity_control M hg₀ hLip truth
  obtain ⟨C, hC, hthreshold⟩ := tail_threshold hB hδ m d
  refine ⟨C, hC, fun k hk => ?_⟩
  have hk' : 0 < k := by omega
  obtain ⟨N, hcard, hN⟩ := hnet k hk'
  obtain ⟨t, ht, hsum, htail⟩ := hthreshold k hk
  let _ : IsProbabilityMeasure (M.sampleLaw truth L k) := by unfold Model.sampleLaw; infer_instance
  let dev := fun T (y : Sample L k) => M.risk truth T y - M.meanRisk truth T L k
  have happrox (y : Sample L k) (T) : ∃ U ∈ N, |dev T y - dev U y| ≤ 2 * (B / k) := by
    obtain ⟨U, hU, hu⟩ := hN T
    exact ⟨U, hU, centered_close M truth T U hpos hb hu hk' y⟩
  have hfixed (U) (_ : U ∈ N) := risk_tail (L := L) (k := k) M truth U (-B) B
    (fun i y => abs_le.mp (hb U (L i.val) y)) ht
  refine le_trans (measureReal_mono ?_) ((finiteNet_tail _ dev N happrox hfixed).trans ?_)
  · rintro y ⟨T, hT⟩
    exact ⟨T, hsum.trans hT.le⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans htail

end Domains.Biology.Phylogenetics.MLSupertree
