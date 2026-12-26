/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CoalescingBrownian
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import MathlibExt.Probability.Process.BrownianStoppedLikelihood
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianHittingTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean length of an interior branch on the line

For two ordered labels with initial gap `g`, paste the exponential martingales of the
independent drivers whenever a path changes drivers. Freeze the exponential when the
labels meet. Its limit gives the expected time they spend together, discounted by
`exp (-a²t)`, as `exp (-ag) / a²`. This also works for a label paired with itself.

Take the second difference in the endpoints to include a run but exclude its two
neighbors. With grid spacing `d`, the discounted mean becomes
`exp (-ag) * ((exp (-ad) - 1) / a)²`. Monotone convergence as `a` decreases to zero
gives `d²` without subtracting any infinite expectations.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

-- Replacing each driver on one null set (not a different null set for each time)
-- lets us use pointwise continuity in the stopping-time and order arguments.
private lemma regular (D : Drivers n P) :
    ∃ W : Drivers n P, (∀ i t, Measurable (W.noise i t)) ∧
      (∀ i ω, Continuous (W.noise i · ω)) ∧ (∀ i ω, W.noise i 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ i, (D.noise i · ω) = (W.noise i · ω) := by
  let B i t := ((D.brownian i).aemeasurable t).mk (D.noise i t)
  have he i t : D.noise i t =ᵐ[P] B i t := ((D.brownian i).aemeasurable t).ae_eq_mk
  choose X hm hc hx hb using fun i =>
    ((D.brownian i).toIsPreBrownianReal.congr (he i)).exists_isBrownianReal_modification
      (fun t => ((D.brownian i).aemeasurable t).measurable_mk)
  let Y i t ω := X i t ω - X i 0 ω
  have hy i t : D.noise i t =ᵐ[P] Y i t := by
    filter_upwards [he i t, hx i t, (hb i).eval_zero_ae_eq_zero] with ω h₁ h₂ h₃
    simp [Y, h₁, h₂, h₃]
  have cy i ω : Continuous (Y i · ω) := (hc i ω).sub continuous_const
  have hpath i : ∀ᵐ ω ∂P, (D.noise i · ω) = (Y i · ω) := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    filter_upwards [(D.brownian i).cont, ae_all_iff.mpr (fun k => hy i (u k))] with ω h h'
    exact hu.equalizer h (cy i ω) (funext h')
  refine ⟨⟨Y, fun i => ⟨(D.brownian i).toIsPreBrownianReal.congr (hy i), ae_of_all _ (cy i)⟩,
    iIndepFun.congr hpath D.independent⟩, fun i t => (hm i t).sub (hm i 0), cy,
    fun i ω => sub_self _, ae_all_iff.mpr hpath⟩

private def joint (F : Fin n → Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq t := ⨆ i, F i t
  mono' _ _ h := iSup_mono fun i => (F i).mono h
  le' t := iSup_le fun i => (F i).le t

omit [IsProbabilityMeasure P] in
private lemma rectangle {F : Fin n → Filtration ℝ≥0 mΩ} {X : Fin n → Ω → ℝ} {t : ℝ≥0}
    (hi : iIndep (fun i => F i t) P) (hm : ∀ i, Measurable[F i t] (X i))
    {A : Fin n → Set Ω} (ha : ∀ i, MeasurableSet[F i t] (A i)) :
    (∫ ω in ⋂ i, A i, ∏ i, X i ω ∂P) = ∏ i, ∫ ω in A i, X i ω ∂P := by
  classical
  let Y i := (A i).indicator (X i)
  have hy i : Measurable[F i t] (Y i) := (hm i).indicator (ha i)
  have hind : iIndepFun Y P := (iIndepFun_iff_iIndep _ _ P).mpr
    (iIndep_of_iIndep_of_le hi fun i => (hy i).comap_le)
  have hY : (⋂ i, A i).indicator (fun ω => ∏ i, X i ω) = fun ω => ∏ i, Y i ω := by
    ext ω
    by_cases h : ω ∈ ⋂ i, A i
    · rw [indicator_of_mem h]; exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (mem_iInter.mp h i) (X i)).symm
    · rw [indicator_of_notMem h]; simp only [mem_iInter, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (X i))).symm
  have ha' i := (F i).le t _ (ha i)
  rw [← integral_indicator (MeasurableSet.iInter ha'), hY,
    hind.integral_fun_prod_eq_prod_integral fun i =>
      ((hy i).mono ((F i).le t) le_rfl).aestronglyMeasurable]
  exact Finset.prod_congr rfl fun i _ => integral_indicator (ha' i)

-- Independence factors the integrals on rectangles. Extend their equality to the
-- joint history by the π-system lemma. Unit expectation also gives integrability.
private lemma product_martingale {F : Fin n → Filtration ℝ≥0 mΩ} {X : Fin n → ℝ≥0 → Ω → ℝ}
    (hi : ∀ t, iIndep (fun i => F i t) P) (hx : ∀ i, Martingale (X i) (F i) P)
    (hone : ∀ i t, (∫ ω, X i t ω ∂P) = 1) :
    Martingale (fun t ω => ∏ i, X i t ω) (joint F) P := by
  classical
  let Z t ω := ∏ i, X i t ω
  have hm i t := ((hx i).stronglyAdapted t).measurable
  have had t : StronglyMeasurable[joint F t] (Z t) :=
    (Finset.measurable_fun_prod _ fun i _ =>
      (hm i t).mono (le_iSup (fun j => F j t) i) le_rfl).stronglyMeasurable
  have hZ t : (∫ ω, Z t ω ∂P) = 1 := by
    simpa [Z, hone] using rectangle (F := F) (hi t) (fun i => hm i t)
      (A := fun _ => univ) (fun _ => MeasurableSet.univ)
  have hint t : Integrable (Z t) P := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hZ t))
  refine ⟨had, fun {s t} hst => (ae_eq_condExp_of_forall_setIntegral_eq ((joint F).le s)
    (hint t) (fun _ _ _ => (hint s).integrableOn) ?_ (had s).aestronglyMeasurable).symm⟩
  let R : Set (Set Ω) := {U | ∃ A : Fin n → Set Ω, (∀ i, MeasurableSet[F i s] (A i)) ∧ U = ⋂ i, A i}
  have hr : IsPiSystem R := by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ _
    exact ⟨fun i => A i ∩ B i, fun i => (ha i).inter (hb i), by ext; simp [forall_and]⟩
  have hgen : joint F s = MeasurableSpace.generateFrom R := by
    refine le_antisymm (iSup_le fun i U hu => MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · refine ⟨fun j => if j = i then U else univ, fun j => ?_, ?_⟩
      · by_cases h : j = i
        · subst j; simpa using hu
        · simp [h]
      · ext ω; simp
    · rintro _ ⟨A, ha, rfl⟩
      exact MeasurableSet.iInter fun i => (le_iSup (fun j => F j s) i) _ (ha i)
  intro U hu hfin
  clear hfin
  revert U hu
  refine MeasurableSpace.induction_on_inter (C := fun U _ =>
    (∫ ω in U, Z s ω ∂P) = ∫ ω in U, Z t ω ∂P) hgen hr (by simp) ?_ ?_ ?_
  · rintro _ ⟨A, ha, rfl⟩
    exact (rectangle (F := F) (hi s) (fun i => hm i s) ha).trans
      ((Finset.prod_congr rfl fun i _ => (hx i).setIntegral_eq hst (ha i)).trans
        (rectangle (F := F) (hi t) (fun i => hm i t) (A := A)
          (fun i => (F i).mono hst _ (ha i))).symm)
  · intro U hu he
    have h := (joint F).le s _ hu
    linarith [integral_add_compl h (hint s), integral_add_compl h (hint t), hZ s, hZ t]
  · intro A hd ha he
    have h i := (joint F).le s _ (ha i)
    rw [integral_iUnion h hd (hint s).integrableOn, integral_iUnion h hd (hint t).integrableOn]
    exact tsum_congr he

private abbrev Row (n : ℕ) (Ω : Type*) := Fin n → ℝ≥0 → Ω → ℝ

private noncomputable def free (a : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  exp (a * (X t ω - Y t ω) - a ^ 2 * t)

-- Stability of the mean under every bounded stopping time suffices for pasting.
private def Fair (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (z : ℝ) : Prop :=
  ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime F σ → ∀ T : ℝ≥0, (∀ ω, σ ω ≤ T) →
    Integrable (stoppedValue Z σ) P ∧ (∫ ω, stoppedValue Z σ ω ∂P) = z

private lemma raw (D : Drivers n P) (hm : ∀ i t, Measurable (D.noise i t))
    (hc : ∀ i ω, Continuous (D.noise i · ω)) (b : Fin n → ℝ) (a : ℝ) :
    ∃ F : Filtration ℝ≥0 mΩ, (∀ i, Adapted F (fun t ω => b i + D.noise i t ω)) ∧
      ∀ i j, i < j → Fair F P (free a (fun t ω => b i + D.noise i t ω)
        (fun t ω => b j + D.noise j t ω)) (exp (a * (b i - b j))) := by
  let F i := Filtration.natural (D.noise i) fun t => (hm i t).stronglyMeasurable
  have hi t : iIndep (fun i => F i t) P := by
    apply iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ P).mp D.independent)
    intro i
    exact iSup_le fun u => iSup_le fun _ =>
      ((measurable_pi_apply u).comp (comap_measurable (fun ω t => D.noise i t ω))).comap_le
  refine ⟨joint F, fun i t => measurable_const.add
    (((Filtration.stronglyAdapted_natural (fun t => (hm i t).stronglyMeasurable)) t).measurable.mono
      (le_iSup (fun k => F k t) i) le_rfl), ?_⟩
  intro i j hij σ hσ T hT
  let c (k : Fin n) := if k = i then a else if k = j then -a else 0
  let L k := brownianLikelihood (D.noise k) (c k)
  let Z t ω := ∏ k, L k t ω
  have hM : Martingale Z (joint F) P := product_martingale hi
    (fun k => ((D.brownian k).likelihood_martingale (hm k) (c k)).1)
    (fun k t => (((D.brownian k).likelihood_martingale (hm k) (c k)).2 t).2)
  have hct (ω : Ω) : Continuous (Z · ω) := by
    apply continuous_finsetProd
    intro k _
    have := hc k ω
    unfold L brownianLikelihood
    fun_prop
  open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale in
  have he := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hct hσ
      (isStoppingTime_const _ T) hT (fun _ => le_rfl)
  rw [stoppedValue_const] at he
  have hZ : (∫ ω, Z T ω ∂P) = 1 := by
    have hL k := ((D.brownian k).likelihood_martingale (hm k) (c k)).1
    have hv k : (∫ ω, L k T ω ∂P) = 1 :=
      (((D.brownian k).likelihood_martingale (hm k) (c k)).2 T).2
    simpa [Z, hv] using rectangle (F := F) (X := fun k => L k T) (hi T)
      (fun k => ((hL k).stronglyAdapted T).measurable) (A := fun _ => univ)
      (fun _ => MeasurableSet.univ)
  have hprod : free a (fun t ω => b i + D.noise i t ω) (fun t ω => b j + D.noise j t ω) =
      fun t ω => exp (a * (b i - b j)) * Z t ω := by
    funext t ω
    have hfactor k : L k t ω = (if k = i then brownianLikelihood (D.noise k) a t ω else 1) *
        (if k = j then brownianLikelihood (D.noise k) (-a) t ω else 1) := by
      by_cases h : k = i
      · subst k; simp [L, c, hij.ne]
      by_cases h' : k = j <;> simp [L, c, h, h', hij.ne', brownianLikelihood]
    simp only [Z, hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, free, brownianLikelihood, ← Real.exp_add]
    congr 1; ring
  rw [hprod]
  refine ⟨(integrable_condExp.congr he.symm).const_mul _, ?_⟩
  change (∫ ω, exp (a * (b i - b j)) * stoppedValue Z σ ω ∂P) = _
  rw [integral_const_mul, integral_congr_ae he, integral_condExp hσ.measurableSpace_le, hZ, mul_one]

variable {F : Filtration ℝ≥0 mΩ} {a z w : ℝ} {X Y Z : ℝ≥0 → Ω → ℝ}
  {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
private lemma Fair.paste (hx : Fair F P X z) (hy : Fair F P Y w) (hτ : IsStoppingTime F τ)
    (before : ∀ ω (t : ℝ≥0), ↑t ≤ τ ω → Z t ω = X t ω)
    (after : ∀ ω (s t : ℝ≥0), τ ω = ↑s → s ≤ t → Z t ω = X s ω + (Y t ω - Y s ω)) :
    Fair F P Z z := by
  intro σ hσ T hT
  let ρ ω := min (σ ω) (τ ω)
  have hρ ω : ρ ω ≤ T := (min_le_left _ _).trans (hT ω)
  obtain ⟨hx', ex⟩ := hx ρ (hσ.min hτ) T hρ
  obtain ⟨hy', ey⟩ := hy ρ (hσ.min hτ) T hρ
  obtain ⟨hy'', ey'⟩ := hy σ hσ T hT
  have he : stoppedValue Z σ = fun ω => stoppedValue X ρ ω +
      (stoppedValue Y σ ω - stoppedValue Y ρ ω) := by
    funext ω
    have h := hT ω
    cases hσ' : σ ω using WithTop.recTopCoe with
    | top => rw [hσ'] at h; exact ((WithTop.coe_lt_top T).not_ge h).elim
    | coe t =>
      simp only [stoppedValue, ρ, hσ']
      rcases le_total (↑t) (τ ω) with hle | hle
      · rw [min_eq_left hle, sub_self, add_zero]; exact before ω t hle
      · rw [min_eq_right hle]
        cases hτ' : τ ω using WithTop.recTopCoe with
        | top => rw [hτ'] at hle; exact ((WithTop.coe_lt_top t).not_ge hle).elim
        | coe s => rw [hτ'] at hle; exact after ω s t hτ' (WithTop.coe_le_coe.mp hle)
  rw [he]
  refine ⟨hx'.add (hy''.sub hy'), ?_⟩
  have hsub : Integrable (fun ω => stoppedValue Y σ ω - stoppedValue Y ρ ω) P := hy''.sub hy'
  rw [integral_add hx' hsub, integral_sub hy'' hy', ex, ey, ey', sub_self, add_zero]

private noncomputable def frozen (a : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :=
  if τ ω ≤ ↑t then exp (-(a ^ 2) * (τ ω).untopA) else free a X Y t ω

-- We record the entire equality set, including the case where the paths never meet.
private def Joined (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (a : ℝ) (X Y : ℝ≥0 → Ω → ℝ)
    (z : ℝ) : Prop :=
  (∀ ω t, X t ω ≤ Y t ω) ∧ ∃ τ : Ω → WithTop ℝ≥0,
    (∀ ω t, X t ω = Y t ω ↔ τ ω ≤ ↑t) ∧ Fair F P (frozen a X Y τ) z

private lemma joined_self (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (X : ℝ≥0 → Ω → ℝ) : Joined F P a X X (exp (a * (z - z))) := by
  refine ⟨fun _ _ => le_rfl, fun _ => ↑(0 : ℝ≥0), fun _ t => iff_of_true rfl
    (WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ t)), ?_⟩
  intro σ _ _ _
  have he : stoppedValue (frozen a X X fun _ => ↑(0 : ℝ≥0)) σ = fun _ => 1 := by
    funext ω; simp only [stoppedValue, frozen, WithTop.coe_le_coe, zero_le, ite_true]
    simp [WithTop.untopA]
  rw [he]; simp

private structure Switch (F : Filtration ℝ≥0 mΩ) (Y U V : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) : Prop where
  stop : IsStoppingTime F τ
  lt : ∀ ω (t : ℝ≥0), ↑t < τ ω → U t ω < Y t ω
  before : ∀ ω (t : ℝ≥0), ↑t ≤ τ ω → V t ω = Y t ω
  after : ∀ ω (t : ℝ≥0), τ ω ≤ ↑t → V t ω = U t ω

variable {U V : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma Switch.free_left (h : Switch F Y U V τ) (hy : Fair F P (free a Y X) z)
    (hu : Fair F P (free a U X) w) : Fair F P (free a V X) z := by
  apply hy.paste hu h.stop
  · intro ω t ht; simp only [free, h.before ω t ht]
  · intro ω s t hs ht
    have he := (h.before ω s hs.ge).symm.trans (h.after ω s hs.le)
    simp only [free, h.after ω t (hs.le.trans (WithTop.coe_le_coe.mpr ht)), he]
    ring

omit [IsProbabilityMeasure P] in
private lemma Switch.join (h : Switch F Y U V τ) (hy : Fair F P (free a X Y) z)
    (hu : Joined F P a X U w) : Joined F P a X V z := by
  obtain ⟨hle, ρ, he, hf⟩ := hu
  have hlt ω (t : ℝ≥0) (ht : ↑t < τ ω) : X t ω < V t ω := by
    rw [h.before ω t ht.le]; exact (hle ω t).trans_lt (h.lt ω t ht)
  refine ⟨fun ω t => ?_, fun ω => max (τ ω) (ρ ω), fun ω t => ?_, ?_⟩
  · rcases lt_or_ge (↑t) (τ ω) with ht | ht
    · exact (hlt ω t ht).le
    · rw [h.after ω t ht]; exact hle ω t
  · rcases lt_or_ge (↑t) (τ ω) with ht | ht
    · exact iff_of_false (hlt ω t ht).ne (fun hmax => ht.not_ge (le_max_left _ _ |>.trans hmax))
    · rw [h.after ω t ht, he, max_le_iff, and_iff_right ht]
  apply hy.paste hf h.stop
  · intro ω t ht
    rw [frozen]
    split
    · rename_i hg
      have ht' : τ ω = ↑t := le_antisymm (max_le_iff.mp hg).1 ht
      have hxy := ((he ω t).mpr (max_le_iff.mp hg).2).trans
        ((h.after ω t ht'.le).symm.trans (h.before ω t ht))
      rw [max_eq_left ((max_le_iff.mp hg).2.trans ht), ht', free, hxy]
      rw [sub_self, mul_zero, zero_sub, neg_mul]
      rfl
    · simp only [free, h.before ω t ht]
  · intro ω s t hs ht
    have huv := (h.before ω s hs.ge).symm.trans (h.after ω s hs.le)
    have hvt := h.after ω t (hs.le.trans (WithTop.coe_le_coe.mpr ht))
    by_cases hr : ρ ω ≤ ↑s
    · have hxs := (he ω s).mpr hr
      have hrt := hr.trans (WithTop.coe_le_coe.mpr ht)
      rw [frozen, hs, max_eq_left hr, ite_eq_left (WithTop.coe_le_coe.mpr ht), frozen,
        ite_eq_left hrt, frozen, ite_eq_left hr, sub_self, add_zero, free, huv, hxs]
      rw [sub_self, mul_zero, zero_sub, neg_mul]
      rfl
    · simp only [frozen, hs, max_eq_right (le_of_not_ge hr), ite_eq_right hr, free, hvt, huv]
      ring

private noncomputable def insertRow (R : Row n Ω) (j : Fin n) : Row n Ω :=
  fun i t ω => attachPath (fun k u => R k u ω) j i t

omit mΩ in
private lemma keep (R : Row n Ω) {i j : Fin n} (h : i ≠ j) : insertRow R j i = R i := by
  funext t ω; simp [insertRow, attachPath, h]

-- At the first contact the immediate predecessor is among the matching labels. Any
-- lower label chosen by the tie-break agrees with that predecessor from then on.
private lemma switch_at {R : Row n Ω} {p j : Fin n} (hp : p < j)
    (h₀ : ∀ ω, R p 0 ω < R j 0 ω) (hc : ∀ i ω, Continuous (R i · ω))
    (had : ∀ i, Adapted F (R i))
    (ho : ∀ i, i < j → ∀ ω t, R i t ω ≤ R p t ω)
    (hs : ∀ i, i < j → ∀ ω s t, s ≤ t → R i s ω = R p s ω → R i t ω = R p t ω) :
    ∃ τ, Switch F (R j) (R p) (insertRow R j j) τ := by
  classical
  let S (ω : Ω) := {t | R j t ω = R p t ω}
  let τ (ω : Ω) : WithTop ℝ≥0 := if (S ω).Nonempty then ↑(sInf (S ω)) else ⊤
  have least ω (h : (S ω).Nonempty) : IsLeast (S ω) (sInf (S ω)) :=
    (isClosed_eq (hc j ω) (hc p ω)).isLeast_csInf h (OrderBot.bddBelow _)
  have hits ω (t : ℝ≥0) : τ ω ≤ ↑t ↔ ∃ u ≤ t, R j u ω - R p u ω = 0 := by
    simp only [τ, sub_eq_zero]
    split
    · rename_i h
      rw [WithTop.coe_le_coe]
      exact ⟨fun ht => ⟨_, ht, (least ω h).1⟩,
        fun ⟨_, hu, he⟩ => ((least ω h).2 he).trans hu⟩
    · rename_i h
      exact iff_of_false (WithTop.coe_lt_top t).not_ge (fun ⟨u, _, he⟩ => h ⟨u, he⟩)
  have lt ω (t : ℝ≥0) (ht : ↑t < τ ω) : R p t ω < R j t ω := by
    by_contra! h
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
      ((hc j ω).sub (hc p ω)).continuousOn (show (0 : ℝ) ∈ Icc _ _ from
        ⟨sub_nonpos.mpr h, sub_nonneg.mpr (h₀ ω).le⟩)
    exact ht.not_ge ((hits ω t).mpr ⟨u, hu.2, he⟩)
  have first ω (h : (S ω).Nonempty) :
      IsLeast {t | ∃ i < j, R j t ω = R i t ω} (sInf (S ω)) := by
    refine ⟨⟨p, hp, (least ω h).1⟩, ?_⟩
    rintro t ⟨i, hi, he⟩
    by_contra! ht
    have hlt := lt ω t (by simpa only [τ, ite_eq_left h, WithTop.coe_lt_coe] using ht)
    exact hlt.not_ge (he.le.trans (ho i hi ω t))
  refine ⟨τ, ?_, lt, ?_, ?_⟩
  · intro t
    simp_rw [hits]
    exact @measurableSet_exists_le_eq_of_continuous Ω (fun u ω => R j u ω - R p u ω)
      (F t) 0 t (fun u hu => ((had j u).sub (had p u)).mono (F.mono hu) le_rfl)
      (fun ω => (hc j ω).sub (hc p ω))
  · intro ω t ht
    by_cases h : (S ω).Nonempty
    · have hle : t ≤ sInf (S ω) := by simpa only [τ, ite_eq_left h, WithTop.coe_le_coe] using ht
      simp only [insertRow, attachPath, Function.update_self, (first ω h).csInf_eq]
      split
      · rename_i hh
        split
        · rename_i ht'
          rw [hle.antisymm ht']
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hh)).2.2.symm
        · rfl
      · rfl
    · have hn : ∀ u, ¬ ∃ i < j, R j u ω = R i u ω := by
        rintro u ⟨i, hi, he⟩
        have hu : ↑u < τ ω := by rw [show τ ω = ⊤ by simp [τ, h]]; exact WithTop.coe_lt_top _
        exact (lt ω u hu).not_ge (he.le.trans (ho i hi ω u))
      exact congrFun (congrFun (attachPath_of_no_contact (fun k u => R k u ω) j hn) j) t
  · intro ω t ht
    obtain ⟨u, _, hu⟩ := (hits ω t).mp ht
    have h : (S ω).Nonempty := ⟨u, sub_eq_zero.mp hu⟩
    have hle : sInf (S ω) ≤ t := by simpa only [τ, ite_eq_left h, WithTop.coe_le_coe] using ht
    let H := Finset.univ.filter fun i => i < j ∧ R j (sInf (S ω)) ω = R i (sInf (S ω)) ω
    have hh : H.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, (least ω h).1⟩⟩
    have hmin : IsLeast {i | i < j ∧ R j (sInf (S ω)) ω = R i (sInf (S ω)) ω} (H.min' hh) :=
      ⟨(Finset.mem_filter.mp (H.min'_mem hh)).2,
        fun i hi => H.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
    exact (attachPath_after (fun k u => R k u ω) (first ω h) hmin hle).trans
      (hs _ hmin.1.1 ω _ _ hle (hmin.1.2.symm.trans (least ω h).1))

private lemma Switch.cont (h : Switch F Y U V τ) (hy : ∀ ω, Continuous (Y · ω))
    (hu : ∀ ω, Continuous (U · ω)) (ω : Ω) : Continuous (V · ω) := by
  have he : (V · ω) = fun t : ℝ≥0 => if τ ω ≤ ↑t then U t ω else Y t ω := by
    funext t; split
    · exact h.after _ _ ‹_›
    · exact h.before _ _ (le_of_not_ge ‹_›)
  rw [he]
  exact (hu ω).if_le (hy ω) continuous_const WithTop.continuous_coe fun t ht =>
    (h.after ω t ht.le).symm.trans (h.before ω t ht.ge)

private lemma Switch.adapt (h : Switch F Y U V τ) (hy : Adapted F Y) (hu : Adapted F U) :
    Adapted F V := by
  intro t
  classical
  have he : V t = {ω | τ ω ≤ ↑t}.piecewise (U t) (Y t) := by
    funext ω; simp only [piecewise, mem_ofPred_eq]; split
    · exact h.after _ _ ‹_›
    · exact h.before _ _ (le_of_not_ge ‹_›)
  rw [he]; exact Measurable.piecewise (h.stop t) (hu t) (hy t)

-- The suffix `l` still uses raw drivers. Pairs whose right endpoint belongs to that
-- suffix use the free exponential; the other pairs use the exponential frozen at contact.
private structure Stage (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (b : Fin n → ℝ) (a : ℝ)
    (l : List (Fin n)) (R : Row n Ω) : Prop where
  cont : ∀ i ω, Continuous (R i · ω)
  adapt : ∀ i, Adapted F (R i)
  start : ∀ i ω, R i 0 ω = b i
  rawPair : ∀ i j, i < j → j ∈ l → Fair F P (free a (R i) (R j)) (exp (a * (b i - b j)))
  pair : ∀ i j, i ≤ j → j ∉ l → Joined F P a (R i) (R j) (exp (a * (b i - b j)))

private lemma step {b : Fin n → ℝ} (hb : StrictMono b) {R : Row n Ω}
    {j : Fin n} {l : List (Fin n)} (h : Stage F P b a (j :: l) R)
    (hjl : ∀ i ∈ l, j < i) (hlo : ∀ i, i ∉ j :: l → i < j) :
    Stage F P b a l (insertRow R j) := by
  have old i (hi : i < j) : i ∉ j :: l := by
    simp only [List.mem_cons, not_or]
    exact ⟨hi.ne, fun hmem => (hjl i hmem).not_ge hi.le⟩
  by_cases hj : j.val = 0
  · have he : insertRow R j = R := by
      funext i t ω
      unfold insertRow
      rw [attachPath_of_no_contact _ _ (by rintro u ⟨k, hk, _⟩; omega)]
    rw [he]
    refine ⟨h.cont, h.adapt, h.start, fun i k hik hk => h.rawPair i k hik (.tail _ hk), ?_⟩
    intro i k hik hk
    by_cases he : k = j
    · subst k; obtain rfl : i = j := by omega
      exact joined_self F P a _
    exact h.pair i k hik (by simp [he, hk])
  let p : Fin n := ⟨j.val - 1, by omega⟩
  have hp : p < j := by change j.val - 1 < j.val; omega
  have hip i (hi : i < j) : i ≤ p := by change i.val ≤ j.val - 1; omega
  have hpair i (hi : i < j) := h.pair i p (hip i hi) (old p hp)
  obtain ⟨τ, hs⟩ := switch_at (R := R) hp (fun ω => by rw [h.start, h.start]; exact hb hp)
    h.cont h.adapt (fun i hi => (hpair i hi).1) (by
      intro i hi ω s t hst he
      obtain ⟨ρ, heq, _⟩ := (hpair i hi).2
      exact (heq ω t).mpr (((heq ω s).mp he).trans (WithTop.coe_le_coe.mpr hst)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i = j
    · subst i; exact hs.cont (h.cont _) (h.cont _)
    rw [keep R hi]; exact h.cont i
  · intro i; by_cases hi : i = j
    · subst i; exact hs.adapt (h.adapt _) (h.adapt _)
    rw [keep R hi]; exact h.adapt i
  · intro i ω; by_cases hi : i = j
    · subst i; exact (hs.before ω 0 bot_le).trans (h.start j ω)
    rw [keep R hi, h.start]
  · intro i k hik hk
    rw [keep R (hjl k hk).ne']
    by_cases hi : i = j
    · subst i
      exact hs.free_left (h.rawPair j k hik (.tail _ hk))
        (h.rawPair p k (hp.trans hik) (.tail _ hk))
    rw [keep R hi]; exact h.rawPair i k hik (.tail _ hk)
  · intro i k hik hk
    by_cases he : k = j
    · subst k
      rcases hik.eq_or_lt with h' | h'
      · subst i; exact joined_self F P a _
      rw [keep R h'.ne]
      exact hs.join (h.rawPair i j h' (.head _)) (hpair i h')
    have ho : k ∉ j :: l := by simp [he, hk]
    rw [keep R (hik.trans_lt (hlo k ho)).ne, keep R he]
    exact h.pair i k hik ho

private lemma finish {b : Fin n → ℝ} (hb : StrictMono b) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (ho : ∀ i ∉ l, ∀ j ∈ l, i < j) (R : Row n Ω)
    (h : Stage F P b a l R) :
    Stage F P b a [] (fun i t ω => l.foldl attachPath (fun k u => R k u ω) i t) := by
  induction l generalizing R with
  | nil => exact h
  | cons j l ih =>
    obtain ⟨hjl, hl⟩ := List.pairwise_cons.mp hl
    apply ih hl _ (insertRow R j) (step hb h hjl (fun i hi => ho i hi j (.head _)))
    intro i hi k hk
    by_cases he : i = j
    · subst i; exact hjl k hk
    exact ho i (by simp [he, hi]) k (.tail _ hk)

private noncomputable def discount (a : ℝ) (S : Set ℝ) := ∫ t in S, exp (-(a ^ 2) * t)

private def equalTimes (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ X t.toNNReal ω = Y t.toNNReal ω}

-- On paths that never meet the free exponential tends to zero by ordering alone.
-- Thus the calculation requires no integrability or finiteness of the meeting time.
omit mΩ [IsProbabilityMeasure P] in
private lemma frozen_limit (ha : 0 < a) (hle : ∀ ω t, X t ω ≤ Y t ω)
    (he : ∀ ω t, X t ω = Y t ω ↔ τ ω ≤ ↑t) (ω : Ω) :
    Tendsto (fun k : ℕ => frozen a X Y τ k ω / a ^ 2) atTop
      (𝓝 (discount a (equalTimes X Y ω))) := by
  have hn : -(a ^ 2) < 0 := neg_neg_of_pos (by positivity)
  cases ht : τ ω using WithTop.recTopCoe with
  | top =>
    have hn' (t : ℝ≥0) : ¬τ ω ≤ ↑t := ht ▸ (WithTop.coe_lt_top t).not_ge
    have hem : equalTimes X Y ω = ∅ := by
      exact eq_empty_of_forall_notMem fun t h => hn' _ ((he ω t.toNNReal).mp h.2)
    rw [hem, discount, setIntegral_empty, ← zero_div (a ^ 2)]
    apply Tendsto.div_const
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hn))
    · intro k; simp only [frozen, ite_eq_right (hn' _), free]; exact (exp_pos _).le
    · intro k
      simp only [frozen, ite_eq_right (hn' _), free, Function.comp_apply, exp_le_exp,
        NNReal.coe_natCast, neg_mul]
      rw [sub_eq_add_neg]
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr (hle ω _)))
  | coe u =>
    have hset : equalTimes X Y ω = Ici (u : ℝ) := by
      ext t
      simp only [equalTimes, mem_ofPred_eq, he, ht, WithTop.coe_le_coe, mem_Ici]
      exact ⟨fun ⟨ht, hu⟩ => (Real.le_toNNReal_iff_coe_le ht).mp hu,
        fun hu => ⟨u.coe_nonneg.trans hu,
          (Real.le_toNNReal_iff_coe_le (u.coe_nonneg.trans hu)).mpr hu⟩⟩
    rw [discount, hset, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_exp_mul_Ioi hn,
      neg_div_neg_eq]
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)] with k hk
    rw [frozen, ht, ite_eq_left (WithTop.coe_le_coe.mpr hk)]
    rfl

private lemma Joined.mean (h : Joined F P a X Y (exp z)) (ha : 0 < a) :
    Integrable (fun ω => discount a (equalTimes X Y ω)) P ∧
    (∫ ω, discount a (equalTimes X Y ω) ∂P) = exp z / a ^ 2 := by
  obtain ⟨hle, τ, he, hf⟩ := h
  let Z k ω := frozen a X Y τ (k : ℕ) ω / a ^ 2
  have hm (k : ℕ) : Integrable (Z k) P ∧ (∫ ω, Z k ω ∂P) = exp z / a ^ 2 := by
    have hv := hf _ (isStoppingTime_const _ (k : ℝ≥0)) k (fun _ => le_rfl)
    rw [stoppedValue_const] at hv
    refine ⟨hv.1.div_const _, ?_⟩
    unfold Z; rw [integral_div, hv.2]
  have hb (k : ℕ) (ω : Ω) : ‖Z k ω‖ ≤ 1 / a ^ 2 := by
    simp only [Z, Real.norm_eq_abs, frozen, free]
    split <;> rw [abs_of_pos (by positivity)] <;> apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg])
        (NNReal.coe_nonneg _))
    · exact exp_le_one_iff.mpr (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr (hle ω _))).trans (by positivity)))
  have ht := tendsto_integral_of_dominated_convergence (μ := P) (F := Z) (fun _ => 1 / a ^ 2)
    (fun k => (hm k).1.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (hb k)) (ae_of_all _ (frozen_limit ha hle he))
  have hv := tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun k => (hm k).2.symm))
  refine ⟨?_, hv⟩
  by_contra hni
  exact (div_pos (exp_pos z) (sq_pos_of_pos ha)).ne' (hv.symm.trans (integral_undef hni))

-- For a monotone configuration it suffices to inspect the endpoints and their neighbors.
private lemma block_iff (x : Fin n → ℝ) (hx : Monotone x) {l i r u : Fin n}
    (hl : l.val + 1 = i.val) (hir : i ≤ r) (hu : r.val + 1 = u.val) :
    IsBlock x (Finset.univ.filter fun j => i ≤ j ∧ j ≤ r) ↔
      x i = x r ∧ x l ≠ x r ∧ x i ≠ x u := by
  simp only [IsBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, hk⟩
    have hi := (hk i).mpr ⟨le_rfl, hir⟩
    have hr := (hk r).mpr ⟨hir, le_rfl⟩
    exact ⟨hi.trans hr.symm, fun h => by have := (hk l).mp (h.trans hr); omega,
      fun h => by have := (hk u).mp (h.symm.trans hi); omega⟩
  · rintro ⟨he, hn, hn'⟩
    refine ⟨i, ⟨le_rfl, hir⟩, fun j => ⟨fun hj => ⟨?_, ?_⟩, ?_⟩⟩
    · by_contra h
      exact hn ((hx (show l ≤ r by omega)).antisymm
        (he.ge.trans (hj.ge.trans (hx (show j ≤ l by omega)))))
    · by_contra h
      exact hn' ((hx (show i ≤ u by omega)).antisymm
        ((hx (show u ≤ j by omega)).trans hj.le))
    · rintro ⟨hij, hjr⟩; exact ((hx hjr).trans he.ge).antisymm (hx hij)

private def blockTimes (R : Row n Ω) (A : Finset (Fin n)) (ω : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ IsBlock (fun j => R j t.toNNReal ω) A}

private lemma integrable_discount (ha : 0 < a) {S : Set ℝ} (hs : S ⊆ Ici 0) :
    IntegrableOn (fun t => exp (-(a ^ 2) * t)) S volume :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_pos ha)) 0).congr_set_ae
    Ioi_ae_eq_Ici.symm).mono_set hs

omit mΩ in
private lemma discount_block (ha : 0 < a) {R : Row n Ω} (hc : ∀ i ω, Continuous (R i · ω))
    (ho : ∀ ω t, Monotone (fun i => R i t ω)) {l i r u : Fin n}
    (hl : l.val + 1 = i.val) (hir : i ≤ r) (hu : r.val + 1 = u.val) (ω : Ω) :
    discount a (blockTimes R (Finset.univ.filter fun j => i ≤ j ∧ j ≤ r) ω) =
      (discount a (equalTimes (R i) (R r) ω) - discount a (equalTimes (R l) (R r) ω)) -
      (discount a (equalTimes (R i) (R u) ω) - discount a (equalTimes (R l) (R u) ω)) := by
  let E j k := equalTimes (R j) (R k) ω
  have hm j k : MeasurableSet (E j k) := by
    have meas (j : Fin n) : Measurable (fun t : ℝ => R j t.toNNReal ω) :=
      (hc j ω).measurable.comp measurable_real_toNNReal
    exact measurableSet_Ici.inter (measurableSet_eq_fun (meas j) (meas k))
  have sub {j k p q : Fin n} (hjk : j ≤ k) (hkp : k ≤ p) (hpq : p ≤ q) : E j q ⊆ E k p := by
    rintro t ⟨ht, he⟩
    have h := ho ω t.toNNReal
    exact ⟨ht, (h hkp).antisymm ((h hpq).trans (he.ge.trans (h hjk)))⟩
  have h₁ : E l r ⊆ E i r := sub (by omega) hir le_rfl
  have h₂ : E l u ⊆ E i u := sub (by omega) (by omega) le_rfl
  have h₃ : E i u \ E l u ⊆ E i r \ E l r := by
    rintro t ⟨ht, hn⟩
    have he := sub le_rfl hir (show r ≤ u by omega) ht
    exact ⟨he, fun h => hn ⟨ht.1, h.2.trans (he.2.symm.trans ht.2)⟩⟩
  have he : blockTimes R (Finset.univ.filter fun j => i ≤ j ∧ j ≤ r) ω =
      (E i r \ E l r) \ (E i u \ E l u) := by
    ext t
    simp only [blockTimes, mem_ofPred_eq, block_iff _ (ho ω t.toNNReal) hl hir hu,
      Set.mem_sdiff, E, equalTimes]
    constructor
    · rintro ⟨ht, he, hn, hn'⟩
      exact ⟨⟨⟨ht, he⟩, fun hb => hn hb.2⟩, fun hc => hn' hc.1.2⟩
    · rintro ⟨⟨⟨ht, he⟩, hn⟩, hn'⟩
      refine ⟨ht, he, fun h => hn ⟨ht, h⟩, fun hit => hn' ⟨⟨ht, hit⟩, ?_⟩⟩
      exact fun h => hn ⟨ht, h.2.trans (hit.symm.trans he)⟩
  have hint j k := integrable_discount ha (S := E j k) (fun _ h => h.1)
  rw [he, discount, setIntegral_sdiff ((hm i u).diff (hm l u))
    ((hint i r).mono_set sdiff_subset) h₃, setIntegral_sdiff (hm l r) (hint i r) h₁,
    setIntegral_sdiff (hm l u) (hint i u) h₂]
  rfl

private lemma Stage.discounted {b : Fin n → ℝ} {R : Row n Ω} (h : Stage F P b a [] R)
    (ha : 0 < a) {l i r u : Fin n} (hl : l.val + 1 = i.val) (hir : i ≤ r)
    (hu : r.val + 1 = u.val) {d : ℝ} (hd : b l = b i - d) (hd' : b u = b r + d) :
    let S := blockTimes R (Finset.univ.filter fun j => i ≤ j ∧ j ≤ r)
    Integrable (fun ω => discount a (S ω)) P ∧
      (∫ ω, discount a (S ω) ∂P) = exp (a * (b i - b r)) * (a⁻¹ * (exp (-d * a) - 1)) ^ 2 := by
  intro S
  let G j k ω := discount a (equalTimes (R j) (R k) ω)
  have hm j k (hjk : j ≤ k) : Integrable (G j k) P ∧
      (∫ ω, G j k ω ∂P) = exp (a * (b j - b k)) / a ^ 2 :=
    (h.pair j k hjk (by simp)).mean ha
  have ho (ω : Ω) (t : ℝ≥0) : Monotone (fun j => R j t ω) :=
    fun j k hjk => (h.pair j k hjk (by simp)).1 ω t
  have he : (fun ω => discount a (S ω)) = fun ω =>
      (G i r ω - G l r ω) - (G i u ω - G l u ω) :=
    funext (discount_block ha h.cont ho hl hir hu)
  obtain ⟨h₁, e₁⟩ := hm i r hir
  obtain ⟨h₂, e₂⟩ := hm l r (by omega)
  obtain ⟨h₃, e₃⟩ := hm i u (by omega)
  obtain ⟨h₄, e₄⟩ := hm l u (by omega)
  have h₅ : Integrable (fun ω => G i r ω - G l r ω) P := h₁.sub h₂
  have h₆ : Integrable (fun ω => G i u ω - G l u ω) P := h₃.sub h₄
  rw [he]
  refine ⟨h₅.sub h₆, ?_⟩
  rw [integral_sub h₅ h₆, integral_sub h₁ h₂, integral_sub h₃ h₄, e₁, e₂, e₃, e₄, hd, hd',
    show a * (b i - d - b r) = a * (b i - b r) + -d * a by ring,
    show a * (b i - (b r + d)) = a * (b i - b r) + -d * a by ring,
    show a * (b i - d - (b r + d)) = a * (b i - b r) + -d * a + -d * a by ring]
  simp only [Real.exp_add, div_eq_mul_inv, ← inv_pow]
  ring

omit [IsProbabilityMeasure P] in
private lemma remove_discount (S : Ω → Set ℝ) (hs : ∀ ω, S ω ⊆ Ici 0) (c d : ℝ)
    (h : ∀ a : ℝ, 0 < a → Integrable (fun ω => discount a (S ω)) P ∧
      (∫ ω, discount a (S ω) ∂P) = exp (a * c) * (a⁻¹ * (exp (-d * a) - 1)) ^ 2) :
    (∫⁻ ω, volume (S ω) ∂P) = ENNReal.ofReal (d ^ 2) := by
  let q (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have hq (k : ℕ) : 0 < q k := by unfold q; positivity
  have hq' : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone q := by
    intro j k hjk
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let f (k : ℕ) (t : ℝ) := ENNReal.ofReal (exp (-(q k ^ 2) * t))
  have hinc (ω : Ω) : ∀ᵐ t ∂volume.restrict (S ω), Monotone fun k => f k t := by
    have hae : ∀ᵐ t ∂volume.restrict (S ω), (0 : ℝ) ≤ t :=
      ae_mono (Measure.restrict_mono (hs ω) le_rfl) (ae_restrict_mem measurableSet_Ici)
    filter_upwards [hae] with t ht j k hjk
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (hq k).le (hanti hjk) _)) ht))
  have hlim (ω : Ω) : Tendsto (fun k => ∫⁻ t in S ω, f k t) atTop (𝓝 (volume (S ω))) := by
    rw [← setLIntegral_one]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => by unfold f; fun_prop)
      (hinc ω) (ae_of_all _ fun t => ?_)
    simpa [f] using ENNReal.tendsto_ofReal (((hq'.pow 2).neg.mul_const t).rexp)
  let G k ω := ENNReal.ofReal (discount (q k) (S ω))
  have hG k ω : G k ω = ∫⁻ t in S ω, f k t :=
    ofReal_integral_eq_lintegral_ofReal (integrable_discount (hq k) (hs ω))
      (ae_of_all _ fun _ => (exp_pos _).le)
  have hmono ω : Monotone (fun k => G k ω) := by
    intro j k hjk
    change G j ω ≤ G k ω
    rw [hG, hG]
    exact lintegral_mono_ae ((hinc ω).mono fun _ ht => ht hjk)
  have houter := lintegral_tendsto_of_tendsto_of_monotone (μ := P) (f := G)
    (F := fun ω => volume (S ω)) (fun k => (h _ (hq k)).1.aemeasurable.ennreal_ofReal)
    (ae_of_all _ hmono) (ae_of_all _ fun ω => (hlim ω).congr fun k => (hG k ω).symm)
  have hcalc k : (∫⁻ ω, G k ω ∂P) =
      ENNReal.ofReal (exp (q k * c) * ((q k)⁻¹ * (exp (-d * q k) - 1)) ^ 2) := by
    rw [← (h _ (hq k)).2]
    exact (ofReal_integral_eq_lintegral_ofReal (h _ (hq k)).1 (ae_of_all _ fun ω =>
      integral_nonneg fun _ => (exp_pos _).le)).symm
  have hslope : Tendsto (fun k => (q k)⁻¹ * (exp (-d * q k) - 1)) atTop (𝓝 (-d)) := by
    have ht := (((hasDerivAt_id' (0 : ℝ)).const_mul (-d)).exp).tendsto_slope_zero.comp
      (show Tendsto q atTop (𝓝[≠] 0) from tendsto_nhdsWithin_iff.mpr
        ⟨hq', Eventually.of_forall fun k => (hq k).ne'⟩)
    simpa [Function.comp_def] using ht
  refine tendsto_nhds_unique houter (Tendsto.congr (fun k => (hcalc k).symm) ?_)
  simpa using ENNReal.tendsto_ofReal ((hq'.mul_const c).rexp.mul (hslope.pow 2))

/-- Shuai, Proposition 1.1: a run on the line with a neighbor on either side has expected
duration `1/n²`. Label `i` here is label `i+1` in the paper. -/
public theorem interior_branch_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n i m : ℕ} (D : Drivers n P) (hm : 0 < m)
    (hi : 0 < i) (hi' : i + m < n) :
    ∫⁻ ω, D.branchLength .line i m ω ∂P = 1 / (n : ℝ≥0∞) ^ 2 := by
  obtain ⟨W, hmeas, hcont, hzero, he⟩ := regular D
  let b (j : Fin n) : ℝ := (j.val + 1 : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : StrictMono b := by
    intro j k hjk
    exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast Fin.mk_lt_mk.mp hjk) _) hn
  let l : Fin n := ⟨i - 1, by omega⟩
  let j : Fin n := ⟨i, by omega⟩
  let r : Fin n := ⟨i + m - 1, by omega⟩
  let u : Fin n := ⟨i + m, hi'⟩
  have hl : l.val + 1 = j.val := Nat.sub_add_cancel hi
  have hjr : j ≤ r := by change i ≤ i + m - 1; omega
  have hu : r.val + 1 = u.val := Nat.sub_add_cancel (by omega)
  have hd : b l = b j - 1 / n := by unfold b; rw [← hl, Nat.cast_add, Nat.cast_one]; ring
  have hd' : b u = b r + 1 / n := by unfold b; rw [← hu, Nat.cast_add, Nat.cast_one]; ring
  let R : Row n Ω := fun k t ω => W.paths .line ω k t
  let A := Finset.univ.filter fun k => j ≤ k ∧ k ≤ r
  have hA : run .line n i m = A := by
    ext k
    simp only [run, A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j, r]
    omega
  have hpath : D.branchLength .line i m =ᵐ[P] fun ω => volume (blockTimes R A ω) := by
    filter_upwards [he] with ω hω
    rw [Drivers.branchLength, ite_eq_left ⟨hm, by omega⟩, hA]
    have hp : D.paths .line ω = W.paths .line ω := congrArg (gridPaths .line) (funext hω)
    rw [hp]; rfl
  rw [lintegral_congr_ae hpath,
    remove_discount (blockTimes R A) (fun _ _ h => h.1) (b j - b r) (1 / n)]
  · rw [div_pow, one_pow, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hn),
      ENNReal.ofReal_pow hn.le]
    simp
  · intro a ha
    obtain ⟨F, had, hf⟩ := raw W hmeas hcont b a
    have hinit : Stage F P b a (List.finRange n) (fun k t ω => b k + W.noise k t ω) :=
      ⟨fun k ω => continuous_const.add (hcont k ω), had, fun k ω => by simp [hzero],
        fun k v hkv _ => hf k v hkv, fun _ v _ hv => (hv (List.mem_finRange v)).elim⟩
    have hfinal : Stage F P b a [] R := finish hb _ (List.pairwise_lt_finRange n)
      (fun k hk => (hk (List.mem_finRange k)).elim) _ hinit
    exact hfinal.discounted ha hl hjr hu hd hd'

end ProbabilityTheory.CoalescingBrownian
