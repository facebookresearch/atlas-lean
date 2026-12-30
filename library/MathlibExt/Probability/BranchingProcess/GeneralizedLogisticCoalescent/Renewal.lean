/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Splitting
import MathlibExt.Probability.Process.PoissonProcess

/-!
# The renewal equation for intrinsic branching

Under `IsGeneralizedLogistic Λ ρ T`, compare the intrinsic process at nonnegative times
from nonempty prefix-free populations. Equal initial sizes give equal expectations of
nonnegative size tests. For disjoint initial populations with prefix-free union, the
transition on the union can be computed with two independent processes.
-/

public section

open MeasureTheory Filter Topology Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

local notation "Pop" => Finset (List ℕ)
variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T) {A B : Pop} {t : ℝ}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "μ" => stepLaw L
local notation "q" => holdRate L
local notation "wait" => (fun (D : Pop) (ω : Steps) ↦ Prod.snd (ω 0) / q D)

private noncomputable def survival (r t : ℝ) := ENNReal.ofReal (Real.exp (-(r * t)))

private lemma survival_add (a b t : ℝ) :
    survival (a + b) t = survival a t * survival b t := by
  rw [survival, add_mul, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

private lemma measurable_survival (a : ℝ) : Measurable (survival a) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_id').neg).ennreal_ofReal

private lemma measurable_wait (A : Pop) : Measurable (wait A) :=
  (measurable_pi_apply 0).snd.div_const _

private lemma first {F : ℝ → Pop → Steps → ℝ≥0∞}
    (ha : IsActive L A) (hF : ∀ B, Measurable fun p : ℝ × Steps ↦ F p.1 B p.2) (t : ℝ) :
    (∫⁻ ω, if wait A ω ≤ t then F (wait A ω) ((ω 0).1 A) (ctmcShift 1 ω) else 0 ∂μ) =
      ∫⁻ u in Set.Ioc (0 : ℝ) t, survival (q A) u *
        ∑ a ∈ A, ∑' j, (∫⁻ ω, F u (replace A a j) ω ∂μ) * ρ j := by
  let G := fun u B ω ↦ if u ≤ t then F u B ω else 0
  have hg (B) : Measurable (fun p : ℝ × Steps ↦ G p.1 B p.2) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (hF B) measurable_const
  refine (lintegral_first_wait L A hg).trans ?_
  rw [← Set.Iic_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iic,
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun u ↦ ?_
  rw [holdRate_mul_lintegral ha]
  by_cases hu : u ≤ t
  · simp [G, hu, Set.indicator, survival]
  · simp [G, hu, Set.indicator]

include h

private lemma no_jump (A : Pop) (ht : 0 ≤ t) (c : ℝ≥0∞) :
    (∫⁻ ω, if t < wait A ω then c else 0 ∂μ) = survival (q A) t * c := by
  simpa [value, survival] using held_value L A (h.intrinsic_nonexplosion A) ht le_rfl (fun _ ↦ c)

private lemma atTime_first_cases (A : Pop) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ, atTime L A ω t = if t < wait A ω then A else
      atTime L ((ω 0).1 A) (ctmcShift 1 ω) (t - wait A ω) := by
  filter_upwards [h.intrinsic_nonexplosion A,
    PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hw hp
  have he : JumpHold.jumpTime q A ω 1 = wait A ω := by
    simp [JumpHold.jumpTime, JumpHold.holdingTime, ctmcJumpChain]
  split
  next hs =>
    rw [atTime, Real.coe_toNNReal _ ht]
    exact JumpHold.path_eq_ctmcJumpChain (k := 0) (holdRate_pos L) (fun i ↦ (hp i).le)
      (by simpa [JumpHold.jumpTime] using ht) (he.symm ▸ hs)
  next hs =>
    rw [atTime_shift L A hp hw (i := 1) (he.symm ▸ le_of_not_gt hs), he]
    rfl

omit h in
private noncomputable def cut (ρ : ℕ → ℝ≥0) (A : Pop) (f : Pop → ℝ≥0∞)
    (n : ℕ) (s : ℝ) (ω : Steps) : ℝ≥0∞ :=
  if s < JumpHold.jumpTime (holdRate (fun _ ↦ ρ)) A ω n then
    f (atTime (fun _ ↦ ρ) A ω s) else 0

omit h in
private lemma measurable_cut (A : Pop) (f : Pop → ℝ≥0∞) (n : ℕ) :
    Measurable (Function.uncurry (cut ρ A f n)) := by
  have hm := (measurable_jumpTime L A n).mono (stepPast.le n) le_rfl
  exact Measurable.ite (measurableSet_lt measurable_fst (hm.comp measurable_snd))
    ((measurable_of_countable f).comp (measurable_atTime L A measurable_fst measurable_snd))
    measurable_const

private lemma cut_succ (ha : A.Nonempty) (ht : 0 ≤ t) (f : Pop → ℝ≥0∞) (n : ℕ) :
    (∫⁻ ω, cut ρ A f (n + 1) t ω ∂μ) = survival (q A) t * f A +
      ∫⁻ u in Set.Ioc (0 : ℝ) t, survival (q A) u *
        ∑ a ∈ A, ∑' j, (∫⁻ ω, cut ρ (replace A a j) f n (t - u) ω ∂μ) * ρ j := by
  let F := fun (u : ℝ) B ↦ cut ρ B f n (t - u)
  have hm (B) : Measurable (fun p : ℝ × Steps ↦ F p.1 B p.2) :=
    (measurable_cut B f n).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hn : Measurable (fun ω ↦ if t < wait A ω then f A else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_wait A))
      measurable_const measurable_const
  rw [← first (h.intrinsic_active ha) hm, ← no_jump h A ht, ← lintegral_add_left hn]
  refine lintegral_congr_ae ?_
  filter_upwards [atTime_first_cases h A ht, ae_strictMono_jumpTime L A] with ω he hs
  by_cases hw : t < wait A ω
  · have hh : t < JumpHold.jumpTime q A ω (n + 1) := by
      apply lt_of_lt_of_le _ (hs.monotone (Nat.succ_le_succ (Nat.zero_le n)))
      simpa [JumpHold.jumpTime, JumpHold.holdingTime, ctmcJumpChain] using hw
    simp only [cut, hh, he, hw, not_le.mpr hw, ↓reduceIte, add_zero]
  · simp only [cut, F, he, hw, le_of_not_gt hw, ↓reduceIte, zero_add,
      JumpHold.jumpTime_succ_eq, sub_lt_iff_lt_add']

private lemma value_le (A : Pop) (t : ℝ) (f : Pop → ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ n, (∫⁻ ω, cut ρ A f n t ω ∂μ) ≤ c) : value L A t f ≤ c := by
  have hm (n) : Measurable (cut ρ A f n t) :=
    (measurable_cut A f n).comp (measurable_const.prodMk measurable_id)
  refine le_trans (b := ∫⁻ ω, liminf (fun n ↦ cut ρ A f n t ω) atTop ∂μ) ?_
    ((lintegral_liminf_le hm).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_le_of_le (h := Eventually.of_forall hc))))
  apply lintegral_mono_ae
  filter_upwards [h.intrinsic_nonexplosion A] with ω hw
  refine (tendsto_nhds_of_eventually_eq ?_).liminf_eq.ge
  filter_upwards [hw.eventually_gt_atTop t] with n hn
  simp [cut, hn]

omit h in
private lemma nonempty_replace (A : Pop) (a : List ℕ) {j : ℕ} (hj : 0 < j) :
    (replace A a j).Nonempty :=
  ⟨a ++ [0], mem_union.mpr (.inr (mem_image.mpr ⟨0, mem_range.mpr hj, rfl⟩))⟩

omit h in
private lemma same_sum {s t : Pop} (hs : s.Nonempty) (ht : t.Nonempty) (he : s.card = t.card)
    {f g : List ℕ → ℝ≥0∞} (hfg : ∀ a ∈ s, ∀ b ∈ t, f a = g b) :
    ∑ a ∈ s, f a = ∑ b ∈ t, g b := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  calc
    _ = ∑ _ ∈ s, g b := sum_congr rfl fun i hi ↦ hfg i hi b hb
    _ = ∑ _ ∈ t, f a := by rw [sum_const, sum_const, he, hfg a ha b hb]
    _ = _ := sum_congr rfl fun i hi ↦ hfg a ha i hi

private lemma cut_card (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsAntichain (@List.IsPrefix ℕ) ↑A) (hB : IsAntichain (@List.IsPrefix ℕ) ↑B)
    (he : A.card = B.card) (ht : 0 ≤ t) (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ ω, cut ρ A (f ∘ card) n t ω ∂μ) = ∫⁻ ω, cut ρ B (f ∘ card) n t ω ∂μ := by
  induction n generalizing t A B with
  | zero => simp [cut, JumpHold.jumpTime, not_lt.mpr ht]
  | succ n ih =>
    have hq : q A = q B := by
      rw [holdRate_of_isActive (h.intrinsic_active ha),
        holdRate_of_isActive (h.intrinsic_active hb), he]
    rw [cut_succ h ha ht, cut_succ h hb ht, hq, Function.comp_apply, he]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    refine congrArg (_ * ·) (same_sum ha hb he fun a ha' b hb' ↦ tsum_congr fun j ↦ ?_)
    by_cases hj : j = 0
    · simp [hj, h.deathRate_eq_zero]
    have hp := Nat.pos_of_ne_zero hj
    rw [ih (nonempty_replace A a hp) (nonempty_replace B b hp)
      (isAntichain_replace hA ha' j) (isAntichain_replace hB hb' j)
      (by rw [card_replace hA ha', card_replace hB hb', he]) (sub_nonneg.mpr hu.2)]

/-- Under `IsGeneralizedLogistic Λ ρ T`, two nonempty prefix-free populations of the same
size give equal expectations of every nonnegative size test at each time `t ≥ 0` under
the intrinsic law. -/
theorem value_card (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsAntichain (@List.IsPrefix ℕ) ↑A) (hB : IsAntichain (@List.IsPrefix ℕ) ↑B)
    (he : A.card = B.card) (ht : 0 ≤ t) (f : ℕ → ℝ≥0∞) :
    value L A t (f ∘ card) = value L B t (f ∘ card) := by
  apply le_antisymm
  · apply value_le h
    intro n
    rw [cut_card h ha hb hA hB he ht]
    exact lintegral_mono fun ω ↦ by unfold cut; split <;> simp
  · apply value_le h
    intro n
    rw [cut_card h hb ha hB hA he.symm ht]
    exact lintegral_mono fun ω ↦ by unfold cut; split <;> simp

/-! ## Superposition at the first jump -/

omit h in
private noncomputable def pairValue (A B : Pop) (t : ℝ) (f : Pop → ℝ≥0∞) :=
  ∫⁻ ω, value L B t (fun Z ↦ f (atTime L A ω t ∪ Z)) ∂μ

omit h in
private lemma measurable_pair (A B : Pop) (f : Pop → ℝ≥0∞) :
    Measurable (fun t ↦ pairValue (ρ := ρ) A B t f) := by
  have hm : Measurable (fun p : ℝ × Pop ↦ value L B p.1 (fun Z ↦ f (p.2 ∪ Z))) :=
    measurable_from_prod_countable_left fun X ↦ measurable_value L B (fun Z ↦ f (X ∪ Z))
  exact (hm.comp (measurable_fst.prodMk
    (measurable_atTime L A measurable_fst measurable_snd))).lintegral_prod_right'

omit h in
private noncomputable def win (A B : Pop) (t : ℝ) (f : Pop → ℝ≥0∞) (ω η : Steps) :=
  if wait A ω ≤ t then
    if wait A ω < wait B η then f (atTime L A ω t ∪ atTime L B η t) else 0
  else 0

omit h in
private lemma measurable_win (A B : Pop) (t : ℝ) (f : Pop → ℝ≥0∞) :
    Measurable (Function.uncurry (win (ρ := ρ) A B t f)) := by
  have hw : Measurable (fun p : Steps × Steps ↦ wait A p.1) :=
    (measurable_wait A).comp measurable_fst
  refine Measurable.ite (measurableSet_le hw measurable_const) (Measurable.ite
    (measurableSet_lt hw ((measurable_wait B).comp measurable_snd)) ?_ measurable_const)
    measurable_const
  exact (measurable_of_countable (fun z : Pop × Pop ↦ f (z.1 ∪ z.2))).comp
    ((measurable_atTime L A measurable_const measurable_fst).prodMk
      (measurable_atTime L B measurable_const measurable_snd))

private lemma win_integral (ha : A.Nonempty) (B : Pop) (ht : 0 ≤ t) (f : Pop → ℝ≥0∞) :
    (∫⁻ ω, ∫⁻ η, win (ρ := ρ) A B t f ω η ∂μ ∂μ) =
      ∫⁻ u in Set.Ioc (0 : ℝ) t, survival (q A + q B) u *
        ∑ a ∈ A, ∑' j, pairValue (ρ := ρ) (replace A a j) B (t - u) f * ρ j := by
  let F := fun (u : ℝ) C (ω : Steps) ↦ survival (q B) u *
    value L B (t - u) (fun Z ↦ f (atTime L C ω (t - u) ∪ Z))
  have hm : Measurable (fun p : ℝ × Pop ↦ value L B p.1 (fun Z ↦ f (p.2 ∪ Z))) :=
    measurable_from_prod_countable_left fun X ↦ measurable_value L B (fun Z ↦ f (X ∪ Z))
  have hF (C) : Measurable fun p : ℝ × Steps ↦ F p.1 C p.2 := by
    have hs : Measurable (fun p : ℝ × Steps ↦ t - p.1) := measurable_const.sub measurable_fst
    exact ((measurable_survival _).comp measurable_fst).mul
      (hm.comp (hs.prodMk (measurable_atTime L C hs measurable_snd)))
  refine Eq.trans ?_ ((first (h.intrinsic_active ha) hF t).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [atTime_first_cases h A ht,
      PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω he hp
    by_cases hw : wait A ω ≤ t
    · have hn : 0 ≤ wait A ω := (div_pos (hp 0) (holdRate_pos L A)).le
      have hh := held_value L B (h.intrinsic_nonexplosion B) hn (sub_nonneg.mpr hw)
        (fun Z ↦ f (atTime L A ω t ∪ Z))
      rw [add_sub_cancel] at hh
      simp only [win, hw, ↓reduceIte]
      rw [hh, he, ite_eq_right (not_lt.mpr hw)]
      rfl
    · simp [win, hw]
  refine lintegral_congr fun u ↦ ?_
  simp only [F, survival_add, pairValue, mul_assoc, mul_sum, ← ENNReal.tsum_mul_left]
  refine sum_congr rfl fun a _ ↦ tsum_congr fun j ↦ ?_
  rw [lintegral_const_mul' _ _ (show survival (q B) u ≠ ∞ from ENNReal.ofReal_ne_top),
    mul_assoc]

private lemma pair_bound (ha : A.Nonempty) (hb : B.Nonempty) (ht : 0 ≤ t)
    (f : Pop → ℝ≥0∞) :
    survival (q A + q B) t * f (A ∪ B) +
      ((∫⁻ u in Set.Ioc (0 : ℝ) t, survival (q A + q B) u *
        ∑ a ∈ A, ∑' j, pairValue (ρ := ρ) (replace A a j) B (t - u) f * ρ j) +
      ∫⁻ u in Set.Ioc (0 : ℝ) t, survival (q B + q A) u *
        ∑ b ∈ B, ∑' j, pairValue (ρ := ρ) (replace B b j) A (t - u) f * ρ j) ≤
      pairValue (ρ := ρ) A B t f := by
  let neither := fun (ω η : Steps) ↦
    if t < wait A ω then if t < wait B η then f (A ∪ B) else 0 else 0
  have hn : survival (q A + q B) t * f (A ∪ B) =
      ∫⁻ ω, ∫⁻ η, neither ω η ∂μ ∂μ := by
    rw [survival_add, mul_assoc, ← no_jump h A ht, ← no_jump h B ht]
    exact lintegral_congr fun ω ↦ by by_cases he : t < wait A ω <;> simp [neither, he]
  rw [hn, ← win_integral h ha B ht, ← win_integral h hb A ht,
    lintegral_lintegral_swap (measurable_win (ρ := ρ) B A t f).aemeasurable]
  refine le_trans (add_le_add le_rfl (le_lintegral_add _ _)) ((le_lintegral_add _ _).trans ?_)
  refine lintegral_mono_ae ?_
  filter_upwards [atTime_first_cases h A ht] with ω hw
  refine le_trans (add_le_add le_rfl (le_lintegral_add _ _)) ((le_lintegral_add _ _).trans ?_)
  refine lintegral_mono_ae ?_
  filter_upwards [atTime_first_cases h B ht] with η he
  simp only [neither, win, union_comm (atTime L B η t)]
  by_cases hx : t < wait A ω
  · by_cases hy : t < wait B η
    · simp [hx, hy, hw, he, not_le.mpr hx, not_le.mpr hy]
    · simp [hx, hy, not_le.mpr hx, le_of_not_gt hy, (le_of_not_gt hy).trans_lt hx]
  have hx' := le_of_not_gt hx
  rcases lt_trichotomy (wait A ω) (wait B η) with e | e | e
  · simp [hx', hx, e, e.not_gt]
  · simp [hx, ← e]
  · simp [hx', hx, e, e.not_gt, e.le.trans hx']

omit h in
private lemma replace_union {a : List ℕ} (ha : a ∈ A) (hd : Disjoint A B) (j : ℕ) :
    replace (A ∪ B) a j = replace A a j ∪ B := by
  rw [replace, replace, erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd ha)]
  ac_rfl

omit h in
private lemma replace_disjoint {a : List ℕ} (ha : a ∈ A) (hd : Disjoint A B)
    (hc : IsAntichain (@List.IsPrefix ℕ) ↑(A ∪ B)) (j : ℕ) : Disjoint (replace A a j) B := by
  refine disjoint_left.mpr fun b hb hb' ↦ ?_
  rcases mem_union.mp hb with hb | hb
  · exact disjoint_left.mp hd (mem_erase.mp hb).2 hb'
  obtain ⟨k, _, rfl⟩ := mem_image.mp hb
  exact hc (mem_union_left B ha) (mem_union_right A hb')
    (by simp) (List.prefix_append _ _)

private lemma cut_union (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hc : IsAntichain (@List.IsPrefix ℕ) ↑(A ∪ B)) (ht : 0 ≤ t)
    (f : Pop → ℝ≥0∞) (n : ℕ) :
    (∫⁻ ω, cut ρ (A ∪ B) f n t ω ∂μ) ≤ pairValue (ρ := ρ) A B t f := by
  induction n generalizing A B t with
  | zero => simp [cut, JumpHold.jumpTime, not_lt.mpr ht]
  | succ n ih =>
    have hq : q (A ∪ B) = q A + q B := by
      rw [holdRate_of_isActive (h.intrinsic_active ha.inl), card_union_of_disjoint hd,
        holdRate_of_isActive (h.intrinsic_active ha), holdRate_of_isActive (h.intrinsic_active hb),
        Nat.cast_add, add_mul]
    rw [cut_succ h ha.inl ht, hq]
    refine le_trans ?_ (pair_bound h ha hb ht f)
    apply add_le_add le_rfl
    have hm : Measurable (fun u ↦ survival (q A + q B) u *
        ∑ a ∈ A, ∑' j, pairValue (ρ := ρ) (replace A a j) B (t - u) f * ρ j) := by
      refine (measurable_survival _).mul (A.measurable_fun_sum fun a _ ↦
        Measurable.tsum fun j ↦ ?_)
      exact ((measurable_pair _ _ _).comp (measurable_const.sub measurable_id')).mul_const _
    rw [← lintegral_add_left hm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [add_comm (q B), ← mul_add, sum_union hd]
    apply mul_le_mul_right
    have aux (X Y : Pop) (hy : Y.Nonempty) (hd' : Disjoint X Y)
        (hc' : IsAntichain (@List.IsPrefix ℕ) ↑(X ∪ Y)) :
        (∑ x ∈ X, ∑' j, (∫⁻ ω, cut ρ (replace (X ∪ Y) x j) f n (t - u) ω ∂μ) * ρ j) ≤
          ∑ x ∈ X, ∑' j, pairValue (ρ := ρ) (replace X x j) Y (t - u) f * ρ j := by
      refine sum_le_sum fun x hx' ↦ tsum_le_tsum fun j ↦ ?_
      by_cases hj : j = 0
      · simp [hj, h.deathRate_eq_zero]
      rw [replace_union hx' hd']
      have hi := isAntichain_replace hc' (mem_union_left Y hx') j
      rw [replace_union hx' hd'] at hi
      exact mul_le_mul_left (ih (nonempty_replace X x (Nat.pos_of_ne_zero hj)) hy
        (replace_disjoint hx' hd' hc' j) hi (sub_nonneg.mpr hu.2)) _
    apply add_le_add (aux A B hb hd hc)
    rw [union_comm A B]
    exact aux B A ha hd.symm (by rwa [union_comm])

omit h in
private lemma eq_of_domination {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Steps → Pop} {Y : Ω → Pop} (hx : Measurable X)
    (hy : Measurable Y) (hle : ∀ f : Pop → ℝ≥0∞, (∫⁻ ω, f (X ω) ∂μ) ≤ ∫⁻ ω, f (Y ω) ∂ν)
    (f : Pop → ℝ≥0∞) : (∫⁻ ω, f (X ω) ∂μ) = ∫⁻ ω, f (Y ω) ∂ν := by
  have he : (μ).map X = ν.map Y := by
    refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr fun s hs ↦ ?_)
      (by rw [Measure.map_apply hx .univ, Measure.map_apply hy .univ]; simp)
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      lintegral_map (measurable_of_countable _) hx, lintegral_map (measurable_of_countable _) hy]
    exact hle _
  rw [← lintegral_map (measurable_of_countable f) hx, he, lintegral_map
    (measurable_of_countable f) hy]

/-- Assume `IsGeneralizedLogistic Λ ρ T`. For two disjoint nonempty populations with
prefix-free union and `t ≥ 0`, the intrinsic transition on their union agrees on every
nonnegative test with the union of two independent populations at time `t`. -/
theorem value_union (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hc : IsAntichain (@List.IsPrefix ℕ) ↑(A ∪ B)) (ht : 0 ≤ t) (f : Pop → ℝ≥0∞) :
    value L (A ∪ B) t f =
      ∫⁻ ω, value L B t (fun Z ↦ f (atTime L A ω t ∪ Z)) ∂μ := by
  let Y := fun p : Steps × Steps ↦ atTime L A p.1 t ∪ atTime L B p.2 t
  have hy : Measurable Y :=
    (measurable_of_countable (fun z : Pop × Pop ↦ z.1 ∪ z.2)).comp
      ((measurable_atTime L A measurable_const measurable_fst).prodMk
        (measurable_atTime L B measurable_const measurable_snd))
  have he (g : Pop → ℝ≥0∞) : (∫⁻ p, g (Y p) ∂(μ).prod μ) = pairValue (ρ := ρ) A B t g :=
    lintegral_prod _ ((measurable_of_countable g).comp hy).aemeasurable
  refine Eq.trans ?_ (he f)
  apply eq_of_domination (measurable_atTime L (A ∪ B) measurable_const measurable_id) hy
  intro g
  rw [he]
  exact value_le h _ _ _ (cut_union h ha hb hd hc ht g)

end ProbabilityTheory.SizeDependentBranching.Splitting
