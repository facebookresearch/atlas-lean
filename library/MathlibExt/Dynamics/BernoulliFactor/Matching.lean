/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Density
import MathlibExt.Probability.Configuration.BernoulliErgodicity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Matching requests to edges

For each possible relative position, match all free pairs in parallel. Both sides count the
same successful stages, up to translation. Surplus on the supply side and ergodicity therefore
make all requests succeed almost surely. Defaults define the allocation on every input.
-/

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory
open scoped ENNReal NNReal

private lemma first_exists (p : ℕ → Prop) : ∃ n, p n ∨ ¬ ∃ i, p i := by
  by_cases h : ∃ i, p i
  · exact ⟨_, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The least index satisfying the test, with zero as default. -/
public noncomputable def first (p : ℕ → Prop) : ℕ := Nat.find (first_exists p)

public lemma first_spec {p : ℕ → Prop} (hp : ∃ n, p n) : p (first p) := by
  classical
  exact (Nat.find_spec (first_exists p)).resolve_right (not_not.mpr hp)

public lemma measurable_first {Ω : Type} [MeasurableSpace Ω] (p : Ω → ℕ → Prop)
    (h : ∀ n, MeasurableSet {x | p x n}) : Measurable (fun x => first (p x)) := by
  classical
  apply measurable_find (fun x => first_exists (p x))
  intro n
  change MeasurableSet ({x | p x n} ∪ {x | ∃ i, p x i}ᶜ)
  rw [← Set.iUnion_ofPred]
  exact (h n).union (MeasurableSet.iUnion h).compl

variable {G : Type} [Group G]

open StatMech in
public lemma hit [Countable G] [Infinite G] {A : Set (Config G)} (hA : MeasurableSet A)
    (ha : twoShiftMeasure G A ≠ 0) : ∀ᵐ x ∂twoShiftMeasure G, ∃ g, view g x ∈ A := by
  let b : Bool → Fin 2 := fun v => if v then 1 else 0
  let f : ConfigSpace G → Config G := fun x g => b (x g)
  let p : ℝ≥0 := 1 / 2
  have hp : p ≤ 1 := by norm_num [p]
  have hb : (bernoulliMeasure p hp).map b =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)) := by
    refine Measure.ext_of_singleton fun a => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ProbabilityTheory.uniformOn_univ]
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) a with rfl | rfl
    · rw [show b ⁻¹' {(0 : Fin 2)} = {false} by ext v; cases v <;> simp [b],
        bernoulliMeasure_apply_false, show 1 - p = p by
          apply tsub_eq_of_eq_add; norm_num [p]]
      norm_num [p]
    · rw [show b ⁻¹' {(1 : Fin 2)} = {true} by ext v; cases v <;> simp [b],
        bernoulliMeasure_apply_true]
      norm_num [p]
  have hf : MeasurePreserving f (bernoulliProductMeasure p hp) (twoShiftMeasure G) := by
    refine ⟨Measurable.of_eval (fun g => (measurable_of_countable b).comp
      (measurable_pi_apply g)), ?_⟩
    unfold bernoulliProductMeasure f twoShiftMeasure
    rw [Measure.infinitePi_map_pi _ (f := fun _ => b) (fun _ => measurable_of_countable _)]
    simp_rw [hb]
  let H := {x | ∃ g, view g x ∈ A}
  have hm : MeasurableSet H := by
    unfold H; rw [← Set.iUnion_ofPred]
    exact MeasurableSet.iUnion fun g => hA.preimage (measurable_view g)
  have hi (g : G) : ConfigSpace.shift g ⁻¹' (f ⁻¹' H) = f ⁻¹' H := by
    ext x
    change (∃ k, view k (view g⁻¹ (f x)) ∈ A) ↔ ∃ k, view k (f x) ∈ A
    simp only [view_view]
    exact ⟨fun ⟨k, h⟩ => ⟨_, h⟩, fun ⟨k, h⟩ => ⟨g * k, by simpa⟩⟩
  have h := FK.bernoulli_ergodic (G := G) (E := G)
    (fun _ _ => Set.Subsingleton.finite fun _ hx _ hy => mul_right_cancel (hx.trans hy.symm))
    p hp (hm.preimage hf.measurable) hi
  rw [hf.measure_preimage hm.nullMeasurableSet, measure_univ] at h
  have hn : twoShiftMeasure G H ≠ 0 := fun he => ha (measure_mono_null
    (show A ⊆ H from fun x hx => ⟨1, by simpa⟩) he)
  exact (ae_iff_prob_eq_one (measurableSet_setOfPred.mp hm)).mpr (h.resolve_left hn)

private lemma count_by_stage {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (b : ℕ → I) (W : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (W n))
    (hu : ∀ n m, b n = b m → ∀ x, x ∈ W n → x ∈ W m → n = m) :
    ∑ i, μ {x | ∃ n, b n = i ∧ x ∈ W n} = ∑' n, μ (W n) := by
  classical
  have hf (i : I) : μ {x | ∃ n, b n = i ∧ x ∈ W n} = ∑' n, if b n = i then μ (W n) else 0 := by
    let A (n : ℕ) := if b n = i then W n else ∅
    have he : {x | ∃ n, b n = i ∧ x ∈ W n} = ⋃ n, A n := by ext; simp [A]
    rw [he, measure_iUnion]
    · exact tsum_congr fun n => by unfold A; split <;> simp
    · intro n m h
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      by_cases hn : b n = i
      · by_cases hm' : b m = i
        · exact h (hu _ _ (hn.trans hm'.symm) x (by simpa [A, hn] using hx)
            (by simpa [A, hm'] using hy))
        · simp [A, hm'] at hy
      · simp [A, hn] at hx
    · intro n; unfold A; split <;> simp [hm]
  simp_rw [hf]
  have hswap := tsum_comm (f := fun (i : I) (n : ℕ) => if b n = i then μ (W n) else 0)
  simpa [tsum_fintype] using hswap

namespace Greedy

variable {I : Type} (D : Set (Config G)) (S : I → Set (Config G))
  (b : ℕ → Bool) (d : ℕ → G) (s : ℕ → I)

private def win (n : ℕ) : Set (Config G) :=
  {x | x ∈ D ∧ view (d n) x ∈ S (s n) ∧
    (∀ j, j < n → b j = b n → x ∉ win j) ∧
    ∀ j, j < n → s j = s n → view (d n * (d j)⁻¹) x ∉ win j}
termination_by n

local notation "W" => win D S b d s

private lemma measurable_win (hD : MeasurableSet D) (hS : ∀ i, MeasurableSet (S i)) (n : ℕ) :
    MeasurableSet (W n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [win]
    change MeasurableSet (D ∩ (view (d n) ⁻¹' S (s n) ∩
      ({x | ∀ j, j < n → b j = b n → x ∉ W j} ∩
        {x | ∀ j, j < n → s j = s n → view (d n * (d j)⁻¹) x ∉ W j})))
    refine hD.inter (((hS _).preimage (measurable_view _)).inter (MeasurableSet.inter ?_ ?_))
    · simp only [← Set.iInter_ofPred]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
        MeasurableSet.iInter fun _ => (ih j hj).compl
    · simp only [← Set.iInter_ofPred]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
        MeasurableSet.iInter fun _ => ((ih j hj).preimage (measurable_view _)).compl

private lemma unique_left (n m : ℕ) (he : b n = b m) (x : Config G)
    (hn : x ∈ W n) (hm : x ∈ W m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · rw [win] at hm; exact (hm.2.2.1 n h he hn).elim
  · exact h
  · rw [win] at hn; exact (hn.2.2.1 m h he.symm hm).elim

private lemma unique_right (n m : ℕ) (he : s n = s m) (x : Config G)
    (hn : view (d n)⁻¹ x ∈ W n) (hm : view (d m)⁻¹ x ∈ W m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · rw [win] at hm
    exact (hm.2.2.2 n h he (by simpa [← mul_assoc] using hn)).elim
  · exact h
  · rw [win] at hn
    exact (hn.2.2.2 m h he.symm (by simpa [← mul_assoc] using hm)).elim

private def used (i : I) := {x | ∃ n, s n = i ∧ view (d n)⁻¹ x ∈ W n}

private lemma balance [Fintype I] (hD : MeasurableSet D) (hS : ∀ i, MeasurableSet (S i)) :
    ∑ i, twoShiftMeasure G (used D S b d s i) ≤ 2 * twoShiftMeasure G D := by
  let μ := twoShiftMeasure G
  have hw := measurable_win D S b d s hD hS
  have h := count_by_stage μ s (fun n => view (d n)⁻¹ ⁻¹' W n)
    (fun n => (hw n).preimage (measurable_view _)) (unique_right D S b d s)
  have he (n : ℕ) : μ (view (d n)⁻¹ ⁻¹' W n) = μ (W n) :=
    (preserving_view _).measure_preimage (hw n).nullMeasurableSet
  simp_rw [he] at h
  rw [← count_by_stage μ b W hw (unique_left D S b d s)] at h
  refine h.trans_le ?_
  have hle (i : Bool) : μ {x | ∃ n, b n = i ∧ x ∈ W n} ≤ μ D := by
    apply measure_mono
    rintro x ⟨n, _, hx⟩
    rw [win] at hx; exact hx.1
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (hle _) (hle _)

private lemma win_same {x y : Config G}
    (hD : ∀ g, view g x ∈ D ↔ view g y ∈ D)
    (hS : ∀ g i, view g x ∈ S i ↔ view g y ∈ S i) (n : ℕ) (g : G) :
    view g x ∈ W n ↔ view g y ∈ W n := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    rw [win]
    simp only [Set.mem_ofPred_eq, view_view, hD, hS]
    apply and_congr_right; intro
    apply and_congr_right; intro
    exact and_congr (forall_congr' fun j => forall_congr' fun hj =>
      imp_congr_right fun _ => not_congr (ih j hj g))
      (forall_congr' fun j => forall_congr' fun hj =>
        imp_congr_right fun _ => not_congr (ih j hj _))

private lemma complete [Fintype I] [Countable G] [Infinite G]
    (hall : ∀ a g i, ∃ n, b n = a ∧ d n = g ∧ s n = i)
    (hD : MeasurableSet D) (hS : ∀ i, MeasurableSet (S i))
    (he : 2 * (twoShiftMeasure G).real D < ∑ i, (twoShiftMeasure G).real (S i)) :
    ∀ᵐ x ∂twoShiftMeasure G, ∀ g, view g x ∈ D → ∀ a, ∃ n, b n = a ∧ view g x ∈ W n := by
  let μ := twoShiftMeasure G
  let U := used D S b d s
  have hm (i : I) : MeasurableSet (U i) := by
    unfold U used
    rw [← Set.iUnion_ofPred]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : s n = i
    · simp only [hn, true_and]
      exact (measurable_win D S b d s hD hS n).preimage (measurable_view (d n)⁻¹)
    · simp [hn]
  have hlt : 2 * μ D < ∑ i, μ (S i) := by
    apply (ENNReal.toReal_lt_toReal (by finiteness)
      (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))).mp
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_mul]
    simpa [μ, Measure.real] using he
  obtain ⟨i, hi⟩ : ∃ i, μ (S i \ U i) ≠ 0 := by
    by_contra! h
    apply hlt.not_ge
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (balance D S b d s hD hS)
    calc
      μ (S i) ≤ μ (U i ∪ (S i \ U i)) := measure_mono (by
        intro x hx; by_cases h : x ∈ U i <;> tauto)
      _ ≤ μ (U i) + μ (S i \ U i) := measure_union_le _ _
      _ = μ (U i) := by rw [h, add_zero]
  filter_upwards [hit ((hS i).diff (hm i)) hi] with x hx
  obtain ⟨u, hu, hfree⟩ := hx
  intro g hg a
  by_contra! h
  obtain ⟨n, hn, hd, hs⟩ := hall a (g⁻¹ * u) i
  apply h n hn
  rw [win]
  refine ⟨hg, by simpa [hd, hs] using hu, fun j _ hj => h j (hj.trans hn), ?_⟩
  intro j _ hj hj'
  exact hfree ⟨j, hj.trans hs, by simpa [hd, ← mul_assoc] using hj'⟩

end Greedy

/-- Allocation of different supply items to the two requests at every marked point. The first
three properties hold everywhere. Availability and injectivity hold almost surely. -/
public structure Allocation (D : Set (Config G)) {I : Type} (S : I → Set (Config G)) where
  edge : Config G → G → Bool → G × I
  measurable : ∀ g a e, MeasurableSet {x | edge x g a = e}
  moves : ∀ x h g a, edge (view h x) g a = (h⁻¹ * (edge x (h * g) a).1, (edge x (h * g) a).2)
  fixed : ∀ x y, (∀ g, view g x ∈ D ↔ view g y ∈ D) →
    (∀ g i, view g x ∈ S i ↔ view g y ∈ S i) → edge x = edge y
  valid : ∀ᵐ x ∂twoShiftMeasure G,
    (∀ g, view g x ∈ D → ∀ a, view (edge x g a).1 x ∈ S (edge x g a).2) ∧
    ∀ g, view g x ∈ D → ∀ h, view h x ∈ D → ∀ a b, edge x g a = edge x h b → g = h ∧ a = b

open Greedy in
/-- Greedy matching by relative offset for two requests per mark and finite supply types. -/
public theorem exists_allocation [Countable G] [Infinite G] {I : Type} [Fintype I] [Nonempty I]
    {D : Set (Config G)} {S : I → Set (Config G)} (hD : MeasurableSet D)
    (hS : ∀ i, MeasurableSet (S i))
    (he : 2 * (twoShiftMeasure G).real D < ∑ i, (twoShiftMeasure G).real (S i)) :
    Nonempty (Allocation D S) := by
  obtain ⟨t, ht⟩ := exists_surjective_nat (Bool × G × I)
  let b (n : ℕ) := (t n).1
  let d (n : ℕ) := (t n).2.1
  let s (n : ℕ) := (t n).2.2
  have hall (a : Bool) (g : G) (i : I) : ∃ n, b n = a ∧ d n = g ∧ s n = i := by
    obtain ⟨n, hn⟩ := ht (a, g, i)
    exact ⟨n, by simp [b, d, s, hn]⟩
  let W := win D S b d s
  let stage (x : Config G) (g : G) (a : Bool) := first (fun n => b n = a ∧ view g x ∈ W n)
  let e (x : Config G) (g : G) (a : Bool) := (g * d (stage x g a), s (stage x g a))
  refine ⟨⟨e, ?_, ?_, ?_, ?_⟩⟩
  · intro g a z
    have hm : Measurable (fun x => stage x g a) := by
      apply measurable_first (fun x n => b n = a ∧ view g x ∈ W n)
      intro n
      by_cases h : b n = a
      · simp only [h, true_and]
        exact (measurable_win D S b d s hD hS n).preimage (measurable_view g)
      · simp [h]
    exact hm (show MeasurableSet {n | (g * d n, s n) = z} from .of_discrete)
  · intro x h g a
    simp [e, stage, mul_assoc]
  · intro x y h h'
    have hst (g : G) (a : Bool) : stage x g a = stage y g a := by
      unfold stage
      exact congrArg first (funext fun n => propext
        (and_congr_right fun _ => win_same D S b d s h h' n g))
    funext g a; simp [e, hst]
  · filter_upwards [complete D S b d s hall hD hS he] with x hx
    have hs (g) (hg : view g x ∈ D) (a) :
        b (stage x g a) = a ∧ view g x ∈ W (stage x g a) := first_spec (hx g hg a)
    constructor
    · intro g hg a
      have hw := (hs g hg a).2
      unfold W at hw; rw [win] at hw
      simpa only [e, view_view] using hw.2.1
    · intro g hg h hh a c heq
      obtain ⟨ha, hw⟩ := hs g hg a
      obtain ⟨hc, hw'⟩ := hs h hh c
      have he₁ : g * d (stage x g a) = h * d (stage x h c) := congrArg Prod.fst heq
      have he₂ : s (stage x g a) = s (stage x h c) := (Prod.mk.inj heq).2
      have hst := unique_right D S b d s _ _ he₂ (view (g * d (stage x g a)) x)
        (by simpa using hw) (by rw [he₁]; simpa using hw')
      rw [hst] at he₁ ha
      exact ⟨mul_right_cancel he₁, ha.symm.trans hc⟩

end MathlibExt.Dynamics.BernoulliFactor
