/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Founder

/-!
# Splitting the initial tree

The oldest daughter choice is the last bit of a reverse word. Projecting onto the two values
of this bit gives independent forests, neither using the initial cell coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Real

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0
local notation "o" => ((0, []) : Cell)

variable {b d t : ℝ} {w : Ω}

/-- Attach the oldest daughter choice to each cell of a fresh forest. -/
@[expose] public def branch (a : Bool) (c : Cell) : Cell := (c.1, c.2 ++ [a])

/-- Noise driving the subtree below daughter `a`. -/
@[expose] public def subtree (a : Bool) (w : Ω) : Ω := w ∘ branch a

private theorem branches_inj : Function.Injective (fun z : Bool × Cell ↦ branch z.1 z.2) := by
  rintro ⟨a, i, p⟩ ⟨a', i', p'⟩ h
  simp only [branch, Prod.mk.injEq, List.append_singleton_inj] at h ⊢
  tauto

private theorem pair_law : MeasurePreserving (fun w ↦ (subtree false w, subtree true w))
    P ((P).prod P) := by
  have h₁ : MeasurePreserving (fun w : Ω ↦ fun z : Bool × Cell ↦ w (branch z.1 z.2)) P
      (Measure.infinitePi fun _ : Bool × Cell ↦ cellLaw 0) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      («P» := fun _ : Cell ↦ cellLaw 0) branches_inj⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.curry Bool Cell CellNoise)
      (Measure.infinitePi fun _ : Bool × Cell ↦ cellLaw 0)
      (Measure.infinitePi fun _ : Bool ↦ P) :=
    ⟨(MeasurableEquiv.curry Bool Cell CellNoise).measurable,
      Measure.infinitePi_map_curry (fun _ : Bool ↦ fun _ : Cell ↦ cellLaw 0)⟩
  have h₃ : MeasurePreserving (fun z : Bool → Ω ↦ (z false, z true))
      (Measure.infinitePi fun _ : Bool ↦ P) ((P).prod P) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod («P» := fun _ : Bool ↦ P) (by decide)⟩
  exact h₃.comp (h₂.comp h₁)

/-- Both daughter forests have the same law as the original forest. -/
public theorem subtree_law (a : Bool) : MeasurePreserving (subtree a) P P := by
  cases a
  · exact measurePreserving_fst.comp pair_law
  · exact measurePreserving_snd.comp pair_law

/-- The first cell and both daughter forests have the product of their respective laws. -/
public theorem split_law : MeasurePreserving (fun w : Ω ↦ (w o, subtree false w, subtree true w))
    P ((cellLaw 0).prod ((P).prod P)) := by
  let S := fun w : Ω ↦ (w o, subtree false w, subtree true w)
  let U := fun z : Ω × CellNoise ↦ Function.update z.1 o z.2
  have hm : Measurable S := (measurable_pi_apply o).prodMk pair_law.measurable
  have h := (MeasurePreserving.id (cellLaw 0)).prod pair_law
  have he (a : Bool) (z : Ω × CellNoise) : subtree a (U z) = subtree a z.1 := by
    funext c
    exact Function.update_of_ne (show branch a c ≠ o by simp [branch]) z.2 z.1
  have hs : MeasurePreserving (S ∘ U) ((P).prod (cellLaw 0)) ((cellLaw 0).prod ((P).prod P)) := by
    have eq : S ∘ U = Prod.map id (fun w ↦ (subtree false w, subtree true w)) ∘ Prod.swap := by
      funext z
      simp only [Function.comp_apply, S, he]
      simp [U, Prod.map, Prod.swap]
    rw [eq]
    exact h.comp Measure.measurePreserving_swap
  refine ⟨hm, ?_⟩
  change Measure.map S P = _
  conv_lhs => rw [← (refresh o).map_eq, Measure.map_map hm (refresh o).measurable]
  exact hs.map_eq

private theorem branch_time (b d : ℝ) (w : Ω) (a : Bool) (p : List Bool) :
    birthTime b d w 0 (p ++ [a]) = lifetime b d w o + birthTime b d (subtree a w) 0 p := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [List.cons_append, birthTime, ih, add_assoc]
    rfl

private theorem branch_born (a : Bool) (p : List Bool) :
    IsBorn 1 b d w 0 (p ++ [a]) ↔ Divides b d w o ∧ IsBorn 1 b d (subtree a w) 0 p := by
  induction p with
  | nil => simp [IsBorn]
  | cons x p ih =>
    simp only [List.cons_append, IsBorn, ih, and_assoc]
    rfl

private theorem branch_alive (a : Bool) (c : Cell) :
    IsAlive 1 b d w t (branch a c) ↔
      Divides b d w o ∧ IsAlive 1 b d (subtree a w) (t - lifetime b d w o) c := by
  obtain ⟨i, p⟩ := c
  by_cases hi : i = 0
  · subst i
    simp only [IsAlive, BornBy, branch, branch_born, branch_time, and_assoc]
    have he : lifetime b d w (0, p ++ [a]) = lifetime b d (subtree a w) (0, p) := rfl
    rw [he]
    grind
  · constructor
    · exact fun h ↦ (hi (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (isBorn_lt h.1.1)))).elim
    · exact fun h ↦ (hi (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (isBorn_lt h.2.1.1)))).elim

private theorem split_population (ht : lifetime b d w o ≤ t)
    (hf : LocallyFinite (initial 1) b d (subtree false w))
    (hg : LocallyFinite (initial 1) b d (subtree true w)) :
    popSize 1 b d t w = if (w o).2.1.val < b / (b + d) then
      popSize 1 b d (t - lifetime b d w o) (subtree false w) +
        popSize 1 b d (t - lifetime b d w o) (subtree true w) else 0 := by
  let u := t - lifetime b d w o
  let A (a : Bool) := {c | IsAlive 1 b d (subtree a w) u c}
  have hu (c : Cell) (hc : IsAlive 1 b d w t c) :
      ∃ a, Divides b d w o ∧ c ∈ branch a '' A a := by
    obtain ⟨i, p⟩ := c
    have hi : i < 1 := isBorn_lt hc.1.1
    have : i = 0 := by omega
    subst i
    rcases List.eq_nil_or_concat p with rfl | ⟨l, a, rfl⟩
    · have hp : t < 0 + lifetime b d w o := hc.2
      rw [zero_add] at hp
      exact (ht.not_gt hp).elim
    · rw [List.concat_eq_append] at hc ⊢
      have h := (branch_alive a (0, l)).mp hc
      exact ⟨a, h.1, (0, l), h.2, rfl⟩
  split_ifs with hd
  · have he : {c | IsAlive 1 b d w t c} = branch false '' A false ∪ branch true '' A true := by
      ext c
      constructor
      · intro hc
        obtain ⟨a, _, ha⟩ := hu c hc
        cases a <;> [exact Or.inl ha; exact Or.inr ha]
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact (branch_alive _ _).mpr ⟨hd, hz⟩
        · exact (branch_alive _ _).mpr ⟨hd, hz⟩
    have hdis : Disjoint (branch false '' A false) (branch true '' A true) := by
      apply disjoint_left.mpr
      rintro _ ⟨c, _, rfl⟩ ⟨z, _, heq⟩
      simp [branch, List.append_singleton_inj] at heq
    have hi (a : Bool) : Function.Injective (branch a) := fun c z h ↦
      congrArg Prod.snd (branches_inj (a₁ := (a, c)) (a₂ := (a, z)) h)
    have hfi : (A false).Finite := by simpa only [A, living_initial] using hf.finite_living u
    have hgi : (A true).Finite := by simpa only [A, living_initial] using hg.finite_living u
    rw [popSize, he, ncard_union_eq hdis (hfi.image _) (hgi.image _),
      ncard_image_of_injective _ (hi false), ncard_image_of_injective _ (hi true)]
    rfl
  · have he : {c | IsAlive 1 b d w t c} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
      obtain ⟨_, h, _⟩ := hu c hc
      exact hd h
    rw [popSize, he, ncard_empty]

/-- For nonnegative rates with positive growth, the one-founder limit is almost surely zero
on a death and the discounted sum of the two daughter limits on a division. -/
public theorem value_split (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ w ∂P, value 1 b d w = if (w o).2.1.val < b / (b + d) then
      exp (-(b - d) * lifetime b d w o) *
        (value 1 b d (subtree false w) + value 1 b d (subtree true w)) else 0 := by
  have h := initial_limit 1 hb hd hr
  filter_upwards [h, (subtree_law false).quasiMeasurePreserving.ae h,
    (subtree_law true).quasiMeasurePreserving.ae h] with w hw hl hu
  let x := lifetime b d w o
  have ht : Tendsto (fun t ↦ t - x) atTop atTop := tendsto_atTop_add_const_right _ (-x) tendsto_id
  apply tendsto_nhds_unique hw.2.2.1
  split_ifs with he
  · apply (((hl.2.2.1.add hu.2.2.1).comp ht).const_mul (exp (-(b - d) * x))).congr'
    filter_upwards [eventually_ge_atTop x] with t ht'
    rw [split_population ht' hl.1 hu.1, ite_eq_left he, Nat.cast_add]
    have ht'' : exp (-(b - d) * x) * exp (-(b - d) * (t - x)) = exp (-(b - d) * t) := by
      rw [← exp_add]; congr 1; ring
    simp only [Function.comp_apply, ← mul_add, ← mul_assoc, ht'']
    rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x] with t ht'
    rw [split_population ht' hl.1 hu.1, ite_eq_right he, Nat.cast_zero, mul_zero]

/-- For nonnegative rates with positive growth, almost surely the initial tree becomes
extinct if and only if the founder does not divide or both daughter trees become extinct. -/
public theorem extinct_split (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ w ∂P, extinct 1 b d w ↔ (Divides b d w o →
      extinct 1 b d (subtree false w) ∧ extinct 1 b d (subtree true w)) := by
  have h := initial_limit 1 hb hd hr
  filter_upwards [h, (subtree_law false).quasiMeasurePreserving.ae h,
    (subtree_law true).quasiMeasurePreserving.ae h] with w hw hl hu
  let x := lifetime b d w o
  have hx : 0 ≤ x := lifetime_nonneg (by linarith) w o
  rw [extinct_iff hw.1, extinct_iff hl.1, extinct_iff hu.1]
  constructor
  · rintro ⟨t, ht, hz⟩ hs
    have he := stays_zero hw.1 ht hz (le_max_left t x)
    unfold Divides at hs
    rw [split_population (le_max_right t x) hl.1 hu.1, ite_eq_left hs, Nat.add_eq_zero_iff] at he
    have hn := sub_nonneg.mpr (le_max_right t x)
    exact ⟨⟨_, hn, he.1⟩, _, hn, he.2⟩
  · intro hs
    by_cases hdv : (w o).2.1.val < b / (b + d)
    · obtain ⟨⟨t, ht, hz⟩, ⟨u, hu', hz'⟩⟩ := hs hdv
      have hn := ht.trans (le_max_left t u)
      refine ⟨max t u + x, add_nonneg hn hx, ?_⟩
      rw [split_population (le_add_of_nonneg_left hn) hl.1 hu.1, ite_eq_left hdv,
        show max t u + x - lifetime b d w o = max t u from add_sub_cancel_right _ _,
        stays_zero hl.1 ht hz (le_max_left t u), stays_zero hu.1 hu' hz' (le_max_right t u),
        add_zero]
    · refine ⟨x, hx, ?_⟩
      rw [split_population (le_refl x) hl.1 hu.1, ite_eq_right hdv]

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
