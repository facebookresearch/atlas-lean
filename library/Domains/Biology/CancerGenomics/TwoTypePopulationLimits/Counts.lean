/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.DiscountedForest

/-!
# Counting identities for the scheduled forest

Count the cells born by a horizon in two ways: as the scheduled founders and both daughters
of each division, and as the surviving cells and the two classes of terminated cells. Integrate
the living count by summing half-open life intervals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise

/-- The active roots that have entered by a given time. An infinite time is never counted. -/
@[expose] public def roots (s : ℕ → ℝ≥0∞) (t : ℝ) : Set ℕ :=
  {i | s i ≠ ⊤ ∧ (s i).toReal ≤ t}

/-- End of the potential cell's lifetime in the scheduled forest. -/
@[expose] public def finish (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) (c : Cell) : ℝ :=
  start s b d c w + lifetime b d w c

/-- Cells that have completed their lifetime by `t` with mark `k`. -/
@[expose] public def ended (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) (k : Bool) (t : ℝ) : Set Cell :=
  {c | eligible s b d t c w ∧ finish s b d w c ≤ t ∧ marked b d k (w c).2.1}

/-- Cells alive at `t`, including births at `t` but excluding lifetimes ending there. -/
@[expose] public def living (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) (t : ℝ) : Set Cell :=
  {c | eligible s b d t c w ∧ t < finish s b d w c}

/-- The number of live cells as a real number, or zero if infinitely many are alive. -/
@[expose] public def size (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) (t : ℝ) : ℝ :=
  (living s b d w t).ncard

/-- Interval integral of `size` from zero to `t`, zero by convention if not integrable. -/
@[expose] public def area (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, size s b d w u

/-- Local finiteness counts all births, including those of cells no longer alive. -/
@[expose] public def LocallyFinite (s : ℕ → ℝ≥0∞) (b d : ℝ) (w : Ω) : Prop :=
  ∀ t, {c | eligible s b d t c w}.Finite

variable {s : ℕ → ℝ≥0∞} {b d t : ℝ} {w : Ω}

/-- Roots of the forest are eligible exactly when their start is finite and at most `t`. -/
public theorem eligible_root (i : ℕ) : eligible s b d t (i, []) w ↔ i ∈ roots s t := by
  simp [eligible, Born, IsBorn, start, birthTime, roots]

/-- At positive total rate, each daughter is born by `t` exactly when the mother divides by `t`. -/
public theorem eligible_child (hg : 0 < b + d) (i : ℕ) (p : List Bool) (a : Bool) :
    eligible s b d t (i, a :: p) w ↔ (i, p) ∈ ended s b d w true t := by
  have ht : start s b d (i, p) w ≤ finish s b d w (i, p) :=
    le_add_of_nonneg_right (lifetime_nonneg hg w _)
  have he : start s b d (i, a :: p) w = finish s b d w (i, p) := by
    simp [start, birthTime, finish, add_assoc]
  simp only [ended, mem_ofPred_eq, eligible, he, Born, IsBorn, Divides, marked, ↓reduceIte]
  exact ⟨fun ⟨⟨h, h₁, h₂⟩, h₃⟩ ↦ ⟨⟨⟨h, h₁⟩, ht.trans h₃⟩, h₃, h₂⟩,
    fun ⟨⟨⟨h, h₁⟩, _⟩, h₃, h₂⟩ ↦ ⟨⟨h, h₁, h₂⟩, h₃⟩⟩

/-- Local finiteness gives finitely many roots up to any time. -/
public theorem LocallyFinite.finite_roots (hf : LocallyFinite s b d w) (t : ℝ) :
    (roots s t).Finite := by
  apply Set.Finite.of_injOn (f := fun i ↦ (i, [])) _ _ (hf t)
  · exact fun i hi ↦ (eligible_root i).mpr hi
  · exact fun _ _ _ _ h ↦ congrArg Prod.fst h

/-- Under local finiteness, only finitely many cells end by any time with a given mark. -/
public theorem LocallyFinite.finite_ended (hf : LocallyFinite s b d w) (k : Bool) (t : ℝ) :
    (ended s b d w k t).Finite :=
  (hf t).subset fun _ h ↦ h.1

/-- Under local finiteness, finitely many cells are alive at every time. -/
public theorem LocallyFinite.finite_living (hf : LocallyFinite s b d w) (t : ℝ) :
    (living s b d w t).Finite :=
  (hf t).subset fun _ h ↦ h.1

/-- The number of scheduled roots entered by `t` is nondecreasing under local finiteness. -/
public theorem LocallyFinite.mono_roots (hf : LocallyFinite s b d w) :
    Monotone fun t ↦ ((roots s t).ncard : ℝ) := by
  intro u v huv
  apply Nat.cast_le.mpr
  exact ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.trans huv⟩) (hf.finite_roots v)

/-- The cumulative count for either kind of endpoint is nondecreasing under local finiteness. -/
public theorem LocallyFinite.mono_ended (hf : LocallyFinite s b d w) (k : Bool) :
    Monotone fun t ↦ ((ended s b d w k t).ncard : ℝ) := by
  intro u v huv
  apply Nat.cast_le.mpr
  exact ncard_le_ncard (fun _ h ↦ ⟨⟨h.1.1, h.1.2.trans huv⟩, h.2.1.trans huv, h.2.2⟩)
    (hf.finite_ended k v)

private theorem count_births (hf : LocallyFinite s b d w) (hg : 0 < b + d) (t : ℝ) :
    {c | eligible s b d t c w}.ncard = (roots s t).ncard + 2 * (ended s b d w true t).ncard := by
  let f : ℕ → Cell := fun i ↦ (i, [])
  let g : Bool × Cell → Cell := fun z ↦ (z.2.1, z.1 :: z.2.2)
  let D := (univ : Set Bool) ×ˢ ended s b d w true t
  have he : {c | eligible s b d t c w} = f '' roots s t ∪ g '' D := by
    ext ⟨i, p⟩
    constructor
    · intro hc
      cases p with
      | nil => exact Or.inl ⟨i, (eligible_root i).mp hc, rfl⟩
      | cons a p => exact Or.inr ⟨(a, i, p), ⟨mem_univ _, (eligible_child hg i p a).mp hc⟩, rfl⟩
    · rintro (⟨j, hj, hj'⟩ | ⟨⟨a, j, r⟩, hj, hj'⟩)
      · rw [← hj']; exact (eligible_root _).mpr hj
      · rw [← hj']; exact (eligible_child hg j r a).mpr hj.2
  have hd : Disjoint (f '' roots s t) (g '' D) := by
    apply disjoint_left.mpr
    rintro _ ⟨i, _, rfl⟩ ⟨⟨a, j, r⟩, _, he'⟩
    simp [f, g] at he'
  have hi : Function.Injective g := by
    rintro ⟨a, i, p⟩ ⟨a', j, r⟩ h
    simp only [g, Prod.mk.injEq, List.cons.injEq] at h ⊢
    tauto
  rw [he, ncard_union_eq hd ((hf.finite_roots t).image f)
    ((finite_univ.prod (hf.finite_ended true t)).image g),
    ncard_image_of_injective _ (show Function.Injective f from fun _ _ h ↦ congrArg Prod.fst h),
    ncard_image_of_injective _ hi]
  simp [D, ncard_prod]

private theorem count_lives (hf : LocallyFinite s b d w) (t : ℝ) :
    {c | eligible s b d t c w}.ncard = (living s b d w t).ncard +
      ((ended s b d w true t).ncard + (ended s b d w false t).ncard) := by
  let E := ended s b d w
  have he : {c | eligible s b d t c w} = living s b d w t ∪ (E true t ∪ E false t) := by
    ext c
    simp only [living, E, ended, mem_union, mem_ofPred_eq, marked, Bool.false_eq_true, ↓reduceIte]
    grind
  have h₁ : Disjoint (living s b d w t) (E true t ∪ E false t) := by
    refine disjoint_left.mpr fun c hc he' ↦ hc.2.not_ge ?_
    exact he'.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
  have h₂ : Disjoint (E true t) (E false t) := disjoint_left.mpr fun _ h h' ↦ h'.2.2 h.2.2
  have ht := hf.finite_ended true t
  have hd := hf.finite_ended false t
  rw [he, ncard_union_eq h₁ (hf.finite_living t) (ht.union hd), ncard_union_eq h₂ ht hd]

/-- At positive total rate in a locally finite forest the population equals cumulative
immigration plus divisions minus deaths. -/
public theorem LocallyFinite.balance (hf : LocallyFinite s b d w) (hg : 0 < b + d) (t : ℝ) :
    size s b d w t = (roots s t).ncard + ((ended s b d w true t).ncard : ℝ) -
      (ended s b d w false t).ncard := by
  have h := (count_lives hf t).symm.trans (count_births hf hg t)
  unfold size
  rw [eq_sub_iff_add_eq]
  norm_cast
  omega

/-- At positive total rate the locally finite population is integrable on every interval. -/
public theorem LocallyFinite.integrable (hf : LocallyFinite s b d w) (hg : 0 < b + d) (a z : ℝ) :
    IntervalIntegrable (size s b d w) volume a z := by
  rw [funext (hf.balance hg)]
  exact (hf.mono_roots.intervalIntegrable.add (hf.mono_ended true).intervalIntegrable).sub
    (hf.mono_ended false).intervalIntegrable

private theorem count_by (h : {c | eligible s b d t c w}.Finite) (p : Cell → Prop)
    [DecidablePred p] :
    (∑ c ∈ h.toFinset, if p c then (1 : ℝ) else 0) =
      {c | eligible s b d t c w ∧ p c}.ncard := by
  rw [Finset.sum_boole, ← ncard_coe_finset]
  congr 2
  ext c
  simp

private theorem size_by (h : {c | eligible s b d t c w}.Finite) {u : ℝ} (hu : u ≤ t) :
    size s b d w u = ∑ c ∈ h.toFinset,
      (Ico (start s b d c w) (finish s b d w c)).indicator (1 : ℝ → ℝ) u := by
  classical
  let p := fun c ↦ u ∈ Ico (start s b d c w) (finish s b d w c)
  have he : living s b d w u = {c | eligible s b d t c w ∧ p c} := by
    ext c
    simp only [living, p, eligible, mem_ofPred_eq, mem_Ico]
    grind
  rw [size, he, ← count_by h p]
  apply Finset.sum_congr rfl
  intro c _
  simp [indicator, p]

private theorem integral_live {a x : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hx : 0 ≤ x) :
    (∫ u in (0 : ℝ)..t, (Ico a (a + x)).indicator (1 : ℝ → ℝ) u) = min x (t - a) := by
  rw [intervalIntegral.integral_of_le (ha.trans hat), ← integral_Ico_eq_integral_Ioc,
    integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
    Ico_inter_Ico, max_eq_left ha, Real.volume_real_Ico, ← min_sub_sub_right, add_sub_cancel_left,
    max_eq_left (le_min hx (sub_nonneg.mpr hat))]

private theorem area_by (hg : 0 < b + d) (ht : 0 ≤ t) (h : {c | eligible s b d t c w}.Finite) :
    area s b d w t = ∑ c ∈ h.toFinset, min (lifetime b d w c) (t - start s b d c w) := by
  let f := fun c ↦ (Ico (start s b d c w) (finish s b d w c)).indicator (1 : ℝ → ℝ)
  have hi (c : Cell) (_ : c ∈ h.toFinset) : IntervalIntegrable (f c) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrableOn_const (s := Ioc 0 t) (by simp)).indicator measurableSet_Ico
  trans ∫ u in (0 : ℝ)..t, ∑ c ∈ h.toFinset, f c u
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun _ hu ↦ size_by h hu.2
  · rw [intervalIntegral.integral_finsetSum hi]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' : eligible s b d t c w := h.mem_toFinset.mp hc
    exact integral_live (add_nonneg ENNReal.toReal_nonneg (birthTime_nonneg hg w c.1 c.2))
      hc'.2 (lifetime_nonneg hg w c)

/-- For a locally finite forest at positive total rate and a nonnegative horizon, the error
for either event is its count minus the event rate times accumulated population time. -/
public theorem LocallyFinite.error (hf : LocallyFinite s b d w) (hg : 0 < b + d) (k : Bool)
    (ht : 0 ≤ t) :
    err s b d k w t = (ended s b d w k t).ncard - rate b d k * area s b d w t := by
  classical
  let p := fun c ↦ finish s b d w c ≤ t ∧ marked b d k (w c).2.1
  have he : ended s b d w k t = {c | eligible s b d t c w ∧ p c} := rfl
  have hz (c : Cell) (hc : c ∉ (hf t).toFinset) : toll s b d k t c w = 0 := by
    have hn : ¬eligible s b d t c w := fun h ↦ hc ((hf t).mem_toFinset.mpr h)
    rw [toll, ite_eq_right hn]
  rw [err, tsum_eq_sum hz, he, ← count_by (hf t) p, area_by hg ht (hf t), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' : eligible s b d t c w := (hf t).mem_toFinset.mp hc
  have hp : lifetime b d w c ≤ t - start s b d c w ↔ finish s b d w c ≤ t := by
    rw [le_sub_iff_add_le, add_comm, finish]
  rw [toll, ite_eq_left hc']
  unfold lifetime at hp
  simp only [charge, hp, p, lifetime]

/-- For nonnegative time with local finiteness and positive total rate, removing the linear
growth term leaves the root count and the difference of the two count errors. -/
public theorem LocallyFinite.drift (hf : LocallyFinite s b d w) (hg : 0 < b + d) (ht : 0 ≤ t) :
    size s b d w t - (b - d) * area s b d w t =
      (roots s t).ncard + (err s b d true w t - err s b d false w t) := by
  rw [hf.balance hg, hf.error hg true ht, hf.error hg false ht]
  simp only [rate, Bool.false_eq_true, ↓reduceIte]
  ring

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
