/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GrowingPopulationSFS

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.GammaConvolution
import MathlibExt.Probability.Process.PoissonProcess

/-!
# Population site frequency spectrum of an exponentially growing population

For the linear birth–death process with neutral mutations of
`Domains.Biology.CancerGenomics.GrowingPopulationSFS`, started from one cell with division rate
`b` and death rate `d`, `0 ≤ d < b`, with mutations at rate `ν > 0`, and conditioned on
persistence of the cell tree: for `0 < x < 1`, the expected number of mutations carried at time
`t` by more than a fraction `x` of the cells tends to `ν / ((b - d) x)` as `t → ∞`
(`tendsto_lintegral_aboveCount`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS
open MathlibExt.Probability.LinearBirthDeath
open MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted

/-! ### The living cells of the tree of one founder -/

/-- The noise of the subtree of the daughter `x` of the founder. -/
private def subtree (x : Bool) (ω : Noise) : Noise := fun c ↦ ω (c.1, c.2 ++ [x])

/-- The daughter-choice lists of the cells alive at time `t`. -/
private def living (b d t : ℝ) (ω : Noise) : Set (List Bool) := {p | IsAlive 1 b d ω t (0, p)}

/-- The number of cells alive at time `t`. -/
private noncomputable def size (b d t : ℝ) (ω : Noise) : ℕ∞ := (living b d t ω).encard

/-- The number of cells alive at time `t` that descend from `q`. -/
private noncomputable def family (b d t : ℝ) (q : List Bool) (ω : Noise) : ℕ∞ :=
  {p | p ∈ living b d t ω ∧ q <:+ p}.encard

/-- The number of cells alive at time `t` that do not descend from `q`. -/
private noncomputable def others (b d t : ℝ) (q : List Bool) (ω : Noise) : ℕ∞ :=
  {p | p ∈ living b d t ω ∧ ¬ q <:+ p}.encard

/-- The lifetime of the founder. -/
private noncomputable abbrev life (b d : ℝ) (ω : Noise) : ℝ := lifetime b d ω (0, [])

private lemma isBorn_append {b d : ℝ} (ω : Noise) (x : Bool) (p : List Bool) :
    IsBorn 1 b d ω 0 (p ++ [x]) ↔ Divides b d ω (0, []) ∧ IsBorn 1 b d (subtree x ω) 0 p := by
  induction p with
  | nil => simp [IsBorn]
  | cons y p ih =>
    simp only [List.cons_append, IsBorn, ih, and_assoc]
    rfl

private lemma birthTime_append {b d : ℝ} (ω : Noise) (x : Bool) (p : List Bool) :
    birthTime b d ω 0 (p ++ [x]) = life b d ω + birthTime b d (subtree x ω) 0 p := by
  induction p with
  | nil => simp [birthTime]
  | cons y p ih =>
    simp only [List.cons_append, birthTime, ih, add_assoc]
    rfl

private lemma nil_mem_living {b d t : ℝ} {ω : Noise} :
    [] ∈ living b d t ω ↔ 0 ≤ t ∧ t < life b d ω := by
  simp [living, IsAlive, BornBy, IsBorn, birthTime]

private lemma append_mem_living {b d t : ℝ} {ω : Noise} {x : Bool} {p : List Bool} :
    p ++ [x] ∈ living b d t ω ↔
      Divides b d ω (0, []) ∧ p ∈ living b d (t - life b d ω) (subtree x ω) := by
  have h : lifetime b d ω (0, p ++ [x]) = lifetime b d (subtree x ω) (0, p) := rfl
  simp only [living, mem_ofPred_eq, IsAlive, BornBy, isBorn_append, birthTime_append, h,
    and_assoc, le_sub_iff_add_le', sub_lt_iff_lt_add', add_assoc]

private lemma living_of_neg {b d t : ℝ} (hbd : 0 < b + d) (ht : t < 0) (ω : Noise) :
    living b d t ω = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p hp ↦
    ht.not_ge ((birthTime_nonneg hbd ω 0 p).trans hp.1.2)

/-- A set of lists of booleans splits according to the last entry. -/
private lemma encard_eq_add (x : Bool) (S : Set (List Bool)) [Decidable ([] ∈ S)] :
    S.encard = (if [] ∈ S then 1 else 0) +
      ({p | p ++ [x] ∈ S}.encard + {p | p ++ [!x] ∈ S}.encard) := by
  have himg (y : Bool) : {p | p ++ [y] ∈ S}.encard = {p | p ∈ S ∧ p.getLast? = some y}.encard := by
    rw [← (List.append_left_injective [y]).encard_image]
    congr 1
    ext p
    simp only [mem_image, mem_ofPred_eq, List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q, rfl⟩
    · rintro ⟨hp, q, rfl⟩
      exact ⟨q, hp, rfl⟩
  have hnil : ({p | p ∈ S ∧ p = []} : Set (List Bool)).encard = if [] ∈ S then 1 else 0 := by
    split_ifs with h
    · rw [show {p | p ∈ S ∧ p = []} = {([] : List Bool)} by ext p; aesop, encard_singleton]
    · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro p ⟨hp, rfl⟩
      exact h hp
  rw [himg, himg, ← hnil, ← encard_union_eq, ← encard_union_eq]
  · congr 1
    ext p
    simp only [mem_union, mem_ofPred_eq, ← and_or_left, iff_self_and]
    intro _
    rcases List.eq_nil_or_concat p with rfl | ⟨q, y, rfl⟩
    · exact Or.inl rfl
    · cases x <;> cases y <;> simp
  · refine disjoint_left.2 ?_
    rintro p ⟨-, rfl⟩ (h | h) <;> simp at h
  · refine disjoint_left.2 fun p h h' ↦ ?_
    simpa using h.2.symm.trans h'.2

open scoped Classical in
/-- The population is the founder during its life, and that of the two subtrees after it divides. -/
private lemma size_eq {b d t : ℝ} (x : Bool) (ω : Noise) :
    size b d t ω = (if 0 ≤ t ∧ t < life b d ω then 1 else 0) +
      if Divides b d ω (0, []) then size b d (t - life b d ω) (subtree x ω) +
        size b d (t - life b d ω) (subtree (!x) ω) else 0 := by
  rw [size, encard_eq_add x]
  simp only [nil_mem_living, append_mem_living]
  congr 1
  split_ifs with h <;> simp [h, size]

private lemma concat_suffix_concat {q p : List Bool} {x y : Bool} :
    q ++ [x] <:+ p ++ [y] ↔ x = y ∧ q <:+ p := by
  rw [List.suffix_concat_iff]
  aesop

open scoped Classical in
private lemma family_append {b d t : ℝ} (x : Bool) (q : List Bool) (ω : Noise) :
    family b d t (q ++ [x]) ω =
      if Divides b d ω (0, []) then family b d (t - life b d ω) q (subtree x ω) else 0 := by
  rw [family, encard_eq_add x]
  simp only [mem_ofPred_eq, append_mem_living, concat_suffix_concat]
  split_ifs with h <;> simp_all [family]

open scoped Classical in
private lemma others_append {b d t : ℝ} (x : Bool) (q : List Bool) (ω : Noise) :
    others b d t (q ++ [x]) ω = (if 0 ≤ t ∧ t < life b d ω then 1 else 0) +
      if Divides b d ω (0, []) then others b d (t - life b d ω) q (subtree x ω) +
        size b d (t - life b d ω) (subtree (!x) ω) else 0 := by
  rw [others, encard_eq_add x]
  simp only [mem_ofPred_eq, nil_mem_living, append_mem_living, concat_suffix_concat]
  congr 1
  · simp
  · split_ifs with h <;> simp [h, others, size]

private lemma family_nil {b d t : ℝ} (ω : Noise) : family b d t [] ω = size b d t ω := by
  simp [family, size]

private lemma others_nil {b d t : ℝ} (ω : Noise) : others b d t [] ω = 0 := by
  simp [others]

private lemma family_add_others {b d t : ℝ} (q : List Bool) (ω : Noise) :
    family b d t q ω + others b d t q ω = size b d t ω := by
  rw [family, others, size, ← encard_union_eq]
  · congr 1
    ext p
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · exact disjoint_left.2 fun p h h' ↦ h'.2 h.2

private lemma finish_le_finish {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) {q p : List Bool}
    (h : q <:+ p) : birthTime b d ω 0 q + lifetime b d ω (0, q) ≤
      birthTime b d ω 0 p + lifetime b d ω (0, p) := by
  induction p with
  | nil => rw [List.suffix_nil.1 h]
  | cons y p ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · rfl
    · exact (ih h).trans (le_add_of_nonneg_right (lifetime_nonneg hbd ω _))

/-- A cell whose life ends after time `s` has exactly one ancestor alive at time `s`. -/
private lemma existsUnique_ancestor {b d s : ℝ} (hbd : 0 < b + d) (hs : 0 ≤ s) (ω : Noise)
    (p : List Bool) (hp : IsBorn 1 b d ω 0 p)
    (h : s < birthTime b d ω 0 p + lifetime b d ω (0, p)) :
    ∃! q, q <:+ p ∧ q ∈ living b d s ω := by
  induction p with
  | nil => exact ⟨[], ⟨List.suffix_rfl, ⟨hp, hs⟩, h⟩, fun q hq ↦ List.suffix_nil.1 hq.1⟩
  | cons y p ih =>
    by_cases hb : birthTime b d ω 0 (y :: p) ≤ s
    · refine ⟨y :: p, ⟨List.suffix_rfl, ⟨hp, hb⟩, h⟩, fun q hq ↦ ?_⟩
      refine (List.suffix_cons_iff.1 hq.1).resolve_right fun hqp ↦ ?_
      exact absurd (hq.2.2.trans_le (finish_le_finish hbd ω hqp)) hb.not_gt
    · obtain ⟨q, hq, huniq⟩ := ih hp.1 (not_le.1 hb)
      refine ⟨q, ⟨hq.1.trans (List.suffix_cons y p), hq.2⟩, fun r hr ↦ huniq r ⟨?_, hr.2⟩⟩
      exact (List.suffix_cons_iff.1 hr.1).resolve_left fun e ↦ hb (e ▸ hr.2.1.2)

private lemma encard_eq_tsum (S : Set (List Bool)) :
    (S.encard : ℝ≥0∞) = ∑' p, S.indicator 1 p := by
  rw [← ENNReal.tsum_set_one, tsum_subtype S fun _ ↦ (1 : ℝ≥0∞)]
  rfl

/-- The cells alive at time `t` split into the families of the cells alive at an earlier time. -/
private lemma tsum_family {b d s t : ℝ} (hbd : 0 < b + d) (hs : 0 ≤ s) (hst : s ≤ t) (ω : Noise) :
    ∑' q, (living b d s ω).indicator (fun q ↦ (family b d t q ω : ℝ≥0∞)) q = size b d t ω := by
  classical
  have h1 (q : List Bool) : (living b d s ω).indicator (fun q ↦ (family b d t q ω : ℝ≥0∞)) q =
      ∑' p, if p ∈ living b d t ω then (if q <:+ p ∧ q ∈ living b d s ω then 1 else 0) else 0 := by
    by_cases hq : q ∈ living b d s ω
    · rw [indicator_of_mem hq, family, encard_eq_tsum]
      refine tsum_congr fun p ↦ ?_
      simp only [indicator_apply, mem_ofPred_eq, hq, and_true, Pi.one_apply]
      split_ifs <;> simp_all
    · simp [hq]
  simp_rw [h1]
  rw [tsum_comm, size, encard_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p ∈ living b d t ω
  · obtain ⟨q, hq, huniq⟩ := existsUnique_ancestor hbd hs ω p hp.1.1 (hst.trans_lt hp.2)
    simp only [hp, ite_true, indicator_of_mem, Pi.one_apply]
    rw [tsum_eq_single q fun r hr ↦ ite_eq_right fun h ↦ hr (huniq r h), ite_eq_left hq]
  · simp [hp]

/-! ### Measurability -/

private lemma measurable_lifetime (b d : ℝ) (c : Cell) :
    Measurable fun ω : Noise ↦ lifetime b d ω c :=
  (measurable_negLog (b + d)).comp (by fun_prop)

private lemma measurable_birthTime (b d : ℝ) (p : List Bool) :
    Measurable fun ω : Noise ↦ birthTime b d ω 0 p := by
  induction p with
  | nil => exact measurable_const
  | cons y p ih => exact ih.add (measurable_lifetime b d (0, p))

private lemma measurableSet_divides (b d : ℝ) (c : Cell) :
    MeasurableSet {ω : Noise | Divides b d ω c} := by
  unfold Divides
  exact measurableSet_lt (by fun_prop) measurable_const

private lemma measurableSet_isBorn (b d : ℝ) (p : List Bool) :
    MeasurableSet {ω : Noise | IsBorn 1 b d ω 0 p} := by
  induction p with
  | nil => exact .const _
  | cons y p ih => exact ih.inter (measurableSet_divides b d (0, p))

section Joint

variable {X : Type*} [MeasurableSpace X] {f : X → ℝ} {g : X → Noise} {b d : ℝ}

private lemma measurableSet_mem_living (hf : Measurable f) (hg : Measurable g) (p : List Bool) :
    MeasurableSet {x | p ∈ living b d (f x) (g x)} :=
  (((measurableSet_isBorn b d p).preimage hg).inter
    (measurableSet_le ((measurable_birthTime b d p).comp hg) hf)).inter
    (measurableSet_lt hf (((measurable_birthTime b d p).comp hg).add
      ((measurable_lifetime b d (0, p)).comp hg)))

private lemma measurable_encard_living (hf : Measurable f) (hg : Measurable g)
    (A : Set (List Bool)) : Measurable fun x ↦ (living b d (f x) (g x) ∩ A).encard :=
  measurable_encard.comp <| measurable_set_iff.2 fun p ↦
    measurableSet_setOfPred.1 ((measurableSet_mem_living hf hg p).inter (.const (p ∈ A)))

@[fun_prop]
private lemma measurable_size (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ size b d (f x) (g x) := by
  simpa [size] using measurable_encard_living (b := b) (d := d) hf hg univ

@[fun_prop]
private lemma measurable_family (hf : Measurable f) (hg : Measurable g) (q : List Bool) :
    Measurable fun x ↦ family b d (f x) q (g x) :=
  measurable_encard_living hf hg {p | q <:+ p}

@[fun_prop]
private lemma measurable_others (hf : Measurable f) (hg : Measurable g) (q : List Bool) :
    Measurable fun x ↦ others b d (f x) q (g x) :=
  measurable_encard_living hf hg {p | ¬ q <:+ p}

end Joint

/-! ### The first event -/

/-- Disjoint groups of coordinates of an i.i.d. family are independent i.i.d. families. -/
private lemma measurePreserving_select {ι α β E : Type*} [MeasurableSpace E] (m : Measure E)
    [IsProbabilityMeasure m] {f : α → ι} {g : β → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : Disjoint (range f) (range g)) :
    MeasurePreserving (fun w : ι → E ↦ (fun a ↦ w (f a), fun b ↦ w (g b)))
      (Measure.infinitePi fun _ ↦ m)
      ((Measure.infinitePi fun _ ↦ m).prod (Measure.infinitePi fun _ ↦ m)) := by
  have h0 := (iIndepFun_infinitePi (P := fun _ : ι ↦ m) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id).indepFun_set _ _ hfg fun i ↦ measurable_pi_apply i
  have h := h0.comp (φ := fun u a ↦ u ⟨f a, a, rfl⟩) (ψ := fun u b ↦ u ⟨g b, b, rfl⟩)
    (by fun_prop) (by fun_prop)
  have hf' : Measurable fun (w : ι → E) a ↦ w (f a) := by fun_prop
  have hg' : Measurable fun (w : ι → E) b ↦ w (g b) := by fun_prop
  exact ⟨hf'.prodMk hg', (h.map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable).trans <|
    congrArg₂ Measure.prod (Measure.map_infinitePi_infinitePi_of_inj hf)
      (Measure.map_infinitePi_infinitePi_of_inj hg)⟩

/-- The founder's noise and the noises of its two subtrees are independent, and the latter two
are distributed as the noise of the whole tree. -/
private lemma measurePreserving_firstEvent (x : Bool) :
    MeasurePreserving (fun ω : Noise ↦ (ω (0, []), subtree x ω, subtree (!x) ω)) (noiseLaw 0)
      ((cellLaw 0).prod ((noiseLaw 0).prod (noiseLaw 0))) := by
  have h1 := measurePreserving_select (cellLaw 0) (f := fun _ : Unit ↦ ((0, []) : Cell))
    (g := fun c : Cell × Bool ↦ ((c.1.1, c.1.2 ++ [c.2]) : Cell))
    (fun _ _ _ ↦ rfl) (fun c c' h ↦ by aesop) (by simp)
  have h2 := measurePreserving_select (cellLaw 0) (f := fun c : Cell ↦ (c, x))
    (g := fun c : Cell ↦ (c, !x)) (fun c c' h ↦ (Prod.mk.inj h).1)
    (fun c c' h ↦ (Prod.mk.inj h).1) (by simp [disjoint_left])
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit ↦ cellLaw 0) ()).prod h2).comp h1

private lemma measurable_lintegral_pair {A : ℝ → Noise → Noise → ℝ≥0∞}
    (hA : Measurable fun z : ℝ × Noise × Noise ↦ A z.1 z.2.1 z.2.2) :
    Measurable fun l ↦ ∫⁻ ω₁, ∫⁻ ω₂, A l ω₁ ω₂ ∂noiseLaw 0 ∂noiseLaw 0 := by
  have h1 : Measurable fun z : (ℝ × Noise) × Noise ↦ A z.1.1 z.1.2 z.2 :=
    hA.comp (f := fun z : (ℝ × Noise) × Noise ↦ (z.1.1, z.1.2, z.2)) (by fun_prop)
  exact Measurable.lintegral_prod_right'
    (f := fun z : ℝ × Noise ↦ ∫⁻ ω₂, A z.1 z.2 ω₂ ∂noiseLaw 0) h1.lintegral_prod_right'

open scoped Classical in
/-- **First-event decomposition.** The founder lives an exponential time of rate `b + d`, then
divides with probability `b / (b + d)` into two independent copies of the tree. -/
private lemma lintegral_firstEvent {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (x : Bool) {A : ℝ → Noise → Noise → ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (hA : Measurable fun z : ℝ × Noise × Noise ↦ A z.1 z.2.1 z.2.2) (hB : Measurable B) :
    ∫⁻ ω, (if Divides b d ω (0, []) then A (life b d ω) (subtree x ω) (subtree (!x) ω)
        else B (life b d ω)) ∂noiseLaw 0 =
      ∫⁻ l, (ENNReal.ofReal (b / (b + d)) * ∫⁻ ω₁, ∫⁻ ω₂, A l ω₁ ω₂ ∂noiseLaw 0 ∂noiseLaw 0 +
        ENNReal.ofReal (d / (b + d)) * B l) ∂expMeasure (b + d) := by
  set q := b / (b + d) with hq
  have hq0 : 0 ≤ q := div_nonneg hb hbd.le
  have hq1 : q ≤ 1 := (div_le_one hbd).2 (by linarith)
  let ℓ : I → ℝ := fun u ↦ -Real.log (u : ℝ) / (b + d)
  have hℓ : Measurable ℓ := measurable_negLog (b + d)
  let S : Set (I × ℕ) := {w | (w.1 : ℝ) < q}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hvS : ((volume : Measure I).prod (poissonMeasure 0)) S = ENNReal.ofReal q := by
    rw [show S = Iio (⟨q, hq0, hq1⟩ : I) ×ˢ univ by ext w; simp [S, ← Subtype.coe_lt_coe],
      Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iio]
  have hvSc : ((volume : Measure I).prod (poissonMeasure 0)) Sᶜ = ENNReal.ofReal (d / (b + d)) := by
    rw [prob_compl_eq_one_sub hS, hvS, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0]
    congr 1
    rw [hq]
    field_simp
    ring
  let F : CellNoise × Noise × Noise → ℝ≥0∞ := fun z ↦
    if z.1.2 ∈ S then A (ℓ z.1.1) z.2.1 z.2.2 else B (ℓ z.1.1)
  have hF : Measurable F := Measurable.ite ((measurable_snd.comp measurable_fst) hS)
    (hA.comp (f := fun z : CellNoise × Noise × Noise ↦ (ℓ z.1.1, z.2)) (by fun_prop)) (by fun_prop)
  let a : ℝ → ℝ≥0∞ := fun l ↦ ∫⁻ ω₁, ∫⁻ ω₂, A l ω₁ ω₂ ∂noiseLaw 0 ∂noiseLaw 0
  have ha : Measurable a := measurable_lintegral_pair hA
  calc _ = ∫⁻ ω, F (ω (0, []), subtree x ω, subtree (!x) ω) ∂noiseLaw 0 := rfl
    _ = ∫⁻ z, F z ∂((cellLaw 0).prod ((noiseLaw 0).prod (noiseLaw 0))) :=
      (measurePreserving_firstEvent x).lintegral_comp hF
    _ = ∫⁻ n : CellNoise, (if n.2 ∈ S then a (ℓ n.1) else B (ℓ n.1)) ∂cellLaw 0 := by
      rw [lintegral_prod _ hF.aemeasurable]
      refine lintegral_congr fun n ↦ ?_
      by_cases hn : n.2 ∈ S
      · simp only [F, hn, ite_true, a]
        exact lintegral_prod _ (hA.comp (measurable_prodMk_left (x := ℓ n.1))).aemeasurable
      · simp [F, hn]
    _ = ∫⁻ u : I, (ENNReal.ofReal q * a (ℓ u) + ENNReal.ofReal (d / (b + d)) * B (ℓ u)) := by
      rw [cellLaw, lintegral_prod _ (Measurable.ite (measurable_snd hS) (by fun_prop)
        (by fun_prop)).aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      rw [← lintegral_add_compl _ hS, setLIntegral_congr_fun (g := fun _ ↦ a (ℓ u)) hS
        fun w hw ↦ ite_eq_left hw, setLIntegral_congr_fun (g := fun _ ↦ B (ℓ u)) hS.compl
        fun w hw ↦ ite_eq_right hw, setLIntegral_const, setLIntegral_const, hvS, hvSc, mul_comm,
        mul_comm (B _)]
    _ = _ := (hasLaw_negLog hbd).lintegral_comp (f := fun l ↦ ENNReal.ofReal q * a l +
        ENNReal.ofReal (d / (b + d)) * B l) (by fun_prop)

/-! ### The law of the population size -/

/-- The power `z ^ n` for an extended natural number `n`, with value `0` at `n = ⊤`. -/
private noncomputable def epow (z : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ := if n = ⊤ then 0 else z ^ n.toNat

private lemma epow_coe (z : ℝ≥0∞) (n : ℕ) : epow z n = z ^ n := by simp [epow]

private lemma epow_top (z : ℝ≥0∞) : epow z ⊤ = 0 := by simp [epow]

private lemma epow_add (z : ℝ≥0∞) (m n : ℕ∞) : epow z (m + n) = epow z m * epow z n := by
  induction m using ENat.recTopCoe with
  | top => simp [epow]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [epow]
    | coe n => rw [← Nat.cast_add, epow_coe, epow_coe, epow_coe, pow_add]

private lemma epow_le_one {z : ℝ≥0∞} (hz : z ≤ 1) (n : ℕ∞) : epow z n ≤ 1 := by
  unfold epow
  split_ifs
  · exact zero_le
  · exact pow_le_one₀ zero_le hz

/-- The generating function of the population size at time `t`. -/
private noncomputable def pgf (b d : ℝ) (z : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, epow z (size b d t ω) ∂noiseLaw 0

private lemma pgf_le_one {b d t : ℝ} {z : ℝ≥0∞} (hz : z ≤ 1) : pgf b d z t ≤ 1 :=
  (lintegral_mono fun _ ↦ epow_le_one hz _).trans (by simp)

private lemma measurable_pgf (b d : ℝ) (z : ℝ≥0∞) : Measurable (pgf b d z) :=
  Measurable.lintegral_prod_right' (f := fun x : ℝ × Noise ↦ epow z (size b d x.1 x.2))
    ((Measurable.of_discrete (f := epow z)).comp (by fun_prop))

private lemma pgf_firstEvent {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (ht : 0 ≤ t) (z : ℝ≥0∞) :
    pgf b d z t = ∫⁻ l, (if t < l then z else ENNReal.ofReal (b / (b + d)) *
      pgf b d z (t - l) ^ 2 + ENNReal.ofReal (d / (b + d))) ∂expMeasure (b + d) := by
  classical
  let A : ℝ → Noise → Noise → ℝ≥0∞ := fun l ω₁ ω₂ ↦
    if t < l then z else epow z (size b d (t - l) ω₁) * epow z (size b d (t - l) ω₂)
  let B : ℝ → ℝ≥0∞ := fun l ↦ if t < l then z else 1
  have hpow : Measurable (epow z) := .of_discrete
  have hA : Measurable fun x : ℝ × Noise × Noise ↦ A x.1 x.2.1 x.2.2 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      (by fun_prop)
  have hB : Measurable B :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have key (ω : Noise) : epow z (size b d t ω) = if Divides b d ω (0, []) then
      A (life b d ω) (subtree false ω) (subtree (!false) ω) else B (life b d ω) := by
    rw [size_eq false]
    by_cases h : t < life b d ω
    · have h0 (ω' : Noise) : size b d (t - life b d ω) ω' = 0 := by
        rw [size, living_of_neg hbd (sub_neg.2 h), encard_empty]
      simp [A, B, h, ht, h0, epow]
    · simp only [h, and_false, ite_false, zero_add, A, B]
      split_ifs
      · exact epow_add ..
      · simp [epow]
  have hq : ENNReal.ofReal (b / (b + d)) + ENNReal.ofReal (d / (b + d)) = 1 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self hbd.ne',
      ENNReal.ofReal_one]
  have := isProbabilityMeasure_expMeasure hbd
  rw [pgf, lintegral_congr key, lintegral_firstEvent hb hd hbd false hA hB]
  refine lintegral_congr fun l ↦ ?_
  by_cases h : t < l
  · simp only [A, B, h, ite_true, lintegral_const, measure_univ, mul_one]
    rw [← add_mul, hq, one_mul]
  · simp only [A, B, h, ite_false, mul_one]
    have hm : Measurable fun ω ↦ epow z (size b d (t - l) ω) := by fun_prop
    simp_rw [lintegral_const_mul _ hm]
    rw [lintegral_mul_const _ hm, sq]
    rfl

/-- Conditioning on whether an exponential time of rate `r` exceeds `t`. -/
private lemma integral_expMeasure_ite {r t c C : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : Measurable F) (hC : ∀ v, |F v| ≤ C) :
    ∫ l, (if t < l then c else F (t - l)) ∂expMeasure r =
      Real.exp (-(r * t)) * (c + ∫ v in (0 : ℝ)..t, r * Real.exp (r * v) * F v) := by
  have := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun l ↦ if t < l then c else F (t - l)) (expMeasure r) := by
    refine .of_bound (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const (by fun_prop)).aestronglyMeasurable (max |c| C) (ae_of_all _ fun l ↦ ?_)
    split_ifs
    · exact le_max_left _ _
    · exact (hC _).trans (le_max_right _ _)
  have hint' := (integrable_expMeasure_iff hr).1 hint
  rw [integral_expMeasure_eq_setIntegral hr, ← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint'.mono_set Ioc_subset_Ioi_self) (hint'.mono_set (Ioi_subset_Ioi ht))]
  have h1 : ∫ l in Ioc 0 t, r * Real.exp (-(r * l)) * (if t < l then c else F (t - l)) =
      Real.exp (-(r * t)) * ∫ v in (0 : ℝ)..t, r * Real.exp (r * v) * F v := by
    rw [setIntegral_congr_fun (g := fun l ↦ Real.exp (-(r * t)) *
      (r * Real.exp (r * (t - l)) * F (t - l))) measurableSet_Ioc fun l hl ↦ ?_,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v ↦ r * Real.exp (r * v) * F v) t, sub_self,
      sub_zero]
    have : Real.exp (-(r * l)) = Real.exp (-(r * t)) * Real.exp (r * (t - l)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [not_lt.2 hl.2, ite_false, this]
    ring
  have h2 : ∫ l in Ioi t, r * Real.exp (-(r * l)) * (if t < l then c else F (t - l)) =
      Real.exp (-(r * t)) * c := by
    rw [setIntegral_congr_fun (g := fun l ↦ r * c * Real.exp (-r * l)) measurableSet_Ioi
      fun l hl ↦ ?_, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
    · field_simp
    · simp only [mem_Ioi.1 hl, ite_true, neg_mul]
      ring
  rw [h1, h2]
  ring

/-- **Generating function of the population size.** -/
private lemma pgf_eq {b d t z : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    (pgf b d (ENNReal.ofReal z) t).toReal =
      1 - (b - d) * Real.exp ((b - d) * t) * (1 - z) /
        (b * (1 - z) * Real.exp ((b - d) * t) + b * z - d) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hbd : 0 < b + d := by linarith
  have hl : 0 < b - d := sub_pos.2 hdb
  have hz1' : ENNReal.ofReal z ≤ 1 := ENNReal.ofReal_le_one.2 hz1.le
  let w : ℝ → ℝ := fun s ↦ (pgf b d (ENNReal.ofReal z) s).toReal
  let F : ℝ → ℝ := fun s ↦ b / (b + d) * w s ^ 2 + d / (b + d)
  let k : ℝ → ℝ := fun v ↦ (b + d) * Real.exp ((b + d) * v) * F v
  let K : ℝ → ℝ := fun s ↦ ∫ v in (0 : ℝ)..s, k v
  let W : ℝ → ℝ := fun s ↦ Real.exp (-((b + d) * s)) * (z + K s)
  have hwm : Measurable w := (measurable_pgf b d _).ennreal_toReal
  have hw0 (s : ℝ) : 0 ≤ w s := ENNReal.toReal_nonneg
  have hw1 (s : ℝ) : w s ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pgf_le_one hz1')
  have hF0 (s : ℝ) : 0 ≤ F s := by positivity
  have hF1 (s : ℝ) : F s ≤ 1 := by
    have h1 : w s ^ 2 ≤ 1 := pow_le_one₀ (hw0 s) (hw1 s)
    have h2 : b / (b + d) * w s ^ 2 ≤ b / (b + d) := mul_le_of_le_one_right (by positivity) h1
    have h3 : b / (b + d) + d / (b + d) = 1 := by rw [← add_div, div_self hbd.ne']
    simp only [F]
    linarith
  have hFm : Measurable F := by fun_prop
  have hrec (s : ℝ) (hs : 0 ≤ s) : w s = W s := by
    have hm : Measurable fun l ↦ if s < l then ENNReal.ofReal z else ENNReal.ofReal (b / (b + d)) *
        pgf b d (ENNReal.ofReal z) (s - l) ^ 2 + ENNReal.ofReal (d / (b + d)) := by
      have := measurable_pgf b d (ENNReal.ofReal z)
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (by fun_prop)
    have hfin (v : ℝ) : pgf b d (ENNReal.ofReal z) v ≠ ⊤ :=
      ((pgf_le_one hz1').trans_lt ENNReal.one_lt_top).ne
    have hfin' (l : ℝ) :
        ENNReal.ofReal (b / (b + d)) * pgf b d (ENNReal.ofReal z) (s - l) ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hfin _))
    simp only [w, W, K, k]
    rw [pgf_firstEvent hb.le hd hbd hs, ← integral_toReal hm.aemeasurable (ae_of_all _ fun l ↦ ?_),
      ← integral_expMeasure_ite hbd hs hFm fun v ↦ (abs_of_nonneg (hF0 v)).trans_le (hF1 v)]
    · refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
      by_cases h : s < l
      · simp [h, hz0]
      · simp only [h, ite_false, F, w]
        rw [ENNReal.toReal_add (hfin' l) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
    · split_ifs
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.add_lt_top.2 ⟨(hfin' l).lt_top, ENNReal.ofReal_lt_top⟩
  have hk (x y : ℝ) : IntervalIntegrable k volume x y := by
    refine IntervalIntegrable.continuousOn_mul ?_ (by fun_prop)
    exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hFm.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa [abs_of_nonneg (hF0 v)] using hF1 v)
  have hWc : Continuous W := by
    have := intervalIntegral.continuous_primitive hk 0
    fun_prop
  have hWd (s : ℝ) (hs : 0 < s) :
      HasDerivAt W (-(b + d) * W s + (b * W s ^ 2 + d)) s := by
    have hwW : w =ᶠ[𝓝 s] W := by
      filter_upwards [lt_mem_nhds hs] with u hu using hrec u hu.le
    have hwc : ContinuousAt w s := hWc.continuousAt.congr hwW.symm
    have hkc : ContinuousAt k s := by fun_prop
    have hK : HasDerivAt K (k s) s := intervalIntegral.integral_hasDerivAt_right (hk 0 s)
      (by fun_prop : Measurable k).stronglyMeasurable.stronglyMeasurableAtFilter hkc
    have he : HasDerivAt (fun u ↦ Real.exp (-((b + d) * u)))
        (Real.exp (-((b + d) * s)) * -(b + d)) s := by
      simpa using (((hasDerivAt_id s).const_mul (b + d)).neg).exp
    convert he.mul (hK.const_add z) using 1
    have h1 : Real.exp (-((b + d) * s)) * Real.exp ((b + d) * s) = 1 := by
      rw [← Real.exp_add]
      simp
    have h2 : (b + d) * F s = b * W s ^ 2 + d := by
      simp only [F, hrec s hs.le]
      field_simp
    simp only [k, ← h2, W]
    linear_combination (b + d) * F s * (-h1)
  have hP (s : ℝ) (hs : 0 ≤ s) : W s < 1 := by
    have h1 : ∫ v in (0 : ℝ)..s, (b + d) * Real.exp ((b + d) * v) =
        Real.exp ((b + d) * s) - 1 := by
      have h (v : ℝ) : HasDerivAt (fun u ↦ Real.exp ((b + d) * u))
          ((b + d) * Real.exp ((b + d) * v)) v := by
        simpa [mul_comm] using ((hasDerivAt_id v).const_mul (b + d)).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ h v)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    have h2 : K s ≤ Real.exp ((b + d) * s) - 1 := by
      rw [← h1]
      exact intervalIntegral.integral_mono_on hs (hk 0 s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun v _ ↦ mul_le_of_le_one_right (by positivity) (hF1 v)
    have h3 : Real.exp (-((b + d) * s)) * Real.exp ((b + d) * s) = 1 := by
      rw [← Real.exp_add]
      simp
    calc W s ≤ Real.exp (-((b + d) * s)) * (z + (Real.exp ((b + d) * s) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 - Real.exp (-((b + d) * s)) * (1 - z) := by linear_combination h3
      _ < 1 := by
          have := mul_pos (Real.exp_pos (-((b + d) * s))) (sub_pos.2 hz1)
          linarith
  -- `exp ((b - d) s) / (1 - W s) - b / (b - d) * exp ((b - d) s)` does not depend on `s`.
  let Q : ℝ → ℝ := fun s ↦ Real.exp ((b - d) * s) / (1 - W s) - b / (b - d) * Real.exp ((b - d) * s)
  have hQ : Q t = Q 0 := by
    rcases ht.eq_or_lt with rfl | ht
    · rfl
    have he (s : ℝ) : HasDerivAt (fun u ↦ Real.exp ((b - d) * u))
        (Real.exp ((b - d) * s) * (b - d)) s := by
      simpa using ((hasDerivAt_id s).const_mul (b - d)).exp
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) ht
      (by
        refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_)
          (by fun_prop)
        exact (sub_pos.2 (hP s hs.1)).ne')
      (fun s hs ↦ by
        have h1 : 1 - W s ≠ 0 := (sub_pos.2 (hP s hs.1.le)).ne'
        convert ((he s).div ((hWd s hs.1).const_sub 1) h1).sub ((he s).const_mul (b / (b - d)))
          using 1
        field_simp
        ring)
    rw [eq_comm, div_eq_zero_iff] at hc
    linarith [hc.resolve_right (sub_pos.2 ht).ne']
  have hW0 : W 0 = z := by simp [W, K]
  have hz : 0 < 1 - z := sub_pos.2 hz1
  have h1 : 0 < 1 - W t := sub_pos.2 (hP t ht)
  have hE : 1 ≤ Real.exp ((b - d) * t) := Real.one_le_exp (mul_nonneg hl.le ht)
  have hden : 0 < b * (1 - z) * Real.exp ((b - d) * t) + b * z - d := by
    nlinarith [mul_le_mul_of_nonneg_left hE (mul_pos hb hz).le]
  change w t = _
  rw [hrec t ht]
  simp only [Q, hW0, mul_zero, Real.exp_zero, mul_one] at hQ
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hden.ne']
  field_simp at hQ
  linear_combination hQ

private lemma lintegral_comp_size {b d t : ℝ} {g : ℕ∞ → ℝ≥0∞} (hg : g ⊤ = 0) :
    ∫⁻ ω, g (size b d t ω) ∂noiseLaw 0 =
      ∑' n : ℕ, noiseLaw 0 {ω | size b d t ω = n} * g n := by
  have hs (n : ℕ) : MeasurableSet {ω : Noise | size b d t ω = n} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h (ω : Noise) : g (size b d t ω) =
      ∑' n : ℕ, {ω | size b d t ω = n}.indicator (fun _ ↦ g n) ω := by
    cases hω : size b d t ω using ENat.recTopCoe with
    | top => simp [hω, hg]
    | coe m =>
      rw [tsum_eq_single m fun n hn ↦ by simp [hω, hn.symm]]
      simp [hω]
  simp_rw [h]
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hs n)).aemeasurable]
  exact tsum_congr fun n ↦ by rw [lintegral_indicator_const (hs n), mul_comm]

/-- **Law of the population size** of one founder at time `t`. -/
private lemma measure_size_eq {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) (n : ℕ) :
    noiseLaw 0 {ω | size b d t ω = n} = ENNReal.ofReal (prob b d t n) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hsum (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) (x : ℝ) (hx : |x| < 1) :
      Summable fun n ↦ a n * x ^ n := by
    refine .of_norm_bounded (summable_geometric_of_abs_lt_one (r := |x|) (by simpa)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (h0 n)]
    exact mul_le_of_le_one_left (by positivity) (h1 n)
  have key := coeff_eq_of_tsum_eq_on_inv_nat_add_two
    (fun n ↦ (noiseLaw 0).real {ω | size b d t ω = n}) (prob b d t)
    (hsum _ (fun _ ↦ measureReal_nonneg) fun _ ↦ measureReal_le_one)
    (hsum _ (fun _ ↦ prob_nonneg hb.le hd ht _) fun n ↦
      (hasSum_prob hb.le hd ht).summable.le_tsum n (fun m _ ↦ prob_nonneg hb.le hd ht m) |>.trans_eq
        (hasSum_prob hb.le hd ht).tsum_eq) fun m ↦ ?_
  · rw [← key n, ofReal_measureReal]
  · set z : ℝ := 1 / (m + 2)
    have hz0 : 0 < z := by positivity
    have hz1 : z < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [(hasSum_prob_mul_pow_of_ne hb.le hd ht hdb.ne' (abs_le.2 ⟨by linarith, hz1.le⟩)).tsum_eq,
      ← pgf_eq hd hdb ht hz0.le hz1, pgf, lintegral_comp_size (epow_top _), ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun n ↦ ?_
      rw [epow_coe, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz0.le]
      rfl
    · intro n
      rw [epow_coe]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private lemma ae_size_ne_top {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂noiseLaw 0, size b d t ω ≠ ⊤ := by
  have hb : 0 < b := hd.trans_lt hdb
  have h := lintegral_comp_size (b := b) (d := d) (t := t) (g := fun n ↦ if n = ⊤ then 0 else 1)
    (by simp)
  simp only [measure_size_eq hd hdb ht, ENat.natCast_ne_top, ite_false, mul_one] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ prob_nonneg hb.le hd ht n)
    (hasSum_prob hb.le hd ht).summable, (hasSum_prob hb.le hd ht).tsum_eq, ENNReal.ofReal_one] at h
  have hs : MeasurableSet {ω : Noise | size b d t ω ≠ ⊤} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  refine (prob_compl_eq_zero_iff hs).2 ?_
  rw [← lintegral_indicator_one hs, ← h]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : size b d t ω = ⊤ <;> simp [hω]

/-- Expectations of functions of the population size as sums over Kendall's law. -/
private lemma lintegral_size {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t)
    (g : ℕ∞ → ℝ≥0∞) :
    ∫⁻ ω, g (size b d t ω) ∂noiseLaw 0 = ∑' n : ℕ, ENNReal.ofReal (prob b d t n) * g n := by
  have h := lintegral_comp_size (b := b) (d := d) (t := t)
    (g := fun n ↦ if n = ⊤ then 0 else g n) (by simp)
  simp only [measure_size_eq hd hdb ht, ENat.natCast_ne_top, ite_false] at h
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_size_ne_top hd hdb ht] with ω hω
  simp [hω]

/-! ### The families of the cells alive at time `s` -/

/-- The memoryless property of the exponential law. -/
private lemma lintegral_expMeasure_shift {r u : ℝ} (hu : 0 ≤ u) {J : ℝ → ℝ≥0∞}
    (hJ : Measurable J) :
    ∫⁻ l, (if u < l then J (l - u) else 0) ∂expMeasure r =
      ENNReal.ofReal (Real.exp (-(r * u))) * ∫⁻ l, J l ∂expMeasure r := by
  have hm : Measurable fun l ↦ if u < l then J (l - u) else 0 :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  change ∫⁻ l, _ ∂volume.withDensity (exponentialPDF r) =
    _ * ∫⁻ l, J l ∂volume.withDensity (exponentialPDF r)
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf hm,
    lintegral_withDensity_eq_lintegral_mul _ hpdf hJ, ← lintegral_const_mul _ (hpdf.mul hJ),
    ← lintegral_add_right_eq_self _ u]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with l hl
  simp only [Pi.mul_apply, add_sub_cancel_right, lt_add_iff_pos_left]
  rcases lt_or_gt_of_ne hl with h | h
  · simp [h.not_gt, exponentialPDF_of_neg h]
  · rw [ite_eq_left h, exponentialPDF_of_nonneg h.le, exponentialPDF_of_nonneg (by positivity),
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf

private lemma lintegral_size_of_lt_life {b d u r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (g : ℕ∞ → ℝ≥0∞) :
    ∫⁻ ω, (if u < life b d ω then g (size b d (u + r) ω) else 0) ∂noiseLaw 0 =
      ENNReal.ofReal (Real.exp (-((b + d) * u))) * ∫⁻ ω, g (size b d r ω) ∂noiseLaw 0 := by
  classical
  have hg : Measurable g := .of_discrete
  let A : ℝ → Noise → Noise → ℝ≥0∞ := fun l ω₁ ω₂ ↦
    g ((if r < l then 1 else 0) + (size b d (r - l) ω₁ + size b d (r - l) ω₂))
  let B : ℝ → ℝ≥0∞ := fun l ↦ g ((if r < l then 1 else 0) + 0)
  have hi : Measurable fun l : ℝ ↦ if r < l then (1 : ℕ∞) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hA : Measurable fun x : ℝ × Noise × Noise ↦ A x.1 x.2.1 x.2.2 :=
    hg.comp ((hi.comp measurable_fst).fun_add (by fun_prop))
  have hB : Measurable B := hg.comp (hi.fun_add measurable_const)
  let J : ℝ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (b / (b + d)) *
    ∫⁻ ω₁, ∫⁻ ω₂, A l ω₁ ω₂ ∂noiseLaw 0 ∂noiseLaw 0 + ENNReal.ofReal (d / (b + d)) * B l
  have hJ : Measurable J := by
    have := measurable_lintegral_pair hA
    fun_prop
  have h0 : ∫⁻ ω, g (size b d r ω) ∂noiseLaw 0 = ∫⁻ l, J l ∂expMeasure (b + d) := by
    rw [← lintegral_firstEvent hb hd hbd false hA hB]
    refine lintegral_congr fun ω ↦ ?_
    rw [size_eq false]
    simp only [hr, true_and, A, B]
    split_ifs <;> rfl
  have h1 : ∫⁻ ω, (if u < life b d ω then g (size b d (u + r) ω) else 0) ∂noiseLaw 0 =
      ∫⁻ l, (if u < l then J (l - u) else 0) ∂expMeasure (b + d) := by
    have h := lintegral_firstEvent hb hd hbd false
      (A := fun l ω₁ ω₂ ↦ if u < l then A (l - u) ω₁ ω₂ else 0)
      (B := fun l ↦ if u < l then B (l - u) else 0)
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (hA.comp (f := fun x : ℝ × Noise × Noise ↦ (x.1 - u, x.2)) (by fun_prop)) measurable_const)
      (Measurable.ite measurableSet_Ioi (hB.comp (measurable_id.sub_const u)) measurable_const)
    refine Eq.trans (lintegral_congr fun ω ↦ ?_) (h.trans (lintegral_congr fun l ↦ ?_))
    · rw [size_eq false]
      by_cases hl : u < life b d ω
      · have e1 : u + r < life b d ω ↔ r < life b d ω - u := lt_sub_iff_add_lt'.symm
        have e2 : u + r - life b d ω = r - (life b d ω - u) := by ring
        simp only [hl, ite_true, add_nonneg hu hr, true_and, e1, e2, A, B]
        split_ifs <;> rfl
      · simp [hl]
    · by_cases hl : u < l <;> simp [hl, J]
  rw [h1, lintegral_expMeasure_shift hu hJ, h0]

open scoped Classical in
/-- **Families of the cells alive at time `s`.** Given the rest of the tree, the family at time
`s + r` of a cell alive at time `s` is distributed as the population at time `r`. -/
private lemma lintegral_family_others {b d s r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hr : 0 ≤ r) (q : List Bool) (g : ℕ∞ → ℕ∞ → ℝ≥0∞) :
    ∫⁻ ω, (if q ∈ living b d s ω then g (family b d (s + r) q ω) (others b d (s + r) q ω) else 0)
        ∂noiseLaw 0 =
      ∫⁻ ω, (if q ∈ living b d s ω then
        ∫⁻ ω', g (size b d r ω') (others b d (s + r) q ω) ∂noiseLaw 0 else 0) ∂noiseLaw 0 := by
  induction q using List.reverseRecOn generalizing s g with
  | nil =>
    simp only [nil_mem_living, family_nil, others_nil]
    rcases lt_or_ge s 0 with hs | hs
    · simp [hs.not_ge]
    · simp only [hs, true_and]
      rw [lintegral_size_of_lt_life hb hd hbd hs hr fun n ↦ g n 0,
        lintegral_size_of_lt_life hb hd hbd hs hr fun _ ↦ ∫⁻ ω', g (size b d r ω') 0 ∂noiseLaw 0]
      simp
  | append_singleton q x ih =>
    have hrec (g : ℕ∞ → ℕ∞ → ℝ≥0∞) :
        ∫⁻ ω, (if q ++ [x] ∈ living b d s ω then
          g (family b d (s + r) (q ++ [x]) ω) (others b d (s + r) (q ++ [x]) ω) else 0)
            ∂noiseLaw 0 =
        ∫⁻ l, ENNReal.ofReal (b / (b + d)) * ∫⁻ ω₂, ∫⁻ ω₁, (if q ∈ living b d (s - l) ω₁ then
          g (family b d (s - l + r) q ω₁) (others b d (s - l + r) q ω₁ + size b d (s - l + r) ω₂)
          else 0) ∂noiseLaw 0 ∂noiseLaw 0 ∂expMeasure (b + d) := by
      let A : ℝ → Noise → Noise → ℝ≥0∞ := fun l ω₁ ω₂ ↦ if q ∈ living b d (s - l) ω₁ then
        g (family b d (s - l + r) q ω₁) (others b d (s - l + r) q ω₁ + size b d (s - l + r) ω₂)
        else 0
      have hg : Measurable fun n : ℕ∞ × ℕ∞ ↦ g n.1 n.2 := .of_discrete
      have hA : Measurable fun x : ℝ × Noise × Noise ↦ A x.1 x.2.1 x.2.2 :=
        Measurable.ite (measurableSet_mem_living (by fun_prop) (by fun_prop) q)
          (hg.comp (f := fun x : ℝ × Noise × Noise ↦ (family b d (s - x.1 + r) q x.2.1,
            others b d (s - x.1 + r) q x.2.1 + size b d (s - x.1 + r) x.2.2)) (by fun_prop))
          measurable_const
      refine Eq.trans (lintegral_congr fun ω ↦ ?_)
        ((lintegral_firstEvent hb hd hbd x hA measurable_const (B := fun _ ↦ 0)).trans
          (lintegral_congr fun l ↦ ?_))
      · simp only [append_mem_living]
        by_cases hD : Divides b d ω (0, [])
        · by_cases hq : q ∈ living b d (s - life b d ω) (subtree x ω)
          · have hs : life b d ω ≤ s := by
              by_contra h
              rw [living_of_neg hbd (by linarith)] at hq
              exact hq
            have h1 : ¬ s + r < life b d ω := by linarith
            have h2 : s + r - life b d ω = s - life b d ω + r := by ring
            simp only [hD, hq, and_self, ite_true, family_append, others_append, h1, and_false,
              ite_false, zero_add, h2, A]
          · simp [hD, hq, A]
        · simp [hD]
      · rw [mul_zero, add_zero, lintegral_lintegral_swap]
        exact (hA.comp (f := fun x : Noise × Noise ↦ (l, x)) (by fun_prop)).aemeasurable
    rw [hrec, hrec fun _ v ↦ ∫⁻ ω', g (size b d r ω') v ∂noiseLaw 0]
    refine lintegral_congr fun l ↦ ?_
    congr 1
    refine lintegral_congr fun ω₂ ↦ ?_
    exact ih fun k v ↦ g k (v + size b d (s - l + r) ω₂)

/-! ### The number of cells outside a family -/

/-- `1 - α t`, the survival probability to time `t`. -/
private noncomputable abbrev survProb (b d t : ℝ) : ℝ := 1 - extinctionProb b d t

/-- `1 - β t`, where `β t` is the ratio of the geometric law of the population size. -/
private noncomputable abbrev geomParam (b d t : ℝ) : ℝ := 1 - geomRatio b d t

private lemma survProb_geomParam_bounds {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t) :
    0 < survProb b d t ∧ survProb b d t ≤ 1 ∧ 0 < geomParam b d t ∧ geomParam b d t ≤ 1 := by
  have hb : 0 < b := hd.trans_lt hdb
  have hE : 1 ≤ Real.exp ((b - d) * t) := Real.one_le_exp (mul_nonneg (sub_pos.2 hdb).le ht)
  have hden : b - d ≤ b * Real.exp ((b - d) * t) - d := by nlinarith
  have h1 : geomParam b d t = _ := one_sub_geomRatio_of_ne hb.le ht hdb.ne'
  refine ⟨one_sub_extinctionProb_pos hb.le hd ht, ?_, ?_, ?_⟩
  · linarith [extinctionProb_nonneg hb.le hd ht]
  · rw [h1]
    exact div_pos (sub_pos.2 hdb) ((sub_pos.2 hdb).trans_le hden)
  · rw [h1]
    exact (div_le_one ((sub_pos.2 hdb).trans_le hden)).2 hden

private lemma geomRatio_pos {b d t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 < t) :
    0 < geomRatio b d t := by
  have hb : 0 < b := hd.trans_lt hdb
  have hE : 1 < Real.exp ((b - d) * t) := Real.one_lt_exp_iff.2 (mul_pos (sub_pos.2 hdb) ht)
  have h1 : 1 - geomRatio b d t = _ := one_sub_geomRatio_of_ne hb.le ht.le hdb.ne'
  have h2 : (b - d) / (b * Real.exp ((b - d) * t) - d) < 1 := by
    rw [div_lt_one (by nlinarith)]
    nlinarith
  linarith

/-- The derivative `E[Z z ^ (Z - 1)]` of the generating function of the population size `Z`. -/
private noncomputable def pgfDeriv (b d t z : ℝ) : ℝ :=
  survProb b d t * geomParam b d t / (1 - geomRatio b d t * z) ^ 2

private lemma lintegral_size_mul_epow {b d t z : ℝ} (hd : 0 ≤ d) (hdb : d < b) (ht : 0 ≤ t)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∫⁻ ω, (size b d t ω : ℝ≥0∞) * epow (ENNReal.ofReal z) (size b d t ω) ∂noiseLaw 0 =
      ENNReal.ofReal (z * pgfDeriv b d t z) := by
  have hb : 0 < b := hd.trans_lt hdb
  obtain ⟨-, -, hg0, hg1⟩ := survProb_geomParam_bounds hd hdb ht
  have hβ0 : 0 ≤ geomRatio b d t := by linarith
  have hr0 : 0 ≤ geomRatio b d t * z := mul_nonneg hβ0 hz0
  have hr1 : geomRatio b d t * z < 1 :=
    (mul_le_of_le_one_right hβ0 hz1.le).trans_lt (sub_pos.1 hg0)
  have h : HasSum (fun n : ℕ ↦ prob b d t n * (n * z ^ n)) (z * pgfDeriv b d t z) := by
    have hn : ‖geomRatio b d t * z‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have h1 := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
      (hasSum_geometric_of_norm_lt_one hn)).mul_left (survProb b d t * geomParam b d t * z)
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert h1 using 1
    · ext n
      simp only [prob]
      push_cast
      ring
    · have : 1 - geomRatio b d t * z ≠ 0 := (sub_pos.2 hr1).ne'
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, pgfDeriv]
      field_simp
      ring
  rw [lintegral_size hd hdb ht fun n ↦ (n : ℝ≥0∞) * epow (ENNReal.ofReal z) n, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (prob_nonneg hb.le hd ht n) (by positivity))
      h.summable]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul (prob_nonneg hb.le hd ht n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hz0, epow_coe]
  rfl

open scoped Classical in
/-- The expected sum of `z ^ V` over the cells alive at time `s`, `V` the number of cells alive at
time `s + r` outside the family of the cell. -/
private lemma tsum_lintegral_others {b d s r z : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hz0 : 0 < z) (hz1 : z < 1) :
    ∑' q, ∫⁻ ω, (if q ∈ living b d s ω then epow (ENNReal.ofReal z) (others b d (s + r) q ω) else 0)
      ∂noiseLaw 0 = ENNReal.ofReal (pgfDeriv b d (s + r) z / pgfDeriv b d r z) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hbd : 0 < b + d := by linarith
  have hd0 (t : ℝ) (ht : 0 ≤ t) : 0 < pgfDeriv b d t z := by
    obtain ⟨h1, -, h2, h3⟩ := survProb_geomParam_bounds hd hdb ht
    have h4 : geomRatio b d t * z < 1 :=
      (mul_le_of_le_one_right (by linarith) hz1.le).trans_lt (sub_pos.1 h2)
    have := sub_pos.2 h4
    unfold pgfDeriv
    positivity
  have hsr : 0 ≤ s + r := add_nonneg hs hr
  set c := ENNReal.ofReal z
  have hmeas (q : List Bool) (g : ℕ∞ → ℕ∞ → ℝ≥0∞) : AEMeasurable (fun ω ↦
      if q ∈ living b d s ω then g (family b d (s + r) q ω) (others b d (s + r) q ω) else 0)
      (noiseLaw 0) := by
    have hg : Measurable fun n : ℕ∞ × ℕ∞ ↦ g n.1 n.2 := .of_discrete
    exact (Measurable.ite (measurableSet_mem_living measurable_const measurable_id q)
      (hg.comp (f := fun ω ↦ (family b d (s + r) q ω, others b d (s + r) q ω)) (by fun_prop))
      measurable_const).aemeasurable
  have key : ENNReal.ofReal (z * pgfDeriv b d (s + r) z) = ENNReal.ofReal (z * pgfDeriv b d r z) *
      ∑' q, ∫⁻ ω, (if q ∈ living b d s ω then epow c (others b d (s + r) q ω) else 0)
        ∂noiseLaw 0 := by
    calc _ = ∫⁻ ω, (size b d (s + r) ω : ℝ≥0∞) * epow c (size b d (s + r) ω) ∂noiseLaw 0 :=
          (lintegral_size_mul_epow hd hdb hsr hz0.le hz1).symm
      _ = ∫⁻ ω, ∑' q, (if q ∈ living b d s ω then (family b d (s + r) q ω : ℝ≥0∞) *
            epow c (family b d (s + r) q ω) * epow c (others b d (s + r) q ω) else 0)
              ∂noiseLaw 0 := by
          refine lintegral_congr fun ω ↦ ?_
          rw [← tsum_family hbd hs (le_add_of_nonneg_right hr) ω, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun q ↦ ?_
          rw [← family_add_others q ω, epow_add]
          by_cases hq : q ∈ living b d s ω <;> simp [hq, mul_assoc]
      _ = ∑' q, ∫⁻ ω, (if q ∈ living b d s ω then (family b d (s + r) q ω : ℝ≥0∞) *
            epow c (family b d (s + r) q ω) * epow c (others b d (s + r) q ω) else 0) ∂noiseLaw 0 :=
          lintegral_tsum fun q ↦ hmeas q fun k v ↦ (k : ℝ≥0∞) * epow c k * epow c v
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun q ↦ ?_
          rw [lintegral_family_others hb.le hd hbd hr q fun k v ↦ (k : ℝ≥0∞) * epow c k * epow c v,
            ← lintegral_const_mul'' _ (hmeas q fun _ v ↦ epow c v)]
          refine lintegral_congr fun ω ↦ ?_
          split_ifs
          · rw [lintegral_mul_const' _ _ ((epow_le_one (ENNReal.ofReal_le_one.2 hz1.le) _).trans_lt
              ENNReal.one_lt_top).ne, lintegral_size_mul_epow hd hdb hr hz0.le hz1]
          · simp
  have h1 : ENNReal.ofReal (z * pgfDeriv b d r z) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hz0 (hd0 r hr))).ne'
  rw [(ENNReal.eq_div_iff h1 ENNReal.ofReal_ne_top).2 key.symm,
    ← ENNReal.ofReal_div_of_pos (mul_pos hz0 (hd0 r hr)), mul_div_mul_left _ _ hz0.ne']

/-! ### Cells whose family exceeds a fraction of the population -/

/-- The indicator that a family of `k` cells exceeds `ρ` times the number `v` of other cells
(`0` when `v` is infinite). -/
private noncomputable def exceeds (ρ : ℝ) (k v : ℕ∞) : ℝ≥0∞ :=
  if v ≠ ⊤ ∧ ρ * v.toNat < k.toNat then 1 else 0

private lemma lintegral_exceeds {b d r ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (n : ℕ) : ∫⁻ ω, exceeds ρ (size b d r ω) n ∂noiseLaw 0 =
      ENNReal.ofReal (survProb b d r * geomRatio b d r ^ ⌊ρ * n⌋₊) := by
  have hb : 0 < b := hd.trans_lt hdb
  obtain ⟨-, -, hg0, hg1⟩ := survProb_geomParam_bounds hd hdb hr
  set m := ⌊ρ * n⌋₊
  let f : ℕ → ℝ := fun k ↦ if m < k then prob b d r k else 0
  have hf0 (k : ℕ) : 0 ≤ f k := by
    simp only [f]
    split_ifs
    · exact prob_nonneg hb.le hd hr k
    · exact le_rfl
  have h : HasSum f (survProb b d r * geomRatio b d r ^ m) := by
    refine (hasSum_nat_add_iff' (m + 1)).1 ?_
    rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by simpa [Nat.lt_succ_iff] using hk), sub_zero]
    convert (hasSum_geometric_of_lt_one (by linarith : 0 ≤ geomRatio b d r)
      (sub_pos.1 hg0)).mul_left (survProb b d r * geomParam b d r * geomRatio b d r ^ m) using 1
    · ext k
      have h1 : m < k + (m + 1) := by omega
      simp only [f, h1, ite_true]
      rw [← add_assoc, prob, pow_add]
      ring
    · field_simp
  rw [lintegral_size hd hdb hr fun k ↦ exceeds ρ k n, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hf0 h.summable]
  refine tsum_congr fun k ↦ ?_
  have hk : ρ * n < k ↔ m < k := (Nat.floor_lt (by positivity)).symm
  by_cases h : m < k <;> simp [f, exceeds, hk, h]

/-- The expected number of cells alive at time `s` whose family at time `s + r` exceeds `ρ` times
the number of other cells alive at that time. -/
private noncomputable def meanLarge (b d ρ s r : ℝ) : ℝ≥0∞ :=
  ∑' q, ∫⁻ ω, (living b d s ω).indicator
    (fun q ↦ exceeds ρ (family b d (s + r) q ω) (others b d (s + r) q ω)) q ∂noiseLaw 0

/-- The value at `z` of `E[∑ z ^ V]` as in `tsum_lintegral_others`, times the survival probability
to time `r`. It bounds `meanLarge` from below and, up to a factor, from above. -/
private noncomputable def meanLargeBound (b d s r z : ℝ) : ℝ :=
  survProb b d (s + r) * (geomParam b d (s + r) / geomParam b d r) *
    ((1 - geomRatio b d r * z) / (1 - geomRatio b d (s + r) * z)) ^ 2

private lemma meanLarge_eq {b d s r ρ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hr : 0 ≤ r) : meanLarge b d ρ s r = ∑' q, ∫⁻ ω, (living b d s ω).indicator
      (fun q ↦ ∫⁻ ω', exceeds ρ (size b d r ω') (others b d (s + r) q ω) ∂noiseLaw 0) q
        ∂noiseLaw 0 := by
  classical
  exact tsum_congr fun q ↦ by
    simpa only [indicator_apply] using lintegral_family_others hb hd hbd hr q (exceeds ρ)

private lemma mul_tsum_lintegral_others {b d s r z c : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hz0 : 0 < z) (hz1 : z < 1) (hc : 0 ≤ c) :
    ∑' q, ∫⁻ ω, (living b d s ω).indicator (fun q ↦
      ENNReal.ofReal (c * survProb b d r) * epow (ENNReal.ofReal z) (others b d (s + r) q ω)) q
        ∂noiseLaw 0 = ENNReal.ofReal (c * meanLargeBound b d s r z) := by
  classical
  obtain ⟨h1, -, h2, h3⟩ := survProb_geomParam_bounds hd hdb hr
  have h4 : geomRatio b d r * z < 1 :=
    (mul_le_of_le_one_right (by linarith) hz1.le).trans_lt (sub_pos.1 h2)
  have h5 : c * meanLargeBound b d s r z =
      c * survProb b d r * (pgfDeriv b d (s + r) z / pgfDeriv b d r z) := by
    have := (sub_pos.2 h4).ne'
    simp only [meanLargeBound, pgfDeriv]
    field_simp
  rw [h5, ENNReal.ofReal_mul (mul_nonneg hc h1.le), ← tsum_lintegral_others hd hdb hs hr hz0 hz1,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω ↦ ?_
  simp [indicator_apply]

private lemma le_meanLarge {b d s r ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s) (hr : 0 < r)
    (hρ : 0 < ρ) :
    ENNReal.ofReal (meanLargeBound b d s r (geomRatio b d r ^ ρ)) ≤ meanLarge b d ρ s r := by
  have hb : 0 < b := hd.trans_lt hdb
  obtain ⟨h1, -, h2, h3⟩ := survProb_geomParam_bounds hd hdb hr.le
  have hβ0 : 0 < geomRatio b d r := geomRatio_pos hd hdb hr
  have hβ1 : geomRatio b d r < 1 := sub_pos.1 h2
  rw [← one_mul (meanLargeBound ..), ← mul_tsum_lintegral_others hd hdb hs hr.le
    (Real.rpow_pos_of_pos hβ0 ρ) (Real.rpow_lt_one hβ0.le hβ1 hρ) zero_le_one,
    meanLarge_eq hb.le hd (by linarith) hr.le]
  refine tsum_le_tsum fun q ↦ lintegral_mono fun ω ↦ indicator_le_indicator ?_
  dsimp only
  induction others b d (s + r) q ω using ENat.recTopCoe with
  | top => simp [epow]
  | coe n =>
    rw [lintegral_exceeds hd hdb hr.le hρ.le, epow_coe, one_mul,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h1.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h1.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1.le (Nat.floor_le (by positivity))

private lemma meanLarge_le {b d s r ρ v : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hρ : 0 < ρ) (hv0 : 0 < v) (hv1 : v < 1) (hv : geomRatio b d r ≤ v) :
    meanLarge b d ρ s r ≤ ENNReal.ofReal (v⁻¹ * meanLargeBound b d s r (v ^ ρ)) := by
  have hb : 0 < b := hd.trans_lt hdb
  obtain ⟨h1, -, h2, h3⟩ := survProb_geomParam_bounds hd hdb hr
  have hβ0 : 0 ≤ geomRatio b d r := by linarith
  rw [← mul_tsum_lintegral_others hd hdb hs hr (Real.rpow_pos_of_pos hv0 ρ)
    (Real.rpow_lt_one hv0.le hv1 hρ) (inv_nonneg.2 hv0.le), meanLarge_eq hb.le hd (by linarith) hr]
  refine tsum_le_tsum fun q ↦ lintegral_mono fun ω ↦ indicator_le_indicator ?_
  dsimp only
  induction others b d (s + r) q ω using ENat.recTopCoe with
  | top => simp [exceeds]
  | coe n =>
    rw [lintegral_exceeds hd hdb hr hρ.le, epow_coe, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc survProb b d r * geomRatio b d r ^ ⌊ρ * n⌋₊ ≤ survProb b d r * v ^ (ρ * n - 1) := by
          refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hβ0 hv _).trans ?_) h1.le
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hv0 hv1.le
            (by linarith [Nat.lt_floor_add_one (ρ * n)])
      _ = v⁻¹ * survProb b d r * (v ^ ρ) ^ n := by
          rw [Real.rpow_sub hv0, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
          ring

/-! ### The limit of the expected number of large families -/

/-- The limit of `meanLarge b d ρ s r` as `r → ∞`. -/
private noncomputable def meanLargeLimit (b d ρ s : ℝ) : ℝ :=
  (1 - d / b) * Real.exp (-((b - d) * s)) * ((ρ + 1) / (ρ + Real.exp (-((b - d) * s)))) ^ 2

private lemma tendsto_geomRatio {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) :
    Tendsto (geomRatio b d) atTop (𝓝 1) := by
  have hb : 0 < b := hd.trans_lt hdb
  have h : Tendsto (fun r ↦ b * Real.exp ((b - d) * r) - d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hdb))).const_mul_atTop hb)
  have h' := (tendsto_const_nhds (x := b - d)).div_atTop h |>.const_sub 1
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [← one_sub_geomRatio_of_ne hb.le hr hdb.ne', sub_sub_cancel]

private lemma tendsto_meanLargeBound {b d s ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s)
    (hρ : 0 < ρ) :
    Tendsto (fun r ↦ meanLargeBound b d s r (geomRatio b d r ^ ρ)) atTop
      (𝓝 (meanLargeLimit b d ρ s)) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hl : 0 < b - d := sub_pos.2 hdb
  have hgeom (r : ℝ) (hr : 0 ≤ r) : geomParam b d r = (b - d) / (b * Real.exp ((b - d) * r) - d) :=
    one_sub_geomRatio_of_ne hb.le hr hdb.ne'
  have hexp : Tendsto (fun r ↦ Real.exp (-((b - d) * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)
  have h1 : Tendsto (fun r ↦ survProb b d (s + r)) atTop (𝓝 (1 - d / b)) :=
    ((tendsto_extinctionProb_of_lt hd hdb).comp
      (tendsto_atTop_add_const_left _ s tendsto_id)).const_sub 1
  have h2 : Tendsto (fun r ↦ geomParam b d (s + r) / geomParam b d r) atTop
      (𝓝 (Real.exp (-((b - d) * s)))) := by
    have h : Tendsto (fun r ↦ (b - d * Real.exp (-((b - d) * r))) /
        (b * Real.exp ((b - d) * s) - d * Real.exp (-((b - d) * r)))) atTop
        (𝓝 ((b - d * 0) / (b * Real.exp ((b - d) * s) - d * 0))) :=
      ((hexp.const_mul d).const_sub b).div ((hexp.const_mul d).const_sub _)
        (by simp [hb.ne', (Real.exp_pos _).ne'])
    have h' : (b - d * 0) / (b * Real.exp ((b - d) * s) - d * 0) = Real.exp (-((b - d) * s)) := by
      rw [Real.exp_neg]
      field_simp
      simp
    rw [h'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    have hE := Real.exp_pos ((b - d) * r)
    rw [hgeom r hr, hgeom _ (add_nonneg hs hr), div_div_div_cancel_left₀ _ _ hl.ne', mul_add,
      Real.exp_add, Real.exp_neg, ← mul_div_mul_right _ _ hE.ne']
    congr 1 <;> field_simp
  have h3 := tendsto_geomRatio hd hdb
  have h3' : Tendsto (geomRatio b d) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (sub_pos.1 (survProb_geomParam_bounds hd hdb hr).2.2.1).ne
  have h4 : Tendsto (fun r ↦ (1 - geomRatio b d r ^ ρ) / geomParam b d r) atTop (𝓝 ρ) := by
    have h := (Real.hasDerivAt_rpow_const (x := 1) (p := ρ) (Or.inl one_ne_zero)).tendsto_slope.comp
      h3'
    rw [Real.one_rpow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    have := (survProb_geomParam_bounds hd hdb hr).2.2.1
    simp only [Function.comp_apply, slope_def_field, Real.one_rpow]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have h5 : Tendsto (fun r ↦ geomRatio b d r ^ ρ) atTop (𝓝 1) := by
    simpa using h3.rpow_const (p := ρ) (Or.inl one_ne_zero)
  have h6 : Tendsto (fun r ↦ (1 - geomRatio b d r * geomRatio b d r ^ ρ) /
      (1 - geomRatio b d (s + r) * geomRatio b d r ^ ρ)) atTop
      (𝓝 ((ρ + 1) / (ρ + Real.exp (-((b - d) * s))))) := by
    have h := (h4.add h5).div (h4.add (h2.mul h5)) (by positivity)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    have hg := (survProb_geomParam_bounds hd hdb hr).2.2.1
    have e1 : 1 - geomRatio b d r * geomRatio b d r ^ ρ =
        geomParam b d r * ((1 - geomRatio b d r ^ ρ) / geomParam b d r + geomRatio b d r ^ ρ) := by
      field_simp
      ring
    have e2 : 1 - geomRatio b d (s + r) * geomRatio b d r ^ ρ = geomParam b d r *
        ((1 - geomRatio b d r ^ ρ) / geomParam b d r +
          geomParam b d (s + r) / geomParam b d r * geomRatio b d r ^ ρ) := by
      field_simp
      ring
    rw [e1, e2, mul_div_mul_left _ _ hg.ne']
    rfl
  exact (h1.mul h2).mul (h6.pow 2)

private lemma tendsto_meanLarge {b d s ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s)
    (hρ : 0 < ρ) :
    Tendsto (fun r ↦ meanLarge b d ρ s r) atTop (𝓝 (ENNReal.ofReal (meanLargeLimit b d ρ s))) := by
  have h1 := tendsto_meanLargeBound hd hdb hs hρ
  have h2 := (tendsto_geomRatio hd hdb).inv₀ one_ne_zero |>.mul h1
  rw [inv_one, one_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal h1)
    (ENNReal.tendsto_ofReal h2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr using le_meanLarge hd hdb hs hr hρ
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact meanLarge_le hd hdb hs hr.le hρ (geomRatio_pos hd hdb hr)
      (sub_pos.1 (survProb_geomParam_bounds hd hdb hr.le).2.2.1) le_rfl

private lemma geomParam_div_le {b d s r : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    geomParam b d (s + r) / geomParam b d r ≤ Real.exp (-((b - d) * s)) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hl : 0 < b - d := sub_pos.2 hdb
  have e1 : geomParam b d r = _ := one_sub_geomRatio_of_ne hb.le hr hdb.ne'
  have e2 : geomParam b d (s + r) = _ := one_sub_geomRatio_of_ne hb.le (add_nonneg hs hr) hdb.ne'
  have hE : 1 ≤ Real.exp ((b - d) * r) := Real.one_le_exp (mul_nonneg hl.le hr)
  have hE' : 1 ≤ Real.exp ((b - d) * s) := Real.one_le_exp (mul_nonneg hl.le hs)
  rw [e1, e2, div_div_div_cancel_left₀ _ _ hl.ne', mul_add, Real.exp_add, Real.exp_neg,
    ← one_div, div_le_div_iff₀ _ (Real.exp_pos _)]
  · nlinarith [mul_nonneg hd (sub_nonneg.2 hE')]
  · nlinarith [one_le_mul_of_one_le_of_one_le hE' hE]

private lemma meanLarge_le_exp {b d s r ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hρ : 0 < ρ) :
    meanLarge b d ρ s r ≤
      ENNReal.ofReal (2 * (1 + 2 / min 1 ρ) ^ 2 * Real.exp (-((b - d) * s))) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hl : 0 < b - d := sub_pos.2 hdb
  have hsr : 0 ≤ s + r := add_nonneg hs hr
  obtain ⟨-, -, hg0, hg1⟩ := survProb_geomParam_bounds hd hdb hr
  obtain ⟨hs0, hs1, hg0', hg1'⟩ := survProb_geomParam_bounds hd hdb hsr
  have hc : 0 < min 1 ρ := lt_min one_pos hρ
  set v := max (geomRatio b d r) (1 / 2) with hv
  have hv0 : 1 / 2 ≤ v := le_max_right _ _
  have hv1 : v < 1 := max_lt (sub_pos.1 hg0) (by norm_num)
  have hv2 : 1 - geomRatio b d r ≤ 2 * (1 - v) := by
    rcases max_cases (geomRatio b d r) (1 / 2) with h | h
    · rw [hv, h.1]
      linarith
    · rw [hv, h.1]
      linarith
  have hz1 : v ^ ρ < 1 := Real.rpow_lt_one (by linarith) hv1 hρ
  have hz0 : 0 < v ^ ρ := Real.rpow_pos_of_pos (by linarith) ρ
  -- Bernoulli's inequality bounds `1 - v ^ ρ` from below by a multiple of `1 - v`.
  have hber : min 1 ρ * (1 - v) ≤ 1 - v ^ ρ := by
    rcases le_total 1 ρ with h | h
    · rw [min_eq_left h]
      linarith [Real.rpow_le_self_of_le_one (by linarith) hv1.le h]
    · rw [min_eq_right h]
      have := rpow_one_add_le_one_add_mul_self (s := v - 1) (by linarith) hρ.le h
      rw [add_sub_cancel] at this
      linarith
  have hratio := geomParam_div_le hd hdb hs hr
  have hz2 : 0 < 1 - v ^ ρ := sub_pos.2 hz1
  have hfrac : (1 - geomRatio b d r * v ^ ρ) / (1 - geomRatio b d (s + r) * v ^ ρ) ≤
      1 + 2 / min 1 ρ := by
    have h1 : 1 - v ^ ρ ≤ 1 - geomRatio b d (s + r) * v ^ ρ := by nlinarith
    have h2 : 1 - geomRatio b d r * v ^ ρ ≤ (1 - geomRatio b d r) + (1 - v ^ ρ) := by nlinarith
    rw [div_le_iff₀ (hz2.trans_le h1)]
    have h3 : 1 - v ≤ (1 - v ^ ρ) / min 1 ρ := by
      rw [le_div_iff₀ hc]
      linarith
    calc _ ≤ 2 * ((1 - v ^ ρ) / min 1 ρ) + (1 - v ^ ρ) := by linarith
      _ = (1 + 2 / min 1 ρ) * (1 - v ^ ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (meanLarge_le hd hdb hs hr hρ (by linarith) hv1 (le_max_left _ _)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hfrac0 : 0 ≤ (1 - geomRatio b d r * v ^ ρ) / (1 - geomRatio b d (s + r) * v ^ ρ) :=
    div_nonneg (by nlinarith) (by nlinarith)
  have hinv : v⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc v⁻¹ * meanLargeBound b d s r (v ^ ρ) ≤
      2 * (1 * Real.exp (-((b - d) * s)) * (1 + 2 / min 1 ρ) ^ 2) := by
        unfold meanLargeBound
        gcongr
    _ = _ := by ring

private lemma measurable_exceeds (b d ρ t : ℝ) (q : List Bool) :
    Measurable fun x : ℝ × Noise ↦ (living b d x.1 x.2).indicator (fun q ↦
      exceeds ρ (family b d (x.1 + (t - x.1)) q x.2) (others b d (x.1 + (t - x.1)) q x.2)) q := by
  classical
  have hexceeds : Measurable fun n : ℕ∞ × ℕ∞ ↦ exceeds ρ n.1 n.2 := .of_discrete
  exact Measurable.ite (measurableSet_mem_living measurable_fst measurable_snd q)
    (hexceeds.comp (f := fun x : ℝ × Noise ↦ (family b d (x.1 + (t - x.1)) q x.2,
      others b d (x.1 + (t - x.1)) q x.2)) (by fun_prop)) measurable_const

private lemma measurable_meanLarge (b d ρ t : ℝ) :
    Measurable fun s ↦ meanLarge b d ρ s (t - s) :=
  Measurable.tsum fun q ↦ (measurable_exceeds b d ρ t q).lintegral_prod_right'

private lemma lintegral_meanLargeLimit {b d ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hρ : 0 < ρ) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (meanLargeLimit b d ρ s) =
      ENNReal.ofReal ((1 + ρ) / (b * ρ)) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hl : 0 < b - d := sub_pos.2 hdb
  have hp : 0 < 1 - d / b := sub_pos.2 ((div_lt_one hb).2 hdb)
  let H : ℝ → ℝ := fun s ↦ (ρ + 1) ^ 2 / b * (ρ + Real.exp (-((b - d) * s)))⁻¹
  have hH (s : ℝ) : HasDerivAt H (meanLargeLimit b d ρ s) s := by
    have he : HasDerivAt (fun u ↦ Real.exp (-((b - d) * u)))
        (Real.exp (-((b - d) * s)) * -(b - d)) s := by
      simpa using (((hasDerivAt_id s).const_mul (b - d)).neg).exp
    have h0 : ρ + Real.exp (-((b - d) * s)) ≠ 0 := by positivity
    convert ((he.const_add ρ).inv h0).const_mul ((ρ + 1) ^ 2 / b) using 1
    unfold meanLargeLimit
    field_simp
  have hnn (s : ℝ) : 0 ≤ meanLargeLimit b d ρ s := by
    unfold meanLargeLimit
    positivity
  have hlim : Tendsto H atTop (𝓝 ((ρ + 1) ^ 2 / b * (ρ + 0)⁻¹)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)).const_add ρ
      |>.inv₀ (by simpa using hρ.ne')).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hH s) (fun s _ ↦ hnn s) hlim)
    (ae_of_all _ hnn), integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hH s)
    (fun s _ ↦ hnn s) hlim]
  congr 1
  simp only [H, add_zero, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

/-- The expected total time spent before `t` by the cells whose family at time `t` exceeds `ρ`
times the other cells tends to `(1 + ρ) / (b ρ)`. -/
private lemma tendsto_lintegral_meanLarge {b d ρ : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hρ : 0 < ρ) :
    Tendsto (fun t ↦ ∫⁻ s in Ioc 0 t, meanLarge b d ρ s (t - s)) atTop
      (𝓝 (ENNReal.ofReal ((1 + ρ) / (b * ρ)))) := by
  have hl : 0 < b - d := sub_pos.2 hdb
  have h1 (t : ℝ) : ∫⁻ s in Ioc 0 t, meanLarge b d ρ s (t - s) =
      ∫⁻ s in Ioi 0, (Iic t).indicator (fun s ↦ meanLarge b d ρ s (t - s)) s := by
    rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  simp_rw [h1, ← lintegral_meanLargeLimit hd hdb hρ]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun s ↦ ENNReal.ofReal (2 * (1 + 2 / min 1 ρ) ^ 2 * Real.exp (-((b - d) * s))))
    (.of_forall fun t ↦ (measurable_meanLarge b d ρ t).indicator measurableSet_Iic)
    (.of_forall fun t ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_) ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  · refine indicator_apply_le' (fun hst ↦ ?_) fun _ ↦ zero_le
    exact meanLarge_le_exp hd hdb (mem_Ioi.1 hs).le (sub_nonneg.2 hst) hρ
  · have h := (exp_neg_integrableOn_Ioi 0 hl).const_mul (2 * (1 + 2 / min 1 ρ) ^ 2)
    simpa only [neg_mul] using h.lintegral_lt_top.ne
  · refine ((tendsto_meanLarge hd hdb (mem_Ioi.1 hs).le hρ).comp
      (tendsto_atTop_add_const_right _ (-s) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [indicator_of_mem (show s ∈ Iic t from ht)]
    rfl

/-! ### Extinction -/

private lemma size_eq_zero_of_le {b d s t : ℝ} (hbd : 0 < b + d) (hs : 0 ≤ s) (hst : s ≤ t)
    {ω : Noise} (h : size b d s ω = 0) : size b d t ω = 0 := by
  rw [size, encard_eq_zero, eq_empty_iff_forall_notMem] at *
  intro p hp
  obtain ⟨q, hq, -⟩ := existsUnique_ancestor hbd hs ω p hp.1.1 (hst.trans_lt hp.2)
  exact h q hq.2

private lemma mem_persists_iff {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) :
    ω ∈ Persists 1 b d ↔ ∀ n : ℕ, size b d n ω ≠ 0 := by
  constructor
  · intro h n
    obtain ⟨⟨i, p⟩, hp⟩ := h n n.cast_nonneg
    obtain rfl : i = 0 := Nat.lt_one_iff.1 (isBorn_lt hp.1.1)
    exact encard_ne_zero.2 ⟨p, hp⟩
  · intro h t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    obtain ⟨p, hp⟩ := encard_ne_zero.1 (mt (size_eq_zero_of_le hbd ht hn) (h n))
    exact ⟨(0, p), hp⟩

private lemma measurableSet_size_eq_zero (b d t : ℝ) :
    MeasurableSet {ω : Noise | size b d t ω = 0} :=
  measurableSet_eq_fun (by fun_prop) measurable_const

private lemma persists_eq_iInter {b d : ℝ} (hbd : 0 < b + d) :
    Persists 1 b d = ⋂ n : ℕ, {ω | size b d n ω = 0}ᶜ := by
  ext ω
  simp [mem_persists_iff hbd]

private lemma measurableSet_persists {b d : ℝ} (hbd : 0 < b + d) :
    MeasurableSet (Persists 1 b d) := by
  rw [persists_eq_iInter hbd]
  exact .iInter fun n ↦ (measurableSet_size_eq_zero b d n).compl

private lemma measure_persists {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) :
    noiseLaw 0 (Persists 1 b d) = ENNReal.ofReal (1 - d / b) := by
  have hbd : 0 < b + d := by linarith
  rw [persists_eq_iInter hbd]
  refine tendsto_nhds_unique (tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_size_eq_zero b d n).compl.nullMeasurableSet)
    (fun m n hmn ↦ compl_subset_compl.2 fun ω hω ↦
      size_eq_zero_of_le hbd m.cast_nonneg (Nat.cast_le.2 hmn) hω) ⟨0, measure_ne_top _ _⟩) ?_
  refine (ENNReal.tendsto_ofReal (((tendsto_extinctionProb_of_lt hd hdb).comp
    tendsto_natCast_atTop_atTop).const_sub 1)).congr fun n ↦ ?_
  have h : noiseLaw 0 {ω | size b d n ω = 0} = ENNReal.ofReal (extinctionProb b d n) :=
    measure_size_eq hd hdb n.cast_nonneg 0
  change _ = noiseLaw 0 {ω | size b d n ω = 0}ᶜ
  rw [prob_compl_eq_one_sub (measurableSet_size_eq_zero b d n), h, Function.comp_apply,
    ENNReal.ofReal_sub _ (extinctionProb_nonneg (hd.trans hdb.le) hd n.cast_nonneg),
    ENNReal.ofReal_one]

/-- On extinction the expected population decays exponentially. -/
private lemma lintegral_size_extinct_le {b d s : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hs : 0 ≤ s) :
    ∫⁻ ω in (Persists 1 b d)ᶜ, size b d s ω ∂noiseLaw 0 ≤
      ENNReal.ofReal (4 * Real.exp (-((b - d) * s))) := by
  classical
  have hbd : 0 < b + d := by linarith
  have hb : 0 < b := hd.trans_lt hdb
  have hU : (Persists 1 b d)ᶜ = ⋃ n : ℕ, {ω | size b d (s + n) ω = 0} := by
    ext ω
    simp only [mem_compl_iff, mem_persists_iff hbd, not_forall, not_not, mem_iUnion,
      mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, size_eq_zero_of_le hbd n.cast_nonneg (le_add_of_nonneg_left hs) hn⟩
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := exists_nat_ge (s + n)
      exact ⟨m, size_eq_zero_of_le hbd (by positivity) hm hn⟩
  have hmono : Monotone fun n : ℕ ↦ {ω : Noise | size b d (s + n) ω = 0} := fun m n hmn ω hω ↦
    size_eq_zero_of_le hbd (by positivity) (by gcongr) hω
  rw [hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n ↦ ?_
  have hr : (0 : ℝ) ≤ n := n.cast_nonneg
  generalize (n : ℝ) = r at hr
  have h1 : ∫⁻ ω in {ω | size b d (s + r) ω = 0}, size b d s ω ∂noiseLaw 0 ≤
      ∑' q, ∫⁻ ω, (if q ∈ living b d s ω then
        epow (ENNReal.ofReal (1 / 2)) (others b d (s + r) q ω) else 0) ∂noiseLaw 0 := by
    rw [← lintegral_indicator (measurableSet_size_eq_zero b d _), ← lintegral_tsum fun q ↦ ?_]
    · refine lintegral_mono fun ω ↦ indicator_apply_le' (fun hω ↦ ?_) fun _ ↦ zero_le
      rw [size, encard_eq_tsum]
      refine tsum_le_tsum fun q ↦ ?_
      have h0 : others b d (s + r) q ω = 0 :=
        (add_eq_zero.1 ((family_add_others q ω).trans hω)).2
      simp [h0, indicator_apply, epow]
    · exact (Measurable.ite (measurableSet_mem_living measurable_const measurable_id q)
        ((Measurable.of_discrete (f := epow _)).comp (by fun_prop)) measurable_const).aemeasurable
  refine h1.trans ?_
  rw [tsum_lintegral_others hd hdb hs hr (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hs0, -, hg0, hg1⟩ := survProb_geomParam_bounds hd hdb hr
  obtain ⟨hs0', -, hg0', hg1'⟩ := survProb_geomParam_bounds hd hdb (add_nonneg hs hr)
  have h2 : survProb b d (s + r) / survProb b d r ≤ 1 := by
    have e1 : survProb b d r = _ := one_sub_extinctionProb_of_ne hb.le hr hdb.ne'
    have e2 : survProb b d (s + r) = _ :=
      one_sub_extinctionProb_of_ne hb.le (add_nonneg hs hr) hdb.ne'
    have hl : 0 < b - d := sub_pos.2 hdb
    have hE : 1 ≤ Real.exp ((b - d) * r) := Real.one_le_exp (mul_nonneg hl.le hr)
    have hE' : Real.exp ((b - d) * r) ≤ Real.exp ((b - d) * (s + r)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [div_le_one hs0, e1, e2, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_nonneg hl.le (mul_nonneg hd (sub_nonneg.2 hE'))]
  have h3 : (1 - geomRatio b d r * (1 / 2)) / (1 - geomRatio b d (s + r) * (1 / 2)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h4 : 0 ≤ (1 - geomRatio b d r * (1 / 2)) / (1 - geomRatio b d (s + r) * (1 / 2)) :=
    div_nonneg (by linarith) (by linarith)
  calc pgfDeriv b d (s + r) (1 / 2) / pgfDeriv b d r (1 / 2) =
        survProb b d (s + r) / survProb b d r * (geomParam b d (s + r) / geomParam b d r) *
          ((1 - geomRatio b d r * (1 / 2)) / (1 - geomRatio b d (s + r) * (1 / 2))) ^ 2 := by
        unfold pgfDeriv
        have : 1 - geomRatio b d r * (1 / 2) ≠ 0 := by linarith
        field_simp
    _ ≤ 1 * Real.exp (-((b - d) * s)) * 2 ^ 2 := by
        have := geomParam_div_le hd hdb hs hr
        gcongr
    _ = _ := by ring

/-! ### The time spent by cells with large families -/

/-- The total time spent before `t` by the cells whose family at time `t` exceeds a fraction `x`
of the population. -/
private noncomputable def timeLarge (b d x t : ℝ) (ω : Noise) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t, ∑' q, (living b d s ω).indicator
    (fun q ↦ if x * popSize 1 b d t ω < familySize 1 b d t ω (0, q) then 1 else 0) q

private lemma popSize_eq (b d t : ℝ) (ω : Noise) : popSize 1 b d t ω = (size b d t ω).toNat := by
  have h : {c | IsAlive 1 b d ω t c} = Prod.mk 0 '' living b d t ω := by
    ext ⟨i, p⟩
    constructor
    · intro h
      obtain rfl : i = 0 := Nat.lt_one_iff.1 (isBorn_lt h.1.1)
      exact ⟨p, h, rfl⟩
    · rintro ⟨p, h, hp⟩
      exact hp ▸ h
  rw [popSize, h, ncard_image_of_injective _ (Prod.mk_right_injective 0)]
  rfl

private lemma familySize_eq (b d t : ℝ) (ω : Noise) (q : List Bool) :
    familySize 1 b d t ω (0, q) = (family b d t q ω).toNat := by
  have h : {c | IsAlive 1 b d ω t c ∧ IsDescendant (0, q) c} =
      Prod.mk 0 '' {p | p ∈ living b d t ω ∧ q <:+ p} := by
    ext ⟨i, p⟩
    constructor
    · rintro ⟨h, hi, hp⟩
      obtain rfl : i = 0 := hi
      exact ⟨p, ⟨h, hp⟩, rfl⟩
    · rintro ⟨p, ⟨h, hq⟩, hp⟩
      exact hp ▸ ⟨h, rfl, hq⟩
  rw [familySize, h, ncard_image_of_injective _ (Prod.mk_right_injective 0)]
  rfl

private lemma ite_eq_exceeds {b d x t : ℝ} (hx₁ : x < 1) {ω : Noise}
    (hω : size b d t ω ≠ ⊤) (q : List Bool) :
    (if x * popSize 1 b d t ω < familySize 1 b d t ω (0, q) then (1 : ℝ≥0∞) else 0) =
      exceeds (x / (1 - x)) (family b d t q ω) (others b d t q ω) := by
  have h := family_add_others (b := b) (d := d) (t := t) q ω
  rw [← h, ne_eq, ENat.add_eq_top, not_or] at hω
  have key : x * popSize 1 b d t ω < familySize 1 b d t ω (0, q) ↔ others b d t q ω ≠ ⊤ ∧
      x / (1 - x) * (others b d t q ω).toNat < (family b d t q ω).toNat := by
    rw [popSize_eq, familySize_eq, ← h, ENat.toNat_add hω.1 hω.2, div_mul_eq_mul_div,
      div_lt_iff₀ (sub_pos.2 hx₁), and_iff_right hω.2]
    push_cast
    constructor <;> intro h <;> linarith
  rw [exceeds]
  by_cases hc : x * popSize 1 b d t ω < familySize 1 b d t ω (0, q)
  · rw [ite_eq_left hc, ite_eq_left (key.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt key.2 hc)]

private lemma measurableSet_fraction_lt (b d x t : ℝ) (q : List Bool) :
    MeasurableSet {ω : Noise | x * popSize 1 b d t ω < familySize 1 b d t ω (0, q)} := by
  have h : Measurable fun n : ℕ∞ ↦ (n.toNat : ℝ) := .of_discrete
  simp only [popSize_eq, familySize_eq]
  exact measurableSet_lt ((h.comp (by fun_prop)).const_mul x) (h.comp (by fun_prop))

private lemma measurable_timeLarge (b d x t : ℝ) : Measurable (timeLarge b d x t) := by
  classical
  refine Measurable.lintegral_prod_right' (f := fun y : Noise × ℝ ↦ ∑' q,
    (living b d y.2 y.1).indicator (fun q ↦
      if x * popSize 1 b d t y.1 < familySize 1 b d t y.1 (0, q) then 1 else 0) q)
    (Measurable.tsum fun q ↦ ?_)
  exact Measurable.ite (measurableSet_mem_living measurable_snd measurable_fst q)
    (Measurable.ite ((measurableSet_fraction_lt b d x t q).preimage measurable_fst)
      measurable_const measurable_const) measurable_const

private lemma tendsto_lintegral_timeLarge {b d x : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hx₀ : 0 < x)
    (hx₁ : x < 1) :
    Tendsto (fun t ↦ ∫⁻ ω, timeLarge b d x t ω ∂noiseLaw 0) atTop
      (𝓝 (ENNReal.ofReal (1 / (b * x)))) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hx : 0 < 1 - x := sub_pos.2 hx₁
  have h := tendsto_lintegral_meanLarge hd hdb (div_pos hx₀ hx)
  have hc : (1 + x / (1 - x)) / (b * (x / (1 - x))) = 1 / (b * x) := by
    field_simp
    ring
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  symm
  let G : ℝ → Noise → ℝ≥0∞ := fun s ω ↦ ∑' q, (living b d s ω).indicator
    (fun q ↦ exceeds (x / (1 - x)) (family b d (s + (t - s)) q ω) (others b d (s + (t - s)) q ω)) q
  have hG : Measurable fun y : ℝ × Noise ↦ G y.1 y.2 :=
    Measurable.tsum fun q ↦ measurable_exceeds b d _ t q
  calc ∫⁻ ω, timeLarge b d x t ω ∂noiseLaw 0 = ∫⁻ ω, (∫⁻ s in Ioc 0 t, G s ω) ∂noiseLaw 0 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_size_ne_top hd hdb ht] with ω hω
        simp only [timeLarge, ite_eq_exceeds hx₁ hω, G, add_sub_cancel]
    _ = ∫⁻ s in Ioc 0 t, (∫⁻ ω, G s ω ∂noiseLaw 0) :=
        lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun s ↦ lintegral_tsum fun q ↦
        ((measurable_exceeds b d _ t q).comp measurable_prodMk_left).aemeasurable

private lemma tendsto_lintegral_timeLarge_extinct {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (x : ℝ) :
    Tendsto (fun t ↦ ∫⁻ ω in (Persists 1 b d)ᶜ, timeLarge b d x t ω ∂noiseLaw 0) atTop (𝓝 0) := by
  have hbd : 0 < b + d := by linarith
  have hl : 0 < b - d := sub_pos.2 hdb
  have h := tendsto_lintegral_filter_of_dominated_convergence (l := atTop) (F := timeLarge b d x)
    (f := fun _ ↦ 0) (μ := (noiseLaw 0).restrict (Persists 1 b d)ᶜ)
    (fun ω ↦ ∫⁻ s in Ioi 0, (size b d s ω : ℝ≥0∞)) (.of_forall fun t ↦ measurable_timeLarge b d x t)
    (.of_forall fun t ↦ ae_of_all _ fun ω ↦ ?_) ?_
    (ae_restrict_of_forall_mem (measurableSet_persists hbd).compl fun ω hω ↦ ?_)
  · simpa using h
  · refine (lintegral_mono fun s ↦ ?_).trans (lintegral_mono_set Ioc_subset_Ioi_self)
    rw [size, encard_eq_tsum]
    refine tsum_le_tsum fun q ↦ indicator_le_indicator ?_
    split_ifs
    · exact le_rfl
    · exact zero_le
  · have h1 : ∫⁻ ω in (Persists 1 b d)ᶜ, (∫⁻ s in Ioi 0, (size b d s ω : ℝ≥0∞)) ∂noiseLaw 0 =
        ∫⁻ s in Ioi 0, (∫⁻ ω in (Persists 1 b d)ᶜ, (size b d s ω : ℝ≥0∞) ∂noiseLaw 0) :=
      lintegral_lintegral_swap (by fun_prop)
    have h2 := (exp_neg_integrableOn_Ioi 0 hl).const_mul 4
    simp only [neg_mul] at h2
    rw [h1]
    exact ((setLIntegral_mono' measurableSet_Ioi fun s hs ↦
      lintegral_size_extinct_le hd hdb (mem_Ioi.1 hs).le).trans_lt h2.lintegral_lt_top).ne
  · have hω' : ∃ n : ℕ, size b d n ω = 0 := by
      simpa [mem_persists_iff hbd] using hω
    obtain ⟨n, hn⟩ := hω'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    have h0 := size_eq_zero_of_le hbd n.cast_nonneg ht hn
    have h1 (q : List Bool) : family b d t q ω = 0 :=
      (add_eq_zero.1 ((family_add_others q ω).trans h0)).1
    simp [timeLarge, popSize_eq, familySize_eq, h0, h1]

/-! ### Mutations -/

/-- The law of the clock coordinates of `mutationNoiseLaw`. -/
private noncomputable abbrev clockLaw : Measure ClockNoise :=
  Measure.infinitePi fun _ : Cell × ℕ ↦ (volume : Measure I)

/-- The time from the birth of the cell `c` to its `j`-th mutation. -/
private noncomputable def waitingTime (ν : ℝ) (c : Cell) (j : ℕ) (ξ : ClockNoise) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), -Real.log (ξ (c, l) : ℝ) / ν

/-- The expected number of mutation times of a cell in a set `S` of ages is `ν |S ∩ [0, ∞)|`. -/
private lemma tsum_measure_waitingTime {ν : ℝ} (hν : 0 < ν) (c : Cell) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∑' j, clockLaw {ξ | waitingTime ν c j ξ ∈ S} = ENNReal.ofReal ν * volume (S ∩ Ici 0) := by
  have hν' : 0 < (⟨ν, hν.le⟩ : NNReal) := hν
  let T : ℕ → ClockNoise → ℝ := fun l ξ ↦ -Real.log (ξ (c, l) : ℝ) / ν
  have hT (l : ℕ) : HasLaw (T l) (expMeasure ((⟨ν, hν.le⟩ : NNReal) : ℝ)) clockLaw :=
    (hasLaw_negLog hν).comp
      ⟨(measurable_pi_apply (c, l)).aemeasurable, Measure.infinitePi_map_eval _ (c, l)⟩
  have hind : iIndepFun T clockLaw :=
    (iIndepFun_infinitePi (P := fun _ : Cell × ℕ ↦ (volume : Measure I))
      (X := fun _ (u : I) ↦ -Real.log (u : ℝ) / ν) fun _ ↦ measurable_negLog ν).precomp
        (Prod.mk_right_injective c)
  have hlaw (j : ℕ) : clockLaw {ξ | waitingTime ν c j ξ ∈ S} = ∫⁻ s in S, gammaPDF (j + 1) ν s := by
    have h := PoissonProcess.hasLaw_arrivalTime hν' hT hind j
    rw [← withDensity_apply _ hS]
    exact h.measure_eq hS
  have hsum (s : ℝ) : ∑' j : ℕ, gammaPDF (j + 1) ν s =
      (Ici 0).indicator (fun _ ↦ ENNReal.ofReal ν) s := by
    by_cases hs : 0 ≤ s
    · let f : ℕ → ℝ := fun j ↦ ν * (Real.exp (-(ν * s)) * (ν * s) ^ j / j.factorial)
      have h : HasSum f (ν * 1) :=
        (hasSum_one_poissonMeasure ⟨ν * s, mul_nonneg hν.le hs⟩).mul_left ν
      rw [mul_one] at h
      calc ∑' j : ℕ, gammaPDF (j + 1) ν s = ∑' j, ENNReal.ofReal (f j) := by
            refine tsum_congr fun j ↦ ?_
            rw [gammaPDF_natCast_add_one_of_nonneg j ν hs]
            congr 1
            simp only [f]
            ring
        _ = ENNReal.ofReal (∑' j, f j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) h.summable).symm
        _ = _ := by rw [h.tsum_eq, indicator_of_mem (show s ∈ Ici 0 from hs)]
    · rw [indicator_of_notMem (show s ∉ Ici 0 from hs)]
      simp [gammaPDF_of_neg (not_le.1 hs)]
  simp_rw [hlaw]
  rw [← lintegral_tsum fun _ ↦ (measurable_gammaPDF _ _).aemeasurable]
  simp_rw [hsum]
  rw [setLIntegral_indicator measurableSet_Ici, setLIntegral_const, inter_comm]

/-- The expected number of mutations of the cell `(0, p)` before time `t` is `ν` times the time it
spent alive before `t`. -/
private lemma tsum_measure_mutatedBy {b d ν : ℝ} (hbd : 0 < b + d) (hν : 0 < ν) (t : ℝ)
    (ω : Noise) (p : List Bool) :
    ∑' j, clockLaw {ξ | MutatedBy 1 b d ν t (ω, ξ) ((0, p), j)} =
      ENNReal.ofReal ν * ∫⁻ s in Ioc 0 t, (living b d s ω).indicator 1 p := by
  set B := birthTime b d ω 0 p
  set L := lifetime b d ω (0, p)
  have hB : 0 ≤ B := birthTime_nonneg hbd ω 0 p
  have hmut (j : ℕ) (ξ : ClockNoise) :
      mutationTime b d ν (ω, ξ) (0, p) j = B + waitingTime ν (0, p) j ξ := rfl
  by_cases hp : IsBorn 1 b d ω 0 p
  · let U : Set ℝ := {s | B ≤ s ∧ s ≤ t ∧ s < B + L}
    let S : Set ℝ := {a | B + a ≤ t ∧ B + a < B + L}
    have hS : MeasurableSet S := by
      measurability
    have h1 (j : ℕ) : {ξ | MutatedBy 1 b d ν t (ω, ξ) ((0, p), j)} =
        {ξ | waitingTime ν (0, p) j ξ ∈ S} := by
      ext ξ
      simp only [MutatedBy, mem_ofPred_eq, hp, true_and, hmut, S]
      rfl
    have h2 : S ∩ Ici 0 = (fun a ↦ B + a) ⁻¹' U := by
      ext a
      simp only [S, U, mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_preimage, le_add_iff_nonneg_right]
      tauto
    have h3 : ∫⁻ s in Ioc 0 t, (living b d s ω).indicator (1 : List Bool → ℝ≥0∞) p = volume U := by
      have hU : MeasurableSet {s | p ∈ living b d s ω} :=
        measurableSet_mem_living measurable_id measurable_const p
      calc _ = ∫⁻ s in Icc 0 t, {s | p ∈ living b d s ω}.indicator 1 s := by
            rw [setLIntegral_congr Ioc_ae_eq_Icc]
            rfl
        _ = volume ({s | p ∈ living b d s ω} ∩ Icc 0 t) := by
            rw [lintegral_indicator_one hU, Measure.restrict_apply hU]
        _ = volume U := by
            congr 1
            ext s
            simp only [U, living, IsAlive, BornBy, mem_inter_iff, mem_ofPred_eq, mem_Icc, hp,
              true_and]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3, h4⟩
              exact ⟨h1, h4, h2⟩
            · rintro ⟨h1, h2, h3⟩
              exact ⟨⟨h1, h3⟩, hB.trans h1, h2⟩
    simp_rw [h1]
    rw [tsum_measure_waitingTime hν _ hS, h2, measure_preimage_add, h3]
  · have h1 (j : ℕ) : {ξ | MutatedBy 1 b d ν t (ω, ξ) ((0, p), j)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ξ h ↦ hp h.1
    have h2 (s : ℝ) : p ∉ living b d s ω := fun h ↦ hp h.1.1
    simp [h1, h2]

private lemma measurableSet_mutatedBy (b d ν t : ℝ) (p : List Bool) (j : ℕ) :
    MeasurableSet {ω : MutationNoise | MutatedBy 1 b d ν t ω ((0, p), j)} := by
  have hB : Measurable fun ω : MutationNoise ↦ birthTime b d ω.1 0 p :=
    (measurable_birthTime b d p).comp measurable_fst
  have hM : Measurable fun ω : MutationNoise ↦ mutationTime b d ν ω (0, p) j :=
    hB.add (Finset.measurable_sum _ fun l _ ↦ (measurable_negLog ν).comp (by fun_prop))
  exact ((measurableSet_isBorn b d p).preimage measurable_fst).inter
    ((measurableSet_le hM measurable_const).inter
      (measurableSet_lt hM (hB.add ((measurable_lifetime b d (0, p)).comp measurable_fst))))

open scoped Classical in
private lemma aboveCount_eq (b d ν t x : ℝ) (ω : MutationNoise) :
    aboveCount 1 b d ν t x ω = ∑' p, ∑' j,
      if x * popSize 1 b d t ω.1 < familySize 1 b d t ω.1 (0, p) then
        {ω | MutatedBy 1 b d ν t ω ((0, p), j)}.indicator 1 ω else 0 := by
  rw [aboveCount, tsum_prod', tsum_prod', tsum_eq_single 0 fun i hi ↦ ?_]
  · refine tsum_congr fun p ↦ tsum_congr fun j ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp_all
  · refine tsum_eq_zero_iff.2 fun p ↦ tsum_eq_zero_iff.2 fun j ↦ indicator_of_notMem ?_ _
    exact fun h ↦ hi (Nat.lt_one_iff.1 (isBorn_lt h.1.1))

private lemma measurable_aboveCount (b d ν x t : ℝ) :
    Measurable fun ω ↦ aboveCount 1 b d ν t x ω := by
  classical
  simp_rw [aboveCount_eq]
  exact Measurable.tsum fun p ↦ Measurable.tsum fun j ↦ Measurable.ite
    ((measurableSet_fraction_lt b d x t p).preimage measurable_fst)
    (measurable_one.indicator (measurableSet_mutatedBy b d ν t p j)) measurable_const

private lemma lintegral_aboveCount {b d ν x t : ℝ} (hbd : 0 < b + d) (hν : 0 < ν) (ω : Noise) :
    ∫⁻ ξ, aboveCount 1 b d ν t x (ω, ξ) ∂clockLaw = ENNReal.ofReal ν * timeLarge b d x t ω := by
  classical
  have hm (p : List Bool) (j : ℕ) : MeasurableSet {ξ | MutatedBy 1 b d ν t (ω, ξ) ((0, p), j)} :=
    measurable_prodMk_left (measurableSet_mutatedBy b d ν t p j)
  have hterm (p : List Bool) (j : ℕ) : ∫⁻ ξ,
      (if x * popSize 1 b d t ω < familySize 1 b d t ω (0, p) then
        {ω | MutatedBy 1 b d ν t ω ((0, p), j)}.indicator 1 (ω, ξ) else 0) ∂clockLaw =
      if x * popSize 1 b d t ω < familySize 1 b d t ω (0, p) then
        clockLaw {ξ | MutatedBy 1 b d ν t (ω, ξ) ((0, p), j)} else 0 := by
    split_ifs
    · exact lintegral_indicator_one (hm p j)
    · simp
  have hmeas (p : List Bool) (j : ℕ) : Measurable fun ξ ↦
      if x * popSize 1 b d t ω < familySize 1 b d t ω (0, p) then
        {ω | MutatedBy 1 b d ν t ω ((0, p), j)}.indicator (1 : MutationNoise → ℝ≥0∞) (ω, ξ)
      else 0 := by
    split_ifs
    · exact (measurable_one.indicator (measurableSet_mutatedBy b d ν t p j)).comp
        measurable_prodMk_left
    · exact measurable_const
  have htime : timeLarge b d x t ω = ∑' p,
      if x * popSize 1 b d t ω < familySize 1 b d t ω (0, p) then
        ∫⁻ s in Ioc 0 t, (living b d s ω).indicator 1 p else 0 := by
    rw [timeLarge, lintegral_tsum fun p ↦ ?_]
    · refine tsum_congr fun p ↦ ?_
      split_ifs with h <;> simp [indicator_apply, h]
    · exact (Measurable.ite (measurableSet_mem_living measurable_id measurable_const p)
        measurable_const measurable_const).aemeasurable
  simp_rw [aboveCount_eq]
  rw [lintegral_tsum fun p ↦ (Measurable.tsum (hmeas p)).aemeasurable, htime,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [lintegral_tsum fun j ↦ (hmeas p j).aemeasurable]
  simp_rw [hterm]
  split_ifs
  · exact tsum_measure_mutatedBy hbd hν t ω p
  · simp

/-- **Population site frequency spectrum (Theorem 1).** For the process started from one cell
with division rate `b` and death rate `d`, `0 ≤ d < b`, and neutral mutations at rate `ν > 0`,
under `mutationNoiseLaw` conditioned on persistence of the cell tree, and for `0 < x < 1`: the
expected number `F_t(x)` of mutations carried at time `t` by more than a fraction `x` of the
cells (`aboveCount 1 b d ν t x`) tends to `ν / ((b - d) x)` as `t → ∞`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (1) and
Theorem 1 (`F(x) = ν / (γ x)`, time measured so that `a₀ = b = 1`, `γ = λ₀ = b - d`), and its
proof in Section 2. -/
public theorem tendsto_lintegral_aboveCount {b d ν x : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hν : 0 < ν) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun t ↦ ∫⁻ ω, aboveCount 1 b d ν t x ω
        ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d]))
      atTop (𝓝 (ENNReal.ofReal (ν / ((b - d) * x)))) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hbd : 0 < b + d := by linarith
  have hS := measurableSet_persists hbd
  have hp : 0 < 1 - d / b := sub_pos.2 ((div_lt_one hb).2 hdb)
  have hpre : (Prod.fst ⁻¹' Persists 1 b d : Set MutationNoise) = Persists 1 b d ×ˢ univ := by
    ext
    simp
  have h1 (t : ℝ) : ∫⁻ ω, aboveCount 1 b d ν t x ω
      ∂(mutationNoiseLaw[|Prod.fst ⁻¹' Persists 1 b d]) =
        (ENNReal.ofReal (1 - d / b))⁻¹ *
          (ENNReal.ofReal ν * ∫⁻ ω in Persists 1 b d, timeLarge b d x t ω ∂noiseLaw 0) := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mutationNoiseLaw, hpre,
      Measure.prod_prod, measure_univ, mul_one, measure_persists hd hdb, ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod _ (measurable_aboveCount b d ν x t).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [lintegral_aboveCount hbd hν]
  have h2 : Tendsto (fun t ↦ ∫⁻ ω in Persists 1 b d, timeLarge b d x t ω ∂noiseLaw 0) atTop
      (𝓝 (ENNReal.ofReal (1 / (b * x)))) := by
    have h3 := ENNReal.Tendsto.sub (tendsto_lintegral_timeLarge hd hdb hx₀ hx₁)
      (tendsto_lintegral_timeLarge_extinct hd hdb x) (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [(tendsto_lintegral_timeLarge_extinct hd hdb x).eventually_lt_const
      ENNReal.zero_lt_top] with t ht
    exact (ENNReal.eq_sub_of_add_eq ht.ne (lintegral_add_compl _ hS)).symm
  simp_rw [h1]
  have h4 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (1 - d / b))⁻¹)
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ν) h2 (Or.inr ENNReal.ofReal_ne_top))
    (Or.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp).ne'))
  convert h4 using 2
  rw [← ENNReal.ofReal_mul hν.le, ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le)]
  congr 1
  have : b - d ≠ 0 := (sub_pos.2 hdb).ne'
  field_simp

end WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted
