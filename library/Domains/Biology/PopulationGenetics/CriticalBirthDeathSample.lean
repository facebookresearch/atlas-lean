/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.List.Forall2

/-!
# Coalescent point process of a sampled critical birth–death tree

The conditional node-depth law and its identification with the fully sampled genealogy
are stated in `nodeDepths_iid` (Achaz–Delaporte–Lambert, Theorem 2.1 and Remark 2.2).
The proof computes the probabilities of ordered depth rectangles from the recursion at the
root, then conditions on the sample count.
-/

@[expose] public section

namespace WantedExt.Biology.CriticalBirthDeathSampleWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Noise space with three unit-interval coordinates at each vertex: an event clock,
a birth/death choice and a sampling mark. Vertices use the binary-heap enumeration rooted at `0`.
Independence and uniform distributions are supplied by `noiseLaw`. -/
abbrev BirthDeathNoise := (ℕ × Fin 3) → unitInterval

/-- The infinite product of unit-interval volume measures for all vertex coordinates.
This is the probability measure supplying independent uniforms to the tree construction. -/
noncomputable def noiseLaw : Measure BirthDeathNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 3 => (volume : Measure unitInterval))

/-- Combine optional ordered lists of consecutive divergence depths. An empty sampled
genealogy is `none`; `some H` represents `H.length + 1` sampled leaves. A missing daughter list
is omitted; when both lists are present, insert `h` between them. -/
def joinGenealogies (h : ℝ) : Option (List ℝ) → Option (List ℝ) → Option (List ℝ)
  | none, right => right
  | left, none => left
  | some left, some right => some (left ++ [h] ++ right)

/-- Generation-truncated sampled genealogy. For `r > 0`, `0 ≤ q ≤ 1` and `h ≥ 0`, the
source interpretation is a critical birth–death tree observed for time `h`, with independent
Bernoulli-`q` sampling of its extant leaves. A clock has exponential rate `2 * r`, the event is
birth/death with equal probability, and a birth creates independent ordered daughter branches.
At depth cutoff `0`, unresolved branches are omitted. The real logarithm and division remain
totalized on endpoint noise and outside the source parameter domain. -/
noncomputable def truncatedGenealogy (u : BirthDeathNoise) (r q : ℝ) :
    ℕ → ℕ → ℝ → Option (List ℝ)
  | 0, _, _ => none
  | d + 1, a, h =>
      let lifetime := -Real.log (u (a, 0) : ℝ) / (2 * r)
      if h < lifetime then
        if (u (a, 2) : ℝ) < q then some [] else none
      else if (u (a, 1) : ℝ) < 1 / 2 then
        joinGenealogies (h - lifetime)
          (truncatedGenealogy u r q d (2 * a + 1) (h - lifetime))
          (truncatedGenealogy u r q d (2 * a + 2) (h - lifetime))
      else none

/-- The eventual stabilized value of `truncatedGenealogy u r q d 0 h` as the generation
cutoff `d` increases, if it exists; otherwise `none`. This specifies the value on noise without
an eventual genealogy. The source uses `r > 0`, `0 ≤ q ≤ 1` and `h ≥ 0`; the definition retains
its totalized value for all real inputs. -/
noncomputable def genealogy (r q h : ℝ) (u : BirthDeathNoise) : Option (List ℝ) := by
  classical
  exact if hs : ∃ g, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedGenealogy u r q d 0 h = g then
    hs.choose else none

/-- Count leaves in an optional sampled-genealogy representation: `none` gives `0`,
and `some H` gives `H.length + 1`. -/
def sampleCount : Option (List ℝ) → ℕ
  | none => 0
  | some H => H.length + 1

/-- The measure `noiseLaw` conditioned on the event that `sampleCount (genealogy r q h u)`
equals `n`. Under the source parameters and positive event mass, this is the birth–death law
conditioned on exactly `n` sampled extant individuals. Conditioning on a zero-mass event gives
the zero measure, as specified by the conditional-measure API. -/
noncomputable def conditionedLaw (r q h : ℝ) (n : ℕ) : Measure BirthDeathNoise :=
  noiseLaw[|{u | sampleCount (genealogy r q h u) = n}]

/-- The `i.val` entry of the sampled genealogy's depth list, with default `0`, divided
by `N`. On the event of sample size `n ≥ 1`, `i : Fin (n - 1)` indexes the consecutive leaves
`i.val + 1` and `i.val + 2`; for `N > 0` the division rescales time. List defaults off that event
and real division at `N = 0` are totalized. -/
noncomputable def nodeDepths (r q h N : ℝ) (n : ℕ) (u : BirthDeathNoise) :
    Fin (n - 1) → ℝ :=
  fun i => ((genealogy r q h u).getD []).getD i.val 0 / N

/-- The measure with density `p / (1 + p * x)^2 * (1 + p * t) / (p * t)` on `(0,t)`.
For `p > 0` and `t > 0`, this is the fixed-origin probability law of a node depth. Outside that
parameter domain the definition still uses real division, `ENNReal.ofReal` and the open-interval
indicator; no probability-law interpretation is asserted there. -/
noncomputable def nodeDepthLaw (p t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => if x ∈ Set.Ioo 0 t then
    ENNReal.ofReal (p / (1 + p * x) ^ 2 * ((1 + p * t) / (p * t))) else 0)

section Helpers

open Set
open scoped ENNReal

private abbrev GenealogyCode := ℕ × (ℕ → ℝ)

private instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

private def encode (g : Option (List ℝ)) : GenealogyCode :=
  (sampleCount g, fun i => (g.getD []).getD i 0)

private lemma encode_injective : Function.Injective encode := by
  intro g k h
  cases g with
  | none =>
    cases k with
    | none => rfl
    | some ys => simpa [encode, sampleCount] using congrArg Prod.fst h
  | some xs =>
    cases k with
    | none => simpa [encode, sampleCount] using congrArg Prod.fst h
    | some ys =>
      congr 1
      refine List.ext_getElem (by simpa [encode, sampleCount] using congrArg Prod.fst h) ?_
      intro i hx hy
      have hi := congrArg (fun c : GenealogyCode => c.2 i) h
      simpa [encode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hx, hy] using hi

private def joinCode (z : ℝ) (a b : GenealogyCode) : GenealogyCode :=
  if a.1 = 0 then b else if b.1 = 0 then a else
    (a.1 + b.1, fun i => if i < a.1 - 1 then a.2 i else
      if i = a.1 - 1 then z else b.2 (i - a.1))

private lemma encode_join (z : ℝ) (g k : Option (List ℝ)) :
    encode (joinGenealogies z g k) = joinCode z (encode g) (encode k) := by
  cases g <;> cases k <;> simp only [joinGenealogies, encode, sampleCount, joinCode,
    Nat.succ_ne_zero, ↓reduceIte, Option.getD_some]
  rename_i xs ys
  rw [List.append_assoc]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  refine Prod.ext (by omega) (funext fun i => ?_)
  dsimp
  by_cases hi : i < xs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_gt hi)]
    by_cases he : i = xs.length
    · subst i
      simp
    · have hdiff : i - xs.length = (i - (xs.length + 1)) + 1 := by omega
      simp [hdiff, hi, he, List.getD_eq_getElem?_getD]

private lemma measurable_joinCode {α : Type*} [MeasurableSpace α] {z : α → ℝ}
    {a b : α → GenealogyCode} (hz : Measurable z) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => joinCode (z x) (a x) (b x) := by
  unfold joinCode
  refine Measurable.ite (measurableSet_eq_fun ha.fst measurable_const) hb ?_
  refine Measurable.ite (measurableSet_eq_fun hb.fst measurable_const) ha ?_
  refine (ha.fst.add hb.fst).prodMk (Measurable.of_eval fun i => ?_)
  have hsub : Measurable fun x => (a x).1 - 1 := by fun_prop
  refine Measurable.ite (measurableSet_lt measurable_const hsub)
    ((measurable_pi_apply i).comp ha.snd) ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_const hsub) hz ?_
  have he : Measurable fun p : ℕ × (ℕ → ℝ) => p.2 p.1 :=
    measurable_from_prod_countable_right measurable_pi_apply
  exact he.comp ((measurable_const.sub ha.fst).prodMk hb.snd)

private noncomputable def clock (r : ℝ) (v : unitInterval) : ℝ :=
  -Real.log (v : ℝ) / (2 * r)

private lemma measurable_clock (r : ℝ) : Measurable (clock r) := by
  unfold clock
  fun_prop

private lemma clock_nonneg {r : ℝ} (hr : 0 < r) (v : unitInterval) :
    0 ≤ clock r v :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos v.2.1 v.2.2)) (by positivity)

private lemma map_clock {r : ℝ} (hr : 0 < r) :
    (volume : Measure unitInterval).map (clock r) = expMeasure (2 * r) := by
  have hrate : 0 < 2 * r := by positivity
  let _ := isProbabilityMeasure_expMeasure hrate
  let _ := (Measure.isProbabilityMeasure_map_iff (measurable_clock r).aemeasurable
    (μ := (volume : Measure unitInterval))).mpr inferInstance
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_clock r) measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hrate]
  by_cases hx : 0 ≤ x
  · let v : unitInterval := ⟨Real.exp (-(2 * r * x)), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate.le hx))⟩
    rw [ite_eq_left hx, ← unitInterval.volume_Ici v]
    apply measure_congr
    filter_upwards [(volume : Measure unitInterval).ae_ne 0] with w hw
    have hwpos : 0 < (w : ℝ) := lt_of_le_of_ne w.2.1 (fun h => hw (Subtype.ext h.symm))
    simp only [mem_preimage, mem_Iic, mem_Ici, clock]
    change (-Real.log (w : ℝ) / (2 * r) ≤ x) ↔ Real.exp (-(2 * r * x)) ≤ (w : ℝ)
    rw [div_le_iff₀ hrate, ← Real.le_log_iff_exp_le hwpos]
    constructor <;> intro h <;> linarith
  · rw [ite_eq_right hx, ENNReal.ofReal_zero]
    have he : clock r ⁻¹' Iic x = ∅ := by
      ext w
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun hw => hx ((clock_nonneg hr w).trans hw)
    simp [he]

/-! ### Heap reindexing and the independent root variables -/

private def heapIndex : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * heapIndex w + if b then 2 else 1

private lemma heapIndex_injective : Function.Injective heapIndex := by
  intro v
  induction v with
  | nil =>
    intro w h
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [heapIndex] at h
  | cons a v ih =>
    intro w h
    cases w with
    | nil => cases a <;> simp [heapIndex] at h
    | cons b w =>
      cases a <;> cases b <;> simp only [heapIndex, Bool.false_eq_true, ↓reduceIte] at h
      · rw [ih (by omega : heapIndex v = heapIndex w)]
      · omega
      · omega
      · rw [ih (by omega : heapIndex v = heapIndex w)]

private lemma heapIndex_surjective : Function.Surjective heapIndex := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨[], hn.symm⟩
    · let k := (n - 1) / 2
      obtain ⟨w, hw⟩ := ih k (by dsimp [k]; omega)
      by_cases he : n = 2 * k + 1
      · exact ⟨false :: w, by simp [heapIndex, hw, he]⟩
      · exact ⟨true :: w, by simp only [heapIndex, ↓reduceIte, hw]; dsimp [k] at *; omega⟩

private noncomputable def heapEquiv : List Bool ≃ ℕ :=
  Equiv.ofBijective heapIndex ⟨heapIndex_injective, heapIndex_surjective⟩

private noncomputable def daughterIndex (b : Bool) (a : ℕ) : ℕ :=
  heapIndex (heapEquiv.symm a ++ [b])

private lemma daughterIndex_zero (b : Bool) :
    daughterIndex b 0 = if b then 2 else 1 := by
  have hn : heapEquiv.symm 0 = [] := heapEquiv.symm_apply_apply []
  simp [daughterIndex, hn, heapIndex]

private lemma daughterIndex_child (b c : Bool) (a : ℕ) :
    daughterIndex b (2 * a + if c then 2 else 1) =
      2 * daughterIndex b a + if c then 2 else 1 := by
  have hn : heapEquiv.symm (2 * a + if c then 2 else 1) = c :: heapEquiv.symm a := by
    have he : heapIndex (heapEquiv.symm a) = a := heapEquiv.apply_symm_apply a
    apply heapEquiv.injective
    rw [Equiv.apply_symm_apply]
    change _ = heapIndex (c :: heapEquiv.symm a)
    rw [heapIndex, he]
  simp only [daughterIndex, hn, List.cons_append, heapIndex]

private noncomputable def daughterNoise (b : Bool) (u : BirthDeathNoise) : BirthDeathNoise :=
  fun i => u (daughterIndex b i.1, i.2)

private lemma truncated_daughter (b : Bool) (u : BirthDeathNoise) (r q : ℝ)
    (d a : ℕ) (h : ℝ) :
    truncatedGenealogy (daughterNoise b u) r q d a h =
      truncatedGenealogy u r q d (daughterIndex b a) h := by
  induction d generalizing a h with
  | zero => rfl
  | succ d ih =>
    have hleft := daughterIndex_child b false a
    have hright := daughterIndex_child b true a
    simp only [Bool.false_eq_true, ↓reduceIte] at hleft hright
    simp only [truncatedGenealogy, daughterNoise, ih, hleft, hright]
    rfl

private lemma map_reindex {ι κ : Type*} {f : κ → ι} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)).map
      (fun u i => u (f i)) = Measure.infinitePi fun _ : κ => volume :=
  Measure.map_infinitePi_infinitePi_of_inj hf

private lemma indep_reindex {ι κ η : Type*} (f : κ → ι) (g : η → ι)
    (hfg : Disjoint (range f) (range g)) :
    IndepFun (fun u i => u (f i)) (fun u j => u (g j))
      (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)) := by
  have hi : iIndepFun (fun i (u : ι → unitInterval) => u i)
      (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)) :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  exact (hi.indepFun_set _ _ hfg measurable_pi_apply).comp
    (Measurable.of_eval fun i => measurable_pi_apply ⟨f i, mem_range_self i⟩)
    (Measurable.of_eval fun j => measurable_pi_apply ⟨g j, mem_range_self j⟩)

private lemma map_reindex_pair {ι κ η : Type*} {f : κ → ι} {g : η → ι}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (range f) (range g)) :
    (Measure.infinitePi fun _ : ι => (volume : Measure unitInterval)).map
      (fun u => ((fun i => u (f i)), (fun j => u (g j)))) =
      (Measure.infinitePi fun _ : κ => (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : η => (volume : Measure unitInterval)) := by
  have hmf : Measurable fun (u : ι → unitInterval) i => u (f i) :=
    Measurable.of_eval fun i => measurable_pi_apply (f i)
  have hmg : Measurable fun (u : ι → unitInterval) j => u (g j) :=
    Measurable.of_eval fun j => measurable_pi_apply (g j)
  rw [(indep_reindex f g hfg).map_prod_eq_prod_map_map hmf.aemeasurable hmg.aemeasurable]
  rw [map_reindex hf, map_reindex hg]

private noncomputable def daughterCoordinate (b : Bool) (i : ℕ × Fin 3) : ℕ × Fin 3 :=
  (daughterIndex b i.1, i.2)

private lemma daughterCoordinate_injective :
    Function.Injective (fun z : Bool × (ℕ × Fin 3) => daughterCoordinate z.1 z.2) := by
  rintro ⟨b, i, j⟩ ⟨c, k, l⟩ h
  obtain ⟨hi, hj⟩ := Prod.mk.inj h
  have hwords := heapIndex_injective hi
  have hrev := congrArg List.reverse hwords
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq]
    at hrev
  obtain ⟨rfl, he⟩ := hrev
  have hik := heapEquiv.symm.injective (List.reverse_inj.mp he)
  change j = l at hj
  subst k
  subst l
  rfl

private lemma daughterIndex_ne_zero (b : Bool) (a : ℕ) : daughterIndex b a ≠ 0 := by
  intro h
  have he : heapEquiv.symm a ++ [b] = [] :=
    heapIndex_injective (show heapIndex (heapEquiv.symm a ++ [b]) = heapIndex [] from h)
  simp at he

private lemma measurable_daughterNoise (b : Bool) : Measurable (daughterNoise b) :=
  Measurable.of_eval fun i => measurable_pi_apply (daughterCoordinate b i)

private lemma map_daughterPair :
    noiseLaw.map (fun u => (daughterNoise false u, daughterNoise true u)) =
      noiseLaw.prod noiseLaw := by
  apply map_reindex_pair
  · exact fun i j h => congrArg Prod.snd (daughterCoordinate_injective (a₁ := (false, i))
      (a₂ := (false, j))
      (show daughterCoordinate false i = daughterCoordinate false j from h))
  · exact fun i j h => congrArg Prod.snd (daughterCoordinate_injective (a₁ := (true, i))
      (a₂ := (true, j))
      (show daughterCoordinate true i = daughterCoordinate true j from h))
  · rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have he := daughterCoordinate_injective (a₁ := (true, j)) (a₂ := (false, i))
      (show daughterCoordinate true j = daughterCoordinate false i from hj)
    exact Bool.noConfusion (congrArg Prod.fst he)

private lemma map_root_daughterPair :
    noiseLaw.map (fun u => ((fun j : Fin 3 => u (0, j)),
      (daughterNoise false u, daughterNoise true u))) =
      (Measure.pi (fun _ : Fin 3 => (volume : Measure unitInterval))).prod
        (noiseLaw.prod noiseLaw) := by
  let F (u : BirthDeathNoise) : (Fin 3 → unitInterval) :=
    fun j => u (0, j)
  let G (u : BirthDeathNoise) (z : Bool × (ℕ × Fin 3)) : unitInterval :=
    u (daughterCoordinate z.1 z.2)
  let P (v : (Bool × (ℕ × Fin 3)) → unitInterval) : BirthDeathNoise × BirthDeathNoise :=
    (fun i => v (false, i), fun i => v (true, i))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hP : Measurable P := by unfold P; fun_prop
  have hind : IndepFun F G noiseLaw := by
    apply indep_reindex
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨⟨b, a, j⟩, h⟩
    exact daughterIndex_ne_zero b a (congrArg Prod.fst h)
  have hFG := (hind.comp measurable_id hP).map_prod_eq_prod_map_map
    hF.aemeasurable (hP.comp hG).aemeasurable
  change noiseLaw.map (fun u => (F u, (P ∘ G) u)) = _
  rw [hFG]
  change (noiseLaw.map F).prod
    (noiseLaw.map (fun u => (daughterNoise false u, daughterNoise true u))) = _
  rw [map_daughterPair]
  have hFmap : noiseLaw.map F =
      Measure.infinitePi (fun _ : Fin 3 => (volume : Measure unitInterval)) :=
    map_reindex (f := fun j : Fin 3 => (0, j)) (fun _ _ h => congrArg Prod.snd h)
  rw [hFmap, Measure.infinitePi_eq_pi]

private def birthMark : Set unitInterval := {v | (v : ℝ) < 1 / 2}

private def sampleMark (q : ℝ) : Set unitInterval := {v | (v : ℝ) < q}

private noncomputable instance (v : unitInterval) : Decidable (v ∈ birthMark) :=
  inferInstanceAs (Decidable ((v : ℝ) < 1 / 2))

private noncomputable instance (q : ℝ) (v : unitInterval) : Decidable (v ∈ sampleMark q) :=
  inferInstanceAs (Decidable ((v : ℝ) < q))

private lemma measurableSet_sampleMark (q : ℝ) : MeasurableSet (sampleMark q) :=
  measurableSet_lt measurable_subtype_coe measurable_const

private lemma measure_sampleMark {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    volume (sampleMark q) = ENNReal.ofReal q :=
  unitInterval.volume_Iio ⟨q, hq, hq'⟩

private lemma measurableSet_birthMark : MeasurableSet birthMark :=
  measurableSet_sampleMark _

private lemma measure_birthMark : volume birthMark = 1 / 2 := by
  change volume (sampleMark (1 / 2)) = _
  rw [measure_sampleMark (by norm_num) (by norm_num)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private def rootMarks (v : Fin 3 → unitInterval) :
    unitInterval × (unitInterval × unitInterval) :=
  (v 0, v 1, v 2)

private lemma measurable_rootMarks : Measurable rootMarks := by
  unfold rootMarks
  fun_prop

private lemma map_rootMarks :
    (Measure.pi (fun _ : Fin 3 => (volume : Measure unitInterval))).map rootMarks =
      (volume : Measure unitInterval).prod (volume.prod volume) := by
  apply Measure.ext_prod₃
  intro s t v hs ht hv
  rw [Measure.map_apply measurable_rootMarks (hs.prod (ht.prod hv))]
  have he : rootMarks ⁻¹' (s ×ˢ t ×ˢ v) = univ.pi (Fin.cons s (Fin.cons t (fun _ => v))) := by
    ext x
    simp [rootMarks, Fin.forall_fin_succ]
  rw [he, Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  rw [Measure.prod_prod, Measure.prod_prod]
  rfl

private abbrev RootData := ℝ × (unitInterval × unitInterval) ×
    (BirthDeathNoise × BirthDeathNoise)

private noncomputable def rootData (r : ℝ) (u : BirthDeathNoise) : RootData :=
  (clock r (u (0, 0)), (u (0, 1), u (0, 2)), daughterNoise false u, daughterNoise true u)

private lemma measurable_rootData (r : ℝ) : Measurable (rootData r) := by
  exact ((measurable_clock r).comp (measurable_pi_apply (0, 0))).prodMk
    (((measurable_pi_apply (0, 1)).prodMk (measurable_pi_apply (0, 2))).prodMk
      ((measurable_daughterNoise false).prodMk (measurable_daughterNoise true)))

private lemma map_rootData {r : ℝ} (hr : 0 < r) :
    noiseLaw.map (rootData r) = (expMeasure (2 * r)).prod
      (((volume : Measure unitInterval).prod volume).prod (noiseLaw.prod noiseLaw)) := by
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2 * r by positivity)
  let R : (Fin 3 → unitInterval) → ℝ × (unitInterval × unitInterval) :=
    Prod.map (clock r) id ∘ rootMarks
  let D (u : BirthDeathNoise) := ((fun j : Fin 3 => u (0, j)),
    (daughterNoise false u, daughterNoise true u))
  have hR : Measurable R :=
    ((measurable_clock r).prodMap measurable_id).comp measurable_rootMarks
  have hD : Measurable D := (Measurable.of_eval fun j => measurable_pi_apply (0, j)).prodMk
    ((measurable_daughterNoise false).prodMk (measurable_daughterNoise true))
  have he : (Measure.pi (fun _ : Fin 3 => (volume : Measure unitInterval))).map R =
      (expMeasure (2 * r)).prod ((volume : Measure unitInterval).prod volume) := by
    unfold R
    rw [← Measure.map_map ((measurable_clock r).prodMap measurable_id) measurable_rootMarks,
      map_rootMarks, ← Measure.map_prod_map _ _ (measurable_clock r) measurable_id,
      map_clock hr, Measure.map_id]
  change noiseLaw.map (MeasurableEquiv.prodAssoc ∘ Prod.map R id ∘ D) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hR.prodMap measurable_id).comp hD),
    ← Measure.map_map (hR.prodMap measurable_id) hD]
  change Measure.map MeasurableEquiv.prodAssoc
    (Measure.map (Prod.map R id) (noiseLaw.map
      (fun u => ((fun j : Fin 3 => u (0, j)), (daughterNoise false u, daughterNoise true u))))) = _
  rw [map_root_daughterPair, ← Measure.map_prod_map _ _ hR measurable_id,
    Measure.map_id, he, Measure.prodAssoc_prod]

private lemma expMeasure_Iic {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    expMeasure (2 * r) (Iic h) = ENNReal.ofReal (1 - Real.exp (-(2 * r * h))) := by
  have hrate : 0 < 2 * r := by positivity
  let _ := isProbabilityMeasure_expMeasure hrate
  rw [← ofReal_cdf, cdf_expMeasure_eq hrate, ite_eq_left hh]

/-! ### Stabilization of generation truncation -/

private def unresolved (r H : ℝ) : ℕ → Set BirthDeathNoise
  | 0 => univ
  | d + 1 => {u | clock r (u (0, 0)) ≤ H ∧ u (0, 1) ∈ birthMark ∧
      (daughterNoise false u ∈ unresolved r H d ∨
        daughterNoise true u ∈ unresolved r H d)}

private lemma measurableSet_unresolved (r H : ℝ) (d : ℕ) :
    MeasurableSet (unresolved r H d) := by
  induction d with
  | zero => exact MeasurableSet.univ
  | succ d ih =>
    exact (measurableSet_Iic.preimage ((measurable_clock r).comp
      (measurable_pi_apply (0, 0)))).inter
        ((measurableSet_birthMark.preimage (measurable_pi_apply (0, 1))).inter
          ((ih.preimage (measurable_daughterNoise false)).union
            (ih.preimage (measurable_daughterNoise true))))

private lemma measure_unresolved_le {r H : ℝ} (hr : 0 < r) (d : ℕ) :
    noiseLaw (unresolved r H d) ≤ (expMeasure (2 * r) (Iic H)) ^ d := by
  induction d with
  | zero => simp [unresolved]
  | succ d ih =>
    let U := unresolved r H d
    let B := U ×ˢ (univ : Set BirthDeathNoise) ∪ (univ : Set BirthDeathNoise) ×ˢ U
    have hU : MeasurableSet U := measurableSet_unresolved r H d
    have hB : MeasurableSet B := (hU.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod hU)
    have hpre : unresolved r H (d + 1) =
        rootData r ⁻¹' (Iic H ×ˢ (birthMark ×ˢ univ) ×ˢ B) := by
      ext u
      simp [unresolved, rootData, B, U, and_or_left]
    have hsum : (noiseLaw.prod noiseLaw) B ≤ noiseLaw U + noiseLaw U := by
      simpa [B, Measure.prod_prod] using
        (measure_union_le (μ := noiseLaw.prod noiseLaw)
          (U ×ˢ (univ : Set BirthDeathNoise)) ((univ : Set BirthDeathNoise) ×ˢ U))
    rw [hpre, ← Measure.map_apply (measurable_rootData r)
      (measurableSet_Iic.prod ((measurableSet_birthMark.prod MeasurableSet.univ).prod hB)),
      map_rootData hr]
    simp only [Measure.prod_prod, measure_univ, measure_birthMark, mul_one]
    calc
      _ ≤ expMeasure (2 * r) (Iic H) * (1 / 2 * (noiseLaw U + noiseLaw U)) :=
        by gcongr
      _ = expMeasure (2 * r) (Iic H) * noiseLaw U := by
        rw [← two_mul, ← mul_assoc (1 / 2 : ℝ≥0∞)]
        rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := by rw [pow_succ']; gcongr

private lemma ae_resolved {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H) :
    ∀ᵐ u ∂noiseLaw, ∃ d, u ∉ unresolved r H d := by
  rw [ae_iff]
  have hset : {u | ¬ ∃ d, u ∉ unresolved r H d} = ⋂ d, unresolved r H d := by
    ext u
    simp
  rw [hset]
  apply le_antisymm _ bot_le
  have hp : expMeasure (2 * r) (Iic H) < 1 := by
    rw [expMeasure_Iic hr hH, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2
      (sub_lt_self _ (Real.exp_pos _))
  exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
    (Filter.Eventually.of_forall fun d =>
      (measure_mono (iInter_subset (unresolved r H) d)).trans (measure_unresolved_le hr d))

private lemma measurable_truncated {α : Type*} [MeasurableSpace α] {u : α → BirthDeathNoise}
    (hu : Measurable u) {r q : ℝ} (d a : ℕ) {h : α → ℝ} (hh : Measurable h) :
    Measurable fun x => encode (truncatedGenealogy (u x) r q d a (h x)) := by
  induction d generalizing a h with
  | zero =>
    simp only [truncatedGenealogy]
    exact measurable_const
  | succ d ih =>
    have heval (i : Fin 3) : Measurable fun x => u x (a, i) :=
      (measurable_pi_apply (a, i)).comp hu
    have hl := (measurable_clock r).comp (heval 0)
    have hs := hh.sub hl
    simp only [truncatedGenealogy, apply_ite encode, encode_join]
    exact Measurable.ite (measurableSet_lt hh hl)
      (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (heval 2)) measurable_const)
        measurable_const measurable_const)
      (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (heval 1)) measurable_const)
        (measurable_joinCode hs (ih _ hs) (ih _ hs)) measurable_const)

private noncomputable def eventualGenealogy (f : ℕ → Option (List ℝ)) : Option (List ℝ) := by
  classical
  exact if h : ∃ g, ∃ D : ℕ, ∀ d ≥ D, f d = g then h.choose else none

private lemma eventualGenealogy_eq {f : ℕ → Option (List ℝ)} {g : Option (List ℝ)}
    {D : ℕ} (hf : ∀ d ≥ D, f d = g) : eventualGenealogy f = g := by
  classical
  have he : ∃ k, ∃ i : ℕ, ∀ d ≥ i, f d = k := ⟨g, D, hf⟩
  unfold eventualGenealogy
  rw [dite_eq_left he]
  obtain ⟨i, hi⟩ := he.choose_spec
  exact (hi (max D i) (le_max_right _ _)).symm.trans (hf (max D i) (le_max_left _ _))

private lemma truncated_root (u : BirthDeathNoise) (r q h : ℝ) (d : ℕ) :
    truncatedGenealogy u r q (d + 1) 0 h =
      if h < clock r (u (0, 0)) then
        if u (0, 2) ∈ sampleMark q then some [] else none
      else if u (0, 1) ∈ birthMark then
        joinGenealogies (h - clock r (u (0, 0)))
          (truncatedGenealogy (daughterNoise false u) r q d 0 (h - clock r (u (0, 0))))
          (truncatedGenealogy (daughterNoise true u) r q d 0 (h - clock r (u (0, 0))))
      else none := by
  rw [truncatedGenealogy]
  simp only [truncated_daughter, daughterIndex_zero, Bool.false_eq_true, ↓reduceIte]
  rfl

private lemma truncated_stable {r H : ℝ} (hr : 0 < r) {d : ℕ} {u : BirthDeathNoise}
    (hu : u ∉ unresolved r H d) (q : ℝ) {h : ℝ} (hh : h ≤ H) :
    ∀ e ≥ d, truncatedGenealogy u r q e 0 h = truncatedGenealogy u r q d 0 h := by
  induction d generalizing u h with
  | zero => exact (hu trivial).elim
  | succ d ih =>
    intro e he
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [truncated_root, truncated_root]
    by_cases hl : h < clock r (u (0, 0))
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
      by_cases hb : u (0, 1) ∈ birthMark
      swap
      · rw [ite_eq_right hb, ite_eq_right hb]
      have hun := fun hd =>
        hu ⟨(le_of_not_gt hl).trans hh, hb, hd⟩
      have hsub : h - clock r (u (0, 0)) ≤ H :=
        (sub_le_self _ (clock_nonneg hr _)).trans hh
      rw [ite_eq_left hb, ite_eq_left hb, ih (fun ha => hun (Or.inl ha)) hsub e (by omega),
        ih (fun ha => hun (Or.inr ha)) hsub e (by omega)]

private lemma genealogy_root_ae {r q h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    ∀ᵐ u ∂noiseLaw, genealogy r q h u =
      if h < clock r (u (0, 0)) then
        if u (0, 2) ∈ sampleMark q then some [] else none
      else if u (0, 1) ∈ birthMark then
        joinGenealogies (h - clock r (u (0, 0)))
          (genealogy r q (h - clock r (u (0, 0))) (daughterNoise false u))
          (genealogy r q (h - clock r (u (0, 0))) (daughterNoise true u))
      else none := by
  have hgood (b : Bool) : ∀ᵐ u ∂noiseLaw, ∃ d, daughterNoise b u ∉ unresolved r h d := by
    have hm : MeasurePreserving (daughterNoise b) noiseLaw noiseLaw :=
      ⟨measurable_daughterNoise b, map_reindex (f := daughterCoordinate b) fun i j hij =>
        congrArg Prod.snd (daughterCoordinate_injective (a₁ := (b, i)) (a₂ := (b, j)) hij)⟩
    exact hm.quasiMeasurePreserving.ae (ae_resolved hr hh)
  filter_upwards [hgood false, hgood true] with u hleft hright
  obtain ⟨dl, hdl⟩ := hleft
  obtain ⟨dr, hdr⟩ := hright
  have hsub : h - clock r (u (0, 0)) ≤ h := sub_le_self _ (clock_nonneg hr _)
  have hsl := truncated_stable hr hdl q hsub
  have hsr := truncated_stable hr hdr q hsub
  have hgl : genealogy r q (h - clock r (u (0, 0))) (daughterNoise false u) = _ :=
    eventualGenealogy_eq hsl
  have hgr : genealogy r q (h - clock r (u (0, 0))) (daughterNoise true u) = _ :=
    eventualGenealogy_eq hsr
  apply eventualGenealogy_eq (D := max dl dr + 1)
  intro d hd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have he : max dl dr ≤ e := by omega
  rw [truncated_root, hgl, hgr, hsl e ((le_max_left dl dr).trans he),
    hsr e ((le_max_right dl dr).trans he)]

private lemma measurable_eventualCode {α : Type*} [MeasurableSpace α]
    (f : ℕ → α → Option (List ℝ)) (hf : ∀ d, Measurable (encode ∘ f d)) :
    Measurable fun x => encode (eventualGenealogy fun d => f d x) := by
  classical
  unfold eventualGenealogy
  intro s hs
  let A (D : ℕ) : Set α := {x | ∀ d ≥ D, f d x = f D x}
  have hA (D : ℕ) : MeasurableSet (A D) := by
    have he : A D = ⋂ d, ⋂ (_ : D ≤ d), {x | f d x = f D x} := by
      ext x
      simp [A]
    rw [he]
    refine MeasurableSet.iInter fun d => MeasurableSet.iInter fun (_ : D ≤ d) => ?_
    simpa only [Function.comp_apply, encode_injective.eq_iff] using
      measurableSet_eq_fun (hf d) (hf D)
  have hset : (fun x => encode (if h : ∃ g, ∃ D : ℕ, ∀ d ≥ D, f d x = g then
        h.choose else none)) ⁻¹' s = (⋃ D, A D ∩ (encode ∘ f D) ⁻¹' s) ∪
          ((⋃ D, A D)ᶜ ∩ (fun _ : α => encode none) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases he : ∃ g, ∃ D : ℕ, ∀ d ≥ D, f d x = g
    · obtain ⟨D, hD⟩ := he.choose_spec
      have hmem : x ∈ A D := fun d hd => (hD d hd).trans (hD D le_rfl).symm
      simp only [dite_eq_left he, show (∃ D, x ∈ A D) from ⟨D, hmem⟩, not_true_eq_false,
        false_and, or_false]
      constructor
      · exact fun h => ⟨D, hmem, by simpa [Function.comp_apply, hD D le_rfl] using h⟩
      · rintro ⟨E, hE, hsE⟩
        have hEq := (hE (max D E) (le_max_right _ _)).symm.trans
          (hD (max D E) (le_max_left _ _))
        simpa [Function.comp_apply, hEq] using hsE
    · have hn : ¬ ∃ D, x ∈ A D := fun ⟨D, hD⟩ => he ⟨f D x, D, hD⟩
      simp only [dite_eq_right he, hn, not_false_eq_true, true_and]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun ⟨D, hD, _⟩ => (hn ⟨D, hD⟩).elim) id⟩
  rw [hset]
  exact (MeasurableSet.iUnion fun D => (hA D).inter (hf D hs)).union
    ((MeasurableSet.iUnion hA).compl.inter (measurable_const hs))

private lemma measurable_genealogyCode {r q h : ℝ} :
    Measurable fun u => encode (genealogy r q h u) :=
  measurable_eventualCode _ fun d => measurable_truncated measurable_id d 0 measurable_const

private lemma measurable_nodeDepths {r q h N : ℝ} {n : ℕ} :
    Measurable (nodeDepths r q h N n) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i.val).comp measurable_genealogyCode.snd).div_const N

/-! ### The renewal equation at the root -/

private noncomputable def joinedCode (r q s : ℝ) (uv : BirthDeathNoise × BirthDeathNoise) :
    GenealogyCode :=
  joinCode s (encode (genealogy r q s uv.1)) (encode (genealogy r q s uv.2))

private lemma measurable_genealogy_with_time (r q : ℝ) :
    Measurable fun p : ℝ × BirthDeathNoise => encode (genealogy r q p.1 p.2) :=
  measurable_eventualCode _ fun d => measurable_truncated measurable_snd d 0 measurable_fst

private lemma measurable_joinedCode (r q : ℝ) :
    Measurable fun p : ℝ × (BirthDeathNoise × BirthDeathNoise) => joinedCode r q p.1 p.2 :=
  measurable_joinCode measurable_fst
    ((measurable_genealogy_with_time r q).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    ((measurable_genealogy_with_time r q).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private noncomputable def genealogyEvent (r q h : ℝ) (A : Set GenealogyCode) :
    Set BirthDeathNoise :=
  (fun u => encode (genealogy r q h u)) ⁻¹' A

private noncomputable def joinedEvent (r q s : ℝ) (A : Set GenealogyCode) :
    Set (BirthDeathNoise × BirthDeathNoise) :=
  joinedCode r q s ⁻¹' A

private noncomputable def rootOutput (r q h : ℝ) (v : RootData) : GenealogyCode :=
  if h < v.1 then
    if v.2.1.2 ∈ sampleMark q then encode (some []) else encode none
  else if v.2.1.1 ∈ birthMark then joinedCode r q (h - v.1) v.2.2
  else encode none

private lemma measurable_rootOutput (r q h : ℝ) : Measurable (rootOutput r q h) := by
  unfold rootOutput
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (Measurable.ite ((measurableSet_sampleMark q).preimage (by fun_prop))
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_birthMark.preimage (by fun_prop))
      ((measurable_joinedCode r q).comp
        ((measurable_const.sub measurable_fst).prodMk (by fun_prop))) measurable_const)

private lemma genealogyEvent_root {r q h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    {A : Set GenealogyCode} (hA : MeasurableSet A) :
    noiseLaw (genealogyEvent r q h A) =
      ((expMeasure (2 * r)).prod
        (((volume : Measure unitInterval).prod volume).prod (noiseLaw.prod noiseLaw)))
        (rootOutput r q h ⁻¹' A) := by
  have he : genealogyEvent r q h A =ᵐ[noiseLaw]
      rootData r ⁻¹' (rootOutput r q h ⁻¹' A) := by
    filter_upwards [genealogy_root_ae (q := q) hr hh] with u hu
    simp only [genealogyEvent, mem_preimage, rootOutput, rootData, hu, apply_ite encode,
      encode_join, joinedCode]
  rw [measure_congr he, ← Measure.map_apply (measurable_rootData r)
    (hA.preimage (measurable_rootOutput r q h)), map_rootData hr]

private lemma expMeasure_Ioi {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    expMeasure (2 * r) (Ioi h) = ENNReal.ofReal (Real.exp (-(2 * r * h))) := by
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2 * r by positivity)
  have hE : Real.exp (-(2 * r * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expMeasure_Iic hr hh, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hE)]
  congr 1
  ring

private noncomputable def atomWeight (g : Option (List ℝ)) (A : Set GenealogyCode) : ℝ :=
  A.indicator (fun _ => 1) (encode g)

private lemma measureReal_atom {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (g : Option (List ℝ)) (A : Set GenealogyCode) :
    μ.real {_x : α | encode g ∈ A} = atomWeight g A := by
  classical
  by_cases hg : encode g ∈ A <;> simp [hg, atomWeight, measureReal_def]

private noncomputable def joinedProb (r q s : ℝ) (A : Set GenealogyCode) : ℝ :=
  (noiseLaw.prod noiseLaw).real (joinedEvent r q s A)

private lemma measurable_joinedProb (r q : ℝ) {A : Set GenealogyCode} (hA : MeasurableSet A) :
    Measurable fun s => joinedProb r q s A :=
  (measurable_measure_prodMk_left (ν := noiseLaw.prod noiseLaw)
    (hA.preimage (measurable_joinedCode r q))).ennreal_toReal

private lemma root_section {r q h x : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (A : Set GenealogyCode) :
    (((volume : Measure unitInterval).prod volume).prod (noiseLaw.prod noiseLaw)).real
        (Prod.mk x ⁻¹' (rootOutput r q h ⁻¹' A)) =
      if h < x then q * atomWeight (some []) A + (1 - q) * atomWeight none A
      else (joinedProb r q (h - x) A + atomWeight none A) / 2 := by
  classical
  let U := (volume : Measure unitInterval)
  have hu : U.real univ = 1 := by simp [U, measureReal_def]
  have hB : U.real birthMark = 1 / 2 := by
    rw [measureReal_def, measure_birthMark]
    norm_num
  have hBc : U.real birthMarkᶜ = 1 / 2 := by
    rw [measureReal_compl measurableSet_birthMark, hu, hB]
    norm_num
  have hS : U.real (sampleMark q) = q := by
    rw [measureReal_def, measure_sampleMark hq hq', ENNReal.toReal_ofReal hq]
  have hSc : U.real (sampleMark q)ᶜ = 1 - q := by
    rw [measureReal_compl (measurableSet_sampleMark q), hu, hS]
  by_cases hx : h < x
  · let S (g : Option (List ℝ)) : Set (BirthDeathNoise × BirthDeathNoise) :=
      { _v | encode g ∈ A }
    have hm : MeasurableSet (S none) := MeasurableSet.const _
    have he : Prod.mk x ⁻¹' (rootOutput r q h ⁻¹' A) =
        ((univ : Set unitInterval) ×ˢ sampleMark q) ×ˢ S (some []) ∪
          ((univ : Set unitInterval) ×ˢ (sampleMark q)ᶜ) ×ˢ S none := by
      ext v
      by_cases hv : v.1.2 ∈ sampleMark q <;> simp [rootOutput, hx, hv, S]
    have hd : Disjoint (((univ : Set unitInterval) ×ˢ sampleMark q) ×ˢ S (some []))
        (((univ : Set unitInterval) ×ˢ (sampleMark q)ᶜ) ×ˢ S none) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => hb.1.2 ha.1.2
    rw [he, ite_eq_left hx, measureReal_union hd
      ((MeasurableSet.univ.prod (measurableSet_sampleMark q).compl).prod hm)]
    dsimp only [U] at hu hS hSc
    simp only [measureReal_prod_prod, hu, one_mul, S, hS, hSc, measureReal_atom]
  · let S : Set (BirthDeathNoise × BirthDeathNoise) := { _v | encode none ∈ A }
    have hm : MeasurableSet S := MeasurableSet.const _
    let J := joinedEvent r q (h - x) A
    have he : Prod.mk x ⁻¹' (rootOutput r q h ⁻¹' A) =
        (birthMark ×ˢ (univ : Set unitInterval)) ×ˢ J ∪
          (birthMarkᶜ ×ˢ (univ : Set unitInterval)) ×ˢ S := by
      ext v
      by_cases hv : v.1.1 ∈ birthMark <;> simp [rootOutput, hx, hv, J, joinedEvent, S]
    have hd : Disjoint ((birthMark ×ˢ (univ : Set unitInterval)) ×ˢ J)
        ((birthMarkᶜ ×ˢ (univ : Set unitInterval)) ×ˢ S) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => hb.1.1 ha.1.1
    rw [he, ite_eq_right hx, measureReal_union hd
      ((measurableSet_birthMark.compl.prod MeasurableSet.univ).prod hm)]
    dsimp only [U] at hu hB hBc
    simp only [measureReal_prod_prod, hu, mul_one, hB, hBc, S, measureReal_atom, J]
    unfold joinedProb
    ring

private noncomputable def genealogyProb (r q h : ℝ) (A : Set GenealogyCode) : ℝ :=
  noiseLaw.real (genealogyEvent r q h A)

private lemma measurable_genealogyProb (r q : ℝ) {A : Set GenealogyCode}
    (hA : MeasurableSet A) : Measurable fun h => genealogyProb r q h A :=
  (measurable_measure_prodMk_left (ν := noiseLaw)
    (hA.preimage (measurable_genealogy_with_time r q))).ennreal_toReal

private lemma integral_expMeasure_Iic {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (f : ℝ → ℝ) :
    (∫ x in Iic h, f x ∂expMeasure (2 * r)) =
      ∫ x in 0..h, (2 * r) * Real.exp (-(2 * r * x)) * f x := by
  have hz : expMeasure (2 * r) (Iic 0) = 0 := by simp [expMeasure_Iic hr le_rfl]
  have hx : ∀ᵐ x ∂expMeasure (2 * r), 0 < x := by
    rw [ae_iff]
    simpa only [not_lt, Iic] using hz
  have he : Iic h =ᵐ[expMeasure (2 * r)] Ioc 0 h := by
    filter_upwards [hx] with x hx
    simp [hx]
  rw [setIntegral_congr_set he]
  change (∫ x in Ioc 0 h, f x ∂volume.withDensity (exponentialPDF (2 * r))) = _
  have hm : Measurable (exponentialPDF (2 * r)) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
  rw [intervalIntegral.integral_of_le hh]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp
  rw [exponentialPDF_of_nonneg hx.1.le, ENNReal.toReal_ofReal (by positivity)]

private lemma genealogyProb_renewal {r q h : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hh : 0 ≤ h) {A : Set GenealogyCode} (hA : MeasurableSet A) :
    genealogyProb r q h A = Real.exp (-(2 * r * h)) *
        (q * atomWeight (some []) A + (1 - q) * atomWeight none A) +
      ∫ x in 0..h, r * Real.exp (-(2 * r * x)) *
        (joinedProb r q (h - x) A + atomWeight none A) := by
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2 * r by positivity)
  let μ := expMeasure (2 * r)
  let ν : Measure ((unitInterval × unitInterval) × (BirthDeathNoise × BirthDeathNoise)) :=
    ((volume : Measure unitInterval).prod (volume : Measure unitInterval)).prod
      (noiseLaw.prod noiseLaw)
  let S := rootOutput r q h ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (measurable_rootOutput r q h)
  let F (x : ℝ) := ν.real (Prod.mk x ⁻¹' S)
  have hm : Measurable fun x => ν (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  have hF : Integrable F μ := (integrable_const (1 : ℝ)).mono'
    hm.ennreal_toReal.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  unfold genealogyProb
  rw [measureReal_def, genealogyEvent_root hr hh hA, Measure.prod_apply hS,
    ← integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun x => (measure_ne_top ν (Prod.mk x ⁻¹' S)).lt_top)]
  change (∫ x, F x ∂μ) = _
  have htel : (∫ x in Ioi h, F x ∂μ) =
      μ.real (Ioi h) * (q * atomWeight (some []) A + (1 - q) * atomWeight none A) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      dsimp [F, ν, S]
      rw [root_section hq hq' A, ite_eq_left (show h < x from hx)]
  have hbody : (∫ x in Iic h, F x ∂μ) =
      ∫ x in 0..h, r * Real.exp (-(2 * r * x)) *
        (joinedProb r q (h - x) A + atomWeight none A) := by
    rw [integral_expMeasure_Iic hr hh]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hh] at hx
    dsimp [F, ν, S]
    rw [root_section hq hq' A, ite_eq_right (not_lt_of_ge hx.2)]
    ring
  calc
    (∫ x, F x ∂μ) = (∫ x in Iic h, F x ∂μ) + (∫ x in Ioi h, F x ∂μ) := by
      simpa only [compl_Iic] using (integral_add_compl (s := Iic h) measurableSet_Iic hF).symm
    _ = _ := by
      rw [htel, hbody, measureReal_def, expMeasure_Ioi hr hh,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, add_comm]

/-! ### Branching probabilities for depth rectangles -/

private def emptyCode : Set GenealogyCode := {c | c.1 = 0}

private def boxCode (cuts : List ℝ) : Set GenealogyCode :=
  {c | c.1 = cuts.length + 1 ∧ ∀ i : Fin cuts.length, c.2 i < cuts[i]}

private lemma measurableSet_emptyCode : MeasurableSet emptyCode :=
  measurableSet_eq_fun measurable_fst measurable_const

private lemma measurableSet_boxCode (cuts : List ℝ) : MeasurableSet (boxCode cuts) := by
  have he : boxCode cuts = {c : GenealogyCode | c.1 = cuts.length + 1} ∩
      ⋂ i : Fin cuts.length, {c : GenealogyCode | c.2 i < cuts[i]} := by
    ext c
    simp [boxCode]
  rw [he]
  exact (measurableSet_eq_fun measurable_fst measurable_const).inter
    (MeasurableSet.iInter fun i =>
      measurableSet_lt ((measurable_pi_apply i.val).comp measurable_snd) measurable_const)

private lemma encode_mem_boxCode {depths cuts : List ℝ} :
    encode (some depths) ∈ boxCode cuts ↔ List.Forall₂ (· < ·) depths cuts := by
  rw [List.forall₂_iff_get]
  change (depths.length + 1 = cuts.length + 1 ∧
    ∀ i : Fin cuts.length, depths.getD i 0 < cuts[i]) ↔ _
  simp only [Nat.add_right_cancel_iff]
  refine and_congr_right fun he => ?_
  constructor
  · intro h i hd hc
    simpa only [List.get_eq_getElem, Fin.getElem_fin, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hd, Option.getD_some]
      using h ⟨i, hc⟩
  · intro h i
    have hd : i.val < depths.length := he.symm ▸ i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some]
    exact h i hd i.isLt

private lemma forall₂_split_cut {l d cuts : List ℝ} {s : ℝ} (i : Fin cuts.length)
    (hi : i.val = l.length) :
    List.Forall₂ (· < ·) (l ++ s :: d) cuts ↔
      List.Forall₂ (· < ·) l (cuts.take i) ∧ s < cuts[i] ∧
        List.Forall₂ (· < ·) d (cuts.drop (i.val + 1)) := by
  have hcuts : cuts.drop i = cuts[i] :: cuts.drop (i.val + 1) :=
    (List.getElem_cons_drop i.isLt).symm
  constructor
  · intro h
    have h' : List.Forall₂ (fun x y : ℝ => y < x) cuts (l ++ s :: d) := h.flip
    have hleft := (List.forall₂_take_append cuts l (s :: d) h').flip
    have hright := (List.forall₂_drop_append cuts l (s :: d) h').flip
    rw [← hi] at hleft hright
    rw [hcuts] at hright
    exact ⟨hleft, (List.forall₂_cons.mp hright).1, (List.forall₂_cons.mp hright).2⟩
  · rintro ⟨hl, hs, hd⟩
    have he := List.rel_append hl (List.Forall₂.cons hs hd)
    change List.Forall₂ (· < ·) (l ++ s :: d) (cuts.take i ++ cuts[i] ::
      cuts.drop (i.val + 1)) at he
    rwa [← hcuts, List.take_append_drop] at he

private lemma joinedProb_empty (r q s : ℝ) :
    joinedProb r q s emptyCode = (genealogyProb r q s emptyCode) ^ 2 := by
  have he : joinedEvent r q s emptyCode =
      genealogyEvent r q s emptyCode ×ˢ genealogyEvent r q s emptyCode := by
    ext uv
    unfold joinedEvent joinedCode genealogyEvent
    simp only [mem_preimage, mem_prod, ← encode_join]
    cases genealogy r q s uv.1 <;> cases genealogy r q s uv.2 <;>
      simp [encode, emptyCode, sampleCount, joinGenealogies]
  rw [joinedProb, he, measureReal_prod_prod, genealogyProb, pow_two]

private noncomputable def splitEvent (r q s : ℝ) (cuts : List ℝ) (i : Fin cuts.length) :
    Set (BirthDeathNoise × BirthDeathNoise) :=
  if s < cuts[i] then
    genealogyEvent r q s (boxCode (cuts.take i)) ×ˢ
      genealogyEvent r q s (boxCode (cuts.drop (i.val + 1)))
  else ∅

private lemma measurableSet_splitEvent (r q s : ℝ) (cuts : List ℝ) (i : Fin cuts.length) :
    MeasurableSet (splitEvent r q s cuts i) := by
  unfold splitEvent
  split_ifs
  · exact ((measurableSet_boxCode _).preimage measurable_genealogyCode).prod
      ((measurableSet_boxCode _).preimage measurable_genealogyCode)
  · exact MeasurableSet.empty

private lemma joinedEvent_box (r q s : ℝ) (cuts : List ℝ) :
    joinedEvent r q s (boxCode cuts) =
      (genealogyEvent r q s emptyCode ×ˢ genealogyEvent r q s (boxCode cuts)) ∪
      (genealogyEvent r q s (boxCode cuts) ×ˢ genealogyEvent r q s emptyCode) ∪
      ⋃ i, splitEvent r q s cuts i := by
  ext uv
  have hm (i : Fin cuts.length) : uv ∈ splitEvent r q s cuts i ↔
      s < cuts[i] ∧ encode (genealogy r q s uv.1) ∈ boxCode (cuts.take i) ∧
        encode (genealogy r q s uv.2) ∈ boxCode (cuts.drop (i.val + 1)) := by
    unfold splitEvent
    split_ifs with h
    · exact ⟨fun hv => ⟨h, hv⟩, And.right⟩
    · exact ⟨False.elim, fun hv => h hv.1⟩
  simp only [joinedEvent, joinedCode, genealogyEvent, mem_preimage,
    mem_union, mem_prod, mem_iUnion, ← encode_join, hm]
  generalize genealogy r q s uv.1 = l
  generalize genealogy r q s uv.2 = d
  cases l <;> cases d
  · simp [joinGenealogies, encode, emptyCode, boxCode, sampleCount]
  · simp [joinGenealogies, encode, emptyCode, boxCode, sampleCount]
  · simp [joinGenealogies, encode, emptyCode, boxCode, sampleCount]
  · rename_i l d
    simp only [joinGenealogies, List.append_assoc, List.singleton_append, encode_mem_boxCode,
      show encode (some l) ∉ emptyCode by simp [encode, emptyCode, sampleCount],
      show encode (some d) ∉ emptyCode by simp [encode, emptyCode, sampleCount],
      false_and, and_false, or_self, false_or]
    constructor
    · intro h
      have hlen := h.length_eq
      have hi : l.length < cuts.length := by simp at hlen; omega
      obtain ⟨hl, hs, hd⟩ := (forall₂_split_cut ⟨l.length, hi⟩ rfl).mp h
      exact ⟨⟨l.length, hi⟩, hs, hl, hd⟩
    · rintro ⟨i, hs, hl, hd⟩
      have hi := hl.length_eq
      rw [List.length_take, min_eq_left i.isLt.le] at hi
      exact (forall₂_split_cut i hi.symm).mpr ⟨hl, hs, hd⟩

private lemma splitEvent_counts {r q s : ℝ} {cuts : List ℝ} {i : Fin cuts.length}
    {v : BirthDeathNoise × BirthDeathNoise} (hv : v ∈ splitEvent r q s cuts i) :
    (encode (genealogy r q s v.1)).1 = i.val + 1 ∧
      (encode (genealogy r q s v.2)).1 = cuts.length - (i.val + 1) + 1 := by
  unfold splitEvent at hv
  split_ifs at hv with hi
  · obtain ⟨hl, hr⟩ := hv
    exact ⟨by simpa [List.length_take, min_eq_left i.isLt.le] using hl.1,
      by simpa only [List.length_drop] using hr.1⟩
  · exact False.elim hv

private lemma joinedProb_box (r q s : ℝ) (cuts : List ℝ) :
    joinedProb r q s (boxCode cuts) =
      2 * genealogyProb r q s emptyCode * genealogyProb r q s (boxCode cuts) +
      ∑ i : Fin cuts.length, if s < cuts[i] then
        genealogyProb r q s (boxCode (cuts.take i)) *
          genealogyProb r q s (boxCode (cuts.drop (i.val + 1))) else 0 := by
  let A := genealogyEvent r q s emptyCode
  let B := genealogyEvent r q s (boxCode cuts)
  have hA : MeasurableSet A := measurableSet_emptyCode.preimage measurable_genealogyCode
  have hB : MeasurableSet B := (measurableSet_boxCode cuts).preimage measurable_genealogyCode
  have hdAB : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Set.disjoint_left]
    intro v hv hw
    have ha : (encode (genealogy r q s v.1)).1 = 0 := hv.1
    have hb : (encode (genealogy r q s v.1)).1 = cuts.length + 1 := hw.1.1
    omega
  have hdS : Pairwise (fun i j => Disjoint (splitEvent r q s cuts i)
      (splitEvent r q s cuts j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hi hj
    have h := (splitEvent_counts hi).1.symm.trans (splitEvent_counts hj).1
    exact hij (Fin.ext (by omega))
  have hd : Disjoint ((A ×ˢ B) ∪ (B ×ˢ A)) (⋃ i, splitEvent r q s cuts i) := by
    rw [Set.disjoint_left]
    intro v hv hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    obtain ⟨hl, hr⟩ := splitEvent_counts hi
    rcases hv with ha | ha
    · have hzero : (encode (genealogy r q s v.1)).1 = 0 := ha.1
      omega
    · have hzero : (encode (genealogy r q s v.2)).1 = 0 := ha.2
      omega
  unfold joinedProb
  rw [joinedEvent_box, measureReal_union hd (MeasurableSet.iUnion
    (measurableSet_splitEvent r q s cuts)), measureReal_union hdAB (hB.prod hA),
    measureReal_prod_prod, measureReal_prod_prod,
    measureReal_iUnion_fintype hdS (measurableSet_splitEvent r q s cuts)]
  have hs : ∀ i : Fin cuts.length,
      (noiseLaw.prod noiseLaw).real (splitEvent r q s cuts i) =
        if s < cuts[i] then genealogyProb r q s (boxCode (cuts.take i)) *
          genealogyProb r q s (boxCode (cuts.drop (i.val + 1))) else 0 := by
    intro i
    unfold splitEvent
    split_ifs
    · exact measureReal_prod_prod _ _
    · exact measureReal_empty
  simp_rw [hs]
  unfold genealogyProb
  ring

private noncomputable def depthMass (p x : ℝ) : ℝ := p * x / (1 + p * x)

private lemma hasDerivAt_depthMass {p x : ℝ} (hx : 1 + p * x ≠ 0) :
    HasDerivAt (depthMass p) (p / (1 + p * x) ^ 2) x := by
  have hd : HasDerivAt (fun z : ℝ => p * z) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have hs := hd.div (hd.const_add 1) hx
  convert hs using 1
  · rfl
  · congr 1
    ring

private lemma depthDensity_integral {p t z : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hz : 0 ≤ z) :
    (∫⁻ x in Ioo 0 z, ENNReal.ofReal
      (p / (1 + p * x) ^ 2 * ((1 + p * t) / (p * t)))) =
      ENNReal.ofReal (depthMass p z * ((1 + p * t) / (p * t))) := by
  let C := (1 + p * t) / (p * t)
  have hC : 0 < C := by dsimp [C]; positivity
  let f (x : ℝ) := p / (1 + p * x) ^ 2 * C
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < 1 + p * x := by positivity
  have hD (x : ℝ) (hx : x ∈ Icc 0 z) :
      HasDerivAt (fun y => depthMass p y * C) (f x) x :=
    (hasDerivAt_depthMass (hpos x hx.1).ne').mul_const C
  have hfc : ContinuousOn f (Icc 0 z) := by
    unfold f
    refine (continuousOn_const.div ?_ (fun x (hx : x ∈ Icc 0 z) =>
      pow_ne_zero 2 (hpos x hx.1).ne')).mul continuousOn_const
    fun_prop
  have hi := hfc.intervalIntegrable_of_Icc (μ := volume) hz
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hD x (by rwa [uIcc_of_le hz] at hx)) hi
  change (∫⁻ x in Ioo 0 z, ENNReal.ofReal (f x)) =
    ENNReal.ofReal (depthMass p z * C)
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hz]
    rw [hFTC]
    simp [depthMass]
  · exact hi.1.mono_set Ioo_subset_Ioc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun x _ => by dsimp [f]; positivity)

private lemma nodeDepthLaw_apply {p t : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    nodeDepthLaw p t s =
      ∫⁻ x in s ∩ Ioo 0 t,
        ENNReal.ofReal (p / (1 + p * x) ^ 2 * ((1 + p * t) / (p * t))) := by
  unfold nodeDepthLaw
  rw [withDensity_apply _ hs]
  classical
  let f (x : ℝ) := ENNReal.ofReal (p / (1 + p * x) ^ 2 * ((1 + p * t) / (p * t)))
  have he : (fun x => if x ∈ Ioo 0 t then f x else 0) = (Ioo 0 t).indicator f := by
    ext x
    by_cases hx : x ∈ Ioo 0 t <;> simp [hx]
  rw [he, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  rw [inter_comm]

private lemma nodeDepthLaw_Iio {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (x : ℝ) :
    nodeDepthLaw p t (Iio x) =
      ENNReal.ofReal (depthMass p (min t (max 0 x)) * ((1 + p * t) / (p * t))) := by
  rw [nodeDepthLaw_apply measurableSet_Iio]
  by_cases hx : 0 ≤ x
  · have he : Iio x ∩ Ioo 0 t = Ioo 0 (min t x) := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
      tauto
    rw [he, max_eq_right hx, depthDensity_integral hp ht (le_min ht.le hx)]
  · have he : Iio x ∩ Ioo 0 t = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨hy, h0, _⟩
      exact hx (h0.le.trans hy.le)
    rw [he, max_eq_left (le_of_not_ge hx), min_eq_right ht.le]
    simp [depthMass]

private lemma probability_nodeDepthLaw {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    IsProbabilityMeasure (nodeDepthLaw p t) := by
  constructor
  rw [nodeDepthLaw_apply MeasurableSet.univ, univ_inter, depthDensity_integral hp ht ht.le]
  have hm : 0 < p * t := mul_pos hp ht
  have hM : 0 < 1 + p * t := by positivity
  have he : depthMass p t * ((1 + p * t) / (p * t)) = 1 := by
    unfold depthMass
    field_simp
  rw [he, ENNReal.ofReal_one]

/-! ### Solving the renewal equations -/

private noncomputable def emptyMass (r q s : ℝ) : ℝ := 1 - q / (1 + r * q * s)

private noncomputable def oneMass (r q s : ℝ) : ℝ := q / (1 + r * q * s) ^ 2

private noncomputable def cutMass (k s x : ℝ) : ℝ := depthMass k (min s (max 0 x))

private noncomputable def cutProduct (k s : ℝ) (cuts : List ℝ) : ℝ :=
  (cuts.map (cutMass k s)).prod

private noncomputable def boxMass (r q s : ℝ) (cuts : List ℝ) : ℝ :=
  oneMass r q s * cutProduct (r * q) s cuts

private lemma depthMass_nonneg {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    0 ≤ depthMass p x := by unfold depthMass; positivity

private lemma depthMass_le_one {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    depthMass p x ≤ 1 := by
  unfold depthMass
  rw [div_le_iff₀ (by positivity : 0 < 1 + p * x), one_mul]
  linarith

private lemma emptyMass_bounds {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hs : 0 ≤ s) : emptyMass r q s ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ r * q * s := by positivity
  have hden : 0 < 1 + r * q * s := by positivity
  unfold emptyMass
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hden).mpr ?_), sub_le_self _ (by positivity)⟩
  linarith

private lemma boxMass_bounds {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hs : 0 ≤ s) (cuts : List ℝ) : boxMass r q s cuts ∈ Icc (0 : ℝ) 1 := by
  have hk : 0 ≤ r * q := mul_nonneg hr hq
  have hprod (xs : List ℝ) : cutProduct (r * q) s xs ∈ Icc (0 : ℝ) 1 := by
    induction xs with
    | nil => simp [cutProduct]
    | cons x xs ih =>
      have hz : 0 ≤ min s (max 0 x) := le_min hs (le_max_left _ _)
      have h0 := depthMass_nonneg hk hz
      have h1 := depthMass_le_one hk hz
      exact ⟨mul_nonneg h0 ih.1, (mul_le_mul_of_nonneg_right h1 ih.1).trans (by simpa using ih.2)⟩
  have hq0 : 0 ≤ oneMass r q s := by unfold oneMass; positivity
  have hq1 : oneMass r q s ≤ 1 := by
    have hden : 0 < 1 + r * q * s := by positivity
    have hz : 0 ≤ r * q * s := by positivity
    unfold oneMass
    rw [div_le_iff₀ (pow_pos hden _), one_mul]
    nlinarith
  exact ⟨mul_nonneg hq0 (hprod cuts).1, (mul_le_mul_of_nonneg_right hq1 (hprod cuts).1).trans
    (by simpa using (hprod cuts).2)⟩

private lemma hasDerivWithinAt_cutMass {k s x : ℝ} (hk : 0 ≤ k) (hs : 0 < s) :
    HasDerivWithinAt (fun y => cutMass k y x)
      (if s < x then k / (1 + k * s) ^ 2 else 0) (Ioi s) s := by
  by_cases hx : s < x
  · rw [ite_eq_left hx]
    have h0 : 0 ≤ x := (hs.trans hx).le
    have he : ∀ y < x, cutMass k y x = depthMass k y := by
      intro y hy
      simp [cutMass, max_eq_right h0, min_eq_left hy.le]
    apply (hasDerivAt_depthMass (show 1 + k * s ≠ 0 by positivity)).hasDerivWithinAt
      |>.congr_of_eventuallyEq _ (he s hx)
    exact (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds |>.mono fun y hy => he y hy
  · rw [ite_eq_right hx]
    have hxs : max 0 x ≤ s := max_le hs.le (le_of_not_gt hx)
    refine (hasDerivAt_const s (depthMass k (max 0 x))).hasDerivWithinAt.congr ?_ ?_
    · intro y hy
      exact congrArg (depthMass k) (min_eq_right (hxs.trans hy.le))
    · exact congrArg (depthMass k) (min_eq_right hxs)

private noncomputable def splitProduct (k s : ℝ) (cuts : List ℝ) : ℝ :=
  ∑ i : Fin cuts.length, if s < cuts[i] then
    cutProduct k s (cuts.take i) * cutProduct k s (cuts.drop (i.val + 1)) else 0

private lemma splitProduct_cons (k s x : ℝ) (cuts : List ℝ) :
    splitProduct k s (x :: cuts) =
      (if s < x then cutProduct k s cuts else 0) + cutMass k s x * splitProduct k s cuts := by
  unfold splitProduct
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp [cutProduct]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    split_ifs
    · simp [cutProduct, mul_assoc]
    · simp

private lemma hasDerivWithinAt_cutProduct {k s : ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (cuts : List ℝ) :
    HasDerivWithinAt (fun y => cutProduct k y cuts)
      (k / (1 + k * s) ^ 2 * splitProduct k s cuts) (Ioi s) s := by
  induction cuts with
  | nil => simpa [cutProduct, splitProduct] using
      (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt (s := Ioi s)
  | cons x cuts ih =>
    have hd := (hasDerivWithinAt_cutMass (x := x) hk hs).mul ih
    rw [splitProduct_cons, mul_add]
    convert hd using 1
    · rfl
    · split_ifs <;> ring

private noncomputable def boxBirthMass (r q s : ℝ) (cuts : List ℝ) : ℝ :=
  2 * emptyMass r q s * boxMass r q s cuts +
    ∑ i : Fin cuts.length, if s < cuts[i] then
      boxMass r q s (cuts.take i) * boxMass r q s (cuts.drop (i.val + 1)) else 0

private lemma boxBirthMass_eq (r q s : ℝ) (cuts : List ℝ) :
    boxBirthMass r q s cuts = 2 * emptyMass r q s * boxMass r q s cuts +
      oneMass r q s ^ 2 * splitProduct (r * q) s cuts := by
  unfold boxBirthMass splitProduct
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · unfold boxMass
    ring
  · rw [mul_zero]

private lemma measurable_cutProduct (k : ℝ) (cuts : List ℝ) :
    Measurable fun s => cutProduct k s cuts := by
  induction cuts with
  | nil => exact measurable_const
  | cons x cuts ih =>
    have hm : Measurable fun s => cutMass k s x := by
      unfold cutMass depthMass
      fun_prop
    exact hm.mul ih

private lemma measurable_boxMass (r q : ℝ) (cuts : List ℝ) :
    Measurable fun s => boxMass r q s cuts := by
  have hm : Measurable fun s => oneMass r q s := by unfold oneMass; fun_prop
  exact hm.mul (measurable_cutProduct _ _)

private lemma measurable_emptyMass (r q : ℝ) : Measurable (emptyMass r q) := by
  unfold emptyMass
  fun_prop

private lemma measurable_boxBirthMass (r q : ℝ) (cuts : List ℝ) :
    Measurable fun s => boxBirthMass r q s cuts := by
  unfold boxBirthMass
  refine ((measurable_const.mul (measurable_emptyMass r q)).mul
    (measurable_boxMass r q cuts)).add (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite measurableSet_Iio
    ((measurable_boxMass r q _).mul (measurable_boxMass r q _)) measurable_const

private lemma boxBirthMass_bounds {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hs : 0 ≤ s) (cuts : List ℝ) :
    boxBirthMass r q s cuts ∈ Icc (0 : ℝ) (2 + cuts.length) := by
  have hb := boxMass_bounds hr hq hQ hs
  have he := emptyMass_bounds hr hq hQ hs
  have h0 : ∀ i : Fin cuts.length, 0 ≤
      (if s < cuts[i] then boxMass r q s (cuts.take i) *
        boxMass r q s (cuts.drop (i.val + 1)) else 0) := by
    intro i
    split_ifs
    · exact mul_nonneg (hb _).1 (hb _).1
    · exact le_rfl
  have h1 : ∀ i : Fin cuts.length,
      (if s < cuts[i] then boxMass r q s (cuts.take i) *
        boxMass r q s (cuts.drop (i.val + 1)) else 0) ≤ 1 := by
    intro i
    split_ifs
    · exact (mul_le_mul_of_nonneg_right (hb _).2 (hb _).1).trans (by simpa using (hb _).2)
    · exact zero_le_one
  unfold boxBirthMass
  refine ⟨add_nonneg (mul_nonneg (mul_nonneg (by norm_num) he.1) (hb cuts).1)
    (Finset.sum_nonneg fun i _ => h0 i), ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hm := (mul_le_mul_of_nonneg_right he.2 (hb cuts).1).trans
    (show 1 * boxMass r q s cuts ≤ 1 from by simpa using (hb cuts).2)
  have h2 : 2 * (emptyMass r q s * boxMass r q s cuts) ≤ 2 := by linarith
  rw [mul_assoc]
  exact add_le_add h2 hsum

private lemma intervalIntegrable_bounded {f : ℝ → ℝ} {h C : ℝ} (hh : 0 ≤ h)
    (hf : Measurable f) (hbound : ∀ x ∈ Icc 0 h, |f x| ≤ C) :
    IntervalIntegrable f volume 0 h := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        exact hbound x (Ioc_subset_Icc_self hx)))

private noncomputable def renewalWeight (r x : ℝ) : ℝ := r * Real.exp (-(2 * r * x))

private lemma renewal_of_derivative {r h C : ℝ} (hh : 0 ≤ h) {F G : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 h)) (hg : Measurable G)
    (hb : ∀ x ∈ Icc 0 h, |G x| ≤ C)
    (hd : ∀ x ∈ Ioo 0 h, HasDerivWithinAt F (r * G x - 2 * r * F x) (Ioi x) x) :
    F h = Real.exp (-(2 * r * h)) * F 0 +
      ∫ x in 0..h, renewalWeight r x * G (h - x) := by
  let W (x : ℝ) := Real.exp (2 * r * x)
  have hW : Continuous W := by unfold W; fun_prop
  have hD (x : ℝ) (hx : x ∈ Ioo 0 h) :
      HasDerivWithinAt (fun y => W y * F y) (W x * (r * G x)) (Ioi x) x := by
    have hw : HasDerivAt W (W x * (2 * r)) x := by
      unfold W
      simpa using ((hasDerivAt_id x).const_mul (2 * r)).exp
    convert hw.hasDerivWithinAt.mul (hd x hx) using 1
    ring
  have hi : IntervalIntegrable (fun x => W x * (r * G x)) volume 0 h := by
    have hC : ContinuousOn (fun x => W x * (|r| * C)) (Icc 0 h) := by fun_prop
    refine (hC.intervalIntegrable_of_Icc hh).mono_fun' ?_ ?_
    · exact (hW.measurable.mul (measurable_const.mul hg)).aestronglyMeasurable
    · rw [uIoc_of_le hh]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun x hx => by
          change ‖W x * (r * G x)‖ ≤ W x * (|r| * C)
          have hw : 0 < W x := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw]
          gcongr
          exact hb x (Ioc_subset_Icc_self hx))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hh
    (hW.continuousOn.mul hc) hD hi
  have hfun : (fun x => renewalWeight r x * G (h - x)) =
      fun x => Real.exp (-(2 * r * h)) * (W (h - x) * (r * G (h - x))) := by
    funext x
    unfold renewalWeight W
    have he : Real.exp (-(2 * r * h)) * Real.exp (2 * r * (h - x)) =
        Real.exp (-(2 * r * x)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => W x * (r * G x)) h,
    sub_self, sub_zero, hFTC]
  dsimp [W]
  simp only [mul_zero, Real.exp_zero, one_mul, mul_sub, ← mul_assoc]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

private lemma emptyMass_renewal {r q h : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hh : 0 ≤ h) :
    emptyMass r q h = Real.exp (-(2 * r * h)) * (1 - q) +
      ∫ x in 0..h, renewalWeight r x * (emptyMass r q (h - x) ^ 2 + 1) := by
  have hden (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + r * q * s := by positivity
  have hc : ContinuousOn (emptyMass r q) (Icc 0 h) := by
    unfold emptyMass
    refine continuousOn_const.sub (continuousOn_const.div ?_ fun s (hs : s ∈ Icc 0 h) =>
      (hden s hs.1).ne')
    fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 h) :
      HasDerivWithinAt (emptyMass r q)
        (r * (emptyMass r q s ^ 2 + 1) - 2 * r * emptyMass r q s) (Ioi s) s := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + r * q * y) (r * q) s := by
      simpa using ((hasDerivAt_id s).const_mul (r * q)).const_add 1
    have h2 := ((hasDerivAt_const s q).div h1 (hden s hs.1.le).ne').const_sub 1
    apply HasDerivAt.hasDerivWithinAt
    convert h2 using 1
    · rfl
    · unfold emptyMass
      field_simp [(hden s hs.1.le).ne']
      ring
  have hm : Measurable (fun x => emptyMass r q x ^ 2 + 1) :=
    ((measurable_emptyMass r q).pow_const 2).add measurable_const
  have hb (s : ℝ) (hs : s ∈ Icc 0 h) : |emptyMass r q s ^ 2 + 1| ≤ 2 := by
    obtain ⟨h0, h1⟩ := emptyMass_bounds hr.le hq hQ hs.1
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hzero : emptyMass r q 0 = 1 - q := by simp [emptyMass]
  simpa only [hzero] using renewal_of_derivative (r := r) hh hc hm hb hd

private lemma continuousOn_cutProduct {k h : ℝ} (hk : 0 ≤ k) (cuts : List ℝ) :
    ContinuousOn (fun s => cutProduct k s cuts) (Icc 0 h) := by
  induction cuts with
  | nil => exact continuousOn_const
  | cons x cuts ih =>
    have hm : Continuous fun s : ℝ => min s (max 0 x) := continuous_id.min continuous_const
    have hd : ContinuousOn (fun s => cutMass k s x) (Icc 0 h) := by
      unfold cutMass depthMass
      apply (continuous_const.mul hm).continuousOn.div
        (continuous_const.add (continuous_const.mul hm)).continuousOn
      intro s hs
      have hn : 0 ≤ min s (max 0 x) := le_min hs.1 (le_max_left _ _)
      exact (show 0 < 1 + k * min s (max 0 x) by positivity).ne'
    exact hd.mul ih

private lemma boxMass_renewal {r q h : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hQ : q ≤ 1) (hh : 0 ≤ h)
    (cuts : List ℝ) :
    boxMass r q h cuts = Real.exp (-(2 * r * h)) * (if cuts = [] then q else 0) +
      ∫ x in 0..h, renewalWeight r x * boxBirthMass r q (h - x) cuts := by
  have hk : 0 ≤ r * q := mul_nonneg hr.le hq
  have hden (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + r * q * s := by positivity
  have hc : ContinuousOn (fun s => boxMass r q s cuts) (Icc 0 h) := by
    have hc1 : ContinuousOn (oneMass r q) (Icc 0 h) := by
      unfold oneMass
      refine continuousOn_const.div ?_ fun s (hs : s ∈ Icc 0 h) =>
        pow_ne_zero _ (hden s hs.1).ne'
      fun_prop
    exact hc1.mul (continuousOn_cutProduct hk cuts)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 h) :
      HasDerivWithinAt (fun y => boxMass r q y cuts)
        (r * boxBirthMass r q s cuts - 2 * r * boxMass r q s cuts) (Ioi s) s := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + r * q * y) (r * q) s := by
      simpa using ((hasDerivAt_id s).const_mul (r * q)).const_add 1
    have hn := (hden s hs.1.le).ne'
    have h2 := (hasDerivAt_const s q).div (h1.pow 2) (pow_ne_zero 2 hn)
    have h3 := h2.hasDerivWithinAt.mul (hasDerivWithinAt_cutProduct hk hs.1 cuts)
    rw [boxBirthMass_eq]
    convert h3 using 1
    · rfl
    · simp only [boxMass, emptyMass, oneMass, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, zero_mul, zero_sub]
      field_simp [hn]
      ring
  have hb (s : ℝ) (hs : s ∈ Icc 0 h) : |boxBirthMass r q s cuts| ≤ 2 + cuts.length := by
    obtain ⟨h0, h1⟩ := boxBirthMass_bounds hr.le hq hQ hs.1 cuts
    rwa [abs_of_nonneg h0]
  have hzero : boxMass r q 0 cuts = if cuts = [] then q else 0 := by
    cases cuts with
    | nil => simp [boxMass, oneMass, cutProduct]
    | cons x xs => simp [boxMass, cutProduct, cutMass, depthMass]
  simpa only [hzero] using
    renewal_of_derivative (r := r) hh hc (measurable_boxBirthMass r q cuts) hb hd

private lemma integral_two_renewalWeight {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) :
    (∫ x in 0..h, 2 * renewalWeight r x) = 1 - Real.exp (-(2 * r * h)) := by
  have hrate : 0 < 2 * r := by positivity
  let _ := isProbabilityMeasure_expMeasure hrate
  have H := integral_expMeasure_Iic hr hh (fun _ => 1)
  have hpos : 0 ≤ 1 - Real.exp (-(2 * r * h)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate.le hh)))
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, expMeasure_Iic hr hh,
    ENNReal.toReal_ofReal hpos] at H
  rw [H]
  apply intervalIntegral.integral_congr
  intro x _
  unfold renewalWeight
  ring

private lemma renewal_unique {r H c : ℝ} (hr : 0 < r) (hH : 0 ≤ H) {f g A B : ℝ → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hbound : ∃ C : ℝ, ∀ x ∈ Icc 0 H, |A x| ≤ C ∧ |B x| ≤ C)
    (hf0 : ∀ h ∈ Icc 0 H, f h ∈ Icc (0 : ℝ) 1)
    (hg0 : ∀ h ∈ Icc 0 H, g h ∈ Icc (0 : ℝ) 1)
    (hf : ∀ h ∈ Icc 0 H, f h = Real.exp (-(2 * r * h)) * c +
      ∫ x in 0..h, renewalWeight r x * A (h - x))
    (hg : ∀ h ∈ Icc 0 H, g h = Real.exp (-(2 * r * h)) * c +
      ∫ x in 0..h, renewalWeight r x * B (h - x))
    (hL : ∀ h ∈ Icc 0 H, |A h - B h| ≤ 2 * |f h - g h|) : f H = g H := by
  obtain ⟨C, hC⟩ := hbound
  let δ := 1 - Real.exp (-(2 * r * H))
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by positivity) hH)))
  have hδ1 : δ < 1 := sub_lt_self _ (Real.exp_pos _)
  have hw (x : ℝ) : 0 ≤ renewalWeight r x := by unfold renewalWeight; positivity
  have hw1 (x : ℝ) (hx : 0 ≤ x) : renewalWeight r x ≤ r := by
    unfold renewalWeight
    exact mul_le_of_le_one_right hr.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hx)))
  have hW : Continuous (renewalWeight r) := by unfold renewalWeight; fun_prop
  have hpow (k : ℕ) : ∀ h ∈ Icc 0 H, |f h - g h| ≤ δ ^ k := by
    induction k with
    | zero =>
      intro h hh
      obtain ⟨hf0, hf1⟩ := hf0 h hh
      obtain ⟨hg0, hg1⟩ := hg0 h hh
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ k ih =>
      intro h hh
      have hsub (x : ℝ) (hx : x ∈ Icc 0 h) : h - x ∈ Icc 0 H :=
        ⟨sub_nonneg.mpr hx.2, (sub_le_self _ hx.1).trans hh.2⟩
      have hwInt (F : ℝ → ℝ) (hF : Measurable F)
          (hb : ∀ s ∈ Icc 0 H, |F s| ≤ C) :
          IntervalIntegrable (fun x => renewalWeight r x * F (h - x)) volume 0 h := by
        apply intervalIntegrable_bounded hh.1
          (hW.measurable.mul (hF.comp (measurable_const.sub measurable_id))) (C := r * C)
        intro x hx
        change |renewalWeight r x * F (h - x)| ≤ r * C
        rw [abs_mul, abs_of_nonneg (hw x)]
        exact (mul_le_mul_of_nonneg_left (hb _ (hsub x hx)) (hw x)).trans
          (mul_le_mul_of_nonneg_right (hw1 x hx.1)
            ((abs_nonneg _).trans (hb _ (hsub x hx))))
      have hia := hwInt A hA (fun x hx => (hC x hx).1)
      have hib := hwInt B hB (fun x hx => (hC x hx).2)
      have hi : IntervalIntegrable (fun x => (2 * renewalWeight r x) * δ ^ k) volume 0 h :=
        (continuous_const.mul hW |>.mul continuous_const).intervalIntegrable _ _
      rw [hf h hh, hg h hh, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hia hib]
      calc
        _ ≤ ∫ x in 0..h, (2 * renewalWeight r x) * δ ^ k := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hh.1
            (Filter.Eventually.of_forall fun x hx => ?_) hi
          change ‖renewalWeight r x * A (h - x) - renewalWeight r x * B (h - x)‖ ≤ _
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
          have hx' := hsub x (Ioc_subset_Icc_self hx)
          have he := (hL _ hx').trans (mul_le_mul_of_nonneg_left (ih _ hx') (by norm_num))
          calc
            _ ≤ renewalWeight r x * (2 * δ ^ k) := mul_le_mul_of_nonneg_left he (hw x)
            _ = _ := by ring
        _ = (1 - Real.exp (-(2 * r * h))) * δ ^ k := by
          rw [intervalIntegral.integral_mul_const, integral_two_renewalWeight hr hh.1]
        _ ≤ δ ^ (k + 1) := by
          rw [pow_succ']
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ0 _)
          apply sub_le_sub_left
          apply Real.exp_le_exp.mpr
          exact neg_le_neg (mul_le_mul_of_nonneg_left hh.2 (by positivity))
  have hz := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1)
    (Filter.Eventually.of_forall fun k => hpow k H ⟨hH, le_rfl⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

private lemma genealogyProb_empty_eq {r q H : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hH : 0 ≤ H) : genealogyProb r q H emptyCode = emptyMass r q H := by
  let F (s : ℝ) := genealogyProb r q s emptyCode
  let G (s : ℝ) := emptyMass r q s
  have hF (s : ℝ) : F s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hG (s : ℝ) (hs : 0 ≤ s) : G s ∈ Icc (0 : ℝ) 1 := emptyMass_bounds hr.le hq hQ hs
  refine renewal_unique (c := 1 - q) (f := F) (g := G)
    (A := fun s => F s ^ 2 + 1) (B := fun s => G s ^ 2 + 1) hr hH
    (((measurable_genealogyProb r q measurableSet_emptyCode).pow_const 2).add measurable_const)
    (((measurable_emptyMass r q).pow_const 2).add measurable_const)
    ⟨2, ?_⟩ (fun s _ => hF s) (fun s hs => hG s hs.1) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hf0, hf1⟩ := hF s
    obtain ⟨hg0, hg1⟩ := hG s hs.1
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg (by positivity)] <;> nlinarith
  · intro h hh
    have he0 : atomWeight none emptyCode = 1 := by simp [atomWeight, encode, sampleCount, emptyCode]
    have he1 : atomWeight (some []) emptyCode = 0 := by
      simp [atomWeight, encode, sampleCount, emptyCode]
    simpa [F, renewalWeight, he0, he1, joinedProb_empty] using
      genealogyProb_renewal hr hq hQ hh.1 measurableSet_emptyCode
  · exact fun _ hh => emptyMass_renewal hr hq hQ hh.1
  · intro s hs
    have he : F s ^ 2 + 1 - (G s ^ 2 + 1) = (F s + G s) * (F s - G s) := by ring
    rw [he, abs_mul, abs_of_nonneg (add_nonneg (hF s).1 (hG s hs.1).1)]
    have he' : F s + G s ≤ 2 := by linarith [(hF s).2, (hG s hs.1).2]
    exact mul_le_mul_of_nonneg_right he' (abs_nonneg _)

private lemma genealogyProb_box_eq {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (cuts : List ℝ) {H : ℝ} (hH : 0 ≤ H) :
    genealogyProb r q H (boxCode cuts) = boxMass r q H cuts := by
  suffices aux : ∀ m (xs : List ℝ), xs.length = m → ∀ s ≥ 0,
      genealogyProb r q s (boxCode xs) = boxMass r q s xs from
    aux cuts.length cuts rfl H hH
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hm h hh
    let F (s : ℝ) := genealogyProb r q s (boxCode xs)
    let G (s : ℝ) := boxMass r q s xs
    let A (s : ℝ) := joinedProb r q s (boxCode xs)
    let B (s : ℝ) := boxBirthMass r q s xs
    have hF (s : ℝ) : F s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hG (s : ℝ) (hs : 0 ≤ s) : G s ∈ Icc (0 : ℝ) 1 := boxMass_bounds hr.le hq hQ hs xs
    refine renewal_unique (c := if xs = [] then q else 0) (f := F) (g := G) (A := A) (B := B)
      hr hh (measurable_joinedProb r q (measurableSet_boxCode xs))
      (measurable_boxBirthMass r q xs) ⟨2 + xs.length, ?_⟩ (fun s _ => hF s)
      (fun s hs => hG s hs.1) ?_ (fun _ hs => boxMass_renewal hr hq hQ hs.1 xs) ?_
    · intro s hs
      have h0 : A s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
      have h1 := boxBirthMass_bounds hr.le hq hQ hs.1 xs
      rw [abs_of_nonneg h0.1, abs_of_nonneg h1.1]
      exact ⟨h0.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) xs.length]), h1.2⟩
    · intro s hs
      have hnone : atomWeight none (boxCode xs) = 0 := by
        simp [atomWeight, boxCode, encode, sampleCount]
      have hone : atomWeight (some []) (boxCode xs) = if xs = [] then 1 else 0 := by
        cases xs <;> simp [atomWeight, boxCode, encode, sampleCount]
      have he : q * (if xs = [] then (1 : ℝ) else 0) = if xs = [] then q else 0 := by
        split_ifs <;> simp
      simpa [F, A, renewalWeight, hnone, hone, he] using
        genealogyProb_renewal hr hq hQ hs.1 (measurableSet_boxCode xs)
    · intro s hs
      have hb : A s - B s = 2 * emptyMass r q s * (F s - G s) := by
        unfold A B
        rw [joinedProb_box, genealogyProb_empty_eq hr hq hQ hs.1, boxBirthMass]
        have he (i : Fin xs.length) :
            genealogyProb r q s (boxCode (xs.take i)) = boxMass r q s (xs.take i) := by
          apply ih _ _ _ rfl s hs.1
          rw [List.length_take, ← hm, min_eq_left i.isLt.le]
          exact i.isLt
        have he' (i : Fin xs.length) :
            genealogyProb r q s (boxCode (xs.drop (i.val + 1))) =
              boxMass r q s (xs.drop (i.val + 1)) := by
          apply ih _ _ _ rfl s hs.1
          rw [List.length_drop, ← hm]
          have := i.isLt
          omega
        simp_rw [he, he']
        unfold F G
        ring
      obtain ⟨h0, h1⟩ := emptyMass_bounds hr.le hq hQ hs.1
      rw [hb, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-! ### Conditioning and rescaling the depth vector -/

private lemma depthMass_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < depthMass p x := by unfold depthMass; positivity

private lemma cutMass_mul {k h S : ℝ} (hS : 0 < S) (x : ℝ) :
    cutMass k h (S * x) = depthMass (k * S) (min (h / S) (max 0 x)) := by
  have he : S * min (h / S) (max 0 x) = min h (max 0 (S * x)) := by
    rw [mul_min_of_nonneg _ _ hS.le, mul_max_of_nonneg _ _ hS.le, mul_zero]
    congr 1
    field_simp
  rw [cutMass, ← he]
  unfold depthMass
  rw [mul_assoc]

private lemma cutMass_eq_measure_mul {k h S : ℝ} (hk : 0 < k) (hh : 0 < h) (hS : 0 < S)
    (x : ℝ) :
    ENNReal.ofReal (cutMass k h (S * x)) =
      ENNReal.ofReal (depthMass k h) * nodeDepthLaw (k * S) (h / S) (Iio x) := by
  have he : k * S * (h / S) = k * h := by field_simp
  rw [nodeDepthLaw_Iio (mul_pos hk hS) (div_pos hh hS), he, ← ENNReal.ofReal_mul
    (depthMass_nonneg hk.le hh.le), cutMass_mul hS]
  congr 1
  have hz : 0 < 1 + k * h := by positivity
  have hn : 0 < k * h := by positivity
  unfold depthMass
  field_simp

private def finiteSpanning_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (range Iio) where
  set n := Iio (n : ℝ)
  set_mem n := mem_range_self (n : ℝ)
  finite n := measure_lt_top _ _
  spanning := by
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt x

private lemma map_conditioned_eq_pi {r q h S : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hQ : q ≤ 1) (hh : 0 < h) (hS : 0 < S) {n : ℕ} (hn : 1 ≤ n) :
    Measure.map (nodeDepths r q h S n) (conditionedLaw r q h n) =
      Measure.pi (fun _ : Fin (n - 1) => nodeDepthLaw (r * q * S) (h / S)) := by
  classical
  let D := nodeDepthLaw (r * q * S) (h / S)
  let _ : IsProbabilityMeasure D :=
    probability_nodeDepthLaw (by positivity) (div_pos hh hS)
  let E : Set BirthDeathNoise := {u | sampleCount (genealogy r q h u) = n}
  let X := nodeDepths r q h S n
  let a := ENNReal.ofReal (oneMass r q h)
  let b := ENNReal.ofReal (depthMass (r * q) h)
  let C := a * b ^ (n - 1)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (show 0 < oneMass r q h by
    unfold oneMass; positivity)).ne'
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (depthMass_pos (mul_pos hr hq) hh)).ne'
  have hC : C ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hb)
  have hCt : C ≠ ∞ := by unfold C a b; finiteness
  let ν := C⁻¹ • (noiseLaw.restrict E).map X
  have hX : Measurable X := measurable_nodeDepths
  have hmap : Measure.pi (fun _ : Fin (n - 1) => D) = ν := by
    refine Measure.pi_eq_generateFrom (C := fun _ => range Iio)
      (fun _ => by rw [← borel_eq_generateFrom_Iio]; rfl)
      (fun _ => isPiSystem_Iio) (fun _ => finiteSpanning_Iio _) ?_
    intro T hT
    choose x hx using hT
    have hT' : T = fun i => Iio (x i) := funext fun i => (hx i).symm
    subst T
    let cuts := List.ofFn fun i => S * x i
    have hp : X ⁻¹' univ.pi (fun i => Iio (x i)) ∩ E =
        genealogyEvent r q h (boxCode cuts) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_Iio, genealogyEvent, boxCode,
        mem_ofPred_eq, encode, E]
      have hc : cuts.length + 1 = n :=
        (congrArg (· + 1) (List.length_ofFn (f := fun i => S * x i))).trans
          (Nat.sub_add_cancel hn)
      rw [and_comm, hc]
      refine and_congr_right fun _ => ?_
      simp only [X, nodeDepths, div_lt_iff₀ hS]
      constructor
      · intro ht i
        let j : Fin (n - 1) := Fin.cast (List.length_ofFn (f := fun i => S * x i)) i
        have hk : cuts[i] = S * x j := List.getElem_ofFn i.isLt
        rw [hk, mul_comm S]
        exact ht j
      · intro ht i
        let j : Fin cuts.length := Fin.cast (List.length_ofFn (f := fun i => S * x i)).symm i
        have hk : cuts[j] = S * x i := List.getElem_ofFn j.isLt
        have hj := ht j
        rw [hk, mul_comm S] at hj
        exact hj
    have hcp : ENNReal.ofReal (cutProduct (r * q) h cuts) =
        b ^ (n - 1) * ∏ i, D (Iio (x i)) := by
      unfold cutProduct cuts
      rw [List.map_ofFn, List.prod_ofFn, ENNReal.ofReal_prod_of_nonneg]
      · simp_rw [Function.comp_apply, cutMass_eq_measure_mul (mul_pos hr hq) hh hS]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · exact fun _ _ => depthMass_nonneg (mul_pos hr hq).le (le_min hh.le (le_max_left _ _))
    have hhP : noiseLaw (genealogyEvent r q h (boxCode cuts)) =
        C * ∏ i, D (Iio (x i)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top noiseLaw _)]
      change ENNReal.ofReal (genealogyProb r q h (boxCode cuts)) = _
      rw [genealogyProb_box_eq hr hq.le hQ cuts hh.le, boxMass, ENNReal.ofReal_mul
        (show 0 ≤ oneMass r q h by unfold oneMass; positivity), hcp]
      exact (mul_assoc _ _ _).symm
    change ν (univ.pi (fun i => Iio (x i))) = _
    unfold ν
    rw [smul_apply, smul_eq_mul, Measure.map_apply hX
      (MeasurableSet.univ_pi fun _ => measurableSet_Iio),
      Measure.restrict_apply (hX (MeasurableSet.univ_pi fun _ => measurableSet_Iio)),
      hp, hhP, ENNReal.inv_mul_cancel_left hC hCt]
  have hcount : noiseLaw E = C := by
    have he := congrArg (fun μ : Measure (Fin (n - 1) → ℝ) => μ univ) hmap
    have h1 : 1 = C⁻¹ * noiseLaw E := by
      simpa [ν, smul_apply, smul_eq_mul,
        Measure.map_apply hX MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ]
        using he
    calc
      noiseLaw E = C * (C⁻¹ * noiseLaw E) := (ENNReal.mul_inv_cancel_left hC hCt).symm
      _ = C := by rw [← h1, mul_one]
  change Measure.map X ((noiseLaw E)⁻¹ • noiseLaw.restrict E) = _
  rw [hcount, Measure.map_smul _ hX.aemeasurable]
  exact hmap.symm


end Helpers

/-- **Achaz–Delaporte–Lambert, arXiv:1407.7720v1, Theorem 2.1 and Remark 2.2.**
Start a planar critical birth–death tree with birth and death rates `1` at time `N * t` before
observation, independently sample its extant individuals with probability `p / N`, divide times
by `N`, and condition on sample size `n`. For `N,t > 0`, `0 < p < N`, and `n ≥ 1`, the consecutive
divergence depths are mutually independent with common density
`p / (1 + p*x)^2 * (1 + p*t) / (p*t)` on `(0,t)`. Their joint law equals that of the full extant
genealogy of a rate-`p` critical birth–death tree at time `t`, conditioned on `n` extant
individuals.
In particular, this joint law is independent of `N`.

Preprint: G. Achaz, C. Delaporte and A. Lambert, "Sample genealogy and mutational patterns for
critical branching populations", arXiv:1407.7720v1, Section 1.2 (model) and Section 2.1,
Theorem 2.1 and Remark 2.2, https://arxiv.org/abs/1407.7720v1.
Published article: C. Delaporte, G. Achaz and A. Lambert, "Mutational pattern of a sample from a
critical branching population", Journal of Mathematical Biology 73 (2016), 627–664,
https://doi.org/10.1007/s00285-015-0964-2. -/
public theorem nodeDepths_iid (N p t : ℝ) (n : ℕ) (hN : 0 < N) (hp : 0 < p)
    (hpN : p < N) (ht : 0 < t) (hn : 1 ≤ n) :
    iIndepFun (fun i : Fin (n - 1) => fun u => nodeDepths 1 (p / N) (N * t) N n u i)
      (conditionedLaw 1 (p / N) (N * t) n) ∧
    (∀ i : Fin (n - 1),
      HasLaw (fun u => nodeDepths 1 (p / N) (N * t) N n u i) (nodeDepthLaw p t)
        (conditionedLaw 1 (p / N) (N * t) n)) ∧
    Measure.map (nodeDepths 1 (p / N) (N * t) N n)
        (conditionedLaw 1 (p / N) (N * t) n) =
      Measure.map (nodeDepths p 1 t 1 n) (conditionedLaw p 1 t n)
    := by
  have hpt : 1 * (p / N) * N = p := by field_simp
  have htt : (N * t) / N = t := by field_simp
  have hL : Measure.map (nodeDepths 1 (p / N) (N * t) N n)
      (conditionedLaw 1 (p / N) (N * t) n) =
      Measure.pi (fun _ : Fin (n - 1) => nodeDepthLaw p t) := by
    rw [map_conditioned_eq_pi zero_lt_one (div_pos hp hN) ((div_le_one hN).2 hpN.le)
      (mul_pos hN ht) hN hn, hpt, htt]
  have hR : Measure.map (nodeDepths p 1 t 1 n) (conditionedLaw p 1 t n) =
      Measure.pi (fun _ : Fin (n - 1) => nodeDepthLaw p t) := by
    simpa using map_conditioned_eq_pi hp zero_lt_one le_rfl ht zero_lt_one hn
  have hX : Measurable (nodeDepths 1 (p / N) (N * t) N n) := measurable_nodeDepths
  let _ := probability_nodeDepthLaw hp ht
  let _ : IsProbabilityMeasure (conditionedLaw 1 (p / N) (N * t) n) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mp (hL.symm ▸ inferInstance)
  have hm (i : Fin (n - 1)) :
      HasLaw (fun u => nodeDepths 1 (p / N) (N * t) N n u i) (nodeDepthLaw p t)
        (conditionedLaw 1 (p / N) (N * t) n) := by
    refine ⟨(hX.eval (a := i)).aemeasurable, ?_⟩
    change Measure.map ((fun f => f i) ∘ nodeDepths 1 (p / N) (N * t) N n) _ = _
    rw [← Measure.map_map (measurable_pi_apply i) hX, hL]
    exact (measurePreserving_eval (μ := fun _ : Fin (n - 1) => nodeDepthLaw p t) i).map_eq
  refine ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hm hX.aemeasurable).mpr
    ⟨hX.aemeasurable, ?_⟩, hm, hL.trans hR.symm⟩
  rw [Measure.infinitePi_eq_pi, hL]

end WantedExt.Biology.CriticalBirthDeathSampleWanted
