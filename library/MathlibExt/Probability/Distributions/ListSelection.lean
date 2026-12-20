/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import MathlibExt.Probability.WeightLaw
import Mathlib.Data.Fintype.Card

/-!
# Drawing from a finite distribution with one uniform variable

Given weights `p y ≥ 0` on the elements of a list `l` without repetitions and a number `v`,
`listSelect d p l v` scans `l` and returns the first `y` with `v ≤ p y`, after subtracting the
weights of the elements before it from `v` (and `d` if there is none). When `v` is uniform on
`(0, ∑_{y ∈ l} p y]`, each `y ∈ l` is returned with probability proportional to `p y`: the
selected element is `y` on an interval of length `p y` (`volume_listSelect_eq`). This is
inverse-transform sampling from a finite distribution.

## Main definitions

* `ProbabilityTheory.listSelect d p l v`: the element of `l` selected by `v`.
* `ProbabilityTheory.finSelect d p v`: the same, scanning all elements of a finite type.

## Main results

* `listSelect_mem`: for `v ∈ (0, ∑_{y ∈ l} p y]` the selected element belongs to `l`.
* `volume_listSelect_eq`: the set of `v ∈ (0, ∑_{y ∈ l} p y]` selecting `y` has length `p y`.
* `measurable_listSelect`: the selection is jointly measurable in measurable weights and `v`.
* `map_finSelect`: for a probability vector `p` on a finite type, the law of `finSelect d p V`
  for `V` uniform on `(0, 1]` is `weightLaw p = ∑_y p y δ_y`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

variable {Y : Type*}

/-- The element of the list `l` selected by `v` with weights `p`: the head `y` if `v ≤ p y`,
and otherwise the element of the tail selected by `v - p y`; the default `d` for the empty
list. For `v ∈ (0, ∑_{y ∈ l} p y]` and nonnegative weights it is an element of `l`
(`listSelect_mem`), and for a list `l` without repetitions (`l.Nodup`) and `v` uniform on
`(0, ∑_{y ∈ l} p y]`, each `y ∈ l` is selected with probability proportional to `p y`
(`volume_listSelect_eq`). -/
def listSelect (d : Y) (p : Y → ℝ) : List Y → ℝ → Y
  | [], _ => d
  | y :: l, v => if v ≤ p y then y else listSelect d p l (v - p y)

variable {d : Y} {p : Y → ℝ}

/-- For nonnegative weights and `v ∈ (0, ∑_{y ∈ l} p y]`, the selected element belongs to `l`. -/
theorem listSelect_mem (hp : ∀ y, 0 ≤ p y) :
    ∀ (l : List Y) {v : ℝ}, v ∈ Ioc 0 (l.map p).sum → listSelect d p l v ∈ l
  | [], v, hv => by simp only [List.map_nil, List.sum_nil, mem_Ioc] at hv; linarith [hv.1, hv.2]
  | z :: l, v, hv => by
    simp only [List.map_cons, List.sum_cons, mem_Ioc] at hv
    simp only [listSelect]
    split_ifs with hvz
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (listSelect_mem hp l ⟨?_, ?_⟩) <;> linarith [not_le.1 hvz]

/-- **Inverse-transform sampling**: for a list without repetitions and nonnegative weights,
the set of `v ∈ (0, ∑_{y ∈ l} p y]` that select a given `y ∈ l` has Lebesgue measure `p y`. -/
theorem volume_listSelect_eq (hp : ∀ y, 0 ≤ p y) :
    ∀ (l : List Y), l.Nodup → ∀ y ∈ l,
      volume ({v | listSelect d p l v = y} ∩ Ioc 0 (l.map p).sum) = ENNReal.ofReal (p y)
  | [], _, y, hy => by simp at hy
  | z :: l, hnd, y, hy => by
    have hT : 0 ≤ (l.map p).sum := List.sum_nonneg fun x hx => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact hp w
    obtain ⟨hzl, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hyz : y = z
    · subst hyz
      have hset : {v | listSelect d p (y :: l) v = y} ∩ Ioc 0 (p y + (l.map p).sum) =
          Ioc 0 (p y) := by
        ext v
        simp only [listSelect, mem_inter_iff, mem_ofPred_eq, mem_Ioc]
        constructor
        · rintro ⟨hsel, hv0, hv1⟩
          refine ⟨hv0, ?_⟩
          by_contra hvy
          rw [ite_eq_right hvy] at hsel
          have hmem := listSelect_mem (d := d) hp l
            (v := v - p y) ⟨by linarith [not_le.1 hvy], by linarith⟩
          rw [hsel] at hmem
          exact hzl hmem
        · rintro ⟨hv0, hv1⟩
          exact ⟨by rw [ite_eq_left hv1], hv0, by linarith⟩
      rw [hset, Real.volume_Ioc, sub_zero]
    · have hyl : y ∈ l := (List.mem_cons.1 hy).resolve_left hyz
      have hset : {v | listSelect d p (z :: l) v = y} ∩ Ioc 0 (p z + (l.map p).sum) =
          (fun v => v + -p z) ⁻¹' ({w | listSelect d p l w = y} ∩ Ioc 0 (l.map p).sum) := by
        ext v
        simp only [listSelect, mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_preimage,
          ← sub_eq_add_neg]
        by_cases hvz : v ≤ p z
        · rw [ite_eq_left hvz]
          constructor
          · rintro ⟨h, -⟩; exact absurd h.symm hyz
          · rintro ⟨-, h, -⟩; linarith
        · rw [ite_eq_right hvz]
          constructor
          · rintro ⟨h, -, h2⟩; exact ⟨h, by linarith [not_le.1 hvz], by linarith⟩
          · rintro ⟨h, -, h2⟩; exact ⟨h, by linarith [not_le.1 hvz, hp z], by linarith⟩
      rw [hset, measure_preimage_add_right]
      exact volume_listSelect_eq hp l hnd' y hyl

/-- The selection is jointly measurable in the parameter of measurable weights and in `v`. -/
theorem measurable_listSelect [MeasurableSpace Y] {α : Type*} [MeasurableSpace α]
    {q : α → Y → ℝ} (hq : ∀ y, Measurable fun a => q a y) :
    ∀ l : List Y, Measurable fun x : α × ℝ => listSelect d (q x.1) l x.2
  | [] => measurable_const
  | z :: l => by
    simp only [listSelect]
    exact Measurable.ite (measurableSet_le measurable_snd ((hq z).comp measurable_fst))
      measurable_const ((measurable_listSelect hq l).comp
        (measurable_fst.prodMk (measurable_snd.sub ((hq z).comp measurable_fst))))

/-! ### Finite types -/

variable [Fintype Y]

/-- The element of the finite type `Y` selected by `v` with weights `p`, scanning `Y` in the
order of `Finset.univ.toList`. -/
def finSelect (d : Y) (p : Y → ℝ) (v : ℝ) : Y :=
  listSelect d p (Finset.univ : Finset Y).toList v

/-- For a probability vector `p` on a finite type, the set of `v ∈ (0, 1]` selecting `y` has
Lebesgue measure `p y`. -/
theorem volume_finSelect_eq (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (y : Y) :
    volume ({v | finSelect d p v = y} ∩ Ioc 0 1) = ENNReal.ofReal (p y) := by
  have h := volume_listSelect_eq (d := d) hp (Finset.univ : Finset Y).toList
    (Finset.nodup_toList _) y (Finset.mem_toList.2 (Finset.mem_univ y))
  rwa [Finset.sum_map_toList, hsum] at h

/-- **Law of the selected element**: for a probability vector `p` on a finite measurable space `Y`
with measurable singletons (`[MeasurableSingletonClass Y]`) and `V` uniform on `(0, 1]`,
`finSelect d p V` has the law `weightLaw p = ∑_y p y δ_y`. -/
theorem map_finSelect [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)).map (finSelect d p) = MathlibExt.Probability.weightLaw p := by
  classical
  rw [MathlibExt.Probability.weightLaw]
  have hmeas : Measurable (finSelect d p) := by
    have := measurable_listSelect (d := d) (α := Unit) (q := fun _ => p)
      (fun _ => measurable_const) (Finset.univ : Finset Y).toList
    exact this.comp ((measurable_const (a := ())).prodMk measurable_id)
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), sum_apply Finset.univ]
  simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have hU : finSelect d p ⁻¹' s ∩ Ioc 0 1 =
      ⋃ y ∈ (Finset.univ.filter (· ∈ s)), {v | finSelect d p v = y} ∩ Ioc 0 1 := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨_, hi, he, h⟩ => ⟨he ▸ hi, h⟩⟩
  rw [hU, measure_biUnion_finset]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y => y ∉ s),
        ENNReal.ofReal (p y) * s.indicator 1 y = 0 :=
      Finset.sum_eq_zero fun y hy => by
        rw [indicator_of_notMem (Finset.mem_filter.1 hy).2, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [indicator_of_mem (Finset.mem_filter.1 hy).2, Pi.one_apply, mul_one,
      volume_finSelect_eq hp hsum]
  · intro y _ z _ hyz
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_left.2 fun v hv hv' => hyz (hv.symm.trans hv'))
  · intro y _
    exact ((measurableSet_singleton y).preimage hmeas).inter measurableSet_Ioc

end ProbabilityTheory
