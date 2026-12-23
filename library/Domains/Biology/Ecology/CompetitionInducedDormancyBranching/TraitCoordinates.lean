/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Measurable coordinates for finite lists of real traits

The measurable space on real lists is pulled back from their length and coordinate vector in
`Σ n, Fin n → ℝ`. Measurability out of this space can be checked separately at each length;
length, padded coordinates, prepending, appending, and deduplication are measurable. For lists
of length one or two, the width of the first two padded coordinates equals the metric diameter
of the set of listed traits.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

/-- Lists of traits carry the measurable structure of their length and coordinate vector. -/
local instance instTraitListMeasurableSpace : MeasurableSpace (List ℝ) :=
  MeasurableSpace.comap (fun s : List ℝ => (⟨s.length, s.get⟩ : Σ n : ℕ, Fin n → ℝ))
    inferInstance

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitListMeasurability
attribute [local instance] instTraitListMeasurableSpace
open MeasureTheory Set

/-- For each fixed `k`, forming `List.ofFn X` is measurable on the product space `Fin k → ℝ`. -/
theorem measurable_ofFn (k : ℕ) : Measurable (List.ofFn (n := k) (α := ℝ)) := by
  apply measurable_comap_iff.mpr
  have he (X : Fin k → ℝ) : List.equivSigmaTuple (List.ofFn X) = ⟨k, X⟩ :=
    (List.equivSigmaTuple (α := ℝ)).apply_symm_apply ⟨k, X⟩
  change Measurable (fun X : Fin k → ℝ => List.equivSigmaTuple (List.ofFn X))
  simp only [he]
  exact Measurable.of_le_map (iInf_le _ k)

/-- If `f (List.ofFn X)` is measurable in `X : Fin k → ℝ` at every length `k`, then `f` is
measurable on real trait lists. -/
theorem measurable_by_length {β : Type*} [MeasurableSpace β] {f : List ℝ → β}
    (hf : ∀ k, Measurable (fun X : Fin k → ℝ => f (List.ofFn X))) : Measurable f := by
  intro s hs
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{p : Σ k : ℕ, Fin k → ℝ | f (List.ofFn p.2) ∈ s}, ?_, ?_⟩
  · apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    exact hf k hs
  · ext l
    change f (List.ofFn l.get) ∈ s ↔ f l ∈ s
    rw [List.ofFn_get]

-- A list-valued map of measurable length is measurable if on each length stratum it agrees
-- with a measurable map on the entire source space.
private theorem measurable_by_pieces {α : Type*} [MeasurableSpace α] {g : α → List ℝ}
    (hlen : Measurable (fun x => (g x).length)) (F : (k : ℕ) → α → List ℝ)
    (hF : ∀ k, Measurable (F k)) (heq : ∀ x, F (g x).length x = g x) : Measurable g := by
  intro s hs
  have he : g ⁻¹' s = ⋃ k : ℕ, (fun x => (g x).length) ⁻¹' {k} ∩ F k ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨(g x).length, rfl, (heq x).symm ▸ hx⟩
    · rintro ⟨k, rfl, h⟩
      rwa [heq] at h
  rw [he]
  exact MeasurableSet.iUnion fun k => (hlen (measurableSet_singleton _)).inter (hF k hs)

/-- The measurable length coordinate of a trait list. -/
theorem measurable_length : Measurable (List.length (α := ℝ)) := by
  apply measurable_by_length
  intro k
  simpa only [List.length_ofFn] using (measurable_const (a := k) : Measurable (fun _ : Fin k → ℝ =>
      k))

/-- Evaluation at the fixed natural index `i`, returning zero if absent, is measurable. -/
theorem measurable_coord (i : ℕ) : Measurable (fun l : List ℝ => l[i]?.getD 0) := by
  apply measurable_by_length
  intro k
  by_cases h : i < k
  · simp only [List.getElem?_ofFn, h, dite_eq_left, Option.getD_some]
    exact measurable_pi_apply (⟨i, h⟩ : Fin k)
  · simp [h]

-- A list-valued map with measurable length and measurable zero-padded coordinates at every
-- index is measurable.
private theorem measurable_from_coords {α : Type*} [MeasurableSpace α] {g : α → List ℝ}
    (hlen : Measurable (fun x => (g x).length)) (hcoord : ∀ i : ℕ, Measurable (fun x =>
      (g x)[i]?.getD 0)) :
    Measurable g := by
  let F (k : ℕ) (x : α) := List.ofFn fun i : Fin k => (g x)[(i : ℕ)]?.getD 0
  apply measurable_by_pieces hlen F (fun k => (measurable_ofFn k).comp (Measurable.of_eval (fun i =>
      hcoord i)))
  intro x
  have he (i : Fin (g x).length) : (g x)[(i : ℕ)]?.getD 0 = (g x).get i := by simp [i.isLt]
  dsimp only [F]
  simp_rw [he]
  exact List.ofFn_get _

/-- Prepending a measurable trait to a measurable list preserves measurability. -/
theorem measurable_cons {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → List ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x :: g x) := by
  apply measurable_from_coords
  · exact (measurable_length.comp hg).add_const 1
  · intro i
    cases i with
    | zero => simpa using hf
    | succ n => simpa [Function.comp_def] using (measurable_coord n).comp hg

/-- Appending a measurable trait to a measurable list yields a measurable list. -/
theorem measurable_snoc {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → List ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => g x ++ [f x]) := by
  let F (n : ℕ) (x : α) := List.ofFn fun i : Fin n =>
    if (i : ℕ) + 1 = n then f x else (g x)[(i : ℕ)]?.getD 0
  have hlen : Measurable (fun x => (g x ++ [f x]).length) := by
    simpa using (measurable_length.comp hg).add_const 1
  apply measurable_by_pieces hlen F
  · intro n
    apply (measurable_ofFn n).comp
    apply Measurable.of_eval
    intro i
    by_cases hh : (i : ℕ) + 1 = n
    · simpa only [hh, ite_true] using hf
    · simpa only [hh, ite_false, Function.comp_def] using (measurable_coord i).comp hg
  · intro x
    have he (i : Fin (g x).length) : (if (i : ℕ) + 1 = (g x).length + 1 then f x else (g x)[(i :
      ℕ)]?.getD 0) = (g x).get i := by
      have hne : (i : ℕ) ≠ (g x).length := Nat.ne_of_lt i.isLt
      simp [hne, i.isLt]
    simp only [List.length_append, List.length_singleton, F]
    rw [List.ofFn_succ']
    simp only [Fin.val_castSucc, Fin.val_last, he, ite_true, List.ofFn_get, List.concat_eq_append]

/-- Removing repeated traits (retaining their last occurrences) is measurable. -/
theorem measurable_dedup : Measurable (List.dedup (α := ℝ)) := by
  apply measurable_by_length
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let tail (X : Fin (k + 1) → ℝ) (i : Fin k) := X i.succ
    have ht : Measurable tail := Measurable.of_eval fun i => measurable_pi_apply i.succ
    have he : MeasurableSet {X : Fin (k + 1) → ℝ | X 0 ∈ List.ofFn (tail X)} := by
      have hrepr : {X : Fin (k + 1) → ℝ | X 0 ∈ List.ofFn (tail X)} =
          ⋃ i : Fin k, {X : Fin (k + 1) → ℝ | X i.succ = X 0} := by
        ext X
        simp [List.mem_ofFn, tail]
      rw [hrepr]
      exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (measurable_pi_apply i.succ)
        (measurable_pi_apply 0)
    simp only [List.ofFn_succ, List.dedup_cons]
    exact Measurable.ite he (ih.comp ht) (measurable_cons (measurable_pi_apply 0) (ih.comp ht))

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitListMeasurability

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitInterval
open MeasureTheory Set TraitListMeasurability
attribute [local instance] instTraitListMeasurableSpace

/-- The first listed trait, or zero for the empty list. -/
def fstT (s : List ℝ) := s[0]?.getD 0
/-- The second listed trait, or `fstT s` when there is no second trait. -/
def sndT (s : List ℝ) := s[1]?.getD (fstT s)
/-- The smaller of the first two padded traits; on a nonempty list of length at most two this
is its minimum. -/
def lo (s : List ℝ) := min (fstT s) (sndT s)
/-- The larger of the first two padded traits; on a nonempty list of length at most two this
is its maximum. -/
def hi (s : List ℝ) := max (fstT s) (sndT s)
/-- The difference between the larger and smaller of the first two padded traits. For a
singleton or pair this is the diameter of its support. -/
def width (s : List ℝ) := hi s - lo s


/-- The first coordinate is measurable. -/
@[fun_prop] theorem meas_fst : Measurable fstT := measurable_coord 0
/-- The padded second coordinate is measurable. -/
@[fun_prop] theorem meas_snd : Measurable sndT := by
  have he (s : List ℝ) : sndT s = if 1 < s.length then s[1]?.getD 0 else fstT s := by
    by_cases h : 1 < s.length <;> simp [sndT, h]
  change Measurable (fun s => sndT s)
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_length) (measurable_coord 1)
      meas_fst
/-- The lesser of the two coordinates is measurable. -/
@[fun_prop] theorem meas_lo : Measurable lo := meas_fst.min meas_snd
/-- The greater of the two coordinates is measurable. -/
@[fun_prop] theorem meas_hi : Measurable hi := meas_fst.max meas_snd
/-- Endpoint separation is measurable. -/
@[fun_prop] theorem meas_width : Measurable width := meas_hi.sub meas_lo

/-- The first coordinate recovers a lone resident. -/
@[simp] theorem fst_single (x : ℝ) : fstT [x] = x := rfl
/-- Padding repeats the lone resident. -/
@[simp] theorem snd_single (x : ℝ) : sndT [x] = x := rfl
/-- The first coordinate of a pair. -/
@[simp] theorem fst_pair (x y : ℝ) : fstT [x, y] = x := rfl
/-- The second coordinate of a pair. -/
@[simp] theorem snd_pair (x y : ℝ) : sndT [x, y] = y := rfl


/-- A singleton has zero width. -/
@[simp] theorem width_single (x : ℝ) : width [x] = 0 := by simp [width, lo, hi]
/-- The width of a pair is its absolute separation. -/
@[simp] theorem width_pair (x y : ℝ) : width [x, y] = |y - x| := by
  rcases le_total x y with h | h
  · simp [width, lo, hi, h, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [width, lo, hi, h, abs_of_nonpos (sub_nonpos.mpr h)]

/-- A list of length one equals the singleton containing its first coordinate. -/
theorem as_single {s : List ℝ} (h : s.length = 1) : s = [fstT s] := by
  cases s with
  | nil => simp at h
  | cons a l => cases l <;> simp_all

/-- A list of length two consists of its first and second coordinates in that order. -/
theorem as_pair {s : List ℝ} (h : s.length = 2) : s = [fstT s, sndT s] := by
  cases s with
  | nil => simp at h
  | cons a l => cases l with
    | nil => simp at h
    | cons b l => cases l <;> simp_all

/-- For a list of length one or two, the metric diameter of its set of members equals `width`. -/
theorem diam_eq_width {s : List ℝ} (hs : s.length = 1 ∨ s.length = 2) : Metric.diam {x | x ∈ s} =
    width s := by
  rcases hs with h | h
  · conv_lhs => rw [as_single h]
    have w := congrArg width (as_single h)
    simpa using w.symm
  · have hp := as_pair h
    have H (x y : ℝ) : Metric.diam {t | t ∈ [x, y]} = width [x, y] := by
      have he : {t | t ∈ [x, y]} = {x, y} := by ext; simp
      rw [he, Metric.diam_pair, Real.dist_eq, width_pair, abs_sub_comm]
    exact hp ▸ H _ _

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitInterval
