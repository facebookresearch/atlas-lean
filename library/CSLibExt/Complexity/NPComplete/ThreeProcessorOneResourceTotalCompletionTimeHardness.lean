/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME with one resource and three
processors is NP-complete

Source:
J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource
constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24,
doi:10.1016/0166-218X(83)90012-4 (Section 4.1: the strong NP-hardness of
`P3 | res1··, p_j = 1 | C_max`, their Theorem 4, carries over to `ΣC_j`);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED
COMPLETION TIME, pp. 240-241, comment: "If resources are allowed, the same subcases mentioned
under RESOURCE CONSTRAINED SCHEDULING are NP-complete, even for equal weights [Blazewicz,
1977a]", and [SS10] RESOURCE CONSTRAINED SCHEDULING, p. 239, comment: "NP-complete in the strong
sense, even if `r = 1` and `m = 3`".
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingSatDecPolyManyOneRedThreeProcessorOneResourceScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.List.GetD

/-!
# RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME with one resource and three
processors is NP-complete

INSTANCE: a set `T` of tasks, each having length `l(t) = 1` and weight `w(t) = 1`, `m = 3`
processors, `r = 1` resource with bound `B_1 ∈ ℤ⁺`, a resource requirement `R_1(t)` with
`0 ≤ R_1(t) ≤ B_1` for each task `t`, and a positive integer `K`.
QUESTION: is there a 3-processor schedule `σ` for `T` that obeys the resource constraint, i.e.,
such that for all `u ≥ 0`, if `S(u)` is the set of all `t ∈ T` for which
`σ(t) ≤ u < σ(t) + l(t)`, then the sum of `R_1(t)` over all `t ∈ S(u)` is at most `B_1`, and
such that the sum, over all `t ∈ T`, of `(σ(t) + l(t)) · w(t)` is no more than `K`?

This is SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME [SS13] with the resources of RESOURCE
CONSTRAINED SCHEDULING [SS10] in its subcase `r = 1`, `m = 3`, with equal weights
(Błażewicz, Lenstra and Rinnooy Kan's `P3 | res1··, p_j = 1 | ΣC_j`). With all weights equal to
some `w`, the sum is `w · ∑ (σ(t) + 1)`, so the question for `K` is the question with weights `1`
for `⌊K / w⌋`; the weights are therefore fixed to `1`.

The instance type, the well-formedness condition and the schedule notions are those of
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs` and
`CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingDefs`
(`ResourceConstrainedScheduling.ResourceConstrainedSchedulingInstance`,
`ThreeProcessorOneResourceScheduling.WellFormed`, `ResourceConstrainedScheduling.running`,
`ResourceConstrainedScheduling.req`, `ResourceConstrainedScheduling.bound`), with one change of
reading: the last component of the instance, the overall deadline `D` there, is the bound `K`
here, and the condition `0 < D` of `WellFormed` is the positivity of `K`. The schedule has no
deadline. An `m`-processor schedule is a start time `σ(t) ∈ ℤ₀⁺` for each task such that at
every time `u` at most `m` tasks run (`|S(u)| ≤ m`). Binary encoding of all numbers (the problem
is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module gives a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

open Finset BitstringEncoding ResourceConstrainedScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Unit jobs in slots of three -/

-- The jobs `j < n`, of weight `w j`, start at the times `s j`: every slot gets at most three of
-- them, of total weight at most `b`.
private def Packed (n b : ℕ) (w s : ℕ → ℕ) : Prop :=
  ∀ u, #{j ∈ range n | s j = u} ≤ 3 ∧ ∑ j ∈ range n with s j = u, w j ≤ b

-- If `f` is zero from `d` on, its sum over the start times is at most three times its sum over the
-- slots before `d`.
private theorem sum_start_le {n d : ℕ} {s : ℕ → ℕ} (f : ℕ → ℕ)
    (hs : ∀ u, #{j ∈ range n | s j = u} ≤ 3) (hf : ∀ j < n, f (s j) ≠ 0 → s j < d) :
    ∑ j ∈ range n, f (s j) ≤ 3 * ∑ u ∈ range d, f u := by
  rw [sum_comp f s, mul_sum]
  refine (sum_le_sum fun u _ => Nat.mul_le_mul_right (f u) (hs u)).trans
    (sum_le_sum_of_ne_zero fun u hu h => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  exact mem_range.mpr (hf j (mem_range.mp hj) (right_ne_zero_of_mul h))

-- Three jobs in each of the slots `0, ..., d - 1` have total completion time `3 (1 + ... + d)`.
-- At least `3 d` jobs stay within this total only if they all start before `d`.
private theorem start_lt {n d : ℕ} {s : ℕ → ℕ} (hs : ∀ u, #{j ∈ range n | s j = u} ≤ 3)
    (hn : 3 * d ≤ n) (ht : ∑ j ∈ range n, (s j + 1) ≤ 3 * ∑ u ∈ range (d + 1), u) :
    ∀ j < n, s j < d := by
  have hslack := sum_start_le (d := d) (fun u => d - 1 - u) hs fun j _ h => by omega
  rw [sum_range_reflect (fun u => u) d] at hslack
  have hgauss := sum_range_id_mul_two d
  rw [sum_range_succ] at ht
  by_contra! hlate
  obtain ⟨j, hj, hjd⟩ := hlate
  have hlt : ∑ _j ∈ range n, d < ∑ j ∈ range n, (s j + 1 + (d - 1 - s j)) :=
    sum_lt_sum (fun i _ => by omega) ⟨j, mem_range.mpr hj, by omega⟩
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib] at hlt
  have hnd := Nat.mul_le_mul_right d hn
  cases d with
  | zero => omega
  | succ d =>
    simp only [Nat.add_sub_cancel] at hgauss
    nlinarith

-- Jobs of weight zero fit into the free places of the slots before `d`.
private theorem exists_fill {n d b k : ℕ} {w s : ℕ → ℕ} (hw : ∀ j, n ≤ j → w j = 0)
    (hs : Packed n b w s) (hd : ∀ j < n, s j < d) (hk : n + k ≤ 3 * d) :
    ∃ r, Packed (n + k) b w r ∧ ∀ j < n + k, r j < d := by
  induction k with
  | zero => exact ⟨s, hs, hd⟩
  | succ k ih =>
    obtain ⟨r, hr, hrd⟩ := ih (by omega)
    obtain ⟨v, hv, hfree⟩ := exists_card_fiber_lt_of_card_lt_mul (s := range (n + k))
      (t := range d) (f := r) (n := 3) (by simp only [card_range]; omega)
    refine ⟨Function.update r (n + k) v, fun u => ?_, fun j hj => ?_⟩
    · have hold : {j ∈ range (n + k) | Function.update r (n + k) v j = u} =
          {j ∈ range (n + k) | r j = u} :=
        filter_congr fun j hj => by rw [Function.update_of_ne (mem_range.mp hj).ne]
      rw [← Nat.add_assoc, range_add_one, filter_insert, Function.update_self, hold]
      split_ifs with huv
      · subst huv
        rw [card_insert_of_notMem (by simp), sum_insert (by simp), hw _ (by omega), Nat.zero_add]
        exact ⟨hfree, (hr v).2⟩
      · exact hr u
    · by_cases h : j = n + k
      · rw [h, Function.update_self]
        exact mem_range.mp hv
      · rw [Function.update_of_ne h]
        exact hrd j (by omega)

-- The jobs can meet the deadline `D` exactly when they and enough jobs of weight zero to make `3 d`
-- can keep the total completion time of `d` full slots. A deadline above `n + 1` counts as `n + 1`,
-- since `n` jobs also fit one per slot.
private theorem deadline_iff_total {n b d D : ℕ} {w : ℕ → ℕ} (hd : d = min D (n + 1))
    (hb : ∀ j < n, w j ≤ b) (hw : ∀ j, n ≤ j → w j = 0) :
    (∃ s, Packed n b w s ∧ ∀ j < n, s j < D) ↔
      ∃ s, Packed (n + (3 * d - n)) b w s ∧
        ∑ j ∈ range (n + (3 * d - n)), (s j + 1) ≤ 3 * ∑ u ∈ range (d + 1), u := by
  constructor
  · rintro ⟨s, hs, hsD⟩
    obtain ⟨r, hr, hrd⟩ : ∃ r, Packed n b w r ∧ ∀ j < n, r j < d := by
      by_cases hD : D ≤ n + 1
      · exact ⟨s, hs, fun j hj => by have := hsD j hj; omega⟩
      · refine ⟨id, fun u => ?_, fun j hj => by simp only [id_eq]; omega⟩
        simp only [id_eq, filter_eq', mem_range]
        split_ifs with hu
        · simpa using hb u hu
        · simp
    have hn : n ≤ 3 * d := by
      simpa using card_le_mul_card_image_of_maps_to (s := range n) (t := range d)
        (fun j hj => mem_range.mpr (hrd j (mem_range.mp hj))) 3 fun u _ => (hr u).1
    obtain ⟨q, hq, hqd⟩ := exists_fill hw hr hrd (Nat.add_sub_of_le hn).le
    exact ⟨q, hq, (sum_start_le (· + 1) (fun u => (hq u).1) fun j hj _ => hqd j hj).trans
      (Nat.mul_le_mul_left 3 (sum_range_succ' (fun u => u) d).ge)⟩
  · rintro ⟨s, hs, ht⟩
    have hsd := start_lt (fun u => (hs u).1) (by omega) ht
    have hsub (u : ℕ) : {j ∈ range n | s j = u} ⊆ {j ∈ range (n + (3 * d - n)) | s j = u} :=
      filter_subset_filter _ (range_mono (Nat.le_add_right _ _))
    exact ⟨s, fun u => ⟨(card_le_card (hsub u)).trans (hs u).1,
      (sum_le_sum_of_subset (hsub u)).trans (hs u).2⟩, fun j hj => by
        have := hsd j (by omega)
        omega⟩

/-! ### The instance map -/

private abbrev Inst := ResourceConstrainedSchedulingInstance

-- The requirement of task `j`, and `0` when there is no such task.
private def load (i : Inst) (j : ℕ) : ℕ := (i.2.2.2.1.getD j []).getD 0 0

-- The number of slots to fill: the deadline, or one more than the number of tasks if that is less.
private def slots (i : Inst) : ℕ := min i.2.2.2.2 (i.2.2.2.1.length + 1)

-- Add tasks with requirement zero until there are three per slot, and set the bound to the total
-- completion time of three tasks in every slot.
private def fill (i : Inst) : Inst :=
  (i.1, i.2.1, i.2.2.1, i.2.2.2.1 ++ List.replicate (3 * slots i - i.2.2.2.1.length) [0],
    3 * ((slots i + 1) * slots i / 2))

-- A schedule of the tasks is the restriction of a function `s` on all positions.
private theorem capacity_iff {i : Inst} (hm : i.1 = 3) (hr : i.2.1 = 1) (s : ℕ → ℕ) :
    ((∀ u, (running i (s ∘ Fin.val) u).card ≤ i.1) ∧
        ∀ u, ∀ k < i.2.1, ∑ t ∈ running i (s ∘ Fin.val) u, req i t k ≤ bound i k) ↔
      Packed i.2.2.2.1.length (bound i 0) (load i) s := by
  have hrun (u : ℕ) : {j ∈ range i.2.2.2.1.length | s j = u} =
      (running i (s ∘ Fin.val) u).map Fin.valEmbedding := by
    ext j
    simp only [running, mem_filter, mem_range, mem_map, mem_univ, true_and, Fin.exists_iff,
      Function.comp_apply, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hj, hu⟩
      exact ⟨j, hj, by omega, rfl⟩
    · rintro ⟨_, hj, hu, rfl⟩
      exact ⟨hj, by omega⟩
  simp only [Packed, hrun, card_map, sum_map, hm, hr, Nat.lt_one_iff, forall_eq]
  exact forall_and.symm

private theorem deadline_feasible_iff {i : Inst} (hm : i.1 = 3) (hr : i.2.1 = 1) :
    ResourceConstrainedSchedulingFeasible i ↔ ∃ s,
      Packed i.2.2.2.1.length (bound i 0) (load i) s ∧
        ∀ j < i.2.2.2.1.length, s j < i.2.2.2.2 := by
  refine Fin.val_injective.surjective_comp_right.exists.trans (exists_congr fun s => ?_)
  rw [← capacity_iff hm hr, and_comm]
  exact and_congr_right fun _ => Fin.forall_iff

private theorem total_feasible_iff {i : Inst} (hm : i.1 = 3) (hr : i.2.1 = 1) :
    ThreeProcessorOneResourceTotalCompletionTimeFeasible i ↔ ∃ s,
      Packed i.2.2.2.1.length (bound i 0) (load i) s ∧
        ∑ j ∈ range i.2.2.2.1.length, (s j + 1) ≤ i.2.2.2.2 := by
  refine Fin.val_injective.surjective_comp_right.exists.trans (exists_congr fun s => ?_)
  rw [← capacity_iff hm hr, and_assoc, ← Fin.sum_univ_eq_sum_range (fun j => s j + 1)]
  rfl

private theorem load_eq_zero (i : Inst) (j : ℕ) (hj : i.2.2.2.1.length ≤ j) : load i j = 0 := by
  rw [load, List.getD_eq_default _ _ hj]
  rfl

private theorem load_fill (i : Inst) : load (fill i) = load i := by
  funext j
  rcases lt_or_ge j i.2.2.2.1.length with hj | hj
  · exact congrArg (List.getD · 0 0) (List.getD_append _ _ _ _ hj)
  · rw [load_eq_zero i j hj, load, fill, List.getD_append_right _ _ _ _ hj]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

private theorem wellFormed_fill (i : Inst) :
    ThreeProcessorOneResourceScheduling.WellFormed (fill i) ↔
      ThreeProcessorOneResourceScheduling.WellFormed i := by
  have hK : 0 < 3 * ((slots i + 1) * slots i / 2) ↔ 0 < i.2.2.2.2 := by
    rw [← show 0 < slots i ↔ 0 < i.2.2.2.2 by unfold slots; omega]
    rcases slots i with _ | d
    · simp
    · have : 2 ≤ (d + 1 + 1) * (d + 1) := by nlinarith
      omega
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h⟩
    exact ⟨⟨h₁, h₂, h₃, h₄, fun row hrow => h₅ row (List.mem_append_left _ hrow), hK.1 h₆⟩, h⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h⟩
    refine ⟨⟨h₁, h₂, h₃, h₄, fun row hrow => ?_, hK.2 h₆⟩, h⟩
    rcases List.mem_append.1 hrow with hrow | hrow
    · exact h₅ row hrow
    · rw [List.eq_of_mem_replicate hrow]
      exact ⟨h.2.symm, fun k _ => by cases k <;> simp⟩

private theorem fill_correct (i : Inst) :
    (ThreeProcessorOneResourceScheduling.WellFormed i ∧ ResourceConstrainedSchedulingFeasible i) ↔
      ThreeProcessorOneResourceScheduling.WellFormed (fill i) ∧
        ThreeProcessorOneResourceTotalCompletionTimeFeasible (fill i) := by
  rw [wellFormed_fill]
  refine and_congr_right fun ⟨⟨_, _, _, _, hrows, _⟩, hm, hr⟩ => ?_
  have hb : ∀ j < i.2.2.2.1.length, load i j ≤ bound i 0 := fun j hj => by
    rw [load, List.getD_eq_getElem _ _ hj]
    exact (hrows _ (List.getElem_mem hj)).2 0 (by omega)
  rw [deadline_feasible_iff hm hr, deadline_iff_total (d := slots i) rfl hb (load_eq_zero i),
    total_feasible_iff (i := fill i) hm hr, load_fill, sum_range_id]
  simp only [fill, List.length_append, List.length_replicate]
  rfl

/-! ### Polynomial time -/

private theorem polyFill : PolyRaw fill := by
  have h₂ : PolyRaw fun i : Inst => i.2 := .snd
  have h₃ : PolyRaw fun i : Inst => i.2.2 := h₂.comp .snd
  have hrows : PolyRaw fun i : Inst => i.2.2.2.1 := h₃.comp .snd_fst
  have hn : PolyRaw fun i : Inst => i.2.2.2.1.length := hrows.comp .length
  have hD : PolyRaw fun i : Inst => i.2.2.2.2 := h₃.comp .snd_snd
  have hslots : PolyRaw slots :=
    (hD.natSub (hD.natSub (hn.comp .succ))).congr fun i => Nat.sub_sub_eq_min _ _
  have hpad : PolyRaw fun i => List.range (3 * slots i - i.2.2.2.1.length) := by
    refine .range (((PolyRaw.const 3).natMul hslots).natSub hn) (3 * Polynomial.X + 3) fun i => ?_
    have hlen := PolyRaw.length_le_encode_list i.2.2.2.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit, slots,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hzeros := PolyRaw.listMap (f := fun _ _ => [0]) hpad (.const [0])
  have hK := (PolyRaw.const 3).natMul (((hslots.comp .succ).natMul hslots).natDiv (.const 2))
  refine (PolyRaw.fst.pair ((h₂.comp .fst).pair ((h₃.comp .fst).pair
    ((hrows.append hzeros).pair hK)))).congr fun i => ?_
  simp only [fill, List.map_const', List.length_range]

private theorem deadline_polyManyOneRed_total :
    Cslib.Complexity.PolyManyOneRed
      ThreeProcessorOneResourceScheduling.threeProcessorOneResourceSchedulingDec
      threeProcessorOneResourceTotalCompletionTimeDec := by
  have hc : PolyCanonical Inst :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
        (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat)))
  have hd : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)))
  -- An undecodable input goes to an instance with no processors.
  refine ⟨_, (PolyRaw.decodeElim hc hd polyFill (0, 0, [], [], 0)).comp
    KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  unfold ThreeProcessorOneResourceScheduling.threeProcessorOneResourceSchedulingDec
    threeProcessorOneResourceTotalCompletionTimeDec
  rw [Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := Inst) x with
  | none => simp [ThreeProcessorOneResourceScheduling.WellFormed]
  | some i => exact decide_eq_decide.mpr (fill_correct i)

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME for one
resource and three processors.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Błażewicz, Lenstra and Rinnooy Kan (1983), Section 4.1;
Garey and Johnson (1979), [SS13], comment. -/
public theorem satDec_polyManyOneRed_threeProcessorOneResourceTotalCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorOneResourceTotalCompletionTimeDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    ThreeProcessorOneResourceScheduling.satDec_polyManyOneRed_threeProcessorOneResourceScheduling
    deadline_polyManyOneRed_total

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
