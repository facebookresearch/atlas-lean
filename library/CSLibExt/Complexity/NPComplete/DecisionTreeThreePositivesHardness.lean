/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.InfiniteWord.GeneralizedThueMorseSequence
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring

/-!
# SAT reduces to DECISION TREE with at most three positives per test

`satDec_polyManyOneRed_decisionTreeThreePositives` reduces exact cover by triples to a tree
on the original objects and four extra objects. Each input triple gives a test. Singleton tests
separate its members, and one pair test allows a balanced tree on the four extra objects.

For `n` objects at depth `d`, six times the path length plus 20 is at least
`n * (n + 13 + 6 * d)`. With at least seven objects, equality requires three positive objects
and equality on the negative branch. Thus the tests on the all-negative path must peel off a
partition into input triples before reaching the four extra objects.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

open DecisionTree (DecisionTreeInstance DecisionTreeFeasible Tree Identifies test
  externalPathLength)
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Input := ExactCoverBy3SetsInstance

private def score (d n : ℕ) := n * (n + 13 + 6 * d)

private def supports (i : Input) : List (List ℕ) :=
  [3 * i.1, 3 * i.1 + 1] :: (i.2 ++ (List.range (3 * i.1 + 4)).map fun x => [x])

private def mask (n : ℕ) (s : List ℕ) := (List.range n).map fun x => decide (x ∈ s)

private def target (i : Input) : DecisionTreeInstance :=
  let n := 3 * i.1 + 4
  (n, (supports i).map (mask n), (score 0 n - 20) / 6)

variable {i : Input} {S : Finset ℕ} {s : List ℕ} {d : ℕ}

private theorem support_size (hw : ExactCoverBy3Sets.WellFormed i) (hs : s ∈ supports i) :
    s.length ≤ 3 ∧ (3 ≤ s.length → s ∈ i.2) := by
  simp only [supports, List.mem_cons, List.mem_append, List.mem_map] at hs
  rcases hs with rfl | h | ⟨x, _, rfl⟩
  · simp
  · exact ⟨(hw s h).1.le, fun _ => h⟩
  · simp

private theorem target_wellFormed (hw : ExactCoverBy3Sets.WellFormed i) :
    WellFormed (target i) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [target, mask]
  · change 0 < (score 0 (3 * i.1 + 4) - 20) / 6
    unfold score
    ring_nf
    omega
  · intro T hT
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
    let l := (List.range (3 * i.1 + 4)).filter fun x => decide (x ∈ s)
    have h : l.toFinset ⊆ s.toFinset := by simp [Finset.subset_iff, l]
    have hc := (Finset.card_le_card h).trans (s.toFinset_card_le.trans (support_size hw hs).1)
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hc
    rw [mask, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    simpa [Function.comp_def, l] using hc

private theorem split_mask {t : ℕ} (hS : S ⊆ Finset.range (3 * i.1 + 4))
    (ht : t < (supports i).length) (he : (supports i)[t] = s) (z o : Tree) :
    Identifies (target i) S (.node t z o) ↔
      Identifies (target i) (S \ s.toFinset) z ∧ Identifies (target i) (S ∩ s.toFinset) o := by
  have hlen : t < (target i).2.1.length := by simpa [target] using ht
  have htest (x : ℕ) (hx : x ∈ S) : test (target i) t x = decide (x ∈ s) := by
    have hx' := Finset.mem_range.mp (hS hx)
    rw [test, List.getD_eq_getElem _ _ hlen]
    simp only [target, List.getElem_map, he, mask]
    rw [List.getD_eq_getElem _ _ (by simpa using hx'), List.getElem_map, List.getElem_range]
  have h0 : S.filter (fun x => test (target i) t x = false) = S \ s.toFinset := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, htest]
  have h1 : S.filter (fun x => test (target i) t x = true) = S ∩ s.toFinset := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, htest]
  rw [Identifies, h0, h1, and_iff_right hlen]

/-- Rounding the bound gives costs of at least 2 and 5 above the depth contribution for
branches of size 2 and 3. For a singleton, use the separate depth bound. -/
private theorem split_bound {a b z o : ℕ} (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 3)
    (haz : a * (d + 1) ≤ z) (hbo : b * (d + 1) ≤ o)
    (hz : score (d + 1) a ≤ 6 * z + 20) (ho : score (d + 1) b ≤ 6 * o + 20) :
    (a + b) * d ≤ z + o ∧ score d (a + b) ≤ 6 * (z + o) + 20 ∧
      (7 ≤ a + b → 6 * (z + o) + 20 ≤ score d (a + b) →
        b = 3 ∧ 6 * z + 20 ≤ score (d + 1) a) := by
  rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
  · rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | h <;>
      unfold score at * <;> ring_nf at * <;> omega
  · rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h <;>
      unfold score at * <;> ring_nf at * <;> omega
  · unfold score at *
    ring_nf at *
    simp only [true_and]
    omega

private def Tight (i : Input) (S : Finset ℕ) (d : ℕ) :=
  ∃ tr, Identifies (target i) S tr ∧ 6 * externalPathLength d tr + 20 ≤ score d S.card

private theorem lower (hw : ExactCoverBy3Sets.WellFormed i) {tr : Tree}
    (hS : S ⊆ Finset.range (3 * i.1 + 4)) (h : Identifies (target i) S tr) (d : ℕ) :
    0 < S.card ∧ S.card * d ≤ externalPathLength d tr ∧
      score d S.card ≤ 6 * externalPathLength d tr + 20 ∧
      (7 ≤ S.card → 6 * externalPathLength d tr + 20 ≤ score d S.card →
        ∃ s ∈ i.2, s.toFinset ⊆ S ∧ Tight i (S \ s.toFinset) (d + 1)) := by
  induction tr generalizing S d with
  | leaf x =>
    rw [Identifies] at h
    simp [h, score, externalPathLength]
    omega
  | node t z o iz io =>
    have ht : t < (supports i).length := by
      rw [Identifies] at h
      simpa [target] using h.1
    let s := (supports i)[t]
    obtain ⟨hz, ho⟩ := (split_mask hS ht (show (supports i)[t] = s from rfl) z o).mp h
    obtain ⟨ha, haz, hz', _⟩ := iz (Finset.sdiff_subset.trans hS) hz (d + 1)
    obtain ⟨hb, hbo, ho', _⟩ := io (Finset.inter_subset_left.trans hS) ho (d + 1)
    have hs := support_size hw (List.getElem_mem ht)
    have hc : (S ∩ s.toFinset).card ≤ s.toFinset.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hl := hc.trans s.toFinset_card_le
    have hd := split_bound ha hb (hl.trans hs.1) haz hbo hz' ho'
    have hcard := Finset.card_sdiff_add_card_inter S s.toFinset
    rw [hcard] at hd
    rw [externalPathLength]
    refine ⟨by omega, hd.1, hd.2.1, fun h7 he => ?_⟩
    obtain ⟨h3, he'⟩ := hd.2.2 h7 he
    have hsub : s.toFinset ⊆ S := Finset.inter_eq_right.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (s.toFinset_card_le.trans (hs.1.trans h3.ge)))
    exact ⟨s, hs.2 (h3.ge.trans hl), hsub, z, hz, he'⟩

private def Cost (i : Input) (S : Finset ℕ) (d c : ℕ) :=
  ∃ tr, Identifies (target i) S tr ∧ externalPathLength d tr = c

private theorem join {a b : ℕ} (hS : S ⊆ Finset.range (3 * i.1 + 4)) (hs : s ∈ supports i)
    (hsub : s.toFinset ⊆ S) (hz : Cost i (S \ s.toFinset) (d + 1) a)
    (ho : Cost i s.toFinset (d + 1) b) : Cost i S d (a + b) := by
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨o, ho, rfl⟩ := ho
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp hs
  refine ⟨.node t z o, (split_mask hS ht he z o).mpr ⟨hz, ?_⟩, rfl⟩
  rwa [Finset.inter_eq_right.mpr hsub]

private theorem small (hS : S ⊆ Finset.range (3 * i.1 + 4)) (d : ℕ) (k : ℕ)
    (hk : k ≤ 2) (hcard : S.card = k + 1) :
    Cost i S d ((k + 1) * d + if k = 2 then 5 else 2 * k) := by
  induction k generalizing S d with
  | zero =>
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨.leaf x, rfl, by simp [externalPathLength]⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hs : [x] ∈ supports i := by simp [supports, Finset.mem_range.mp (hS hx)]
    have hsub : [x].toFinset ⊆ S := by simpa using hx
    have h := join hS hs hsub (d := d)
      (ih (Finset.sdiff_subset.trans hS) (d + 1) (by omega) (by
        rw [Finset.card_sdiff_of_subset hsub, hcard]; simp))
      (show Cost i [x].toFinset (d + 1) (d + 1) from ⟨.leaf x, by simp [Identifies], rfl⟩)
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> convert h using 1 <;> simp <;> omega

private theorem add_triple (hw : ExactCoverBy3Sets.WellFormed i)
    (hS : S ⊆ Finset.range (3 * i.1 + 4)) (hs : s ∈ i.2) (hsub : s.toFinset ⊆ S)
    (ht : Tight i (S \ s.toFinset) (d + 1)) : Tight i S d := by
  obtain ⟨z, hz, hc⟩ := ht
  have h3 : s.toFinset.card = 3 := (List.toFinset_card_of_nodup (hw s hs).2.1).trans (hw s hs).1
  have h := join hS (show s ∈ supports i by simp [supports, hs]) hsub (d := d)
    (show Cost i (S \ s.toFinset) (d + 1) (externalPathLength (d + 1) z) from ⟨z, hz, rfl⟩)
    (small (hsub.trans hS) (d + 1) 2 le_rfl h3)
  obtain ⟨tr, htr, he⟩ := h
  refine ⟨tr, htr, ?_⟩
  rw [he, ← Finset.card_sdiff_add_card_eq_card hsub, h3]
  simp only [ite_true]
  unfold score at *
  ring_nf at hc ⊢
  omega

private def extra (i : Input) := Finset.range (3 * i.1 + 4) \ Finset.range (3 * i.1)

private theorem extra_card (i : Input) : (extra i).card = 4 := by
  rw [extra, Finset.card_sdiff_of_subset (Finset.range_mono (by omega))]
  simp

private theorem extra_tight (i : Input) (d : ℕ) : Tight i (extra i) d := by
  let s := [3 * i.1, 3 * i.1 + 1]
  have hS : extra i ⊆ Finset.range (3 * i.1 + 4) := Finset.sdiff_subset
  have hsub : s.toFinset ⊆ extra i := by
    simp [Finset.subset_iff, s, extra]
  have h2 : s.toFinset.card = 2 := by simp [s]
  have hc : (extra i \ s.toFinset).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, extra_card, h2]
  obtain ⟨tr, ht, he⟩ := join hS (show s ∈ supports i from List.mem_cons_self) hsub (d := d)
    (small (Finset.sdiff_subset.trans hS) (d + 1) 1 (by decide) hc)
    (small (hsub.trans hS) (d + 1) 1 (by decide) h2)
  refine ⟨tr, ht, ?_⟩
  rw [he, extra_card, score]
  simp
  omega

/-- Exact cover of the remaining original objects, allowing repeated copies of the same list. -/
private def Covered (i : Input) (S : Finset ℕ) : Prop :=
  ∃ C : List (List ℕ), C ⊆ i.2 ∧ (∀ s ∈ C, s.toFinset ⊆ S) ∧
    ∀ x ∈ S, x < 3 * i.1 → ∃! s ∈ C, x ∈ s

private theorem cover_step (hw : ExactCoverBy3Sets.WellFormed i)
    (hS : S ⊆ Finset.range (3 * i.1 + 4)) (hc : 4 < S.card) :
    Covered i S ↔ ∃ s ∈ i.2, s.toFinset ⊆ S ∧ Covered i (S \ s.toFinset) := by
  constructor
  · rintro ⟨C, hC, hsub, hcov⟩
    have hx : ∃ x ∈ S, x < 3 * i.1 := by
      by_contra! he
      have h : S ⊆ extra i := fun x hx => Finset.mem_sdiff.mpr
        ⟨hS hx, fun h => (he x hx).not_gt (Finset.mem_range.mp h)⟩
      exact hc.not_ge ((Finset.card_le_card h).trans (extra_card i).le)
    obtain ⟨x, hx, hlt⟩ := hx
    obtain ⟨s, ⟨hs, _⟩, _⟩ := hcov x hx hlt
    refine ⟨s, hC hs, hsub s hs, C.filter (· != s),
      fun _ h => hC (List.mem_filter.mp h).1, ?_, ?_⟩
    · intro t ht y hy
      obtain ⟨ht, hne⟩ := List.mem_filter.mp ht
      have hyS := hsub t ht hy
      refine Finset.mem_sdiff.mpr ⟨hyS, fun hys => ?_⟩
      have hyt := List.mem_toFinset.mp hy
      have hlt' := (hw t (hC ht)).2.2 y hyt
      exact (bne_iff_ne.mp hne) ((hcov y hyS hlt').unique ⟨ht, hyt⟩ ⟨hs, List.mem_toFinset.mp hys⟩)
    · intro y hy hlt'
      obtain ⟨hyS, hys⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨t, ⟨ht, hyt⟩, hu⟩ := hcov y hyS hlt'
      have hne : t ≠ s := by rintro rfl; exact hys (List.mem_toFinset.mpr hyt)
      exact ⟨t, ⟨List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr hne⟩, hyt⟩,
        fun u h => hu u ⟨(List.mem_filter.mp h.1).1, h.2⟩⟩
  · rintro ⟨s, hs, hsub, C, hC, hrest, hcov⟩
    refine ⟨s :: C, List.cons_subset.mpr ⟨hs, hC⟩, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨hsub, fun t ht => (hrest t ht).trans Finset.sdiff_subset⟩
    · intro x hx hlt
      by_cases hxs : x ∈ s
      · refine ⟨s, ⟨List.mem_cons_self, hxs⟩, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht.1 with h | h
        · exact h
        exact ((Finset.mem_sdiff.mp (hrest t h (List.mem_toFinset.mpr ht.2))).2
          (List.mem_toFinset.mpr hxs)).elim
      · obtain ⟨t, ⟨ht, hxt⟩, hu⟩ := hcov x (by simp [hx, hxs]) hlt
        refine ⟨t, ⟨List.mem_cons_of_mem _ ht, hxt⟩, fun u h => hu u ⟨?_, h.2⟩⟩
        exact (List.mem_cons.mp h.1).resolve_left (fun he => hxs (he ▸ h.2))

private theorem tight_iff (hw : ExactCoverBy3Sets.WellFormed i)
    (hS : S ⊆ Finset.range (3 * i.1 + 4)) (he : extra i ⊆ S) (r d : ℕ)
    (hc : S.card = 3 * r + 4) : Tight i S d ↔ Covered i S := by
  induction r generalizing S d with
  | zero =>
    have h : extra i = S := Finset.eq_of_subset_of_card_le he (by rw [hc, extra_card])
    rw [← h]
    refine iff_of_true (extra_tight i d) ⟨[], by simp, by simp, fun x hx hlt => ?_⟩
    exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_range.mpr hlt)).elim
  | succ r ih =>
    have h7 : 7 ≤ S.card := by omega
    rw [cover_step hw hS (by omega)]
    have step (s : List ℕ) (hs : s ∈ i.2) (hsub : s.toFinset ⊆ S) :
        Tight i (S \ s.toFinset) (d + 1) ↔ Covered i (S \ s.toFinset) := by
      apply ih (Finset.sdiff_subset.trans hS) _ (d + 1)
      · rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup (hw s hs).2.1,
          (hw s hs).1, hc]
        omega
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨he hx, fun h => (Finset.mem_sdiff.mp hx).2
          (Finset.mem_range.mpr ((hw s hs).2.2 x (List.mem_toFinset.mp h)))⟩
    constructor
    · rintro ⟨tr, ht, hcost⟩
      obtain ⟨s, hs, hsub, hz⟩ := (lower hw hS ht d).2.2.2 h7 hcost
      exact ⟨s, hs, hsub, (step s hs hsub).mp hz⟩
    · rintro ⟨s, hs, hsub, hz⟩
      exact add_triple hw hS hs hsub ((step s hs hsub).mpr hz)

private theorem target_correct (hw : ExactCoverBy3Sets.WellFormed i) :
    DecisionTreeFeasible (target i) ↔ ExactCoverBy3SetsFeasible i := by
  let U := Finset.range (3 * i.1 + 4)
  have hscore : 20 ≤ score 0 (3 * i.1 + 4) := by unfold score; ring_nf; omega
  have ht : DecisionTreeFeasible (target i) ↔ Tight i U 0 := by
    unfold DecisionTreeFeasible Tight
    refine exists_congr fun tr => and_congr_right fun _ => ?_
    change externalPathLength 0 tr ≤ (score 0 (3 * i.1 + 4) - 20) / 6 ↔ _
    rw [show U.card = 3 * i.1 + 4 from Finset.card_range _]
    omega
  rw [ht, tight_iff hw (Finset.Subset.refl U) Finset.sdiff_subset i.1 0 (Finset.card_range _)]
  constructor
  · rintro ⟨C, hC, _, hcov⟩
    refine ⟨i.2.filter (· ∈ C), List.filter_sublist, fun x hx => ?_⟩
    have hm (s : List ℕ) : s ∈ i.2.filter (· ∈ C) ↔ s ∈ C := by
      simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_of_imp (fun h => hC h)]
    simp only [hm]
    exact hcov x (Finset.mem_range.mpr (by omega)) hx
  · rintro ⟨C, hC, hcov⟩
    refine ⟨C, hC.subset, fun s hs x hx => ?_, fun x _ => hcov x⟩
    exact Finset.mem_range.mpr (lt_of_lt_of_le ((hw s (hC.subset hs)).2.2 x
      (List.mem_toFinset.mp hx)) (by omega))

/-! ### Encoding and size guard -/

private def valid (i : Input) : Bool :=
  decide (i.1 < i.2.length + 1) && i.2.all fun s =>
    decide (s.length = 3) && ((s.all fun x => decide (s.count x = 1)) &&
      s.all fun x => decide (x < 3 * i.1))

private theorem valid_iff (i : Input) :
    valid i ↔ i.1 ≤ i.2.length ∧ ExactCoverBy3Sets.WellFormed i := by
  simp [valid, ExactCoverBy3Sets.WellFormed, List.nodup_iff_count_eq_one]

private theorem size_bound (hw : ExactCoverBy3Sets.WellFormed i)
    (hf : ExactCoverBy3SetsFeasible i) : i.1 ≤ i.2.length := by
  obtain ⟨C, hC, hcov⟩ := hf
  have h : Finset.range (3 * i.1) ⊆ i.2.flatten.toFinset := by
    intro x hx
    obtain ⟨s, ⟨hs, hxs⟩, _⟩ := hcov x (Finset.mem_range.mp hx)
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨s, hC.subset hs, hxs⟩)
  have hc := (Finset.card_le_card h).trans i.2.flatten.toFinset_card_le
  rw [Finset.card_range, GeneralizedThueMorse.length_flatten_eq _ 3
    (fun s hs => (hw s hs).1)] at hc
  omega

private def reject : DecisionTreeInstance := (0, [], 0)

private def reduce (i : Input) := if valid i then target i else reject

private theorem reduce_correct (i : Input) :
    (ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i) ↔
      WellFormed (reduce i) ∧ DecisionTreeFeasible (reduce i) := by
  unfold reduce
  split
  · rename_i h
    have hw := ((valid_iff i).mp h).2
    simp [hw, target_wellFormed hw, target_correct hw]
  · rename_i h
    exact ⟨fun ⟨hw, hf⟩ => absurd ((valid_iff i).mpr ⟨size_bound hw hf, hw⟩) h,
      fun h => absurd h.1.1.2 (by decide)⟩

open PolyRaw

private theorem poly_countP {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool} (hf : PolyRaw f) (hp : PolyRaw p) :
    PolyRaw (fun x => (f x).countP fun y => p (x, y)) := by
  let g (x : α) (y : β) := if p (x, y) then [true] else []
  have hg : PolyRaw (fun z : α × β => g z.1 z.2) := ite hp (const [true]) nil
  refine ((listFlatMap (f := g) hf hg).comp length).congr fun x => ?_
  induction f x with
  | nil => rfl
  | cons y ys ih => cases h : p (x, y) <;> simp [g, h, ih, Nat.add_comm]

private theorem poly_all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool} (hf : PolyRaw f) (hp : PolyRaw p) :
    PolyRaw (fun x => (f x).all fun y => p (x, y)) := by
  refine (((poly_countP hf hp).pair (hf.comp length)).comp natEq).congr fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_eq_length_filter,
    List.length_filter_eq_length_iff, List.all_eq_true]

private theorem poly_count : PolyRaw (fun p : List ℕ × ℕ => p.1.count p.2) := by
  have heq : PolyRaw (fun z : (List ℕ × ℕ) × ℕ => decide (z.2 = z.1.2)) :=
    (snd.pair (fst.comp snd)).comp natEq
  exact (poly_countP fst heq).congr fun p => by simp [List.count_eq_countP, beq_eq_decide]

private theorem poly_valid : PolyRaw valid := by
  have hl : PolyRaw (fun p : Input × List ℕ => decide (p.2.length = 3)) :=
    ((snd.comp length).pair (const 3)).comp natEq
  have hu : PolyRaw (fun p : (Input × List ℕ) × ℕ => decide (p.1.2.count p.2 = 1)) :=
    ((((fst.comp snd).pair snd).comp poly_count).pair (const 1)).comp natEq
  have hb : PolyRaw (fun p : (Input × List ℕ) × ℕ => decide (p.2 < 3 * p.1.1.1)) :=
    (snd.pair ((const 3).natMul (fst.comp (fst.comp fst)))).comp natLt
  exact boolOp Bool.and ((fst.pair ((snd.comp length).comp succ)).comp natLt)
    (poly_all snd (boolOp Bool.and hl (boolOp Bool.and (poly_all snd hu) (poly_all snd hb))))

private theorem poly_reduce : PolyRaw reduce := by
  -- The binary parameter can be exponential. Guard the range itself, not just its use.
  let n (i : Input) := if valid i then 3 * i.1 + 4 else 0
  have hm : PolyRaw (fun i : Input => 3 * i.1) := (const 3).natMul fst
  have hn : PolyRaw n := PolyRaw.ite poly_valid (hm.natAdd (const 4)) (const 0)
  have hr : PolyRaw (fun i => List.range (n i)) := by
    refine PolyRaw.range hn (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) fun i => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      encode_prod, List.length_append, n]
    split
    · rename_i h
      have := ((valid_iff i).mp h).1.trans (length_le_encode_list i.2)
      omega
    · exact Nat.zero_le _
  have ht : PolyRaw (fun i : Input => [3 * i.1, 3 * i.1 + 1] ::
      (i.2 ++ (List.range (n i)).map fun x => [x])) :=
    cons (cons hm (singleton (hm.comp succ))) (append snd
      (listMap (f := fun _ x => [x]) hr (singleton snd)))
  have hmem : PolyRaw (fun p : (Input × List ℕ) × ℕ => decide (p.2 ∈ p.1.2)) := by
    refine (((const 0).pair (((fst.comp snd).pair snd).comp poly_count)).comp natLt).congr
      fun p => ?_
    simp [List.count_pos_iff]
  have hmask : PolyRaw (fun p : Input × List ℕ => mask (n p.1) p.2) :=
    listMap (f := fun p x => decide (x ∈ p.2)) (fst.comp hr) hmem
  have hk : PolyRaw (fun i => (score 0 (n i) - 20) / 6) :=
    ((hn.natMul (hn.natAdd (const 13))).natSub (const 20)).natDiv (const 6)
  have hmasks := listMap (f := fun i s => mask (n i) s) ht hmask
  refine (PolyRaw.ite poly_valid (hn.pair (hmasks.pair hk)) (const reject)).congr fun i => ?_
  by_cases h : valid i <;> simp [reduce, target, supports, n, h]

/-- **SAT reduces to DECISION TREE (tests with at most three positives).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS15]; Hyafil and Rivest (1976).
-/
public theorem satDec_polyManyOneRed_decisionTreeThreePositives :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec decisionTreeThreePositivesDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets ?_
  have hc : PolyCanonical Input :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable Input := FrameLoop.polyDecodable_prod
    FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
  refine ⟨fun x => bitEncode ((bitDecode (α := Input) x).elim reject reduce),
    (decodeElim hc hd poly_reduce reject).comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases h : bitDecode (α := Input) x with
  | none => simp [exactCoverBy3SetsDec, decisionTreeThreePositivesDec, h, bitDecode_bitEncode,
      WellFormed, DecisionTree.WellFormed, reject]
  | some i =>
    simp only [exactCoverBy3SetsDec, decisionTreeThreePositivesDec, h, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct i)

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
