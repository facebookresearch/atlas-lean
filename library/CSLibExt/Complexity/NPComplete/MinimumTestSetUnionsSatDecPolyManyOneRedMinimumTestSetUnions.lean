/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to minimum test set with unions

The construction encodes three-coloring. Auxiliary pairs force one test per vertex, and the
remaining three union tests distinguish the vertex pairs precisely when they cover the vertices
by independent sets.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory

private def adjacent (es : List (ℕ × ℕ)) (v w : ℕ) : Prop :=
  (v, w) ∈ es ∨ (w, v) ∈ es

private instance instDecidableAdjacent (es : List (ℕ × ℕ)) (v w : ℕ) :
    Decidable (adjacent es v w) := inferInstanceAs (Decidable (_ ∨ _))

private def incidence (n : ℕ) (es : List (ℕ × ℕ)) (k a : ℕ) : Prop :=
  if a < n then
    if k < n then a = k else adjacent es (k - n) a
  else if a < 2 * n then
    if k < n then a = n + k else a = k ∨ adjacent es (k - n) (a - n)
  else if a < 3 * n then a ≠ 2 * n + k
  else True

private instance instDecidableIncidence (n : ℕ) (es : List (ℕ × ℕ)) (k a : ℕ) :
    Decidable (incidence n es k a) := by unfold incidence; infer_instance

private def row (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : List ℕ :=
  (List.range (3 * n + 1)).filter fun a => decide (incidence n es k a)

private def collection (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (2 * n)).map (row n es)

private def target (n : ℕ) (es : List (ℕ × ℕ)) : MinimumTestSetInstance :=
  (3 * n + 1, collection n es, n + 3)

private theorem mem_row {n k a : ℕ} {es : List (ℕ × ℕ)} :
    a ∈ row n es k ↔ a < 3 * n + 1 ∧ incidence n es k a := by
  simp [row]

private theorem row_left {n v k : ℕ} {es : List (ℕ × ℕ)} (hv : v < n) :
    v ∈ row n es k ↔ if k < n then v = k else adjacent es (k - n) v := by
  simp [mem_row, incidence, hv, show v < 3 * n + 1 by omega]

private theorem row_right {n v k : ℕ} {es : List (ℕ × ℕ)} (hv : v < n) :
    n + v ∈ row n es k ↔
      if k < n then v = k else n + v = k ∨ adjacent es (k - n) v := by
  simp [mem_row, incidence, show ¬n + v < n by omega, show n + v < 2 * n by omega,
    show n + v < 3 * n + 1 by omega]

private theorem row_anchor {n v k : ℕ} {es : List (ℕ × ℕ)} (hv : v < n) :
    2 * n + v ∈ row n es k ↔ v ≠ k := by
  simp [mem_row, incidence, show ¬2 * n + v < n by omega,
    show ¬2 * n + v < 2 * n by omega, show 2 * n + v < 3 * n by omega,
    show 2 * n + v < 3 * n + 1 by omega]

private theorem row_top (n k : ℕ) (es : List (ℕ × ℕ)) :
    3 * n ∈ row n es k := by
  simp [mem_row, incidence, show ¬3 * n < n by omega, show ¬3 * n < 2 * n by omega]

private theorem row_distinct {n : ℕ} {es : List (ℕ × ℕ)}
    (hloop : ∀ v, ¬adjacent es v v) {j k : ℕ} (hj : j < 2 * n) (_hk : k < 2 * n)
    (he : (row n es j).toFinset = (row n es k).toFinset) : j = k := by
  have hm (a : ℕ) : a ∈ row n es j ↔ a ∈ row n es k := by
    simpa using Finset.ext_iff.mp he a
  by_cases hjn : j < n
  · have hh := hm (2 * n + j)
    rw [row_anchor hjn, row_anchor hjn] at hh
    tauto
  · by_cases hkn : k < n
    · have hh := hm (2 * n + k)
      rw [row_anchor hkn, row_anchor hkn] at hh
      tauto
    · have hv : j - n < n := by omega
      have ha := hm (j - n)
      have hb := hm (n + (j - n))
      rw [row_left hv, row_left hv] at ha
      rw [row_right hv, row_right hv] at hb
      simp only [ite_eq_right hjn, ite_eq_right hkn, hloop, or_false] at ha hb
      have : n + (j - n) = j := by omega
      simp only [this] at hb
      have h := hb.mp trivial
      tauto

private theorem target_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hloop : ∀ v, ¬adjacent es v v) : WellFormed (target n es) := by
  refine ⟨?_, ?_, by simp [target], ?_⟩
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    exact ⟨List.Nodup.filter _ List.nodup_range, fun a ha => (mem_row.mp ha).1⟩
  · simp only [target, collection, List.map_map]
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro j k hj hk hne he
    exact hne (row_distinct hloop (List.mem_range.mp hj) (List.mem_range.mp hk) he)
  · simp [target, collection]
    omega

private def covered (t : List (List ℕ)) (a : ℕ) : Prop := ∃ s ∈ t, a ∈ s

private theorem covered_left_right {n v : ℕ} {es : List (ℕ × ℕ)}
    {t : List (List ℕ)} (ht : t.Sublist (collection n es)) (hv : v < n) :
    covered t v → covered t (n + v) := by
  rintro ⟨s, hs, ha⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp (ht.subset hs)
  refine ⟨_, hs, ?_⟩
  rw [row_left hv] at ha
  rw [row_right hv]
  split at ha <;> simp_all

private theorem separating_row {n v : ℕ} {es : List (ℕ × ℕ)}
    {t : List (List ℕ)} (ht : t.Sublist (collection n es)) (hv : v < n)
    (ha : ¬covered t v) (hb : covered t (n + v)) : row n es (n + v) ∈ t := by
  obtain ⟨s, hs, hb⟩ := hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp (ht.subset hs)
  have hn : v ∉ row n es k := fun h => ha ⟨_, hs, h⟩
  rw [row_left hv] at hn
  rw [row_right hv] at hb
  split at hb
  · simp_all
  · simp_all only [ite_false]
    rcases hb with rfl | hb
    · exact hs
    · exact hb.elim

private theorem forced_test {n v : ℕ} {es : List (ℕ × ℕ)} {t : List (List ℕ)}
    (ht : t.Sublist (collection n es)) (hv : v < n)
    (ha : ¬covered t (2 * n + v)) (hb : covered t (3 * n)) :
    ∀ a, covered t a ↔ a ∈ row n es v := by
  have only (s : List ℕ) (hs : s ∈ t) : s = row n es v := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (ht.subset hs)
    have : ¬v ≠ k := fun h => ha ⟨_, hs, (row_anchor hv).2 h⟩
    obtain rfl := not_not.mp this
    rfl
  obtain ⟨s, hs, _⟩ := hb
  intro a
  constructor
  · rintro ⟨r, hr, ha⟩
    simpa [only r hr] using ha
  · intro ha
    exact ⟨s, hs, (only s hs).symm ▸ ha⟩

private theorem coloring_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hf : MinimumTestSetUnionsFeasible (target n es)) : ∃ c, ColProper c es := by
  classical
  obtain ⟨T, hT, hlen, hsep⟩ := hf
  change T.length ≤ n + 3 at hlen
  have anchor (v : ℕ) (hv : v < n) :
      ∃ t ∈ T, ∀ a, covered t a ↔ a ∈ row n es v := by
    obtain ⟨t, ht, h⟩ := hsep (2 * n + v) (by dsimp [target]; omega)
      (3 * n) (by dsimp [target]; omega) (by omega)
    have top : covered t (2 * n + v) → covered t (3 * n) := by
      rintro ⟨s, hs, _⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ((hT t ht).subset hs)
      exact ⟨_, hs, row_top _ _ _⟩
    rcases h with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · exact (hn (top ha)).elim
    · exact ⟨t, ht, forced_test (hT t ht) hv ha hn⟩
  choose! p hp hsig using anchor
  let used := (Finset.range n).image p
  have hsub : used ⊆ T.toFinset := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact List.mem_toFinset.mpr (hp v (Finset.mem_range.mp hv))
  have hcard : used.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro v hv w hw he
    simp only [Finset.mem_coe, Finset.mem_range] at hv hw
    have h := (hsig v hv (2 * n + v)).symm.trans
      (he ▸ hsig w hw (2 * n + v))
    rw [row_anchor hv, row_anchor hv] at h
    tauto
  let free := T.toFinset \ used
  have hfree : free.card ≤ 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have ht := T.toFinset_card_le
    change free.card + used.card = T.toFinset.card at h
    omega
  have vertex (v : ℕ) (hv : v < n) :
      ∃ t ∈ free, ¬covered t v ∧ row n es (n + v) ∈ t := by
    obtain ⟨t, ht, h⟩ := hsep v (by dsimp [target]; omega)
      (n + v) (by dsimp [target]; omega) (by omega)
    have hvv : ¬covered t v ∧ covered t (n + v) := by
      rcases h with h | h
      · exact (h.2 (covered_left_right (hT t ht) hv h.1)).elim
      · exact h
    refine ⟨t, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ht, ?_⟩,
      hvv.1, separating_row (hT t ht) hv hvv.1 hvv.2⟩
    intro hm
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hw
    have ha := hsig w hw v
    have hz := hsig w hw (n + v)
    rw [he, row_left hv, ite_eq_left hw] at ha
    rw [he, row_right hv, ite_eq_left hw] at hz
    exact hvv.1 (ha.mpr (hz.mp hvv.2))
  choose! q hq hnot hrow using vertex
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥free ≤ Fintype.card (Fin 3) by simpa)
  refine ⟨fun v => if hv : v < n then f ⟨q v, hq v hv⟩ else 0, ?_⟩
  rintro ⟨v, w⟩ he hc
  obtain ⟨hv, hw⟩ := hb (v, w) he
  simp only [dite_eq_left hv, dite_eq_left hw] at hc
  have heq : q v = q w := congrArg Subtype.val (f.injective hc)
  apply hnot v hv
  refine ⟨row n es (n + w), heq.symm ▸ hrow w hw, ?_⟩
  rw [row_left hv, ite_eq_right (by omega)]
  exact Or.inr (by simpa using he)

private theorem label_membership {n k a : ℕ} {es : List (ℕ × ℕ)}
    (hk : k < n) (ha : a < 3 * n + 1) :
    a ∈ row n es k ↔
      a = k ∨ a = n + k ∨ (2 * n ≤ a ∧ a ≠ 2 * n + k) := by
  rw [mem_row, and_iff_right ha]
  unfold incidence
  simp only [ite_eq_left hk]
  split_ifs
  · omega
  · omega
  · omega
  · rw [true_iff]
    omega

private theorem labels_determine_pair {n a b : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (ha : a < 3 * n + 1) (hb : b < 3 * n + 1) (hne : a ≠ b)
    (h : ∀ k < n, a ∈ row n es k ↔ b ∈ row n es k) :
    (a < n ∧ b = n + a) ∨ (b < n ∧ a = n + b) := by
  have same (k : ℕ) (hk : k < n) :=
    (label_membership hk ha).symm.trans ((h k hk).trans (label_membership hk hb))
  have shape : a < 2 * n ↔ b < 2 * n := by
    have h0 := same 0 (by omega)
    have h1 := same 1 (by omega)
    have h2 := same 2 (by omega)
    omega
  by_cases has : a < 2 * n
  · have hbs := shape.mp has
    by_cases hal : a < n
    · have ht := same a hal
      omega
    · have ht := same (a - n) (by omega)
      omega
  · have hbs : ¬b < 2 * n := fun hb => has (shape.mpr hb)
    by_cases hat : a < 3 * n
    · have ht := same (a - 2 * n) (by omega)
      omega
    · by_cases hbt : b < 3 * n
      · have ht := same (b - 2 * n) (by omega)
        omega
      · omega

private def colorTest (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → Fin 3) (d : Fin 3) :
    List (List ℕ) :=
  ((List.range (2 * n)).filter fun k => decide (n ≤ k ∧ c (k - n) = d)).map (row n es)

private theorem colorTest_sublist (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → Fin 3)
    (d : Fin 3) : (colorTest n es c d).Sublist (collection n es) :=
  List.filter_sublist.map _

private theorem colorTest_separates {n v : ℕ} {es : List (ℕ × ℕ)}
    {c : ℕ → Fin 3} (hc : ColProper c es) (hv : v < n) :
    ¬covered (colorTest n es c (c v)) v ∧ covered (colorTest n es c (c v)) (n + v) := by
  constructor
  · rintro ⟨s, hs, ha⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
    rw [row_left hv, ite_eq_right (by omega)] at ha
    rcases ha with ha | ha
    · exact hc _ ha hk.2.2
    · exact hc _ ha hk.2.2.symm
  · refine ⟨row n es (n + v), ?_, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨n + v, by simp; omega, rfl⟩
    · rw [row_right hv, ite_eq_right (by omega)]
      exact Or.inl rfl

private theorem feasible_of_coloring {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (c : ℕ → Fin 3) (hc : ColProper c es) : MinimumTestSetUnionsFeasible (target n es) := by
  let labels := (List.range n).map fun k => [row n es k]
  let colors := (List.finRange 3).map (colorTest n es c)
  refine ⟨labels ++ colors, ?_, by simp [labels, colors, target], ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      apply List.singleton_sublist.mpr
      apply List.mem_map.mpr
      exact ⟨k, List.mem_range.mpr (by simp at hk; omega), rfl⟩
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact colorTest_sublist _ _ _ _
  · intro a ha b hb hne
    change a < 3 * n + 1 at ha
    change b < 3 * n + 1 at hb
    by_cases h : ∀ k < n, a ∈ row n es k ↔ b ∈ row n es k
    · rcases labels_determine_pair hn ha hb hne h with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · refine ⟨colorTest n es c (c a), List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), Or.inr ?_⟩
        exact colorTest_separates hc hv
      · refine ⟨colorTest n es c (c b), List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), Or.inl ?_⟩
        exact (colorTest_separates hc hv).symm
    · push Not at h
      obtain ⟨k, hk, hh⟩ := h
      refine ⟨[row n es k], List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_⟩
      simp only [List.mem_singleton, exists_eq_left]
      tauto

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polySize polyLengthLe)
open Computability

private abbrev Bits := List Bool

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private theorem polyCount : IsPolyTime (fun s : Bits => bitEncode s.length) := by
  have framed : IsPolyTime (fun s : Bits => delimit (bitEncode s.length)) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component true)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro s
    let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
      (s.map fun _ => EmitSS.U)
    obtain ⟨U, h, ho, _⟩ := UnaryNat.run_framed s.length [] false S
      (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S])
    exact ⟨false, U, by simpa [S, UnaryNat.component] using h, by simpa using ho⟩
  convert framed.comp polyFirstFrame using 2 with s
  simpa using (firstFrame_delimit (bitEncode s.length) []).symm

private theorem polyDrop {count payload : Bits → Bits}
    (hc : IsPolyTime count) (hp : IsPolyTime payload) :
    IsPolyTime fun s => (payload s).drop (count s).length := by
  let step (s : Bits) := if (firstFrame s).isEmpty then s
    else delimit (firstFrame s).tail ++ (afterFrame s).tail
  have hs : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty) polyIdentity
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have run (r v : Bits) (k : ℕ) (hk : r.length ≤ k) :
      afterFrame (step^[k] (delimit r ++ v)) = v.drop r.length := by
    induction k generalizing r v with
    | zero =>
      have hr : r = [] := by simpa using hk
      simp [hr]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases r with
      | nil =>
        have h : step (delimit [] ++ v) = delimit [] ++ v := by simp [step]
        rw [h, ih [] v (by simp)]
      | cons b r =>
        have h : step (delimit (b :: r) ++ v) = delimit r ++ v.tail := by simp [step]
        rw [h, ih r v.tail (by simpa using hk)]
        cases v <;> simp
  have hit := hs.iterate 3 fun s => by
    have h := length_frames s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp [step]
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega
  convert ((polyPack hc hp).comp hit).comp polyAfterFrame using 2 with s
  exact (run _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

-- A separate reservoir is consumed as output is written. Dropping exactly the emitted
-- number of bits makes each loop step grow by at most the fixed framing overhead.
private theorem polyEnumerate (f : Bits → ℕ → Bits)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {context count : Bits → Bits} (hc : IsPolyTime context) (hn : IsPolyTime count) :
    IsPolyTime fun s => (List.range (count s).length).flatMap (f (context s)) := by
  let pack (c xs reserve out : Bits) :=
    delimit c ++ (delimit xs ++ (delimit reserve ++ out))
  let remaining (s : Bits) := firstFrame (afterFrame s)
  let reserve (s : Bits) := firstFrame (afterFrame (afterFrame s))
  let output (s : Bits) := afterFrame (afterFrame (afterFrame s))
  let chunk (s : Bits) := f (firstFrame s) (remaining s).tail.length
  let step (s : Bits) := if (remaining s).isEmpty then s else
    if (chunk s).length ≤ (reserve s).length then
      pack (firstFrame s) (remaining s).tail
        ((reserve s).drop (chunk s).length) (chunk s ++ output s)
    else s
  have hr : IsPolyTime remaining := polyAfterFrame.comp polyFirstFrame
  have hb : IsPolyTime reserve := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hf' : IsPolyTime chunk := by
    simpa [chunk, Function.comp_def] using (polyPack polyFirstFrame (hr.comp polyTail)).comp hf
  have hstep : IsPolyTime step := by
    convert polyIte (hr.comp polyIsEmpty) polyIdentity
      (polyIte ((polyPair hb hf').comp polyLengthLe)
        (polyPack polyFirstFrame (polyPack (hr.comp polyTail)
          (polyPack (polyDrop hf' hb) (polyAppend hf' ho)))) polyIdentity) using 2 with s
    simp [step, pack]
  have iter := hstep.iterate 9 fun s => by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_frames (afterFrame (afterFrame s))
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [step]
    split
    · omega
    · split
      · simp only [pack, List.length_append, length_delimit, List.length_tail, List.length_drop]
        dsimp only [remaining, reserve, output] at *
        omega
      · omega
  have run (c xs budget out : Bits) (k : ℕ) (hk : xs.length ≤ k)
      (hb : ((List.range xs.length).flatMap (f c)).length ≤ budget.length) :
      output (step^[k] (pack c xs budget out)) =
        (List.range xs.length).flatMap (f c) ++ out := by
    induction k generalizing xs budget out with
    | zero =>
      have hx : xs = [] := by simpa using hk
      simp [hx, output, pack]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases xs with
      | nil =>
        have h : step (pack c [] budget out) = pack c [] budget out := by
          simp [step, remaining, pack]
        rw [h, ih [] budget out (by simp) (by simp)]
      | cons b xs =>
        have hbudget : (f c xs.length).length ≤ budget.length := by
          simp only [List.length_cons, List.range_succ, List.flatMap_append,
            List.flatMap_singleton, List.length_append] at hb
          omega
        have h : step (pack c (b :: xs) budget out) =
            pack c xs (budget.drop (f c xs.length).length) (f c xs.length ++ out) := by
          simp [step, remaining, reserve, output, chunk, pack, hbudget]
        rw [h, ih xs _ _ (by simpa using hk) (by
          simp only [List.length_drop]
          simp only [List.length_cons, List.range_succ, List.flatMap_append,
            List.flatMap_singleton, List.length_append] at hb
          omega)]
        simp [List.range_succ, List.append_assoc]
  obtain ⟨p, hp⟩ := hf.length_bound
  have hpw := polySize (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hpw
  let bound (c xs : Bits) :=
    List.replicate ((delimit c ++ xs).length * p.eval (delimit c ++ xs).length) false
  have init : IsPolyTime fun s => pack (context s) (count s) (bound (context s) (count s)) [] :=
    polyPack hc (polyPack hn (polyPack ((polyPack hc hn).comp hpw) (polyConst [])))
  convert (init.comp iter).comp ho using 2 with s
  simp only [Function.comp_apply]
  rw [run _ _ _ _ _ (by simp [pack, length_bitEncode_bits]; omega) ?_, List.append_nil]
  have aux (m : ℕ) (hm : m ≤ (count s).length) :
      ((List.range m).flatMap (f (context s))).length ≤
        m * p.eval (delimit (context s) ++ count s).length := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi := ih (by omega)
      have ht := hp (delimit (context s) ++ List.replicate m false)
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at ht
      have hmono := TM2Composition.eval_mono p
        (show (delimit (context s) ++ List.replicate m false).length ≤
          (delimit (context s) ++ count s).length by simp; omega)
      simp only [List.length_append] at hi ht hmono
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, Nat.succ_mul]
      omega
  have hh := aux (count s).length le_rfl
  have hmul := Nat.mul_le_mul_right (p.eval (delimit (context s) ++ count s).length)
    (show (count s).length ≤ (delimit (context s) ++ count s).length by simp)
  simpa only [bound, List.length_replicate] using hh.trans hmul

private def readEdges (s : Bits) : List (ℕ × ℕ) := (bitDecode s).getD []

private theorem polyShiftedEdge {es a b u v : Bits → Bits}
    (he : IsPolyTime es) (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide (∃ e ∈ readEdges (es s),
      decodeNat (a s) + e.1 = decodeNat (u s) ∧
      decodeNat (b s) + e.2 = decodeNat (v s)) := by
  let test (c e : Bits) :=
    decide (decodeNat (firstFrame c) + decodeNat (firstFrame e) =
      decodeNat (firstFrame (afterFrame (afterFrame c)))) &&
    decide (decodeNat (firstFrame (afterFrame c)) + decodeNat (afterFrame e) =
      decodeNat (afterFrame (afterFrame (afterFrame c))))
  have htest : IsPolyTime fun s => test (firstFrame s) (afterFrame s) := by
    convert IsPolyTime.combine Bool.and
      (polyNatEq (polyEncodeAdd (polyFirstFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame))
        (((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame))
      (polyNatEq (polyEncodeAdd ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))
        (((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame))
      using 2 with s
    simp [test]
  have hvalid := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) es he
  have hsearch := polyAnyF htest (polyPack ha (polyPack hb (polyPack hu hv))) he
  convert IsPolyTime.combine Bool.and hvalid hsearch using 2 with s
  cases hd : bitDecode (α := List (ℕ × ℕ)) (es s) with
  | none => simp [readEdges, hd]
  | some edges =>
    simp only [Option.isSome_some, Bool.true_and]
    rw [anyF_decode (Q := fun e : ℕ × ℕ => decide
      (decodeNat (a s) + e.1 = decodeNat (u s) ∧
        decodeNat (b s) + e.2 = decodeNat (v s))) hd]
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.any_eq_true]
      have hread : readEdges (es s) = edges := by simp only [readEdges, hd, Option.getD_some]
      rw [hread]
    · intro e p hp
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      change some (decodeNat (firstFrame e)) = some p.1 at h₁
      change some (decodeNat (afterFrame e)) = some p.2 at h₂
      simp [test, Option.some.inj h₁, Option.some.inj h₂]

private theorem polyShiftedAdjacent {es a b u v : Bits → Bits}
    (he : IsPolyTime es) (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (u s) ∧
      decodeNat (b s) ≤ decodeNat (v s) ∧
      adjacent (readEdges (es s)) (decodeNat (u s) - decodeNat (a s))
        (decodeNat (v s) - decodeNat (b s))) := by
  convert IsPolyTime.combine Bool.or (polyShiftedEdge he ha hb hu hv)
    (polyShiftedEdge he hb ha hv hu) using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  simp only [adjacent, Prod.exists]
  constructor
  · rintro ⟨h₁, h₂, h | h⟩
    · exact Or.inl ⟨_, _, h, by omega, by omega⟩
    · exact Or.inr ⟨_, _, h, by omega, by omega⟩
  · rintro (⟨x, y, h, h₁, h₂⟩ | ⟨x, y, h, h₁, h₂⟩)
    · refine ⟨by omega, by omega, Or.inl ?_⟩
      have hx : decodeNat (u s) - decodeNat (a s) = x := by omega
      have hy : decodeNat (v s) - decodeNat (b s) = y := by omega
      simpa only [hx, hy] using h
    · refine ⟨by omega, by omega, Or.inr ?_⟩
      have hx : decodeNat (u s) - decodeNat (a s) = y := by omega
      have hy : decodeNat (v s) - decodeNat (b s) = x := by omega
      simpa only [hx, hy] using h

private theorem polyIncidence {es n k a : Bits → Bits}
    (he : IsPolyTime es) (hn : IsPolyTime n) (hk : IsPolyTime k) (ha : IsPolyTime a) :
    IsPolyTime fun s => decide
      (incidence (decodeNat (n s)) (readEdges (es s)) (decodeNat (k s)) (decodeNat (a s))) := by
  have htwo := polyEncodeAdd hn hn
  have hthree := polyEncodeAdd htwo hn
  have hlabel := polyNatEq ha hk
  have hpair := polyNatEq ha (polyEncodeAdd hn hk)
  have hanchor := polyNotB (polyNatEq ha (polyEncodeAdd htwo hk))
  have hfirst := polyShiftedAdjacent he hn (polyConst []) hk ha
  have hsecond := polyShiftedAdjacent he hn hn hk ha
  have hout := polyIteB (polyNatLt ha hn)
    (polyIteB (polyNatLt hk hn) hlabel hfirst)
    (polyIteB (polyNatLt ha htwo)
      (polyIteB (polyNatLt hk hn) hpair (IsPolyTime.combine Bool.or hlabel hsecond))
      (polyIteB (polyNatLt ha hthree) hanchor
        (show IsPolyTime (fun _ : Bits => true) from polyDecode (polyConst [true]))))
  convert hout using 2 with s
  simp only [decode_encodeNat, decide_eq_true_eq, show decodeNat [] = 0 from rfl]
  unfold incidence
  split_ifs <;> simp_all <;> omega

private theorem polyRows {context count : Bits → Bits}
    (hc : IsPolyTime context) (hn : IsPolyTime count) :
    IsPolyTime fun s => bitEncode (collection (count s).length (readEdges (context s))) := by
  let entry (c : Bits) (k a : ℕ) :=
    if incidence (firstFrame c).length (readEdges (afterFrame c)) k a
    then delimit (bitEncode a) else []
  have hentry {c k a : Bits → Bits} (hc : IsPolyTime c) (hk : IsPolyTime k)
      (ha : IsPolyTime a) : IsPolyTime fun s => entry (c s) (k s).length (a s).length := by
    convert polyIte
      (polyIncidence (hc.comp polyAfterFrame) ((hc.comp polyFirstFrame).comp polyCount)
        (hk.comp polyCount) (ha.comp polyCount))
      ((ha.comp polyCount).comp polyDelimit) (polyConst []) using 2 with s
    simp [entry, BinaryNatEncoding.bitEncode_nat]
  let cells (c : Bits) (k : ℕ) :=
    (List.range (3 * (firstFrame c).length + 1)).flatMap (entry c k)
  have hcells : IsPolyTime fun s => cells (firstFrame s) (afterFrame s).length := by
    have hc₁ := polyFirstFrame.comp polyFirstFrame
    have hsize := polyAppend (polyAppend hc₁ (polyAppend hc₁ hc₁)) (polyConst [false])
    convert polyEnumerate (fun c a => entry (firstFrame c) (afterFrame c).length a)
      (hentry (polyFirstFrame.comp polyFirstFrame)
        (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
      polyIdentity hsize using 2 with s
    simp [cells, Nat.succ_mul, Nat.add_assoc]
  have hrows := polyEnumerate (fun c k => delimit (cells c k)) (hcells.comp polyDelimit)
    (polyPack hn hc) (polyAppend hn hn)
  convert hrows using 2 with s
  simp only [List.length_append]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [collection, List.flatMap_map, two_mul]
  congr 1
  funext k
  congr 1
  simp only [cells, firstFrame_delimit, row,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [entry, firstFrame_delimit, afterFrame_delimit]
  generalize List.range (3 * (count s).length + 1) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : incidence (count s).length (readEdges (context s)) k a
    · simpa [h] using congrArg (fun xs => delimit (bitEncode a) ++ xs) ih
    · simpa [h] using ih

private def graphMap (s : Bits) : Bits :=
  bitEncode (target (2 * s.length + 4)
    (readEdges (firstFrame (afterFrame (GraphColoring.Transducer.convF s)))))

private theorem polyGraphMap : IsPolyTime graphMap := by
  let size (s : Bits) := s ++ s ++ [false, false, false, false]
  have hs : IsPolyTime size := polyAppend (polyAppend polyIdentity polyIdentity) (polyConst _)
  have he := (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hu := (polyAppend (polyAppend hs (polyAppend hs hs)) (polyConst [false])).comp polyCount
  have hk := (polyAppend hs (polyConst [false, false, false])).comp polyCount
  convert polyPack hu (polyPack (polyRows he hs) hk) using 2 with s
  simp only [Function.comp_apply, size, List.length_append, List.length_cons, List.length_nil]
  have h₁ : s.length + s.length + (1 + (1 + (1 + (1 + 0)))) = 2 * s.length + 4 := by omega
  rw [h₁]
  change bitEncode (target _ _) = _
  unfold target
  have h₂ : (2 * s.length + 4) + ((2 * s.length + 4) + (2 * s.length + 4)) + 1 =
      3 * (2 * s.length + 4) + 1 := by omega
  rw [h₂]
  rfl

/-- **SAT reduces to MINIMUM TEST SET with unions of tests.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP6], comment (Ibaraki, Kameda,
and Toida, 1977). -/
public theorem satDec_polyManyOneRed_minimumTestSetUnions :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTestSetUnionsDec
    := by
  refine ⟨graphMap ∘ reduceCol, isPolyTime_reduceCol.comp polyGraphMap, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  let gs := GraphColoring.Hardness.gad n es
  let m := 2 * (encodeE n es).length + 4
  have hbound : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hgood := (GraphColoring.Hardness.gad_good n es n le_rfl hbound).2
  have hgs : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := hgood e he
    exact ⟨hu, hv, hne⟩
  have hsize : n + 3 * es.length ≤ m := by
    have hl : ∀ l : List (ℕ × ℕ), 2 * l.length ≤ (edgeBits l).length := by
      intro l
      induction l with
      | nil => simp [edgeBits]
      | cons e l ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_replicate, List.length_nil] at ih ⊢
        omega
    have hel := hl es
    simp only [m, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hloop : ∀ v, ¬adjacent gs v v := by
    intro v hv
    rcases hv with hv | hv <;> exact (hgs (v, v) hv).2.2 rfl
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hout : graphMap (encodeE n es) = bitEncode (target m gs) := by
    unfold graphMap
    rw [GraphColoring.Hardness.convF_encodeE]
    change bitEncode (target m (readEdges (firstFrame (afterFrame
      (delimit (bitEncode (n + 3 * es.length)) ++
        (delimit (bitEncode gs) ++ bitEncode (3 : ℕ))))))) = _
    simp [readEdges]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, hout, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hbound,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgs]
  simp only [minimumTestSetUnionsDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_wellFormed hm hloop, true_and]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_coloring hm c hc,
    coloring_of_feasible (fun e he =>
      ⟨(hgs e he).1.trans_le hsize, (hgs e he).2.1.trans_le hsize⟩)⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions
