/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KChinesePostmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# k-CHINESE POSTMAN belongs to NP

A certificate gives closed walks from the depot `s`, and the indices `0, …, m - 1` of the `m` edges;
the certificate `certOf` of a yes-instance has at most `m` walks. Each walk is given by its steps,
the length of the edge of each step, and its slack, the bound `K` minus the sum of those lengths;
the indices are given as pairs `(false, j)`, in increasing order. `check` asks that the instance is
well formed, that there are at most `k` walks, that each walk is a closed walk from `s` whose step
lengths and slack sum to `K`, and that there are `m` indices, each below `m`, in increasing order,
and each traversed by a step of some walk; so every edge is traversed.

* `check_sound`: a passing certificate gives `k` closed walks from `s` within the bound that
  traverse every edge: its walks, and empty ones.
* `check_complete`: a yes-instance passes the certificate `certOf`, which keeps, for each edge, a
  walk that traverses it, without repetitions, and makes each walk short. Removing the steps
  between two visits of the same vertex that traverse no new edge leaves a closed walk from `s`
  with the same edges and no greater length (`isCycleFrom_remove`), and by the pigeonhole
  principle, on the vertex and the number of edges traversed so far, a closed walk with at least
  `|V'| (m + 1)` steps has two such visits, `V'` the vertices it can visit (`exists_removable`).
  The certificate has at most `400 (|x| + 1)⁴` bits on an encoding `x` (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Consecutive steps are compared by pairing the
  steps followed by a marker with the steps preceded by it, and the sums are checked with the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on canonical binary numbers.
  `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says that it is
  polynomial-time.
* `kChinesePostman_mem_NP`: k-CHINESE POSTMAN belongs to NP.

Copied or adapted code: `verify`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right`, `polyVerify`, `size_decodeNat_le`, `decodeNat_of_decode` (there
`decodeNat_eq_of_decode`) and the proof of `kChinesePostman_mem_NP` are adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; `natStep`, `natFinish`,
`scan_nat_aux` and `scan_nat` are copies of the private helpers of the same names in
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, whose `guard` the sum check `sumOkRaw` follows;
`frames_of_decode` is the forward direction of the private `bitDecode_list_iff` of that module and
adapts, like the first lines of `frameAt_of_le`, the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`; and `length_encode_list_le`
generalizes the proof of `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KChinesePostman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open ChinesePostmanMixedGraphs (Step stepEnds stepLength)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF (normalizeNat)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Short closed walks -/

-- The vertex reached after the first `t` steps of `w`: the depot `s` before any step.
private def vtx (i : KChinesePostmanInstance) (w : List Step) (t : ℕ) : ℕ :=
  ((w.take t).getLast?.map fun st => (stepEnds (mixed i) st).2).getD i.2.2.1

private theorem vtx_zero (i : KChinesePostmanInstance) (w : List Step) :
    vtx i w 0 = i.2.2.1 := by
  simp [vtx]

private theorem vtx_succ (i : KChinesePostmanInstance) (w : List Step) {t : ℕ}
    (ht : t < w.length) : vtx i w (t + 1) = (stepEnds (mixed i) w[t]).2 := by
  simp only [vtx, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
    Option.getD_some]

-- In a closed walk from `s`, every step starts where the steps before it end.
private theorem start_eq_vtx {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {t : ℕ} (ht : t < w.length) :
    (stepEnds (mixed i) w[t]).1 = vtx i w t := by
  cases t with
  | zero =>
    rw [vtx_zero]
    exact hw.2.2.1 w[0] (by simp [List.head?_eq_getElem?])
  | succ t =>
    rw [vtx_succ i w (by omega)]
    exact (hw.2.1.getElem t ht).symm

private theorem vtx_length {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) : vtx i w w.length = i.2.2.1 := by
  cases h : w.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at h
    subst h
    rfl
  | some st =>
    simp only [vtx, List.take_length, h, Option.map_some, Option.getD_some]
    exact hw.2.2.2 st h

-- The vertices a closed walk from `s` can visit: `s` and the ends of the edges.
private def verts (i : KChinesePostmanInstance) : Finset ℕ :=
  insert i.2.2.1 ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1).toFinset

private theorem card_verts_le (i : KChinesePostmanInstance) :
    (verts i).card ≤ 2 * i.2.1.length + 1 := by
  have h := List.toFinset_card_le ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1)
  simp only [List.length_append, List.length_map] at h
  have := Finset.card_insert_le i.2.2.1
    ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1).toFinset
  unfold verts
  omega

private theorem end_mem_verts {i : KChinesePostmanInstance} {st : Step} (h1 : st.1 = false)
    (h2 : st.2.1 < i.2.1.length) : (stepEnds (mixed i) st).2 ∈ verts i := by
  obtain ⟨b, j, d⟩ := st
  simp only at h1 h2
  subst h1
  have he : i.2.1.getD j (0, 0, 0) ∈ i.2.1 := by
    rw [List.getD_eq_getElem _ _ h2]
    exact List.getElem_mem h2
  cases d <;> simp only [stepEnds, mixed, Bool.false_eq_true, ↓reduceIte, verts,
    Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_map]
  · exact Or.inr (Or.inl ⟨_, he, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, he, rfl⟩)

private theorem vtx_mem_verts {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {t : ℕ} (ht : t ≤ w.length) : vtx i w t ∈ verts i := by
  cases t with
  | zero => simp [vtx_zero, verts]
  | succ t =>
    rw [vtx_succ i w (by omega)]
    obtain ⟨h1, h2⟩ := hw.1 w[t] (List.getElem_mem _)
    exact end_mem_verts h1 h2

-- The edges that the first `t` steps of `w` traverse.
private def seen (w : List Step) (t : ℕ) : Finset ℕ :=
  ((w.take t).map fun st => st.2.1).toFinset

private theorem seen_mono (w : List Step) {a b : ℕ} (hab : a ≤ b) : seen w a ⊆ seen w b := by
  intro j hj
  simp only [seen, List.mem_toFinset, List.mem_map] at hj ⊢
  obtain ⟨st, hst, rfl⟩ := hj
  exact ⟨st, List.take_subset_take_left w hab hst, rfl⟩

private theorem card_seen_le {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (t : ℕ) : (seen w t).card ≤ i.2.1.length := by
  have hsub : seen w t ⊆ Finset.range i.2.1.length := by
    intro j hj
    simp only [seen, List.mem_toFinset, List.mem_map] at hj
    obtain ⟨st, hst, rfl⟩ := hj
    exact Finset.mem_range.mpr (hw.1 st (List.mem_of_mem_take hst)).2
  simpa using Finset.card_le_card hsub

-- Removing the steps between two visits of the same vertex leaves a closed walk from `s`.
private theorem isCycleFrom_remove {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (hv : vtx i w a = vtx i w b) : IsCycleFrom i (w.take a ++ w.drop b) := by
  refine ⟨fun st hst => ?_, ?_, fun st hst => ?_, fun st hst => ?_⟩
  · rcases List.mem_append.mp hst with h | h
    · exact hw.1 st (List.mem_of_mem_take h)
    · exact hw.1 st (List.mem_of_mem_drop h)
  · refine List.isChain_append.mpr ⟨hw.2.1.take a, hw.2.1.drop b, fun x hx y hy => ?_⟩
    rw [List.getLast?_take] at hx
    rw [List.head?_drop] at hy
    have ha0 : a ≠ 0 := by rintro rfl; simp at hx
    simp only [ha0, ↓reduceIte] at hx
    have hy' : b < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hy
      simp at hy
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.getElem?_eq_getElem hy'] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [start_eq_vtx hw hy', ← hv, ← vtx_succ i w (by omega), Nat.sub_add_cancel (by omega)]
  · rw [List.head?_append] at hst
    by_cases ha0 : a = 0
    · subst ha0
      simp only [List.take_zero, List.head?_nil, Option.none_or, List.head?_drop] at hst
      have hy' : b < w.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hst
        simp at hst
      rw [List.getElem?_eq_getElem hy', Option.mem_def, Option.some.injEq] at hst
      subst hst
      rw [start_eq_vtx hw hy', ← hv, vtx_zero]
    · have hh : (w.take a).head? = w.head? := by
        rw [List.head?_take]
        simp [ha0]
      rw [hh] at hst
      cases h : w.head? with
      | none =>
        rw [List.head?_eq_none_iff] at h
        subst h
        simp at hb
        omega
      | some x =>
        rw [h, Option.some_or, Option.mem_def, Option.some.injEq] at hst
        subst hst
        exact hw.2.2.1 _ h
  · rw [List.getLast?_append] at hst
    by_cases hbw : b = w.length
    · subst hbw
      simp only [List.drop_length, List.getLast?_nil, Option.none_or, List.getLast?_take] at hst
      have ha0 : a ≠ 0 := by rintro rfl; simp at hst
      simp only [ha0, ↓reduceIte] at hst
      rw [List.getElem?_eq_getElem (by omega), Option.some_or, Option.mem_def,
        Option.some.injEq] at hst
      subst hst
      rw [← vtx_succ i w (by omega), Nat.sub_add_cancel (by omega), hv, vtx_length hw]
    · have hl : (w.drop b).getLast? = w.getLast? := by
        rw [List.getLast?_drop]
        simp only [ite_eq_right_iff]
        intro h
        omega
      rw [hl] at hst
      cases h : w.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at h
        subst h
        simp at hb
        omega
      | some x =>
        rw [h, Option.some_or, Option.mem_def, Option.some.injEq] at hst
        subst hst
        exact hw.2.2.2 _ h

-- A closed walk with at least `|V'| (m + 1)` steps, `V'` the vertices it can visit and `m` the
-- number of edges, visits some vertex twice with no new edge in between.
private theorem exists_removable {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (hlen : (verts i).card * (i.2.1.length + 1) ≤ w.length) :
    ∃ a b, a < b ∧ b ≤ w.length ∧ vtx i w a = vtx i w b ∧ seen w b ⊆ seen w a := by
  classical
  have hcard : (verts i ×ˢ Finset.range (i.2.1.length + 1)).card <
      (Finset.range (w.length + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    omega
  have hmaps : Set.MapsTo (fun t => (vtx i w t, (seen w t).card))
      (Finset.range (w.length + 1) : Set ℕ)
      ((verts i ×ˢ Finset.range (i.2.1.length + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro t ht
    simp only [Finset.coe_range, Set.mem_Iio] at ht
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe, Set.mem_Iio]
    exact ⟨vtx_mem_verts hw (by omega), Nat.lt_succ_of_le (card_seen_le hw t)⟩
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range, Prod.mk.injEq] at hx hy hf
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · refine ⟨x, y, h, by omega, hf.1, ?_⟩
    rw [Finset.eq_of_subset_of_card_le (seen_mono w h.le) hf.2.symm.le]
  · refine ⟨y, x, h, by omega, hf.1.symm, ?_⟩
    rw [Finset.eq_of_subset_of_card_le (seen_mono w h.le) hf.2.le]

-- Every closed walk from `s` has a sub-walk that is a closed walk from `s` with fewer than
-- `|V'| (m + 1)` steps traversing the same edges.
private theorem exists_short {i : KChinesePostmanInstance} :
    ∀ w : List Step, IsCycleFrom i w → ∃ w', IsCycleFrom i w' ∧ w'.Sublist w ∧
      (∀ st ∈ w, ∃ st' ∈ w', st'.2.1 = st.2.1) ∧
      w'.length < (verts i).card * (i.2.1.length + 1) := by
  intro w
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hw
    by_cases hlen : w.length < (verts i).card * (i.2.1.length + 1)
    · exact ⟨w, hw, List.Sublist.refl w, fun st hst => ⟨st, hst, rfl⟩, hlen⟩
    · obtain ⟨a, b, hab, hb, hv, hs⟩ := exists_removable hw (by omega)
      have hw₁ := isCycleFrom_remove hw hab hb hv
      have hl₁ : (w.take a ++ w.drop b).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨w', hw', hsub, hcov, hshort⟩ := ih _ hl₁ _ rfl hw₁
      refine ⟨w', hw', hsub.trans ?_, fun st hst => ?_, hshort⟩
      · have h₁ : (w.take a ++ w.drop b).Sublist (w.take a ++ w.drop a) :=
          (List.drop_sublist_drop_left w hab.le).append_left _
        rwa [List.take_append_drop] at h₁
      · rw [← List.take_append_drop b w] at hst
        rcases List.mem_append.mp hst with h | h
        · have hj : st.2.1 ∈ seen w b := by
            simp only [seen, List.mem_toFinset, List.mem_map]
            exact ⟨st, h, rfl⟩
          have hj' := hs hj
          simp only [seen, List.mem_toFinset, List.mem_map] at hj'
          obtain ⟨st'', hst'', he⟩ := hj'
          obtain ⟨st', hst', he'⟩ := hcov st'' (List.mem_append_left _ hst'')
          exact ⟨st', hst', he'.trans he⟩
        · exact hcov st (List.mem_append_right _ h)

/-! ### The check on decoded instances -/

-- A walk of a certificate: its steps, the length of each step, and the slack, the bound minus the
-- sum of the lengths.
private abbrev Walk := List Step × List ℕ × ℕ

-- A certificate: at most `k` walks, and the edge indices `0, …, m - 1` as pairs `(false, j)`.
private abbrev Certificate := List Walk × List (Bool × ℕ)

-- Edge `j`, and `(0, 0, 0)` past the end of the list.
private def edgeAt (i : KChinesePostmanInstance) (j : ℕ) : ℕ × ℕ × ℕ := i.2.1.getD j (0, 0, 0)

-- The start and end vertices of a step, read on the edge it names whatever its first component.
private def ends (i : KChinesePostmanInstance) (st : Step) : ℕ × ℕ :=
  if st.2.2 then ((edgeAt i st.2.1).1, (edgeAt i st.2.1).2.1)
  else ((edgeAt i st.2.1).2.1, (edgeAt i st.2.1).1)

private theorem stepEnds_eq {i : KChinesePostmanInstance} {st : Step} (h : st.1 = false) :
    stepEnds (mixed i) st = ends i st := by
  obtain ⟨b, j, d⟩ := st
  simp only at h
  subst h
  cases d <;> rfl

private theorem stepLength_eq {i : KChinesePostmanInstance} {st : Step} (h : st.1 = false) :
    stepLength (mixed i) st = (edgeAt i st.2.1).2.2 := by
  obtain ⟨b, j, d⟩ := st
  simp only at h
  subst h
  rfl

-- The marker that stands before the first step of a walk and after its last step.
private def mark : Step := (true, 0, false)

-- The step `a` follows the step `b`; `a` is the marker after the last step, `b` the marker before
-- the first one.
private def linkOk (i : KChinesePostmanInstance) (a b : Step) : Bool :=
  if a.1 then b.1 || decide ((ends i b).2 = i.2.2.1)
  else if b.1 then decide ((ends i a).1 = i.2.2.1)
  else decide ((ends i b).2 = (ends i a).1)

private def stepOk (i : KChinesePostmanInstance) (st : Step) : Bool :=
  !st.1 && decide (st.2.1 < i.2.1.length)

private def walkOk (i : KChinesePostmanInstance) (w : Walk) : Bool :=
  w.1.all (stepOk i) &&
    -- The length test, always true, gives the comparison the shape of `all2`.
    (decide ((w.1 ++ [mark]).length = (mark :: w.1).length) &&
      ((w.1 ++ [mark]).zip (mark :: w.1)).all fun p => linkOk i p.1 p.2) &&
    (decide (w.1.length = w.2.1.length) &&
      (w.1.zip w.2.1).all fun p => decide (p.2 = (edgeAt i p.1.2.1).2.2)) &&
    decide (w.2.1.sum + w.2.2 = i.2.2.2.2)

private def coverOk (i : KChinesePostmanInstance) (W : List Walk) (J : List (Bool × ℕ)) :
    Bool :=
  -- One index per edge; the `all` part, always true, gives the comparison the shape of `all2`.
  (decide (i.2.1.length = J.length) && (i.2.1.zip J).all fun _ => true) &&
    J.all (fun j => !j.1 && decide (j.2 < i.2.1.length)) &&
    -- The length test, always true, gives the comparison the shape of `all2`.
    (decide ((J ++ [(true, 0)]).length = ((true, 0) :: J).length) &&
      ((J ++ [(true, 0)]).zip ((true, 0) :: J)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) &&
    J.all fun j => W.any fun w => w.1.any fun st => decide (st.2.1 = j.2)

-- The check of a certificate against a decoded instance.
private def check (i : KChinesePostmanInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1)) &&
    decide (i.2.2.1 < i.1) && decide (0 < i.2.2.2.1) && decide (0 < i.2.2.2.2) &&
    !decide (i.2.2.2.1 < c.1.length) && c.1.all (walkOk i) && coverOk i c.1 c.2

-- After a step `a`, the link checks of the rest of a walk say that it chains on from `a` and
-- ends at `s`.
private theorem links_after (i : KChinesePostmanInstance) :
    ∀ (a : Step) (l : List Step), a.1 = false → (∀ st ∈ l, st.1 = false) →
      ((((l ++ [mark]).zip (a :: l)).all fun p => linkOk i p.1 p.2) = true ↔
        List.IsChain (fun x y => (ends i x).2 = (ends i y).1) (a :: l) ∧
          (ends i ((a :: l).getLast (List.cons_ne_nil _ _))).2 = i.2.2.1)
  | a, [], ha, _ => by simp [linkOk, mark, ha]
  | a, b :: l, ha, hl => by
    have hb : b.1 = false := hl b List.mem_cons_self
    have ih := links_after i b l hb fun st hst => hl st (List.mem_cons_of_mem _ hst)
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih,
      List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    simp only [linkOk, hb, ha, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    tauto

-- The link checks of a walk whose steps are not markers say that it is a closed walk from `s`.
private theorem links_iff (i : KChinesePostmanInstance) (l : List Step)
    (hl : ∀ st ∈ l, st.1 = false) :
    ((((l ++ [mark]).zip (mark :: l)).all fun p => linkOk i p.1 p.2) = true) ↔
      List.IsChain (fun x y => (ends i x).2 = (ends i y).1) l ∧
        (∀ st ∈ l.head?, (ends i st).1 = i.2.2.1) ∧
        ∀ st ∈ l.getLast?, (ends i st).2 = i.2.2.1 := by
  cases l with
  | nil => simp [linkOk, mark]
  | cons a l =>
    have ha : a.1 = false := hl a List.mem_cons_self
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      links_after i a l ha fun st hst => hl st (List.mem_cons_of_mem _ hst)]
    simp only [linkOk, ha, mark, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', List.getLast?_eq_some_getLast
        (List.cons_ne_nil a l)]
    tauto

-- A passing walk is a closed walk from `s` of length at most `K`.
private theorem walkOk_sound {i : KChinesePostmanInstance} {w : Walk} (h : walkOk i w = true) :
    IsCycleFrom i w.1 ∧ (w.1.map (stepLength (mixed i))).sum ≤ i.2.2.2.2 := by
  obtain ⟨steps, lens, slack⟩ := w
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hst, -, hlink⟩, hlen, hzip⟩, hsum⟩ := h
  have hflag : ∀ st ∈ steps, st.1 = false := fun st h' => by
    have := hst st h'
    simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this.1
  have hlinks := (links_iff i steps hflag).mp (List.all_eq_true.mpr hlink)
  refine ⟨⟨fun st h' => ?_, (List.IsChain.iff_of_mem_imp fun a b ha hb => by
    rw [stepEnds_eq (hflag a ha), stepEnds_eq (hflag b hb)]).mp hlinks.1, fun st h' => ?_,
    fun st h' => ?_⟩, ?_⟩
  · have := hst st h'
    simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this
  · rw [stepEnds_eq (hflag st (List.mem_of_mem_head? h'))]
    exact hlinks.2.1 st h'
  · rw [stepEnds_eq (hflag st (List.mem_of_mem_getLast? h'))]
    exact hlinks.2.2 st h'
  · have hmap : steps.map (stepLength (mixed i)) = lens := by
      rw [List.map_congr_left fun st h' => stepLength_eq (hflag st h')]
      clear hst hlink hsum hflag hlinks
      induction steps generalizing lens with
      | nil => cases lens <;> simp_all
      | cons a steps ih =>
        cases lens with
        | nil => simp at hlen
        | cons b lens =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
            List.mem_cons, forall_eq_or_imp] at hlen hzip
          simp only [List.map_cons, ih lens hlen hzip.2, hzip.1]
    rw [hmap]
    omega

-- A strictly increasing list of `m` numbers below `m` contains every number below `m`.
private theorem mem_of_increasing {J : List ℕ} {m : ℕ} (hlen : J.length = m)
    (hlt : ∀ j ∈ J, j < m) (hinc : List.IsChain (· < ·) J) {j : ℕ} (hj : j < m) : j ∈ J := by
  have hnd : J.Nodup := hinc.pairwise.nodup
  have hsub : J ⊆ List.range m := fun a ha => List.mem_range.mpr (hlt a ha)
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  exact hperm.mem_iff.mpr (List.mem_range.mpr hj)

-- After the index pair `a`, the order checks of the rest of an index list that holds no marker
-- say that the numbers increase from `a` on.
private theorem increasing_after : ∀ (a : Bool × ℕ) (l : List (Bool × ℕ)), a.1 = false →
    (∀ j ∈ l, j.1 = false) →
    ((((l ++ [(true, 0)]).zip (a :: l)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) = true ↔
      List.IsChain (· < ·) (a.2 :: l.map Prod.snd))
  | a, [], _, _ => by simp
  | a, b :: l, ha, hl => by
    have hb : b.1 = false := hl b List.mem_cons_self
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      increasing_after b l hb fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons,
      List.isChain_cons_cons]
    simp [ha, hb]

-- The order checks of an index list that holds no marker say that its numbers increase.
private theorem increasing_iff (J : List (Bool × ℕ)) (hJ : ∀ j ∈ J, j.1 = false) :
    ((((J ++ [(true, 0)]).zip ((true, 0) :: J)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) = true ↔
      List.IsChain (· < ·) (J.map Prod.snd)) := by
  cases J with
  | nil => simp
  | cons a l =>
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      increasing_after a l (hJ a List.mem_cons_self) fun j hj => hJ j (List.mem_cons_of_mem _ hj)]
    simp

-- A passing certificate gives a well-formed instance with `k` closed walks from `s`, the
-- certificate's walks and empty ones, that cover every edge within the bound.
private theorem check_sound {i : KChinesePostmanInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ KChinesePostmanFeasible i := by
  obtain ⟨n, E, s, k, K⟩ := i
  obtain ⟨W, J⟩ := c
  simp only [check, coverOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hs⟩, hk⟩, hK⟩, hW⟩, hwalks⟩, ⟨⟨⟨hJlen, -⟩, hJ⟩, -, hinc⟩, hcov⟩ := h
  refine ⟨⟨fun e he => by simpa using hE e he, hs, hk, hK⟩, ?_⟩
  have hJflag : ∀ j ∈ J, j.1 = false := fun j hj => (hJ j hj).1
  have hinc' := (increasing_iff J hJflag).mp (List.all_eq_true.mpr hinc)
  refine ⟨W.map Prod.fst ++ List.replicate (k - W.length) [], ?_, fun w hw => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_map, List.length_replicate]
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact walkOk_sound (hwalks w' hw')
    · obtain rfl := List.eq_of_mem_replicate hw
      exact ⟨⟨by simp, List.isChain_nil, by simp, by simp⟩, by simp⟩
  · have hjJ : j ∈ J.map Prod.snd := by
      refine mem_of_increasing (by simpa using hJlen.symm) (fun a ha => ?_) hinc' hj
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hJ b hb).2
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hjJ
    have hc := hcov b hb
    simp only [List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw, st, hst, he⟩ := hc
    exact ⟨w.1, List.mem_append_left _ (List.mem_map_of_mem hw), st, hst, he⟩

open Classical in
-- A short closed walk from `s` with the edges of a closed walk `w` from `s`.
private noncomputable def shortOf (i : KChinesePostmanInstance) (w : List Step) : List Step :=
  if h : IsCycleFrom i w then Classical.choose (exists_short w h) else []

private theorem shortOf_spec {i : KChinesePostmanInstance} {w : List Step}
    (h : IsCycleFrom i w) :
    IsCycleFrom i (shortOf i w) ∧ (shortOf i w).Sublist w ∧
      (∀ st ∈ w, ∃ st' ∈ shortOf i w, st'.2.1 = st.2.1) ∧
      (shortOf i w).length < (verts i).card * (i.2.1.length + 1) := by
  simp only [shortOf, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_short w h)

-- The certificate's entry for a closed walk `w` from `s`.
private def walkOf (i : KChinesePostmanInstance) (w : List Step) : Walk :=
  (w, w.map fun st => (edgeAt i st.2.1).2.2,
    i.2.2.2.2 - (w.map fun st => (edgeAt i st.2.1).2.2).sum)

private theorem zip_map_all {f : Step → ℕ} :
    ∀ w : List Step, ((w.zip (w.map f)).all fun p => decide (p.2 = f p.1)) = true
  | [] => rfl
  | a :: w => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, decide_true,
      Bool.true_and, zip_map_all w]

private theorem walkOk_walkOf {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (hsum : (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2) :
    walkOk i (walkOf i w) = true := by
  have hflag : ∀ st ∈ w, st.1 = false := fun st h => (hw.1 st h).1
  have hmap : (w.map fun st => (edgeAt i st.2.1).2.2) = w.map (stepLength (mixed i)) :=
    List.map_congr_left fun st h => (stepLength_eq (hflag st h)).symm
  have hlinks : (((w ++ [mark]).zip (mark :: w)).all fun p => linkOk i p.1 p.2) = true := by
    refine (links_iff i w hflag).mpr ⟨(List.IsChain.iff_of_mem_imp fun a b ha hb => by
      rw [stepEnds_eq (hflag a ha), stepEnds_eq (hflag b hb)]).mpr hw.2.1, fun st h => ?_,
      fun st h => ?_⟩
    · rw [← stepEnds_eq (hflag st (List.mem_of_mem_head? h))]
      exact hw.2.2.1 st h
    · rw [← stepEnds_eq (hflag st (List.mem_of_mem_getLast? h))]
      exact hw.2.2.2 st h
  have hle : (w.map fun st => (edgeAt i st.2.1).2.2).sum ≤ i.2.2.2.2 := hmap ▸ hsum
  have hsteps : w.all (stepOk i) = true := by
    simp only [List.all_eq_true, stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact hw.1
  simp only [walkOf, walkOk, hsteps, hlinks, zip_map_all w, List.length_append, List.length_cons,
    List.length_nil, List.length_map, Nat.add_sub_cancel' hle, decide_true, Bool.and_true]

-- The certificate of `k` closed walks from `s` that cover every edge within the bound: for each
-- edge, a walk that traverses it, made short, without repetitions; and the edge indices.
private noncomputable def certOf (i : KChinesePostmanInstance) (cycles : List (List Step)) :
    Certificate :=
  ((((List.range i.2.1.length).map fun j =>
      if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
        Classical.choose h else 0).dedup.map fun a => walkOf i (shortOf i (cycles.getD a []))),
    (List.range i.2.1.length).map fun j => (false, j))

-- A well-formed instance with `k` closed walks from `s` covering every edge within the bound
-- passes its certificate.
private theorem check_complete {i : KChinesePostmanInstance} (hwf : WellFormed i)
    {cycles : List (List Step)} (hlen : cycles.length = i.2.2.2.1)
    (hcyc : ∀ w ∈ cycles, IsCycleFrom i w ∧ (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2)
    (hcov : ∀ j < i.2.1.length, ∃ w ∈ cycles, ∃ st ∈ w, st.2.1 = j) :
    check i (certOf i cycles) = true := by
  classical
  obtain ⟨hE, hs, hk, hK⟩ := hwf
  -- For each edge, the index of a walk that traverses it.
  have hex : ∀ j < i.2.1.length, ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j := by
    intro j hj
    obtain ⟨w, hw, st, hst, he⟩ := hcov j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨a, ha, st, hst, he⟩
  set pick : ℕ → ℕ := fun j =>
    if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
      Classical.choose h else 0 with hpick
  have hpick_spec : ∀ j < i.2.1.length, ∃ ha : pick j < cycles.length,
      ∃ st ∈ cycles[pick j], st.2.1 = j := by
    intro j hj
    simp only [hpick, hex j hj, ↓reduceDIte]
    exact Classical.choose_spec (hex j hj)
  set A := ((List.range i.2.1.length).map pick).dedup with hA
  have hAlt : ∀ a ∈ A, a < cycles.length := by
    intro a ha
    rw [hA, List.mem_dedup, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (hpick_spec j (List.mem_range.mp hj)).1
  have hAlen : A.length ≤ cycles.length := by
    have := ((List.nodup_dedup _).subperm fun a ha => List.mem_range.mpr (hAlt a ha)).length_le
    simpa using this
  -- Each walk of the certificate passes.
  have hwalk : ∀ a ∈ A, walkOk i (walkOf i (shortOf i (cycles.getD a []))) = true := by
    intro a ha
    have hmem : cycles.getD a [] ∈ cycles := by
      rw [List.getD_eq_getElem _ _ (hAlt a ha)]
      exact List.getElem_mem _
    obtain ⟨hcy, hsum⟩ := hcyc _ hmem
    obtain ⟨hsh, hsub, -, -⟩ := shortOf_spec hcy
    exact walkOk_walkOf hsh ((((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _)).trans hsum)
  have hEok : (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hE
  have hWok : ((A.map fun a => walkOf i (shortOf i (cycles.getD a []))).all (walkOk i)) =
      true := by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hwalk a ha
  have hJok : (((List.range i.2.1.length).map fun j => ((false, j) : Bool × ℕ)).all
      fun j => !j.1 && decide (j.2 < i.2.1.length)) = true := by
    simp
  have hflag : ∀ j ∈ (List.range i.2.1.length).map (fun j => ((false, j) : Bool × ℕ)),
      j.1 = false := by
    intro j hj
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp hj
    rfl
  have hinc := (increasing_iff _ hflag).mpr (by
    rw [List.map_map]
    simpa using List.pairwise_lt_range.isChain)
  have hcovok : (((List.range i.2.1.length).map fun j => ((false, j) : Bool × ℕ)).all fun j =>
      (A.map fun a => walkOf i (shortOf i (cycles.getD a []))).any fun w =>
        w.1.any fun st => decide (st.2.1 = j.2)) = true := by
    simp only [List.all_eq_true, List.mem_map, List.any_eq_true, decide_eq_true_eq]
    rintro _ ⟨j', hj', rfl⟩
    have hj'' := List.mem_range.mp hj'
    obtain ⟨hlt, st, hst, he⟩ := hpick_spec j' hj''
    have hmem : pick j' ∈ A := by
      rw [hA, List.mem_dedup]
      exact List.mem_map_of_mem hj'
    have hget : cycles.getD (pick j') [] = cycles[pick j'] := List.getD_eq_getElem _ _ hlt
    obtain ⟨hcy, -⟩ := hcyc _ (List.getElem_mem hlt)
    obtain ⟨-, -, hcover, -⟩ := shortOf_spec hcy
    obtain ⟨st', hst', he'⟩ := hcover st hst
    refine ⟨_, ⟨pick j', hmem, rfl⟩, st', ?_, he'.trans he⟩
    rw [walkOf, hget]
    exact hst'
  simp only [check, certOf, coverOk, ← hpick, ← hA, hEok, hWok, hJok, hinc, hcovok,
    decide_true, List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_nil, Bool.true_and, Bool.and_true, decide_eq_true hs, decide_eq_true hk,
    decide_eq_true hK]
  rw [Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun _ _ => rfl⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  omega

/-! ### The check on raw bit strings -/

-- The first component of a step or of an index pair, read on its encoding.
private def flagRaw (p : List Bool) : Bool := (firstFrame p).headD false

-- The direction of a step, read on its encoding.
private def dirRaw (st : List Bool) : Bool := (afterFrame (afterFrame st)).headD false

-- The edge a step names, read on the edge list `E` and the step `st`.
private def edgeRaw (E st : List Bool) : List Bool := frameAt (firstFrame (afterFrame st)) E

private def startRaw (E st : List Bool) : List Bool :=
  if dirRaw st then firstFrame (edgeRaw E st) else firstFrame (afterFrame (edgeRaw E st))

private def endRaw (E st : List Bool) : List Bool :=
  if dirRaw st then firstFrame (afterFrame (edgeRaw E st)) else firstFrame (edgeRaw E st)

-- An edge, read on `delimit N ++ e`.
private def edgeOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat N)

-- A step, read on `delimit E ++ st`.
private def stepOkRaw (E st : List Bool) : Bool :=
  !flagRaw st && frameLt (firstFrame (afterFrame st)) E

-- A step `a` after a step `b`, read on `delimit (delimit E ++ S) ++ delimit a ++ b`.
private def linkOkRaw (c a b : List Bool) : Bool :=
  if flagRaw a then
    flagRaw b || decide (decodeNat (endRaw (firstFrame c) b) = decodeNat (afterFrame c))
  else if flagRaw b then
    decide (decodeNat (startRaw (firstFrame c) a) = decodeNat (afterFrame c))
  else decide (decodeNat (endRaw (firstFrame c) b) = decodeNat (startRaw (firstFrame c) a))

-- The length `l` given for a step `st`, read on `delimit E ++ delimit st ++ l`.
private def lenOkRaw (E st l : List Bool) : Bool :=
  decide (decodeNat l = decodeNat (afterFrame (afterFrame (edgeRaw E st))))

-- The scan that makes a binary payload canonical: copy it, and end it with `true` if it ends
-- with `false`.
private def natStep : Option Bool → Bool → Option Bool × List Bool := fun _ b => (some b, [b])

private def natFinish : Option Bool → List Bool
  | some false => [true]
  | _ => []

-- As many `true` bits as `y` has bits.
private def ones (y : List Bool) : List Bool :=
  scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) () y

-- The SUBSET-SUM encoding of the bound `K` and the numbers `lens` and `slack`, made canonical.
private def sumRaw (K lens slack : List Bool) : List Bool :=
  delimit (normalizeNat K) ++ (frameMap natStep natFinish none lens ++ delimit (normalizeNat slack))

-- The lengths `lens` and the slack sum to the bound `K`.
private def sumOkRaw (K lens slack : List Bool) : Bool :=
  ssCheck (sumRaw K lens slack) (ones (sumRaw K lens slack))

private def markRaw : List Bool := bitEncode mark

-- A walk `w`, read on `delimit (delimit E ++ (delimit S ++ K)) ++ w`.
private def walkOkRaw (c w : List Bool) : Bool :=
  allF stepOkRaw (firstFrame c) (firstFrame w) &&
    all2 linkOkRaw (delimit (firstFrame c) ++ firstFrame (afterFrame c))
      (firstFrame w ++ delimit markRaw) (delimit markRaw ++ firstFrame w) &&
    all2 lenOkRaw (firstFrame c) (firstFrame w) (firstFrame (afterFrame w)) &&
    sumOkRaw (afterFrame (afterFrame c)) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def indexMarkRaw : List Bool := bitEncode ((true, 0) : Bool × ℕ)

-- An index pair `j`, read on `delimit E ++ j`.
private def indexOkRaw (E j : List Bool) : Bool := !flagRaw j && frameLt (afterFrame j) E

-- An index pair `a` after an index pair `b`, read on `delimit c ++ delimit a ++ b`.
private def increasingRaw (_c a b : List Bool) : Bool :=
  flagRaw a || flagRaw b || decide (decodeNat (afterFrame b) < decodeNat (afterFrame a))

-- The step `st` traverses the edge of the index pair `j`, read on `delimit j ++ st`.
private def hitsRaw (j st : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame st)) = decodeNat (afterFrame j))

-- Some step of the walk `w` traverses the edge of `j`, read on `delimit j ++ w`.
private def walkHitsRaw (j w : List Bool) : Bool := anyF hitsRaw j (firstFrame w)

-- Some walk of `W` traverses the edge of `j`, read on `delimit W ++ j`.
private def coveredRaw (W j : List Bool) : Bool := anyF walkHitsRaw j W

-- The check that always passes, so that `all2 trueRaw` only compares numbers of frames.
private def trueRaw (_c _a _b : List Bool) : Bool := true

-- The index pairs `J` against the edges `E` and the walks `W`.
private def coverOkRaw (E W J : List Bool) : Bool :=
  all2 trueRaw [] E J && allF indexOkRaw E J &&
    all2 increasingRaw [] (J ++ delimit indexMarkRaw) (delimit indexMarkRaw ++ J) &&
    allF coveredRaw W J

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  allF edgeOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame x))) < decodeNat (firstFrame x)) &&
    !(firstFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty &&
    !(afterFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty &&
    !frameLt (firstFrame (afterFrame (afterFrame (afterFrame x)))) (firstFrame w) &&
    allF walkOkRaw (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++
        afterFrame (afterFrame (afterFrame (afterFrame x))))) (firstFrame w) &&
    coverOkRaw (firstFrame (afterFrame x)) (firstFrame w) (afterFrame w)

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KChinesePostmanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = !decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp only [List.isEmpty_cons, Nat.pos_iff_ne_zero, ne_eq, this, not_false_eq_true,
      decide_true, Bool.not_true]

-- A raw list that decodes is the frames of payloads that decode to its elements.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] (ps : List (List Bool)) :
    bitDecode (α := List α) (ps.map delimit).flatten = ps.mapM bitDecode := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

private theorem decode_append_frame {α : Type} [BitstringEncoding α] {r p : List Bool}
    {as : List α} {a : α} (hr : bitDecode r = some as) (hp : bitDecode p = some a) :
    bitDecode (α := List α) (r ++ delimit p) = some (as ++ [a]) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hr
  have he : (ps.map delimit).flatten ++ delimit p = ((ps ++ [p]).map delimit).flatten := by simp
  rw [he, decode_frames, List.mapM_eq_some_iff_forall₂]
  exact List.rel_append hf (List.Forall₂.cons hp List.Forall₂.nil)

private theorem decode_cons_frame {α : Type} [BitstringEncoding α] {r p : List Bool}
    {as : List α} {a : α} (hr : bitDecode r = some as) (hp : bitDecode p = some a) :
    bitDecode (α := List α) (delimit p ++ r) = some (a :: as) := by
  rw [decode_list_delimit, hp, hr]
  rfl

-- Past the last frame, `frameAt` gives the empty payload.
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

-- The fields of the edge at a binary index, `(0, 0, 0)` past the end of the list.
private theorem edge_fields {E : List Bool} {es : List (ℕ × ℕ × ℕ)} (hE : bitDecode E = some es)
    (j : List Bool) :
    decodeNat (firstFrame (frameAt j E)) = (es.getD (decodeNat j) (0, 0, 0)).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt j E))) = (es.getD (decodeNat j) (0, 0, 0)).2.1 ∧
      decodeNat (afterFrame (afterFrame (frameAt j E))) =
        (es.getD (decodeNat j) (0, 0, 0)).2.2 := by
  by_cases hj : decodeNat j < es.length
  · have he := frameAt_decode hE hj
    rw [List.getD_eq_getElem _ _ hj]
    generalize es[decodeNat j] = e at he
    obtain ⟨u, v, l⟩ := e
    obtain ⟨hu, hvl⟩ := decode_pair_fields he
    obtain ⟨hv, hl⟩ := decode_pair_fields hvl
    exact ⟨decodeNat_of_decode hu, decodeNat_of_decode hv, decodeNat_of_decode hl⟩
  · rw [frameAt_of_le hE (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl, rfl⟩

private theorem step_fields {st : List Bool} {a : Step} (h : bitDecode st = some a) :
    flagRaw st = a.1 ∧ decodeNat (firstFrame (afterFrame st)) = a.2.1 ∧ dirRaw st = a.2.2 := by
  obtain ⟨b, j, d⟩ := a
  obtain ⟨hb, hjd⟩ := decode_pair_fields h
  obtain ⟨hj, hd⟩ := decode_pair_fields hjd
  simp only [flagRaw, dirRaw, bool_eq_of_decode hb, bool_eq_of_decode hd, List.headD_cons,
    decodeNat_of_decode hj, and_self]

private theorem ends_raw {i : KChinesePostmanInstance} {E st : List Bool}
    (hE : bitDecode E = some i.2.1) {a : Step} (h : bitDecode st = some a) :
    decodeNat (startRaw E st) = (ends i a).1 ∧ decodeNat (endRaw E st) = (ends i a).2 := by
  obtain ⟨-, hj, hd⟩ := step_fields h
  obtain ⟨hu, hv, -⟩ := edge_fields hE (firstFrame (afterFrame st))
  simp only [startRaw, endRaw, edgeRaw, hd, ends, edgeAt, ← hj]
  cases a.2.2 <;> simp [hu, hv]

private theorem edgeOkRaw_eq (N e : List Bool) {x : ℕ × ℕ × ℕ} (he : bitDecode e = some x) :
    edgeOkRaw N e = (decide (x.1 < decodeNat N) && decide (x.2.1 < decodeNat N)) := by
  obtain ⟨u, v, l⟩ := x
  obtain ⟨hu, hvl⟩ := decode_pair_fields he
  obtain ⟨hv, -⟩ := decode_pair_fields hvl
  simp only [edgeOkRaw, decodeNat_of_decode hu, decodeNat_of_decode hv]

private theorem stepOkRaw_eq {i : KChinesePostmanInstance} {E st : List Bool}
    (hE : bitDecode E = some i.2.1) {a : Step} (h : bitDecode st = some a) :
    stepOkRaw E st = stepOk i a := by
  obtain ⟨hf, hj, -⟩ := step_fields h
  simp only [stepOkRaw, stepOk, hf, frameLt_decode hE, hj]

private theorem linkOkRaw_eq {i : KChinesePostmanInstance} {E S a b : List Bool}
    (hE : bitDecode E = some i.2.1) (hS : decodeNat S = i.2.2.1) {sa sb : Step}
    (ha : bitDecode a = some sa) (hb : bitDecode b = some sb) :
    linkOkRaw (delimit E ++ S) a b = linkOk i sa sb := by
  obtain ⟨hfa, -, -⟩ := step_fields ha
  obtain ⟨hfb, -, -⟩ := step_fields hb
  obtain ⟨hsa, -⟩ := ends_raw hE ha
  obtain ⟨-, heb⟩ := ends_raw hE hb
  simp only [linkOkRaw, linkOk, firstFrame_delimit, afterFrame_delimit, hfa, hfb, hsa, heb, hS]

private theorem lenOkRaw_eq {i : KChinesePostmanInstance} {E st l : List Bool}
    (hE : bitDecode E = some i.2.1) {a : Step} {n : ℕ} (ha : bitDecode st = some a)
    (hl : bitDecode (α := ℕ) l = some n) :
    lenOkRaw E st l = decide (n = (edgeAt i a.2.1).2.2) := by
  obtain ⟨-, hj, -⟩ := step_fields ha
  obtain ⟨-, -, hlen⟩ := edge_fields hE (firstFrame (afterFrame st))
  rw [lenOkRaw, edgeRaw, hlen, hj, decodeNat_of_decode hl]
  rfl

private theorem scan_nat_aux : ∀ (q : Option Bool) (p : List Bool),
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q)
  | q, [] => by simp [scan]
  | q, b :: p => by
    rw [scan, natStep]
    simp only [List.cons_append, List.nil_append, scan_nat_aux (some b) p]
    cases p with
    | nil => rfl
    | cons c p =>
      cases h : (c :: p).getLast? with
      | none => simp at h
      | some x => simp [h]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some c => cases c <;> simp [natFinish]

private theorem ones_eq : ∀ y : List Bool, ones y = y.map fun _ => true
  | [] => rfl
  | b :: y => by
    have h := ones_eq y
    simp only [ones] at h ⊢
    rw [scan, List.map_cons, h]
    rfl

private theorem sumOkRaw_eq {K lens slack : List Bool} {ls : List ℕ}
    (hl : bitDecode (α := List ℕ) lens = some ls) :
    sumOkRaw K lens slack = decide (ls.sum + decodeNat slack = decodeNat K) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode hl
  have hmap : frameMap natStep natFinish none (ps.map delimit).flatten =
      ls.flatMap fun a => delimit (encodeNat a) := by
    rw [frameMap_frames]
    clear hl
    induction hf with
    | nil => rfl
    | cons hp _ ih =>
      simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at ih ⊢
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih, decodeNat_of_decode hp]
  have hraw : sumRaw K (ps.map delimit).flatten slack =
      Cslib.Complexity.Karp.encodeSS (ls ++ [decodeNat slack]) (decodeNat K) := by
    simp only [sumRaw, hmap, Cslib.Complexity.Karp.encodeSS, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have hpick : pick (ls ++ [decodeNat slack]) (ones (Cslib.Complexity.Karp.encodeSS
      (ls ++ [decodeNat slack]) (decodeNat K))) = ls ++ [decodeNat slack] := by
    rw [ones_eq, List.map_const']
    refine Cslib.Complexity.SSVerifierSum.pick_all _ _ ?_
    simp only [Cslib.Complexity.Karp.encodeSS, List.length_append]
    have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap (ls ++ [decodeNat slack])
    simp only [List.length_append] at this
    omega
  rw [sumOkRaw, hraw]
  have := Cslib.Complexity.Karp.SSVerify.ssCheck_encode (ls ++ [decodeNat slack]) (decodeNat K)
    (ones (Cslib.Complexity.Karp.encodeSS (ls ++ [decodeNat slack]) (decodeNat K)))
  rw [hpick, List.sum_append, List.sum_singleton] at this
  rw [Bool.eq_iff_iff, this, decide_eq_true_iff]

private theorem walkOkRaw_eq {i : KChinesePostmanInstance} {E S K w : List Bool}
    (hE : bitDecode E = some i.2.1) (hS : decodeNat S = i.2.2.1)
    (hK : decodeNat K = i.2.2.2.2) {wk : Walk} (hw : bitDecode w = some wk) :
    walkOkRaw (delimit E ++ (delimit S ++ K)) w = walkOk i wk := by
  obtain ⟨steps, lens, slack⟩ := wk
  obtain ⟨hsteps, hrest⟩ := decode_pair_fields hw
  obtain ⟨hlens, hslack⟩ := decode_pair_fields hrest
  have hmark : bitDecode (α := Step) markRaw = some mark := bitDecode_bitEncode _
  simp only [walkOkRaw, walkOk, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hsteps (fun st a h => stepOkRaw_eq hE h),
    all2_decode (decode_append_frame hsteps hmark) (decode_cons_frame hsteps hmark)
      (fun a b sa sb ha hb => linkOkRaw_eq hE hS ha hb),
    all2_decode hsteps hlens (fun st l a n ha hl => lenOkRaw_eq hE ha hl),
    sumOkRaw_eq hlens, decodeNat_of_decode hslack, hK]

private theorem indexOkRaw_eq {i : KChinesePostmanInstance} {E j : List Bool}
    (hE : bitDecode E = some i.2.1) {x : Bool × ℕ} (h : bitDecode j = some x) :
    indexOkRaw E j = (!x.1 && decide (x.2 < i.2.1.length)) := by
  obtain ⟨b, v⟩ := x
  obtain ⟨hb, hv⟩ := decode_pair_fields h
  simp only [indexOkRaw, flagRaw, bool_eq_of_decode hb, List.headD_cons, frameLt_decode hE,
    decodeNat_of_decode hv]

private theorem increasingRaw_eq (c : List Bool) {a b : List Bool} {x y : Bool × ℕ}
    (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    increasingRaw c a b = (x.1 || y.1 || decide (y.2 < x.2)) := by
  obtain ⟨hxa, hxb⟩ := decode_pair_fields ha
  obtain ⟨hya, hyb⟩ := decode_pair_fields hb
  simp only [increasingRaw, flagRaw, bool_eq_of_decode hxa, bool_eq_of_decode hya,
    List.headD_cons, decodeNat_of_decode hxb, decodeNat_of_decode hyb]

private theorem coveredRaw_eq {Wr j : List Bool} {W : List Walk} {x : Bool × ℕ}
    (hW : bitDecode Wr = some W) (hj : bitDecode j = some x) :
    coveredRaw Wr j = W.any fun w => w.1.any fun st => decide (st.2.1 = x.2) := by
  obtain ⟨-, hv⟩ := decode_pair_fields hj
  rw [coveredRaw, anyF_decode hW]
  intro w wk hw
  obtain ⟨hsteps, -⟩ := decode_pair_fields hw
  rw [walkHitsRaw, anyF_decode hsteps]
  intro st a ha
  obtain ⟨-, hidx, -⟩ := step_fields ha
  rw [hitsRaw, hidx, decodeNat_of_decode hv]

private theorem coverOkRaw_eq {i : KChinesePostmanInstance} {E Wr Jr : List Bool}
    (hE : bitDecode E = some i.2.1) {W : List Walk} {J : List (Bool × ℕ)}
    (hW : bitDecode Wr = some W) (hJ : bitDecode Jr = some J) :
    coverOkRaw E Wr Jr = coverOk i W J := by
  have hmark : bitDecode (α := Bool × ℕ) indexMarkRaw = some (true, 0) := bitDecode_bitEncode _
  rw [coverOkRaw, coverOk, all2_decode (Q := fun _ _ => true) hE hJ (fun _ _ _ _ _ _ => rfl),
    allF_decode hJ (fun j x h => indexOkRaw_eq hE h),
    all2_decode (decode_append_frame hJ hmark) (decode_cons_frame hJ hmark)
      (fun a b x y ha hb => increasingRaw_eq [] ha hb),
    allF_decode hJ (fun j x h => coveredRaw_eq hW h)]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : KChinesePostmanInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, s, k, K⟩ := i
  obtain ⟨W, J⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hk, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hW, hJ⟩ := decode_pair_fields hw
  rw [checkRaw, check, allF_decode hE (fun e a he => edgeOkRaw_eq _ e he),
    allF_decode hW (fun wr wk h => walkOkRaw_eq (i := (n, E, s, k, K)) hE
      (decodeNat_of_decode hS) (decodeNat_of_decode hK) h),
    coverOkRaw_eq (i := (n, E, s, k, K)) hE hW hJ, frameLt_decode hW, isEmpty_eq, isEmpty_eq,
    decodeNat_of_decode hN, decodeNat_of_decode hS, decodeNat_of_decode hk,
    decodeNat_of_decode hK, Bool.not_not, Bool.not_not]

private theorem verify_of_decode {x w : List Bool} {i : KChinesePostmanInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := KChinesePostmanInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyFlag {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => flagRaw (g s) :=
  polyHead (hg.comp polyFirstFrame)

private theorem polyDir {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => dirRaw (g s) :=
  polyHead ((hg.comp polyAfterFrame).comp polyAfterFrame)

private theorem polyEdge {e st : List Bool → List Bool} (he : IsPolyTime e)
    (hst : IsPolyTime st) : IsPolyTime fun s => edgeRaw (e s) (st s) :=
  polyFrameAt ((hst.comp polyAfterFrame).comp polyFirstFrame) he

private theorem polyStart {e st : List Bool → List Bool} (he : IsPolyTime e)
    (hst : IsPolyTime st) : IsPolyTime fun s => startRaw (e s) (st s) :=
  polyIte (polyDir hst) ((polyEdge he hst).comp polyFirstFrame)
    (((polyEdge he hst).comp polyAfterFrame).comp polyFirstFrame)

private theorem polyEnd {e st : List Bool → List Bool} (he : IsPolyTime e)
    (hst : IsPolyTime st) : IsPolyTime fun s => endRaw (e s) (st s) :=
  polyIte (polyDir hst) (((polyEdge he hst).comp polyAfterFrame).comp polyFirstFrame)
    ((polyEdge he hst).comp polyFirstFrame)

private theorem polySumOk {K lens slack : List Bool → List Bool} (hK : IsPolyTime K)
    (hl : IsPolyTime lens) (hs : IsPolyTime slack) :
    IsPolyTime fun s => sumOkRaw (K s) (lens s) (slack s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hsum : IsPolyTime fun s => sumRaw (K s) (lens s) (slack s) :=
    polyAppend ((hK.comp hn).comp polyDelimit)
      (polyAppend (hl.comp (polyFrameMap natStep natFinish none)) ((hs.comp hn).comp polyDelimit))
  exact (polyPair hsum (hsum.comp (polyScan _ _ _))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt ((hA.comp hA).comp hF) hF)
  have hStep : IsPolyTime fun s => stepOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFlag hA)) (polyFrameLt ((hA.comp hA).comp hF) hF)
  have ha := hA.comp hF
  have hb := hA.comp hA
  have hcE := hF.comp hF
  have hcS := hF.comp hA
  have hLink : IsPolyTime fun s =>
      linkOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (polyFlag ha) (combine Bool.or (polyFlag hb) (polyNatEq (polyEnd hcE hb) hcS))
      (polyIteB (polyFlag hb) (polyNatEq (polyStart hcE ha) hcS)
        (polyNatEq (polyEnd hcE hb) (polyStart hcE ha)))
  have hLen : IsPolyTime fun s =>
      lenOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hb ((((polyEdge hF ha).comp hA).comp hA))
  have hMark := Cslib.Complexity.isPolyTime_const (α := List Bool) (delimit markRaw)
  have hWalk : IsPolyTime fun s => walkOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hStep (hF.comp hF) (hA.comp hF))
      (polyAll2 hLink (polyPack (hF.comp hF) ((hF.comp hA).comp hF))
        (polyAppend (hA.comp hF) hMark) (polyAppend hMark (hA.comp hF))))
      (polyAll2 hLen (hF.comp hF) (hA.comp hF) ((hA.comp hA).comp hF)))
      (polySumOk ((hF.comp hA).comp hA) ((hA.comp hA).comp hF) ((hA.comp hA).comp hA))
  have hIndex : IsPolyTime fun s => indexOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFlag hA)) (polyFrameLt (hA.comp hA) hF)
  have hInc : IsPolyTime fun s =>
      increasingRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyFlag ha) (polyFlag hb))
      (polyNatLt (hb.comp hA) (ha.comp hA))
  have hHits : IsPolyTime fun s => hitsRaw (firstFrame s) (afterFrame s) :=
    polyNatEq ((hA.comp hA).comp hF) (hF.comp hA)
  have hWalkHits : IsPolyTime fun s => walkHitsRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hHits hF (hA.comp hF)
  have hCovered : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hWalkHits hA hF
  have hIMark := Cslib.Complexity.isPolyTime_const (α := List Bool) (delimit indexMarkRaw)
  have hNil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  have hCover {E Wr J : List Bool → List Bool} (hE : IsPolyTime E) (hWr : IsPolyTime Wr)
      (hJ : IsPolyTime J) : IsPolyTime fun s => coverOkRaw (E s) (Wr s) (J s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyAll2 (P := trueRaw) (Cslib.Complexity.isPolyTime_const true) hNil hE hJ)
      (polyAllF hIndex hE hJ))
      (polyAll2 hInc hNil (polyAppend hJ hIMark) (polyAppend hIMark hJ)))
      (polyAllF hCovered hWr hJ)
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hS := ((hX.comp hA).comp hA).comp hF
  have hk := (((hX.comp hA).comp hA).comp hA).comp hF
  have hK := (((hX.comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hEdge hN hE) (polyNatLt hS hN))
    (polyNotB (hk.comp polyIsEmpty))) (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyFrameLt hk (hW.comp hF))))
    (polyAllF hWalk (polyPack hE (polyPack hS hK)) (hW.comp hF)))
    (hCover hE (hW.comp hF) (hW.comp hA))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KChinesePostmanInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_bool
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
      (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_step (st : Step) : (bitEncode st).length = 2 * st.2.1.size + 5 := by
  obtain ⟨b, j, d⟩ := st
  change (delimit [b] ++ (delimit (encodeNat j) ++ [d])).length = _
  simp only [List.length_append, length_delimit, List.length_singleton,
    BinaryNatEncoding.length_encodeNat]
  omega

private theorem length_encode_walk (w : Walk) (Y : ℕ) (hidx : ∀ st ∈ w.1, st.2.1.size ≤ Y)
    (hlens : ∀ l ∈ w.2.1, l.size ≤ Y) (hslack : w.2.2.size ≤ Y)
    (hlen : w.2.1.length = w.1.length) :
    (bitEncode w).length ≤ w.1.length * (12 * Y + 24) + Y + 2 := by
  obtain ⟨steps, lens, slack⟩ := w
  simp only at hidx hlens hslack hlen ⊢
  have h₁ := length_encode_list_le steps (2 * Y + 5) fun st hst => by
    rw [length_encode_step]
    have := hidx st hst
    omega
  have h₂ := list_nat_encode_length_le lens Y hlens
  rw [hlen] at h₂
  change (delimit (bitEncode steps) ++ (delimit (bitEncode lens) ++ encodeNat slack)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

-- On an encoding `x` of an instance, the instance has at most `|x|` edges and its bound has at most
-- `|x| + 1` bits.
private theorem raw_bounds {x : List Bool} {i : KChinesePostmanInstance}
    (hx : bitDecode x = some i) : i.2.1.length ≤ x.length ∧ i.2.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, E, s, k, K⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, hEp, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Sp, r₃, rfl, -, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨kp, Kp, rfl, -, hKp⟩ := decoded_pair_parts hr₃
  have hEl := decoded_list_length_le hEp
  have hKs := size_decodeNat_le Kp
  rw [decodeNat_of_decode hKp] at hKs
  simp only [List.length_append, length_delimit]
  omega

-- The certificate of `k` closed walks from `s` within the bound has at most `400 (|x| + 1)⁴`
-- bits on an encoding `x` of the instance.
private theorem length_certOf_le {x : List Bool} {i : KChinesePostmanInstance}
    (hx : bitDecode x = some i) {cycles : List (List Step)}
    (hcyc : ∀ w ∈ cycles, IsCycleFrom i w ∧ (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2) :
    (bitEncode (certOf i cycles)).length ≤ 400 * (x.length + 1) ^ 4 := by
  classical
  obtain ⟨hEl, hKs⟩ := raw_bounds hx
  set Y := x.length + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hEY : i.2.1.length + 1 ≤ Y := by omega
  -- Every entry of the list of cycles, and the empty walk past its end, is a closed walk from
  -- `s` within the bound.
  have hgood : ∀ a, IsCycleFrom i (cycles.getD a []) ∧
      ((cycles.getD a []).map (stepLength (mixed i))).sum ≤ i.2.2.2.2 := by
    intro a
    by_cases ha : a < cycles.length
    · rw [List.getD_eq_getElem _ _ ha]
      exact hcyc _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨⟨by simp, List.isChain_nil, by simp, by simp⟩, by simp⟩
  -- Each walk entry of the certificate has at most `75 Y³` bits.
  have hwalk : ∀ a, (bitEncode (walkOf i (shortOf i (cycles.getD a [])))).length ≤
      75 * Y ^ 3 := by
    intro a
    obtain ⟨hcy, hsum⟩ := hgood a
    obtain ⟨hsh, hsub, -, hshort⟩ := shortOf_spec hcy
    set w := shortOf i (cycles.getD a [])
    have hflag : ∀ st ∈ w, st.1 = false := fun st h => (hsh.1 st h).1
    have hwsum : (w.map fun st => (edgeAt i st.2.1).2.2).sum ≤ i.2.2.2.2 := by
      rw [List.map_congr_left fun st h => (stepLength_eq (hflag st h)).symm]
      exact ((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hsum
    have hm : w.length ≤ 2 * Y * Y := by
      have hv := card_verts_le i
      have h2 : (verts i).card * (i.2.1.length + 1) ≤ 2 * Y * Y :=
        Nat.mul_le_mul (by omega) hEY
      omega
    have hidx : ∀ st ∈ (walkOf i w).1, st.2.1.size ≤ Y := by
      intro st hst
      have := (hsh.1 st hst).2
      rw [← BinaryNatEncoding.length_encodeNat]
      exact (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans (by omega)
    have hlens : ∀ l ∈ (walkOf i w).2.1, l.size ≤ Y := by
      intro l hl
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hl
      exact (Nat.size_le_size ((List.le_sum_of_mem (List.mem_map_of_mem hst)).trans
        hwsum)).trans (by omega)
    have hslack : (walkOf i w).2.2.size ≤ Y :=
      (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega)
    have h := length_encode_walk (walkOf i w) Y hidx hlens hslack (by simp [walkOf])
    have hw1 : (walkOf i w).1.length = w.length := rfl
    rw [hw1] at h
    calc (bitEncode (walkOf i w)).length
        _ ≤ w.length * (12 * Y + 24) + Y + 2 := h
        _ ≤ 2 * Y * Y * (12 * Y + 24) + Y + 2 := by gcongr
        _ ≤ 75 * Y ^ 3 := by nlinarith
  have hW := length_encode_list_le ((((List.range i.2.1.length).map fun j =>
      if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
        Classical.choose h else 0).dedup).map fun a => walkOf i (shortOf i (cycles.getD a [])))
    (75 * Y ^ 3) (fun wk hwk => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hwk
      exact hwalk a)
  have hAlen : (((List.range i.2.1.length).map fun j =>
      if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
        Classical.choose h else 0).dedup).length ≤ Y := by
    have := (List.dedup_sublist ((List.range i.2.1.length).map fun j =>
      if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
        Classical.choose h else 0)).length_le
    simp only [List.length_map, List.length_range] at this
    omega
  have hJ := length_encode_list_le
    ((List.range i.2.1.length).map fun j => ((false, j) : Bool × ℕ)) (Y + 3) (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      change (delimit [false] ++ encodeNat j).length ≤ _
      simp only [List.length_append, length_delimit, List.length_singleton]
      have := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le j
      have := List.mem_range.mp hj
      omega)
  simp only [List.length_map, List.length_range] at hW hJ
  change (delimit (bitEncode (certOf i cycles).1) ++ bitEncode (certOf i cycles).2).length ≤ _
  simp only [certOf, List.length_append, length_delimit]
  have h₁ := Nat.mul_le_mul_right (2 * (75 * Y ^ 3) + 1) hAlen
  have h₂ : i.2.1.length * (2 * (Y + 3) + 1) ≤ Y * (2 * (Y + 3) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith [pow_pos (show 0 < Y by omega) 3, pow_pos (show 0 < Y by omega) 4]

/-- **k-CHINESE POSTMAN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kChinesePostman_mem_NP :
    kChinesePostmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KChinesePostmanInstance) x with
  | none =>
    simp [kChinesePostmanDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [kChinesePostmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, cycles, hlen, hcyc, hcov⟩
      refine ⟨bitEncode (certOf i cycles), ?_, ?_⟩
      · simpa using length_certOf_le hx hcyc
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hlen hcyc hcov
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.KChinesePostman
