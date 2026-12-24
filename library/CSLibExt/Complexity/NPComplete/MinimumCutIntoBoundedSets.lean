/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to MINIMUM CUT INTO BOUNDED SETS

`satDec_polyManyOneRed_minimumCutIntoBoundedSets` uses the edge list from the CLIQUE
reduction. A star from the source charges one plus the degree for each omitted vertex.
Together with the unit graph edges this charges twice for every edge outside the induced
subgraph. Heavy leaves reserve space on the source side for exactly the requested capacity.

Background credits in the theorem statement are to Garey and Johnson (1979), ND17
(not read; unverified) and Garey, Johnson, and Stockmeyer (1976) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

section Helpers

open Finset Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open DensestKSubgraph (DensestKSubgraphFeasible)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Links := List (ℕ × ℕ × ℕ)
private abbrev Word := List Bool

private def hits (i : ℕ) (e : ℕ × ℕ) : Word :=
  (if i = e.1 then [false] else []) ++ (if i = e.2 then [false] else [])

private def star (a l s : ℕ) (w : ℕ → ℕ) : Links :=
  (List.range l).map fun i => (a + i, s, w i)

private def units (es : Edges) : Links := es.map fun e => (e.1, e.2, 1)

private def budget (n m : ℕ) := n + m + m + 1

private def target (n k q : ℕ) (es : Edges) : MinimumCutIntoBoundedSetsInstance :=
  let s := n + n
  let b := budget n es.length
  (s + 2, (s, s + 1, budget k q) ::
    (star n n s (fun _ => b + 1) ++
      (star 0 n s (fun i => (es.flatMap (hits i)).length + 1) ++ units es)),
    s, s + 1, n + k + 1, b)

private def cost (C : Finset ℕ) (ls : Links) :=
  ((ls.filter fun e => decide ((e.1 ∈ C ∧ e.2.1 ∉ C) ∨
    (e.1 ∉ C ∧ e.2.1 ∈ C))).map fun e => e.2.2).sum

private theorem cost_append (C : Finset ℕ) (a b : Links) :
    cost C (a ++ b) = cost C a + cost C b := by
  simp [cost]

private theorem cost_star {C : Finset ℕ} {s : ℕ} (hs : s ∈ C) (a l : ℕ) (w : ℕ → ℕ) :
    cost C (star a l s w) = ∑ i ∈ range l, if a + i ∈ C then 0 else w i := by
  induction l with
  | zero => simp [star, cost]
  | succ l ih =>
    rw [sum_range_succ, ← ih, star, List.range_succ, List.map_append, cost_append]
    by_cases h : a + l ∈ C <;> simp [cost, star, hs, h]

private def inside (C : Finset ℕ) (es : Edges) :=
  es.filter fun e => e.1 ∈ C && e.2 ∈ C

private theorem accounting (C : Finset ℕ) (n : ℕ) (es : Edges)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∑ i ∈ range n, if i ∈ C then 0 else (es.flatMap (hits i)).length + 1) +
      cost C (units es) + (range n ∩ C).card + 2 * (inside C es).length =
        n + 2 * es.length := by
  induction es with
  | nil =>
    have h : ∑ i ∈ range n, (if i ∈ C then 0 else 1 : ℕ) =
        (range n \ C).card := by
      rw [← filter_notMem_eq_sdiff]
      refine Eq.trans ?_ (sum_boole (R := ℕ) (fun i => i ∉ C) (range n))
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ C <;> simp [hi]
    simp [cost, units, inside, h]
  | cons e es ih =>
    obtain ⟨hu, hv⟩ := he e (by simp)
    specialize ih (fun f hf => he f (by simp [hf]))
    have extra (v : ℕ) (hv : v < n) :
        (∑ i ∈ range n, if i = v then (if v ∈ C then 0 else 1 : ℕ) else 0) =
          if v ∈ C then 0 else 1 := by simp [hv]
    have split (i : ℕ) :
        (if i ∈ C then 0 else ((e :: es).flatMap (hits i)).length + 1) =
          (if i ∈ C then 0 else (es.flatMap (hits i)).length + 1) +
          (if i = e.1 then (if e.1 ∈ C then 0 else 1) else 0) +
          (if i = e.2 then (if e.2 ∈ C then 0 else 1) else 0) := by
      simp only [List.flatMap_cons, List.length_append]
      unfold hits
      by_cases h : i = e.1 <;> by_cases g : i = e.2 <;>
        simp [h, g] <;> split_ifs <;> grind
    simp only [split, sum_add_distrib, extra _ hu, extra _ hv]
    by_cases h : e.1 ∈ C <;> by_cases g : e.2 ∈ C <;>
      simp [cost, units, inside, h, g] at ih ⊢ <;> omega

private theorem valid {n k : ℕ} (q : ℕ) {es : Edges} (he : es.Sublist (pairs n))
    (hk : k ≤ n) : WellFormed (target n k q es) := by
  have hb (e) (h : e ∈ es) := mem_pairs.mp (he.subset h)
  have hn := (pairs_nodup n).sublist he
  have low (u v : ℕ) (h : (u, v) ∈ es) : u < v ∧ v < n := hb _ h
  have nod (a : ℕ) :
      ((List.range n).map fun i => (a + i, n + n)).Nodup :=
    List.nodup_range.map (by intro x y h; exact Nat.add_left_cancel (Prod.mk.inj h).1)
  have hnd : ((target n k q es).2.1.map fun e => (e.1, e.2.1)).Nodup := by
    simp only [target, star, units, List.map_cons, List.map_append, List.map_map,
      Function.comp_def, Prod.mk.eta, List.nodup_cons, List.nodup_append,
      nod, List.mem_append, List.mem_map, List.mem_range]
    grind
  have bounds (e : ℕ × ℕ × ℕ) (h : e ∈ (target n k q es).2.1) :
      e.1 < e.2.1 ∧ e.2.1 < n + n + 2 ∧ 0 < e.2.2 := by
    simp only [target, star, units, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range, budget] at h
    grind
  refine ⟨hnd, ?_, by dsimp [target]; omega, by dsimp [target]; omega,
    by dsimp [target]; omega, by dsimp [target]; omega, by simp [target, budget]⟩
  intro e h
  obtain ⟨hlt, hr, hw⟩ := bounds e h
  refine ⟨hlt.trans hr, hr, hlt.ne, hw, fun hm => ?_⟩
  obtain ⟨f, hf, hpair⟩ := List.mem_map.mp hm
  have := (bounds f hf).1
  grind

private theorem feasible {n k q : ℕ} {es : Edges} (he : es.Sublist (pairs n)) (hk : k ≤ n) :
    MinimumCutIntoBoundedSetsFeasible (target n k q es) ↔
      DensestKSubgraphFeasible (n, es, k, q) := by
  have hb (e) (h : e ∈ es) : e.1 < n ∧ e.2 < n := by
    obtain ⟨a, b⟩ := mem_pairs.mp (he.subset h)
    exact ⟨a.trans b, b⟩
  let P := range (n + n + 1) \ range n
  have hp : P.card = n + 1 := by
    unfold P
    rw [card_sdiff_of_subset (range_mono (by omega : n ≤ n + n + 1)),
      card_range, card_range]
    omega
  have eqn (C : Finset ℕ) (hs : n + n ∈ C) (ht : n + n + 1 ∉ C) :
      cost C (target n k q es).2.1 + (range n ∩ C).card + 2 * (inside C es).length =
        budget n es.length + k + 2 * q +
          ∑ i ∈ range n, if n + i ∈ C then 0 else budget n es.length + 1 := by
    have ha := accounting C n es hb
    have head (w : ℕ) (ls : Links) :
        cost C ((n + n, n + n + 1, w) :: ls) = w + cost C ls := by
      simp [cost, hs, ht]
    simp only [target, head, cost_append, cost_star hs, zero_add, budget]
    omega
  have sub (C : Finset ℕ) (S : Finset ℕ) (h : range n ∩ C ⊆ S) :
      ∀ e ∈ inside C es, e.1 ∈ S ∧ e.2 ∈ S := by
    intro e he'
    obtain ⟨hm, hc⟩ := List.mem_filter.mp he'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨h (mem_inter.mpr ⟨mem_range.mpr (hb e hm).1, hc.1⟩),
      h (mem_inter.mpr ⟨mem_range.mpr (hb e hm).2, hc.2⟩)⟩
  simp only [MinimumCutIntoBoundedSetsFeasible, DensestKSubgraphFeasible, target]
  constructor
  · rintro ⟨C, _, hs, ht, hc, _, hw⟩
    change cost C (target n k q es).2.1 ≤ budget n es.length at hw
    have pins : P ⊆ C := by
      intro v hv
      simp [P] at hv
      by_cases h : v = n + n
      · exact h.symm ▸ hs
      by_contra hvc
      have hi : v - n ∈ range n := mem_range.mpr (by omega)
      have hl := single_le_sum (f := fun i => if n + i ∈ C then 0 else budget n es.length + 1)
        (fun _ _ => Nat.zero_le _) hi
      rw [Nat.add_sub_of_le (by omega : n ≤ v), ite_eq_right hvc] at hl
      have head (w : ℕ) (ls : Links) :
          cost C ((n + n, n + n + 1, w) :: ls) = w + cost C ls := by simp [cost, hs, ht]
      simp only [target, head, cost_append, cost_star hs] at hw
      omega
    have hle : (range n ∩ C).card ≤ k := by
      have h : (range n ∩ C) ∪ P ⊆ C := union_subset inter_subset_right pins
      have hd : Disjoint (range n ∩ C) P := by simp [disjoint_left, P]; grind
      have := card_le_card h
      rw [card_union_of_disjoint hd] at this
      omega
    obtain ⟨S, hS, hSn, hcard⟩ := exists_subsuperset_card_eq
      (show range n ∩ C ⊆ range n from inter_subset_left) hle (by simpa)
    have := eqn C hs ht
    exact ⟨S, fun _ h => mem_range.mp (hSn h), hcard, inside C es, List.filter_sublist,
      by omega, sub C S hS⟩
  · rintro ⟨S, hS, hc, fs, hf, hq, hend⟩
    let C := S ∪ P
    have hs : n + n ∈ C := mem_union_right _ (by simp [P])
    have ht : n + n + 1 ∉ C := by simp [C, P]; grind
    have hi : range n ∩ C = S := by ext; simp [C, P]; grind
    have hd : Disjoint S P := by simp [disjoint_left, P]; grind
    have hcard : C.card = n + k + 1 := by
      rw [show C = S ∪ P from rfl, card_union_of_disjoint hd, hc, hp]; omega
    have hsub : C ⊆ range (n + n + 2) := by intro v; simp [C, P]; grind
    refine ⟨C, hsub, hs, ht, hcard.le, ?_, ?_⟩
    · rw [card_sdiff_of_subset hsub, card_range, hcard]; omega
    have hlen : q ≤ (inside C es).length := by
      have h := hf.filter (fun e => e.1 ∈ C && e.2 ∈ C)
      rw [List.filter_eq_self.mpr (by
        intro e he'
        simp [C, (hend e he').1, (hend e he').2])] at h
      exact hq.trans h.length_le
    have hzero : (∑ i ∈ range n, if n + i ∈ C then 0 else budget n es.length + 1) = 0 := by
      apply sum_eq_zero
      intro i hi'
      have := mem_range.mp hi'
      exact ite_eq_left (mem_union_right _ (by simp [P]; omega))
    have h := eqn C hs ht
    rw [hi, hc, hzero] at h
    change cost C (target n k q es).2.1 ≤ budget n es.length
    omega

/-! ### Polynomial-time construction on strings -/

open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

private abbrev Fast (f : Word → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem fixed (n : ℕ) : Fast (fun _ => n) := polyConst _

private theorem plus {f g : Word → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem readNat {f : Word → Word} (hf : IsPolyTime f) :
    Fast fun x => decodeNat (f x) := by
  simpa only [decode_encodeNat, Nat.add_zero] using polyEncodeAdd hf (fixed 0)

private theorem sizeFast {f : Word → Word} (hf : IsPolyTime f) :
    Fast fun x => (f x).length := by
  have h (w : Word) : firstFrame (delimit w) = w := by
    simpa only [List.append_nil] using firstFrame_delimit w []
  simpa only [Function.comp_def, h] using
    (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem loop {r : Word → Word} {f : Word → ℕ → Word} (hr : IsPolyTime r)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (r x).length).flatMap (f x) := by
  have h : IsPolyTime fun x : Word => List.replicate x.length false := by
    have eq : (fun x : Word => List.replicate x.length false) =
        scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () := by
      funext x
      induction x <;> simp [scan, List.replicate_succ, *]
    rw [eq]
    exact polyScan _ _ _
  exact polyFlatMapRange (n := fun x => (r x).length) (f := f) (hr.comp h) hf

private def edgeAt (y : Word) (j : ℕ) : ℕ × ℕ :=
  let e := frameAt (encodeNat j) y
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def readEdges (y : Word) : Edges :=
  (List.range (frameMarks y).length).map (edgeAt y)

private theorem readEdges_eq (es : Edges) : readEdges (bitEncode es) = es := by
  have hm : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  rw [readEdges, hm]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range]
  have he : frameAt (encodeNat i) (bitEncode es) = bitEncode es[i] := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rw [edgeAt]
  simp only [he]
  generalize es[i] = e
  change (decodeNat (firstFrame (delimit (encodeNat e.1) ++ encodeNat e.2)),
    decodeNat (afterFrame (delimit (encodeNat e.1) ++ encodeNat e.2))) = e
  simp

private theorem marksFast {y : Word → Word} (hy : IsPolyTime y) :
    IsPolyTime fun x => frameMarks (y x) := hy.comp (polyScan marksStep (fun _ => []) false)

private theorem onEdges {y : Word → Word} (hy : IsPolyTime y)
    (f : Word → ℕ × ℕ → Word)
    (hf : ∀ u v : Word → ℕ, Fast u → Fast v →
      IsPolyTime fun s => f (afterFrame s) (u s, v s)) :
    IsPolyTime fun x => (readEdges (y x)).flatMap (f x) := by
  simp only [readEdges, List.flatMap_map]
  apply loop (marksFast hy)
  have he := polyFrameAt (sizeFast polyFirstFrame) (polyAfterFrame.comp hy)
  exact hf _ _ (readNat (he.comp polyFirstFrame)) (readNat (he.comp polyAfterFrame))

private theorem degreeFast {y : Word → Word} {i : Word → ℕ} (hy : IsPolyTime y) (hi : Fast i) :
    Fast fun x => ((readEdges (y x)).flatMap (hits (i x))).length := by
  apply sizeFast
  apply onEdges hy (fun x => hits (i x))
  intro u v hu hv
  have mark {a : Word → ℕ} (ha : Fast a) :
      IsPolyTime fun s => if i (afterFrame s) = a s then [false] else [] := by
    simpa only [Function.comp_def, decode_encodeNat, decide_eq_true_eq] using
      polyIte (polyNatEq (polyAfterFrame.comp hi) ha) (polyConst [false]) (polyConst [])
  exact polyAppend (mark hu) (mark hv)

private def entry (e : ℕ × ℕ × ℕ) := delimit (bitEncode e)

private theorem writeEntry {u v w : Word → ℕ} (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    IsPolyTime fun x => entry (u x, v x, w x) :=
  (polyPack hu (polyPack hv hw)).comp polyDelimit

private theorem links_eq (ls : Links) : bitEncode ls = ls.flatMap entry := by
  change ((ls.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem starFast {r : Word → Word} {a s : Word → ℕ} {w : Word → ℕ → ℕ}
    (hr : IsPolyTime r) (ha : Fast a) (hs : Fast s)
    (hw : Fast fun x => w (afterFrame x) (firstFrame x).length) :
    IsPolyTime fun x => (star (a x) (r x).length (s x) (w x)).flatMap entry := by
  simp only [star, List.flatMap_map]
  apply loop hr
  exact writeEntry (plus (f := fun x => a (afterFrame x)) (polyAfterFrame.comp ha)
    (sizeFast polyFirstFrame)) (v := fun x => s (afterFrame x)) (polyAfterFrame.comp hs) hw

private theorem buildFast {r y : Word → Word} {k q : Word → ℕ}
    (hr : IsPolyTime r) (hy : IsPolyTime y) (hk : Fast k) (hq : Fast q) :
    IsPolyTime fun x => bitEncode (target (r x).length (k x) (q x) (readEdges (y x))) := by
  have hn := sizeFast hr
  have hs := plus hn hn
  have ht := plus hs (fixed 1)
  have hm : Fast fun x => (readEdges (y x)).length := by
    simpa only [readEdges, List.length_map, List.length_range] using sizeFast (marksFast hy)
  have hb : Fast fun x => budget (r x).length (readEdges (y x)).length :=
    plus (plus (plus hn hm) hm) (fixed 1)
  have hbudget : Fast fun x => budget (k x) (q x) := plus (plus (plus hk hq) hq) (fixed 1)
  have hu : IsPolyTime fun x => (units (readEdges (y x))).flatMap entry := by
    simp only [units, List.flatMap_map]
    exact onEdges hy (fun _ e => entry (e.1, e.2, 1)) fun _ _ a b => writeEntry a b (fixed 1)
  have hl : IsPolyTime fun x => bitEncode (target (r x).length (k x) (q x)
      (readEdges (y x))).2.1 := by
    simp only [links_eq, target, List.flatMap_cons, List.flatMap_append]
    refine polyAppend (writeEntry hs ht hbudget) (polyAppend (starFast hr hn hs ?_)
      (polyAppend (starFast hr (fixed 0) hs ?_) hu))
    · exact polyAfterFrame.comp (plus hb (fixed 1))
    · exact plus (degreeFast (y := fun x => y (afterFrame x)) (polyAfterFrame.comp hy)
        (sizeFast polyFirstFrame)) (fixed 1)
  exact polyPack (plus hs (fixed 2)) (polyPack hl (polyPack hs
    (polyPack ht (polyPack (plus (plus hn hk) (fixed 1)) hb))))

-- The second unary field bounds both stars independently of the binary fields.
private def countStep (j : Fin 3) (b : Bool) : Fin 3 × Word :=
  (if b then j else if j = 0 then 1 else 2, if j = 1 && b then [false] else [])

private def tally := scan countStep (fun _ => []) 0

private theorem tally_eq (k n : ℕ) (bs : Word) :
    (tally (encodeKG k n bs)).length = n := by
  have done : scan countStep (fun _ => []) 2 bs = [] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> exact ih
  have mid : (scan countStep (fun _ => []) 1
      (List.replicate n true ++ false :: bs)).length = n := by
    induction n with
    | zero => exact congrArg List.length done
    | succ n ih => exact congrArg Nat.succ ih
  induction k with
  | zero => exact mid
  | succ k ih => exact ih

private def convert (x y : Word) : Word :=
  let r := tally x
  let es := firstFrame (afterFrame y)
  let z := afterFrame (afterFrame y)
  let k := firstFrame z
  if y.isEmpty then [] else
  if decide (decodeNat (encodeNat r.length) < decodeNat k) then [] else
    bitEncode (target r.length (decodeNat k) (decodeNat (afterFrame z)) (readEdges es))

private def reduce (x : Word) := convert x (cliqueToDensest x)

private theorem polyReduce : IsPolyTime reduce := by
  have hy := isPolyTime_cliqueToDensest
  have hr : IsPolyTime tally := polyScan _ _ _
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hz := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hk := hz.comp polyFirstFrame
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (sizeFast hr) hk) (polyConst [])
      (buildFast hr he (readNat hk) (readNat (hz.comp polyAfterFrame))))

private theorem convert_eq (k n q : ℕ) (bs : Word) (es : Edges) :
    convert (encodeKG k n bs) (bitEncode (n, es, k, q)) =
      if n < k then [] else bitEncode (target n k q es) := by
  have ne : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  change convert _ (delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat q))) = _
  simp only [convert, List.isEmpty_append, ne, Bool.false_and, Bool.false_eq_true, ite_false,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, tally_eq, readEdges_eq,
    decide_eq_true_eq]

private theorem correct (x : Word) : cliqueDec x = minimumCutIntoBoundedSetsDec (reduce x) := by
  have reject : minimumCutIntoBoundedSetsDec [] = false := rfl
  have empty (w : Word) : convert w [] = [] := rfl
  rw [cliqueDec_eq_densestKSubgraphDec, reduce, cliqueToDensest]
  cases hx : decodeKG x with
  | none => rfl
  | some data =>
    obtain ⟨k, n, bs⟩ := data
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bs.length = (pairs n).length
    · simp only [hb, ite_true, convert_eq]
      apply Bool.eq_iff_iff.mpr
      rw [DensestKSubgraph.densestKSubgraphDec, bitDecode_bitEncode]
      simp only [decide_eq_true_eq, wellFormed_edges, true_and]
      split
      · rename_i h
        rw [reject]
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨S, hs, hc, _⟩
        have hsub : S ⊆ range n := fun v hv => mem_range.mpr (hs v hv)
        have := card_le_card hsub
        rw [card_range, hc] at this
        exact h.not_ge this
      · rename_i h
        have he := edges_sublist n bs
        have hk := le_of_not_gt h
        rw [minimumCutIntoBoundedSetsDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, valid _ he hk, true_and, feasible he hk]
    · simp only [hb, ite_false, empty, reject]
      rfl

end Helpers

/-- **SAT reduces to MINIMUM CUT INTO BOUNDED SETS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND17]; Garey, Johnson, and
Stockmeyer (1976). -/
public theorem satDec_polyManyOneRed_minimumCutIntoBoundedSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutIntoBoundedSetsDec
    :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
