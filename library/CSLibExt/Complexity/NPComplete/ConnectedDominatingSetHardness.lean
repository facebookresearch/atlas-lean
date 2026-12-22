/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetDefs
public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From VERTEX COVER to CONNECTED DOMINATING SET

Join the original vertices to a hub with a private leaf. Replace each original edge by
an extra vertex joined to its two endpoints. Dominating the leaf costs at least one place
in the budget (either it or the hub must be chosen), and connectivity ensures that even
a chosen edge vertex has a chosen endpoint.

The input conversion reuses the CLIQUE parser and edge-list emitter. Two bounded loops
write the spokes and the incidences, respectively.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Computability (encodeNat)

private abbrev Word := List Bool

/-! ### Concatenating polynomial-time outputs indexed by a unary counter -/

private def trimStep (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trimRun (x y : Word) (t : ℕ) (ht : x.length ≤ t) :
    afterFrame (trimStep^[t] (delimit x ++ y)) = y.drop x.length := by
  induction x generalizing y t with
  | nil =>
    rw [Function.iterate_fixed (f := trimStep) (by simp [trimStep])]
    simp
  | cons a x ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [Function.iterate_succ_apply]
      simp only [trimStep, firstFrame_delimit, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons, afterFrame_delimit]
      rw [ih _ _ (by simpa using ht)]
      cases y <;> simp

private theorem polyDropLength {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (g s).drop (f s).length := by
  have hstep : IsPolyTime trimStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime bitEncode⟩
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := IsPolyTime.iterate hstep 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold trimStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with s
  simp only [Function.comp_apply]
  rw [trimRun]
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

-- A step spends one bit of padding for every bit it writes. This enforces the iteration
-- theorem's size bound even on malformed states, not just on reachable ones.
private def store (c r pad acc : Word) := delimit c ++ (delimit r ++ (delimit pad ++ acc))

private def collect (f : Word → ℕ → Word) (s : Word) : Word :=
  let c := firstFrame s
  let r := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  let b := f c r.tail.length
  if r.isEmpty then s else
    if decide (b.length ≤ pad.length) then store c r.tail (pad.drop b.length) (b ++ acc) else []

private theorem collectSize (f : Word → ℕ → Word) (s : Word) :
    (collect f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [collect, decide_eq_true_eq, List.length_tail]
  split_ifs
  · omega
  · simp only [store, List.length_append, length_delimit, List.length_drop, List.length_tail]
    omega
  · exact Nat.zero_le _

private theorem polyCollect {f : Word → ℕ → Word}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) : IsPolyTime (collect f) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hb : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (hr.comp polyTail)).comp hf
  exact polyIte (hr.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime bitEncode⟩
    (polyIte ((polyPair hp hb).comp polyLengthLe)
      (polyPack polyFirstFrame (polyPack (hr.comp polyTail)
        (polyPack (polyDropLength hb hp) (polyAppend hb ha)))) (polyConst []))

private theorem collectRun (f : Word → ℕ → Word) (c r pad acc : Word) (B t : ℕ)
    (hb : ∀ i < r.length, (f c i).length ≤ B) (hp : r.length * B ≤ pad.length)
    (ht : r.length ≤ t) :
    afterFrame (afterFrame (afterFrame ((collect f)^[t] (store c r pad acc)))) =
      (List.range r.length).flatMap (f c) ++ acc := by
  induction r generalizing t pad acc with
  | nil =>
    rw [Function.iterate_fixed (f := collect f) (by simp [collect, store])]
    simp [store]
  | cons a r ih =>
    rw [List.length_cons, Nat.succ_mul] at hp
    have hl := hb r.length (by simp)
    cases t with
    | zero => simp at ht
    | succ t =>
      have hs : collect f (store c (a :: r) pad acc) =
          store c r (pad.drop (f c r.length).length) (f c r.length ++ acc) := by
        simp [collect, store, show (f c r.length).length ≤ pad.length by omega]
      rw [Function.iterate_succ_apply, hs, ih _ _ _ (fun i hi => hb i (by simp; omega))
        (by rw [List.length_drop]; omega) (by simpa using ht)]
      simp [List.range_succ]

private theorem polyFlatMapRange {f : Word → ℕ → Word} {c r : Word → Word}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime fun s => (List.range (r s).length).flatMap (f (c s)) := by
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hf
  let pad := fun s => List.replicate ((Polynomial.X * p).eval (delimit (c s) ++ r s).length) false
  have hpad : IsPolyTime pad := (polyPack hc hr).comp (polySize _)
  have hinit : IsPolyTime fun s => store (c s) (r s) (pad s) [] :=
    polyPack hc (polyPack hr (polyPack hpad (polyConst [])))
  have hi := IsPolyTime.iterate (polyCollect hf) 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := collectSize f s
    omega)
  convert (((hinit.comp hi).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    using 2 with s
  simp only [Function.comp_apply]
  rw [collectRun _ _ _ _ _ (p.eval (delimit (c s) ++ r s).length)]
  · simp
  · intro i hi
    have h := hp (delimit (c s) ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
    exact h.trans (TM2Composition.eval_mono _ (by simp; omega))
  · simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by simp)
  · simp only [length_bitEncode_bits, store, List.length_append, length_delimit]
    omega

/-! ### The graph construction -/

private abbrev Edges := List (ℕ × ℕ)

private def incidence (n : ℕ) (es : Edges) (i : ℕ) : Edges :=
  let e := es.getD i (0, 0)
  [(e.1, n + 2 + i), (e.2, n + 2 + i)]

private def links (n : ℕ) (es : Edges) : Edges :=
  (n, n + 1) :: ((List.range n).map (·, n) ++ (List.range es.length).flatMap (incidence n es))

private def gadget (n k : ℕ) (es : Edges) : ConnectedDominatingSetInstance :=
  (n + 2 + es.length, links n es, k + 1)

private theorem memLinks {n u v : ℕ} {es : Edges} :
    (u, v) ∈ links n es ↔ (u = n ∧ v = n + 1) ∨ (u < n ∧ v = n) ∨
      ∃ i, ∃ h : i < es.length, (u = es[i].1 ∨ u = es[i].2) ∧ v = n + 2 + i := by
  simp only [links, List.mem_cons, List.mem_append, Prod.mk.injEq, List.mem_map,
    List.mem_flatMap, List.mem_range]
  refine or_congr Iff.rfl (or_congr (by simp [eq_comm]) (exists_congr fun i => ?_))
  by_cases hi : i < es.length
  · simp [hi, incidence, or_and_right]
  · simp [hi]

private theorem gadgetWF {n : ℕ} {es : Edges} (k : ℕ)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (gadget n k es) := by
  have bounds {u v : ℕ} (hm : (u, v) ∈ links n es) : u < v ∧ v < n + 2 + es.length := by
    rcases memLinks.mp hm with h | h | ⟨i, hi, h, rfl⟩
    · omega
    · omega
    · have := he es[i] (List.getElem_mem hi)
      omega
  refine ⟨?_, ?_⟩
  · change (links n es).Nodup
    rw [links, List.nodup_cons, List.nodup_append, List.nodup_flatMap]
    refine ⟨?_, List.nodup_range.map (by intro a b h; exact (Prod.mk.inj h).1), ⟨?_, ?_⟩, ?_⟩
    · simp [incidence]
      grind
    · intro i hi
      have hi' := List.mem_range.mp hi
      have hlt := (he es[i] (List.getElem_mem hi')).1
      simp [incidence, List.getElem?_eq_getElem hi', hlt.ne]
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i _ j _ hij
      apply List.disjoint_iff_ne.mpr
      simp [incidence, hij]
    · simp [incidence]
      grind
  · rintro ⟨u, v⟩ hm
    obtain ⟨hu, hv⟩ := bounds hm
    exact ⟨hu.trans hv, hv, hu.ne, fun h => hu.not_gt (bounds h).1⟩

private abbrev V (n : ℕ) (es : Edges) := Fin (n + 2 + es.length)

private def original (n : ℕ) (es : Edges) (u : Fin n) : V n es := ⟨u, by omega⟩

private theorem feasibleOfCover {n k : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (s : Finset (Fin n)) (hs : s.card = k) (hc : (toGraph n bits).IsVertexCover ↑s) :
    ConnectedDominatingSetFeasible (gadget n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let hub : V n es := ⟨n, by omega⟩
  let S := insert hub (s.image (original n es))
  let G := Graph (gadget n k es)
  have spoke (u : V n es) (hu : u.val < n) : G.Adj u hub :=
    ⟨fun h => hu.ne (congrArg Fin.val h), Or.inl (memLinks.mpr (.inr (.inl ⟨hu, rfl⟩)))⟩
  have hh : hub ∈ S := Finset.mem_insert_self _ _
  refine ⟨S, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hs.le))
  · intro v
    change v ∈ S ∨ ∃ u ∈ S, G.Adj u v
    change V n es at v
    by_cases hv : v.val < n
    · exact .inr ⟨hub, hh, (spoke v hv).symm⟩
    by_cases hv' : v.val = n
    · left
      rwa [show v = hub from Fin.ext hv']
    by_cases hl : v.val = n + 1
    · exact .inr ⟨hub, hh, fun h => by have : n = v.val := congrArg Fin.val h; omega,
        .inl (memLinks.mpr (.inl ⟨rfl, hl⟩))⟩
    let i := v.val - (n + 2)
    have hi : i < es.length := by unfold i; omega
    have he : es[i] ∈ edgesOfBits n bits := List.getElem_mem hi
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨es[i].1, h₁.trans h₂⟩ ⟨es[i].2, h₂⟩ :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), (mem_edges hb h₁ h₂).mp he⟩
    have hit (u : Fin n) (hu : u ∈ s) (heq : u.val = es[i].1 ∨ u.val = es[i].2) :
        ∃ w ∈ S, G.Adj w v := by
      refine ⟨original n es u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu), ?_,
        .inl (memLinks.mpr (.inr (.inr ⟨i, hi, heq, by unfold i; omega⟩)))⟩
      intro h
      have : u.val = v.val := congrArg Fin.val h
      omega
    exact .inr ((hc ha).elim (fun h => hit _ h (.inl rfl)) (fun h => hit _ h (.inr rfl)))
  · let H := G.induce (↑S : Set (V n es))
    let z : (↑S : Set (V n es)) := ⟨hub, hh⟩
    have reach (u : (↑S : Set (V n es))) : H.Reachable u z := by
      rcases Finset.mem_insert.mp u.property with h | h
      · exact (show u = z from Subtype.ext h) ▸ SimpleGraph.Reachable.refl _
      · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
        apply SimpleGraph.Adj.reachable
        change G.Adj u.val hub
        rw [← hw]
        exact spoke _ w.isLt
    exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨z⟩ }

private theorem coverOfFeasible {n k : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (h : ConnectedDominatingSetFeasible (gadget n k (edgesOfBits n bits))) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s := by
  let es := edgesOfBits n bits
  let G := Graph (gadget n k es)
  obtain ⟨S, hcard, hdom, hconn⟩ := h
  change Finset (V n es) at S
  change S.card ≤ k + 1 at hcard
  change ∀ v : V n es, v ∈ S ∨ ∃ u ∈ S, G.Adj u v at hdom
  change (G.induce (↑S : Set (V n es))).Connected at hconn
  have incoming {u v : V n es} (hv : n < v.val) (ha : G.Adj u v) :
      (u.val, v.val) ∈ links n es := by
    rcases ha.2 with hm | hm
    · exact hm
    rcases memLinks.mp hm with h | h | ⟨i, hi, he, _⟩
    · omega
    · omega
    · have := edge_increasing (n := n) (bits := bits) (List.getElem_mem hi)
      omega
  -- Dominating the leaf spends at least one place on a non-original vertex.
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ S, z.val = n ∨ z.val = n + 1 := by
    let leaf : V n es := ⟨n + 1, by omega⟩
    rcases hdom leaf with hl | ⟨u, hu, ha⟩
    · exact ⟨leaf, hl, .inr rfl⟩
    refine ⟨u, hu, .inl ?_⟩
    have hm : (u.val, n + 1) ∈ links n es := incoming (Nat.lt_succ_self n) ha
    rcases memLinks.mp hm with h | h | ⟨i, _, _, h⟩ <;> omega
  let s := Finset.univ.filter fun u : Fin n => original n es u ∈ S
  have small : s.card ≤ k := by
    have bound : s.card ≤ (S.erase z).card := by
      apply Finset.card_le_card_of_injOn (original n es)
      · intro u hu
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hu).2⟩
        intro h
        have : u.val = z.val := congrArg Fin.val h
        omega
      · intro u _ v _ huv
        exact Fin.ext (congrArg (fun x : V n es => x.val) huv)
    rw [Finset.card_erase_of_mem hz] at bound
    omega
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) small
    (by simpa using hk)
  refine ⟨t, ht, ?_⟩
  have hit (a b : Fin n) (hab : a.val < b.val) (hadj : (toGraph n bits).Adj a b) :
      a ∈ t ∨ b ∈ t := by
    have hem : (a.val, b.val) ∈ es := (mem_edges hb hab b.isLt).mpr hadj.2
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hem
    let v : V n es := ⟨n + 2 + i, by omega⟩
    -- Even when v belongs to S, it has a neighbour in S on a path to z.
    obtain ⟨u, hu, ha⟩ : ∃ u ∈ S, G.Adj u v := by
      rcases hdom v with hv | h
      · have hr := hconn (⟨v, hv⟩ : (↑S : Set (V n es))) ⟨z, hz⟩
        obtain ⟨w, hw⟩ := hr.nonempty_neighborSet_left (by
          intro heq
          have : n + 2 + i = z.val := congrArg (fun x => x.val.val) heq
          omega)
        exact ⟨w.val, w.property, SimpleGraph.Adj.symm (show G.Adj v w.val from hw)⟩
      · exact h
    have hm : (u.val, n + 2 + i) ∈ links n es := incoming (by change n < n + 2 + i; omega) ha
    have chosen (w : Fin n) (hw : u.val = w.val) : w ∈ t := by
      apply hst
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← show u = original n es w from Fin.ext hw]
    rcases memLinks.mp hm with h | h | ⟨j, hj, hu', heq⟩
    · omega
    · omega
    · have : j = i := by omega
      subst j
      rw [he] at hu'
      exact hu'.imp (chosen a) (chosen b)
  intro a b ha
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => ha.ne (Fin.ext h)) with h | h
  · exact hit a b h ha
  · exact (hit b a h ha.symm).symm

/-! ### Writing the canonical target instance -/

open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private theorem polyCount {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (f x).length := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ x, firstFrame (delimit x) = x from
    fun x => by simpa using firstFrame_delimit x []] using h

private theorem plusCount {f : Word → Word} (hf : IsPolyTime f) (a : ℕ) :
    IsPolyTime fun x => encodeNat ((f x).length + a) := by
  simpa using polyCount (polyAppend hf (polyConst (List.replicate a true)))

private def entry (u v : Word) := delimit (delimit u ++ v)

private theorem polyEntry {u v : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => entry (u s) (v s) := (polyPack hu hv).comp polyDelimit

private def writeIncidence (c : Word) (i : ℕ) : Word :=
  let e := frameAt (encodeNat i) (afterFrame c)
  let z := encodeNat ((firstFrame c).length + 2 + i)
  entry (firstFrame e) z ++ entry (afterFrame e) z

private theorem polyIncidence :
    IsPolyTime fun s => writeIncidence (firstFrame s) (afterFrame s).length := by
  have he := polyFrameAt (polyCount polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)
  have hz : IsPolyTime fun s =>
      encodeNat ((firstFrame (firstFrame s)).length + 2 + (afterFrame s).length) := by
    simpa only [Function.comp_def, List.length_append, List.length_cons, List.length_nil] using
      polyCount (polyAppend (polyAppend (polyFirstFrame.comp polyFirstFrame)
        (polyConst [true, true])) polyAfterFrame)
  exact polyAppend (polyEntry (he.comp polyFirstFrame) hz) (polyEntry (he.comp polyAfterFrame) hz)

private def writeLinks (ns es : Word) : Word :=
  entry (encodeNat ns.length) (encodeNat (ns.length + 1)) ++
    ((List.range ns.length).flatMap (fun i => entry (encodeNat i) (encodeNat ns.length)) ++
      (List.range (frameMarks es).length).flatMap (writeIncidence (delimit ns ++ es)))

private theorem polyLinks {ns es : Word → Word} (hn : IsPolyTime ns) (he : IsPolyTime es) :
    IsPolyTime fun s => writeLinks (ns s) (es s) := by
  have hm : IsPolyTime fun s => frameMarks (es s) := he.comp (polyScan marksStep _ false)
  have hsp := polyFlatMapRange (f := fun c i => entry (encodeNat i) (encodeNat c.length))
    (polyEntry (polyCount polyAfterFrame) (polyCount polyFirstFrame)) hn hn
  exact polyAppend (polyEntry (polyCount hn) (plusCount hn 1))
    (polyAppend hsp (polyFlatMapRange polyIncidence (polyPack hn he) hm))

private theorem countEdges (es : Edges) : (frameMarks (bitEncode es)).length = es.length := by
  change (frameMarks ((es.map bitEncode).map delimit).flatten).length = es.length
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem encodeEdges (l : Edges) :
    bitEncode l = l.flatMap (fun e => entry (encodeNat e.1) (encodeNat e.2)) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem writeIncidence_eq (ns : Word) (es : Edges) (i : ℕ) (hi : i < es.length) :
    writeIncidence (delimit ns ++ bitEncode es) i = bitEncode (incidence ns.length es i) := by
  have h : frameAt (encodeNat i) (bitEncode es) = bitEncode es[i] := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  simp only [writeIncidence, firstFrame_delimit, afterFrame_delimit, h, incidence,
    List.getD_eq_getElem _ _ hi]
  change entry (firstFrame (delimit (encodeNat es[i].1) ++ encodeNat es[i].2)) _ ++
    entry (afterFrame (delimit (encodeNat es[i].1) ++ encodeNat es[i].2)) _ = _
  rw [firstFrame_delimit, afterFrame_delimit]
  rw [encodeEdges]
  simp

private theorem writeLinks_eq (ns : Word) (es : Edges) :
    writeLinks ns (bitEncode es) = bitEncode (links ns.length es) := by
  have hi : (List.range es.length).flatMap (writeIncidence (delimit ns ++ bitEncode es)) =
      bitEncode ((List.range es.length).flatMap (incidence ns.length es)) := by
    rw [encodeEdges (List.flatMap _ _), List.flatMap_assoc]
    exact List.flatMap_congr fun i him => (writeIncidence_eq ns es i (List.mem_range.mp him)).trans
      (encodeEdges _)
  rw [writeLinks, countEdges, hi, encodeEdges, encodeEdges, links, List.flatMap_cons,
    List.flatMap_append, List.flatMap_map]

-- Turn just the first unary field into a self-delimiting frame, preserving its suffix.
private def unaryStep : Bool → Bool → Bool × Word
  | true, true => (true, [true, true])
  | true, false => (false, [false])
  | false, b => (false, [b])

private def unary := scan unaryStep (fun _ => []) true

private theorem unary_eq (n : ℕ) (xs : Word) :
    unary (List.replicate n true ++ false :: xs) = delimit (List.replicate n true) ++ xs := by
  have copy : scan unaryStep (fun _ => []) false xs = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [scan, unaryStep, ih]
  induction n with
  | zero => simp [unary, scan, unaryStep, copy, delimit]
  | succ n ih => simpa [unary, List.replicate_succ, scan, unaryStep, delimit] using ih

private def assemble (ns ks es : Word) : Word :=
  delimit (encodeNat (ns.length + 2 + (frameMarks es).length)) ++
    (delimit (writeLinks ns es) ++ encodeNat (ks.length + 1))

private theorem polyAssemble {ns ks es : Word → Word}
    (hn : IsPolyTime ns) (hk : IsPolyTime ks) (he : IsPolyTime es) :
    IsPolyTime fun x => assemble (ns x) (ks x) (es x) := by
  have hm : IsPolyTime fun s => frameMarks (es s) := he.comp (polyScan marksStep _ false)
  have hz := polyCount (polyAppend (polyAppend hn (polyConst [true, true])) hm)
  simp only [List.length_append, List.length_cons, List.length_nil] at hz
  exact polyPack hz (polyPack (polyLinks hn he) (plusCount hk 1))

private def reduceVC (x : Word) : Word :=
  let y := cliqueToDensest x
  let ks := firstFrame (unary x)
  let ns := firstFrame (unary (afterFrame (unary x)))
  if y.isEmpty then [] else if decide (ks.length ≤ ns.length) then
    assemble ns ks (firstFrame (afterFrame y)) else []

private theorem polyReduceVC : IsPolyTime reduceVC := by
  have hu : IsPolyTime unary := polyScan _ _ _
  have hk := hu.comp polyFirstFrame
  have hn := ((hu.comp polyAfterFrame).comp hu).comp polyFirstFrame
  have he := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair hn hk).comp polyLengthLe) (polyAssemble hn hk he) (polyConst []))

private theorem reduceVC_eq (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    reduceVC (encodeKG k n bits) =
      if k ≤ n then bitEncode (gadget n k (edgesOfBits n bits)) else [] := by
  let es := edgesOfBits n bits
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  simp only [reduceVC, hne, Bool.false_eq_true, ↓reduceIte]
  rw [hy]
  simp only [firstFrame_delimit, afterFrame_delimit, encodeKG, unary_eq, List.length_replicate,
    decide_eq_true_eq, assemble, countEdges, writeLinks_eq]
  rfl

private theorem reduceVC_correct (x : Word) :
    vertexCoverDec x = connectedDominatingSetDec (reduceVC x) := by
  have bad (h : cliqueToDensest x = []) : connectedDominatingSetDec (reduceVC x) = false := by
    have h' : reduceVC x = [] := by simp [reduceVC, h]
    rw [h']
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [bad (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · rw [and_iff_right hb, reduceVC_eq k n bits hb]
      by_cases hk : k ≤ n
      · rw [ite_eq_left hk, connectedDominatingSetDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨s, hs, hc⟩ => ⟨gadgetWF k (fun _ h => edge_increasing h),
          feasibleOfCover hb s hs hc⟩, fun h => coverOfFeasible hb hk h.2⟩
      · rw [ite_eq_right hk]
        refine iff_of_false ?_ (by exact Bool.false_ne_true)
        rintro ⟨s, hs, _⟩
        exact hk (by simpa [hs] using Finset.card_le_univ s)
    · rw [bad (by simp [cliqueToDensest, hb])]
      simp [hb]

/-- **VERTEX COVER reduces to CONNECTED DOMINATING SET.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), CONNECTED DOMINATING SET. -/
public theorem vertexCoverDec_polyManyOneRed_connectedDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec connectedDominatingSetDec :=
  ⟨reduceVC, polyReduceVC, reduceVC_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
