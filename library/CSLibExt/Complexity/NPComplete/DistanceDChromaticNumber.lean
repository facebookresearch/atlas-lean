/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Paths
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith

/-!
# DISTANCE-d CHROMATIC NUMBER belongs to NP

Use the sparse GRAPH COLORING certificate: two colors per listed edge. For each two
occurrences of distinct vertices with equal colors, search for a walk between them by
scanning the edge list in both directions at each of `d` levels. These nested scans are
polynomial-time for each fixed `d`. They never enumerate the possibly exponentially many
isolated vertices. Bypassing repetitions turns a short walk into a short path.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber

/-- Well-formedness of an instance `(n, E, K)`: the edge list describes a simple graph on
`Fin n` (`GraphColoring.WellFormed`) and `0 < K ≤ n`. -/
def WellFormed (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- There is a partition of the vertices into `K` blocks (`c v` is the block of `v`) such that
no two distinct vertices of a block are joined by a path of length `d` or less. -/
def DistanceDChromaticNumberFeasible (d : ℕ) (i : GraphColoring.GraphColoringInstance) :
    Prop :=
  ∃ c : Fin i.1 → Fin i.2.2, ∀ u v : Fin i.1, u ≠ v → c u = c v →
    ∀ p : (GraphColoring.Graph i).Walk u v, p.IsPath → d < p.length

open Classical in
/-- DISTANCE-`d` CHROMATIC NUMBER as a decision problem over bitstrings. -/
noncomputable def distanceDChromaticNumberDec (d : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ DistanceDChromaticNumberFeasible d i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring (Graph GraphColoringInstance)
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Pairs := List (ℕ × ℕ)

/-! ### Bounded walks -/

private def reaches (es : Pairs) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v)
  | d + 1, u, v => decide (u = v) || es.any fun e =>
      (decide (u = e.1) && reaches es d e.2 v) || (decide (u = e.2) && reaches es d e.1 v)

private theorem reaches_iff {n k : ℕ} {es : Pairs} (hw : GraphColoring.WellFormed (n, es, k))
    (d : ℕ) (u v : Fin n) : reaches es d u v = true ↔
      ∃ p : (Graph (n, es, k)).Walk u v, p.length ≤ d := by
  induction d generalizing u with
  | zero =>
    simp only [reaches, decide_eq_true_eq, ← Fin.ext_iff, Nat.le_zero,
      SimpleGraph.Walk.exists_length_eq_zero_iff]
  | succ d ih =>
    simp only [reaches, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (he | ⟨⟨a, b⟩, hab, h⟩)
      · obtain rfl := Fin.ext he
        exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨ha, hb, hne, -⟩ := hw.2 _ hab
      have adj : (Graph (n, es, k)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
        ⟨fun e => hne (congrArg Fin.val e), Or.inl hab⟩
      rcases h with ⟨hu, hr⟩ | ⟨hu, hr⟩
      · obtain ⟨p, hp⟩ := (ih ⟨b, hb⟩).mp hr
        rw [show u = ⟨a, ha⟩ from Fin.ext hu]
        exact ⟨.cons adj p, Nat.succ_le_succ hp⟩
      · obtain ⟨p, hp⟩ := (ih ⟨a, ha⟩).mp hr
        rw [show u = ⟨b, hb⟩ from Fin.ext hu]
        exact ⟨.cons adj.symm p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ w _ h p =>
        have hr := (ih w).mpr ⟨p, Nat.le_of_succ_le_succ hp⟩
        change u ≠ w ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es) at h
        rcases h.2 with he | he
        · exact Or.inr ⟨_, he, Or.inl ⟨rfl, hr⟩⟩
        · exact Or.inr ⟨_, he, Or.inr ⟨rfl, hr⟩⟩

-- The scan carries the original edge list and both endpoints in its context.
private def walkTest : ℕ → Bits → Bits → Bits → Bool
  | 0, _, u, v => decide (decodeNat u = decodeNat v)
  | d + 1, E, u, v => decide (decodeNat u = decodeNat v) || anyF (fun c e =>
      let s := firstFrame (afterFrame c)
      let t := afterFrame (afterFrame c)
      (decide (decodeNat s = decodeNat (firstFrame e)) &&
        walkTest d (firstFrame c) (afterFrame e) t) ||
      (decide (decodeNat s = decodeNat (afterFrame e)) &&
        walkTest d (firstFrame c) (firstFrame e) t)) (delimit E ++ (delimit u ++ v)) E

private theorem walkTest_eq {E : Bits} {es : Pairs} (hE : bitDecode E = some es)
    (d : ℕ) (u v : Bits) : walkTest d E u v = reaches es d (decodeNat u) (decodeNat v) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [walkTest, reaches]
    congr 1
    apply anyF_decode hE
    intro e p he
    obtain ⟨hl, hr⟩ := decode_pair_fields he
    have ha : decodeNat (firstFrame e) = p.1 := Option.some.inj hl
    have hb : decodeNat (afterFrame e) = p.2 := Option.some.inj hr
    simp only [firstFrame_delimit, afterFrame_delimit, ih, ha, hb]

private theorem polyWalkTest (d : ℕ) {E u v : Bits → Bits} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => walkTest d (E s) (u s) (v s) := by
  induction d generalizing E u v with
  | zero => exact polyNatEq hu hv
  | succ d ih =>
    simp only [walkTest]
    refine combine Bool.or (polyNatEq hu hv) (polyAnyF ?_ (polyPack hE (polyPack hu hv)) hE)
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    have hG := hF.comp hF
    have hs := (hF.comp hA).comp hF
    have ht := (hF.comp hA).comp hA
    exact combine Bool.or
      (combine Bool.and (polyNatEq hs (hA.comp hF)) (ih hG (hA.comp hA) ht))
      (combine Bool.and (polyNatEq hs (hA.comp hA)) (ih hG (hA.comp hF) ht))

/-! ### Every pair of colored endpoints -/

private def endpoints (es cs : Pairs) : Pairs :=
  (recs es cs).flatMap fun r => [(r.1, r.2.2.1), (r.2.1, r.2.2.2)]

-- Apply `P` to the context, the vertex and its color, at both ends of each edge.
private def allEnds (P : Bits → Bits → Bits → Bool) (c E W : Bits) : Bool :=
  all2 (fun s e a => P s (firstFrame e) (firstFrame a) && P s (afterFrame e) (afterFrame a)) c E W

private theorem allEnds_eq {P : Bits → Bits → Bits → Bool} {Q : ℕ → ℕ → Bool}
    {c E W : Bits} {es cs : Pairs} (hE : bitDecode E = some es) (hW : bitDecode W = some cs)
    (hl : es.length = cs.length) (h : ∀ u a, P c u a = Q (decodeNat u) (decodeNat a)) :
    allEnds P c E W = (endpoints es cs).all fun p => Q p.1 p.2 := by
  unfold allEnds
  rw [all2_decode (Q := fun e a => Q e.1 a.1 && Q e.2 a.2) hE hW, decide_eq_true hl, Bool.true_and]
  · clear hE hW
    induction es generalizing cs with
    | nil => simp [endpoints, recs]
    | cons e es ih =>
      cases cs with
      | nil => simp at hl
      | cons a cs =>
        have hi := ih (cs := cs) (by simpa using hl)
        simp only [endpoints, recs] at hi ⊢
        simp [hi, Bool.and_assoc]
  · intro e a i j he ha
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
    have eu : decodeNat (firstFrame e) = i.1 := Option.some.inj he₁
    have ev : decodeNat (afterFrame e) = i.2 := Option.some.inj he₂
    have ea : decodeNat (firstFrame a) = j.1 := Option.some.inj ha₁
    have eb : decodeNat (afterFrame a) = j.2 := Option.some.inj ha₂
    simp only [h, eu, ev, ea, eb]

private theorem polyAllEnds {P : Bits → Bits → Bits → Bool} {c E W : Bits → Bits}
    (hc : IsPolyTime c) (hE : IsPolyTime E) (hW : IsPolyTime W)
    (h : ∀ {s u a : Bits → Bits}, IsPolyTime s → IsPolyTime u → IsPolyTime a →
      IsPolyTime fun x => P (s x) (u x) (a x)) :
    IsPolyTime fun x => allEnds P (c x) (E x) (W x) := by
  unfold allEnds
  refine polyAll2 ?_ hc hE hW
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA.comp hF
  have ha := hA.comp hA
  exact combine Bool.and (h hF (he.comp hF) (ha.comp hF)) (h hF (he.comp hA) (ha.comp hA))

private def separated (es : Pairs) (d u a v b : ℕ) : Bool :=
  decide (u = v) || !decide (a = b) || !reaches es d u v

private def compareEnds (d : ℕ) (c v b : Bits) : Bool :=
  let u := firstFrame (afterFrame c)
  let a := afterFrame (afterFrame c)
  decide (decodeNat u = decodeNat v) || !decide (decodeNat a = decodeNat b) ||
    !walkTest d (firstFrame c) u v

private def checkEnds (d : ℕ) (E W : Bits) : Bool :=
  allEnds (fun c u a => allEnds (compareEnds d) (delimit (firstFrame c) ++ (delimit u ++ a))
    (firstFrame c) (afterFrame c)) (delimit E ++ W) E W

private theorem checkEnds_iff (d : ℕ) {E W : Bits} {es cs : Pairs}
    (hE : bitDecode E = some es) (hW : bitDecode W = some cs) (hl : es.length = cs.length) :
    checkEnds d E W = true ↔ ∀ p ∈ endpoints es cs, ∀ q ∈ endpoints es cs,
      p.1 ≠ q.1 → p.2 = q.2 → reaches es d p.1 q.1 ≠ true := by
  unfold checkEnds
  rw [allEnds_eq (Q := fun u a => (endpoints es cs).all fun q => separated es d u a q.1 q.2)
    hE hW hl]
  · simp only [List.all_eq_true, separated, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not]
    grind
  · intro u a
    simp only [firstFrame_delimit, afterFrame_delimit]
    apply allEnds_eq hE hW hl
    intro v b
    simp only [compareEnds, firstFrame_delimit, afterFrame_delimit, walkTest_eq hE, separated]

private theorem polyCheckEnds (d : ℕ) {E W : Bits → Bits} (hE : IsPolyTime E) (hW : IsPolyTime W) :
    IsPolyTime fun x => checkEnds d (E x) (W x) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  unfold checkEnds
  refine polyAllEnds (polyPack hE hW) hE hW ?_
  intro c u a hc hu ha
  refine polyAllEnds (polyPack (hc.comp hF) (polyPack hu ha)) (hc.comp hF) (hc.comp hA) ?_
  intro s v b hs hv hb
  have hl := (hs.comp hA).comp hF
  have hr := (hs.comp hA).comp hA
  exact combine Bool.or (combine Bool.or (polyNatEq hl hv) (polyNotB (polyNatEq hr hb)))
    (polyNotB (polyWalkTest d (hs.comp hF) hl hv))

-- `gcCheck` already rejects decoding failures, malformed graphs and inconsistent colors.
private def extra (d : ℕ) (x w : Bits) : Bool :=
  let K := afterFrame (afterFrame x)
  !K.isEmpty && !decide (decodeNat (firstFrame x) < decodeNat K) &&
    checkEnds d (firstFrame (afterFrame x)) w

private def verify (d : ℕ) (q : Bits × Bits) : Bool := gcCheck q.1 q.2 && extra d q.1 q.2

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  refine StreamScan.polyCombinePair isPolyTime_gcCheck ?_
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hr := hx.comp polyAfterFrame
  have hk := hr.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (polyNotB (hk.comp polyIsEmpty))
    (polyNotB (polyNatLt (hx.comp polyFirstFrame) hk)))
    (polyCheckEnds d (hr.comp polyFirstFrame) hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, extra]

/-! ### Correctness of the certificate -/

private def valid (d n k : ℕ) (es cs : Pairs) : Prop :=
  ok n k es cs = true ∧ 0 < k ∧ k ≤ n ∧ ∀ p ∈ endpoints es cs, ∀ q ∈ endpoints es cs,
    p.1 ≠ q.1 → p.2 = q.2 → reaches es d p.1 q.1 ≠ true

private theorem verify_iff {x w : Bits} {n k : ℕ} {es cs : Pairs}
    (hx : bitDecode x = some (n, es, k)) (hw : bitDecode w = some cs) (d : ℕ) :
    verify d (x, w) = true ↔ valid d n k es cs := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  simp only [verify, gcCheck, hx, hw, Bool.and_eq_true, valid]
  refine and_congr_right fun ho => ?_
  have hl : es.length = cs.length := by
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at ho
    exact ho.1.1.1
  simp only [extra, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ne_eq, ← decodeNat_eq_zero_iff, en, ek, decide_eq_false_iff_not, not_lt, Nat.pos_iff_ne_zero,
    checkEnds_iff d he hw hl, and_assoc]

private theorem valid_sound {d n k : ℕ} {es cs : Pairs} (h : valid d n k es cs) :
    WellFormed (n, es, k) ∧ DistanceDChromaticNumberFeasible d (n, es, k) := by
  obtain ⟨ho, hk, hkn, hc⟩ := h
  have hw := (sound ho).1
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho
  obtain ⟨⟨⟨hl, -⟩, hs⟩, hp⟩ := ho
  let c (u : Fin n) : Fin k := ⟨colorOf (recs es cs) u, colorOf_lt hs hk _⟩
  have occurs {u v : Fin n} (h : (Graph (n, es, k)).Adj u v) :
      (u.val, (c u).val) ∈ endpoints es cs := by
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at h
    apply List.mem_flatMap.mpr
    rcases h.2 with he | he
    · obtain ⟨r, hr, hu, -⟩ := mem_es hl he
      refine ⟨r, hr, List.mem_cons.mpr (Or.inl ?_)⟩
      change r.1 = u.val at hu
      change (u.val, colorOf (recs es cs) u.val) = _
      rw [← hu, (colorOf_rec hs hp hr).1]
    · obtain ⟨r, hr, -, hu⟩ := mem_es hl he
      refine ⟨r, hr, List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr ?_))⟩
      change r.2.1 = u.val at hu
      change (u.val, colorOf (recs es cs) u.val) = _
      rw [← hu, (colorOf_rec hs hp hr).2]
  refine ⟨⟨hw, hk, hkn⟩, c, fun u v huv he p _ => ?_⟩
  have hne := p.not_nil_of_ne huv
  exact lt_of_not_ge fun hlen => hc _ (occurs (p.adj_snd hne)) _
    (occurs (p.adj_penultimate hne).symm) (fun e => huv (Fin.ext e)) (congrArg Fin.val he)
    ((reaches_iff hw d u v).mpr ⟨p, hlen⟩)

-- Keep the original binary color labels. Each needs at most as many bits as `k`.
private theorem valid_complete {d n k : ℕ} {es : Pairs} (hd : 2 ≤ d)
    (hw : WellFormed (n, es, k)) (hf : DistanceDChromaticNumberFeasible d (n, es, k)) :
    ∃ cs : Pairs, valid d n k es cs ∧ cs.length = es.length ∧ ∀ p ∈ cs, p.1 < k ∧ p.2 < k := by
  obtain ⟨hg, hk, hkn⟩ := hw
  obtain ⟨c, hc⟩ := hf
  let f (u : ℕ) := if h : u < n then (c ⟨u, h⟩).val else 0
  let g (e : ℕ × ℕ) := (f e.1, f e.2)
  have hfk (u : ℕ) : f u < k := by
    unfold f
    split
    · exact Fin.isLt _
    · exact hk
  have far (u v : ℕ) (hu : u < n) (hv : v < n) (hne : u ≠ v) (he : f u = f v)
      (p : (Graph (n, es, k)).Walk ⟨u, hu⟩ ⟨v, hv⟩) : d < p.length := by
    have heq : c ⟨u, hu⟩ = c ⟨v, hv⟩ := Fin.ext (by simpa [f, hu, hv] using he)
    exact (hc _ _ (fun e => hne (congrArg Fin.val e)) heq p.bypass p.bypass_isPath).trans_le
      p.length_bypass_le_length
  have ends (p : ℕ × ℕ) (hp : p ∈ endpoints es (es.map g)) : p.1 < n ∧ p.2 = f p.1 := by
    rw [endpoints, recs_map] at hp
    obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(hg.2 e he).1, rfl⟩
    · exact ⟨(hg.2 e he).2.1, rfl⟩
  refine ⟨es.map g, ⟨?_, hk, hkn, ?_⟩, List.length_map g, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, List.length_map, true_and, Bool.or_eq_true,
      bne_iff_ne, List.all_eq_true, recs_map, allPairs_iff, List.pairwise_map]
    refine ⟨⟨Or.inr hk.ne', ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, hne, -⟩ := hg.2 e he
      refine (single_iff ..).mpr ⟨hu, hv, hfk _, hfk _, hne, fun heq => ?_⟩
      have ha : (Graph (n, es, k)).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ :=
        ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      exact (not_lt_of_ge (show 1 ≤ d by omega)) (far _ _ hu hv hne heq (.cons ha .nil))
    · refine hg.1.imp_of_mem fun {e t} he ht hne => ?_
      rw [pairOk_iff]
      dsimp only [g]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, congrArg f, congrArg f,
        congrArg f, congrArg f⟩
      apply (hg.2 _ ht).2.2.2
      rwa [show (t.2, t.1) = e from Prod.ext h.1.symm h.2.symm]
  · intro p hp q hq hne he hr
    obtain ⟨hu, ha⟩ := ends p hp
    obtain ⟨hv, hb⟩ := ends q hq
    obtain ⟨w, hw⟩ := (reaches_iff hg d ⟨p.1, hu⟩ ⟨q.1, hv⟩).mp hr
    exact (far _ _ hu hv hne (ha.symm.trans (he.trans hb)) w).not_ge hw
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hfk _, hfk _⟩

/-! ### Size bound and membership -/

private theorem certificate_size {x : Bits} {n k : ℕ} {es cs : Pairs}
    (hx : bitDecode x = some (n, es, k)) (hl : cs.length = es.length)
    (hb : ∀ p ∈ cs, p.1 < k ∧ p.2 < k) : (bitEncode cs).length ≤ witnessBound.eval x.length := by
  have hm : cs.length ≤ x.length := hl.trans_le (decoded_middle_list_length_le hx)
  have hk : k.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨q, t, rfl, -, ht⟩ := decoded_pair_parts hr
    have ek : decodeNat t = k := Option.some.inj ht
    rw [← ek, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le t
    simp only [List.length_append]
    omega
  have bound (ps : Pairs) (h : ∀ p ∈ ps, p.1 < k ∧ p.2 < k) :
      (bitEncode ps).length ≤ ps.length * (6 * k.size + 3) := by
    rw [encoded_pairs_length]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨h₁, h₂⟩ := h p (by simp)
      have := Nat.size_le_size h₁.le
      have := Nat.size_le_size h₂.le
      have hi := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul ps.length]
      omega
  rw [eval_witnessBound]
  exact (bound cs hb).trans ((Nat.mul_le_mul hm (show 6 * k.size + 3 ≤ 6 * (x.length + 1) + 3 by
    omega)).trans (by nlinarith))

/-- **DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem distanceDChromaticNumber_mem_NP (d : ℕ) (_hd : 2 ≤ d) :
    distanceDChromaticNumberDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨witnessBound, verify d, polyVerify d, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [distanceDChromaticNumberDec, hx, verify, gcCheck]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [distanceDChromaticNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hc, hl, hb⟩ := valid_complete _hd hw hf
      exact ⟨bitEncode cs, certificate_size hx hl hb,
        (verify_iff hx (bitDecode_bitEncode cs) d).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Pairs) w with
      | none => simp [verify, gcCheck, hx, hw] at hv
      | some cs => exact valid_sound ((verify_iff hx hw d).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber
