/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# Single-originator MINIMUM BROADCAST TIME belongs to NP

A certificate lists each vertex, its first reception time and its sender, in vertex order.
The originator has time zero. Every other vertex has an adjacent sender with a strictly
smaller time; no sender serves two different vertices at the same time. These local checks
suffice even when the binary deadline allows exponentially many idle rounds. The verifier
also uses a GRAPH COLORING certificate with `n` colors to check the input edge list.

On a yes-instance every vertex except the originator occurs in the edge list. Thus the
number of records is linear in the input length, and each time needs at most as many bits
as the deadline. The verifier compares binary numbers and loops over frames, not rounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MinimumBroadcastTime (MinimumBroadcastTimeInstance MinimumBroadcastTimeFeasible Graph baseSet)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  gcInst gcCheck_eq decode_shift)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### First receptions -/

private structure Schedule (i : MinimumBroadcastTimeInstance) (t : Fin i.1 → ℕ)
    (p : Fin i.1 → Fin i.1) : Prop where
  deadline : ∀ v, t v ≤ i.2.2.2
  initial : ∀ v, t v = 0 ↔ v ∈ baseSet i
  sender : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v
  unique : ∀ v w, 0 < t v → t v = t w → p v = p w → v = w

private theorem schedule_of_feasible {i : MinimumBroadcastTimeInstance}
    (h : MinimumBroadcastTimeFeasible i) : ∃ t p, Schedule i t p := by
  classical
  obtain ⟨V, E, h₀, hK, step⟩ := h
  have reached (v : Fin i.1) : ∃ j, v ∈ V j := ⟨_, hK.symm ▸ Set.mem_univ v⟩
  let t (v : Fin i.1) := Nat.find (reached v)
  have deadline (v) : t v ≤ i.2.2.2 := Nat.find_min' (reached v) (by rw [hK]; trivial)
  have before (v) (hv : 0 < t v) : v ∉ V (t v - 1) :=
    Nat.find_min (reached v) (Nat.sub_lt hv one_pos)
  have arrives (v) : ∃ u, 0 < t v → s(u, v) ∈ E (t v) ∧ u ∈ V (t v - 1) := by
    by_cases hv : 0 < t v
    · obtain ⟨-, orient, -, update⟩ := step (t v) hv (deadline v)
      have hnow : v ∈ V (t v) := Nat.find_spec (reached v)
      rw [update] at hnow
      obtain ⟨u, hu⟩ := hnow.resolve_left (before v hv)
      refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
      obtain ⟨a, b, hab, ha, -⟩ := orient _ hu
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact (before v hv ha).elim
    · exact ⟨v, fun h' => (hv h').elim⟩
  choose p hp using arrives
  refine ⟨t, p, deadline, ?_, ?_, ?_⟩
  · intro v
    rw [← h₀]
    exact ⟨fun h => h ▸ (show v ∈ V (t v) from Nat.find_spec (reached v)),
      fun h => Nat.eq_zero_of_le_zero (Nat.find_min' (reached v) h)⟩
  · intro v hv
    obtain ⟨he, hu⟩ := hp v hv
    exact ⟨(step _ hv (deadline v)).1 he,
      lt_of_le_of_lt (Nat.find_min' (reached (p v)) hu) (Nat.sub_lt hv one_pos)⟩
  · intro v w hv ht heq
    have he := (hp w (ht ▸ hv)).1
    rw [← ht, ← heq] at he
    have eq : s(p v, v) = s(p v, w) := by
      by_contra hne
      exact (step _ hv (deadline v)).2.2.1 _ (hp v hv).1 _ he hne (p v)
        (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inl rfl))
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h.2
    · exact h.2.trans h.1

private theorem Schedule.feasible {i : MinimumBroadcastTimeInstance} {t p}
    (h : Schedule i t p) : MinimumBroadcastTimeFeasible i := by
  refine ⟨fun j => {v | t v ≤ j}, fun j => {e | ∃ v, t v = j ∧ e = s(p v, v)},
    Set.ext fun v => by simpa using h.initial v,
    Set.eq_univ_of_forall h.deadline, fun j hj _ => ?_⟩
  have earlier (v) (hv : t v = j) : t (p v) < j := by
    rw [← hv] at hj ⊢
    exact (h.sender v hj).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (h.sender v (hv.symm ▸ hj)).1
  · rintro _ ⟨v, hv, rfl⟩
    have := earlier v hv
    exact ⟨p v, v, rfl, show t (p v) ≤ j - 1 by omega, show ¬ t v ≤ j - 1 by omega⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne x hx hx'
    have hs := earlier v hv
    have hs' := earlier w hw
    apply hne
    suffices v = w by rw [this]
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hx' with he | he
    · exact h.unique v w (by omega) (hv.trans hw.symm) he
    · rw [he] at hs; omega
    · rw [he] at hv; omega
    · exact he
  · ext v
    change t v ≤ j ↔ t v ≤ j - 1 ∨ ∃ u w, t w = j ∧ s(u, v) = s(p w, w)
    constructor
    · intro hv
      by_cases he : t v = j
      · exact .inr ⟨p v, v, he, rfl⟩
      · exact .inl (by omega)
    · rintro (hv | ⟨u, w, hw, he⟩)
      · omega
      · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hw.le
        · exact (earlier w hw).le

/-! ### The decoded certificate -/

private abbrev Record := ℕ × ℕ × ℕ
private abbrev Cert := List (ℕ × ℕ) × List Record

private def incident (r : Record) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 = r.2.2) && decide (e.2 = r.1)) ||
    (decide (e.1 = r.1) && decide (e.2 = r.2.2))

private def precedes (r s : Record) : Bool :=
  decide (s.1 = r.2.2) && decide (s.2.1 < r.2.1)

private def compatible (r s : Record) : Bool :=
  !(decide (r.2.1 = s.2.1) && decide (r.2.2 = s.2.2)) || decide (r.1 = s.1)

private def valid (i : MinimumBroadcastTimeInstance) (R : List Record) (r : Record) : Bool :=
  let root := i.2.2.1.any fun a => decide (a = r.1)
  !(decide (i.2.2.2 < r.2.1)) && decide (r.2.2 < i.1) &&
    ((root && decide (r.2.1 = 0)) ||
      (!root && i.2.1.any (incident r) && R.any (precedes r) && R.all (compatible r)))

private def check (i : MinimumBroadcastTimeInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (0 < i.2.2.2) &&
    decide (i.2.2.1.length = 1) && (i.2.2.1.all fun a => decide (a < i.1)) &&
    decide (c.2.length = i.1) && ascending Prod.fst c.2 (i.1, 0, 0) && c.2.all (valid i c.2)

private theorem valid_iff {i : MinimumBroadcastTimeInstance} {R : List Record} {r : Record} :
    valid i R r = true ↔ r.2.1 ≤ i.2.2.2 ∧ r.2.2 < i.1 ∧
      ((r.1 ∈ i.2.2.1 ∧ r.2.1 = 0) ∨
       (r.1 ∉ i.2.2.1 ∧ ((r.2.2, r.1) ∈ i.2.1 ∨ (r.1, r.2.2) ∈ i.2.1) ∧
        (∃ s ∈ R, s.1 = r.2.2 ∧ s.2.1 < r.2.1) ∧
        ∀ s ∈ R, r.2.1 = s.2.1 → r.2.2 = s.2.2 → r.1 = s.1)) := by
  have edge : i.2.1.any (incident r) = true ↔
      (r.2.2, r.1) ∈ i.2.1 ∨ (r.1, r.2.2) ∈ i.2.1 := by
    simp only [List.any_eq_true, incident, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact .inl he
      · exact .inr he
    · rintro (h | h)
      · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    edge, ne_eq, decide_eq_true_eq, not_lt, List.any_eq_true, List.all_eq_true, precedes,
    compatible, exists_eq_right, and_assoc, ← imp_iff_not_or, and_imp]

private theorem check_sound {i : MinimumBroadcastTimeInstance} {c : Cert}
    (hc : check i c = true) : WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, valid_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨hgc, hK⟩, hB⟩, hb⟩, hlen⟩, ha⟩, hr⟩ := hc
  have nd : i.2.2.1.Nodup := by rw [List.length_eq_one_iff.mp hB |>.choose_spec]; simp
  refine ⟨⟨⟨(GraphColoring.Verification.sound hgc).1, nd, hb, hK⟩, hB⟩, ?_⟩
  obtain ⟨-, hsort, hlt⟩ := ascending_iff.mp ha
  have cover (v : Fin i.1) : ∃ r ∈ c.2, r.1 = v.val := by
    apply (List.mem_map (f := Prod.fst) (l := c.2)).mp
    refine mem_of_pairwise hsort ?_ (by simpa using hlen) v.isLt
    intro a ha
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp ha
    exact hlt r h
  choose recOf hmem hkey using cover
  let t (v) := (recOf v).2.1
  let p (v) : Fin i.1 := ⟨(recOf v).2.2, (hr _ (hmem v)).2.1⟩
  have info (v) := (hr _ (hmem v)).2.2
  have earlier (v) (hv : v ∉ baseSet i) :
      ((p v).val, v.val) ∈ i.2.1 ∨ (v.val, (p v).val) ∈ i.2.1 := by
    have hn : (recOf v).1 ∉ i.2.2.1 := hkey v ▸ hv
    rw [← hkey v]
    exact ((info v).resolve_left fun h => hn h.1).2.1
  have aux (v) (hv : v ∉ baseSet i) : t (p v) < t v := by
    have hn : (recOf v).1 ∉ i.2.2.1 := hkey v ▸ hv
    obtain ⟨s, hs, he, htime⟩ := ((info v).resolve_left fun h => hn h.1).2.2.1
    have eq := List.inj_on_of_nodup_map (hsort.imp ne_of_lt) hs (hmem (p v))
      (he.trans (hkey (p v)).symm)
    rw [eq] at htime
    exact htime
  have zero (v) : t v = 0 ↔ v ∈ baseSet i := by
    by_cases hv : v ∈ baseSet i
    · have hy : (recOf v).1 ∈ i.2.2.1 := hkey v ▸ hv
      exact ⟨fun _ => hv, fun _ => ((info v).resolve_right fun h => h.1 hy).2⟩
    · have := aux v hv
      exact iff_of_false (by omega) hv
  have h : Schedule i t p := by
    refine ⟨fun v => (hr _ (hmem v)).1, zero, ?_, ?_⟩
    · intro v hv
      have hn := mt (zero v).mpr hv.ne'
      have hlt := aux v hn
      refine ⟨?_, hlt⟩
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun he => hlt.ne (congrArg t he), earlier v hn⟩
    · intro v w hv he hp
      have hy := (info v).resolve_left fun h => hv.ne' h.2
      exact Fin.ext ((hkey v).symm.trans ((hy.2.2.2 _ (hmem w) he (congrArg Fin.val hp)).trans
        (hkey w)))
  exact h.feasible

private theorem vertex_bound {i : MinimumBroadcastTimeInstance} {t p}
    (s : Schedule i t p) (hb : i.2.2.1.length = 1) : i.1 ≤ 1 + 2 * i.2.1.length := by
  have sub : List.range i.1 ⊆ i.2.2.1 ++ (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro a ha
    let v : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    apply List.mem_append.mpr
    by_cases hz : t v = 0
    · exact .inl ((s.initial v).mp hz)
    have hadj := (s.sender v (Nat.pos_of_ne_zero hz)).1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    right
    apply List.mem_append.mpr
    rcases hadj.2 with he | he
    · exact .inr (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact .inl (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [hb, two_mul] using List.nodup_range.length_le_of_subset sub

private theorem deadline_size {x : List Bool} {i : MinimumBroadcastTimeInstance}
    (hx : bitDecode x = some i) : i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, es, B, k⟩ := i
  obtain ⟨_, _, rfl, -, h₁⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, -, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨_, z, rfl, -, h₃⟩ := decoded_pair_parts h₂
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le z
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, Option.some.inj h₃] at hb
  simp only [List.length_append]
  omega

private theorem check_complete {x : List Bool} {i : MinimumBroadcastTimeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MinimumBroadcastTimeFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨t, p, s⟩ := schedule_of_feasible hf
  obtain ⟨⟨hg, -, hb, hk⟩, hlen⟩ := hw
  have hn : 0 < i.1 := by
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
    exact Nat.zero_lt_of_lt (hb v (by simp [hv]))
  have col : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph, Graph] using
      (Graph i).colorable_of_fintype
  obtain ⟨cs, hcs, hcl, hcb⟩ := GraphColoring.Verification.complete hg col
  let row (v : Fin i.1) : Record := (v.val, t v, (p v).val)
  let R := List.ofFn row
  refine ⟨(cs, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, valid_iff]
    refine ⟨⟨⟨⟨⟨⟨hcs, hk⟩, hlen⟩, hb⟩, List.length_ofFn⟩, ascending_iff.mpr ?_⟩, ?_⟩
    · refine ⟨fun h => ?_, ?_, ?_⟩
      · have : R.length = i.1 := List.length_ofFn
        rw [h, List.length_nil] at this
        omega
      · rw [List.map_ofFn, List.pairwise_ofFn]
        exact fun _ _ h => h
      · intro r hr
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
        exact v.isLt
    · intro r hr
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      refine ⟨s.deadline v, (p v).isLt, ?_⟩
      by_cases hz : t v = 0
      · exact .inl ⟨(s.initial v).mp hz, hz⟩
      have hpos := Nat.pos_of_ne_zero hz
      obtain ⟨hadj, hlt⟩ := s.sender v hpos
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      refine .inr ⟨mt (s.initial v).mpr hz, hadj.2,
        ⟨row (p v), List.mem_ofFn.mpr ⟨_, rfl⟩, rfl, hlt⟩, ?_⟩
      intro r hr he hp
      obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hr
      exact congrArg Fin.val (s.unique v w hpos he (Fin.ext hp))
  · have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn' := vertex_bound s hlen
    have hk' := deadline_size hx
    have hc := GraphColoring.Verification.witness_length_le cs (2 * i.2.1.length) hcb
    rw [hcl] at hc
    have hr : (bitEncode R).length ≤ R.length * (2 * (8 * (x.length + 1) + 2) + 1) := by
      apply length_encode_list_le
      intro r h
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
      have ht := Nat.size_le_size (s.deadline v)
      have hs (u : Fin i.1) : u.val.size ≤ i.1 := Nat.size_le.mpr (u.isLt.trans Nat.lt_two_pow_self)
      change (delimit (bitEncode v.val) ++ bitEncode (t v, (p v).val)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      have := hs v
      have := hs (p v)
      dsimp only
      omega
    rw [show R.length = i.1 from List.length_ofFn] at hr
    change (delimit (bitEncode cs) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have h₁ : i.2.1.length * (6 * (2 * i.2.1.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by
      nlinarith
    have h₂ : i.1 * (2 * (8 * (x.length + 1) + 2) + 1) ≤ 42 * (x.length + 1) ^ 2 := by
      nlinarith [Nat.mul_le_mul_right (x.length + 1) (show i.1 ≤ 2 * (x.length + 1) by omega)]
    nlinarith

/-! ### Reading records on raw bitstrings -/

private abbrev Bits := List Bool

private def readPair (e : Bits) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))
private def readRow (r : Bits) : Record := (decodeNat (firstFrame r), readPair (afterFrame r))

private theorem readPair_eq {e : Bits} {a : ℕ × ℕ} (h : bitDecode e = some a) : readPair e = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_eq {r : Bits} {a : Record} (h : bitDecode r = some a) : readRow r = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (readPair_eq (decode_pair_fields h).2)

private def rootRaw (r b : Bits) := decide (decodeNat b = (readRow r).1)
private def edgeRaw (r e : Bits) := incident (readRow r) (readPair e)
private def earlierRaw (r s : Bits) := precedes (readRow r) (readRow s)
private def compatRaw (r s : Bits) := compatible (readRow r) (readRow s)
private def inRangeRaw (n b : Bits) := decide (decodeNat b < decodeNat n)
private def orderedRaw (_ r s : Bits) := decide ((readRow r).1 < (readRow s).1)

/-- The context is the framed instance followed by the records. -/
private def validRaw (ctx r : Bits) : Bool :=
  let x := firstFrame ctx
  let R := afterFrame ctx
  let root := anyF rootRaw r (firstFrame (afterFrame (afterFrame x)))
  !(decide (decodeNat (afterFrame (afterFrame (afterFrame x))) < (readRow r).2.1)) &&
    decide ((readRow r).2.2 < decodeNat (firstFrame x)) &&
    ((root && decide ((readRow r).2.1 = 0)) ||
      (!root && anyF edgeRaw r (firstFrame (afterFrame x)) && anyF earlierRaw r R &&
        allF compatRaw r R))

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let b := firstFrame (afterFrame (afterFrame x))
  let k := afterFrame (afterFrame (afterFrame x))
  let R := afterFrame w
  GraphColoring.Verification.gcCheck (gcInst n (firstFrame (afterFrame x))) (firstFrame w) &&
    decide (0 < decodeNat k) && frameCountEq (bitEncode (1 : ℕ)) b && allF inRangeRaw n b &&
    frameCountEq n R && all2 orderedRaw [] R (afterFrame R ++ delimit (delimit n ++ [false])) &&
    allF validRaw (delimit x ++ R) R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MinimumBroadcastTimeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

private theorem validRaw_eq {x z r : Bits} {i : MinimumBroadcastTimeInstance}
    {R : List Record} {a : Record} (hx : bitDecode x = some i) (hz : bitDecode z = some R)
    (hr : bitDecode r = some a) : validRaw (delimit x ++ z) r = valid i R a := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, hk⟩ := decode_pair_fields h₂
  have ha := readRow_eq hr
  have root : anyF rootRaw r (firstFrame (afterFrame (afterFrame x))) =
      i.2.2.1.any fun b => decide (b = a.1) := by
    refine anyF_decode hb fun y b hy => ?_
    simp only [rootRaw, ha, Option.some.inj hy]
  have edge : anyF edgeRaw r (firstFrame (afterFrame x)) = i.2.1.any (incident a) := by
    refine anyF_decode he fun y e hy => ?_
    rw [edgeRaw, ha, readPair_eq hy]
  have early : anyF earlierRaw r z = R.any (precedes a) := by
    refine anyF_decode hz fun y b hy => ?_
    rw [earlierRaw, ha, readRow_eq hy]
  have uniq : allF compatRaw r z = R.all (compatible a) := by
    refine allF_decode hz fun y b hy => ?_
    rw [compatRaw, ha, readRow_eq hy]
  simp only [validRaw, firstFrame_delimit, afterFrame_delimit, root, edge, early, uniq, ha,
    Option.some.inj hn, Option.some.inj hk, valid]

private theorem checkRaw_eq {x w : Bits} {i : MinimumBroadcastTimeInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, hk⟩ := decode_pair_fields h₂
  obtain ⟨hc, hr⟩ := decode_pair_fields hw
  have shift : bitDecode (α := Record) (delimit (firstFrame x) ++ [false]) =
      some (i.1, 0, 0) := by
    rw [← Option.some.inj hn, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit]
    rfl
  have order : all2 orderedRaw [] (afterFrame w)
      (afterFrame (afterFrame w) ++ delimit (delimit (firstFrame x) ++ [false])) =
      ascending Prod.fst c.2 (i.1, 0, 0) := by
    unfold ascending
    refine all2_decode hr (decode_shift hr shift) (Q := fun a b => decide (a.1 < b.1)) ?_
    intro y z a b hy hz
    rw [orderedRaw, readRow_eq hy, readRow_eq hz]
  have range : allF inRangeRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) =
      i.2.2.1.all fun b => decide (b < i.1) := by
    refine allF_decode hb fun y b hy => ?_
    simp only [inRangeRaw, Option.some.inj hy, Option.some.inj hn]
  have rows : allF validRaw (delimit x ++ afterFrame w) (afterFrame w) = c.2.all (valid i c.2) :=
    allF_decode hr fun _ _ => validRaw_eq hx hr
  have one : decodeNat (bitEncode (1 : ℕ)) = 1 := Option.some.inj (bitDecode_bitEncode (1 : ℕ))
  simp only [checkRaw, check, gcCheck_eq hn he hc, frameCountEq_decode hb, one, range,
    frameCountEq_decode hr, Option.some.inj hn, Option.some.inj hk, order, rows]

/-! ### Polynomial running time, including malformed inputs -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyValid : IsPolyTime fun s => validRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  -- The two fields of a loop input are a record and the entry being compared to it.
  have v := F.comp F
  have t := (F.comp A).comp F
  have p := (F.comp A).comp A
  have u := A.comp F
  have d := (A.comp A).comp F
  have q := (A.comp A).comp A
  have root : IsPolyTime fun s => rootRaw (firstFrame s) (afterFrame s) := polyNatEq A v
  have edge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq u p) (polyNatEq (A.comp A) v))
      (combine Bool.and (polyNatEq u v) (polyNatEq (A.comp A) p))
  have early : IsPolyTime fun s => earlierRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq u p) (polyNatLt d t)
  have uniq : IsPolyTime fun s => compatRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.and (polyNatEq t d) (polyNatEq p q))) (polyNatEq v u)
  -- In the outer loop the context contains the instance and the whole list of records.
  have x := F.comp F
  have R := F.comp A
  have bk := (x.comp A).comp A
  have init := polyAnyF root A (bk.comp F)
  have link := polyAnyF edge A ((x.comp A).comp F)
  have receive := combine Bool.and (combine Bool.and (combine Bool.and (polyNotB init) link)
    (polyAnyF early A R)) (polyAllF uniq A R)
  exact combine Bool.and
    (combine Bool.and (polyNotB (polyNatLt (bk.comp A) d)) (polyNatLt q (x.comp F)))
    (combine Bool.or (combine Bool.and init (polyNatEq d (polyConst []))) receive)

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have n := hx.comp F
  have es := (hx.comp A).comp F
  have bk := (hx.comp A).comp A
  have b := bk.comp F
  have R := hw.comp A
  have gc := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (n.comp StreamScan.polyDelimit) (es.comp StreamScan.polyDelimit)) n)
    (hw.comp F)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have pos := polyNatLt (polyConst []) (bk.comp A)
  have single := polyFrameCountEq (polyConst (bitEncode (1 : ℕ))) b
  have range := polyAllF (P := inRangeRaw) (polyNatLt A F) n b
  have ordered := polyAll2 (P := orderedRaw) (polyNatLt ((A.comp F).comp F) ((A.comp A).comp F))
    (polyConst []) R (StreamScan.polyAppend (R.comp A)
      ((polyPack n (polyConst [false])).comp StreamScan.polyDelimit))
  have rows := polyAllF polyValid (polyPack hx R) R
  have wf := combine Bool.and (combine Bool.and (combine Bool.and gc pos) single) range
  exact combine Bool.and
    (combine Bool.and (combine Bool.and wf (polyFrameCountEq n R)) ordered) rows

private theorem polyVerify : IsPolyTime verify := by
  have raw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have inst : PolyDecodable MinimumBroadcastTimeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have cert : PolyDecodable Cert := polyDecodable_prod edges
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-- **MINIMUM BROADCAST TIME belongs to NP with a single originator.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumBroadcastTimeSingleOriginator_mem_NP :
    minimumBroadcastTimeSingleOriginatorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumBroadcastTimeInstance) x with
  | none => simp [minimumBroadcastTimeSingleOriginatorDec, hx, verify]
  | some i =>
    simp only [minimumBroadcastTimeSingleOriginatorDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, by
        simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        simpa [verify, hw, hx, checkRaw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
