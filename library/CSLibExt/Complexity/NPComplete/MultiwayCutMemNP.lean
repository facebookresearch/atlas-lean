/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultiwayCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith

/-!
# MULTIWAY CUT belongs to NP

The certificate lists deleted edges and pairs `(v, t)` marking vertices on the side of terminal
`t`. For each terminal its side must contain it and no other terminal, and every edge outside the
deletion list must preserve membership in every side. Thus each side is closed under reachability
in the remaining graph. Taking the first matching terminal (with a fallback for uncovered
vertices) gives a labelling. Conversely a labelling needs marks only on terminals and endpoints:
we never enumerate the potentially exponentially many isolated vertices in the verifier.

The bit-string checks use `FrameLoop`. In particular, distinctness is checked by comparing each
entry with the remaining frames by decoded value, not by equality of possibly noncanonical codes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)

/-- Deleted edges and vertex-terminal incidences. -/
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Separation by a family of cuts sharing a single deletion budget. -/
private def Separates (i : MultiwayCutInstance) (c : Certificate) : Prop :=
  c.1.length ≤ i.2.2.2 ∧
    (∀ v ∈ i.2.2.1, ∀ t ∈ i.2.2.1, (v, t) ∈ c.2 ↔ v = t) ∧
    ∀ e ∈ i.2.1, e ∈ c.1 ∨ ∀ t ∈ i.2.2.1, (e.1, t) ∈ c.2 ↔ (e.2, t) ∈ c.2

private theorem feasible_of_separates {i : MultiwayCutInstance} {c : Certificate}
    (hw : WellFormed i) (hc : Separates i c) : MultiwayCutFeasible i := by
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨F, R⟩ := c
  obtain ⟨hE, he, hT, ht⟩ := hw
  obtain ⟨hb, hterm, hside⟩ := hc
  dsimp only at hE he hT ht hb hterm hside
  let side (v t : ℕ) := decide (t ∈ T ∧ (v, t) ∈ R)
  let label (v : ℕ) := min (T.findIdx (side v)) (max T.length 1 - 1)
  let a := List.ofFn fun v : Fin n => label v.val
  have ha (v : ℕ) (hv : v < n) : a.getD v 0 = label v := by
    rw [List.getD_eq_getElem _ _ (by simpa [a] using hv)]
    exact List.getElem_ofFn _
  refine ⟨a, List.length_ofFn, ?_, ?_, ?_⟩
  · intro v hv
    rw [ha v hv]
    dsimp only [label]
    omega
  · intro j hj
    change j < T.length at hj
    change a.getD (T.getD j 0) 0 = j
    have hm := List.getElem_mem hj
    have hs : side T[j] = fun t => t == T[j] := by
      funext t
      unfold side
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      refine ⟨fun h => ((hterm _ hm t h.1).mp h.2).symm, ?_⟩
      rintro rfl
      exact ⟨hm, (hterm _ hm _ hm).mpr rfl⟩
    rw [List.getD_eq_getElem _ _ hj, ha _ (ht _ hm)]
    unfold label
    rw [hs]
    change min (T.idxOf T[j]) _ = j
    rw [hT.idxOf_getElem j hj]
    omega
  · rintro ⟨cut, hsub, hlen, hcross⟩
    have hsubF : cut ⊆ F := by
      intro e hmem
      have hin := hsub.subset hmem
      refine (hside e hin).resolve_right fun h => hcross e hmem ?_
      rw [ha _ (he _ hin).1, ha _ (he _ hin).2.1]
      have hs : side e.1 = side e.2 := by
        funext t
        by_cases h' : t ∈ T
        · simp [side, h', h t h']
        · simp [side, h']
      simp only [label, hs]
    have := ((hsub.nodup hE).subperm hsubF).length_le
    change cut.length = K + 1 at hlen
    omega

private theorem short_separation {i : MultiwayCutInstance} (hw : WellFormed i)
    (hf : MultiwayCutFeasible i) :
    ∃ c : Certificate, Separates i c ∧ c.1.length ≤ i.2.1.length ∧
      c.2.length ≤ 2 * i.2.1.length + i.2.2.1.length ∧
      ∀ p ∈ c.1 ++ c.2, p.1 ≤ i.1 ∧ p.2 ≤ i.1 := by
  obtain ⟨n, E, T, K⟩ := i
  obtain ⟨_, he, _, ht⟩ := hw
  obtain ⟨a, _, _, ha, hb⟩ := hf
  dsimp only at he ht ha hb ⊢
  let F := E.filter fun e => decide (a.getD e.1 0 ≠ a.getD e.2 0)
  have hF : F.length ≤ K := by
    by_contra! h
    refine hb ⟨F.take (K + 1), (List.take_sublist _ _).trans List.filter_sublist,
      by rw [List.length_take, min_eq_left h], fun e hem => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hem)).2
  let V := T ++ E.map Prod.fst ++ E.map Prod.snd
  let mark (v : ℕ) := T.getD (a.getD v 0) 0
  let R := V.map fun v => (v, mark v)
  have hR {v t : ℕ} (hv : v ∈ V) : (v, t) ∈ R ↔ mark v = t := by
    simp [R, hv]
  refine ⟨(F, R), ⟨hF, ?_, ?_⟩, List.length_filter_le _ _, ?_, ?_⟩
  · intro v hv t _
    rw [hR (by simp [V, hv])]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have := ha j hj
    rw [List.getD_eq_getElem _ _ hj] at this
    unfold mark
    rw [this, List.getD_eq_getElem _ _ hj]
  · intro e hem
    by_cases h : a.getD e.1 0 = a.getD e.2 0
    · right
      intro t _
      have hu : e.1 ∈ V := List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hem))
      have hv : e.2 ∈ V := List.mem_append_right _ (List.mem_map_of_mem hem)
      simp only [hR hu, hR hv, mark, h]
    · exact .inl (List.mem_filter.mpr ⟨hem, decide_eq_true h⟩)
  · simp only [R, V, List.length_map, List.length_append]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have h := he p (List.mem_filter.mp hp).1
      exact ⟨h.1.le, h.2.1.le⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    constructor
    · simp only [V, List.mem_append, List.mem_map] at hv
      rcases hv with (h | ⟨e, h, rfl⟩) | ⟨e, h, rfl⟩
      · exact (ht _ h).le
      · exact (he _ h).1.le
      · exact (he _ h).2.1.le
    · change T.getD (a.getD v 0) 0 ≤ n
      by_cases h : a.getD v 0 < T.length
      · rw [List.getD_eq_getElem _ _ h]
        exact (ht _ (List.getElem_mem h)).le
      · rw [List.getD_eq_default _ _ (not_lt.mp h)]
        exact Nat.zero_le _

/-! ### Distinctness on decoded frames -/

/-- Accumulate a success bit while checking the first element against the remaining list. -/
private def peel (eq : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  (s.headD false && !anyF eq (firstFrame s.tail) (afterFrame s.tail)) :: afterFrame s.tail

/-- Check distinctness by peeling at least as many times as there are frames. -/
private def distinct (eq : List Bool → List Bool → Bool) (x : List Bool) : Bool :=
  ((peel eq)^[(bitEncode (true :: x)).length + 1] (true :: x)).headD false

private theorem polyDistinct {eq : List Bool → List Bool → Bool}
    (he : IsPolyTime fun s => eq (firstFrame s) (afterFrame s)) : IsPolyTime (distinct eq) := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ht := polyTail.comp polyAfterFrame
  have hp : IsPolyTime (peel eq) := polyAppend ((combine Bool.and (polyHead hid)
    (polyNotB (polyAnyF he (polyTail.comp polyFirstFrame) ht))).comp isPolyTime_singleton) ht
  have hi := IsPolyTime.iterate hp 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, peel, List.length_cons]
    have := length_afterFrame_le s.tail
    rw [List.length_tail] at this
    omega)
  exact polyHead ((polyAppend (polyConst [true]) hid).comp hi)

private theorem distinct_iff {α : Type} [BitstringEncoding α] [DecidableEq α]
    {eq : List Bool → List Bool → Bool}
    (he : ∀ p q a b, bitDecode p = some (a : α) → bitDecode q = some (b : α) →
      eq p q = decide (a = b)) {r : List Bool} {xs : List α} (hx : bitDecode r = some xs) :
    distinct eq r = true ↔ xs.Nodup := by
  have loop (ys : List α) (s : List Bool) (hs : bitDecode s = some ys) (k : ℕ)
      (hk : ys.length ≤ k) (b : Bool) :
      ((peel eq)^[k] (b :: s)).headD false = true ↔ b = true ∧ ys.Nodup := by
    induction ys generalizing s k b with
    | nil =>
      obtain ⟨ps, rfl, hp⟩ := list_frames hs
      cases hp
      have hfix : peel eq [b] = [b] := by cases b <;> rfl
      change ((peel eq)^[k] [b]).headD false = true ↔ _
      simp [Function.iterate_fixed hfix]
    | cons a ys ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨ps, rfl, hp⟩ := list_frames hs
        cases hp with
        | @cons p _ ps _ hpa _ =>
          simp only [List.map_cons, List.flatten_cons, decode_list_delimit, hpa,
            Option.bind_some, Option.map_eq_some_iff, List.cons.injEq] at hs
          have ht : bitDecode (ps.map delimit).flatten = some ys := by simpa using hs
          rw [Function.iterate_succ_apply, peel]
          simp only [List.tail_cons, List.headD_cons, List.map_cons, List.flatten_cons,
            firstFrame_delimit, afterFrame_delimit]
          rw [ih _ ht k (Nat.le_of_succ_le_succ hk),
            anyF_decode ht (fun q y hy => he p q a y hpa hy)]
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
            List.nodup_cons, and_assoc]
          exact and_congr Iff.rfl (and_congr
            ⟨fun h hm => h a hm rfl, fun h _ hy heq => h (heq ▸ hy)⟩ Iff.rfl)
  simpa [distinct] using loop xs r hx ((bitEncode (true :: r)).length + 1) (by
    rw [length_bitEncode_bits, List.length_cons]
    have := decoded_list_length_le hx
    omega) true

/-! ### The verifier on bit strings -/

/-- Read both coordinates after the pair decoder has checked the framing. -/
private def coords (p : List Bool) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem coords_of_decode {p : List Bool} {a : ℕ × ℕ} (hp : bitDecode p = some a) :
    coords p = a := by
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

/-- Compare the coordinates numerically. -/
private def same (p q : List Bool) := decide (coords p = coords q)

private theorem polySame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  convert combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
    using 2 with s
  simp [same, coords]

private theorem mem_iff {r : List Bool} {R : List (ℕ × ℕ)} (hr : bitDecode r = some R)
    (p : List Bool) : anyF same p r = true ↔ coords p ∈ R := by
  rw [anyF_decode (Q := fun a => decide (coords p = a)) hr (fun q a hq => by
    rw [same, coords_of_decode hq])]
  simp [List.any_eq_true]

private theorem all_iff {α : Type} [BitstringEncoding α] {r : List Bool} {xs : List α}
    (h : bitDecode r = some xs) {test : List Bool → List Bool → Bool} {c : List Bool}
    {P : α → Prop} (ht : ∀ p a, bitDecode p = some a → (test c p = true ↔ P a)) :
    allF test c r = true ↔ ∀ a ∈ xs, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) h (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ht p a hp])]
  simp [List.all_eq_true]

/-- Validate an edge against the vertex count and the whole edge list. -/
private def validEdge (c e : List Bool) : Bool :=
  decide ((coords e).1 < decodeNat (firstFrame c)) &&
    decide ((coords e).2 < decodeNat (firstFrame c)) &&
    !decide ((coords e).1 = (coords e).2) &&
    !anyF same (delimit (afterFrame e) ++ firstFrame e) (afterFrame c)

/-- On a terminal `v`, membership in side `t` means equality to `t`. -/
private def singletonSide (c t : List Bool) : Bool :=
  anyF same (delimit (firstFrame c) ++ t) (afterFrame c) ==
    decide (decodeNat (firstFrame c) = decodeNat t)

/-- The endpoints of an undeleted edge agree on side `t`. -/
private def equalSide (c t : List Bool) : Bool :=
  anyF same (delimit (firstFrame (firstFrame c)) ++ t) (afterFrame c) ==
    anyF same (delimit (afterFrame (firstFrame c)) ++ t) (afterFrame c)

/-- Either the edge is listed as deleted, or all sides agree. The context is `(T, F, R)`. -/
private def separatedEdge (c e : List Bool) : Bool :=
  anyF same e (firstFrame (afterFrame c)) ||
    allF equalSide (delimit e ++ afterFrame (afterFrame c)) (firstFrame c)

/-- Check well-formedness, the budget, and the two conditions on sides. -/
private def checkFields (n E T k w : List Bool) : Bool :=
  (distinct same E && allF validEdge (delimit n ++ E) E &&
    distinct (fun a b => decide (decodeNat a = decodeNat b)) T &&
    allF (fun N t => decide (decodeNat t < decodeNat N)) n T) &&
  (!frameLt k (firstFrame w) &&
    allF (fun c v => allF singletonSide (delimit v ++ afterFrame c) (firstFrame c))
      (delimit T ++ afterFrame w) T &&
    allF separatedEdge (delimit T ++ w) E)

/-- Read the four fields only after both the input and certificate decode. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultiwayCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1))
      (firstFrame (afterFrame (afterFrame q.1))) (afterFrame (afterFrame (afterFrame q.1))) q.2

private theorem validEdge_iff {r e : List Bool} {E : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hE : bitDecode r = some E) (he : bitDecode e = some a) (n : List Bool) :
    validEdge (delimit n ++ r) e = true ↔
      a.1 < decodeNat n ∧ a.2 < decodeNat n ∧ a.1 ≠ a.2 ∧ (a.2, a.1) ∉ E := by
  rw [← coords_of_decode he]
  simp only [validEdge, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]
  rw [← Bool.not_eq_true, mem_iff hE]
  simp only [coords, firstFrame_delimit, afterFrame_delimit]

private theorem separatedEdge_iff {w t e : List Bool} {c : Certificate} {T : List ℕ}
    {a : ℕ × ℕ} (hw : bitDecode w = some c) (ht : bitDecode t = some T)
    (he : bitDecode e = some a) : separatedEdge (delimit t ++ w) e = true ↔
      a ∈ c.1 ∨ ∀ v ∈ T, (a.1, v) ∈ c.2 ↔ (a.2, v) ∈ c.2 := by
  obtain ⟨hF, hR⟩ := decode_pair_fields hw
  rw [separatedEdge, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, mem_iff hF,
    ← coords_of_decode he]
  refine or_congr Iff.rfl (all_iff ht ?_)
  intro p v hp
  rw [equalSide, beq_iff_eq, Bool.eq_iff_iff, firstFrame_delimit, afterFrame_delimit,
    mem_iff hR, mem_iff hR]
  simp only [coords, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp]

private theorem verify_iff {x w : List Bool} {i : MultiwayCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ WellFormed i ∧ Separates i c := by
  obtain ⟨n, E, T, k⟩ := i
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨ht, hk⟩ := decode_pair_fields hx₂
  obtain ⟨hF, hR⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, Bool.and_eq_true,
    frameLt_decode hF, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Option.some.inj hk,
    WellFormed, Separates, and_assoc]
  refine and_congr (distinct_iff ?_ hE) (and_congr (all_iff hE ?_)
    (and_congr (distinct_iff ?_ ht) (and_congr (all_iff ht ?_)
      (and_congr_right fun _ => and_congr (all_iff ht ?_) (all_iff hE ?_)))))
  · intro p q a b hp hq
    rw [same, coords_of_decode hp, coords_of_decode hq]
  · intro p a hp
    rw [validEdge_iff hE hp, Option.some.inj hn]
  · intro p q a b hp hq
    rw [Option.some.inj hp, Option.some.inj hq]
  · intro p a hp
    rw [decide_eq_true_eq, Option.some.inj hp, Option.some.inj hn]
  · intro p v hp
    rw [afterFrame_delimit, firstFrame_delimit]
    apply all_iff ht
    intro q t hq
    rw [singletonSide, beq_iff_eq, Bool.eq_iff_iff, firstFrame_delimit, afterFrame_delimit,
      mem_iff hR, decide_eq_true_eq]
    simp only [coords, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp,
      Option.some.inj hq]
  · exact fun _ _ he => separatedEdge_iff hw ht he

/-! ### Polynomial running time and certificate length -/

private theorem polyCheckFields {N E T K W : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (ht : IsPolyTime T) (hk : IsPolyTime K)
    (hw : IsPolyTime W) : IsPolyTime fun s => checkFields (N s) (E s) (T s) (K s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hvalid : IsPolyTime fun s => validEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (a.comp f) (f.comp f)) (polyNatLt (a.comp a) (f.comp f)))
      (polyNotB (polyNatEq (a.comp f) (a.comp a))))
      (polyNotB (polyAnyF polySame (polyPack (a.comp a) (a.comp f)) (f.comp a)))
  have hsingle : IsPolyTime fun s => singletonSide (firstFrame s) (afterFrame s) :=
    combine (· == ·) (polyAnyF polySame (polyPack (f.comp f) a) (f.comp a))
      (polyNatEq (f.comp f) a)
  have hequal : IsPolyTime fun s => equalSide (firstFrame s) (afterFrame s) :=
    combine (· == ·) (polyAnyF polySame (polyPack ((f.comp f).comp f) a) (f.comp a))
      (polyAnyF polySame (polyPack ((f.comp f).comp a) a) (f.comp a))
  have hsep : IsPolyTime fun s => separatedEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF polySame a ((f.comp a).comp f))
      (polyAllF hequal (polyPack a ((f.comp a).comp a)) (f.comp f))
  have hnat := polyDistinct (eq := fun p q => decide (decodeNat p = decodeNat q))
    (polyNatEq f a)
  have hterm : IsPolyTime fun s => allF singletonSide
      (delimit (afterFrame s) ++ afterFrame (firstFrame s)) (firstFrame (firstFrame s)) :=
    polyAllF hsingle (polyPack a (f.comp a)) (f.comp f)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (he.comp (polyDistinct polySame))
      (polyAllF hvalid (polyPack hn he) he)) (ht.comp hnat))
      (polyAllF (P := fun N t => decide (decodeNat t < decodeNat N)) (polyNatLt a f) hn ht))
    (combine Bool.and (combine Bool.and (polyNotB (polyFrameLt hk (hw.comp f)))
      (polyAllF (P := fun c v => allF singletonSide (delimit v ++ afterFrame c) (firstFrame c))
        hterm (polyPack ht (hw.comp a)) ht)) (polyAllF hsep (polyPack ht hw) he))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable MultiwayCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hp (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      polyDecodable_nat))
  have hc : PolyDecodable Certificate := polyDecodable_prod hp hp
  have hr := hx.comp polyAfterFrame
  have hs := hr.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheckFields (hx.comp polyFirstFrame) (hr.comp polyFirstFrame)
      (hs.comp polyFirstFrame) (hs.comp polyAfterFrame) hw)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem length_bound {x : List Bool} {i : MultiwayCutInstance} (hx : bitDecode x = some i)
    {c : Certificate} (hf : c.1.length ≤ i.2.1.length)
    (hr : c.2.length ≤ 2 * i.2.1.length + i.2.2.1.length)
    (hv : ∀ p ∈ c.1 ++ c.2, p.1 ≤ i.1 ∧ p.2 ≤ i.1) :
    (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, T, k⟩ := i
  obtain ⟨F, R⟩ := c
  dsimp only at hf hr hv
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have ht : T.length ≤ x.length ∧ n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, h₁⟩ := decoded_pair_parts hx
    have hs : n.size ≤ p.length + 1 := (Option.some.inj hp) ▸ size_decodeNat_le p
    have := decoded_middle_list_length_le h₁
    rw [List.length_append, length_delimit]
    omega
  have hpair (p : ℕ × ℕ) (hm : p ∈ F ++ R) : (bitEncode p).length ≤ 3 * x.length + 1 := by
    obtain ⟨hu, hw⟩ := hv _ hm
    have := Nat.size_le_size hu
    have := Nat.size_le_size hw
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have bound (L : List (ℕ × ℕ)) (hL : L ⊆ F ++ R) :
      (bitEncode L).length ≤ L.length * (6 * x.length + 3) := by
    refine (length_encode_list_le L _ fun p hp => hpair p (hL hp)).trans ?_
    exact Nat.mul_le_mul_left _ (by omega)
  have h₁ := (bound F (fun _ h => List.mem_append_left _ h)).trans
    (Nat.mul_le_mul_right _ (hf.trans hE))
  have h₂ := (bound R (fun _ h => List.mem_append_right _ h)).trans
    (Nat.mul_le_mul_right _ (show R.length ≤ 3 * x.length by omega))
  change (delimit (bitEncode F) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **MULTIWAY CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiwayCut_mem_NP :
    multiwayCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiwayCutInstance) x with
  | none => simp [multiwayCutDec, hx, verify]
  | some i =>
    simp only [multiwayCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hF, hR, hv⟩ := short_separation hw hf
      exact ⟨bitEncode c, by simpa using length_bound hx hF hR hv,
        (verify_iff hx (bitDecode_bitEncode c)).mpr ⟨hw, hc⟩⟩
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨hi, hc⟩ := (verify_iff hx hw).mp h
        exact ⟨hi, feasible_of_separates hi hc⟩

end MetaMathlibExt.Complexity.NPComplete.MultiwayCut
