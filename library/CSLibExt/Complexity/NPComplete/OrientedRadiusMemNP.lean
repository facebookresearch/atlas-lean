/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OrientedRadiusDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ORIENTED RADIUS belongs to NP

A certificate is a quadruple `(A, c, U, Ws)`: the list `A` of the arcs of an orientation, a centre
`c`, the list `U` of the vertices `0, …, n - 1`, and for each vertex `v` of `U` an entry `(P, R)` of
two walks of at most `K` steps: `P` from the centre to `v` and `R` from `v` to the centre. A walk is
the list of its vertices before the last, and each of its steps stays put or follows an arc of `A`.
The check `check i c` asks that the instance `(n, E, K)` is well formed, that every arc of `A` is an
edge of `E` in one of its two directions and every edge of `E` is an arc of `A` in exactly one
direction, that `c < n`, that `U` has `n` entries that increase strictly and stay below `n`, so
that `U` is `0, …, n - 1` (`eq_range_of_chainTo`), with one entry per vertex, and that every entry
holds the two walks of its vertex.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance
  (the orientation has the arcs of `A`; a walk, padded with its last vertex, is a sequence of the
  form that `OrientedDiameter.ReachWithin` asks for), and a well-formed feasible instance passes the
  certificate that orients each edge as the orientation does and lists the reachability sequences.
* The certificate is short: in a feasible instance every vertex other than the centre is the head
  of an arc, so `n ≤ 2 |E| + 1` (`le_of_reach`), and the certificate has at most `400 (|x| + 1)³`
  bits on an encoding `x` (`length_certificate_le`).
* `checkRaw`: the check on bit strings. Well-formedness is the check of the GRAPH COLORING verifier
  on the instance `(n, E, n)` with the edges as their own colors (`ok_self_of_wellFormed`,
  `GraphColoring.Verification.sound`, `GraphColoring.Verification.isPolyTime_gcCheck`). The rest
  is read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing vertices and pairs of vertices by the
  values of their binary payloads. `checkRaw_eq` relates the check on bit strings to `check`, and
  `polyCheckRaw` makes it polynomial-time.
* `orientedRadius_mem_NP`: ORIENTED RADIUS belongs to NP.

Adapted code: `decodeNat_eq_of_bitDecode` and the verifier (`verifier`, `verifier_of_decode`,
`verifier_of_decode_none_left`, `verifier_of_decode_none_right`, `isPolyTime_verifier`) follow the
private `decodeNat_eq_of_decode` and the verifier of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; `pairEqRaw` is the private
`pairEqRaw` of `CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`; `frames_of_decode`
is the private `frames_of_decode` of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`, which adapts the private
`blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`;
`eq_nil_of_bitDecode_eq_nil` has the statement of the private `dec_eq_nil` of
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`; and the GRAPH COLORING instance that
`checkRaw` reads is the private `reduce` of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientedRadius

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open OrientedDiameter (OrientedDiameterInstance Graph WellFormed ReachWithin)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers

Membership in NP from a polynomial-time check on bit strings, comparisons of raw pairs of numbers,
lists read frame by frame, and checks on consecutive entries of lists.
-/

-- As the private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_eq_of_bitDecode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Two raw pairs of numbers with the same values; the private `pairEqRaw` of
-- `CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`.
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

private theorem pairEqRaw_eq {k p : List Bool} {a b : ℕ × ℕ} (hk : bitDecode k = some a)
    (hp : bitDecode p = some b) : pairEqRaw k p = decide (b = a) := by
  obtain ⟨hk₁, hk₂⟩ := decode_pair_fields hk
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  rw [pairEqRaw, decodeNat_eq_of_bitDecode hk₁, decodeNat_eq_of_bitDecode hk₂,
    decodeNat_eq_of_bitDecode hp₁, decodeNat_eq_of_bitDecode hp₂]
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [Prod.mk.injEq]
  rw [Bool.decide_and]

private theorem isPolyTime_pairEqRaw :
    IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))

-- The verifier of a raw check: the instance and the certificate decode, and the check passes.
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

private theorem verifier_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) {x w : List Bool} {i : α} {c : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verifier α β R (x, w) = R x w := by
  simp [verifier, hx, hw]

private theorem verifier_of_decode_none_left {α : Type} (β : Type) [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hx]

private theorem verifier_of_decode_none_right (α : Type) {β : Type} [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hw]

private theorem isPolyTime_verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime (verifier α β R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifier]

-- Membership in NP from a check on decoded values that a polynomial-time raw check computes.
private theorem mem_NP_of_check {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode (α := α) x = some i ∧ P i)
    {check : α → β → Bool} {R : List Bool → List Bool → Bool}
    (hR : ∀ {x w : List Bool} {i : α} {c : β}, bitDecode x = some i → bitDecode w = some c →
      R x w = check i c)
    (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hpoly : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s))
    (q : Polynomial ℕ) (hsound : ∀ i c, check i c = true → P i)
    (hcomplete : ∀ x i, bitDecode x = some i → P i →
      ∃ c : β, check i c = true ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  refine ⟨q, verifier α β R, isPolyTime_verifier hα hβ hpoly, fun x => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨i, hx, hP⟩
    obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hP
    refine ⟨bitEncode c, hlen, ?_⟩
    rw [verifier_of_decode R hx (bitDecode_bitEncode c), hR hx (bitDecode_bitEncode c)]
    exact hc
  · rintro ⟨w, -, hv⟩
    cases hx : bitDecode (α := α) x with
    | none =>
      rw [verifier_of_decode_none_left β R hx] at hv
      exact absurd hv Bool.false_ne_true
    | some i =>
      cases hw : bitDecode (α := β) w with
      | none =>
        rw [verifier_of_decode_none_right α R hw] at hv
        exact absurd hv Bool.false_ne_true
      | some c =>
        rw [verifier_of_decode R hx hw, hR hx hw] at hv
        exact ⟨i, rfl, hsound i c hv⟩

private theorem all_zip_eq_true_iff {α β : Type*} {f : α × β → Bool} {L : List α} {M : List β}
    (a : α) (b : β) (hl : L.length = M.length) :
    (L.zip M).all f = true ↔ ∀ k < L.length, f (L.getD k a, M.getD k b) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have hm := h _ (List.getElem_mem (by simp; omega : k < (L.zip M).length))
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)]
    simpa using hm
  · intro h q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip] at hk
    have := h k (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    simpa using this

-- Every entry of `L` is related by `Q` to the next one, the last to `z`; false for `L = []`.
private def chainTo {α : Type*} (Q : α → α → Bool) (L : List α) (z : α) : Bool :=
  decide (L.length = (L.tail ++ [z]).length) && (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2

private theorem chainTo_eq_true_iff {α : Type*} {Q : α → α → Bool} {L : List α} {z : α} (d : α) :
    chainTo Q L z = true ↔
      L ≠ [] ∧ ∀ k < L.length, Q (L.getD k d) ((L ++ [z]).getD (k + 1) d) = true := by
  cases L with
  | nil => simp [chainTo]
  | cons a L =>
    have hl : (a :: L).length = ((a :: L).tail ++ [z]).length := by simp
    rw [chainTo, decide_eq_true hl, Bool.true_and, all_zip_eq_true_iff d d hl]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    rw [List.tail_cons, List.cons_append, List.getD_cons_succ]

-- A list of `n` numbers that increase strictly, followed by `n`, lists `0, 1, …, n - 1`.
private theorem eq_range_of_chainTo {U : List ℕ} {n : ℕ} (hl : U.length = n)
    (h : chainTo (fun a b => decide (a < b)) U n = true) : U = List.range n := by
  obtain ⟨-, hstep⟩ := (chainTo_eq_true_iff 0).mp h
  have hs : ∀ k < n, (U ++ [n]).getD k 0 < (U ++ [n]).getD (k + 1) 0 := by
    intro k hk
    have := hstep k (by omega)
    rw [List.getD_append _ _ _ _ (by omega)]
    simpa using this
  have hlast : (U ++ [n]).getD n 0 = n := by
    rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
    rfl
  have hup : ∀ j ≤ n, (U ++ [n]).getD (n - j) 0 + j ≤ n := by
    intro j hj
    induction j with
    | zero => rw [Nat.sub_zero, Nat.add_zero, hlast]
    | succ j ih =>
      have h₁ := ih (by omega)
      have h₂ := hs (n - (j + 1)) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at h₂
      omega
  have hdown : ∀ k ≤ n, k ≤ (U ++ [n]).getD k 0 := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h₁ := hs k (by omega)
      have h₂ := ih (by omega)
      omega
  refine List.ext_getElem (by simp [hl]) fun k h₁ h₂ => ?_
  have e₁ := hup (n - k) (by omega)
  have e₂ := hdown k (by omega)
  rw [show n - (n - k) = k by omega] at e₁
  have e₃ : (U ++ [n]).getD k 0 = U[k] := by
    rw [List.getD_append _ _ _ _ h₁, List.getD_eq_getElem _ _ h₁]
  rw [List.getElem_range]
  omega

-- The numbers `0, 1, …, n - 1`, followed by `n ≥ 1`, increase strictly.
private theorem chainTo_range {n : ℕ} (hn : 0 < n) :
    chainTo (fun a b => decide (a < b)) (List.range n) n = true := by
  refine (chainTo_eq_true_iff 0).mpr ⟨by simp; omega, fun k hk => ?_⟩
  simp only [List.length_range] at hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]
  by_cases hk' : k + 1 < n
  · rw [List.getD_append _ _ _ _ (by simpa using hk'),
      List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_range]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_range, show k + 1 - n = 0 by omega, List.getD_cons_zero,
      decide_eq_true_eq]
    omega

-- The private `frames_of_decode` of
-- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`, adapted from the private
-- `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {C : List α}
    (h : bitDecode (α := List α) w = some C) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The converse of `frames_of_decode`.
private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)} {C : List α}
    (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C) :
    bitDecode (α := List α) (bs.map delimit).flatten = some C := by
  change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = some C
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem eq_nil_of_bitDecode_eq_nil {α : Type} [BitstringEncoding α] {xs : List Bool}
    (h : bitDecode (α := List α) xs = some []) : xs = [] := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf
  rfl

private theorem bitDecode_firstFrame_of_bitDecode_eq_cons {α : Type} [BitstringEncoding α]
    {xs : List Bool} {a : α} {L : List α} (h : bitDecode (α := List α) xs = some (a :: L)) :
    bitDecode (firstFrame xs) = some a := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | cons hb _ => rwa [List.map_cons, List.flatten_cons, firstFrame_delimit]

private theorem decodeNat_firstFrame {xs : List Bool} {L : List ℕ} (h : bitDecode xs = some L) :
    decodeNat (firstFrame xs) = L.headD 0 := by
  cases L with
  | nil => rw [eq_nil_of_bitDecode_eq_nil h]; rfl
  | cons a L => exact Option.some.inj (bitDecode_firstFrame_of_bitDecode_eq_cons h)

-- `chainTo` on raw frames: the frames of `xs` against the same frames shifted by one, then `z`.
private def chainToRaw (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) : Bool :=
  all2 P c xs (afterFrame xs ++ delimit z)

private theorem chainToRaw_eq {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Bool} {c xs z : List Bool}
    {L : List α} {zv : α} (hxs : bitDecode (α := List α) xs = some L)
    (hz : bitDecode (α := α) z = some zv)
    (hPQ : ∀ b b' a a', bitDecode (α := α) b = some a → bitDecode (α := α) b' = some a' →
      P c b b' = Q a a') :
    chainToRaw P c xs z = chainTo Q L zv := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hxs
  have hshift : afterFrame (bs.map delimit).flatten ++ delimit z =
      ((bs.tail ++ [z]).map delimit).flatten := by
    cases bs <;> simp
  have hft : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) (bs.tail ++ [z])
      (L.tail ++ [zv]) := by
    refine List.rel_append ?_ (List.Forall₂.cons hz List.Forall₂.nil)
    cases hf with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h
  rw [chainToRaw, hshift, all2_decode (decode_frames hf) (decode_frames hft) fun x y a b hx hy =>
    hPQ x y a b hx hy]
  rfl

private theorem polyChainToRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {C X Z : List Bool → List Bool} (hC : IsPolyTime C) (hX : IsPolyTime X) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => chainToRaw P (C s) (X s) (Z s) :=
  polyAll2 hP hC hX (polyAppend (hX.comp polyAfterFrame) (hZ.comp polyDelimit))

/-! ### The check on decoded instances -/

/-- The certificate: the arcs `A` of an orientation, a centre `c`, the list `U` of the vertices, and
for each vertex of `U` a walk from the centre and a walk to the centre. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × List ℕ × List (List ℕ × List ℕ)

/-- A step of a walk along the arcs of `A`: stay put, or follow an arc. -/
private def step (A : List (ℕ × ℕ)) (a b : ℕ) : Bool := decide (a = b) || A.contains (a, b)

/-- The list `W` is a walk from `s` to `t` with at most `K` steps along the arcs of `A`: it starts
at `s`, has at most `K` entries, and each entry is followed by the next one, the last by `t`, along
a step. -/
private def walkOk (A : List (ℕ × ℕ)) (K s t : ℕ) (W : List ℕ) : Bool :=
  decide (W.headD 0 = s) && !decide (K < W.length) && chainTo (step A) W t

/-- Every arc of `A` is an edge of `E` in one of its two directions. -/
private def arcsOk (E A : List (ℕ × ℕ)) : Bool :=
  A.all fun a => E.any fun e => decide (e = a) || decide (e = a.swap)

/-- Every edge of `E` is an arc of `A` in exactly one direction. -/
private def edgesOk (E A : List (ℕ × ℕ)) : Bool :=
  E.all fun e => A.contains e != A.contains e.swap

/-- The check of a certificate `(A, c, U, Ws)` against a decoded instance `(n, E, K)`. -/
private def check (i : OrientedDiameterInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && !decide (i.2.2 = 0) &&
    !decide (i.1 < i.2.2) && arcsOk i.2.1 c.1 && edgesOk i.2.1 c.1 && decide (c.2.1 < i.1) &&
    decide (c.2.2.1.length = i.1) && chainTo (fun a b => decide (a < b)) c.2.2.1 i.1 &&
    decide (c.2.2.1.length = c.2.2.2.length) &&
    (c.2.2.1.zip c.2.2.2).all fun q =>
      walkOk c.1 i.2.2 c.2.1 q.1 q.2.1 && walkOk c.1 i.2.2 q.1 c.2.1 q.2.2

/-! ### Well-formedness through the GRAPH COLORING check -/

/-- With the edges as their own colors and `n` colors, the GRAPH COLORING check passes on an edge
list with no repeated entry in which every edge has distinct endpoints below `n` and a reversal
that is not in the list. -/
private theorem ok_self_of_wellFormed (n K : ℕ) (E : List (ℕ × ℕ))
    (h : GraphColoring.WellFormed (n, E, K)) : GraphColoring.Verification.ok n n E E = true := by
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  have hpair : ∀ e f : ℕ × ℕ,
      GraphColoring.Verification.pairOk (e.1, e.2, e.1, e.2) (f.1, f.2, f.1, f.2) = true ↔
        e ≠ f ∧ e ≠ f.swap := by
    intro e f
    rw [GraphColoring.Verification.pairOk_iff]
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨f₁, f₂⟩ := f
    simp only [ne_eq, Prod.mk.injEq, Prod.swap_prod_mk]
    tauto
  obtain ⟨hnd, hs⟩ := h
  simp only [GraphColoring.Verification.ok, hrecs, Bool.and_eq_true, beq_self_eq_true,
    Bool.true_and, List.all_map, List.all_eq_true, Function.comp_apply,
    GraphColoring.Verification.single_iff, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map, hpair]
  have hnK : (n == 0 || n != 0) = true := by cases n <;> rfl
  simp only [hnK, true_and]
  refine ⟨fun e he => ⟨(hs e he).1, (hs e he).2.1, (hs e he).1, (hs e he).2.1, (hs e he).2.2.1,
    (hs e he).2.2.1⟩, ?_⟩
  refine (List.Nodup.pairwise_of_forall_ne hnd fun e he f hf hef => ?_)
  refine ⟨hef, fun h => (hs f hf).2.2.2 ?_⟩
  rw [show (f.2, f.1) = f.swap from rfl, ← h]
  exact he

/-! ### Soundness -/

private theorem step_iff (A : List (ℕ × ℕ)) (a b : ℕ) :
    step A a b = true ↔ a = b ∨ (a, b) ∈ A := by
  rw [step, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem]

private theorem arcsOk_iff (E A : List (ℕ × ℕ)) :
    arcsOk E A = true ↔ ∀ a ∈ A, ∃ e ∈ E, e = a ∨ e = a.swap := by
  simp [arcsOk]

private theorem edgesOk_iff (E A : List (ℕ × ℕ)) :
    edgesOk E A = true ↔ ∀ e ∈ E, (e ∈ A ↔ e.swap ∉ A) := by
  simp only [edgesOk, List.all_eq_true]
  refine forall₂_congr fun e _ => ?_
  rw [← List.contains_iff_mem, ← List.contains_iff_mem (a := e.swap)]
  cases A.contains e <;> cases A.contains e.swap <;> simp

/-- A walk from `s` to `t` with at most `K` steps along the arcs of `A`, padded with `t`, gives
reachability within `K` arcs in the digraph of the arcs of `A`. -/
private theorem reachWithin_of_walkOk {n : ℕ} {A : List (ℕ × ℕ)} {K s t : ℕ} {W : List ℕ}
    (hA : ∀ e ∈ A, e.2 < n) (hs : s < n) (ht : t < n) (h : walkOk A K s t W = true) :
    ReachWithin (⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ A⟩ : Digraph (Fin n)) K ⟨s, hs⟩ ⟨t, ht⟩ := by
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨hhead, hlen⟩, hchain⟩ := h
  obtain ⟨hne, hstep⟩ := (chainTo_eq_true_iff t).mp hchain
  have hfront : ∀ k < W.length, W.getD k t = (W ++ [t]).getD k t := fun k hk =>
    (List.getD_append _ _ _ _ hk).symm
  have htail : ∀ k, W.length ≤ k → (W ++ [t]).getD k t = t := by
    intro k hk
    rw [List.getD_append_right _ _ _ _ hk]
    cases k - W.length <;> simp
  have hV0 : (W ++ [t]).getD 0 t = s := by
    cases W with
    | nil => exact absurd rfl hne
    | cons a W => simpa using hhead
  have hlt : ∀ k, (W ++ [t]).getD k t < n := by
    intro k
    induction k with
    | zero => rw [hV0]; exact hs
    | succ k ih =>
      by_cases hk : k < W.length
      · rcases (step_iff A _ _).mp (hstep k hk) with he | he
        · rw [← he, hfront k hk]; exact ih
        · exact hA _ he
      · rw [htail _ (by omega)]; exact ht
  refine ⟨fun j => ⟨(W ++ [t]).getD j t, hlt j⟩, Fin.ext hV0, Fin.ext ?_, fun j => ?_⟩
  · change (W ++ [t]).getD K t = t
    exact htail K hlen
  · change _ ∨ (((W ++ [t]).getD j t), ((W ++ [t]).getD (j + 1) t)) ∈ A
    by_cases hj : (j : ℕ) < W.length
    · rcases (step_iff A _ _).mp (hstep j hj) with he | he
      · left
        exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; rw [← hfront j hj, he])
      · right
        rw [← hfront j hj]
        exact he
    · left
      exact Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [htail _ (by omega), htail _ (by omega)])

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : OrientedDiameterInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ OrientedRadiusFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, c, U, Ws⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hK0⟩, hKn⟩, harcs⟩, hedges⟩, hc⟩, hUl⟩, hU⟩, hlen⟩, hW⟩ := h
  have hgw : GraphColoring.WellFormed (n, E, n) := (GraphColoring.Verification.sound hok).1
  obtain ⟨hnd, hEw⟩ := hgw
  refine ⟨⟨⟨hnd, hEw⟩, Nat.pos_of_ne_zero hK0, hKn⟩, ?_⟩
  have hA : ∀ a ∈ A, ∃ e ∈ E, e = a ∨ e = a.swap := (arcsOk_iff E A).mp harcs
  have hE : ∀ e ∈ E, (e ∈ A ↔ e.swap ∉ A) := (edgesOk_iff E A).mp hedges
  have hA2 : ∀ a ∈ A, a.2 < n := by
    intro a ha
    obtain ⟨e, he, rfl | rfl⟩ := hA a ha
    · exact (hEw e he).2.1
    · exact (hEw _ he).1
  obtain rfl := eq_range_of_chainTo hUl hU
  refine ⟨⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ A⟩, ⟨fun u v huv => ?_, fun u v huv => ?_⟩, ⟨c, hc⟩,
    fun v => ?_⟩
  · obtain ⟨e, he, h⟩ := hA _ huv
    have hne := (hEw e he).2.2.1
    change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E)
    rcases h with rfl | rfl
    · exact ⟨fun h' => hne (congrArg Fin.val h'), Or.inl he⟩
    · exact ⟨fun h' => hne (congrArg Fin.val h').symm, Or.inr he⟩
  · change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) at huv
    change (((u : ℕ), (v : ℕ)) ∈ A ∧ ((v : ℕ), (u : ℕ)) ∉ A) ∨
      (((v : ℕ), (u : ℕ)) ∈ A ∧ ((u : ℕ), (v : ℕ)) ∉ A)
    obtain ⟨-, he | he⟩ := huv
    · have := hE _ he
      by_cases h₁ : ((u : ℕ), (v : ℕ)) ∈ A
      · exact Or.inl ⟨h₁, this.mp h₁⟩
      · exact Or.inr ⟨by by_contra h₂; exact h₁ (this.mpr h₂), h₁⟩
    · have := hE _ he
      by_cases h₁ : ((v : ℕ), (u : ℕ)) ∈ A
      · exact Or.inr ⟨h₁, this.mp h₁⟩
      · exact Or.inl ⟨by by_contra h₂; exact h₁ (this.mpr h₂), h₁⟩
  · have hk : (v : ℕ) < ((List.range n).zip Ws).length := by
      simp only [List.length_zip, List.length_range] at hlen ⊢
      omega
    have hmem := List.getElem_mem hk
    simp only [List.getElem_zip, List.getElem_range] at hmem
    obtain ⟨h₁, h₂⟩ := hW _ hmem
    exact ⟨reachWithin_of_walkOk hA2 hc v.isLt h₁, reachWithin_of_walkOk hA2 v.isLt hc h₂⟩

/-! ### Completeness -/

/-- In a feasible instance every vertex other than the centre is the head of an arc, hence an
endpoint of an edge, so there are at most `2 |E| + 1` vertices. -/
private theorem le_of_reach {n K : ℕ} {E : List (ℕ × ℕ)} {D : Digraph (Fin n)}
    (hD : (Cslib.Complexity.Karp.edgeGraph n E).IsOrientation D.Adj) (c : Fin n)
    (h : ∀ v, ReachWithin D K c v) : n ≤ 2 * E.length + 1 := by
  classical
  have hcov : ∀ v : Fin n, v ≠ c → (v : ℕ) ∈ E.map Prod.fst ∨ (v : ℕ) ∈ E.map Prod.snd := by
    intro v hvc
    obtain ⟨p, hp0, hpK, hp⟩ := h v
    obtain ⟨t, ht, htv⟩ : ∃ t : Fin K, p t.succ = v ∧ p t.castSucc ≠ v := by
      by_contra hno
      simp only [not_exists, not_and, ne_eq, not_not] at hno
      have key : ∀ j ≤ K, ∀ s : Fin (K + 1), (s : ℕ) = K - j → p s = v := by
        intro j hj
        induction j with
        | zero =>
          intro s hs
          rw [show s = Fin.last K from Fin.ext (by simpa using hs)]
          exact hpK
        | succ j ih =>
          intro s hs
          have hsK : (s : ℕ) < K := by omega
          have e₁ : (⟨s, hsK⟩ : Fin K).castSucc = s := Fin.ext rfl
          rw [← e₁]
          exact hno _ (ih (by omega) _ (by simp; omega))
      exact hvc ((key K le_rfl 0 (by simp)).symm.trans hp0)
    rcases hp t with heq | hadj
    · exact absurd (heq.trans ht) htv
    · rw [ht] at hadj
      obtain ⟨-, he | he⟩ : p t.castSucc ≠ v ∧ (((p t.castSucc : ℕ), (v : ℕ)) ∈ E ∨
          ((v : ℕ), (p t.castSucc : ℕ)) ∈ E) := hD.1 _ _ hadj
      · exact Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩)
  have hsub : (Finset.univ : Finset (Fin n)).image (fun v : Fin n => (v : ℕ)) ⊆
      insert (c : ℕ) ((E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset) := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases hvc : v = c
    · subst hvc
      exact Finset.mem_insert_self _ _
    · rcases hcov v hvc with h' | h'
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr h'))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr h'))
  have h₁ := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ,
    Fintype.card_fin] at h₁
  have h₂ := Finset.card_insert_le (c : ℕ)
    ((E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset)
  have h₃ := Finset.card_union_le (E.map Prod.fst).toFinset (E.map Prod.snd).toFinset
  have h₄ := List.toFinset_card_le (E.map Prod.fst)
  have h₅ := List.toFinset_card_le (E.map Prod.snd)
  simp only [List.length_map] at h₄ h₅
  omega

/-- The vertices of a reachability sequence before its last one. -/
private noncomputable def walkOf {n K : ℕ} {D : Digraph (Fin n)} {s t : Fin n}
    (h : ReachWithin D K s t) : List ℕ :=
  List.ofFn fun j : Fin K => (h.choose j.castSucc : ℕ)

private theorem length_walkOf {n K : ℕ} {D : Digraph (Fin n)} {s t : Fin n}
    (h : ReachWithin D K s t) : (walkOf h).length = K := by
  simp [walkOf]

private theorem lt_of_mem_walkOf {n K : ℕ} {D : Digraph (Fin n)} {s t : Fin n}
    (h : ReachWithin D K s t) : ∀ v ∈ walkOf h, v < n := by
  intro v hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  exact (h.choose _).isLt

/-- A reachability sequence with at least one step passes the walk check for arcs `A` that contain
every arc of `D`. -/
private theorem walkOk_walkOf {n K : ℕ} {D : Digraph (Fin n)} {A : List (ℕ × ℕ)} {s t : Fin n}
    (hK : 0 < K) (hadj : ∀ u v : Fin n, D.Adj u v → ((u : ℕ), (v : ℕ)) ∈ A)
    (h : ReachWithin D K s t) : walkOk A K s t (walkOf h) = true := by
  obtain ⟨hp0, hpK, hp⟩ := h.choose_spec
  have hget : ∀ k (hk : k < K), (walkOf h).getD k 0 = (h.choose ⟨k, by omega⟩ : ℕ) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by rw [length_walkOf]; exact hk)]
    simp [walkOf]
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, length_walkOf, le_refl, and_true]
  refine ⟨?_, (chainTo_eq_true_iff 0).mpr ⟨?_, fun k hk => ?_⟩⟩
  · have hh : ∀ l : List ℕ, l.headD 0 = l.getD 0 0 := fun l => by cases l <;> rfl
    rw [hh, hget 0 hK]
    exact congrArg Fin.val hp0
  · rw [← List.length_pos_iff, length_walkOf]
    exact hK
  · rw [length_walkOf] at hk
    have e₂ : ((walkOf h) ++ [(t : ℕ)]).getD (k + 1) 0 = (h.choose ⟨k + 1, by omega⟩ : ℕ) := by
      by_cases hk₁ : k + 1 < K
      · rw [List.getD_append _ _ _ _ (by rw [length_walkOf]; exact hk₁), hget _ hk₁]
      · have hkK : k + 1 = K := by omega
        rw [List.getD_append_right _ _ _ _ (by rw [length_walkOf]; omega), length_walkOf,
          show k + 1 - K = 0 by omega, List.getD_cons_zero]
        have hl : (⟨k + 1, by omega⟩ : Fin (K + 1)) = Fin.last K :=
          Fin.ext (by simp [Fin.last]; omega)
        exact congrArg Fin.val (hpK.symm.trans (congrArg h.choose hl.symm))
    rw [hget k hk, e₂, step_iff]
    rcases hp ⟨k, hk⟩ with heq | hadj'
    · exact Or.inl (congrArg Fin.val heq)
    · exact Or.inr (hadj _ _ hadj')

/-- The size bounds of a certificate that `length_certificate_le` uses: its numbers are below `M`
and its lists have at most `M` entries. -/
private def Bounded (M : ℕ) (c : Certificate) : Prop :=
  (c.1.length ≤ M ∧ ∀ e ∈ c.1, e.1 < M ∧ e.2 < M) ∧ c.2.1 < M ∧
    (c.2.2.1.length ≤ M ∧ ∀ v ∈ c.2.2.1, v < M) ∧ c.2.2.2.length ≤ M ∧
    ∀ q ∈ c.2.2.2, (q.1.length ≤ M ∧ ∀ v ∈ q.1, v < M) ∧ (q.2.length ≤ M ∧ ∀ v ∈ q.2, v < M)

/-- **Completeness.** A well-formed feasible instance passes a certificate within the bounds
`Bounded` for `M = 2 |E| + 2`: the edges oriented as the orientation does, the centre, the vertices
`0, …, n - 1`, and the reachability sequences from and to the centre. -/
private theorem check_complete {i : OrientedDiameterInstance} (hw : WellFormed i)
    (hf : OrientedRadiusFeasible i) :
    ∃ c : Certificate, check i c = true ∧ Bounded (2 * i.2.1.length + 2) c := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hnd, hEw⟩, hK, hKn⟩ := hw
  obtain ⟨D, hD, c₀, hreach⟩ := hf
  dsimp only at hnd hEw hK hKn hreach ⊢
  change (Cslib.Complexity.Karp.edgeGraph n E).IsOrientation D.Adj at hD
  have hn2 : n ≤ 2 * E.length + 1 := le_of_reach hD c₀ fun v => (hreach v).1
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c₀.isLt
  -- The arcs of `D`, as a relation on numbers.
  let R : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < n) (hb : b < n), D.Adj ⟨a, ha⟩ ⟨b, hb⟩
  let A : List (ℕ × ℕ) := E.map fun e => if R e.1 e.2 then e else e.swap
  have hadj : ∀ u v : Fin n, D.Adj u v → ((u : ℕ), (v : ℕ)) ∈ A := by
    intro u v huv
    obtain ⟨-, he | he⟩ : u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) :=
      hD.1 u v huv
    · refine List.mem_map.mpr ⟨_, he, ?_⟩
      rw [ite_eq_left ⟨u.isLt, v.isLt, huv⟩]
    · refine List.mem_map.mpr ⟨_, he, ?_⟩
      have hnot : ¬R v u := by
        rintro ⟨_, _, hvu⟩
        rcases hD.2 u v (hD.1 u v huv) with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact h' hvu
        · exact h' huv
      rw [ite_eq_right hnot]
      rfl
  have hmemA : ∀ e ∈ E, (e ∈ A ↔ R e.1 e.2) ∧ (e.swap ∈ A ↔ ¬R e.1 e.2) := by
    intro e he
    have hrev : e.swap ∉ E := (hEw e he).2.2.2
    refine ⟨⟨fun hA' => ?_, fun hR => List.mem_map.mpr ⟨e, he, ite_eq_left hR⟩⟩,
      ⟨fun hA' hR => ?_, fun hR => List.mem_map.mpr ⟨e, he, ite_eq_right hR⟩⟩⟩
    · obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hA'
      by_cases hR : R f.1 f.2
      · rw [ite_eq_left hR] at hfe
        subst hfe
        exact hR
      · rw [ite_eq_right hR] at hfe
        exact absurd (show e.swap ∈ E by rw [← hfe]; simpa using hf) hrev
    · obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hA'
      by_cases hR' : R f.1 f.2
      · rw [ite_eq_left hR'] at hfe
        subst hfe
        exact hrev hf
      · rw [ite_eq_right hR'] at hfe
        have hfe' : f = e := by simpa using congrArg Prod.swap hfe
        subst hfe'
        exact hR' hR
  have hEA : ∀ e ∈ A, e.1 < n ∧ e.2 < n := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    split_ifs
    · exact ⟨(hEw e he).1, (hEw e he).2.1⟩
    · exact ⟨(hEw e he).2.1, (hEw e he).1⟩
  let Ws : List (List ℕ × List ℕ) :=
    (List.finRange n).map fun v => (walkOf (hreach v).1, walkOf (hreach v).2)
  refine ⟨(A, c₀, List.range n, Ws), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok_self_of_wellFormed n K E ⟨hnd, hEw⟩, by omega⟩, hKn⟩, ?_⟩, ?_⟩, c₀.isLt⟩,
      by simp⟩, chainTo_range hn⟩, by simp [Ws]⟩, fun q hq => ?_⟩
    · refine (arcsOk_iff E A).mpr fun a ha => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      refine ⟨e, he, ?_⟩
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Prod.swap_swap e).symm
    · refine (edgesOk_iff E A).mpr fun e he => ?_
      obtain ⟨h₁, h₂⟩ := hmemA e he
      exact ⟨fun h h' => h₂.mp h' (h₁.mp h), fun h => h₁.mpr (by_contra fun hR => h (h₂.mpr hR))⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      simp only [List.length_zip, List.length_range, Ws, List.length_map, List.length_finRange,
        min_self] at hk
      simp only [List.getElem_zip, List.getElem_range, Ws, List.getElem_map,
        List.getElem_finRange]
      exact ⟨walkOk_walkOf hK hadj _, walkOk_walkOf hK hadj _⟩
  · dsimp only [Bounded]
    refine ⟨⟨by simp [A]; omega, fun e he => ?_⟩, by omega, ⟨by simp; omega, fun v hv => ?_⟩,
      by simp [Ws]; omega, fun q hq => ?_⟩
    · have := hEA e he
      omega
    · have := List.mem_range.mp hv
      omega
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨⟨by rw [length_walkOf]; omega, fun u hu => ?_⟩,
        ⟨by rw [length_walkOf]; omega, fun u hu => ?_⟩⟩
      · have := lt_of_mem_walkOf _ u hu
        omega
      · have := lt_of_mem_walkOf _ u hu
        omega

/-! ### The certificate is short -/

-- Pairs of lists of at most `M` numbers below `M` take at most `6 M (2 M + 1) + 3` bits each in a
-- list.
private theorem length_encode_walks_le (Ws : List (List ℕ × List ℕ)) (M : ℕ)
    (h : ∀ q ∈ Ws, (q.1.length ≤ M ∧ ∀ v ∈ q.1, v < M) ∧ (q.2.length ≤ M ∧ ∀ v ∈ q.2, v < M)) :
    (bitEncode Ws).length ≤ Ws.length * (6 * M * (2 * M + 1) + 3) := by
  induction Ws with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons q Ws ih =>
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h q (by simp)
    have hc := ih fun q' hq' => h q' (by simp [hq'])
    have e₁ := bounded_nat_list_encode_length_le q.1 M h₁ h₂
    have e₂ := bounded_nat_list_encode_length_le q.2 M h₃ h₄
    change (delimit (delimit (bitEncode q.1) ++ bitEncode q.2) ++ bitEncode Ws).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- **The certificate is short.** On an encoding `x` of an instance `(n, E, K)`, a certificate
within the bounds `Bounded` for `M = 2 |E| + 2` has at most `400 (|x| + 1)³` bits. -/
private theorem length_certificate_le {x : List Bool} {i : OrientedDiameterInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hb : Bounded (2 * i.2.1.length + 2) c) :
    (bitEncode c).length ≤ 400 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, c, U, Ws⟩ := c
  obtain ⟨⟨hA₁, hA₂⟩, hc, ⟨hU₁, hU₂⟩, hW₁, hW₂⟩ := hb
  dsimp only at hA₁ hA₂ hc hU₁ hU₂ hW₁ hW₂
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  set M := 2 * E.length + 2 with hMdef
  have eA := GraphColoring.Verification.witness_length_le A M hA₂
  have eU := bounded_nat_list_encode_length_le U M hU₁ hU₂
  have eW := length_encode_walks_le Ws M hW₂
  have ec : (bitEncode c).length ≤ M := by
    have e₁ : (bitEncode c).length = c.size := BinaryNatEncoding.length_encodeNat c
    rw [e₁]
    exact Nat.size_le.mpr (hc.trans Nat.lt_two_pow_self)
  change (delimit (bitEncode A) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode U) ++ bitEncode Ws))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hA' : A.length * (6 * M + 3) ≤ M * (6 * M + 3) := Nat.mul_le_mul_right _ hA₁
  have hW' : Ws.length * (6 * M * (2 * M + 1) + 3) ≤ M * (6 * M * (2 * M + 1) + 3) :=
    Nat.mul_le_mul_right _ hW₁
  have hMY : M ≤ 2 * (x.length + 1) := by omega
  have hY : 1 ≤ x.length + 1 := by omega
  have hM2 : M * M ≤ (2 * (x.length + 1)) * (2 * (x.length + 1)) := Nat.mul_le_mul hMY hMY
  have hM3 : M * M * M ≤ (2 * (x.length + 1)) * (2 * (x.length + 1)) * (2 * (x.length + 1)) :=
    Nat.mul_le_mul hM2 hMY
  have hY2 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have hY3 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := by nlinarith
  nlinarith

/-! ### The check on raw bit strings -/

/-- A step from `a` to `b` along the arcs of a raw list `A` of pairs, read on `A`, `a` and `b`. -/
private def stepRaw (A a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat b) || anyF pairEqRaw (delimit a ++ b) A

/-- The walk check `walkOk`, read on raw `A`, `K`, `s`, `t` and `W`. -/
private def walkRaw (A K s t W : List Bool) : Bool :=
  decide (decodeNat (firstFrame W) = decodeNat s) && !frameLt K W && chainToRaw stepRaw A W t

/-- The two walks of the entry `q` of the vertex `u`, read on `delimit A ++ delimit K ++ c`, `u` and
`q`. -/
private def entryRaw (d u q : List Bool) : Bool :=
  walkRaw (firstFrame d) (firstFrame (afterFrame d)) (afterFrame (afterFrame d)) u
      (firstFrame q) &&
    walkRaw (firstFrame d) (firstFrame (afterFrame d)) u (afterFrame (afterFrame d)) (afterFrame q)

/-- An arc `a` that is an edge of the raw list `E` in one of its two directions, read on `E` and
`a`. -/
private def arcItemRaw (E a : List Bool) : Bool :=
  anyF (fun a e => pairEqRaw a e || pairEqRaw (delimit (afterFrame a) ++ firstFrame a) e) a E

/-- An edge `e` that is an arc of the raw list `A` in exactly one direction, read on `A` and `e`. -/
private def edgeItemRaw (A e : List Bool) : Bool :=
  anyF pairEqRaw e A != anyF pairEqRaw (delimit (afterFrame e) ++ firstFrame e) A

/-- The check on a raw instance `x = delimit n ++ delimit E ++ K` and a raw certificate
`w = delimit A ++ delimit c ++ delimit U ++ Ws`. Its first test is the GRAPH COLORING check of the
instance `(n, E, n)`, with the edges as their own colors. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) &&
    !decide (decodeNat (afterFrame (afterFrame x)) = 0) &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    allF arcItemRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    allF edgeItemRaw (firstFrame w) (firstFrame (afterFrame x)) &&
    decide (decodeNat (firstFrame (afterFrame w)) < decodeNat (firstFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame w))) &&
    chainToRaw (fun _ a b => decide (decodeNat a < decodeNat b)) []
      (firstFrame (afterFrame (afterFrame w))) (firstFrame x) &&
    all2 entryRaw (delimit (firstFrame w) ++ (delimit (afterFrame (afterFrame x)) ++
      firstFrame (afterFrame w))) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

/-! ### The raw check reads the decoded instance -/

-- `pairEqRaw` against the raw numbers `a` and `b` put together as `delimit a ++ b` compares with
-- their values.
private theorem pairEqRaw_delimit (a b : List Bool) {p : List Bool} {e : ℕ × ℕ}
    (hp : bitDecode p = some e) :
    pairEqRaw (delimit a ++ b) p = decide (e = (decodeNat a, decodeNat b)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  rw [pairEqRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_bitDecode h₁,
    decodeNat_eq_of_bitDecode h₂]
  obtain ⟨e₁, e₂⟩ := e
  simp only [Prod.mk.injEq]
  rw [Bool.decide_and]

private theorem anyF_pairEqRaw {k Ar : List Bool} {a : ℕ × ℕ} {A : List (ℕ × ℕ)}
    (hk : bitDecode k = some a) (hA : bitDecode Ar = some A) :
    anyF pairEqRaw k Ar = A.contains a := by
  rw [List.contains_eq_any_beq]
  refine anyF_decode hA fun _ _ he => ?_
  rw [pairEqRaw_eq hk he]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, beq_iff_eq]; exact eq_comm)

private theorem walkRaw_eq {Ar K s t W : List Bool} {A : List (ℕ × ℕ)} {Wl : List ℕ}
    (hA : bitDecode Ar = some A) (hW : bitDecode W = some Wl) :
    walkRaw Ar K s t W = walkOk A (decodeNat K) (decodeNat s) (decodeNat t) Wl := by
  have hstep : ∀ b b' (a a' : ℕ), bitDecode (α := ℕ) b = some a →
      bitDecode (α := ℕ) b' = some a' → stepRaw Ar b b' = step A a a' := by
    intro b b' a a' hb hb'
    have hany : anyF pairEqRaw (delimit b ++ b') Ar = A.contains (decodeNat b, decodeNat b') := by
      rw [List.contains_eq_any_beq]
      refine anyF_decode hA fun _ _ he => ?_
      rw [pairEqRaw_delimit b b' he]
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, beq_iff_eq]; exact eq_comm)
    rw [stepRaw, step, hany, decodeNat_eq_of_bitDecode hb, decodeNat_eq_of_bitDecode hb']
  rw [walkRaw, walkOk, decodeNat_firstFrame hW, frameLt_decode hW,
    chainToRaw_eq (Q := step A) hW rfl hstep]

private theorem entryRaw_eq {Ar K c u q : List Bool} {A : List (ℕ × ℕ)}
    {e : List ℕ × List ℕ} (hA : bitDecode Ar = some A) (hq : bitDecode q = some e) :
    entryRaw (delimit Ar ++ (delimit K ++ c)) u q =
      (walkOk A (decodeNat K) (decodeNat c) (decodeNat u) e.1 &&
        walkOk A (decodeNat K) (decodeNat u) (decodeNat c) e.2) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit]
  rw [walkRaw_eq hA h₁, walkRaw_eq hA h₂]

private theorem arcItemRaw_eq {Er a : List Bool} {E : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hE : bitDecode Er = some E) (ha : bitDecode a = some e) :
    arcItemRaw Er a = E.any fun f => decide (f = e) || decide (f = e.swap) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
  refine anyF_decode hE fun _ _ hf => ?_
  rw [pairEqRaw_eq ha hf, pairEqRaw_delimit _ _ hf, decodeNat_eq_of_bitDecode h₁,
    decodeNat_eq_of_bitDecode h₂]
  rfl

private theorem edgeItemRaw_eq {Ar e : List Bool} {A : List (ℕ × ℕ)} {f : ℕ × ℕ}
    (hA : bitDecode Ar = some A) (he : bitDecode e = some f) :
    edgeItemRaw Ar e = (A.contains f != A.contains f.swap) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  have hany : anyF pairEqRaw (delimit (afterFrame e) ++ firstFrame e) Ar =
      A.contains (decodeNat (afterFrame e), decodeNat (firstFrame e)) := by
    rw [List.contains_eq_any_beq]
    refine anyF_decode hA fun _ _ hf => ?_
    rw [pairEqRaw_delimit _ _ hf]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, beq_iff_eq]; exact eq_comm)
  rw [edgeItemRaw, anyF_pairEqRaw he hA, hany, decodeNat_eq_of_bitDecode h₁,
    decodeNat_eq_of_bitDecode h₂]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : OrientedDiameterInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, c, U, Ws⟩ := c
  obtain ⟨hN, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hA, hcUW⟩ := decode_pair_fields hw
  obtain ⟨hc, hUW⟩ := decode_pair_fields hcUW
  obtain ⟨hU, hW⟩ := decode_pair_fields hUW
  have en := decodeNat_eq_of_bitDecode hN
  have eK := decodeNat_eq_of_bitDecode hK
  have ec := decodeNat_eq_of_bitDecode hc
  have hinst : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hN]
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hE, hN]
  have hgc : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = GraphColoring.Verification.ok n n E E := by
    simp [GraphColoring.Verification.gcCheck, hinst, hE]
  have harcs : allF arcItemRaw (firstFrame (afterFrame x)) (firstFrame w) = arcsOk E A :=
    allF_decode hA fun _ _ ha => arcItemRaw_eq hE ha
  have hedges : allF edgeItemRaw (firstFrame w) (firstFrame (afterFrame x)) = edgesOk E A :=
    allF_decode hE fun _ _ he => edgeItemRaw_eq hA he
  have hent : all2 entryRaw (delimit (firstFrame w) ++ (delimit (afterFrame (afterFrame x)) ++
      firstFrame (afterFrame w))) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w))) =
      (decide (U.length = Ws.length) && (U.zip Ws).all fun q =>
        walkOk A K c q.1 q.2.1 && walkOk A K q.1 c q.2.2) := by
    rw [all2_decode (Q := fun (u : ℕ) (q : List ℕ × List ℕ) =>
      walkOk A K c u q.1 && walkOk A K u c q.2) hU hW fun u q a b hu hq => by
        rw [entryRaw_eq hA hq, eK, ec, decodeNat_eq_of_bitDecode hu]]
  have hrange : chainToRaw (fun _ a b => decide (decodeNat a < decodeNat b)) []
      (firstFrame (afterFrame (afterFrame w))) (firstFrame x) =
      chainTo (fun a b => decide (a < b)) U n :=
    chainToRaw_eq hU hN fun b b' a a' hb hb' => by
      rw [decodeNat_eq_of_bitDecode hb, decodeNat_eq_of_bitDecode hb']
  simp only [checkRaw, check, hgc, eK, en, ec, harcs, hedges, frameCountEq_decode hU, hrange, hent,
    Bool.and_assoc]

/-! ### The raw check is polynomial-time -/

private theorem polyWalkRaw {A K S T W : List Bool → List Bool} (hA : IsPolyTime A)
    (hK : IsPolyTime K) (hS : IsPolyTime S) (hT : IsPolyTime T) (hW : IsPolyTime W) :
    IsPolyTime fun s => walkRaw (A s) (K s) (S s) (T s) (W s) := by
  have hF := polyFirstFrame
  have hAf := polyAfterFrame
  have hStep : IsPolyTime fun s =>
      stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (hAf.comp hF) (hAf.comp hAf))
      (polyAnyF isPolyTime_pairEqRaw (polyPack (hAf.comp hF) (hAf.comp hAf)) hF)
  exact combine Bool.and (combine Bool.and (polyNatEq (hW.comp hF) hS)
    (polyNotB (polyFrameLt hK hW))) (polyChainToRaw hStep hA hW hT)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hAf := polyAfterFrame
  -- The fields of the context `delimit A ++ delimit K ++ c` and of an entry.
  have dA : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have dK : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hAf).comp hF
  have dc : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hAf).comp hAf
  have du : IsPolyTime fun s => firstFrame (afterFrame s) := hAf.comp hF
  have dP : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hAf.comp hAf).comp hF
  have dR : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hAf.comp hAf).comp hAf
  have hEntry : IsPolyTime fun s =>
      entryRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyWalkRaw dA dK dc du dP) (polyWalkRaw dA dK du dc dR)
  have hArc : IsPolyTime fun s => arcItemRaw (firstFrame s) (afterFrame s) := by
    have hswap : IsPolyTime fun s =>
        pairEqRaw (delimit (afterFrame (firstFrame s)) ++ firstFrame (firstFrame s))
          (afterFrame s) := by
      have h := (polyPack (polyPack (hF.comp hAf) (hF.comp hF)) hAf).comp isPolyTime_pairEqRaw
      simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
    exact polyAnyF (combine Bool.or isPolyTime_pairEqRaw hswap) hAf hF
  have hEdge : IsPolyTime fun s => edgeItemRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b => a != b) (polyAnyF isPolyTime_pairEqRaw hAf hF)
      (polyAnyF isPolyTime_pairEqRaw (polyPack (hAf.comp hAf) (hAf.comp hF)) hF)
  have hN := hX.comp hF
  have hEx := (hX.comp hAf).comp hF
  have hKx := (hX.comp hAf).comp hAf
  have hAw := hW.comp hF
  have hcw := (hW.comp hAf).comp hF
  have hUw := ((hW.comp hAf).comp hAf).comp hF
  have hLt : IsPolyTime fun s => (fun (_ a b : List Bool) => decide (decodeNat a < decodeNat b))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (hAf.comp hF) (hAf.comp hAf)
  have hWs := ((hW.comp hAf).comp hAf).comp hAf
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (delimit (firstFrame (X s)) ++
        (delimit (firstFrame (afterFrame (X s))) ++ firstFrame (X s)))
        (firstFrame (afterFrame (X s))) :=
    (polyPair (polyPack hN (polyPack hEx hN)) hEx).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hK0 : IsPolyTime fun s => !decide (decodeNat (afterFrame (afterFrame (X s))) = 0) := by
    have h := polyNotB
      (polyNatEq hKx (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
    have h0 : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
    simpa only [h0, Function.comp_apply] using h
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hgc hK0) (polyNotB (polyNatLt hN hKx)))
    (polyAllF hArc hEx hAw)) (polyAllF hEdge hAw hEx)) (polyNatLt hcw hN))
    (polyFrameCountEq hN hUw))
    (polyChainToRaw (P := fun _ a b => decide (decodeNat a < decodeNat b)) hLt
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hUw hN))
    (polyAll2 hEntry (polyPack hAw (polyPack hKx hcw)) hUw hWs)

/-! ### Membership -/

/-- **ORIENTED RADIUS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem orientedRadius_mem_NP :
    orientedRadiusDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable OrientedDiameterInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list polyDecodable_nat)))))
  refine mem_NP_of_check (P := fun i => WellFormed i ∧ OrientedRadiusFeasible i) (fun x => ?_)
    (check := check) (R := checkRaw) (fun hx hw => checkRaw_eq hx hw) hinst hcert
    (fun hX hW => polyCheckRaw hX hW) (Polynomial.C 400 * (Polynomial.X + 1) ^ 3)
    (fun _ _ h => check_sound h) fun x i hx hP => ?_
  · unfold orientedRadiusDec
    cases bitDecode (α := OrientedDiameterInstance) x <;> simp
  · obtain ⟨c, hc, hb⟩ := check_complete hP.1 hP.2
    exact ⟨c, hc, by simpa using length_certificate_le hx hb⟩

end MetaMathlibExt.Complexity.NPComplete.OrientedRadius
