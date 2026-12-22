/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# BICLIQUE EDGE COVER belongs to NP

Group the listed edges into at most `K` lists, allowing overlaps. A group generates a biclique
exactly when the left endpoint of each member and the right endpoint of each member form a
listed edge. This includes pairing a member with itself. We can use at most `|E|` groups, each
a sublist of `E`, even when the vertex counts and the budget are large binary numbers.

The verifier compares decoded coordinates even for noncanonical binary payloads. To detect
duplicates it removes the first edge repeatedly, stopping if that edge occurs again. A group
uses at most twice the combined encoded length of the two vertex projections of `E`, giving
a quadratic bound on the certificate length.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Groups := List (List (ℕ × ℕ))

private def Covers (i : BicliqueEdgeCoverInstance) (gs : Groups) : Prop :=
  gs.length ≤ i.2.2.2 ∧
  (∀ g ∈ gs, ∀ e ∈ g, ∀ f ∈ g, (e.1, f.2) ∈ i.2.2.1) ∧
  ∀ e ∈ i.2.2.1, ∃ g ∈ gs, e ∈ g

private theorem feasible_of_covers {i : BicliqueEdgeCoverInstance} {gs : Groups}
    (hw : WellFormed i) (h : Covers i gs) : BicliqueEdgeCoverFeasible i := by
  obtain ⟨hk, hcross, hcover⟩ := h
  let sides := fun g : List (ℕ × ℕ) => (g.map Prod.fst, g.map Prod.snd)
  refine ⟨gs.map sides, by simpa using hk, ?_, fun e he => ?_⟩
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    constructor
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hw.2 e (hcross g hg e he e he)).1
    · intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (hw.2 e (hcross g hg e he e he)).2
  · obtain ⟨g, hg, heg⟩ := hcover e he
    refine ⟨sides g, List.mem_map_of_mem hg, List.mem_map_of_mem heg, List.mem_map_of_mem heg, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hcross g hg x hx y hy

/-- Use singletons if the budget allows. Otherwise discard any proposed sides which do not
form a biclique, and list just the edges lying between the remaining pairs of sides. -/
private theorem short_cover {i : BicliqueEdgeCoverInstance} (h : BicliqueEdgeCoverFeasible i) :
    ∃ gs : Groups, Covers i gs ∧ gs.length ≤ i.2.2.1.length ∧
      ∀ g ∈ gs, g.Sublist i.2.2.1 := by
  classical
  obtain ⟨L, R, E, K⟩ := i
  obtain ⟨bs, hb, -, hc⟩ := h
  dsimp only [Covers] at hb hc ⊢
  by_cases hK : E.length ≤ K
  · refine ⟨E.map (fun e => [e]), ⟨by simpa, ?_, ?_⟩, by simp, ?_⟩
    · intro g hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      simpa using he
    · exact fun e he => ⟨[e], List.mem_map_of_mem (f := fun e => [e]) he, by simp⟩
    · intro g hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact List.singleton_sublist.mpr he
  let good := fun p : List ℕ × List ℕ => ∀ a ∈ p.1, ∀ b ∈ p.2, (a, b) ∈ E
  let group := fun p : List ℕ × List ℕ => E.filter fun e => decide (e.1 ∈ p.1 ∧ e.2 ∈ p.2)
  let valid := bs.filter fun p => decide (good p)
  have hlen : (valid.map group).length ≤ K := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hb
  refine ⟨valid.map group, ⟨hlen, ?_, ?_⟩, hlen.trans (by omega), ?_⟩
  · intro g hg e he f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    have hv : good p := of_decide_eq_true (List.mem_filter.mp hp).2
    exact hv e.1 (of_decide_eq_true (List.mem_filter.mp he).2).1 f.2
      (of_decide_eq_true (List.mem_filter.mp hf).2).2
  · intro e he
    obtain ⟨p, hp, ha, hb', hv⟩ := hc e he
    have hp' : p ∈ valid := List.mem_filter.mpr ⟨hp, decide_eq_true hv⟩
    exact ⟨group p, List.mem_map_of_mem hp', List.mem_filter.mpr ⟨he, decide_eq_true ⟨ha, hb'⟩⟩⟩
  · intro g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact List.filter_sublist

/-! ### Reading edge lists -/

private def ends (u : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame u), decodeNat (afterFrame u))

private theorem ends_eq {u : List Bool} {e : ℕ × ℕ} (hu : bitDecode u = some e) : ends u = e :=
  Prod.ext (Option.some.inj (decode_pair_fields hu).1) (Option.some.inj (decode_pair_fields hu).2)

private def hasEdge (y q : List Bool) : Bool :=
  anyF (fun a b => decide (ends a = ends b)) q y

private theorem hasEdge_eq {y : List Bool} {E : List (ℕ × ℕ)} (hy : bitDecode y = some E)
    (q : List Bool) : hasEdge y q = decide (ends q ∈ E) := by
  unfold hasEdge
  rw [anyF_decode (P := fun a b => decide (ends a = ends b)) (c := q) hy
    (Q := fun e => decide (ends q = e)) (fun _ _ h => by rw [ends_eq h])]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp

private theorem polyHasEdge {Y Q : List Bool → List Bool} (hy : IsPolyTime Y)
    (hq : IsPolyTime Q) : IsPolyTime fun s => hasEdge (Y s) (Q s) := by
  apply polyAnyF (P := fun a b => decide (ends a = ends b)) _ hq hy
  simp only [ends, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

-- The first suffix whose leading edge occurs again is a nonempty fixed point.
private def peel (y : List Bool) : List Bool :=
  if hasEdge (afterFrame y) (firstFrame y) then y else afterFrame y

private def uniqueEdges (y : List Bool) : Bool :=
  (peel^[(bitEncode y).length + 1] y).isEmpty

private theorem uniqueEdges_iff {y : List Bool} {E : List (ℕ × ℕ)} (hy : bitDecode y = some E) :
    uniqueEdges y = true ↔ E.Nodup := by
  suffices ∀ k : ℕ, y.length ≤ k → ((peel^[k] y).isEmpty = true ↔ E.Nodup) from
    this ((bitEncode y).length + 1) (by rw [length_bitEncode_bits]; omega)
  intro k
  induction k generalizing y E with
  | zero =>
    intro h
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    change some [] = some E at hy
    cases Option.some.inj hy
    simp
  | succ k ih =>
    intro h
    by_cases hz : y = []
    · subst y
      rw [Function.iterate_succ_apply]
      exact ih hy (Nat.zero_le _)
    cases hd : undelimit y with
    | none => exact (by rw [decode_list_none_of_undelimit_none hz hd] at hy; contradiction)
    | some pair =>
      obtain ⟨p, r⟩ := pair
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hd
      rw [decode_list_delimit] at hy
      obtain ⟨e, hp, ht⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨es, hr, rfl⟩ := Option.map_eq_some_iff.mp ht
      have hmem : hasEdge r p = decide (e ∈ es) := by rw [hasEdge_eq hr, ends_eq hp]
      by_cases hm : e ∈ es
      · have stuck : peel (delimit p ++ r) = delimit p ++ r := by simp [peel, hmem, hm]
        rw [Function.iterate_fixed stuck]
        simpa [hm] using hz
      · have step : peel (delimit p ++ r) = r := by simp [peel, hmem, hm]
        have hlen : r.length ≤ k := by
          simp only [List.length_append, length_delimit] at h
          omega
        rw [Function.iterate_succ_apply, step, ih hr hlen, List.nodup_cons]
        simp [hm]

private theorem polyUniqueEdges : IsPolyTime uniqueEdges := by
  have hp : IsPolyTime peel := polyIte (polyHasEdge polyAfterFrame polyFirstFrame)
    (show IsPolyTime (id : List Bool → List Bool) from ⟨Turing.idComputableInPolyTime bitEncode⟩)
    polyAfterFrame
  have bound (y : List Bool) : (bitEncode (peel y)).length ≤ (bitEncode y).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    apply Nat.mul_le_mul_left
    unfold peel
    split
    · exact le_rfl
    · exact length_afterFrame_le _
  exact (hp.iterate 0 bound).comp polyIsEmpty

/-! ### Raw verifier -/

private def inRange (x e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame (afterFrame x)))

-- The context of the inner loop packs the edge list and a left endpoint.
private def cross (c f : List Bool) : Bool :=
  hasEdge (firstFrame c) (delimit (afterFrame c) ++ afterFrame f)

private def row (c e : List Bool) : Bool :=
  allF cross (delimit (firstFrame c) ++ firstFrame e) (afterFrame c)

private def rectangle (E g : List Bool) : Bool := allF row (delimit E ++ g) g

private def covered (w e : List Bool) : Bool := anyF (fun a g => hasEdge g a) e w

private def check (x w : List Bool) : Bool :=
  let r := afterFrame (afterFrame x)
  let E := firstFrame r
  (uniqueEdges E && allF inRange x E) &&
    (!frameLt (afterFrame r) w && (allF rectangle E w && allF covered w E))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BicliqueEdgeCoverInstance) q.1).isSome &&
    (bitDecode (α := Groups) q.2).isSome && check q.1 q.2

private theorem allF_iff {α : Type} [BitstringEncoding α] {as : List α} {x c : List Bool}
    {P : List Bool → List Bool → Bool} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode hx (Q := fun a => decide (Q a)) fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans decide_eq_true_iff.symm)]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem rectangle_iff {y z : List Bool} {E g : List (ℕ × ℕ)}
    (hy : bitDecode y = some E) (hz : bitDecode z = some g) :
    rectangle y z = true ↔ ∀ e ∈ g, ∀ f ∈ g, (e.1, f.2) ∈ E := by
  apply allF_iff hz
  intro u e hu
  simp only [row, firstFrame_delimit, afterFrame_delimit]
  apply allF_iff hz
  intro v f hv
  have ha : decodeNat (firstFrame u) = e.1 := congrArg Prod.fst (ends_eq hu)
  have hb : decodeNat (afterFrame v) = f.2 := congrArg Prod.snd (ends_eq hv)
  simp only [cross, firstFrame_delimit, afterFrame_delimit, hasEdge_eq hy, ends,
    ha, hb, decide_eq_true_eq]

private theorem covered_iff {w u : List Bool} {gs : Groups} {e : ℕ × ℕ}
    (hw : bitDecode w = some gs) (hu : bitDecode u = some e) :
    covered w u = true ↔ ∃ g ∈ gs, e ∈ g := by
  rw [covered, anyF_decode (P := fun a g => hasEdge g a) (c := u) hw
    (Q := fun g => decide (ends u ∈ g)) fun _ _ hg => hasEdge_eq hg u]
  simp only [List.any_eq_true, ends_eq hu, decide_eq_true_eq]

private theorem check_iff {x w : List Bool} {i : BicliqueEdgeCoverInstance} {gs : Groups}
    (hx : bitDecode x = some i) (hw : bitDecode w = some gs) :
    check x w = true ↔ WellFormed i ∧ Covers i gs := by
  obtain ⟨L, R, E, K⟩ := i
  obtain ⟨hL, hr⟩ := decode_pair_fields hx
  obtain ⟨hR, hr'⟩ := decode_pair_fields hr
  obtain ⟨hE, hK⟩ := decode_pair_fields hr'
  simp only [check, Bool.and_eq_true, uniqueEdges_iff hE,
    Bool.not_eq_true', frameLt_decode hw, Option.some.inj hK, decide_eq_false_iff_not,
    not_lt, WellFormed, Covers]
  refine and_congr (and_congr Iff.rfl (allF_iff hE ?_)) (and_congr Iff.rfl
    (and_congr (allF_iff hw fun _ _ hg => rectangle_iff hE hg)
      (allF_iff hE fun _ _ he => covered_iff hw he)))
  intro u e hu
  obtain ⟨ha, hb⟩ := decode_pair_fields hu
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hL,
    Option.some.inj hR, Option.some.inj ha, Option.some.inj hb]

/-! ### Polynomial time and certificate length -/

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hrange : IsPolyTime fun s => inRange (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (A.comp F) (F.comp F)) (polyNatLt (A.comp A) ((F.comp A).comp F))
  have hcross : IsPolyTime fun s => cross (firstFrame s) (afterFrame s) :=
    polyHasEdge (F.comp F) (polyPack (F.comp A) (A.comp A))
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF hcross (polyPack (F.comp F) (A.comp F)) (F.comp A)
  have hrect : IsPolyTime fun s => rectangle (firstFrame s) (afterFrame s) :=
    polyAllF hrow (polyPack F A) A
  have hcover : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun a g => hasEdge g a) (polyHasEdge A F) A F
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := F.comp hu
  have W := A.comp hu
  have T := (X.comp A).comp A
  have E := T.comp F
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable BicliqueEdgeCoverInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (inst _ X) (polyDecodable_list edges _ W))
    (combine Bool.and (combine Bool.and (E.comp polyUniqueEdges) (polyAllF hrange X E))
      (combine Bool.and (polyNotB (polyFrameLt (T.comp A) W))
        (combine Bool.and (polyAllF hrect E W) (polyAllF hcover W E))))
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, check]

-- Compare the cost of writing each retained pair with the cost of the corresponding
-- entries in the two projected streams, including all framing bits.
private theorem group_bound {g E : List (ℕ × ℕ)} (h : g.Sublist E) :
    (bitEncode g).length ≤ 2 * ((bitEncode (E.map Prod.fst)).length +
      (bitEncode (E.map Prod.snd)).length) := by
  have cons_len {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
      (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
    change (delimit (bitEncode a) ++ bitEncode l).length = _
    rw [List.length_append, length_delimit]
  induction h with
  | slnil => exact Nat.zero_le _
  | cons e _ ih =>
    rw [List.map_cons, List.map_cons, cons_len, cons_len e.2]
    omega
  | cons_cons e _ ih =>
    simp only [List.map_cons, cons_len, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem length_groups {x : List Bool} {i : BicliqueEdgeCoverInstance}
    (hx : bitDecode x = some i) {gs : Groups} (hl : gs.length ≤ i.2.2.1.length)
    (hs : ∀ g ∈ gs, g.Sublist i.2.2.1) : (bitEncode gs).length ≤ 17 * (x.length + 1) ^ 2 := by
  obtain ⟨_, tail⟩ := decode_pair_fields hx
  obtain ⟨_, rest⟩ := decode_pair_fields tail
  obtain ⟨he, _⟩ := decode_pair_fields rest
  have heLen : (firstFrame (afterFrame (afterFrame x))).length ≤ x.length := by
    have := length_frames (afterFrame (afterFrame x))
    have := length_afterFrame_le (afterFrame x)
    have := length_afterFrame_le x
    omega
  have hg (g : List (ℕ × ℕ)) (h : g.Sublist i.2.2.1) : (bitEncode g).length ≤ 8 * x.length := by
    refine (group_bound h).trans ((Nat.mul_le_mul_left 2
      (ListNatPair.projection_length_le he)).trans ?_)
    omega
  have total : (bitEncode gs).length ≤ gs.length * (16 * x.length + 1) := by
    clear hl
    induction gs with
    | nil => exact Nat.zero_le _
    | cons g gs ih =>
      have head := hg g (hs g List.mem_cons_self)
      have tailBound := ih fun e h => hs e (List.mem_cons_of_mem _ h)
      change (delimit (bitEncode g) ++ bitEncode gs).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul gs.length]
      omega
  have n := hl.trans ((decoded_list_length_le he).trans heLen)
  exact total.trans ((Nat.mul_le_mul_right _ n).trans (by nlinarith))

/-- **BICLIQUE EDGE COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bicliqueEdgeCover_mem_NP :
    bicliqueEdgeCoverDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 17 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BicliqueEdgeCoverInstance) x with
  | none => simp [bicliqueEdgeCoverDec, hx, verify]
  | some i =>
    simp only [bicliqueEdgeCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨gs, hc, hl, hs⟩ := short_cover hf
      refine ⟨bitEncode gs, ?_, ?_⟩
      · simpa using length_groups hx hl hs
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff hx (bitDecode_bitEncode gs)).mpr ⟨hw, hc⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨gs, hg⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨hw, hc⟩ := (check_iff hx hg).mp hv.2
      exact ⟨hw, feasible_of_covers hw hc⟩

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
