/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MonochromaticTriangleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# MONOCHROMATIC TRIANGLE belongs to NP

The certificate gives two lists of directed edges. Each input edge must appear in both directions
in at least one list. In each list, a path `a → b → c` forbids the shortcut `a → c`. This tests
only listed edges, even when the binary vertex count is large. Extra edges and overlaps are
harmless: keep the input edges covered by the first list and give all remaining edges to the
second. Conversely, list both orientations of each edge in its assigned color.

A GRAPH COLORING certificate for `(n, E, n)` checks well-formedness, since every graph on `Fin n`
is `n`-colorable. The remaining checks use polynomial-time loops over frames and compare decoded
numbers, so they also work on noncanonical input strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (gcInst decode_gcInst inListRaw pairEqRaw_eq)

private abbrev Arcs := List (ℕ × ℕ)

private def Both (L : Arcs) (a b : ℕ) : Prop := (a, b) ∈ L ∧ (b, a) ∈ L

private def NoShortcut (L : Arcs) : Prop :=
  ∀ e ∈ L, ∀ f ∈ L, e.2 = f.1 → (e.1, f.2) ∉ L

private def Covers (E R B : Arcs) : Prop :=
  ∀ e ∈ E, Both R e.1 e.2 ∨ Both B e.1 e.2

private theorem free_of_noShortcut {n : ℕ} {G : SimpleGraph (Fin n)} {L : Arcs}
    (h : NoShortcut L) (hG : ∀ u v, G.Adj u v → (u.val, v.val) ∈ L) : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact h _ (hG a b hab) _ (hG b c hbc) rfl (hG a c hac)

private theorem feasible_of_cover {i : MonochromaticTriangleInstance} {R B : Arcs}
    (hc : Covers i.2 R B) (hr : NoShortcut R) (hb : NoShortcut B) :
    MonochromaticTriangleFeasible i := by
  let H : SimpleGraph (Fin i.1) :=
    { Adj := fun a b => (Graph i).Adj a b ∧ Both R a.val b.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H, fun _ _ h => h.1, free_of_noShortcut hr (fun _ _ h => h.2.1),
    free_of_noShortcut hb ?_⟩
  rintro u v ⟨huv, hn⟩
  rcases huv.2 with h | h
  · exact ((hc _ h).resolve_left (fun hr' => hn ⟨huv, hr'⟩)).1
  · exact ((hc _ h).resolve_left (fun hr' => hn ⟨huv, hr'.symm⟩)).2

/-- Retain both orientations of the listed edges that belong to `H`. -/
private noncomputable def arcs {n : ℕ} (E : Arcs) (H : SimpleGraph (Fin n)) : Arcs := by
  classical
  exact (E.flatMap fun e => [e, e.swap]).filter fun e =>
    decide (∃ u v, H.Adj u v ∧ (u.val, v.val) = e)

private theorem arcs_both {n : ℕ} {E : Arcs} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (he : (u.val, v.val) ∈ E) (ha : H.Adj u v) : Both (arcs E H) u.val v.val := by
  simp only [Both, arcs, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  exact ⟨⟨⟨_, he, by simp⟩, u, v, ha, rfl⟩, ⟨⟨_, he, by simp⟩, v, u, ha.symm, rfl⟩⟩

private theorem arcs_noShortcut {n : ℕ} (E : Arcs) {H : SimpleGraph (Fin n)}
    (hf : H.CliqueFree 3) : NoShortcut (arcs E H) := by
  simp only [NoShortcut, arcs, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨-, a, b, hab, rfl⟩ _ ⟨-, b', c, hbc, rfl⟩ h ⟨-, a', c', hac, he⟩
  obtain rfl : b = b' := Fin.ext h
  obtain rfl : a' = a := Fin.ext (Prod.mk.inj he).1
  obtain rfl : c' = c := Fin.ext (Prod.mk.inj he).2
  exact hf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private theorem arcs_cover {i : MonochromaticTriangleInstance} (hw : WellFormed i)
    (H : SimpleGraph (Fin i.1)) : Covers i.2 (arcs i.2 H) (arcs i.2 (Graph i \ H)) := by
  rintro ⟨a, b⟩ he
  obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
  let u : Fin i.1 := ⟨a, ha⟩
  let v : Fin i.1 := ⟨b, hb⟩
  by_cases h : H.Adj u v
  · exact Or.inl (arcs_both he h)
  · have hg : (Graph i).Adj u v := ⟨fun e => hne (congrArg Fin.val e), Or.inl he⟩
    exact Or.inr (arcs_both (u := u) (v := v) he ⟨hg, h⟩)

/-! ### Checks on bit strings -/

private def bothRaw (L e : List Bool) : Bool :=
  inListRaw L e && inListRaw L (delimit (afterFrame e) ++ firstFrame e)

private def coverRaw (c e : List Bool) : Bool :=
  bothRaw (firstFrame c) e || bothRaw (afterFrame c) e

/-- The context packs the list and the first arc. The second arc must not close a shortcut. -/
private def stepRaw (c f : List Bool) : Bool :=
  !(decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame f)) &&
    inListRaw (firstFrame c) (delimit (firstFrame (afterFrame c)) ++ afterFrame f))

private def rowRaw (L e : List Bool) : Bool := allF stepRaw (delimit L ++ e) L

private def verify (q : List Bool × List Bool) : Bool :=
  let E := afterFrame q.1
  let c := afterFrame q.2
  (bitDecode (α := MonochromaticTriangleInstance) q.1).isSome &&
    GraphColoring.Verification.gcCheck (gcInst (firstFrame q.1) E) (firstFrame q.2) &&
    (bitDecode (α := Arcs × Arcs) c).isSome && allF coverRaw c E &&
    allF rowRaw (firstFrame c) (firstFrame c) && allF rowRaw (afterFrame c) (afterFrame c)

private theorem allF_iff {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Prop} {c x : List Bool} {xs : List α} (hx : bitDecode x = some xs)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode hx (Q := fun a => decide (Q a)) fun b a ha => by
    rw [Bool.eq_iff_iff, h b a ha, decide_eq_true_eq]]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem inListRaw_iff {l e : List Bool} {L : Arcs} {p : ℕ × ℕ}
    (hl : bitDecode l = some L) (he : bitDecode e = some p) :
    inListRaw l e = true ↔ p ∈ L := by
  rw [inListRaw, anyF_decode hl (Q := fun q => decide (p = q)) fun _ _ h => pairEqRaw_eq he h]
  simp [List.any_eq_true]

private theorem bothRaw_iff {l e : List Bool} {L : Arcs} {p : ℕ × ℕ}
    (hl : bitDecode l = some L) (he : bitDecode e = some p) :
    bothRaw l e = true ↔ Both L p.1 p.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  have hs : bitDecode (delimit (afterFrame e) ++ firstFrame e) = some (p.2, p.1) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hb, ha, Option.map_some]
  rw [bothRaw, Bool.and_eq_true, inListRaw_iff hl he, inListRaw_iff hl hs]
  rfl

private theorem coverRaw_iff {e c : List Bool} {E R B : Arcs} (he : bitDecode e = some E)
    (hc : bitDecode c = some (R, B)) : allF coverRaw c e = true ↔ Covers E R B := by
  obtain ⟨hr, hb⟩ := decode_pair_fields hc
  unfold Covers
  apply allF_iff he
  intro b a ha
  rw [coverRaw, Bool.or_eq_true, bothRaw_iff hr ha, bothRaw_iff hb ha]

private theorem rows_iff {l : List Bool} {L : Arcs} (hl : bitDecode l = some L) :
    allF rowRaw l l = true ↔ NoShortcut L := by
  unfold NoShortcut
  apply allF_iff hl
  intro e p hp
  unfold rowRaw
  apply allF_iff hl
  intro f q hq
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  obtain ⟨h₃, h₄⟩ := decode_pair_fields hq
  have hs : bitDecode (delimit (firstFrame e) ++ afterFrame f) = some (p.1, q.2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, h₁, h₄, Option.map_some]
  simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, inListRaw_iff hl hs, decide_eq_true_eq,
    Option.some.inj h₂, Option.some.inj h₃, not_and]

/-! ### Polynomial time -/

private theorem polyInList {l e : List Bool → List Bool} (hl : IsPolyTime l) (he : IsPolyTime e) :
    IsPolyTime fun s => inListRaw (l s) (e s) := by
  apply polyAnyF _ he hl
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyBoth {l e : List Bool → List Bool} (hl : IsPolyTime l) (he : IsPolyTime e) :
    IsPolyTime fun s => bothRaw (l s) (e s) :=
  combine Bool.and (polyInList hl he)
    (polyInList hl (polyPack (he.comp polyAfterFrame) (he.comp polyFirstFrame)))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hStep : IsPolyTime fun s => stepRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq ((f.comp a).comp a) (a.comp f))
      (polyInList (f.comp f) (polyPack ((f.comp a).comp f) (a.comp a))))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hStep (polyPack f a) f
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyBoth (f.comp f) a) (polyBoth (f.comp a) a)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have n := x.comp f
  have e := x.comp a
  have c := w.comp a
  have r := c.comp f
  have b := c.comp a
  have hL : PolyDecodable Arcs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hg := StreamScan.polyAppend (StreamScan.polyAppend (n.comp StreamScan.polyDelimit)
    (e.comp StreamScan.polyDelimit)) n
  have hgc := (StreamScan.polyPair hg (w.comp f)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hInput := combine Bool.and (polyDecodable_prod polyDecodable_nat hL _ x) hgc
  have hLists := combine Bool.and hInput (polyDecodable_prod hL hL _ c)
  have h := combine Bool.and (combine Bool.and (combine Bool.and hLists (polyAllF hCover c e))
    (polyAllF hRow r r)) (polyAllF hRow b b)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨s, t⟩ => ?_
  have he : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, gcInst]

/-! ### Size of the certificate -/

private theorem arcs_length {n : ℕ} (E : Arcs) (H : SimpleGraph (Fin n)) :
    (bitEncode (arcs E H)).length ≤
      3 * ((bitEncode (E.map Prod.fst)).length + (bitEncode (E.map Prod.snd)).length) := by
  classical
  rw [GraphColoring.Verification.encoded_pairs_length]
  unfold arcs
  induction E with
  | nil => simp
  | cons p E ih =>
    change _ ≤ 3 * ((delimit (encodeNat p.1) ++ bitEncode (E.map Prod.fst)).length +
      (delimit (encodeNat p.2) ++ bitEncode (E.map Prod.snd)).length)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
    split_ifs <;>
      simp only [List.map_cons, List.sum_cons, Prod.fst_swap, Prod.snd_swap, List.length_append,
        length_delimit, BinaryNatEncoding.length_encodeNat] <;> omega

private theorem short {x g : List Bool} {i : MonochromaticTriangleInstance}
    (hx : bitDecode x = some i) (H : SimpleGraph (Fin i.1))
    (hg : g.length ≤ GraphColoring.Verification.witnessBound.eval
      (gcInst (firstFrame x) (afterFrame x)).length) :
    (delimit g ++ bitEncode (arcs i.2 H, arcs i.2 (Graph i \ H))).length ≤
      (Polynomial.C 160 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hp := ListNatPair.projection_length_le (decode_pair_fields hx).2
  have hr := arcs_length i.2 H
  have hb := arcs_length i.2 (Graph i \ H)
  have ha := length_afterFrame_le x
  have hi : (gcInst (firstFrame x) (afterFrame x)).length ≤ 2 * x.length := by
    obtain ⟨n, E, rfl, -, -⟩ := decoded_pair_parts hx
    simp only [firstFrame_delimit, afterFrame_delimit, gcInst, List.length_append, length_delimit]
    omega
  rw [GraphColoring.Verification.eval_witnessBound] at hg
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hi 1) 2
  change (delimit g ++ (delimit (bitEncode (arcs i.2 H)) ++
    bitEncode (arcs i.2 (Graph i \ H)))).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **MONOCHROMATIC TRIANGLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem monochromaticTriangle_mem_NP :
    monochromaticTriangleDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 160 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MonochromaticTriangleInstance) x with
  | none => simp [monochromaticTriangleDec, hx, verify]
  | some i =>
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    have hd := decode_gcInst (firstFrame x) _ he
    rw [Option.some.inj hn] at hd
    simp only [monochromaticTriangleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, H, -, hr, hb⟩
      have hgc : GraphColoring.graphColoringDec (gcInst (firstFrame x) (afterFrame x)) = true := by
        simp only [GraphColoring.graphColoringDec, hd, decide_eq_true_eq]
        refine ⟨hw, ?_⟩
        simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (i.1, i.2, i.1)).colorable_of_fintype
      obtain ⟨g, hg, hpass⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp hgc
      let c := (arcs i.2 H, arcs i.2 (Graph i \ H))
      have hc := bitDecode_bitEncode c
      obtain ⟨hR, hB⟩ := decode_pair_fields hc
      refine ⟨delimit g ++ bitEncode c, short hx H hg, ?_⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hc, Option.isSome_some,
        hpass, Bool.true_and, Bool.and_eq_true]
      exact ⟨⟨(coverRaw_iff he hc).mpr (arcs_cover hw H), (rows_iff hR).mpr (arcs_noShortcut _ hr)⟩,
        (rows_iff hB).mpr (arcs_noShortcut _ hb)⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨hg, hc⟩, hcov⟩, hr⟩, hb⟩ := hv
      obtain ⟨⟨R, B⟩, hRB⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hR, hB⟩ := decode_pair_fields hRB
      refine ⟨?_, feasible_of_cover ((coverRaw_iff he hRB).mp hcov) ((rows_iff hR).mp hr)
        ((rows_iff hB).mp hb)⟩
      unfold GraphColoring.Verification.gcCheck at hg
      rw [hd] at hg
      cases hs : bitDecode (α := Arcs) (firstFrame w) with
      | none => simp [hs] at hg
      | some cs =>
        rw [hs] at hg
        exact (GraphColoring.Verification.sound (n := i.1) (K := i.1) (es := i.2) (cs := cs) hg).1

end MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle
