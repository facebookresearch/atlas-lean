/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Certificate
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import Mathlib.Data.Fin.Tuple.Basic

/-!
# CHROMATIC NUMBER OF H-FREE GRAPHS belongs to NP

A binary vertex count can be exponentially large. For a pattern on `h` vertices, try the
edge endpoints and the first `2 * x.length + h` labels, discarding out-of-range choices.
If the graph extends past this prefix, at most `2 * x.length` labels in it are endpoints,
so there are enough isolated vertices to replace all images outside the edge list.

The fixed-depth search builds on the tuple idea of `GraphColoringCFourCFiveFreeMemNP`.
Unlike a cycle, `H` may have isolated vertices. As in `ColoringK15TriangleFree`, combine
the exclusion and positivity tests with the unrestricted GRAPH COLORING verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyConst)
open GraphColoring (GraphColoringInstance Graph)

variable {h : ℕ} {x : Bits} {i : GraphColoringInstance}

/-! ### A short list of candidate labels -/

-- At position j emit j itself and both ends of edge j. Extra reads past the edge list are
-- harmless: every candidate is checked against the vertex bound and the actual edge list.
private def candidates (h : ℕ) (x : Bits) : List Bits :=
  (List.range (2 * x.length + h)).flatMap fun j =>
    let e := frameAt (encodeNat j) (firstFrame (afterFrame x))
    [encodeNat j, firstFrame e, afterFrame e]

private theorem polyCandidates (h : ℕ) :
    IsPolyTime fun x => (candidates h x).flatMap delimit := by
  simp only [candidates, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply polyFlatMapRange
  · convert polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C h) using 2 with x
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X]
  · have hj := polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
    have hj' : IsPolyTime fun s => encodeNat (firstFrame s).length := by
      convert hj.comp polyFirstFrame using 2 with s
      simpa using (firstFrame_delimit (encodeNat (firstFrame s).length) []).symm
    have he := polyFrameAt hj' (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
    exact polyAppend hj
      (polyPack (he.comp polyFirstFrame) ((he.comp polyAfterFrame).comp polyDelimit))

open Cslib.Complexity.DensestKSubgraph.Internal (endpoints)

private theorem available (hd : bitDecode x = some i) {u : ℕ}
    (hu : u ∈ endpoints i.2.1 ∨ u < 2 * x.length + h) :
    ∃ b ∈ candidates h x, decodeNat b = u := by
  have len : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
  have both (e : ℕ × ℕ) (he : e ∈ i.2.1) (hu : e.1 = u ∨ e.2 = u) :
      ∃ b ∈ candidates h x, decodeNat b = u := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hE := (decode_pair_fields (decode_pair_fields hd).2).1
    have hj' : decodeNat (encodeNat j) < i.2.1.length := by simpa using hj
    have hdj := frameAt_decode hE hj'
    simp only [decode_encodeNat] at hdj
    obtain ⟨ha, hb⟩ := decode_pair_fields hdj
    have hm := List.mem_range.mpr (show j < 2 * x.length + h by omega)
    rcases hu with hu | hu
    · exact ⟨_, List.mem_flatMap.mpr ⟨j, hm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
        (Option.some.inj ha).trans hu⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨j, hm, by simp⟩, (Option.some.inj hb).trans hu⟩
  rcases hu with he | hs
  · simp only [endpoints, Finset.mem_union, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
    · exact both e he (.inl heq)
    · exact both e he (.inr heq)
  · exact ⟨encodeNat u, List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hs, by simp⟩,
      decode_encodeNat _⟩

-- Keep all endpoint images, but relocate the other images injectively into the prefix.
private theorem compress (hd : bitDecode x = some i) {H : SimpleGraph (Fin h)}
    (g : H ↪g Graph i) : ∃ f : H ↪g Graph i,
      ∀ a, (f a).val ∈ endpoints i.2.1 ∨ (f a).val < 2 * x.length + h := by
  by_cases small : i.1 ≤ 2 * x.length + h
  · exact ⟨g, fun a => .inr ((g a).isLt.trans_le small)⟩
  let free := Finset.range (2 * x.length + h) \ endpoints i.2.1
  have bound : (endpoints i.2.1).card ≤ 2 * x.length := by
    have len : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
    refine (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans ?_)
    simp only [List.length_map]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := ↥free) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    rw [Finset.card_range]
    omega)
  have hp (a : Fin h) : (p a).val < 2 * x.length + h ∧ (p a).val ∉ endpoints i.2.1 := by
    have hp' := Finset.mem_sdiff.mp (p a).property
    exact ⟨Finset.mem_range.mp hp'.1, hp'.2⟩
  let f (a : Fin h) : Fin i.1 := if (g a).val ∈ endpoints i.2.1 then g a else
    ⟨(p a).val, (hp a).1.trans (not_le.mp small)⟩
  have inj : Function.Injective f := by
    intro a b hab
    unfold f at hab
    split at hab <;> split at hab
    · exact g.injective hab
    · rename_i ha _
      rw [hab] at ha
      exact ((hp b).2 ha).elim
    · rename_i _ hb
      rw [← hab] at hb
      exact ((hp a).2 hb).elim
    · exact p.injective (Subtype.ext (congrArg Fin.val hab))
  have fixed (a : Fin h) (ha : (g a).val ∈ endpoints i.2.1 ∨ (f a).val ∈ endpoints i.2.1) :
      f a = g a := by
    by_cases he : (g a).val ∈ endpoints i.2.1
    · simp [f, he]
    · simp [f, he, (hp a).2] at ha
  have edge (a b : Fin h) : ((f a).val, (f b).val) ∈ i.2.1 ↔
      ((g a).val, (g b).val) ∈ i.2.1 := by
    have mem (u v : ℕ) (he : (u, v) ∈ i.2.1) : u ∈ endpoints i.2.1 ∧ v ∈ endpoints i.2.1 := by
      simp only [endpoints, Finset.mem_union, List.mem_toFinset]
      exact ⟨.inl (List.mem_map_of_mem he), .inr (List.mem_map_of_mem he)⟩
    constructor <;> intro he <;> obtain ⟨ha, hb⟩ := mem _ _ he
    · rwa [fixed a (.inr ha), fixed b (.inr hb)] at he
    · rwa [fixed a (.inl ha), fixed b (.inl hb)]
  refine ⟨⟨⟨f, inj⟩, ?_⟩, ?_⟩
  · intro a b
    change (Graph i).Adj (f a) (f b) ↔ H.Adj a b
    rw [← g.map_adj_iff]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      inj.eq_iff, edge]
    exact and_congr (not_congr g.injective.eq_iff.symm) Iff.rfl
  · intro a
    change (f a).val ∈ endpoints i.2.1 ∨ (f a).val < _
    unfold f
    split
    · exact .inl ‹_›
    · exact .inr (hp a).1

/-! ### Polynomial-time search over fixed-length tuples -/

private def someTuple (xs : List Bits) : (k : ℕ) → ((Fin k → Bits) → Bool) → Bool
  | 0, P => P Fin.elim0
  | k + 1, P => xs.any fun a => someTuple xs k fun v => P (Fin.cons a v)

private theorem someTuple_iff (xs : List Bits) (k : ℕ) (P : (Fin k → Bits) → Bool) :
    someTuple xs k P = true ↔ ∃ v, (∀ a, v a ∈ xs) ∧ P v = true := by
  induction k with
  | zero =>
    rw [someTuple]
    exact ⟨fun hp => ⟨Fin.elim0, fun a => a.elim0, hp⟩, fun ⟨v, _, hp⟩ =>
      Subsingleton.elim v (Fin.elim0 : Fin 0 → Bits) ▸ hp⟩
  | succ k ih =>
    simp only [someTuple, List.any_eq_true, ih, Fin.exists_fin_succ_pi, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, and_assoc, exists_and_left]

-- One additional frame holds the previous input. The tail of the new input is the label
-- selected in this iteration, so the inner test can still read every earlier choice.
private theorem polySomeTuple {k : ℕ} {xs : Bits → List Bits}
    (hx : IsPolyTime fun s => (xs s).flatMap delimit) (P : Bits → (Fin k → Bits) → Bool)
    (hp : ∀ c : Bits → Bits, IsPolyTime c → ∀ v : Bits → Fin k → Bits,
      (∀ a, IsPolyTime fun s => v s a) → IsPolyTime fun s => P (c s) (v s)) :
    IsPolyTime fun s => someTuple (xs s) k (P s) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  induction k generalizing xs with
  | zero => exact hp id hid (fun _ => Fin.elim0) (fun a => a.elim0)
  | succ k ih =>
    let body := fun s a => someTuple (xs s) k fun v => P s (Fin.cons a v)
    have hb : IsPolyTime fun t => body (firstFrame t) (afterFrame t) := by
      apply ih (xs := xs ∘ firstFrame) (polyFirstFrame.comp hx)
        (fun t v => P (firstFrame t) (Fin.cons (afterFrame t) v))
      intro c hc v hv
      apply hp (firstFrame ∘ c) (hc.comp polyFirstFrame)
        (fun t => Fin.cons (afterFrame (c t)) (v t))
      exact Fin.forall_fin_succ.mpr ⟨hc.comp polyAfterFrame, hv⟩
    simpa only [anyF, List.flatMap_def, undelimitBlocks_flatten_delimit, id_eq, someTuple, body]
      using polyAnyF (P := body) hb hid hx

private theorem polyAllFixed {α : Type} (l : List α) {P : Bits → α → Bool}
    (hp : ∀ a, IsPolyTime fun s => P s a) : IsPolyTime fun s => l.all (P s) := by
  induction l with
  | nil => exact polyHead (polyConst [true])
  | cons a l ih => exact IsPolyTime.combine Bool.and (hp a) ih

/-! ### Checking an induced embedding on the original input -/

private def arc (x a b : Bits) : Bool :=
  anyF (fun c e => decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame e)))
    (delimit a ++ b) (firstFrame (afterFrame x))

private theorem polyArc {c a b : Bits → Bits} (hc : IsPolyTime c) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => arc (c s) (a s) (b s) := by
  unfold arc
  apply polyAnyF _ (polyPack ha hb) (hc.comp (polyAfterFrame.comp polyFirstFrame))
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem arc_iff (hd : bitDecode x = some i) (a b : Bits) :
    arc x a b = true ↔ (decodeNat a, decodeNat b) ∈ i.2.1 := by
  have he := (decode_pair_fields (decode_pair_fields hd).2).1
  unfold arc
  rw [anyF_decode he (Q := fun e => decide ((decodeNat a, decodeNat b) = e))]
  · simp
  · rintro e ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff]
    simp [show decodeNat (firstFrame e) = u from Option.some.inj hu,
      show decodeNat (afterFrame e) = v from Option.some.inj hv]

open Classical in
private noncomputable def check (H : SimpleGraph (Fin h)) (x : Bits) (v : Fin h → Bits) : Bool :=
  (List.finRange h).all fun a =>
    decide (decodeNat (v a) < decodeNat (firstFrame x)) && (List.finRange h).all fun b =>
      (decide (decodeNat (v a) = decodeNat (v b)) == decide (a = b)) &&
      ((!decide (decodeNat (v a) = decodeNat (v b)) &&
        (arc x (v a) (v b) || arc x (v b) (v a))) == decide (H.Adj a b))

private theorem polyCheck (H : SimpleGraph (Fin h)) (c : Bits → Bits) (hc : IsPolyTime c)
    (v : Bits → Fin h → Bits) (hv : ∀ a, IsPolyTime fun s => v s a) :
    IsPolyTime fun s => check H (c s) (v s) := by
  classical
  unfold check
  refine polyAllFixed _ fun a => IsPolyTime.combine Bool.and
    (polyNatLt (hv a) (hc.comp polyFirstFrame)) (polyAllFixed _ fun b => ?_)
  have eq := polyNatEq (hv a) (hv b)
  have adj := IsPolyTime.combine Bool.or (polyArc hc (hv a) (hv b)) (polyArc hc (hv b) (hv a))
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine (· == ·) eq (polyHead (polyConst [decide (a = b)])))
    (IsPolyTime.combine (· == ·) (IsPolyTime.combine Bool.and (polyNotB eq) adj)
      (polyHead (polyConst [decide (H.Adj a b)])))

private theorem check_iff (hd : bitDecode x = some i) (H : SimpleGraph (Fin h))
    (v : Fin h → Bits) : check H x v = true ↔
      ∃ g : H ↪g Graph i, ∀ a, decodeNat (v a) = (g a).val := by
  have hn : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hd).1
  have eq (b : Bool) (p : Prop) [Decidable p] : b = decide p ↔ (b = true ↔ p) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const, hn, Bool.and_eq_true,
    beq_iff_eq, eq, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.or_eq_true, arc_iff hd]
  constructor
  · intro hv
    let g (a : Fin h) : Fin i.1 := ⟨decodeNat (v a), (hv a).1⟩
    refine ⟨⟨⟨g, fun a b he => ((hv a).2 b).1.mp (congrArg Fin.val he)⟩, ?_⟩, fun _ => rfl⟩
    intro a b
    change (Graph i).Adj (g a) (g b) ↔ _
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, g, ne_eq,
      Fin.mk.injEq] using ((hv a).2 b).2
  · rintro ⟨g, hg⟩ a
    rw [hg a]
    refine ⟨(g a).isLt, fun b => ?_⟩
    rw [hg b]
    refine ⟨Fin.val_inj.trans g.injective.eq_iff, ?_⟩
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.val_inj] using (g.map_adj_iff (v := a) (w := b))

private theorem someTuple_check (hd : bitDecode x = some i) (H : SimpleGraph (Fin h)) :
    someTuple (candidates h x) h (check H x) = true ↔ H.IsIndContained (Graph i) := by
  rw [someTuple_iff]
  constructor
  · rintro ⟨v, -, hv⟩
    exact ⟨((check_iff hd H v).mp hv).choose⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf⟩ := compress hd g
    choose v hv he using fun a => available hd (hf a)
    exact ⟨v, hv, (check_iff hd H v).mpr ⟨f, he⟩⟩

private noncomputable def restriction (H : SimpleGraph (Fin h)) (x : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame (afterFrame x))) && !someTuple (candidates h x) h (check H x)

-- Membership holds for the whole family of languages, without either exclusion on H.
private theorem range_subset_NP (h : ℕ) :
    Set.range (@chromaticNumberHFreeGraphsDec h) ⊆ Cslib.Complexity.NP := by
  classical
  rintro _ ⟨H, rfl⟩
  have pos := polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame)
  have test : IsPolyTime (restriction H) := IsPolyTime.combine Bool.and pos
    (polyNotB (polySomeTuple (polyCandidates h) (check H) (polyCheck H)))
  obtain ⟨p, R, hR, spec⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, _, polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp test), fun x => ?_⟩
  simp only [Function.comp_apply, Bool.and_eq_true, ← and_assoc, exists_and_right, ← spec]
  unfold chromaticNumberHFreeGraphsDec GraphColoring.graphColoringDec restriction
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).2
    rw [decide_eq_true_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, WellFormed, Bool.not_eq_true',
      ← Bool.not_eq_true, someTuple_check hd, hk]
    tauto

/-- **CHROMATIC NUMBER OF `H`-FREE GRAPHS belongs to NP for every graph `H` that is not an induced
subgraph of `P₄` or of `P₁ + P₃`.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chromaticNumberHFreeGraphs_mem_NP {h : ℕ} (H : SimpleGraph (Fin h))
    (hP₄ : ¬ H.IsIndContained (SimpleGraph.pathGraph 4))
    (hP₁P₃ : ¬ H.IsIndContained (SimpleGraph.pathGraph 1 ⊕g SimpleGraph.pathGraph 3)) :
    chromaticNumberHFreeGraphsDec H ∈ Cslib.Complexity.NP := by
  -- Restrict the family to the NP-complete side of the dichotomy.
  let hard := {G : SimpleGraph (Fin h) | ¬ G.IsIndContained (SimpleGraph.pathGraph 4) ∧
    ¬ G.IsIndContained (SimpleGraph.pathGraph 1 ⊕g SimpleGraph.pathGraph 3)}
  have sub := (Set.image_subset_range chromaticNumberHFreeGraphsDec hard).trans (range_subset_NP h)
  exact sub ⟨H, ⟨hP₄, hP₁P₃⟩, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
