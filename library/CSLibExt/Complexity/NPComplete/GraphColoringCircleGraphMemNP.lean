/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Basic

/-!
# GRAPH K-COLORABILITY of circle graphs belongs to NP

The instance supplies the chords in vertex order. The certificate lists one color per chord.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

theorem circleGraph_def (C : List (ℕ × ℕ)) :
    circleGraph C = SimpleGraph.fromRel fun j k =>
      C[j].1 < C[k].1 ∧ C[k].1 < C[j].2 ∧ C[j].2 < C[k].2 := by
  rw [circleGraph]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph

open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph circleGraph_def)

/-- An instance: the chords, one per vertex, each given by its endpoints `(a, b)`, and the
number of colors `K`. -/
abbrev GraphColoringCircleGraphInstance := List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: every chord has endpoints `a < b`, all endpoints of all
chords are distinct, and `0 < K ≤ |V|`. -/
def WellFormed (i : GraphColoringCircleGraphInstance) : Prop :=
  (∀ c ∈ i.1, c.1 < c.2) ∧ (i.1.flatMap fun c => [c.1, c.2]).Nodup ∧ 0 < i.2 ∧ i.2 ≤ i.1.length

/-- The circle graph of the chords has a proper coloring with at most `K` colors. -/
def GraphColoringCircleGraphFeasible (i : GraphColoringCircleGraphInstance) : Prop :=
  (circleGraph i.1).Colorable i.2

open Classical in
/-- GRAPH K-COLORABILITY of circle graphs as a decision problem over bitstrings. -/
noncomputable def graphColoringCircleGraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringCircleGraphInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoringCircleGraphFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

theorem graphColoringCircleGraphDec_iff (x : List Bool) :
    graphColoringCircleGraphDec x = true ↔ ∃ i : GraphColoringCircleGraphInstance,
      bitDecode x = some i ∧ (∀ c ∈ i.1, c.1 < c.2) ∧
        (i.1.flatMap fun c => [c.1, c.2]).Nodup ∧ 0 < i.2 ∧ i.2 ≤ i.1.length ∧
        (circleGraph i.1).Colorable i.2 := by
  cases hx : bitDecode (α := GraphColoringCircleGraphInstance) x <;>
    simp only [graphColoringCircleGraphDec, hx, decide_eq_true_eq] <;>
    simp [WellFormed, GraphColoringCircleGraphFeasible, and_assoc]

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)

/-! ### Projecting the two endpoint streams -/

private def Projects (f : ℕ × ℕ → ℕ) (F : Bits → Bits) : Prop :=
  ∀ {x : Bits} {C : List (ℕ × ℕ)}, bitDecode x = some C → bitDecode (F x) = some (C.map f)

private theorem project {Q : Type} [Finite Q] (step : Q → Bool → Q × Bits)
    (finish : Q → Bits) (init : Q) (f : ℕ × ℕ → ℕ)
    (hf : ∀ (p : Bits) (a : ℕ × ℕ), bitDecode p = some a →
      bitDecode (StreamScan.scan step finish init p) = some (f a)) :
    ∃ F, IsPolyTime F ∧ Projects f F := by
  refine ⟨_, FrameMap.polyFrameMap step finish init, ?_⟩
  intro x C h
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some C at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hp, FrameMap.frameMap_frames]
  change (undelimitBlocks (ps.map (delimit ∘ StreamScan.scan step finish init)).flatten).bind
    (List.mapM bitDecode) = some (C.map f)
  rw [← List.map_map (f := StreamScan.scan step finish init) (g := delimit),
    undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).imp hf

private theorem ends_iff {F G : Bits → Bits} (hf : Projects Prod.fst F)
    (hg : Projects Prod.snd G) {x : Bits} {C : List (ℕ × ℕ)} (hx : bitDecode x = some C) :
    nodupRaw true (F x ++ G x) = true ↔ (C.flatMap fun c => [c.1, c.2]).Nodup := by
  have hd : bitDecode (F x ++ G x) = some (C.map Prod.fst ++ C.map Prod.snd) := by
    have h₁ := hf hx
    have h₂ := hg hx
    rw [decode_list_nat] at h₁ h₂ ⊢
    obtain ⟨ps, hp, ep⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨qs, hq, eq⟩ := Option.map_eq_some_iff.mp h₂
    rw [blocks_decode_sound hp, blocks_decode_sound hq, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit, Option.map_some, List.map_append, ep, eq]
  rw [nodupRaw_nat hd, decide_eq_true_iff]
  simpa only [← List.map_eq_flatMap] using
    (List.map_append_flatMap_perm C Prod.fst (fun c => [c.2])).nodup_iff

/-! ### Checking a coloring -/

private def compatible (p : ℕ × ℕ) (a : ℕ) (q : ℕ × ℕ) (b : ℕ) : Bool :=
  !(decide (p.1 < q.1) && decide (q.1 < p.2) && decide (p.2 < q.2) && decide (a = b))

private def proper (C : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  C.length = A.length ∧ ∀ r ∈ C.zip A, ∀ s ∈ C.zip A,
    (r.1.1 < s.1.1 ∧ s.1.1 < r.1.2 ∧ r.1.2 < s.1.2) → r.2 ≠ s.2

private theorem sound {C : List (ℕ × ℕ)} {A : List ℕ} {K : ℕ} (hb : ∀ a ∈ A, a < K)
    (hp : proper C A) : (circleGraph C).Colorable K := by
  obtain ⟨hl, hp⟩ := hp
  let col (i : Fin C.length) : Fin K :=
    ⟨A[i.val]'(hl ▸ i.isLt), hb _ (List.getElem_mem _)⟩
  have hm (i : Fin C.length) : (C[i], (col i).val) ∈ C.zip A := by
    have hi : i.val < (C.zip A).length := by simp [← hl]
    have h := List.getElem_mem hi
    rw [List.getElem_zip] at h
    exact h
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro i j hij he
  rw [circleGraph_def, SimpleGraph.fromRel_adj] at hij
  rcases hij.2 with h | h
  · exact hp _ (hm i) _ (hm j) h (congrArg Fin.val he)
  · exact hp _ (hm j) _ (hm i) h (congrArg Fin.val he.symm)

private theorem complete {C : List (ℕ × ℕ)} {K : ℕ} (c : (circleGraph C).Coloring (Fin K)) :
    ∃ A : List ℕ, (∀ a ∈ A, a < K) ∧ proper C A := by
  let A := List.ofFn fun i => (c i).val
  refine ⟨A, ?_, by simp [A], ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (c i).isLt
  · have index (r) (hr : r ∈ C.zip A) : ∃ i : Fin C.length, r = (C[i], (c i).val) := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have hi' : i < C.length := by simpa [A] using hi
      exact ⟨⟨i, hi'⟩, by simp [List.getElem_zip, A]⟩
    intro r hr s hs
    obtain ⟨i, rfl⟩ := index r hr
    obtain ⟨j, rfl⟩ := index s hs
    intro h he
    apply c.valid _ (Fin.ext he)
    rw [circleGraph_def, SimpleGraph.fromRel_adj]
    exact ⟨fun hij => (ne_of_lt h.1) (congrArg (fun k : Fin C.length => C[k].1) hij), Or.inl h⟩

/-! ### Raw framed checks -/

private theorem chord_eq {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    (decodeNat (firstFrame p), decodeNat (afterFrame p)) = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private def pairTest (r q b : Bits) : Bool :=
  compatible (decodeNat (firstFrame (firstFrame r)), decodeNat (afterFrame (firstFrame r)))
    (decodeNat (afterFrame r)) (decodeNat (firstFrame q), decodeNat (afterFrame q)) (decodeNat b)

private def rowTest (z p a : Bits) : Bool :=
  all2 pairTest (delimit p ++ a) (firstFrame z) (afterFrame z)

-- Testing every ordered pair covers both orientations of interleaving.
private def pairs (x w : Bits) : Bool := all2 rowTest (delimit x ++ w) x w

private theorem pairs_iff {x w : Bits} {C : List (ℕ × ℕ)} {A : List ℕ}
    (hx : bitDecode x = some C) (hw : bitDecode w = some A) : pairs x w = true ↔ proper C A := by
  have row (p a : Bits) (u : ℕ × ℕ) (v : ℕ) (hp : bitDecode p = some u)
      (ha : bitDecode a = some v) : rowTest (delimit x ++ w) p a =
        (decide (C.length = A.length) && (C.zip A).all fun s => compatible u v s.1 s.2) := by
    rw [rowTest, firstFrame_delimit, afterFrame_delimit]
    refine all2_decode hx hw (Q := compatible u v) ?_
    intro q b y t hq hb
    rw [pairTest, firstFrame_delimit, afterFrame_delimit, chord_eq hp, chord_eq hq,
      (Option.some.inj ha : decodeNat a = v), (Option.some.inj hb : decodeNat b = t)]
  rw [pairs, all2_decode hx hw (Q := fun u v => decide (C.length = A.length) &&
    (C.zip A).all fun s => compatible u v s.1 s.2) row]
  simp only [proper, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff, compatible,
    Bool.not_eq_true', ← Bool.decide_and, decide_eq_false_iff_not]
  grind

private def increasing (_ p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (afterFrame p))

private def below (k a : Bits) : Bool := decide (decodeNat a < decodeNat k)

private def check (F G : Bits → Bits) (x w : Bits) : Bool :=
  let l := firstFrame x
  let k := afterFrame x
  allF increasing k l && nodupRaw true (F l ++ G l) && decide (decodeNat [] < decodeNat k) &&
    (frameLt k l || frameCountEq k l) && allF below k w && pairs l w

private theorem check_iff {F G : Bits → Bits} (hf : Projects Prod.fst F)
    (hg : Projects Prod.snd G) {x w : Bits} {C : List (ℕ × ℕ)} {K : ℕ} {A : List ℕ}
    (hx : bitDecode x = some (C, K)) (hw : bitDecode w = some A) :
    check F G x w = true ↔ WellFormed (C, K) ∧ (∀ a ∈ A, a < K) ∧ proper C A := by
  obtain ⟨hl, hk⟩ := decode_pair_fields hx
  have ek : decodeNat (afterFrame x) = K := Option.some.inj hk
  rw [check, allF_decode hl (Q := fun c => decide (c.1 < c.2)) fun p c hp => by
      rw [increasing, (Prod.mk.inj (chord_eq hp)).1, (Prod.mk.inj (chord_eq hp)).2],
    allF_decode hw (Q := fun a => decide (a < K)) fun p a hp => by
      rw [below, ek, (Option.some.inj hp : decodeNat p = a)],
    frameLt_decode hl, frameCountEq_decode hl, ek]
  simp only [WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_iff,
    ends_iff hf hg hl, pairs_iff hl hw, show decodeNat [] = 0 from rfl]
  grind

private def verify (F G : Bits → Bits) (q : Bits × Bits) : Bool :=
  (bitDecode (α := GraphColoringCircleGraphInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && check F G q.1 q.2

/-! ### Polynomial running time on all bit strings -/

private theorem polyPairs {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => pairs (X s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have p := f.comp f
  have q := g.comp f
  have hpair : IsPolyTime fun s => pairTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (p.comp f) (q.comp f)) (polyNatLt (q.comp f) (p.comp g)))
      (polyNatLt (p.comp g) (q.comp g))) (polyNatEq (f.comp g) (g.comp g)))
  have hrow : IsPolyTime fun s => rowTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hpair (polyPack q (g.comp g)) (f.comp f) (f.comp g)
  exact polyAll2 hrow (polyPack hx hw) hx hw

private theorem polyCheck {F G X W : Bits → Bits} (hf : IsPolyTime F) (hg : IsPolyTime G)
    (hx : IsPolyTime X) (hw : IsPolyTime W) : IsPolyTime fun s => check F G (X s) (W s) := by
  have l := hx.comp polyFirstFrame
  have k := hx.comp polyAfterFrame
  have hi : IsPolyTime fun s => increasing (firstFrame s) (afterFrame s) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hb : IsPolyTime fun s => below (firstFrame s) (afterFrame s) :=
    polyNatLt polyAfterFrame polyFirstFrame
  have h₁ := combine Bool.and (polyAllF hi k l)
    (polyNodupRaw true (StreamScan.polyAppend (l.comp hf) (l.comp hg)))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ (polyNatLt (polyConst []) k))
    (combine Bool.or (polyFrameLt k l) (polyFrameCountEq k l))) (polyAllF hb k hw))
    (polyPairs l hw)

private theorem polyVerify {F G : Bits → Bits} (hf : IsPolyTime F) (hg : IsPolyTime G) :
    IsPolyTime (verify F G) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable GraphColoringCircleGraphInstance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat
  have hc := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hf hg hx hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-- **GRAPH K-COLORABILITY of circle graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphColoringCircleGraph_mem_NP :
    graphColoringCircleGraphDec ∈ Cslib.Complexity.NP := by
  have left (p : Bits) (a : ℕ × ℕ) (h : bitDecode p = some a) :
      bitDecode (firstFrame p) = some a.1 := (decode_pair_fields h).1
  have right (p : Bits) (a : ℕ × ℕ) (h : bitDecode p = some a) :
      bitDecode (afterFrame p) = some a.2 := (decode_pair_fields h).2
  unfold firstFrame at left
  unfold afterFrame at right
  obtain ⟨F, hf, ef⟩ := project _ _ _ Prod.fst left
  obtain ⟨G, hg, eg⟩ := project _ _ _ Prod.snd right
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify F G, polyVerify hf hg, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringCircleGraphInstance) x with
  | none => simp [graphColoringCircleGraphDec, hx, verify]
  | some i =>
    obtain ⟨C, K⟩ := i
    simp only [graphColoringCircleGraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ⟨c⟩⟩
      obtain ⟨A, hb, hp⟩ := complete c
      have hn := decoded_fst_list_length_le hx
      have hk : K ≤ x.length := hw.2.2.2.trans hn
      refine ⟨bitEncode A, ?_, ?_⟩
      · have h := bounded_nat_list_encode_length_le A x.length (hp.1 ▸ hn)
          fun a ha => (hb a ha).trans_le hk
        simpa using h
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff ef eg hx (bitDecode_bitEncode A)).mpr ⟨hw, hb, hp⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨A, ha⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨hw, hb, hp⟩ := (check_iff ef eg hx ha).mp hv.2
      exact ⟨hw, sound hb hp⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph
