/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import MathlibExt.Computability.TuringMachine.Composition

/-!
# BALANCED CONNECTED PARTITION belongs to NP

This module proves `balancedConnectedPartition_mem_NP`: BALANCED CONNECTED PARTITION belongs to NP.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
  (MaximumWeightConnectedSubgraphInstance Certificate)

/-! ### The instance as MAXIMUM WEIGHT CONNECTED SUBGRAPH -/

-- The instance of MAXIMUM WEIGHT CONNECTED SUBGRAPH with the same graph, the weights `w(v) - 0`
-- and the bound `b - 0`.
private def mwInstance (i : BalancedConnectedPartitionInstance) (b : ℕ) :
    MaximumWeightConnectedSubgraphInstance :=
  (i.1, i.2.1, i.2.2.1.map fun w => (w, 0), (b, 0))

-- One step of the map that frames a raw payload: each bit `b` becomes `true, b`.
private def pairStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b])

-- The raw weights `(w, 0)` of raw weights `w`: each frame `p` becomes the frame `delimit p`, the
-- raw pair `(w, 0)`.
private def pairFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap pairStep (fun _ => [false]) ()

-- The raw bound `K` of a raw instance `x`.
private def boundRaw (x : List Bool) : List Bool := afterFrame (afterFrame (afterFrame x))

-- The raw weights `(w(v), 0)` and the raw bound `c` that follow the vertex count and the edge
-- list in the raw instance of MAXIMUM WEIGHT CONNECTED SUBGRAPH of a raw instance `x`.
private def weightsRaw (c x : List Bool) : List Bool :=
  delimit (pairFrames (firstFrame (afterFrame (afterFrame x)))) ++ delimit c

-- The raw instance of MAXIMUM WEIGHT CONNECTED SUBGRAPH of a raw instance `x`, with the raw
-- bound `c`.
private def mwRaw (c x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ weightsRaw c x)

private theorem scan_pairStep : ∀ p : List Bool,
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan pairStep (fun _ => [false]) () p =
      delimit p
  | [] => rfl
  | b :: p => congrArg (fun t => true :: b :: t) (scan_pairStep p)

-- A list encoded frame by frame decodes frame by frame.
private theorem decode_flatten {α : Type} [BitstringEncoding α] (bs : List (List Bool)) :
    bitDecode (α := List α) (bs.map delimit).flatten = bs.mapM bitDecode := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

private theorem decode_pairFrames {p : List Bool} {W : List ℕ}
    (h : bitDecode (α := List ℕ) p = some W) :
    bitDecode (α := List (ℕ × ℕ)) (pairFrames p) = some (W.map fun w => (w, 0)) := by
  obtain ⟨bs, rfl, hf⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h
  clear h
  rw [pairFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
  simp only [scan_pairStep]
  rw [show (bs.map fun p => delimit (delimit p)) = (bs.map delimit).map delimit by simp,
    decode_flatten]
  induction hf with
  | nil => rfl
  | @cons b w bs W hb _ ih =>
    have hw : decodeNat b = w := Option.some.inj hb
    have hu : undelimit (delimit b) = some (b, []) := by simpa using undelimit_delimit b []
    have hpair : bitDecode (α := ℕ × ℕ) (delimit b) = some (w, 0) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hu, ← hw]
      rfl
    simp [List.mapM_cons, hpair, ih]

-- The fields of a decoded instance.
private theorem fields {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {W : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (n, E, W, K)) :
    decodeNat (firstFrame x) = n ∧
      bitDecode (α := List (ℕ × ℕ)) (firstFrame (afterFrame x)) = some E ∧
      bitDecode (α := List ℕ) (firstFrame (afterFrame (afterFrame x))) = some W ∧
      decodeNat (boundRaw x) = K := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hr⟩ := decode_pair_fields hr
  obtain ⟨hW, hK⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hn, hE, hW, Option.some.inj hK⟩

private theorem decode_mwRaw {x : List Bool} {i : BalancedConnectedPartitionInstance}
    (hx : bitDecode x = some i) (c : List Bool) :
    bitDecode (α := MaximumWeightConnectedSubgraphInstance) (mwRaw c x) =
      some (mwInstance i (decodeNat c)) := by
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨hn, hE, hW, -⟩ := fields hx
  have hnat : ∀ p : List Bool, bitDecode (α := ℕ) p = some (decodeNat p) := fun _ => rfl
  have hc : undelimit (delimit c) = some (c, []) := by simpa using undelimit_delimit c []
  have h0 : decodeNat [] = 0 := rfl
  simp only [mwRaw, weightsRaw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, hc, Option.bind_some, hnat, hn, hE, decode_pairFrames hW, h0,
    Option.map_some, mwInstance]

private theorem mw_weight (i : BalancedConnectedPartitionInstance) (b : ℕ) (v : Fin i.1) :
    MaximumWeightConnectedSubgraph.weight (mwInstance i b) v = (weight i v : ℤ) := by
  simp only [MaximumWeightConnectedSubgraph.weight, mwInstance, weight,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases i.2.2.1[(v : ℕ)]? <;> simp

private theorem mw_sum (i : BalancedConnectedPartitionInstance) (b : ℕ) (S : Finset (Fin i.1)) :
    ∑ v ∈ S, MaximumWeightConnectedSubgraph.weight (mwInstance i b) v =
      ((∑ v ∈ S, weight i v : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => mw_weight i b v

private theorem mw_bound (i : BalancedConnectedPartitionInstance) (b : ℕ) :
    MaximumWeightConnectedSubgraph.bound (mwInstance i b) = b := by
  simp [MaximumWeightConnectedSubgraph.bound, mwInstance]


/-! ### The checks on the certificate lists -/

-- The first fields of the entries `e` and `f`, their vertices, decode to the same natural.
private def sameVertex (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame f))

-- No entry of the raw list `c` has the vertex of the entry `e`.
private def apart (c e : List Bool) : Bool := !anyF sameVertex e c

private theorem apart_decode {c₁ c₂ : List Bool} {C₁ C₂ : Certificate}
    (h₁ : bitDecode c₁ = some C₁) (h₂ : bitDecode c₂ = some C₂) :
    allF apart c₂ c₁ = C₁.all fun e => !C₂.any fun f => decide (e.1 = f.1) := by
  refine allF_decode h₁ fun b e hb => ?_
  simp only [apart]
  congr 1
  refine anyF_decode h₂ fun b' f hb' => ?_
  simp only [sameVertex, Option.some.inj (decode_pair_fields hb).1,
    Option.some.inj (decode_pair_fields hb').1]

private theorem decode_append {c₁ c₂ : List Bool} {C₁ C₂ : Certificate}
    (h₁ : bitDecode c₁ = some C₁) (h₂ : bitDecode c₂ = some C₂) :
    bitDecode (α := Certificate) (c₁ ++ c₂) = some (C₁ ++ C₂) := by
  obtain ⟨bs₁, rfl, -⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h₁
  obtain ⟨bs₂, rfl, -⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h₂
  rw [decode_flatten] at h₁ h₂
  rw [← List.flatten_append, ← List.map_append, decode_flatten, List.mapM_append, h₁, h₂]
  rfl

/-! ### The verifier -/

-- The verifier on a raw instance `q.1` and a raw certificate
-- `q.2 = delimit w₁ ++ (delimit w₂ ++ w₃)`. An instance `(n, E, W, K)` is read as the MAXIMUM
-- WEIGHT CONNECTED SUBGRAPH instance `(n, E, W', (K, 0))`, where `W'` lists the weights
-- `(w(v), 0)`, and also with the bound `(0, 0)`. Each of `w₁`, `w₂` and `w₃` is a certificate of
-- the public verifier `MaximumWeightConnectedSubgraph.verify`: `w₁` lists a vertex set `S` whose
-- induced subgraph is connected and weighs at least `K`, `w₂` a vertex set `T` with the same
-- properties, and `w₃` a vertex set inducing a connected subgraph with the bound `0`. The verifier
-- also checks that the instance decodes, that `K` is positive, that the third set has `n` entries,
-- so that it is the whole vertex set and the graph is connected, and that the first two sets have
-- `n` entries together and no common vertex, so that `T` is the complement of `S`.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BalancedConnectedPartitionInstance) q.1).isSome && !(boundRaw q.1).isEmpty &&
    MaximumWeightConnectedSubgraph.verify (mwRaw (boundRaw q.1) q.1, firstFrame q.2) &&
    MaximumWeightConnectedSubgraph.verify (mwRaw (boundRaw q.1) q.1, firstFrame (afterFrame q.2)) &&
    MaximumWeightConnectedSubgraph.verify (mwRaw [] q.1, afterFrame (afterFrame q.2)) &&
    frameCountEq (firstFrame q.1) (afterFrame (afterFrame (afterFrame q.2))) &&
    frameCountEq (firstFrame q.1)
      (afterFrame (firstFrame q.2) ++ afterFrame (firstFrame (afterFrame q.2))) &&
    allF apart (afterFrame (firstFrame (afterFrame q.2))) (afterFrame (firstFrame q.2))

private theorem polyMwRaw {c x : List Bool → List Bool} (hc : IsPolyTime c)
    (hx : IsPolyTime x) : IsPolyTime fun s => mwRaw (c s) (x s) := by
  have hweights : IsPolyTime fun s => weightsRaw (c s) (x s) :=
    polyPack ((((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame).comp
        (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
      (hc.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
  exact polyPack (hx.comp polyFirstFrame)
    (polyPack ((hx.comp polyAfterFrame).comp polyFirstFrame) hweights)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s) := hF.comp hu
  have hW : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s) := hA.comp hu
  have hB : IsPolyTime fun s => boundRaw
      (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s)) :=
    ((hX.comp hA).comp hA).comp hA
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable BalancedConnectedPartitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hMW := MaximumWeightConnectedSubgraph.polyVerify
  have h₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyMwRaw hB hX)
    (hW.comp hF)).comp hMW
  have h₂ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyMwRaw hB hX)
    ((hW.comp hA).comp hF)).comp hMW
  have h₃ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyMwRaw (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hX)
    ((hW.comp hA).comp hA)).comp hMW
  have hc₃ := polyFrameCountEq (hX.comp hF) (((hW.comp hA).comp hA).comp hA)
  have hcount := polyFrameCountEq (hX.comp hF)
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend ((hW.comp hF).comp hA)
      (((hW.comp hA).comp hF).comp hA))
  have hSame : IsPolyTime fun s => sameVertex (firstFrame s) (afterFrame s) :=
    polyNatEq (hF.comp hF) (hA.comp hF)
  have hApart : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF hSame hA hF)
  have hdisj := polyAllF hApart (((hW.comp hA).comp hF).comp hA) ((hW.comp hF).comp hA)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
      (polyNotB (hB.comp polyIsEmpty))) h₁) h₂) h₃) hc₃) hcount) hdisj
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The three sets -/

-- The edge list part of well-formedness, shared by the two problems.
private def EdgesOk (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private theorem mw_wellFormed {n : ℕ} {E : List (ℕ × ℕ)} {W : List ℕ} {K : ℕ} (b : ℕ) :
    MaximumWeightConnectedSubgraph.WellFormed (mwInstance (n, E, W, K) b) ↔
      EdgesOk n E ∧ W.length = n := by
  simp [MaximumWeightConnectedSubgraph.WellFormed, mwInstance, EdgesOk]

-- A passing certificate of MAXIMUM WEIGHT CONNECTED SUBGRAPH on the instance read with the raw
-- bound `c` lists a vertex set `S` inducing a connected subgraph of weight at least the bound.
private theorem mw_sound {x c w : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {W : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (n, E, W, K))
    (h : MaximumWeightConnectedSubgraph.verify (mwRaw c x, w) = true) :
    ∃ (S : Finset (Fin n)) (C : Certificate), (EdgesOk n E ∧ W.length = n) ∧
      ((Graph (n, E, W, K)).induce (S : Set (Fin n))).Connected ∧
      decodeNat c ≤ ∑ v ∈ S, weight (n, E, W, K) v ∧ bitDecode (afterFrame w) = some C ∧
      C.length = S.card ∧ S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
  obtain ⟨i, S, C, hxi, hw, hconn, hsum, hC, hlen, hS⟩ :=
    MaximumWeightConnectedSubgraph.verify_sound h
  rw [decode_mwRaw hx] at hxi
  obtain rfl := Option.some.inj hxi
  rw [mw_bound] at hsum
  refine ⟨S, C, (mw_wellFormed _).1 hw, hconn, ?_, hC, hlen, hS⟩
  exact_mod_cast hsum.trans_eq (mw_sum (n, E, W, K) _ S)

-- A vertex set `S` inducing a connected subgraph of weight at least the bound read from the raw
-- bound `c` has a passing certificate of MAXIMUM WEIGHT CONNECTED SUBGRAPH listing it.
private theorem mw_complete {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {W : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (n, E, W, K)) (hE : EdgesOk n E) (hW : W.length = n)
    (c : List Bool) {S : Finset (Fin n)}
    (hconn : ((Graph (n, E, W, K)).induce (S : Set (Fin n))).Connected)
    (hsum : decodeNat c ≤ ∑ v ∈ S, weight (n, E, W, K) v) :
    ∃ (w : List Bool) (C : Certificate), w.length ≤ 300 * ((mwRaw c x).length + 1) ^ 2 ∧
      MaximumWeightConnectedSubgraph.verify (mwRaw c x, w) = true ∧
      bitDecode (afterFrame w) = some C ∧ C.length = S.card ∧
      S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
  have hsum' : MaximumWeightConnectedSubgraph.bound (mwInstance (n, E, W, K) (decodeNat c)) ≤
      ∑ v ∈ S, MaximumWeightConnectedSubgraph.weight (mwInstance (n, E, W, K) (decodeNat c)) v := by
    rw [mw_bound]
    exact (Nat.cast_le.mpr hsum).trans_eq (mw_sum (n, E, W, K) _ S).symm
  exact MaximumWeightConnectedSubgraph.verify_complete (decode_mwRaw hx c)
    ((mw_wellFormed _).2 ⟨hE, hW⟩) hconn hsum'

-- A certificate listing the vertex set `S` lists exactly the values of `S`.
private theorem mem_of_listed {n : ℕ} {S : Finset (Fin n)} {C : Certificate}
    (hS : S.map Fin.valEmbedding = (C.map Prod.fst).toFinset) (v : Fin n) :
    v ∈ S ↔ ∃ e ∈ C, e.1 = v := by
  have h : Fin.valEmbedding v ∈ S.map Fin.valEmbedding ↔
      Fin.valEmbedding v ∈ (C.map Prod.fst).toFinset := by
    rw [hS]
  rw [Finset.mem_map' Fin.valEmbedding, List.mem_toFinset, List.mem_map] at h
  simpa using h

/-! ### Soundness -/

-- A passing certificate gives a balanced connected partition `(S, V \ S)` of a well-formed
-- instance: the two halves `S` and `T = V \ S` and the connected whole vertex set.
private theorem sound {x w : List Bool} (hv : verify (x, w) = true) :
    balancedConnectedPartitionDec x = true := by
  classical
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hxd, hK⟩, h₁⟩, h₂⟩, h₃⟩, hc₃⟩, hcount⟩, hdisj⟩ := hv
  obtain ⟨⟨n, E, W, K⟩, hx⟩ := Option.isSome_iff_exists.1 hxd
  obtain ⟨hn, -, -, hKv⟩ := fields hx
  obtain ⟨S₁, C₁, ⟨hE, hW⟩, hconn₁, hsum₁, hC₁, hlen₁, hS₁⟩ := mw_sound hx h₁
  obtain ⟨S₂, C₂, -, hconn₂, hsum₂, hC₂, hlen₂, hS₂⟩ := mw_sound hx h₂
  obtain ⟨S₃, C₃, -, hconn₃, -, hC₃, hlen₃, -⟩ := mw_sound hx h₃
  rw [hKv] at hsum₁ hsum₂
  have hKpos : 0 < K := by
    rw [← hKv]
    exact Nat.pos_of_ne_zero fun h0 => hK ((decodeNat_eq_zero_iff _).mp h0)
  -- The third set has `n` vertices, so it is the whole vertex set and the graph is connected.
  rw [frameCountEq_decode hC₃, hn, decide_eq_true_eq] at hc₃
  have hS₃ : S₃ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← hlen₃, hc₃, Fintype.card_fin])
  subst hS₃
  have hconn : (Graph (n, E, W, K)).Connected := by
    rw [Finset.coe_univ] at hconn₃
    exact (SimpleGraph.induceUnivIso _).connected_iff.mp hconn₃
  -- The first two sets are disjoint and have `n` vertices together, so they are complements.
  rw [apart_decode hC₁ hC₂, List.all_eq_true] at hdisj
  have hdisj' : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨e, he, hev⟩ := (mem_of_listed hS₁ v).1 hv₁
    obtain ⟨f, hf, hfv⟩ := (mem_of_listed hS₂ v).1 hv₂
    have h := hdisj e he
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
    exact h f hf (hev.trans hfv.symm)
  rw [frameCountEq_decode (decode_append hC₁ hC₂), hn, decide_eq_true_eq,
    List.length_append, hlen₁, hlen₂] at hcount
  have hunion : S₁ ∪ S₂ = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hdisj', hcount, Fintype.card_fin])
  have hcompl : S₂ = S₁ᶜ := by
    ext v
    rw [Finset.mem_compl]
    constructor
    · intro hv h₁v
      exact Finset.disjoint_left.mp hdisj' h₁v hv
    · intro hv
      have h := Finset.mem_univ v
      rw [← hunion, Finset.mem_union] at h
      exact h.resolve_left hv
  subst hcompl
  have hne : ∀ S : Finset (Fin n), K ≤ ∑ v ∈ S, weight (n, E, W, K) v → S.Nonempty := by
    intro S hS
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hS
    omega
  simp only [balancedConnectedPartitionDec, hx, decide_eq_true_eq]
  exact ⟨⟨hE, hconn, hW, hKpos⟩, S₁, hne _ hsum₁, hne _ hsum₂, hconn₁, hconn₂,
    le_min hsum₁ hsum₂⟩

/-! ### Completeness -/

private theorem length_pairFrames {p : List Bool} {W : List ℕ}
    (h : bitDecode (α := List ℕ) p = some W) : (pairFrames p).length ≤ 3 * p.length := by
  obtain ⟨bs, rfl, -⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h
  clear h
  rw [pairFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
  simp only [scan_pairStep]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at ih ⊢
    omega

private theorem length_mwRaw {x c : List Bool} {i : BalancedConnectedPartitionInstance}
    (hx : bitDecode x = some i) (hc : c.length ≤ x.length) :
    (mwRaw c x).length ≤ 6 * x.length + 4 := by
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨-, -, hW, -⟩ := fields hx
  have hp := length_pairFrames hW
  have f₁ := length_frames x
  have f₂ := length_frames (afterFrame x)
  have f₃ := length_frames (afterFrame (afterFrame x))
  simp only [mwRaw, weightsRaw, List.length_append, length_delimit]
  omega

-- For a yes-instance `x` with a balanced connected partition `(S, V \ S)`, the two halves give the
-- first two parts of a certificate and the whole vertex set, connected since the graph is, gives
-- the third, in a certificate of at most `60000 (|x| + 1)²` bits.
private theorem complete {x : List Bool} {i : BalancedConnectedPartitionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : BalancedConnectedPartitionFeasible i) :
    ∃ w : List Bool, w.length ≤ 60000 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨hn, -, -, hKv⟩ := fields hx
  obtain ⟨hE, hconn, hWn, hKpos⟩ := hw
  obtain ⟨S, -, -, hc₁, hc₂, hmin⟩ := hf
  rw [le_min_iff] at hmin
  obtain ⟨w₁, C₁, hl₁, hv₁, hC₁, hlen₁, hS₁⟩ :=
    mw_complete hx hE hWn (boundRaw x) hc₁ (by rw [hKv]; exact hmin.1)
  obtain ⟨w₂, C₂, hl₂, hv₂, hC₂, hlen₂, hS₂⟩ :=
    mw_complete hx hE hWn (boundRaw x) hc₂ (by rw [hKv]; exact hmin.2)
  have hconn₃ : ((Graph (n, E, W, K)).induce
      ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected := by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hconn
  obtain ⟨w₃, C₃, hl₃, hv₃, hC₃, hlen₃, -⟩ :=
    mw_complete hx hE hWn [] hconn₃ (Nat.zero_le _)
  refine ⟨delimit w₁ ++ (delimit w₂ ++ w₃), ?_, ?_⟩
  · have hb : (boundRaw x).length ≤ x.length := by
      have f₁ := length_afterFrame_le x
      have f₂ := length_afterFrame_le (afterFrame x)
      have f₃ := length_afterFrame_le (afterFrame (afterFrame x))
      simp only [boundRaw]
      omega
    have hm₁ := length_mwRaw hx hb
    have hm₃ := length_mwRaw (c := []) hx (Nat.zero_le _)
    have hsq : 300 * ((mwRaw (boundRaw x) x).length + 1) ^ 2 ≤ 300 * (6 * x.length + 5) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hsq₃ : 300 * ((mwRaw [] x).length + 1) ^ 2 ≤ 300 * (6 * x.length + 5) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    simp only [List.length_append, length_delimit]
    nlinarith
  · have hdec : (bitDecode (α := BalancedConnectedPartitionInstance) x).isSome = true := by
      rw [hx]
      rfl
    have hK : (boundRaw x).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h0
      rw [h0] at hKv
      exact absurd hKv.symm (Nat.ne_of_gt hKpos)
    have hc₃ : frameCountEq (firstFrame x) (afterFrame w₃) = true := by
      rw [frameCountEq_decode hC₃, hn, hlen₃]
      simp
    have hcard : S.card + Sᶜ.card = n := by
      simp
    have hcount : frameCountEq (firstFrame x) (afterFrame w₁ ++ afterFrame w₂) = true := by
      rw [frameCountEq_decode (decode_append hC₁ hC₂), hn, List.length_append, hlen₁, hlen₂]
      exact decide_eq_true hcard
    have hdisj : allF apart (afterFrame w₂) (afterFrame w₁) = true := by
      rw [apart_decode hC₁ hC₂, List.all_eq_true]
      intro e he
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      intro f hf hef
      obtain ⟨v, hv, hve⟩ :=
        (Finset.mem_map.mp (hS₁ ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he)))
      obtain ⟨u, hu, hue⟩ :=
        (Finset.mem_map.mp (hS₂ ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hf)))
      have huv : u = v := Fin.ext (by
        simp only [Fin.valEmbedding_apply] at hve hue
        rw [hue, hve, hef])
      subst huv
      exact Finset.mem_compl.mp hu hv
    simp only [verify, firstFrame_delimit, afterFrame_delimit, hdec, hK, hv₁, hv₂, hv₃, hc₃,
      hcount, hdisj, Bool.not_false, Bool.and_self]

/-- **BALANCED CONNECTED PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem balancedConnectedPartition_mem_NP :
    balancedConnectedPartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60000 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := BalancedConnectedPartitionInstance) x with
    | none => simp [balancedConnectedPartitionDec, hx]
    | some i =>
      simp only [balancedConnectedPartitionDec, hx, decide_eq_true_eq]
      rintro ⟨hw, hf⟩
      obtain ⟨w, hlen, hv⟩ := complete hx hw hf
      exact ⟨w, by simpa using hlen, hv⟩
  · rintro ⟨w, -, hv⟩
    exact sound hv

end MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition
