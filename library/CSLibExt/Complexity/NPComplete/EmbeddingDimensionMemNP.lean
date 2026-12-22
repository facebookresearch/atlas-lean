/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EmbeddingDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn

/-!
# EMBEDDING DIMENSION belongs to NP

The verifier never enumerates a binary bound `K`. When `K ≥ n`, every graph on `Fin n`
embeds: coordinate `u` distinguishes vertex `u` from all others and separates it from its
non-neighbors. Otherwise the certificate lists one ternary word of length `K` per vertex, in
vertex order. Comparing every pair of words tests injectivity and both directions of adjacency.

The certificate also supplies `n` in binary (checked against the unary input) and a GRAPH
COLORING certificate for `n` colors. This checks the simple edge list without restricting the
graph. All comparisons of natural numbers use decoded values, including on noncanonical inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open NesetrilRodlDimension (NesetrilRodlDimensionInstance Graph)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le gcInst)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (polyAppend polyDelimit polyPair polyBlocks unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem host_iff {K : ℕ} {f g : Fin K → Fin 3} :
    (Host K).Adj f g ↔ f ≠ g ∧ ∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1 := by
  rw [Host, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h k => h.elim (· k) (fun t => (t k).symm), Or.inl⟩

/-- A coordinate for each vertex suffices, even with isolated vertices. -/
private theorem feasible_of_le (i : NesetrilRodlDimensionInstance) (h : i.1.length ≤ i.2.2) :
    EmbeddingDimensionFeasible i := by
  classical
  let f : Fin i.1.length → Fin i.2.2 → Fin 3 := fun u k =>
    if hk : k.val < i.1.length then
      if u = ⟨k, hk⟩ then 0 else if (Graph i).Adj u ⟨k, hk⟩ then 1 else 2
    else 0
  have at_u (u v : Fin i.1.length) : f v (u.castLE h) =
      if v = u then 0 else if (Graph i).Adj v u then 1 else 2 := by simp [f]
  have hinj : Function.Injective f := by
    intro u v he
    by_contra huv
    have ht := congrFun he (u.castLE h)
    rw [at_u, at_u, ite_eq_left rfl, ite_eq_right (Ne.symm huv)] at ht
    split at ht <;> contradiction
  refine ⟨⟨⟨f, hinj⟩, fun {u v} => ?_⟩⟩
  change (Host _).Adj (f u) (f v) ↔ _
  rw [host_iff]
  constructor
  · rintro ⟨hne, hc⟩
    have huv := hinj.ne_iff.mp hne
    by_contra ha
    have hv := (hc (v.castLE h)).1
    rw [at_u, at_u, ite_eq_right huv, ite_eq_right ha, ite_eq_left rfl] at hv
    exact absurd hv (by decide)
  · intro ha
    refine ⟨hinj.ne ha.ne, fun k => ?_⟩
    by_cases hk : k.val < i.1.length
    · let w : Fin i.1.length := ⟨k, hk⟩
      change (f u (w.castLE h) : ℕ) ≤ f v (w.castLE h) + 1 ∧
        (f v (w.castLE h) : ℕ) ≤ f u (w.castLE h) + 1
      rw [at_u, at_u]
      by_cases hu : u = w
      · rw [← hu, ite_eq_left rfl, ite_eq_right ha.ne.symm, ite_eq_left ha.symm]; decide
      by_cases hv : v = w
      · rw [← hv, ite_eq_right ha.ne, ite_eq_left ha, ite_eq_left rfl]; decide
      rw [ite_eq_right hu, ite_eq_right hv]
      split <;> split <;> decide
    · simp [f, hk]

private abbrev Row := ℕ × List ℕ
private abbrev Certificate := ℕ × List (ℕ × ℕ) × List Row

private def digits {K : ℕ} (f : Fin K → Fin 3) : List ℕ := List.ofFn fun k => (f k).val

private def paired (p : ℕ → ℕ → Bool) (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && (a.zip b).all fun t => p t.1 t.2

-- On ternary digits only the two opposite endpoints are too far apart.
private def near (x y : ℕ) : Bool :=
  !((decide (x = 0) && decide (y = 2)) || (decide (y = 0) && decide (x = 2)))

private def pairOk (es : List (ℕ × ℕ)) (a b : Row) : Bool :=
  decide (a.1 = b.1) || (!paired (fun x y => decide (x = y)) a.2 b.2 &&
    (paired near a.2 b.2 == es.any fun e =>
      decide (a.1 = e.1) && decide (b.1 = e.2) || decide (b.1 = e.1) && decide (a.1 = e.2)))

private def rowsOk (n K : ℕ) (es : List (ℕ × ℕ)) (rs : List Row) : Bool :=
  decide (rs.length = n) && ascending Prod.fst rs (n, []) &&
    rs.all (fun a => decide (a.2.length = K) && a.2.all fun x => decide (x < 3)) &&
    rs.all fun a => rs.all (pairOk es a)

private def check (i : NesetrilRodlDimensionInstance) (c : Certificate) : Bool :=
  i.1.all id && decide (i.1.length = c.1) && decide (0 < i.2.2) &&
    GraphColoring.Verification.ok c.1 c.1 i.2.1 c.2.1 &&
    (!decide (i.2.2 < c.1) || rowsOk c.1 i.2.2 i.2.1 c.2.2)

private theorem paired_digits {K : ℕ} (p : ℕ → ℕ → Bool) (f g : Fin K → Fin 3) :
    paired p (digits f) (digits g) = true ↔ ∀ k, p (f k) (g k) = true := by
  have h : paired p (digits f) (digits g) = true ↔
      List.Forall₂ (fun a b => p a b = true) (digits f) (digits g) := by
    simp [paired, List.forall₂_iff_zip, Prod.forall]
  rw [h, List.forall₂_iff_get]
  simp [digits, Fin.forall_iff]

private theorem pairOk_iff (i : NesetrilRodlDimensionInstance) {u v : Fin i.1.length}
    (huv : u ≠ v) (f g : Fin i.2.2 → Fin 3) :
    pairOk i.2.1 (u, digits f) (v, digits g) = true ↔
      f ≠ g ∧ ((Host i.2.2).Adj f g ↔ (Graph i).Adj u v) := by
  have he : paired (fun x y => decide (x = y)) (digits f) (digits g) = true ↔ f = g := by
    rw [paired_digits]
    simp only [decide_eq_true_eq, Fin.val_inj, funext_iff]
  have hc : paired near (digits f) (digits g) = true ↔
      ∀ k, (f k : ℕ) ≤ g k + 1 ∧ (g k : ℕ) ≤ f k + 1 := by
    rw [paired_digits]
    refine forall_congr' fun k => ?_
    simp only [near, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_imp,
      decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have hmem (a b : ℕ) : (i.2.1.any fun e =>
      decide (a = e.1) && decide (b = e.2) || decide (b = e.1) && decide (a = e.2)) = true ↔
      (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1 := by
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ← Prod.ext_iff (x := (a, b)), ← Prod.ext_iff (x := (b, a))]
    simp [and_or_left, exists_or]
  simp only [pairOk, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, huv, false_or,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, he, beq_iff_eq, host_iff,
    Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, not_false_eq_true,
    true_and]
  exact and_congr_right fun hn => by rw [Bool.eq_iff_iff, hmem, hc, and_iff_right hn]

private theorem rows_sound (i : NesetrilRodlDimensionInstance) (rs : List Row)
    (h : rowsOk i.1.length i.2.2 i.2.1 rs = true) : EmbeddingDimensionFeasible i := by
  simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, ha⟩, hd⟩, hp⟩ := h
  obtain ⟨-, hs, hb⟩ := ascending_iff.mp ha
  have covers (u : Fin i.1.length) : ∃ f : Fin i.2.2 → Fin 3, (u.val, digits f) ∈ rs := by
    have hu := mem_of_pairwise hs (n := i.1.length) (by simpa using hb) (by simp [hlen]) u.2
    obtain ⟨⟨a, ds⟩, hr, he⟩ := List.mem_map.mp hu
    obtain ⟨hl, hlt⟩ := hd _ hr
    change a = u.val at he
    change ds.length = i.2.2 at hl
    let f : Fin i.2.2 → Fin 3 := fun k =>
      ⟨ds[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩
    have eq : digits f = ds := by
      apply List.ext_getElem <;> simp [digits, f, hl]
    exact ⟨f, by rw [eq, ← he]; exact hr⟩
  choose f hf using covers
  have good {u v : Fin i.1.length} (huv : u ≠ v) :=
    (pairOk_iff i huv (f u) (f v)).mp (hp _ (hf u) _ (hf v))
  refine ⟨⟨⟨f, fun u v he => by_contra fun hne => (good hne).1 he⟩, fun {u v} => ?_⟩⟩
  change (Host _).Adj (f u) (f v) ↔ _
  by_cases he : u = v
  · subst v; simp
  exact (good he).2

private theorem check_sound (i : NesetrilRodlDimensionInstance) (c : Certificate)
    (h : check i c = true) : WellFormed i ∧ EmbeddingDimensionFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, id_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu, hn⟩, hk⟩, hg⟩, hr⟩ := h
  rw [← hn] at hg hr
  refine ⟨⟨hu, (GraphColoring.Verification.sound hg).1, hk⟩, ?_⟩
  by_cases hK : i.2.2 < i.1.length
  · exact rows_sound i _ (by simpa [hK] using hr)
  exact feasible_of_le i (le_of_not_gt hK)

private theorem rows_complete (i : NesetrilRodlDimensionInstance)
    (hf : EmbeddingDimensionFeasible i) :
    ∃ rs : List Row, (!decide (i.2.2 < i.1.length) || rowsOk i.1.length i.2.2 i.2.1 rs) = true ∧
      (bitEncode rs).length ≤ i.1.length * (14 * i.1.length + 3) := by
  by_cases hk : i.2.2 < i.1.length
  · obtain ⟨f⟩ := hf
    let rs : List Row := List.ofFn fun u => (u.val, digits (f u))
    have hl : rs.length = i.1.length := List.length_ofFn
    have keys : rs.map Prod.fst = List.range i.1.length := by
      apply List.ext_getElem <;> simp [rs]
    refine ⟨rs, ?_, ?_⟩
    · rw [Bool.or_eq_true]
      right
      simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hl, ascending_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩, ?_⟩
      · intro he
        rw [he, List.length_nil] at hl
        omega
      · rw [keys]; exact List.pairwise_lt_range
      · intro a ha
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        exact u.2
      · intro a ha
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        refine ⟨List.length_ofFn, fun x hx => ?_⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact (f u j).2
      · intro a ha b hb
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
        by_cases he : u = v
        · simp [pairOk, he]
        exact (pairOk_iff i he (f u) (f v)).mpr ⟨f.injective.ne he, f.map_rel_iff⟩
    · have hrow (a : Row) (ha : a ∈ rs) : (bitEncode a).length ≤ 7 * i.1.length + 1 := by
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
        have hu : u.val.size ≤ i.1.length := Nat.size_le.mpr (u.2.trans Nat.lt_two_pow_self)
        have hd := list_nat_encode_length_le (digits (f u)) 2 (by
          intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact Nat.size_le.mpr (lt_trans (f u j).2 (by decide)))
        rw [digits, List.length_ofFn] at hd
        change (delimit (bitEncode u.val) ++ bitEncode (digits (f u))).length ≤ _
        rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, digits]
        omega
      exact (length_encode_list_le rs hrow).trans (by rw [hl]; apply Nat.mul_le_mul_left; omega)
  · exact ⟨[], by simp [hk], Nat.zero_le _⟩

private theorem check_complete {x : List Bool} {i : NesetrilRodlDimensionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : EmbeddingDimensionFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 50 * (x.length + 1) ^ 2 := by
  have hcol : GraphColoring.GraphColoringFeasible (i.1.length, i.2.1, i.1.length) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1).colorable_of_fintype
  obtain ⟨cs, hc, hlen, hb⟩ := GraphColoring.Verification.complete (K := i.1.length) hw.2.1 hcol
  obtain ⟨rs, hr, hrlen⟩ := rows_complete i hf
  refine ⟨(i.1.length, cs, rs), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, id_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hw.1, trivial⟩, hw.2.2⟩, hc⟩, hr⟩
  have hn := decoded_fst_list_length_le hx
  have he := decoded_middle_list_length_le hx
  have hcLen := GraphColoring.Verification.witness_length_le cs (2 * i.2.1.length) hb
  rw [hlen] at hcLen
  have hs : i.1.length.size ≤ i.1.length := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode i.1.length) ++ (delimit (bitEncode cs) ++ bitEncode rs)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_self_le_mul_self hn, Nat.mul_self_le_mul_self he]

/-! ### Reading and comparing frames -/

-- The context of an edge test packs the two vertex labels.
private def edgeRaw (c e : List Bool) : Bool :=
  let a := decodeNat (firstFrame c)
  let b := decodeNat (afterFrame c)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  decide (a = u) && decide (b = v) || decide (b = u) && decide (a = v)

private def coordsRaw (p : ℕ → ℕ → Bool) (a b : List Bool) : Bool :=
  all2 (fun _ x y => p (decodeNat x) (decodeNat y)) [] (afterFrame a) (afterFrame b)

-- Here the context packs the edges and the first row.
private def pairRaw (c b : List Bool) : Bool :=
  let a := afterFrame c
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    (!coordsRaw (fun x y => decide (x = y)) a b &&
      (coordsRaw near a b == anyF edgeRaw (delimit (firstFrame a) ++ firstFrame b) (firstFrame c)))

private def againstRaw (c a : List Bool) : Bool :=
  allF pairRaw (delimit (firstFrame c) ++ a) (afterFrame c)

private def shapeRaw (k a : List Bool) : Bool :=
  frameCountEq k (afterFrame a) && allF (fun _ d => decide (decodeNat d < 3)) [] (afterFrame a)

-- Appending the sentinel (n, []) to the tail makes the last comparison a strict upper bound.
private def rowsRaw (N K E R : List Bool) : Bool :=
  frameCountEq N R &&
    all2 (fun _ a b => decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))) []
      R (afterFrame R ++ delimit (delimit N)) &&
    allF shapeRaw K R && allF againstRaw (delimit E ++ R) R

private def fieldsRaw (U E K N C R : List Bool) : Bool :=
  allF (fun _ b => b.headD false) [] U && frameCountEq N U && decide (0 < decodeNat K) &&
    GraphColoring.Verification.gcCheck (gcInst N E) C &&
    (!decide (decodeNat K < decodeNat N) || rowsRaw N K E R)

private def raw (x w : List Bool) : Bool :=
  fieldsRaw (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NesetrilRodlDimensionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem coordsRaw_eq (p : ℕ → ℕ → Bool) {a b : List Bool} {r s : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    coordsRaw p a b = paired p r.2 s.2 := by
  apply all2_decode (decode_pair_fields ha).2 (decode_pair_fields hb).2
  intro x y i j hi hj
  simp only [Option.some.inj hi, Option.some.inj hj]

private theorem pairRaw_eq {E a b : List Bool} {es : List (ℕ × ℕ)} {r s : Row}
    (hE : bitDecode E = some es) (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    pairRaw (delimit E ++ a) b = pairOk es r s := by
  have hu := Option.some.inj (decode_pair_fields ha).1
  have hv := Option.some.inj (decode_pair_fields hb).1
  simp only [pairRaw, pairOk, firstFrame_delimit, afterFrame_delimit, hu, hv, coordsRaw_eq _ ha hb]
  congr 3
  apply anyF_decode hE
  intro e t ht
  obtain ⟨hx, hy⟩ := decode_pair_fields ht
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, hu, hv,
    Option.some.inj hx, Option.some.inj hy]

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private theorem rowsRaw_eq {N K E R : List Bool} {es : List (ℕ × ℕ)} {rs : List Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) :
    rowsRaw N K E R = rowsOk (decodeNat N) (decodeNat K) es rs := by
  have hs : bitDecode (α := Row) (delimit N) = some (decodeNat N, []) := by
    rw [← List.append_nil (delimit N), bitDecode_prod_eq, undelimit_delimit]
    rfl
  have hshift : bitDecode (α := List Row) (afterFrame R ++ delimit (delimit N)) =
      some (rs.tail ++ [(decodeNat N, [])]) := by
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hR
    have ht : List.Forall₂ (fun b r => bitDecode (α := Row) b = some r) bs.tail rs.tail := by
      cases List.mapM_eq_some_iff_forall₂.mp hm with
      | nil => exact .nil
      | cons _ h => exact h
    have hframes := List.mapM_eq_some_iff_forall₂.mpr (List.rel_append ht (.cons hs .nil))
    have he : afterFrame R ++ delimit (delimit N) =
        ((bs.tail ++ [delimit N]).map delimit).flatten := by
      rw [blocks_decode_sound hbs]
      cases bs <;> simp
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
    exact hframes
  simp only [rowsRaw, rowsOk, frameCountEq_decode hR]
  congr 1
  · congr 1
    · congr 1
      unfold ascending
      apply all2_decode (Q := fun a b : Row => decide (a.1 < b.1)) hR hshift
      intro a b r s ha hb
      simp only [Option.some.inj (decode_pair_fields ha).1,
        Option.some.inj (decode_pair_fields hb).1]
    · apply allF_decode hR
      intro a r ha
      have hd := (decode_pair_fields ha).2
      rw [shapeRaw, frameCountEq_decode hd]
      congr 1
      apply allF_decode hd
      intro d x hx
      rw [Option.some.inj hx]
  · apply allF_decode hR
    intro a r ha
    simp only [againstRaw, firstFrame_delimit, afterFrame_delimit]
    exact allF_decode hR fun b s hb => pairRaw_eq hE ha hb

private theorem raw_eq {x w : List Bool} {i : NesetrilRodlDimensionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hU, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hN, hCR⟩ := decode_pair_fields hw
  obtain ⟨hC, hR⟩ := decode_pair_fields hCR
  have hu : allF (fun _ b => b.headD false) [] (firstFrame x) = i.1.all id := by
    apply allF_decode hU
    intro b t ht
    rw [bool_eq_of_decode ht]; rfl
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame w) (firstFrame (afterFrame x))) = some (c.1, i.2.1, c.1) := by
    simp only [gcInst, List.append_assoc, bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  simp only [raw, fieldsRaw, check, hu, frameCountEq_decode hU, rowsRaw_eq hE hR,
    GraphColoring.Verification.gcCheck, hg, hC, Option.some.inj hN, Option.some.inj hK]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyPairRaw : IsPolyTime fun t => pairRaw (firstFrame t) (afterFrame t) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have X := A.comp F
  have Y := A.comp A
  have hEdge : IsPolyTime fun t => edgeRaw (firstFrame t) (afterFrame t) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (F.comp F) X) (polyNatEq (F.comp A) Y))
      (combine Bool.and (polyNatEq (F.comp A) X) (polyNatEq (F.comp F) Y))
  have hSame : IsPolyTime fun t => coordsRaw (fun x y => decide (x = y))
      (afterFrame (firstFrame t)) (afterFrame t) :=
    polyAll2 (P := fun _ x y => decide (decodeNat x = decodeNat y))
      (polyNatEq X Y) (polyConst []) ((F.comp A).comp A) Y
  have hNear : IsPolyTime fun t => coordsRaw near (afterFrame (firstFrame t)) (afterFrame t) := by
    apply polyAll2 (P := fun _ x y => near (decodeNat x) (decodeNat y)) _
      (polyConst []) ((F.comp A).comp A) Y
    have z := polyConst []
    have two := polyConst [false, true]
    exact polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq X z) (polyNatEq Y two))
      (combine Bool.and (polyNatEq Y z) (polyNatEq X two)))
  have u := (F.comp A).comp F
  have hAdj := polyAnyF hEdge (polyAppend (u.comp polyDelimit) X) (F.comp F)
  exact combine Bool.or (polyNatEq u X)
    (combine Bool.and (polyNotB hSame) (combine (· == ·) hNear hAdj))

private theorem polyRowsRaw {N K E R : List Bool → List Bool} (hn : IsPolyTime N)
    (hk : IsPolyTime K) (he : IsPolyTime E) (hr : IsPolyTime R) :
    IsPolyTime fun t => rowsRaw (N t) (K t) (E t) (R t) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hShape : IsPolyTime fun t => shapeRaw (firstFrame t) (afterFrame t) :=
    combine Bool.and (polyFrameCountEq F (A.comp A))
      (polyAllF (P := fun _ d => decide (decodeNat d < 3))
        (polyNatLt A (polyConst [true, true])) (polyConst []) (A.comp A))
  have hAsc := polyAll2 (P := fun _ a b =>
      decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)))
    (polyNatLt ((A.comp F).comp F) ((A.comp A).comp F)) (polyConst []) hr
    (polyAppend (hr.comp A) ((hn.comp polyDelimit).comp polyDelimit))
  have hAgainst : IsPolyTime fun t => againstRaw (firstFrame t) (afterFrame t) :=
    polyAllF polyPairRaw (polyAppend ((F.comp F).comp polyDelimit) A) (F.comp A)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq hn hr) hAsc)
    (polyAllF hShape hk hr)) (polyAllF hAgainst (polyAppend (he.comp polyDelimit) hr) hr)

private theorem polyRaw {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun t => raw (x t) (w t) := by
  have U := hx.comp polyFirstFrame
  have E := (hx.comp polyAfterFrame).comp polyFirstFrame
  have K := (hx.comp polyAfterFrame).comp polyAfterFrame
  have N := hw.comp polyFirstFrame
  have C := (hw.comp polyAfterFrame).comp polyFirstFrame
  have R := (hw.comp polyAfterFrame).comp polyAfterFrame
  have unary := polyAllF (P := fun _ b => b.headD false) (polyHead polyAfterFrame) (polyConst []) U
  have graph := (polyPair (polyAppend (polyAppend (N.comp polyDelimit) (E.comp polyDelimit)) N)
    C).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and unary (polyFrameCountEq N U)) (polyNatLt (polyConst []) K)) graph)
    (combine Bool.or (polyNotB (polyNatLt K N)) (polyRowsRaw N K E R))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable NesetrilRodlDimensionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod edges polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod edges (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyRaw x w)) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **EMBEDDING DIMENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem embeddingDimension_mem_NP :
    embeddingDimensionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NesetrilRodlDimensionInstance) x with
  | none => simp [embeddingDimensionDec, verify, hx]
  | some i =>
    simp only [embeddingDimensionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, raw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact check_sound i c (by simpa [verify, hx, hw, raw_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.EmbeddingDimension
