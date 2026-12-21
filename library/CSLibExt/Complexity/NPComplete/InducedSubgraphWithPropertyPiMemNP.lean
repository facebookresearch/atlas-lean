/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype

/-!
# INDUCED SUBGRAPH WITH PROPERTY Π belongs to NP

By heredity it suffices to take exactly `k` vertices. The binary vertex count `n` can be
exponential in the input length, so neither a list of `k` vertices nor a permutation of all
`n` vertices would be a suitable certificate. Instead, the certificate gives the restriction
of a permutation to the endpoints in the input edge list, and the relabelled edge list on the
first `k` labels. A partial bijection extends to a permutation; its unspecified values concern
only isolated vertices. We can thus run the given property test on a short graph encoding.
Nontriviality belongs to the NP-completeness statement; the membership proof below only needs
heredity and the polynomial-time property test.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT21] INDUCED
SUBGRAPH WITH PROPERTY Π;
see `CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiDefs` for the full
bibliography of the NP-completeness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pairs := List (ℕ × ℕ)

-- The indicated column of the table R contains both endpoints of each listed edge.
private def Covers (col : ℕ × ℕ → ℕ) (R E : Pairs) : Prop :=
  ∀ e ∈ E, (∃ r ∈ R, col r = e.1) ∧ (∃ r ∈ R, col r = e.2)

private def Valid (n k : ℕ) (E R D : Pairs) : Prop :=
  Covers Prod.fst R E ∧ Covers Prod.snd R D ∧
    ∀ r ∈ R, (r.1 < n ∧ r.2 < n) ∧ ∀ s ∈ R,
      (r.1 = s.1 ↔ r.2 = s.2) ∧
      (r.2 < k ∧ s.2 < k → ((r.1, s.1) ∈ E ↔ (r.2, s.2) ∈ D))

variable {n k : ℕ} {E R D : Pairs}

-- On the first k labels, the table agrees with f read backwards. Coverage in both
-- directions rules out any extra or missing edges, even outside the recorded rows.
private theorem graph_eq (hv : Valid n k E R D) (f : Fin k ↪ Fin n)
    (hf : ∀ r ∈ R, ∀ u : Fin k, r.1 = (f u).val ↔ r.2 = u.val) :
    edgeGraph k D = (edgeGraph n E).comap f := by
  have key (u v : Fin k) : ((f u).val, (f v).val) ∈ E ↔ (u.val, v.val) ∈ D := by
    constructor
    · intro h
      obtain ⟨⟨r, hr, hu⟩, ⟨s, hs, hw⟩⟩ := hv.1 _ h
      have hu' := (hf r hr u).mp hu
      have hw' := (hf s hs v).mp hw
      have he := ((hv.2.2 r hr).2 s hs).2 ⟨hu' ▸ u.isLt, hw' ▸ v.isLt⟩
      rw [hu, hw, hu', hw'] at he
      exact he.mp h
    · intro h
      obtain ⟨⟨r, hr, hu⟩, ⟨s, hs, hw⟩⟩ := hv.2.1 _ h
      have hu' := (hf r hr u).mpr hu
      have hw' := (hf s hs v).mpr hw
      have he := ((hv.2.2 r hr).2 s hs).2 ⟨hu ▸ u.isLt, hw ▸ v.isLt⟩
      rw [hu', hw', hu, hw] at he
      exact he.mpr h
  ext u v
  change (u ≠ v ∧ ((u.val, v.val) ∈ D ∨ (v.val, u.val) ∈ D)) ↔
    f u ≠ f v ∧ (((f u).val, (f v).val) ∈ E ∨ ((f v).val, (f u).val) ∈ E)
  rw [key, key, f.injective.ne_iff]

private theorem sound {Φ : GraphProperty} (hk : k ≤ n) (hv : Valid n k E R D)
    (hD : Φ k (edgeGraph k D)) : InducedSubgraphWithPropertyPiFeasible Φ (n, E, k) := by
  let S := R.toFinset
  have mem (r : S) : r.val ∈ R := List.mem_toFinset.mp r.property
  let a : S → Fin n := fun r => ⟨r.val.1, (hv.2.2 _ (mem r)).1.1⟩
  let b : S → Fin n := fun r => ⟨r.val.2, (hv.2.2 _ (mem r)).1.2⟩
  have eq (r s : S) := ((hv.2.2 _ (mem r)).2 _ (mem s)).1
  have ha : Function.Injective a := by
    intro r s h
    exact Subtype.ext (Prod.ext (congrArg Fin.val h) ((eq r s).mp (congrArg Fin.val h)))
  have hb : Function.Injective b := by
    intro r s h
    exact Subtype.ext (Prod.ext ((eq r s).mpr (congrArg Fin.val h)) (congrArg Fin.val h))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let f := (Fin.castLEEmb hk).trans σ.symm.toEmbedding
  refine ⟨k, le_rfl, f, ?_⟩
  change Φ k ((edgeGraph n E).comap f)
  rw [← graph_eq hv f]
  · exact hD
  intro r hr u
  let t : S := ⟨r, List.mem_toFinset.mpr hr⟩
  change (a t).val = (σ.symm (Fin.castLE hk u)).val ↔ (b t).val = (Fin.castLE hk u).val
  rw [Fin.val_inj, Fin.val_inj, ← hσ t, Equiv.eq_symm_apply]

-- Restrict a full permutation to the input endpoints and discard edges leaving the prefix.
private theorem complete {Φ : GraphProperty} (hHer : IsHereditary Φ)
    (hw : WellFormed (n, E, k)) (hf : InducedSubgraphWithPropertyPiFeasible Φ (n, E, k)) :
    ∃ R D : Pairs, Valid n k E R D ∧ SimpleEdgeList k D ∧ Φ k (edgeGraph k D) ∧
      R.length ≤ 2 * E.length ∧ D.length ≤ E.length := by
  obtain ⟨m, hkm, g, hg⟩ := hf
  let f := (Fin.castLEEmb hkm).trans g
  have hp : Φ k ((edgeGraph n E).comap f) := hHer _ (Fin.castLEEmb hkm) hg
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLEEmb hw.2.2)
    f.injective (Fin.castLEEmb hw.2.2).injective
  let p := σ.viaFintypeEmbedding Fin.valEmbedding
  have pv (x : Fin n) : p x.val = (σ x).val :=
    σ.viaFintypeEmbedding_apply_image Fin.valEmbedding x
  let ends := E.flatMap fun e => [e.1, e.2]
  let R := ends.map fun x => (x, p x)
  let rel : ℕ × ℕ → ℕ × ℕ := fun e => (p e.1, p e.2)
  let D := (E.map rel).filter fun e => decide (e.1 < k ∧ e.2 < k)
  have row (r) (hr : r ∈ R) : r.1 < n ∧ p r.1 = r.2 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hu, hv, -⟩ := hw.1.2 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨hx.elim (fun h => h ▸ hu) (fun h => h ▸ hv), rfl⟩
  have cover (e) (he : e ∈ E) : (e.1, p e.1) ∈ R ∧ (e.2, p e.2) ∈ R := by
    constructor
    · exact List.mem_map.mpr ⟨e.1, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩
    · exact List.mem_map.mpr ⟨e.2, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩
  have inj : Function.Injective rel := fun x y h =>
    Prod.ext (p.injective (congrArg Prod.fst h)) (p.injective (congrArg Prod.snd h))
  have valid : Valid n k E R D := by
    refine ⟨fun e he => ⟨⟨_, (cover e he).1, rfl⟩, ⟨_, (cover e he).2, rfl⟩⟩, ?_, ?_⟩
    · intro d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
      exact ⟨⟨_, (cover e he).1, rfl⟩, ⟨_, (cover e he).2, rfl⟩⟩
    intro r hr
    obtain ⟨hu, hur⟩ := row r hr
    refine ⟨⟨hu, ?_⟩, fun s hs => ?_⟩
    · rw [← hur]
      exact (pv ⟨r.1, hu⟩).symm ▸ (σ ⟨r.1, hu⟩).isLt
    · rw [← hur, ← (row s hs).2]
      refine ⟨p.injective.eq_iff.symm, fun h => ?_⟩
      change _ ↔ rel (r.1, s.1) ∈ D
      rw [List.mem_filter, List.mem_map_of_injective inj, decide_eq_true_eq, and_iff_left h]
  refine ⟨R, D, valid, ⟨(hw.1.1.map inj).filter _, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hmap, hlt⟩ := List.mem_filter.mp hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hu, hv⟩ := of_decide_eq_true hlt
    obtain ⟨-, -, hne, hrev⟩ := hw.1.2 e he
    refine ⟨hu, hv, p.injective.ne hne, fun h => hrev ?_⟩
    exact (List.mem_map_of_injective inj).mp (List.mem_filter.mp h).1
  · rw [graph_eq valid f]
    · exact hp
    intro r hr u
    have hpu : p (f u).val = u.val := (pv (f u)).trans (congrArg Fin.val (hσ u))
    rw [← (row r hr).2, ← hpu, p.injective.eq_iff]
  · simp [R, ends, List.length_flatMap, Nat.mul_comm]
  · simpa only [List.length_map] using
      List.length_filter_le (fun e => decide (e.1 < k ∧ e.2 < k)) (E.map rel)

/-! ### Quantifying over pairs on the raw input -/

private abbrev Word := List Bool

private def row (w : Word) : ℕ × ℕ := (decodeNat (firstFrame w), decodeNat (afterFrame w))

private def every (xs : Word) (p : ℕ × ℕ → Bool) : Bool :=
  allF (fun _ b => p (row b)) [] xs

private def occurs (xs : Word) (p : ℕ × ℕ → Bool) : Bool :=
  anyF (fun _ b => p (row b)) [] xs

private theorem row_eq {w : Word} {e : ℕ × ℕ} (h : bitDecode w = some e) : row w = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem every_iff {w : Word} {es : Pairs} (h : bitDecode w = some es)
    (p : ℕ × ℕ → Bool) : every w p = true ↔ ∀ e ∈ es, p e = true := by
  rw [every, allF_decode (Q := p) h (fun b e hb => congrArg p (row_eq hb)), List.all_eq_true]

private theorem occurs_iff {w : Word} {es : Pairs} (h : bitDecode w = some es)
    (p : ℕ × ℕ → Bool) : occurs w p = true ↔ ∃ e ∈ es, p e = true := by
  rw [occurs, anyF_decode (Q := p) h (fun b e hb => congrArg p (row_eq hb)), List.any_eq_true]

-- Each inner scan receives the entire outer input as its context.
private theorem polyEvery {xs : Word → Word} {p : Word → ℕ × ℕ → Bool} (hx : IsPolyTime xs)
    (hp : IsPolyTime fun s => p (firstFrame s) (row (afterFrame s))) :
    IsPolyTime fun s => every (xs s) (p s) := by
  have hi : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyAllF (P := fun c b => p c (row b)) hp hi hx
  simpa only [every, allF] using h

private theorem polyOccurs {xs : Word → Word} {p : Word → ℕ × ℕ → Bool} (hx : IsPolyTime xs)
    (hp : IsPolyTime fun s => p (firstFrame s) (row (afterFrame s))) :
    IsPolyTime fun s => occurs (xs s) (p s) := by
  have hi : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyAnyF (P := fun c b => p c (row b)) hp hi hx
  simpa only [occurs, anyF] using h

private def covered (col : ℕ × ℕ → ℕ) (rs es : Word) : Bool :=
  every es fun e => occurs rs (fun r => decide (col r = e.1)) &&
    occurs rs (fun r => decide (col r = e.2))

private def listed (es : Word) (a b : ℕ) : Bool :=
  occurs es fun e => decide (e.1 = a) && decide (e.2 = b)

private def table (N K es rs ds : Word) : Bool :=
  covered Prod.fst rs es && (covered Prod.snd rs ds &&
    every rs fun r => (decide (r.1 < decodeNat N) && decide (r.2 < decodeNat N)) &&
      every rs fun s => (decide (r.1 = s.1) == decide (r.2 = s.2)) &&
        (!(decide (r.2 < decodeNat K) && decide (s.2 < decodeNat K)) ||
          (listed es r.1 s.1 == listed ds r.2 s.2)))

private theorem covered_iff {rs es : Word} (hr : bitDecode rs = some R)
    (he : bitDecode es = some E) (col : ℕ × ℕ → ℕ) :
    covered col rs es = true ↔ Covers col R E := by
  simp only [covered, every_iff he, Bool.and_eq_true, occurs_iff hr, decide_eq_true_eq, Covers]

private theorem listed_iff {es : Word} (he : bitDecode es = some E) (a b : ℕ) :
    listed es a b = true ↔ (a, b) ∈ E := by
  simp [listed, occurs_iff he]

private theorem table_iff {N K es rs ds : Word} (hn : bitDecode N = some n)
    (hk : bitDecode K = some k) (he : bitDecode es = some E) (hr : bitDecode rs = some R)
    (hd : bitDecode ds = some D) : table N K es rs ds = true ↔ Valid n k E R D := by
  have eq (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  have imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [table, Valid, Bool.and_eq_true, covered_iff hr he, covered_iff hr hd, every_iff hr,
    imp, eq, listed_iff he, listed_iff hd, decide_eq_true_eq,
    Option.some.inj hn, Option.some.inj hk]

private theorem polyCovered {rs es : Word → Word} (hr : IsPolyTime rs) (he : IsPolyTime es)
    {col : ℕ × ℕ → ℕ} {field : Word → Word} (hf : IsPolyTime field)
    (hc : ∀ x, col (row x) = decodeNat (field x)) :
    IsPolyTime fun s => covered col (rs s) (es s) := by
  unfold covered
  apply polyEvery he
  apply combine Bool.and
  · apply polyOccurs (polyFirstFrame.comp hr)
    simp only [hc]
    exact polyNatEq (polyAfterFrame.comp hf)
      ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
  · apply polyOccurs (polyFirstFrame.comp hr)
    simp only [hc]
    exact polyNatEq (polyAfterFrame.comp hf)
      ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem polyListed {es a b : Word → Word} (he : IsPolyTime es)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => listed (es s) (decodeNat (a s)) (decodeNat (b s)) := by
  unfold listed
  apply polyOccurs he
  exact combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp ha))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hb))

private theorem polyTable {N K es rs ds : Word → Word} (hn : IsPolyTime N)
    (hk : IsPolyTime K) (he : IsPolyTime es) (hr : IsPolyTime rs) (hd : IsPolyTime ds) :
    IsPolyTime fun s => table (N s) (K s) (es s) (rs s) (ds s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  unfold table
  apply combine Bool.and (polyCovered hr he F (fun _ => rfl))
  apply combine Bool.and (polyCovered hr hd A (fun _ => rfl))
  apply polyEvery hr
  apply combine Bool.and (combine Bool.and (polyNatLt (A.comp F) (F.comp hn))
    (polyNatLt (A.comp A) (F.comp hn)))
  apply polyEvery (F.comp hr)
  have C := F.comp F
  have U := (F.comp A).comp F
  have V := (F.comp A).comp A
  have X := A.comp F
  have Y := A.comp A
  exact combine Bool.and (combine (· == ·) (polyNatEq U X) (polyNatEq V Y))
    (combine Bool.or (polyNotB (combine Bool.and (polyNatLt V (C.comp hk))
        (polyNatLt Y (C.comp hk))))
      (combine (· == ·) (polyListed (C.comp he) U X) (polyListed (C.comp hd) V Y)))

/-! ### Verifier on arbitrary bit strings -/

open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding.StreamScan

-- Use the input edge list itself as the certificate for n-colourability: each vertex
-- is coloured by its own number. This also checks nodup and excludes reverse edges.
private theorem identity_coloring : ok n n E E = true ↔ SimpleEdgeList n E := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
  have recEq : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map E id
  simp only [ok, recEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, -⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine h.1.imp_of_mem fun {e d} he hd hne => (pairOk_iff ..).mpr ?_
    refine ⟨fun eq => hne (Prod.ext eq.1 eq.2), fun rev => ?_, id, id, id, id⟩
    exact (h.2 e he).2.2.2 ((show (e.2, e.1) = d from Prod.ext rev.2 rev.1).symm ▸ hd)

private noncomputable def check (Φ : GraphProperty) (N K es rs ds : Word) : Bool :=
  gcCheck (delimit N ++ (delimit es ++ N)) es &&
    (decide (0 < decodeNat K) && !(decide (decodeNat N < decodeNat K))) &&
    table N K es rs ds && propertyDec Φ (delimit K ++ ds)

private noncomputable def verify (Φ : GraphProperty) (q : Word × Word) : Bool :=
  (bitDecode (α := InducedSubgraphWithPropertyPiInstance) q.1).isSome &&
    (bitDecode (α := Pairs) (firstFrame q.2)).isSome &&
    (bitDecode (α := Pairs) (afterFrame q.2)).isSome &&
    check Φ (firstFrame q.1) (afterFrame (afterFrame q.1)) (firstFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff (Φ : GraphProperty) {x w : Word} (hx : bitDecode x = some (n, E, k))
    (hr : bitDecode (firstFrame w) = some R) (hd : bitDecode (afterFrame w) = some D) :
    verify Φ (x, w) = true ↔ WellFormed (n, E, k) ∧ Valid n k E R D ∧
      SimpleEdgeList k D ∧ Φ k (edgeGraph k D) := by
  classical
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  simp only [verify, hx, hr, hd, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    table_iff hn hk he hr hd, gcCheck, propertyDec,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hk, Option.map_some, identity_coloring, Option.some.inj hn,
    Option.some.inj hk, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, WellFormed, and_assoc]

private theorem polyVerify {Φ : GraphProperty} (hp : propertyDec Φ ∈ P) :
    IsPolyTime (verify Φ) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have N := X.comp polyFirstFrame
  have K := (X.comp polyAfterFrame).comp polyAfterFrame
  have es := (X.comp polyAfterFrame).comp polyFirstFrame
  have rs := W.comp polyFirstFrame
  have ds := W.comp polyAfterFrame
  have pairs : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable InducedSubgraphWithPropertyPiInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have hgc := (polyPair (polyPack N (polyPack es N)) es).comp isPolyTime_gcCheck
  have hpos := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) K
  have h := combine Bool.and (combine Bool.and (combine Bool.and (inst _ X) (pairs _ rs))
    (pairs _ ds)) (combine Bool.and (combine Bool.and (combine Bool.and hgc
      (combine Bool.and hpos (polyNotB (polyNatLt N K)))) (polyTable N K es rs ds))
        ((polyPack K ds).comp (show IsPolyTime (propertyDec Φ) from hp)))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, check]
  rfl

/-! ### A quadratic certificate bound -/

private theorem pairs_bound (L : Pairs) (h : ∀ e ∈ L, e.1 < n ∧ e.2 < n) :
    (bitEncode L).length ≤ L.length * (6 * n.size + 3) := by
  rw [encoded_pairs_length]
  have hs := List.sum_le_length_nsmul (L.map fun e => 4 * e.1.size + 2 * e.2.size + 3)
    (6 * n.size + 3) (by
      intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have := Nat.size_le_size (h e he).1.le
      have := Nat.size_le_size (h e he).2.le
      omega)
  simpa only [List.length_map, smul_eq_mul] using hs

private theorem length_bound {x : Word} (hx : bitDecode x = some (n, E, k))
    (hkn : k ≤ n) (hv : Valid n k E R D) (hd : SimpleEdgeList k D)
    (hrl : R.length ≤ 2 * E.length) (hdl : D.length ≤ E.length) :
    (delimit (bitEncode R) ++ bitEncode D).length ≤ 45 * (x.length + 1) ^ 2 := by
  have he := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  have hr := pairs_bound R (n := n) fun r h => (hv.2.2 r h).1
  have hd' := pairs_bound D (n := n) fun d h =>
    ⟨(hd.2 d h).1.trans_le hkn, (hd.2 d h).2.1.trans_le hkn⟩
  have h₁ := hr.trans (Nat.mul_le_mul (show R.length ≤ 2 * x.length by omega)
    (show 6 * n.size + 3 ≤ 6 * x.length + 9 by omega))
  have h₂ := hd'.trans (Nat.mul_le_mul (hdl.trans he)
    (show 6 * n.size + 3 ≤ 6 * x.length + 9 by omega))
  rw [List.length_append, length_delimit]
  nlinarith

private theorem mem_of_hereditary (Φ : GraphProperty) (hHer : IsHereditary Φ)
    (hPoly : propertyDec Φ ∈ P) : inducedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 45 * (Polynomial.X + 1) ^ 2, verify Φ, polyVerify hPoly, fun x => ?_⟩
  cases hx : bitDecode (α := InducedSubgraphWithPropertyPiInstance) x with
  | none => simp [inducedSubgraphWithPropertyPiDec, hx, verify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [inducedSubgraphWithPropertyPiDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, D, hv, hd, hp, hrl, hdl⟩ := complete hHer hw hf
      refine ⟨delimit (bitEncode R) ++ bitEncode D, ?_, ?_⟩
      · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
          length_bound hx hw.2.2 hv hd hrl hdl
      · apply (verify_iff Φ hx (R := R) (D := D) (by simp) (by simp)).mpr
        exact ⟨hw, hv, hd, hp⟩
    · rintro ⟨w, -, h⟩
      have dec := h
      simp only [verify, Bool.and_eq_true] at dec
      obtain ⟨⟨⟨-, hr⟩, hd⟩, -⟩ := dec
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hw, hv, -, hp⟩ := (verify_iff Φ hx hR hD).mp h
      exact ⟨hw, sound hw.2.2 hv hp⟩

/-- **INDUCED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary property `Π` that can
be tested in polynomial time.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time (Garey and Johnson assume `Π` is nontrivial for NP-completeness; NP membership for
arbitrary hereditary `Π` is derived here). -/
public theorem inducedSubgraphWithPropertyPi_mem_NP (Φ : GraphProperty)
    (hHer : IsHereditary Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP :=
  mem_of_hereditary Φ hHer hPoly

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
