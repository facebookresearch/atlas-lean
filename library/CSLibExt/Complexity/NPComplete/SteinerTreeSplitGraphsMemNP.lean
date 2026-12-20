/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Steiner tree in split graphs belongs to NP

Keep the weighted Steiner tree certificate for the terminal connections and budget. To check
that the input graph is connected and split, certify a clique that meets every edge and
dominates every vertex. In a connected split graph with at least two vertices every vertex
has a neighbour, so the clique side of any split partition works. On one vertex use the
whole graph. The verifier scans a certified vertex enumeration, not a range generated from
the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

@[expose] public section

/-- `G` is a split graph: some set of vertices is a clique and its complement is an independent
set. -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, and its graph is a connected split graph. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (SteinerTree.Graph i i.2.1).Connected ∧ IsSplitGraph (SteinerTree.Graph i i.2.1)

open Classical in
/-- STEINER TREE IN SPLIT GRAPHS as a decision problem over bitstrings. -/
noncomputable def steinerTreeSplitGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ × ℕ)
private abbrev Bits := List Bool

private def meets (C : List ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.2.2 = 1) && C.any fun v => decide (e.1 = v) || decide (e.2.1 = v)

private def near (E : Edges) (v w : ℕ) : Bool :=
  decide (v = w) || E.any fun e =>
    (decide (e.1 = v) && decide (e.2.1 = w)) || (decide (e.1 = w) && decide (e.2.1 = v))

private def check (n : ℕ) (E : Edges) (V C : List ℕ) : Bool :=
  decide (0 < n) && decide (V.length = n) && decide V.Nodup &&
    V.all (fun v => decide (v < n)) && C.all (fun v => decide (v < n)) &&
    E.all (meets C) && C.all (fun v => C.all (near E v)) && V.all (fun v => C.any (near E v))

private theorem near_iff {i : SteinerTreeInstance} (v w : Fin i.1) :
    near i.2.1 v w = true ↔ v = w ∨ (SteinerTree.Graph i i.2.1).Adj v w := by
  simp only [near, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, ne_eq, Fin.ext_iff]
  grind

private theorem sound {i : SteinerTreeInstance} {V C : List ℕ} (hw : SteinerTree.WellFormed i)
    (h : check i.1 i.2.1 V C = true) : WellFormed i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    meets, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hl⟩, hd⟩, hv⟩, hc⟩, he⟩, hp⟩, ha⟩ := h
  let S : Set (Fin i.1) := {v | v.val ∈ C}
  let G := SteinerTree.Graph i i.2.1
  have cover : G.IsVertexCover S := by
    intro v w hvw
    simp only [G, SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hvw
    change v.val ∈ C ∨ w.val ∈ C
    rcases hvw.2 with h | h <;> obtain ⟨e, hem, h'⟩ := List.mem_map.mp h <;>
      obtain ⟨a, hca, h''⟩ := (he e hem).2 <;> simp only [Prod.mk.injEq] at h' <;> grind
  have clique : G.IsClique S := fun v hv w hw hne =>
    ((near_iff (i := i) v w).mp (hp _ hv _ hw)).resolve_left hne
  refine ⟨hw, fun e h => (he e h).1, ?_, S, clique,
    SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr cover⟩
  have hall : V.toFinset = Finset.range i.1 := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun v h => Finset.mem_range.mpr (hv v (List.mem_toFinset.mp h))
    · rw [List.toFinset_card_of_nodup hd, hl, Finset.card_range]
  have dom (v : Fin i.1) : ∃ w ∈ S, G.Reachable v w := by
    obtain ⟨w, hcw, hnear⟩ := ha v (List.mem_toFinset.mp (hall ▸ Finset.mem_range.mpr v.isLt))
    let u : Fin i.1 := ⟨w, hc w hcw⟩
    refine ⟨u, hcw, ?_⟩
    rcases (near_iff (i := i) v u).mp hnear with rfl | hadj
    · exact .rfl
    · exact hadj.reachable
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  refine ⟨fun v w => ?_⟩
  obtain ⟨a, hsa, hva⟩ := dom v
  obtain ⟨b, hsb, hwb⟩ := dom w
  by_cases hab : a = b
  · exact hva.trans (hab ▸ hwb.symm)
  exact hva.trans ((clique hsa hsb hab).reachable.trans hwb.symm)

private theorem complete {i : SteinerTreeInstance} (h : WellFormed i) :
    ∃ C : List ℕ, C.length ≤ i.1 ∧ (∀ v ∈ C, v < i.1) ∧
      check i.1 i.2.1 (List.range i.1) C = true := by
  classical
  obtain ⟨hw, hu, hc, S, hcl, hi⟩ := h
  let G := SteinerTree.Graph i i.2.1
  have hdom : ∃ T : Set (Fin i.1), G.IsClique T ∧ G.IsVertexCover T ∧
      ∀ v, ∃ w ∈ T, v = w ∨ G.Adj v w := by
    rcases subsingleton_or_nontrivial (Fin i.1) with hs | ht
    · exact ⟨Set.univ, fun v _ w _ hne => (hne (Subsingleton.elim v w)).elim,
        G.isVertexCover_univ, fun v => ⟨v, Set.mem_univ _, .inl rfl⟩⟩
    have cov := SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp hi
    refine ⟨S, hcl, cov, fun v => ?_⟩
    obtain ⟨w, hvw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    rcases cov hvw with h | h
    · exact ⟨v, h, .inl rfl⟩
    · exact ⟨w, h, .inr hvw⟩
  obtain ⟨T, hT, cov, dom⟩ := hdom
  let C := (List.range i.1).filter fun v => decide (∃ hv : v < i.1, (⟨v, hv⟩ : Fin i.1) ∈ T)
  have mem (v : Fin i.1) : v.val ∈ C ↔ v ∈ T := by simp [C, v.isLt]
  have hb : ∀ v ∈ C, v < i.1 := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  refine ⟨C, (List.length_filter_le _ _).trans_eq List.length_range, hb, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    meets, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hc.nonempty.some.pos, List.length_range⟩, List.nodup_range⟩,
    fun _ h => List.mem_range.mp h⟩, hb⟩, ?_⟩, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hv, hw', hne, -⟩ := hw.2.1 e he
    let v : Fin i.1 := ⟨e.1, hv⟩
    let w : Fin i.1 := ⟨e.2.1, hw'⟩
    have hadj : G.Adj v w := ⟨fun h => hne (congrArg Fin.val h),
      .inl (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
    refine ⟨hu e he, ?_⟩
    rcases cov hadj with h | h
    · exact ⟨_, (mem v).mpr h, .inl rfl⟩
    · exact ⟨_, (mem w).mpr h, .inr rfl⟩
  · intro v hv w hw
    let a : Fin i.1 := ⟨v, hb v hv⟩
    let b : Fin i.1 := ⟨w, hb w hw⟩
    exact (near_iff (i := i) a b).mpr (or_iff_not_imp_left.mpr (hT ((mem a).mp hv) ((mem b).mp hw)))
  · intro v hv
    let a : Fin i.1 := ⟨v, List.mem_range.mp hv⟩
    obtain ⟨b, hb', hab⟩ := dom a
    exact ⟨_, (mem b).mpr hb', (near_iff (i := i) a b).mpr hab⟩

/-! ### Tests on the input frames -/

private def below (n v : Bits) := decide (decodeNat v < decodeNat n)

private def meetsRaw (c e : Bits) :=
  decide (decodeNat (afterFrame (afterFrame e)) = decodeNat [true]) &&
    anyF (fun b v => decide (decodeNat (firstFrame b) = decodeNat v) ||
      decide (decodeNat (firstFrame (afterFrame b)) = decodeNat v)) e c

private def connects (p e : Bits) :=
  let a := decodeNat (firstFrame e)
  let b := decodeNat (firstFrame (afterFrame e))
  let v := decodeNat (firstFrame p)
  let w := decodeNat (afterFrame p)
  (decide (a = v) && decide (b = w)) || (decide (a = w) && decide (b = v))

private def nearRaw (p w : Bits) :=
  decide (decodeNat (firstFrame p) = decodeNat w) ||
    anyF connects (delimit (firstFrame p) ++ w) (afterFrame p)

private def cliqueRow (p v : Bits) := allF nearRaw (delimit v ++ firstFrame p) (afterFrame p)
private def domRow (p v : Bits) := anyF nearRaw (delimit v ++ firstFrame p) (afterFrame p)

private def raw (n e v c : Bits) :=
  decide (decodeNat [] < decodeNat n) && frameCountEq n v && BanksWinner.nodupRaw true v &&
    allF below n v && allF below n c && allF meetsRaw c e &&
      allF cliqueRow (delimit e ++ c) c && allF domRow (delimit e ++ c) v

private theorem nearRaw_eq {e v w : Bits} {E : Edges} {a b : ℕ}
    (he : bitDecode e = some E) (hv : bitDecode v = some a) (hw : bitDecode w = some b) :
    nearRaw (delimit v ++ e) w = near E a b := by
  simp only [nearRaw, near, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv,
    Option.some.inj hw]
  apply congrArg (Bool.or _)
  refine anyF_decode he ?_
  rintro d ⟨x, y, z⟩ hd
  obtain ⟨hx, hd'⟩ := decode_pair_fields hd
  have hy := (decode_pair_fields hd').1
  simp only [connects, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    Option.some.inj hy, Option.some.inj hv, Option.some.inj hw]

private theorem raw_eq {n e v c : Bits} {N : ℕ} {E : Edges} {V C : List ℕ}
    (hn : bitDecode n = some N) (he : bitDecode e = some E)
    (hv : bitDecode v = some V) (hc : bitDecode c = some C) : raw n e v c = check N E V C := by
  have small (d a) (hd : bitDecode d = some (a : ℕ)) : below n d = decide (a < N) := by
    simp only [below, Option.some.inj hn, Option.some.inj hd]
  have hit : allF meetsRaw c e = E.all (meets C) := by
    refine allF_decode he ?_
    rintro d ⟨x, y, z⟩ hd
    obtain ⟨hx, hd'⟩ := decode_pair_fields hd
    obtain ⟨hy, hz⟩ := decode_pair_fields hd'
    simp only [meetsRaw, meets, Option.some.inj hz, show decodeNat [true] = 1 by rfl]
    apply congrArg (Bool.and _)
    refine anyF_decode hc fun t a ht => ?_
    simp only [Option.some.inj hx, Option.some.inj hy, Option.some.inj ht]
  have cl : allF cliqueRow (delimit e ++ c) c = C.all (fun a => C.all (near E a)) := by
    refine allF_decode hc fun d a hd => ?_
    simp only [cliqueRow, firstFrame_delimit, afterFrame_delimit]
    exact allF_decode hc fun _ _ => nearRaw_eq he hd
  have dom : allF domRow (delimit e ++ c) v = V.all (fun a => C.any (near E a)) := by
    refine allF_decode hv fun d a hd => ?_
    simp only [domRow, firstFrame_delimit, afterFrame_delimit]
    exact anyF_decode hc fun _ _ => nearRaw_eq he hd
  rw [raw, frameCountEq_decode hv, BanksWinner.nodupRaw_nat hv, allF_decode hv small,
    allF_decode hc small, hit, cl, dom, Option.some.inj hn]
  rfl

private theorem polyRaw {n e v c : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e)
    (hv : IsPolyTime v) (hc : IsPolyTime c) : IsPolyTime fun s => raw (n s) (e s) (v s) (c s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ha := a.comp f
  have hb := (a.comp a).comp f
  have hconn : IsPolyTime fun s => connects (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq ha (f.comp f)) (polyNatEq hb (f.comp a)))
      (combine Bool.and (polyNatEq ha (f.comp a)) (polyNatEq hb (f.comp f)))
  have hnear : IsPolyTime fun s => nearRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp f) a) (polyAnyF hconn (polyPack (f.comp f) a) (f.comp a))
  have hcl : IsPolyTime fun s => cliqueRow (firstFrame s) (afterFrame s) :=
    polyAllF hnear (polyPack a (f.comp f)) (f.comp a)
  have hdom : IsPolyTime fun s => domRow (firstFrame s) (afterFrame s) :=
    polyAnyF hnear (polyPack a (f.comp f)) (f.comp a)
  have hhit : IsPolyTime fun s => meetsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq ((a.comp a).comp a) (polyConst [true]))
      (polyAnyF (P := fun b v => decide (decodeNat (firstFrame b) = decodeNat v) ||
        decide (decodeNat (firstFrame (afterFrame b)) = decodeNat v))
        (combine Bool.or (polyNatEq (f.comp f) a) (polyNatEq ((f.comp a).comp f) a)) a f)
  have hlt : IsPolyTime fun s => below (firstFrame s) (afterFrame s) := polyNatLt a f
  have hlen := combine Bool.and (polyNatLt (polyConst []) hn) (polyFrameCountEq hn hv)
  have hV := combine Bool.and (combine Bool.and hlen (BanksWinner.polyNodupRaw true hv))
    (polyAllF hlt hn hv)
  have hE := combine Bool.and (combine Bool.and hV (polyAllF hlt hn hc)) (polyAllF hhit hc he)
  exact combine Bool.and (combine Bool.and hE (polyAllF hcl (polyPack he hc) hc))
    (polyAllF hdom (polyPack he hc) hv)

/-! ### Combining certificates -/

-- Bound the first subcertificate separately: the Steiner tree equivalence only applies
-- to witnesses within its own polynomial, not the larger bound for the combined witness.
private def verify (p : Polynomial ℕ) (U : Bits × Bits → Bool) (q : Bits × Bits) :=
  let w := firstFrame q.2
  let v := firstFrame (afterFrame q.2)
  let c := afterFrame (afterFrame q.2)
  decide (w.length ≤ p.eval q.1.length) && U (q.1, w) &&
    (bitDecode (α := List ℕ) v).isSome && (bitDecode (α := List ℕ) c).isSome &&
    raw (firstFrame q.1) (firstFrame (afterFrame q.1)) v c

private theorem polyVerify (p : Polynomial ℕ) {U : Bits × Bits → Bool} (hu : IsPolyTime U) :
    IsPolyTime (verify p U) := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have cert := polyAfterFrame.comp un
  have w := cert.comp polyFirstFrame
  have v := (cert.comp polyAfterFrame).comp polyFirstFrame
  have c := (cert.comp polyAfterFrame).comp polyAfterFrame
  have hl := (polyPair (x.comp (polySize p)) w).comp polyLengthLe
  have hs := combine Bool.and hl ((polyPair x w).comp hu)
  have l := polyDecodable_list polyDecodable_nat
  have hd := combine Bool.and (combine Bool.and hs (l _ v)) (l _ c)
  have hr := polyRaw (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame) v c
  refine polyFromRaw (combine Bool.and hd hr) fun ⟨a, b⟩ => ?_
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify]

private theorem short {x : Bits} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hi : WellFormed i) {C : List ℕ} (hl : C.length ≤ i.1) (hc : ∀ v ∈ C, v < i.1) :
    2 + 2 * (bitEncode (List.range i.1)).length + (bitEncode C).length ≤
      12 * (x.length + 1) ^ 2 := by
  have he : i.2.1.length ≤ x.length := by
    obtain ⟨n, es, rs, k⟩ := i
    obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
    obtain ⟨d, f, rfl, hd, -⟩ := decoded_pair_parts hb
    apply (decoded_list_length_le hd).trans
    simp only [List.length_append, length_delimit]
    omega
  -- Forgetting the finite vertex bounds embeds the edge set into the listed endpoint pairs.
  classical
  let G := SteinerTree.Graph i i.2.1
  let L := i.2.1.map fun e => s(e.1, e.2.1)
  have hcard : G.edgeFinset.card ≤ L.toFinset.card := by
    refine Finset.card_le_card_of_injOn (Sym2.map Fin.val) ?_
      (Sym2.map.injective Fin.val_injective).injOn
    rintro ⟨v, w⟩ h
    have ha : G.Adj v w := SimpleGraph.mem_edgeFinset.mp h
    simp only [G, SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at ha
    apply List.mem_toFinset.mpr
    rcases ha.2 with h | h <;> obtain ⟨e, hem, heq⟩ := List.mem_map.mp h <;>
      refine List.mem_map.mpr ⟨e, hem, ?_⟩ <;> simp only [Prod.mk.injEq] at heq <;>
      simp [heq.1, heq.2, Sym2.eq_swap]
  have hn : i.1 ≤ x.length + 1 := by
    have hb := hi.2.2.1.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hb
    refine hb.trans (Nat.add_le_add_right (hcard.trans ((List.toFinset_card_le L).trans ?_)) 1)
    simpa [L] using he
  have hv := bounded_nat_list_encode_length_le (List.range i.1) i.1 List.length_range.le
    (fun _ h => List.mem_range.mp h)
  have hC := bounded_nat_list_encode_length_le C i.1 hl hc
  nlinarith

/-- **STEINER TREE IN SPLIT GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem steinerTreeSplitGraphs_mem_NP :
    steinerTreeSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, U, hu, hU⟩ := SteinerTree.steinerTree_mem_NP
  refine ⟨Polynomial.C 2 * p + Polynomial.C 12 * (Polynomial.X + 1) ^ 2,
    verify p U, polyVerify p hu, fun x => ?_⟩
  have h := hU x
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none =>
    simp only [steinerTreeSplitGraphsDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨s, -, hs⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ht := h.mpr ⟨_, hs.1.1.1⟩
    simp [SteinerTree.steinerTreeDec, hx] at ht
  | some i =>
    obtain ⟨n, es, r, k⟩ := i
    obtain ⟨hn, hx'⟩ := decode_pair_fields hx
    have he := (decode_pair_fields hx').1
    simp only [SteinerTree.steinerTreeDec, hx, decide_eq_true_eq] at h
    simp only [steinerTreeSplitGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨w, hw, hUw⟩ := h.mp ⟨hi.1, hf⟩
      obtain ⟨C, hl, hc, hcheck⟩ := complete hi
      refine ⟨delimit w ++ (delimit (bitEncode (List.range n)) ++ bitEncode C), ?_, ?_⟩
      · have hlen := short hx hi hl hc
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        dsimp only at hlen
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          hw, decide_true, hUw, Option.isSome_some, Bool.true_and,
          raw_eq hn he (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
        exact hcheck
    · rintro ⟨s, -, hs⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hs
      obtain ⟨⟨⟨hs, V, hv⟩, C, hc⟩, hraw⟩ := hs
      obtain ⟨hw, hf⟩ := h.mpr ⟨_, hs⟩
      rw [raw_eq hn he hv hc] at hraw
      exact ⟨sound hw hraw, hf⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
