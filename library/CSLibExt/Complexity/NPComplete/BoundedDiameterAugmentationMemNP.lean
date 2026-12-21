/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Choose.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BOUNDED DIAMETER AUGMENTATION belongs to NP

Besides an edge list `T` of length at most `K`, the certificate supplies the breadth-first
levels from each source. The verifier checks them locally: every pair has a record `(d, a, b)`
with `d ≤ D`, and unless `a = b` there must be a record from `a` to a neighbour of `b` at a
strictly smaller level. This proves an upper bound on distances even with repeated records.
The verifier never enumerates up to a binary bound. It checks an increasing list of vertices
against the unary input and scans that list twice for coverage.

We reuse the GRAPH COLORING verifier with `n` colours to check the original edge list and the
frame comparisons from MAXIMUM LEAF SPANNING TREE to check the vertex enumeration.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  gcInst natLtRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Level := ℕ × ℕ × ℕ

/-- Binary vertex count, colouring witness, added edges, vertices and BFS records. -/
private abbrev Certificate := ℕ × Edges × Edges × List ℕ × List Level

private def linked (E : Edges) (b p : ℕ) : Bool :=
  E.any fun e => decide (e = (b, p)) || decide (e = (p, b))

private def validLevel (n D : ℕ) (E T : Edges) (R : List Level) (r : Level) : Bool :=
  decide (r.2.2 < n) && !decide (D < r.1) &&
    (decide (r.2.1 = r.2.2) || R.any fun s =>
      decide (s.2.1 = r.2.1) && decide (s.1 < r.1) &&
        (linked E r.2.2 s.2.2 || linked T r.2.2 s.2.2))

private def check (i : BoundedDiameterAugmentationInstance) (c : Certificate) : Bool :=
  let (U, E, D, K) := i
  let (n, C, T, V, R) := c
  U.all id && decide (U.length = n) && GraphColoring.Verification.ok n n E C &&
    decide (0 < D) && decide (D < n) && decide (0 < K) && !decide (K < T.length) &&
    decide (V.length = n) && ascending id V n &&
    (V.all fun a => V.all fun b => R.any fun r => decide (r.2 = (a, b))) &&
    R.all (validLevel n D E T R)

/-! ### Soundness -/

private theorem linked_iff {E : Edges} {b p : ℕ} :
    linked E b p = true ↔ (b, p) ∈ E ∨ (p, b) ∈ E := by
  simp [linked, List.any_eq_true, and_or_left, exists_or]

/-- A raw edge list can only lose edges when loops, repetitions and invalid pairs are ignored. -/
private theorem edge_bound (n : ℕ) (T : Edges) : (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  let f : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
  have h : Sym2.map Fin.val '' (edgeGraph n T).edgeSet ⊆ ↑(T.map f).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      change u ≠ v ∧ ((u.val, v.val) ∈ T ∨ (v.val, u.val) ∈ T) at he
      apply List.mem_toFinset.mpr
      rcases he.2 with h | h
      · exact List.mem_map.mpr ⟨_, h, rfl⟩
      · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
  have hb := Set.ncard_le_ncard h (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    Set.ncard_coe_finset] at hb
  simpa using hb.trans (List.toFinset_card_le _)

private theorem diameter_of_levels {n D : ℕ} {E T : Edges} {R : List Level}
    (hcov : ∀ a b : Fin n, ∃ d, (d, a.val, b.val) ∈ R)
    (hok : ∀ r ∈ R, validLevel n D E T R r = true) :
    (edgeGraph n E ⊔ edgeGraph n T).ediam ≤ (D : ℕ∞) := by
  let G := edgeGraph n E ⊔ edgeGraph n T
  simp only [validLevel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.any_eq_true, linked_iff] at hok
  have bound : ∀ d, ∀ a b : Fin n, (d, a.val, b.val) ∈ R → G.edist a b ≤ (d : ℕ∞) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b hr
      by_cases hab : a = b
      · simp [hab]
      rcases (hok _ hr).2 with he | ⟨⟨k, a', p⟩, hp, ⟨ha, hk⟩, he⟩
      · exact (hab (Fin.ext he)).elim
      dsimp only at ha hk he
      subst a'
      let v : Fin n := ⟨p, (hok _ hp).1.1⟩
      have hv : G.edist v b ≤ 1 := by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
        by_cases h : v = b
        · exact Or.inr h
        left
        apply SimpleGraph.Adj.symm
        rcases he with hE | hT
        · exact Or.inl ⟨Ne.symm h, hE⟩
        · exact Or.inr ⟨Ne.symm h, hT⟩
      calc G.edist a b ≤ G.edist a v + G.edist v b := G.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add (ih k hk a v hp) hv
        _ ≤ d := by exact_mod_cast hk
  refine SimpleGraph.ediam_le_of_edist_le fun a b => ?_
  obtain ⟨d, hd⟩ := hcov a b
  exact (bound d a b hd).trans (Nat.cast_le.mpr (hok _ hd).1.2)

private theorem check_sound {i : BoundedDiameterAugmentationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ BoundedDiameterAugmentationFeasible i := by
  obtain ⟨U, E, D, K⟩ := i
  obtain ⟨n, C, T, V, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.all_eq_true, id_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, rfl⟩, hg⟩, hd⟩, hdn⟩, hk⟩, ht⟩, hv⟩, ha⟩, hc⟩, hr⟩ := h
  refine ⟨⟨hu, (GraphColoring.Verification.sound hg).1, hd, hdn, hk⟩,
    edgeGraph U.length T, (edge_bound _ _).trans ht, diameter_of_levels ?_ hr⟩
  have hasc := (ascending_iff.mp ha).2
  simp only [List.map_id, id_eq] at hasc
  have hv' := fun v : Fin U.length => mem_of_pairwise hasc.1 hasc.2 hv v.isLt
  intro a b
  obtain ⟨⟨d, p⟩, hm, he⟩ := List.any_eq_true.mp (hc _ (hv' a) _ (hv' b))
  have : p = (a.val, b.val) := of_decide_eq_true he
  exact ⟨d, this ▸ hm⟩

/-! ### Completeness and size -/

/-- Choose one orientation for each edge, without enumerating up to the binary budget. -/
private theorem list_of_graph {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ T : Edges, T.length = H.edgeSet.ncard ∧ T.length ≤ n ^ 2 ∧
      (∀ e ∈ T, e.1 < n ∧ e.2 < n) ∧ ∀ u v, H.Adj u v → linked T u.val v.val = true := by
  classical
  let f : Sym2 (Fin n) → ℕ × ℕ := fun e => (e.out.1.val, e.out.2.val)
  refine ⟨H.edgeFinset.toList.map f, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, SimpleGraph.edgeFinset_card,
      Set.fintypeCard_eq_ncard]
  · rw [List.length_map, Finset.length_toList]
    exact H.card_edgeFinset_le_card_choose_two.trans (by
      rw [Fintype.card_fin]; exact Nat.choose_le_pow _ _)
  · intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact ⟨p.out.1.isLt, p.out.2.isLt⟩
  · intro u v h
    have hm : f s(u, v) ∈ H.edgeFinset.toList.map f := List.mem_map.mpr
      ⟨_, Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr h), rfl⟩
    apply linked_iff.mpr
    dsimp only [f] at hm
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left; rwa [h₁, h₂] at hm
    · right; rwa [h₁, h₂] at hm

private theorem levels_of_diameter {n D : ℕ} {E T : Edges} {H : SimpleGraph (Fin n)}
    (hD : D < n) (hT : ∀ u v, H.Adj u v → linked T u.val v.val = true)
    (hd : (edgeGraph n E ⊔ H).ediam ≤ (D : ℕ∞)) :
    ∃ R : List Level, (∀ a b : Fin n, ∃ d, (d, a.val, b.val) ∈ R) ∧
      R.all (validLevel n D E T R) = true ∧ R.length = n ^ 2 ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n := by
  let G := edgeGraph n E ⊔ H
  have : Nonempty (Fin n) := ⟨⟨D, hD⟩⟩
  have hc : G.Connected := G.connected_of_ediam_ne_top (ne_of_lt (hd.trans_lt (by simp)))
  have hb (a b : Fin n) : G.dist a b ≤ D := by
    simpa [SimpleGraph.dist] using ENat.toNat_le_toNat
      (SimpleGraph.ediam_le_iff.mp hd a b) (by simp)
  let R := (List.finRange n ×ˢ List.finRange n).map fun p =>
    (G.dist p.1 p.2, p.1.val, p.2.val)
  have hm (a b : Fin n) : (G.dist a b, a.val, b.val) ∈ R :=
    List.mem_map.mpr ⟨(a, b), by simp, rfl⟩
  refine ⟨R, fun a b => ⟨_, hm a b⟩, List.all_eq_true.mpr ?_,
    by simp [R, sq, List.length_product], ?_⟩
  · intro r hr
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    simp only [validLevel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.any_eq_true]
    refine ⟨⟨b.isLt, hb a b⟩, ?_⟩
    by_cases h : b = a
    · exact Or.inl (congrArg Fin.val h.symm)
    obtain ⟨p, hp, hlt⟩ := SimpleGraph.exists_parent hc h
    refine Or.inr ⟨_, hm a p, ⟨rfl, Nat.lt_of_succ_le hlt.le⟩, ?_⟩
    rcases hp with he | ht
    · exact Or.inl (linked_iff.mpr he.2)
    · exact Or.inr (hT _ _ ht)
  · intro r hr
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hb a b).trans_lt hD, a.isLt, b.isLt⟩

private theorem certificate_size {n m : ℕ} {C T : Edges} {R : List Level}
    (hn : n ≤ m) (hc : C.length ≤ m) (hC : ∀ c ∈ C, c.1 < 2 * m ∧ c.2 < 2 * m)
    (ht : T.length ≤ n ^ 2) (hT : ∀ e ∈ T, e.1 < n ∧ e.2 < n)
    (hr : R.length = n ^ 2) (hR : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n) :
    (bitEncode (n, C, T, List.range n, R)).length ≤ 100 * (m + 1) ^ 3 := by
  have hsize (a : ℕ) (ha : a ≤ m) : a.size ≤ m := Nat.size_le.mpr
    (ha.trans_lt Nat.lt_two_pow_self)
  have eC := GraphColoring.Verification.witness_length_le C _ hC
  have eT := GraphColoring.Verification.witness_length_le T _ hT
  have eV := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ ha => List.mem_range.mp ha)
  have eR := length_encode_list_le R (B := 5 * m + 2) fun r h => by
    obtain ⟨a, b, c⟩ := hR r h
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hsize _ (a.le.trans hn)
    have := hsize _ (b.le.trans hn)
    have := hsize _ (c.le.trans hn)
    omega
  have c' : (bitEncode C).length ≤ m * (6 * (2 * m) + 3) := eC.trans (by gcongr)
  have t' : (bitEncode T).length ≤ m ^ 2 * (6 * m + 3) := eT.trans (by
    have := ht.trans (Nat.pow_le_pow_left hn 2); gcongr)
  have r' : (bitEncode R).length ≤ m ^ 2 * (2 * (5 * m + 2) + 1) := eR.trans (by
    rw [hr]; gcongr)
  have v' : (bitEncode (List.range n)).length ≤ m * (2 * m + 1) := eV.trans (by gcongr)
  change (delimit (bitEncode n) ++ (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode (List.range n)) ++ bitEncode R)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  linarith only [c', t', r', v', hsize _ hn, Nat.zero_le m, Nat.zero_le (m ^ 2),
    Nat.zero_le (m ^ 3)]

private theorem check_complete {x : List Bool} {i : BoundedDiameterAugmentationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : BoundedDiameterAugmentationFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨U, E, D, K⟩ := i
  obtain ⟨hu, he, hd, hdn, hk⟩ := hw
  obtain ⟨H, hK, hdiam⟩ := hf
  dsimp only at hu he hd hdn hk hK hdiam
  have hcol : GraphColoring.GraphColoringFeasible (U.length, E, U.length) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph U.length E).colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete he hcol
  obtain ⟨T, ht, htl, htb, hlink⟩ := list_of_graph H
  obtain ⟨R, hcov, hr, hrl, hrb⟩ := levels_of_diameter (E := E) hdn hlink hdiam
  refine ⟨(U.length, C, T, List.range U.length, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true, id_eq] at hr ⊢
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, trivial⟩, hc⟩, hd⟩, hdn⟩, hk⟩, ht.trans_le hK⟩, List.length_range⟩,
      ?_⟩, ?_⟩, hr⟩
    · exact ascending_iff.mpr ⟨List.ne_nil_of_length_pos (by rw [List.length_range]; omega),
        by simp [List.pairwise_lt_range], fun _ ha => List.mem_range.mp ha⟩
    · intro a ha b hb
      obtain ⟨d, hm⟩ := hcov ⟨a, List.mem_range.mp ha⟩ ⟨b, List.mem_range.mp hb⟩
      exact List.any_eq_true.mpr ⟨_, hm, decide_eq_true rfl⟩
  · have hE := decoded_middle_list_length_le hx
    refine certificate_size (decoded_fst_list_length_le hx) (hcl.trans_le hE) ?_ htl htb hrl hrb
    intro c hc'
    obtain ⟨h₁, h₂⟩ := hcb c hc'
    exact ⟨by omega, by omega⟩

/-! ### Reading the certificate, including noncanonical binary naturals -/

private def joinsRaw (p e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame p)))

private def src (r : List Bool) := firstFrame (afterFrame r)
private def dst (r : List Bool) := afterFrame (afterFrame r)

/-- In context `(r, E, T)`, `s` witnesses a step towards the source of `r`. -/
private def parentRaw (c s : List Bool) : Bool :=
  let r := firstFrame c
  let p := delimit (dst r) ++ dst s
  decide (decodeNat (src s) = decodeNat (src r)) &&
    decide (decodeNat (firstFrame s) < decodeNat (firstFrame r)) &&
    (anyF joinsRaw p (src c) || anyF joinsRaw p (dst c))

/-- Check one record in context `(n, D, R, E, T)`. -/
private def levelRaw (c r : List Bool) : Bool :=
  decide (decodeNat (dst r) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (src c) < decodeNat (firstFrame r)) &&
    (decide (decodeNat (src r) = decodeNat (dst r)) ||
      anyF parentRaw (delimit r ++ afterFrame (dst c)) (firstFrame (dst c)))

private def matchesRaw (p r : List Bool) : Bool :=
  decide (decodeNat (src r) = decodeNat (firstFrame p)) &&
    decide (decodeNat (dst r) = decodeNat (afterFrame p))

private def targetRaw (c b : List Bool) : Bool :=
  anyF matchesRaw (delimit (firstFrame c) ++ b) (afterFrame c)

private def sourceRaw (c a : List Bool) : Bool :=
  allF targetRaw (delimit a ++ afterFrame c) (firstFrame c)

private def fields (U E D K N C T V R : List Bool) : Bool :=
  allF (fun _ b => b.headD false) [] U && frameCountEq N U &&
    GraphColoring.Verification.gcCheck (gcInst N E) C &&
    decide (decodeNat [] < decodeNat D) && decide (decodeNat D < decodeNat N) &&
    decide (decodeNat [] < decodeNat K) && !frameLt K T && frameCountEq N V &&
    all2 natLtRaw [] V (afterFrame V ++ delimit N) && allF sourceRaw (delimit V ++ R) V &&
    allF levelRaw (delimit N ++ (delimit D ++ (delimit R ++ (delimit E ++ T)))) R

private def raw (x w : List Bool) : Bool :=
  fields (firstFrame x) (src x) (firstFrame (dst x)) (afterFrame (dst x))
    (firstFrame w) (src w) (firstFrame (dst w)) (src (dst w)) (dst (dst w))

private theorem joins_decode {E : Edges} {es : List Bool} (h : bitDecode es = some E)
    (u v : List Bool) :
    anyF joinsRaw (delimit u ++ v) es = linked E (decodeNat u) (decodeNat v) := by
  refine anyF_decode h fun e p he => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂, Prod.ext_iff, Bool.decide_and]

private theorem level_fields {r : List Bool} {a : Level} (h : bitDecode r = some a) :
    decodeNat (firstFrame r) = a.1 ∧ decodeNat (src r) = a.2.1 ∧ decodeNat (dst r) = a.2.2 := by
  obtain ⟨hd, hp⟩ := decode_pair_fields h
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  exact ⟨Option.some.inj hd, Option.some.inj hu, Option.some.inj hv⟩

private theorem levels_decode {E T : Edges} {R : List Level} {es ts rs : List Bool}
    (hE : bitDecode es = some E) (hT : bitDecode ts = some T) (hR : bitDecode rs = some R)
    (N D : List Bool) :
    allF levelRaw (delimit N ++ (delimit D ++ (delimit rs ++ (delimit es ++ ts)))) rs =
      R.all (validLevel (decodeNat N) (decodeNat D) E T R) := by
  refine allF_decode hR fun r a ha => ?_
  obtain ⟨hd, hu, hv⟩ := level_fields ha
  simp only [src, dst] at hu hv
  simp only [levelRaw, validLevel, src, dst, firstFrame_delimit, afterFrame_delimit, hd, hu, hv]
  congr 2
  refine anyF_decode hR fun s b hb => ?_
  obtain ⟨hd', hu', hv'⟩ := level_fields hb
  simp only [parentRaw, src, dst, firstFrame_delimit, afterFrame_delimit, joins_decode hE,
    joins_decode hT, hd, hd', hu, hv, show decodeNat (firstFrame (afterFrame s)) = b.2.1 from hu',
    show decodeNat (afterFrame (afterFrame s)) = b.2.2 from hv']

private theorem coverage_decode {V : List ℕ} {R : List Level} {vs rs : List Bool}
    (hV : bitDecode vs = some V) (hR : bitDecode rs = some R) :
    allF sourceRaw (delimit vs ++ rs) vs =
      (V.all fun a => V.all fun b => R.any fun r => decide (r.2 = (a, b))) := by
  refine allF_decode hV fun u a hu => ?_
  simp only [sourceRaw, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hV fun v b hv => ?_
  simp only [targetRaw, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hR fun r p hp => ?_
  obtain ⟨-, h₁, h₂⟩ := level_fields hp
  simp only [matchesRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₂,
    Option.some.inj hu, Option.some.inj hv, Prod.ext_iff, Bool.decide_and]

/-- The raw shift compares successive frames and finally compares the last vertex with `n`. -/
private theorem ascending_decode {V : List ℕ} {vs : List Bool} (hV : bitDecode vs = some V)
    (N : List Bool) :
    all2 natLtRaw [] vs (afterFrame vs ++ delimit N) = ascending id V (decodeNat N) := by
  rw [decode_list_nat] at hV
  obtain ⟨bs, hb, hmap⟩ := Option.map_eq_some_iff.mp hV
  have he : vs = (bs.map delimit).flatten := blocks_decode_sound hb
  have hshift : afterFrame vs ++ delimit N = ((bs.tail ++ [N]).map delimit).flatten := by
    rw [he]
    cases bs <;> simp
  rw [hshift, he, all2_frames]
  change ascending decodeNat bs N = _
  rw [Bool.eq_iff_iff, ascending_iff, ascending_iff, List.map_id, hmap]
  subst V
  simp

private theorem raw_eq {x w : List Bool} {i : BoundedDiameterAugmentationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    raw x w = check i c := by
  obtain ⟨U, E, D, K⟩ := i
  obtain ⟨n, C, T, V, R⟩ := c
  obtain ⟨hu, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, hk⟩ := decode_pair_fields h₂
  obtain ⟨hn, h₃⟩ := decode_pair_fields hw
  obtain ⟨hc, h₄⟩ := decode_pair_fields h₃
  obtain ⟨ht, h₅⟩ := decode_pair_fields h₄
  obtain ⟨hv, hr⟩ := decode_pair_fields h₅
  have hU : allF (fun _ b => b.headD false) [] (firstFrame x) = U.all id := by
    refine allF_decode hu fun b a h => ?_
    rw [bool_eq_of_decode h]; rfl
  have hG : GraphColoring.Verification.gcCheck (gcInst (firstFrame w) (src x)) (src w) =
      GraphColoring.Verification.ok n n E C := by
    simp only [GraphColoring.Verification.gcCheck, gcInst, src, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, hc, Option.map_some]
  simp only [src] at hG
  simp only [raw, fields, hG, check, src, dst, hU, frameCountEq_decode hu, frameLt_decode ht,
    frameCountEq_decode hv, ascending_decode hv, coverage_decode hv hr, levels_decode he ht hr,
    Option.some.inj hn, Option.some.inj hd, Option.some.inj hk]
  rfl

/-! ### Polynomial running time on arbitrary strings -/

private theorem polyLevel : IsPolyTime fun s => levelRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u : IsPolyTime src := a.comp f
  have v : IsPolyTime dst := a.comp a
  have hj : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq u (f.comp f)) (polyNatEq v (f.comp a)))
      (combine Bool.and (polyNatEq u (f.comp a)) (polyNatEq v (f.comp f)))
  have hp : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) := by
    have r := f.comp f
    have p := polyPack (r.comp v) (a.comp v)
    exact combine Bool.and
      (combine Bool.and (polyNatEq (a.comp u) (r.comp u)) (polyNatLt u (r.comp f)))
      (combine Bool.or (polyAnyF hj p (f.comp u)) (polyAnyF hj p (f.comp v)))
  exact combine Bool.and
    (combine Bool.and (polyNatLt (a.comp v) (f.comp f)) (polyNotB (polyNatLt (f.comp u) u)))
    (combine Bool.or (polyNatEq (a.comp u) (a.comp v))
      (polyAnyF hp (polyPack a ((f.comp v).comp a)) ((f.comp v).comp f)))

private theorem polySource : IsPolyTime fun s => sourceRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => matchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq ((a.comp a).comp f) (f.comp f))
      (polyNatEq ((a.comp a).comp a) (f.comp a))
  have ht : IsPolyTime fun s => targetRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hm (polyPack (f.comp f) a) (f.comp a)
  exact polyAllF ht (polyPack a (f.comp a)) (f.comp f)

private theorem polyFields {U E D K N C T V R : List Bool → List Bool}
    (hu : IsPolyTime U) (he : IsPolyTime E) (hd : IsPolyTime D) (hk : IsPolyTime K)
    (hn : IsPolyTime N) (hc : IsPolyTime C) (ht : IsPolyTime T) (hv : IsPolyTime V)
    (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (U s) (E s) (D s) (K s) (N s) (C s) (T s) (V s) (R s) := by
  have a := polyAfterFrame
  have h₀ := polyConst []
  have hU := polyAllF (P := fun _ b => b.headD false) (polyHead a) h₀ hu
  have hG := (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn)
    hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hV := polyAll2 (P := natLtRaw) (polyNatLt (a.comp polyFirstFrame) (a.comp a)) h₀ hv
    (polyAppend (hv.comp a) (hn.comp polyDelimit))
  have hcov := polyAllF polySource (polyPack hv hr) hv
  have hrec := polyAllF polyLevel (polyPack hn (polyPack hd (polyPack hr (polyPack he ht)))) hr
  have hw := combine Bool.and (combine Bool.and hU (polyFrameCountEq hn hu)) hG
  have hb := combine Bool.and (combine Bool.and (combine Bool.and hw (polyNatLt h₀ hd))
    (polyNatLt hd hn)) (polyNatLt h₀ hk)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hb (polyNotB (polyFrameLt hk ht))) (polyFrameCountEq hn hv)) hV) hcov) hrec

private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := BoundedDiameterAugmentationInstance) q.1,
      bitDecode (α := Certificate) q.2 with
  | some i, some c => check i c
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u : IsPolyTime src := a.comp f
  have v : IsPolyTime dst := a.comp a
  have x := f.comp hu
  have w := a.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have he := polyDecodable_list hp
  have hi : PolyDecodable BoundedDiameterAugmentationInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod he hp)
  have hc : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod he (polyDecodable_prod he (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat hp)))))
  have hraw : IsPolyTime fun s => raw (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    polyFields (x.comp f) (x.comp u) ((x.comp v).comp f) ((x.comp v).comp a)
      (w.comp f) (w.comp u) ((w.comp v).comp f) ((w.comp v).comp u) ((w.comp v).comp v)
  have h := combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨X, W⟩ := q
  have heq : bitEncode (X, W) = delimit (bitEncode X) ++ bitEncode W := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  cases hx : bitDecode (α := BoundedDiameterAugmentationInstance) X with
  | none => simp
  | some i =>
    cases hw : bitDecode (α := Certificate) W with
    | none => simp
    | some c => simp [raw_eq hx hw]

/-- **BOUNDED DIAMETER AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedDiameterAugmentation_mem_NP :
    boundedDiameterAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedDiameterAugmentationInstance) x with
  | none => simp [boundedDiameterAugmentationDec, verify, hx]
  | some i =>
    simp only [boundedDiameterAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, by simp [verify, hx, bitDecode_bitEncode, hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hw] at hv
      | some c => exact check_sound (i := i) (c := c) (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
