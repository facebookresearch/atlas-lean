/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# NP membership for fixed-length edge-disjoint paths

A certificate lists one frame per path. We read just the first `K + 1` vertex positions
of each payload, with the default of `frameAt` for missing positions. Thus even arbitrary
payloads describe vertex sequences. We reject duplicate payloads and compare the unordered
edges of every two different payloads. This also rules out differently encoded copies of
the same path. The number of paths is bounded by the number of input edges, not just by
the possibly exponentially large vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaximumFixedLengthDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp (edgeGraph)

private def Fits (n : ℕ) (E : List (ℕ × ℕ)) (s t K : ℕ) (v : ℕ → ℕ) : Prop :=
  v 0 = s ∧ v K = t ∧ (∀ i ≤ K, v i < n) ∧ (∀ i ≤ K, ∀ j ≤ K, v i = v j → i = j) ∧
    ∀ i < K, (v i, v (i + 1)) ∈ E ∨ (v (i + 1), v i) ∈ E

private def Separate (K : ℕ) (v u : ℕ → ℕ) : Prop :=
  ∀ i < K, ∀ j < K, s(v i, v (i + 1)) ≠ s(u j, u (j + 1))

private theorem realise {n : ℕ} {E : List (ℕ × ℕ)} {s t : Fin n} {K : ℕ} {v : ℕ → ℕ}
    (h : Fits n E s t K v) :
    ∃ p : (edgeGraph n E).Path s t, p.val.length = K ∧
      ∀ i ≤ K, (p.val.getVert i).val = v i := by
  induction K generalizing s v with
  | zero =>
    have he : s = t := Fin.ext (h.1.symm.trans h.2.1)
    subst t
    refine ⟨⟨.nil, by simp⟩, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h.1.symm
  | succ K ih =>
    obtain ⟨hs, ht, hb, hinj, he⟩ := h
    let a : Fin n := ⟨v 1, hb 1 (by omega)⟩
    have ha : (edgeGraph n E).Adj s a := by
      refine ⟨fun eq => ?_, ?_⟩
      · have := hinj 0 (by omega) 1 (by omega) (hs.trans (congrArg Fin.val eq))
        omega
      · simpa only [hs] using he 0 (by omega)
    obtain ⟨p, hp, hv⟩ := ih (s := a) (v := fun j => v (j + 1))
      ⟨rfl, ht, fun i hi => hb _ (by omega), fun i hi j hj hij =>
        Nat.succ.inj (hinj _ (by omega) _ (by omega) hij), fun i hi => he _ (by omega)⟩
    let q := SimpleGraph.Walk.cons ha p.val
    have hq : q.length = K + 1 := by simp [q, hp]
    have hval : ∀ i ≤ K + 1, (q.getVert i).val = v i := by
      rintro (_ | i) hi
      · exact hs.symm
      · simp only [q, SimpleGraph.Walk.getVert_cons_succ]
        exact hv i (by omega)
    refine ⟨⟨q, (SimpleGraph.Walk.IsPath.getVert_injOn_iff q).mp ?_⟩, hq, hval⟩
    intro i hi j hj hij
    change i ≤ q.length at hi
    change j ≤ q.length at hj
    rw [hq] at hi hj
    exact hinj i hi j hj (by rw [← hval i hi, ← hval j hj, hij])

private def vertex (p : List Bool) (i : ℕ) : ℕ := decodeNat (frameAt (encodeNat i) p)

private def Certified (n : ℕ) (E : List (ℕ × ℕ)) (s t J K : ℕ) (ps : List (List Bool)) : Prop :=
  ps.length = J ∧ ps.Nodup ∧ (∀ p ∈ ps, Fits n E s t K (vertex p)) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → Separate K (vertex p) (vertex q)

private theorem sound {n s t J K : ℕ} {E : List (ℕ × ℕ)} {ps : List (List Bool)}
    (hs : s < n) (ht : t < n) (h : Certified n E s t J K ps) :
    EdgeDisjointFeasible (n, E, s, t, J, K) := by
  obtain ⟨rfl, hn, hv, hd⟩ := h
  choose P hlen hval using fun j : Fin ps.length =>
    realise (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) (hv _ (ps.get_mem j))
  refine ⟨hs, ht, P, ?_, hlen⟩
  change IsEdgeDisjointSTPaths P
  intro i j hij e hi hj
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp hj
  rw [SimpleGraph.Walk.getElem_edges] at hea heb
  have hak : a < K := by rw [← hlen i]; simpa using ha
  have hbk : b < K := by rw [← hlen j]; simpa using hb
  apply hd _ (ps.get_mem i) _ (ps.get_mem j) (fun eq => hij (hn.get_inj_iff.mp eq)) a hak b hbk
  rw [← hval i a hak.le, ← hval i (a + 1) hak, ← hval j b hbk.le, ← hval j (b + 1) hbk]
  exact congrArg (Sym2.map Fin.val) (hea.trans heb.symm)

private theorem vertex_code {K : ℕ} (f : Fin (K + 1) → ℕ) {i : ℕ} (hi : i ≤ K) :
    vertex (bitEncode (List.ofFn f)) i = f ⟨i, Nat.lt_succ_of_le hi⟩ := by
  have h : decodeNat (encodeNat i) = i := Option.some.inj (bitDecode_bitEncode i)
  have hb : decodeNat (encodeNat i) < (List.ofFn f).length := by simp [h, hi]
  have he : decodeNat (frameAt (encodeNat i) (bitEncode (List.ofFn f))) =
      (List.ofFn f)[decodeNat (encodeNat i)] :=
    Option.some.inj (frameAt_decode (bitDecode_bitEncode _) hb)
  rw [vertex, he, List.getElem_ofFn]
  exact congrArg f (Fin.ext h)

private theorem complete {n s t J K : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode x = some (n, E, s, t, J)) (hK : 0 < K)
    (h : EdgeDisjointFeasible (n, E, s, t, J, K)) :
    ∃ ps, Certified n E s t J K ps ∧
      (ps.map delimit).flatten.length ≤ x.length * (2 * ((K + 1) * (2 * x.length + 1)) + 1) := by
  classical
  obtain ⟨hs, ht, P, hd, hl⟩ := h
  change Fin J → (edgeGraph n E).Path ⟨s, hs⟩ ⟨t, ht⟩ at P
  change ∀ j, (P j).val.length = K at hl
  let f (j : Fin J) (i : Fin (K + 1)) := ((P j).val.getVert i.val).val
  let row (j : Fin J) := List.ofFn (f j)
  let code (j : Fin J) := bitEncode (row j)
  have readAt (j : Fin J) (i : ℕ) (hi : i ≤ K) :
      vertex (code j) i = ((P j).val.getVert i).val := vertex_code (f j) hi
  have fit (j : Fin J) : Fits n E s t K (vertex (code j)) := by
    refine ⟨?_, ?_, fun i hi => ?_, fun a ha b hb eq => ?_, fun a ha => ?_⟩
    · rw [readAt j 0 (by omega), SimpleGraph.Walk.getVert_zero]
    · rw [readAt j K le_rfl, ← hl j, SimpleGraph.Walk.getVert_length]
    · rw [readAt j i hi]
      exact Fin.isLt _
    · rw [readAt j a ha, readAt j b hb] at eq
      exact (P j).property.getVert_injOn (show a ≤ (P j).val.length by rwa [hl])
        (show b ≤ (P j).val.length by rwa [hl]) (Fin.ext eq)
    · rw [readAt j a ha.le, readAt j (a + 1) ha]
      exact ((P j).val.adj_getVert_succ (show a < (P j).val.length by rwa [hl])).2
  have sep (i j : Fin J) (hne : i ≠ j) : Separate K (vertex (code i)) (vertex (code j)) := by
    intro a ha b hb he
    rw [readAt i a ha.le, readAt i (a + 1) ha, readAt j b hb.le, readAt j (b + 1) hb] at he
    have he' : s((P i).val.getVert a, (P i).val.getVert (a + 1)) =
        s((P j).val.getVert b, (P j).val.getVert (b + 1)) :=
      Sym2.map.injective Fin.val_injective he
    exact hd i j hne _ (((P i).val.mk_mem_edges_iff_exists).mpr ⟨a, by rwa [hl], he'⟩)
      (((P j).val.mk_mem_edges_iff_exists).mpr ⟨b, by rwa [hl], rfl⟩)
  have inj : Function.Injective code := by
    intro i j hij
    by_contra hne
    exact sep i j hne 0 hK 0 hK (by rw [hij])
  refine ⟨List.ofFn code, ⟨List.length_ofFn, List.nodup_ofFn.mpr inj, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact fit j
  · intro p hp q hq hne
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact sep i j fun eq => hne (congrArg code eq)
  · -- Distinct first edges give a bound in terms of the actual input, even for sparse graphs.
    let first (i : Fin J) := s(vertex (code i) 0, vertex (code i) 1)
    let edges := E.map fun e => s(e.1, e.2)
    have hJ : J ≤ x.length := by
      have hcard : (Finset.univ : Finset (Fin J)).card ≤ edges.toFinset.card := by
        apply Finset.card_le_card_of_injOn first
        · intro i _
          apply List.mem_toFinset.mpr
          rcases (fit i).2.2.2.2 0 hK with he | he
          · exact List.mem_map.mpr ⟨_, he, rfl⟩
          · exact List.mem_map.mpr ⟨_, he, Sym2.eq_swap⟩
        · intro i _ j _ eq
          exact by_contra fun hne => sep i j hne 0 hK 0 hK eq
      have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
      exact le_trans (by simpa [edges] using hcard.trans (List.toFinset_card_le edges)) hE
    have hn : n.size ≤ x.length := by
      obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
      rw [← show decodeNat a = n from Option.some.inj ha, List.length_append, length_delimit]
      have := MinimumEquivalentDigraph.size_decodeNat_le a
      omega
    have hb := MinimumEquivalentDigraph.length_encode_list_le (List.ofFn row)
      ((K + 1) * (2 * x.length + 1)) (by
        intro r hr
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
        have hrlen : (row i).length = K + 1 := List.length_ofFn
        rw [← hrlen] -- use the bound once per encoded vertex
        apply list_nat_encode_length_le
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (Nat.size_le_size (Fin.isLt _).le).trans hn)
    change (((List.ofFn row).map bitEncode).map delimit).flatten.length ≤ _ at hb
    rw [List.map_ofFn, List.length_ofFn] at hb
    exact hb.trans (Nat.mul_le_mul_right _ hJ)

/-! ### Reading the two lists of frames -/

-- The same unordered-edge comparison serves for adjacency and for disjointness.
private def sameEdge (a b c d : List Bool) : Bool :=
  (decide (decodeNat a = decodeNat c) && decide (decodeNat b = decodeNat d)) ||
    (decide (decodeNat a = decodeNat d) && decide (decodeNat b = decodeNat c))

private theorem sameEdge_iff (a b c d : List Bool) : sameEdge a b c d = true ↔
    s(decodeNat a, decodeNat b) = s(decodeNat c, decodeNat d) := by
  simp [sameEdge]

private def matchEdge (key e : List Bool) : Bool :=
  sameEdge (firstFrame key) (afterFrame key) (firstFrame e) (afterFrame e)

private theorem matchEdge_iff {E : List (ℕ × ℕ)} {r : List Bool} (h : bitDecode r = some E)
    (a b : List Bool) : anyF matchEdge (delimit a ++ b) r = true ↔
    (decodeNat a, decodeNat b) ∈ E ∨ (decodeNat b, decodeNat a) ∈ E := by
  have he : anyF matchEdge (delimit a ++ b) r = E.any (fun e =>
      decide (s(decodeNat a, decodeNat b) = s(e.1, e.2))) := by
    apply anyF_decode h
    intro w e hw
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hw
    rw [matchEdge, firstFrame_delimit, afterFrame_delimit, Bool.eq_iff_iff, sameEdge_iff,
      Option.some.inj h₁, Option.some.inj h₂, decide_eq_true_iff]
  rw [he, List.any_eq_true]
  simp only [decide_eq_true_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨u,v⟩, hm, h'⟩
    dsimp only at h'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (hm | hm)
    · exact ⟨_, hm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, hm, Or.inr ⟨rfl, rfl⟩⟩

private def pos (p : List Bool) (i : ℕ) := frameAt (encodeNat i) p

private def pathCheck (K : ℕ) (x p : List Bool) : Bool :=
  let y := afterFrame (afterFrame x)
  decide (vertex p 0 = decodeNat (firstFrame y)) &&
    decide (vertex p K = decodeNat (firstFrame (afterFrame y))) &&
    (List.range (K + 1)).all (fun i => decide (vertex p i < decodeNat (firstFrame x))) &&
    (List.range (K + 1)).all (fun i => (List.range (K + 1)).all fun j =>
      !decide (vertex p i = vertex p j) || decide (i = j)) &&
    (List.range K).all fun i =>
      anyF matchEdge (delimit (pos p i) ++ pos p (i + 1)) (firstFrame (afterFrame x))

private theorem pathCheck_iff {n s t J : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode x = some (n, E, s, t, J)) (K : ℕ) (p : List Bool) :
    pathCheck K x p = true ↔ Fits n E s t K (vertex p) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hr⟩ := decode_pair_fields hr
  obtain ⟨hs, hr⟩ := decode_pair_fields hr
  obtain ⟨ht, -⟩ := decode_pair_fields hr
  simp only [pathCheck, Fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Option.some.inj hn, Option.some.inj hs, Option.some.inj ht, matchEdge_iff he,
    ← imp_iff_not_or, and_assoc]
  rfl

-- The two-frame multiplicity test compares the whole payloads, not just decoded vertices.
private def pairCheck (K : ℕ) (p q : List Bool) : Bool :=
  !countCheck false (delimit p ++ delimit q) [true, true] ||
    (List.range K).all fun i => (List.range K).all fun j =>
      !sameEdge (pos p i) (pos p (i + 1)) (pos q j) (pos q (j + 1))

private theorem distinct_iff {w : List Bool} {ps : List (List Bool)}
    (hw : undelimitBlocks w = some ps) : countCheck false w [true, true] = true ↔ ps.Nodup := by
  simp only [countCheck, hw, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
  exact forall_congr' fun p => forall_congr' fun hp => by
    have := List.count_pos_iff.mpr hp
    omega

private theorem pairCheck_iff (K : ℕ) (p q : List Bool) :
    pairCheck K p q = true ↔ (p ≠ q → Separate K (vertex p) (vertex q)) := by
  have h : undelimitBlocks (delimit p ++ delimit q) = some [p, q] := by
    simpa using undelimitBlocks_flatten_delimit [p, q]
  simp only [pairCheck, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    distinct_iff h, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
    List.not_mem_nil, not_false_eq_true, List.all_eq_true, List.mem_range, sameEdge_iff,
    ← imp_iff_not_or]
  rfl

private def rowsCheck (K : ℕ) (x w : List Bool) : Bool :=
  frameCountEq (afterFrame (afterFrame (afterFrame (afterFrame x)))) w &&
    countCheck false w [true, true] && allF (pathCheck K) x w &&
    allF (fun r p => allF (pairCheck K) p r) w w

private theorem rowsCheck_iff {x : List Bool} {n s t J : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, s, t, J)) (K : ℕ) (w : List Bool) :
    rowsCheck K x w = true ↔ ∃ ps, undelimitBlocks w = some ps ∧ Certified n E s t J K ps := by
  have hj := (decode_pair_fields (decode_pair_fields (decode_pair_fields
    (decode_pair_fields hx).2).2).2).2
  cases hw : undelimitBlocks w with
  | none => simp [rowsCheck, frameCountEq, hw]
  | some ps =>
    simp only [rowsCheck, frameCountEq, hw, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.inj hj, distinct_iff hw, allF, List.all_eq_true, pathCheck_iff hx,
      pairCheck_iff, Option.some.injEq, exists_eq_left', Certified, and_assoc]

-- Giving each vertex its own number as colour tests exactly that the edge list is simple.
open GraphColoring.Verification in
private theorem graphCheck_iff {N R : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode R = some E) :
    gcCheck (delimit N ++ (delimit R ++ N)) R = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit R ++ N)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  rw [gcCheck, hd, he]
  refine ⟨fun h => (GraphColoring.Verification.sound (n := n) (K := n) (es := E)
    (cs := E) h).1, fun h => ?_⟩
  obtain ⟨hnd, hb⟩ := h
  have hr : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map E id
  simp only [ok, hr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_map, List.all_eq_true, Function.comp_apply, single_iff, allPairs_iff,
    List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he' => ?_⟩, ?_⟩
  · obtain ⟨ha, hb', hne, -⟩ := hb e he'
    exact ⟨ha, hb', ha, hb', hne, hne⟩
  · apply hnd.imp_of_mem
    intro a b ha _ hne
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hb a ha).2.2.2 (by rwa [show (a.2, a.1) = b from Prod.ext h.2 h.1])

private def inputCheck (K : ℕ) (x : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let y := afterFrame (afterFrame x)
  let S := firstFrame y
  let T := firstFrame (afterFrame y)
  let J := afterFrame (afterFrame y)
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    !decide (decodeNat S = decodeNat T) && decide (decodeNat [] < decodeNat J) &&
    !decide (decodeNat N < decodeNat J) && !decide (decodeNat N < decodeNat (encodeNat K))

private theorem inputCheck_iff {x : List Bool} {n s t J K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, s, t, J)) (hK : 0 < K) :
    inputCheck K x = true ↔ WellFormed (n, E, s, t, J, K) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hr⟩ := decode_pair_fields hr
  obtain ⟨hs, hr⟩ := decode_pair_fields hr
  obtain ⟨ht, hj⟩ := decode_pair_fields hr
  have hk : decodeNat (encodeNat K) = K := Option.some.inj (bitDecode_bitEncode K)
  simp only [inputCheck, Bool.and_eq_true, graphCheck_iff hn he, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Option.some.inj hn, Option.some.inj hs,
    Option.some.inj ht, Option.some.inj hj, hk, WellFormed, GraphColoring.WellFormed, hK,
    true_and, and_assoc]
  rfl

private def verify (K : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FixedLengthInstance) q.1).isSome && inputCheck K q.1 && rowsCheck K q.1 q.2

/-! ### Polynomial time on the original bitstrings -/

-- These conjunctions are indexed by a fixed list, independent of the input.
private theorem polyConjunction (l : List ℕ) {P : List Bool → ℕ → Bool}
    (h : ∀ i, IsPolyTime fun x => P x i) : IsPolyTime fun x => l.all (P x) := by
  induction l with
  | nil => exact polyHead (polyConst [true])
  | cons i l ih => exact combine Bool.and (h i) ih

private theorem polySameEdge {a b c d : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun x => sameEdge (a x) (b x) (c x) (d x) :=
  combine Bool.or (combine Bool.and (polyNatEq ha hc) (polyNatEq hb hd))
    (combine Bool.and (polyNatEq ha hd) (polyNatEq hb hc))

private theorem polyPathCheck (K : ℕ) :
    IsPolyTime fun x => pathCheck K (firstFrame x) (afterFrame x) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hy := (hF.comp hA).comp hA
  have hv (i : ℕ) : IsPolyTime fun x => pos (afterFrame x) i :=
    polyFrameAt (polyConst (encodeNat i)) hA
  have hMatch : IsPolyTime fun s => matchEdge (firstFrame s) (afterFrame s) :=
    polySameEdge (hF.comp hF) (hF.comp hA) (hA.comp hF) (hA.comp hA)
  unfold pathCheck
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hv 0) (hy.comp hF)) (polyNatEq (hv K) ((hy.comp hA).comp hF)))
    (polyConjunction _ fun i => polyNatLt (hv i) (hF.comp hF))) ?_) ?_
  · exact polyConjunction _ fun i => polyConjunction _ fun j =>
      combine Bool.or (polyNotB (polyNatEq (hv i) (hv j))) (polyHead (polyConst [decide (i = j)]))
  · exact polyConjunction _ fun i =>
      polyAnyF hMatch (polyPack (hv i) (hv (i + 1))) ((hF.comp hA).comp hF)

private theorem polyRowsCheck (K : ℕ) {X W : List Bool → List Bool}
    (hx : IsPolyTime X) (hw : IsPolyTime W) : IsPolyTime fun x => rowsCheck K (X x) (W x) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun x => pairCheck K (firstFrame x) (afterFrame x) := by
    have hEq := (polyPair (polyPack hF (hA.comp polyDelimit)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)
    unfold pairCheck
    refine combine Bool.or (polyNotB hEq) ?_
    exact polyConjunction _ fun i => polyConjunction _ fun j => polyNotB
      (polySameEdge (polyFrameAt (polyConst (encodeNat i)) hF)
        (polyFrameAt (polyConst (encodeNat (i + 1))) hF) (polyFrameAt (polyConst (encodeNat j)) hA)
        (polyFrameAt (polyConst (encodeNat (j + 1))) hA))
  have hJ := (((hx.comp hA).comp hA).comp hA).comp hA
  have hd := (polyPair hw (polyConst [true, true])).comp (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq hJ hw) hd)
    (polyAllF (polyPathCheck K) hx hw))
    (polyAllF (P := fun r p => allF (pairCheck K) p r) (polyAllF hp hA hF) hw hw)

private theorem polyInputCheck (K : ℕ) {X : List Bool → List Bool} (hx : IsPolyTime X) :
    IsPolyTime fun x => inputCheck K (X x) := by
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hy := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hs := hy.comp polyFirstFrame
  have ht := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hj := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hg := (polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hg (polyNatLt hs hn)) (polyNatLt ht hn))
    (polyNotB (polyNatEq hs ht))) (polyNatLt (polyConst []) hj)) (polyNotB (polyNatLt hn hj)))
    (polyNotB (polyNatLt hn (polyConst (encodeNat K))))

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd : PolyDecodable FixedLengthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hd _ hx) (polyInputCheck K hx))
    (polyRowsCheck K hx hw)) ?_
  rintro ⟨a,b⟩
  rw [show bitEncode (a,b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **MAXIMUM FIXED-LENGTH EDGE-DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthEdgeDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    fixedLengthDec K ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (2 * (C (K + 1) * (2 * X + 1)) + 1), verify K, polyVerify K, fun x => ?_⟩
  have hk : 0 < K := by omega
  cases hx : bitDecode (α := FixedLengthInstance) x with
  | none => simp [fixedLengthDec, hx, verify]
  | some i =>
    obtain ⟨n, E, s, t, J⟩ := i
    simp only [fixedLengthDec, hx, decide_eq_true_eq, verify, Option.isSome_some, Bool.true_and,
      Bool.and_eq_true, inputCheck_iff hx hk, rowsCheck_iff hx, withLength]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ps, hc, hb⟩ := complete hx hk hf
      exact ⟨_, by simpa using hb, hw, ps, undelimitBlocks_flatten_delimit ps, hc⟩
    · rintro ⟨w, -, hw, ps, -, hc⟩
      exact ⟨hw, sound hw.2.1 hw.2.2.1 hc⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK
