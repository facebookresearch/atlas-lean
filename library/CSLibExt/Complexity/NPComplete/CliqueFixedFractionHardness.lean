/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueFixedFractionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Reducing SAT to CLIQUE of linear size

Start with Karp's graph on `n` vertices and target `k`. Put `t = n + k + 2`. Prepend
`p * t - k` vertices adjacent to one another and to every old vertex, then add isolated
vertices to reach `q * t` vertices. The threshold is now `p * t`, at least two, so no
isolated vertex can help reach it. The order of Karp's pair bits makes the first step
just a prefix of ones; the second changes only the vertex count in the edge-list encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### Unary arithmetic and conversion to edge lists -/

private abbrev Word := List Bool
private abbrev unary (n : ℕ) := List.replicate n true

-- Select the leading unary number or the remaining suffix after its delimiter.
private def splitNum (front : Bool) := scan (fun before b =>
  (before && b, if before then (if front && b then [true] else [])
    else if front then [] else [b])) (fun _ => []) true

private theorem splitNum_eq (front : Bool) (n : ℕ) (r : Word) :
    splitNum front (unary n ++ false :: r) = if front then unary n else r := by
  unfold splitNum unary
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan]
    cases front <;> induction r <;> simp_all [scan]
  | succ n ih =>
    cases front
    · exact ih
    · exact congrArg (true :: ·) ih

private theorem polySplit (front : Bool) : IsPolyTime (splitNum front) := polyScan _ _ _

private theorem polyCopies (w r : Word) :
    IsPolyTime (fun x : Word => (List.replicate x.length w).flatten ++ r) := by
  have h : (fun x : Word => (List.replicate x.length w).flatten ++ r) =
      scan (fun (_ : Unit) _ => ((), w)) (fun _ => r) () := by
    funext x
    induction x <;> simp_all [scan, List.replicate_succ]
  rw [h]
  exact polyScan _ _ _

private theorem polyFixed (w : Word) : IsPolyTime (fun _ : Word => w) := by
  simpa using polyCopies [] w

private theorem polySize (c : ℕ) : IsPolyTime (fun x : Word => unary (c * x.length)) := by
  have h (x : Word) : unary (c * x.length) = (List.replicate x.length (unary c)).flatten := by
    induction x with
    | nil => simp [unary]
    | cons b l ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm, unary, List.replicate_add,
        List.replicate_succ, List.flatten_cons, ← ih]
  simpa only [h, List.append_nil] using polyCopies (unary c) []

private def pack (k n b : Word) := k ++ ([false] ++ (n ++ ([false] ++ b)))

private theorem polyPack {k n b : Word → Word} (hk : IsPolyTime k) (hn : IsPolyTime n)
    (hb : IsPolyTime b) : IsPolyTime (fun x => pack (k x) (n x) (b x)) :=
  polyAppend hk (polyAppend (polyFixed [false]) (polyAppend hn (polyAppend (polyFixed [false]) hb)))

-- The independent-set to vertex-cover converter subtracts the two unary headers.
private def diff (m n : Word) := splitNum true (isToVc (pack n m []))

private theorem polyDiff {m n : Word → Word} (hm : IsPolyTime m) (hn : IsPolyTime n) :
    IsPolyTime (fun x => diff (m x) (n x)) :=
  ((polyPack hn hm (polyFixed [])).comp isPolyTime_isToVc).comp (polySplit true)

private theorem diff_eq {m n : ℕ} (h : n ≤ m) : diff (unary m) (unary n) = unary (m - n) := by
  change splitNum true (isToVc (encodeKG n m [])) = _
  simp only [isToVc, decodeKG_encodeKG, h, ↓reduceIte]
  simp only [encodeKG, splitNum_eq, ↓reduceIte]

-- A single dummy clause of length n makes Karp's machine emit one bit per pair.
private def dummy (x : Word) := [true, false] ++
  (unary x.length ++ ([false] ++ (List.replicate x.length (encodeLit (0, true))).flatten))

private def pairCount (x : Word) :=
  unary (splitNum false (splitNum false (reduceClique (dummy x)))).length

private theorem polyPairCount : IsPolyTime pairCount := by
  have hsize : IsPolyTime (fun x : Word => unary x.length) := by simpa using polySize 1
  have hd : IsPolyTime dummy := polyAppend (polyFixed [true, false]) (polyAppend hsize
    (polyAppend (polyFixed [false]) (by simpa using polyCopies (encodeLit (0, true)) [])))
  exact (((hd.comp isPolyTime_reduceClique).comp (polySplit false)).comp (polySplit false)).comp
    hsize

private theorem pairCount_eq (n : ℕ) : pairCount (unary n) = unary (pairs n).length := by
  let φ := [List.replicate n (0, true)]
  have hd : dummy (unary n) = encodeCNF φ := by
    simp [dummy, unary, φ, encodeCNF, encodeClause, List.flatMap_replicate]
  have hl : (occs φ).length = n := by
    simpa [φ] using congrArg List.length (EmitClique.occs_snd φ)
  rw [pairCount, hd, reduceClique, decodeCNF_encodeCNF]
  change unary (splitNum false (splitNum false (toClique φ))).length = _
  simp only [toClique, encodeKG, splitNum_eq, Bool.false_eq_true, ↓reduceIte, cliqueBits,
    List.length_map, hl]

-- Use the target field of the densest-subgraph conversion to encode the *total* number
-- of vertices, independently of the number used for the adjacency matrix.
private def convert (x : Word) : Word :=
  let rest := field false true (cliqueToDensest x)
  delimit (field true false (field false true rest)) ++ field true false rest

private theorem polyConvert : IsPolyTime convert := by
  have hr := isPolyTime_cliqueToDensest.comp (polyField false true)
  exact polyAppend (((hr.comp (polyField false true)).comp (polyField true false)).comp polyDelimit)
    (hr.comp (polyField true false))

private theorem convert_eq (N m : ℕ) {b : Word} (hb : b.length = (pairs m).length) :
    convert (encodeKG N m b) = bitEncode (N, edgesOfBits m b) := by
  unfold convert cliqueToDensest
  rw [decodeKG_encodeKG]
  simp only [hb, ↓reduceIte]
  change (let rest := field false true (delimit (bitEncode m) ++
    (delimit (bitEncode (edgesOfBits m b)) ++ (delimit (bitEncode N) ++ bitEncode (N.choose 2))))
    delimit (field true false (field false true rest)) ++ field true false rest) = _
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rfl

private def padKG (p q : ℕ) (x : Word) : Word :=
  let k := splitNum true x
  let n := splitNum true (splitNum false x)
  let t := (n ++ k ++ [true, true]).length
  let m := n ++ diff (unary (p * t)) k
  let extra := diff (pairCount m) (pairCount n)
  convert (pack (unary (q * t)) m (extra ++ splitNum false (splitNum false x)))

private theorem polyPadKG (p q : ℕ) : IsPolyTime (padKG p q) := by
  have hk := polySplit true
  have hn := (polySplit false).comp hk
  have ht := polyAppend (polyAppend hn hk) (polyFixed [true, true])
  have hm := polyAppend hn (polyDiff (ht.comp (polySize p)) hk)
  have hb := polyAppend (polyDiff (hm.comp polyPairCount) (hn.comp polyPairCount))
    ((polySplit false).comp (polySplit false))
  exact (polyPack (ht.comp (polySize q)) hm hb).comp polyConvert

/-! ### Padding the pair bits -/

private abbrev Table := ℕ × ℕ → Bool

private def joined (a : ℕ) (f : Table) (e : ℕ × ℕ) : Bool :=
  if e.1 < a then true else f (e.1 - a, e.2 - a)

private theorem pair_mono (n a : ℕ) : (pairs n).length ≤ (pairs (n + a)).length := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => rw [← Nat.add_assoc, length_pairs_succ]; omega

private theorem joined_bits (n a : ℕ) (f : Table) :
    (pairs (n + a)).map (joined a f) =
      unary ((pairs (n + a)).length - (pairs n).length) ++ (pairs n).map f := by
  induction a with
  | zero => simp [unary, joined]
  | succ a ih =>
    rw [← Nat.add_assoc, length_pairs_succ, KGVerify.pairs_succ, List.map_append,
      List.map_map, List.map_map]
    have hs : joined (a + 1) f ∘ (fun e : ℕ × ℕ => (e.1 + 1, e.2 + 1)) = joined a f := by
      funext e
      simp [joined]
    have hl : (pairs (n + a)).length + (n + a) - (pairs n).length =
        n + a + ((pairs (n + a)).length - (pairs n).length) := by
      have := pair_mono n a
      omega
    rw [hs, ih, hl, unary, unary, List.replicate_add, List.append_assoc]
    congr 1
    simp [Function.comp_def, joined, List.map_const']

private def padded (N n a : ℕ) (f : Table) : CliqueFixedFractionInstance :=
  (N, edgesOfBits (n + a) ((pairs (n + a)).map (joined a f)))

private theorem padKG_eq (p q n k t a : ℕ) (f : Table)
    (ht : t = n + k + 2) (hk : k ≤ p * t) (ha : a = p * t - k) :
    padKG p q (encodeKG k n ((pairs n).map f)) = bitEncode (padded (q * t) n a f) := by
  have hl : (unary n ++ unary k ++ [true, true]).length = t := by simp [unary, ht]
  simp only [padKG, encodeKG, splitNum_eq, Bool.false_eq_true, ↓reduceIte, hl, diff_eq hk, ← ha]
  simp only [← List.replicate_add, pairCount_eq, diff_eq (pair_mono n a), ← joined_bits]
  exact convert_eq (q * t) (n + a) (List.length_map _)

-- Change only the vertex count. An increasing pair remains an edge exactly if its larger
-- endpoint is in the original range and the corresponding bit is set.
private theorem listed_clique (N m l : ℕ) (f : Table) :
    (∃ s, (edgeGraph N (edgesOfBits m ((pairs m).map f))).IsNClique l s) ↔
      ∃ S : Finset ℕ, (∀ i ∈ S, i < N) ∧ S.card = l ∧
        ∀ i ∈ S, ∀ j ∈ S, i < j → j < m ∧ f (i, j) = true := by
  let g : Table := fun e => decide (e.2 < m) && f e
  have he : edgeGraph N (edgesOfBits m ((pairs m).map f)) = toGraph N ((pairs N).map g) := by
    have aux (i j : Fin N) (hij : i < j) :
        (edgeGraph N (edgesOfBits m ((pairs m).map f))).Adj i j ↔
          (toGraph N ((pairs N).map g)).Adj i j := by
      have h : i.val < j.val := hij
      have hr : (j.val, i.val) ∉ edgesOfBits m ((pairs m).map f) :=
        fun hx => h.not_gt (edge_increasing hx).1
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      simp only [toGraph, hij.ne, ne_eq, not_false_eq_true, true_and, hr, or_false,
        adjBits_map_pairs g h j.isLt, g, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hj : j.val < m
      · rw [mem_edges (List.length_map _) h hj, adjBits_map_pairs f h hj, and_iff_right hj]
      · exact iff_of_false (fun hx => hj (edge_increasing hx).2) (fun hx => hj hx.1)
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact aux i j hij
    · simp
    · exact (SimpleGraph.adj_comm _ i j).trans ((aux j i hji).trans (SimpleGraph.adj_comm _ j i))
  rw [he, exists_natClique_iff]
  refine exists_congr fun S => and_congr_right fun hb => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
    forall_congr' fun hj => forall_congr' fun hij => by
      rw [adjBits_map_pairs g hij (hb j hj)]
      simp [g]

/-! ### Correctness -/

private theorem padded_iff (n k a N : ℕ) (f : Table) (hN : n + a ≤ N) (ht : 1 < a + k) :
    (∃ s, (toGraph n ((pairs n).map f)).IsNClique k s) ↔
      ∃ l, a + k ≤ l ∧ ∃ s, (Graph (padded N n a f)).IsNClique l s := by
  simp only [exists_natClique_iff, Graph, padded, listed_clique]
  constructor
  · rintro ⟨S, hS, hc, h⟩
    let U := S.image (a + ·)
    have hd : Disjoint (Finset.range a) U := by
      rw [Finset.disjoint_left]
      intro i hi hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_range.mp hi).not_ge (Nat.le_add_right _ _)
    have bound (i : ℕ) (hi : i ∈ Finset.range a ∪ U) : i < n + a := by
      rcases Finset.mem_union.mp hi with hr | hu
      · have := Finset.mem_range.mp hr
        omega
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        have := hS j hj
        omega
    refine ⟨a + k, le_rfl, Finset.range a ∪ U, fun i hi => (bound i hi).trans_le hN, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_range, Finset.card_image_of_injective
        _ (fun _ _ h => Nat.add_left_cancel h), hc]
    · intro i hi j hj hij
      refine ⟨bound j hj, ?_⟩
      by_cases hi' : i < a
      · simp [joined, hi']
      have get (v : ℕ) (hv : v ∈ Finset.range a ∪ U) (hv' : ¬ v < a) : v - a ∈ S := by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp
          ((Finset.mem_union.mp hv).resolve_left (mt Finset.mem_range.mp hv'))
        simpa using hw
      have h' := h _ (get i hi hi') _ (get j hj (by omega)) (by omega)
      rw [adjBits_map_pairs f (by omega) (hS _ (get j hj (by omega)))] at h'
      simpa [joined, hi'] using h'
  · rintro ⟨l, hl, S, _, hc, h⟩
    -- Every vertex of a clique of size at least two has a neighbour.
    have bound (i : ℕ) (hi : i ∈ S) : i < n + a := by
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      obtain ⟨j, hj, hne⟩ : ∃ j ∈ S, i ≠ j := by
        by_cases hiu : i = u
        · exact ⟨v, hv, hiu ▸ huv⟩
        · exact ⟨u, hu, hiu⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt.trans (h i hi j hj hlt).1
      · exact (h j hj i hi hgt).1
    have hsmall : (S.filter (· < a)).card ≤ a := by
      apply le_trans _ (Finset.card_range a).le
      exact Finset.card_le_card fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (· < a)
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq
      (show k ≤ (S.filter (fun i => ¬ i < a)).card by omega)
    have mem (i : ℕ) (hi : i ∈ T) := Finset.mem_filter.mp (hT hi)
    refine ⟨T.image (· - a), ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := bound j (mem j hj).1
      have := (mem j hj).2
      omega
    · rw [Finset.card_image_of_injOn, hcard]
      intro i hi j hj hij
      have := (mem i hi).2
      have := (mem j hj).2
      dsimp at hij
      omega
    · intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      have hv' := bound v (mem v hv).1
      have hva := (mem v hv).2
      rw [adjBits_map_pairs f hij (by omega)]
      simpa [joined, (mem u hu).2] using (h u (mem u hu).1 v (mem v hv).1 (by omega)).2

private theorem padKG_correct (p q : ℕ) (hp : 0 < p) (hpq : p < q) (k n : ℕ) (f : Table) :
    cliqueDec (encodeKG k n ((pairs n).map f)) =
      cliqueFixedFractionDec p q (padKG p q (encodeKG k n ((pairs n).map f))) := by
  classical
  let t := n + k + 2
  let a := p * t - k
  have hl : n + k + 2 ≤ p * t := Nat.le_mul_of_pos_left t hp
  have hq := Nat.mul_le_mul_right t (show p + 1 ≤ q from hpq)
  rw [Nat.succ_mul] at hq
  have hN : n + a ≤ q * t := by dsimp [a, t] at *; omega
  have ha : a + k = p * t := Nat.sub_add_cancel (by omega)
  have hw : WellFormed (padded (q * t) n a f) := by
    obtain ⟨hd, he⟩ := wellFormed_edges (n + a) 0 ((pairs (n + a)).map (joined a f))
    refine ⟨hd, fun e h => ?_⟩
    obtain ⟨hi, hj, hne, hr⟩ := he e h
    exact ⟨hi.trans_le hN, hj.trans_le hN, hne, hr⟩
  have threshold (l : ℕ) : p * (q * t) ≤ q * l ↔ a + k ≤ l := by
    rw [mul_left_comm p q t, ha]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (hp.trans hpq), Nat.mul_le_mul_left q⟩
  apply Bool.eq_iff_iff.mpr
  rw [padKG_eq p q n k t a f rfl (by omega) rfl, cliqueDec, kgDec_encodeKG_eq_true]
  simp only [List.length_map, true_and, cliqueFixedFractionDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq, and_iff_right hw, CliqueFixedFractionFeasible]
  change _ ↔ ∃ l, p * (q * t) ≤ q * l ∧ _
  simp only [threshold]
  exact padded_iff n k a _ f hN (by omega)

/-- **SAT reduces to CLIQUE of linear size for every fixed fraction `r = p / q`, `0 < r < 1`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT19], comment. -/
public theorem satDec_polyManyOneRed_cliqueFixedFraction (p q : ℕ) (hp : 0 < p)
    (hpq : p < q) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (cliqueFixedFractionDec p q) := by
  refine ⟨padKG p q ∘ reduceClique, isPolyTime_reduceClique.comp (polyPadKG p q), fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases decodeCNF x with
  | none => exact padKG_correct p q hp hpq 1 0 (fun _ => false)
  | some φ =>
    exact padKG_correct p q hp hpq φ.length (occs φ).length (fun e =>
      occAdj ((occs φ).getD e.1 (0, 0, false)) ((occs φ).getD e.2 (0, 0, false)))

end MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction
