/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ModularTotalSearch
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CircuitSatMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.UniformCircuits
import MathlibExt.Computability.TuringMachine.Composition

/-!
# LEAF_q defines the class PPA_q

For every integer `q ≥ 2`, the total search problems that reduce to LEAF_q are those that reduce to
BIPARTITE_q (`Cslib.Complexity.ModularTotalSearch.syntacticClass_leafMod`). The problems and their
classes are those of `CSLibExt.Computability.Complexity.ModularTotalSearch`.

## References

* Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2.
-/

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity.PolynomialEncoding Cslib.SearchProblemsWanted
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

variable {α : Type} [BitstringEncoding α]

/-! ### Class inclusions from reductions -/

-- The class of `S` lies in the class of `S'` when there are a map `A` from the inputs of `S` to
-- those of `S'` that keeps solvable inputs solvable, and a map `B` from the solutions of `A x` to
-- those of `x`.
private theorem syntacticClass_subset {S S' : SearchRel} {A : List Bool → List Bool}
    {B : List Bool × List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (h₁ : ∀ x y, S x y = true → ∃ y', S' (A x) y' = true)
    (h₂ : ∀ x y', S' (A x) y' = true → S x (B (x, y')) = true) :
    syntacticClass S ⊆ syntacticClass S' := by
  rintro R ⟨hR, A₀, B₀, hA₀, hB₀, h⟩
  refine ⟨hR, fun x => A (A₀ x), fun p => B₀ (p.1, B (A₀ p.1, p.2)), hA₀.comp hA,
    PolyRaw.isPolyTime (.comp (.pair .fst (.comp (.pair (.comp .fst (.of_bits hA₀)) .snd)
      (.of_bitsPair hB))) (.of_bitsPair hB₀)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hR.2 x
  obtain ⟨h, h'⟩ := h x
  refine ⟨fun hn => h fun z => ?_, fun y' hy' => ⟨fun _ => (h' _ (h₂ _ _ hy')).1 ⟨y, hy⟩, fun hn =>
    absurd hy (by simp [hn y])⟩⟩
  by_contra hz
  obtain ⟨y', hy'⟩ := h₁ _ _ (by simpa using hz)
  exact absurd hy' (by simp [hn y'])

/-! ### Circuits that list given nodes -/

private theorem polyListedNodes {C : α → List (ℕ × ℕ × ℕ)} {k : α → ℕ} {v : α → List Bool}
    (hC : PolyRaw C) (hk : PolyRaw k) (hr : PolyRaw fun a => List.range (k a)) (hv : PolyRaw v) :
    PolyRaw fun a => listedNodes (C a) (k a) (v a) := by
  simp only [listedNodes]
  fun_prop

-- The blocks of `m` entries of the concatenation of lists of length `m` are these lists.
private theorem flatten_block {β : Type} {m : ℕ} : ∀ (L : List (List β)), (∀ l ∈ L, l.length = m) →
    ∀ i, (L.flatten.drop (i * m)).take m = L.getD i []
  | [], _, i => by simp
  | l :: L, h, 0 => by
    have hl := h l (by simp)
    simp [← hl]
  | l :: L, h, i + 1 => by
    have hl := h l (by simp)
    rw [List.flatten_cons, show (i + 1) * m = l.length + i * m by rw [hl]; ring, ← List.drop_drop,
      List.drop_left, flatten_block L (fun l h' => h l (by simp [h'])) i]
    rfl

-- A list of length `q n` is the concatenation of its `q` blocks of `n` entries.
private theorem flatten_blocks {β : Type} (n : ℕ) : ∀ (q : ℕ) (z : List β), z.length = q * n →
    ((List.range q).map fun j => (z.drop (j * n)).take n).flatten = z
  | 0, z, h => by simpa [eq_comm] using h
  | q + 1, z, h => by
    have := flatten_blocks n q (z.drop n) (by rw [List.length_drop, h, Nat.succ_mul]; omega)
    simp only [List.drop_drop] at this
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    conv_rhs => rw [← List.take_append_drop n z, ← this]
    simp only [Nat.zero_mul, List.drop_zero, Function.comp_def, Nat.succ_mul, Nat.add_comm n]

-- A circuit whose last gate values are those of the nodes `L` lists `L`.
private theorem listedNodes_of_suffix {C : List (ℕ × ℕ × ℕ)} {v : List Bool}
    {L : List (List Bool)} (hL : ∀ l ∈ L, l.length = v.length)
    (h : L.flatten <:+ EvalCircuit v C) : listedNodes C L.length v = L := by
  have hlen : L.flatten.length = L.length * v.length := by
    rw [List.length_flatten, List.map_congr_left hL]
    simp
  obtain ⟨t, ht⟩ := h
  have hd : (EvalCircuit v C).drop ((EvalCircuit v C).length - L.length * v.length) =
      L.flatten := by
    rw [← hlen, ← ht, List.length_append, Nat.add_sub_cancel, List.drop_left]
  simp only [listedNodes, hd, flatten_block L hL]
  exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]

-- Polynomial-time maps give circuits that list their values at each node.
private theorem exists_listedNodes {nodes : α × List Bool → List (List Bool)}
    (hn : PolyRaw nodes) {pad : α → List Bool} (hp : PolyRaw pad) (K : ℕ)
    (hK : ∀ a v, v.length = (pad a).length → (nodes (a, v)).length = K ∧
      ∀ u ∈ nodes (a, v), u.length = (pad a).length) :
    ∃ circ : α → List (ℕ × ℕ × ℕ), PolyRaw circ ∧
      ∀ a v, v.length = (pad a).length → listedNodes (circ a) K v = nodes (a, v) := by
  obtain ⟨circ, hc, h⟩ := UniformCircuits.exists_polyRaw_circuit hn.flatten_comp hp
    (r := fun a => (List.range K).flatMap fun _ => pad a) (by fun_prop)
  refine ⟨circ, hc, fun a v hv => ?_⟩
  obtain ⟨hl, hu⟩ := hK a v hv
  have := listedNodes_of_suffix (fun u h => (hu u h).trans hv.symm) (h a v hv (by
    rw [List.length_flatten, List.map_congr_left hu]
    simp [hl, List.length_flatMap]))
  rwa [hl] at this

/-! ### Instances in polynomial time -/

private theorem polyEncodeRaw : PolyRaw fun a : α => bitEncode a :=
  ⟨bitEncode, polyEncode, fun _ => rfl⟩

private theorem polyCanonical_leaf : PolyCanonical LeafInstance :=
  polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))

private theorem polyDecodable_leaf : FrameLoop.PolyDecodable LeafInstance := by
  open FrameLoop in
  exact polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))

private theorem polyCanonical_bipartite : PolyCanonical BipartiteInstance :=
  polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))

private theorem polyDecodable_bipartite : FrameLoop.PolyDecodable BipartiteInstance := by
  open FrameLoop in
  exact polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
    polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))

/-! ### Both problems on bit strings -/

private theorem exists_ofFn {n : ℕ} {l : List Bool} (h : l.length = n) :
    ∃ v : Fin n → Bool, List.ofFn v = l :=
  ⟨fun i => l[i], by subst h; exact List.ofFn_getElem⟩

-- `v` and `u` are the ends of an edge of a BIPARTITE_q instance.
private def Edge (C : List (ℕ × ℕ × ℕ)) (k : ℕ) (v u : List Bool) : Prop :=
  v.headD false ≠ u.headD false ∧ v ∈ listedNodes C k u ∧ u ∈ listedNodes C k v

private theorem Edge.symm {C : List (ℕ × ℕ × ℕ)} {k : ℕ} {v u : List Bool} (h : Edge C k v u) :
    Edge C k u v := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem bipartiteMod_iff {q k : ℕ} {x s : List Bool} {C : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (s, k, C)) (y : List Bool) :
    bipartiteMod q x y = true ↔ y.length = s.length ∧
      ((y = s ∧ {u : List Bool | u.length = s.length ∧ Edge C k y u}.ncard % q = 0) ∨
        (y ≠ s ∧ {u : List Bool | u.length = s.length ∧ Edge C k y u}.ncard % q ≠ 0)) := by
  classical
  have h (v : Fin s.length → Bool) : (bipartiteGraph C k s.length).degree v =
      {u : List Bool | u.length = s.length ∧ Edge C k (List.ofFn v) u}.ncard := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset, ← Set.ncard_eq_toFinset_card',
      ← Set.ncard_image_of_injective _ List.ofFn_injective]
    congr 1
    ext u
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [SimpleGraph.mem_neighborSet, bipartiteGraph, SimpleGraph.fromRel_adj] at hu
      refine ⟨by simp, ?_⟩
      rcases hu with ⟨-, ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩⟩
      · exact ⟨by rw [h₁, h₂]; simp, h₃⟩
      · exact ⟨by rw [h₁, h₂]; simp, h₃.symm⟩
    · rintro ⟨hl, h₁, h₂⟩
      obtain ⟨u, rfl⟩ := exists_ofFn hl
      refine ⟨u, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborSet, bipartiteGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => h₁ (by rw [h]), ?_⟩
      cases hv : (List.ofFn v).headD false <;> cases hu : (List.ofFn u).headD false <;>
        simp_all
  simp only [bipartiteMod, hx, decide_eq_true_eq]
  simp only [Nat.ModEq, Nat.zero_mod]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨by simp, by simpa only [h] using hv⟩
  · rintro ⟨hy, hv⟩
    obtain ⟨v, rfl⟩ := exists_ofFn hy
    exact ⟨v, rfl, by simpa only [h] using hv⟩

-- `e` is a hyperedge of a LEAF_q instance of dimension `n`.
private def IsHyperedge (C : List (ℕ × ℕ × ℕ)) (q n : ℕ) (e : Finset (List Bool)) : Prop :=
  e.card = q ∧ ∀ u ∈ e, u.length = n ∧ e ∈ listedSets C q u

private theorem leafMod_iff {q : ℕ} {x s : List Bool} {C : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (s, C)) (y : List Bool) :
    leafMod q x y = true ↔ y.length = s.length ∧
      ((y = s ∧ {e | IsHyperedge C q s.length e ∧ y ∈ e}.ncard % q = 0) ∨
        (y ≠ s ∧ {e | IsHyperedge C q s.length e ∧ y ∈ e}.ncard % q ≠ 0)) := by
  classical
  have h (v : Fin s.length → Bool) : leafModDegree q C v =
      {e | IsHyperedge C q s.length e ∧ List.ofFn v ∈ e}.ncard := by
    rw [leafModDegree, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (Finset.image_injective List.ofFn_injective)]
    congr 1
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, leafModEdges, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, IsHyperedge]
    constructor
    · rintro ⟨e, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      refine ⟨⟨by rw [Finset.card_image_of_injective _ List.ofFn_injective, h₁], fun u hu => ?_⟩,
        Finset.mem_image_of_mem _ h₃⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨by simp, h₂ w hw⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      have he : (Finset.univ.filter fun u : Fin s.length → Bool => List.ofFn u ∈ e).image
          List.ofFn = e := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hu
          obtain ⟨u, rfl⟩ := exists_ofFn (h₂ u hu).1
          exact ⟨u, hu, rfl⟩
      refine ⟨_, ⟨⟨?_, fun u hu => ?_⟩, by simpa using h₃⟩, he⟩
      · rw [← Finset.card_image_of_injective _ List.ofFn_injective, he, h₁]
      · rw [he]
        exact (h₂ _ (by simpa using hu)).2
  simp only [leafMod, hx, decide_eq_true_eq]
  simp only [Nat.ModEq, Nat.zero_mod]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨by simp, by simpa only [h] using hv⟩
  · rintro ⟨hy, hv⟩
    obtain ⟨v, rfl⟩ := exists_ofFn hy
    exact ⟨v, rfl, by simpa only [h] using hv⟩

/-! ### From LEAF_q to BIPARTITE_q -/

-- An injective map from bit strings to natural numbers, which orders the bit strings.
private def key (v : List Bool) : ℕ := decodeNat (v ++ [true])

private theorem encodeNat_key (v : List Bool) : encodeNat (key v) = v ++ [true] := by
  obtain ⟨p, hp⟩ : ∃ p : PosNum, encodePosNum p = v ++ [true] := by
    induction v with
    | nil => exact ⟨.one, rfl⟩
    | cons b v ih =>
      obtain ⟨p, hp⟩ := ih
      cases b
      · exact ⟨.bit0 p, by simp [encodePosNum, hp]⟩
      · exact ⟨.bit1 p, by simp [encodePosNum, hp]⟩
  have h : encodeNat (p : ℕ) = v ++ [true] := by
    rw [← hp, encodeNat]
    simp [encodeNum]
  rw [key, ← h, decode_encodeNat]

private theorem key_injective : Function.Injective key := fun u v h => by
  have := encodeNat_key u
  rw [h, encodeNat_key] at this
  exact (List.append_cancel_right this).symm

@[local fun_prop]
private theorem polyKey {v : α → List Bool} (hv : PolyRaw v) : PolyRaw fun a => key (v a) :=
  hv.comp ⟨fun x => unframeBits x ++ [true], polyAppend (polyBlocks _ _ _) (polyConst _),
    fun v => by simp only [unframeBits_encode, PolyRaw.encode_nat, encodeNat_key]⟩

private def keyLE (u v : List Bool) : Prop := key u ≤ key v

private instance instDecidableRelKeyLE : DecidableRel keyLE := fun u v => Nat.decLe (key u) (key v)

private instance instIsTransKeyLE : IsTrans (List Bool) keyLE := ⟨fun _ _ _ => Nat.le_trans⟩

private instance instAntisymmKeyLE : Std.Antisymm keyLE :=
  ⟨fun _ _ h h' => key_injective (Nat.le_antisymm h h')⟩

private instance instTotalKeyLE : Std.Total keyLE := ⟨fun _ _ => Nat.le_total _ _⟩

private theorem sort_toFinset {l : List (List Bool)} (h : l.Pairwise (key · < key ·)) :
    l.toFinset.sort keyLE = l :=
  (List.toFinset_sort keyLE (h.imp fun h e => by simp [e] at h)).mpr (h.imp Nat.le_of_lt)

private theorem pairwise_sort (e : Finset (List Bool)) :
    (e.sort keyLE).Pairwise (key · < key ·) :=
  ((Finset.pairwise_sort e keyLE).and (Finset.sort_nodup e keyLE)).imp fun ⟨h, h'⟩ =>
    lt_of_le_of_ne h fun e => h' (key_injective e)

-- The `q` blocks of `n` bits after the first bit of `y`.
private def blocksOf (q n : ℕ) (y : List Bool) : List (List Bool) :=
  (List.range q).map fun j => ((y.drop 1).drop (j * n)).take n

-- The node `0 v 0 … 0` of a vertex `v`, of the length of `0 p`.
private def vertexNode (p v : List Bool) : List Bool := false :: (v ++ p).take p.length

-- The node `1 u₁ … u_q` of a hyperedge with the vertices `t = [u₁, …, u_q]`, of the length of
-- `1 p`.
private def edgeNode (p : List Bool) (t : List (List Bool)) : List Bool :=
  true :: (t.flatten ++ p).take p.length

section nodes

variable {q n : ℕ} {p : List Bool} (hp : p.length = q * n)

private theorem length_blocksOf (y : List Bool) : (blocksOf q n y).length = q := by
  simp [blocksOf]

include hp in
private theorem length_of_mem_blocksOf {y : List Bool} (hy : y.length = p.length + 1)
    {v : List Bool} (hv : v ∈ blocksOf q n y) : v.length = n := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  have : (j + 1) * n ≤ q * n := Nat.mul_le_mul_right _ (List.mem_range.mp hj)
  rw [Nat.succ_mul] at this
  simp only [List.length_take, List.length_drop, hy, hp]
  omega

private theorem length_vertexNode (p v : List Bool) :
    (vertexNode p v).length = p.length + 1 := by simp [vertexNode]

private theorem length_edgeNode (p : List Bool) (t : List (List Bool)) :
    (edgeNode p t).length = p.length + 1 := by simp [edgeNode]

include hp in
private theorem take_vertexNode (hq : 1 ≤ q) {v : List Bool} (hv : v.length = n) :
    ((vertexNode p v).drop 1).take n = v := by
  have : n ≤ p.length := hp ▸ Nat.le_mul_of_pos_left _ hq
  rw [vertexNode, List.drop_succ_cons, List.drop_zero, List.take_take, Nat.min_eq_left this, ← hv,
    List.take_left]

include hp in
private theorem blocksOf_edgeNode {t : List (List Bool)} (ht : t.length = q)
    (h : ∀ u ∈ t, u.length = n) : blocksOf q n (edgeNode p t) = t := by
  have hl : t.flatten.length = p.length := by
    rw [List.length_flatten, List.map_congr_left h]
    simp [ht, hp]
  rw [blocksOf, edgeNode, List.drop_succ_cons, List.drop_zero, ← hl, List.take_left]
  simp only [flatten_block t h]
  exact List.ext_getElem (by simp [ht]) fun i h _ => by simp at h; simp [h, ht]

include hp in
private theorem edgeNode_blocksOf {y : List Bool} (hy : y.length = p.length + 1)
    (h : y.headD false = true) : edgeNode p (blocksOf q n y) = y := by
  cases y with
  | nil => simp at h
  | cons b y =>
    obtain rfl : b = true := h
    have hy : y.length = p.length := by simpa using hy
    rw [edgeNode, blocksOf, List.drop_succ_cons, List.drop_zero,
      flatten_blocks n q y (hy.trans hp), ← hy, List.take_left]

end nodes

-- The `i`-th set that `C` lists at `v`, as a list.
private def listedBlock (C : List (ℕ × ℕ × ℕ)) (q : ℕ) (v : List Bool) (i : ℕ) :
    List (List Bool) := ((listedNodes C (q * q) v).drop (i * q)).take q

private theorem mem_listedSets {C : List (ℕ × ℕ × ℕ)} {q : ℕ} {v : List Bool}
    {e : Finset (List Bool)} :
    e ∈ listedSets C q v ↔ ∃ i < q, (listedBlock C q v i).toFinset = e := by
  simp [listedSets, listedBlock]

-- Whether the blocks of `y` are the vertices of a hyperedge, in increasing order.
private def isEdgeNode (C : List (ℕ × ℕ × ℕ)) (q n : ℕ) (y : List Bool) : Bool :=
  ((blocksOf q n y).zipIdx.all fun a => (blocksOf q n y).zipIdx.all fun b =>
    !decide (a.2 < b.2) || decide (key a.1 < key b.1)) &&
  (blocksOf q n y).all fun v => (List.range q).any fun i =>
    (listedBlock C q v i).all (fun u => decide (u ∈ blocksOf q n y)) &&
      (blocksOf q n y).all fun u => decide (u ∈ listedBlock C q v i)

private theorem isEdgeNode_iff {C : List (ℕ × ℕ × ℕ)} {q n : ℕ} {y : List Bool} :
    isEdgeNode C q n y = true ↔ (blocksOf q n y).Pairwise (key · < key ·) ∧
      ∀ v ∈ blocksOf q n y, (blocksOf q n y).toFinset ∈ listedSets C q v := by
  rw [isEdgeNode, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.pairwise_iff_getElem, ← imp_iff_not_or, Prod.forall,
      List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    constructor
    · exact fun h i j hi hj hij => h _ i ⟨hi, rfl⟩ _ j ⟨hj, rfl⟩ hij
    · intro h a i ⟨hi, ha⟩ b j ⟨hj, hb⟩ hij
      rw [← ha, ← hb]
      exact h i j hi hj hij
  · simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, mem_listedSets, Finset.ext_iff, List.mem_toFinset]
    exact forall₂_congr fun v _ => exists_congr fun i => and_congr_right fun _ =>
      ⟨fun h u => ⟨h.1 u, h.2 u⟩, fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩⟩

-- The choices of one of the `q` sets that a circuit lists at a node and of `q` positions in it.
private abbrev Choice (q : ℕ) : Type := Fin q × (Fin q → Fin q)

-- The nodes that the BIPARTITE_q instance lists at `y`: at the node of a vertex `v`, the nodes of
-- all `q`-tuples of elements of a set listed at `v`; at the node of a hyperedge, the nodes of its
-- vertices, and then nodes on the same side.
private noncomputable def bipartiteNodes (C : List (ℕ × ℕ × ℕ)) (q n : ℕ) (p y : List Bool) :
    List (List Bool) :=
  if y.headD false then
    ((if isEdgeNode C q n y then (blocksOf q n y).map (vertexNode p) else []) ++
      (Finset.univ : Finset (Choice q)).toList.map fun _ => true :: p).take
        (Fintype.card (Choice q))
  else (Finset.univ : Finset (Choice q)).toList.map fun e =>
    edgeNode p ((List.finRange q).map fun j =>
      (listedBlock C q ((y.drop 1).take n) e.1).getD (e.2 j) [])

section bipartiteNodes

variable {C : List (ℕ × ℕ × ℕ)} {q n : ℕ} {p : List Bool} (hp : p.length = q * n) (hq : 1 ≤ q)

private theorem length_bipartiteNodes (y : List Bool) :
    (bipartiteNodes C q n p y).length = Fintype.card (Choice q) := by
  unfold bipartiteNodes
  split_ifs <;> simp [-Fintype.card_prod]

private theorem length_of_mem_bipartiteNodes {y u : List Bool}
    (hu : u ∈ bipartiteNodes C q n p y) : u.length = p.length + 1 := by
  unfold bipartiteNodes at hu
  split_ifs at hu
  · rcases List.mem_append.mp (List.mem_of_mem_take hu) with hu | hu
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      exact length_vertexNode _ _
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      simp
  · rcases List.mem_append.mp (List.mem_of_mem_take hu) with hu | hu
    · simp at hu
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      simp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    exact length_edgeNode _ _

include hq in
private theorem mem_bipartiteNodes_edge {y u : List Bool} (hy : y.headD false = true)
    (hu : u.headD false = false) : u ∈ bipartiteNodes C q n p y ↔
      isEdgeNode C q n y = true ∧ ∃ v ∈ blocksOf q n y, vertexNode p v = u := by
  have hK : q ≤ Fintype.card (Choice q) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)
  rw [bipartiteNodes, ite_eq_left hy]
  constructor
  · intro h
    rcases List.mem_append.mp (List.mem_of_mem_take h) with h | h
    · split_ifs at h with he
      · exact ⟨he, List.mem_map.mp h⟩
      · simp at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      simp at hu
  · rintro ⟨he, h⟩
    rw [ite_eq_left he, List.take_append,
      List.take_of_length_le (by rwa [List.length_map, length_blocksOf])]
    exact List.mem_append_left _ (List.mem_map.mpr h)

include hp hq in
private theorem mem_bipartiteNodes_vertex {y v : List Bool} (hy : y.length = p.length + 1)
    (hy' : y.headD false = true) (he : isEdgeNode C q n y = true) (hv : v ∈ blocksOf q n y) :
    y ∈ bipartiteNodes C q n p (vertexNode p v) := by
  obtain ⟨-, h⟩ := isEdgeNode_iff.mp he
  obtain ⟨i, hi, h⟩ := mem_listedSets.mp (h v hv)
  have hb := length_blocksOf (q := q) (n := n) y
  have hm : ∀ j : Fin q, ∃ m : Fin q, (listedBlock C q v i).getD m [] =
      (blocksOf q n y)[j]'(by rw [hb]; exact j.2) := by
    intro j
    have hj : (blocksOf q n y)[j]'(by rw [hb]; exact j.2) ∈ listedBlock C q v i := by
      rw [← List.mem_toFinset, h, List.mem_toFinset]
      exact List.getElem_mem _
    obtain ⟨m, hm, hm'⟩ := List.mem_iff_getElem.mp hj
    have hl : (listedBlock C q v i).length ≤ q := List.length_take_le _ _
    exact ⟨⟨m, by omega⟩, by rw [List.getD_eq_getElem _ _ hm, hm']⟩
  choose σ hσ using hm
  rw [bipartiteNodes, ite_eq_right (by simp [vertexNode]),
    take_vertexNode hp hq (length_of_mem_blocksOf hp hy hv)]
  refine List.mem_map.mpr ⟨(⟨i, hi⟩, σ), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  rw [show ((List.finRange q).map fun j => (listedBlock C q v i).getD (σ j) []) =
      blocksOf q n y from List.ext_getElem (by simp [hb]) fun j h _ => by
        simpa using hσ ⟨j, by simpa using h⟩]
  exact edgeNode_blocksOf hp hy hy'

-- Let `C'` list the nodes of `bipartiteNodes`. A node of a hyperedge has `q` neighbours, and other
-- nodes on its side have none.
variable {C' : List (ℕ × ℕ × ℕ)} {K : ℕ}
  (hC' : ∀ y, y.length = p.length + 1 → listedNodes C' K y = bipartiteNodes C q n p y)

include hp hq hC' in
private theorem edge_iff {y u : List Bool} (hy : y.length = p.length + 1)
    (hu : u.length = p.length + 1) (hu' : u.headD false = true) : Edge C' K y u ↔
      isEdgeNode C q n u = true ∧ ∃ v ∈ blocksOf q n u, vertexNode p v = y := by
  rw [Edge, hC' y hy, hC' u hu, hu']
  constructor
  · rintro ⟨h₁, h₂, -⟩
    exact (mem_bipartiteNodes_edge hq hu' (by simpa using h₁)).mp h₂
  · rintro ⟨he, v, hv, rfl⟩
    exact ⟨by simp [vertexNode], (mem_bipartiteNodes_edge hq hu' rfl).mpr ⟨he, v, hv, rfl⟩,
      mem_bipartiteNodes_vertex hp hq hu hu' he hv⟩

include hp hq hC' in
private theorem ncard_edge_of_head {u : List Bool} (hu : u.length = p.length + 1)
    (hu' : u.headD false = true) :
    {y : List Bool | y.length = p.length + 1 ∧ Edge C' K u y}.ncard % q = 0 := by
  by_cases he : isEdgeNode C q n u = true
  · have h : {y : List Bool | y.length = p.length + 1 ∧ Edge C' K u y} =
        ((blocksOf q n u).toFinset.image (vertexNode p) : Finset (List Bool)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset]
      constructor
      · rintro ⟨hy, h⟩
        exact ((edge_iff hp hq hC' hy hu hu').mp h.symm).2
      · rintro ⟨v, hv, rfl⟩
        exact ⟨length_vertexNode _ _, ((edge_iff hp hq hC' (length_vertexNode _ _) hu hu').mpr
          ⟨he, v, hv, rfl⟩).symm⟩
    rw [h, Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup,
      length_blocksOf, Nat.mod_self]
    · exact (isEdgeNode_iff.mp he).1.imp fun h e => by simp [e] at h
    · intro v hv w hw h
      rw [← take_vertexNode hp hq (length_of_mem_blocksOf hp hu (List.mem_toFinset.mp hv)), h,
        take_vertexNode hp hq (length_of_mem_blocksOf hp hu (List.mem_toFinset.mp hw))]
  · have h : {y : List Bool | y.length = p.length + 1 ∧ Edge C' K u y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y ⟨hy, h⟩ =>
        he ((edge_iff hp hq hC' hy hu hu').mp h.symm).1
    rw [h, Set.ncard_empty, Nat.zero_mod]

-- The node of a vertex has as many neighbours as the vertex has hyperedges.
include hp hq hC' in
private theorem ncard_edge_vertexNode {v : List Bool} (hv : v.length = n) :
    {u : List Bool | u.length = p.length + 1 ∧ Edge C' K (vertexNode p v) u}.ncard =
      {e | IsHyperedge C q n e ∧ v ∈ e}.ncard := by
  have hu : ∀ u ∈ {u : List Bool | u.length = p.length + 1 ∧ Edge C' K (vertexNode p v) u},
      u.length = p.length + 1 ∧ u.headD false = true ∧ isEdgeNode C q n u = true ∧
        v ∈ blocksOf q n u := by
    rintro u ⟨hl, h⟩
    have hh : u.headD false = true := by
      by_contra hh
      exact h.1 (by rw [Bool.not_eq_true] at hh; rw [hh]; rfl)
    obtain ⟨he, w, hw, hwv⟩ := (edge_iff hp hq hC' (length_vertexNode _ _) hl hh).mp h
    refine ⟨hl, hh, he, ?_⟩
    rw [← take_vertexNode hp hq hv, ← hwv,
      take_vertexNode hp hq (length_of_mem_blocksOf hp hl hw)]
    exact hw
  refine Set.ncard_congr (fun u _ => (blocksOf q n u).toFinset) (fun u h => ?_)
    (fun u w h h' e => ?_) fun e he => ?_
  · obtain ⟨hl, -, he, hv'⟩ := hu u h
    obtain ⟨h₁, h₂⟩ := isEdgeNode_iff.mp he
    refine ⟨⟨?_, fun w hw => ?_⟩, List.mem_toFinset.mpr hv'⟩
    · rw [List.toFinset_card_of_nodup (h₁.imp fun h e => by simp [e] at h), length_blocksOf]
    · rw [List.mem_toFinset] at hw
      exact ⟨length_of_mem_blocksOf hp hl hw, h₂ w hw⟩
  · obtain ⟨hl, hh, he, -⟩ := hu u h
    obtain ⟨hl', hh', he', -⟩ := hu w h'
    rw [← edgeNode_blocksOf hp hl hh, ← edgeNode_blocksOf hp hl' hh',
      ← sort_toFinset (isEdgeNode_iff.mp he).1, ← sort_toFinset (isEdgeNode_iff.mp he').1, e]
  · obtain ⟨⟨h₁, h₂⟩, hve⟩ := he
    have hb : blocksOf q n (edgeNode p (e.sort keyLE)) = e.sort keyLE :=
      blocksOf_edgeNode hp ((Finset.length_sort _).trans h₁) fun u hu =>
        (h₂ u ((Finset.mem_sort _).mp hu)).1
    refine ⟨edgeNode p (e.sort keyLE), ⟨length_edgeNode _ _, (edge_iff hp hq hC'
      (length_vertexNode _ _) (length_edgeNode _ _) rfl).mpr ⟨isEdgeNode_iff.mpr ?_, v, ?_, rfl⟩⟩,
      by rw [hb, Finset.sort_toFinset]⟩
    · rw [hb, Finset.sort_toFinset]
      exact ⟨pairwise_sort e, fun u hu => (h₂ u ((Finset.mem_sort _).mp hu)).2⟩
    · rw [hb]
      exact (Finset.mem_sort _).mpr hve

end bipartiteNodes

-- `q |s|` zeros for the instance `(s, C)`.
private def leafPad (q : ℕ) (I : LeafInstance) : List Bool :=
  (List.range q).flatMap fun _ => I.1.map fun _ => false

@[local fun_prop]
private theorem polyBlocksOf (q : ℕ) {n : α → ℕ} {y : α → List Bool} (hn : PolyRaw n)
    (hy : PolyRaw y) : PolyRaw fun a => blocksOf q (n a) (y a) := by
  unfold blocksOf
  fun_prop

@[local fun_prop]
private theorem polyVertexNode {p v : α → List Bool} (hp : PolyRaw p) (hv : PolyRaw v) :
    PolyRaw fun a => vertexNode (p a) (v a) := by
  unfold vertexNode
  fun_prop

@[local fun_prop]
private theorem polyListedBlock (q : ℕ) {C : α → List (ℕ × ℕ × ℕ)} {v : α → List Bool} {i : α → ℕ}
    (hC : PolyRaw C) (hv : PolyRaw v) (hi : PolyRaw i) :
    PolyRaw fun a => listedBlock (C a) q (v a) (i a) := by
  have := polyListedNodes hC (.const (q * q)) (.const _) hv
  unfold listedBlock
  fun_prop

@[local fun_prop]
private theorem polyIsEdgeNode (q : ℕ) {C : α → List (ℕ × ℕ × ℕ)} {n : α → ℕ} {y : α → List Bool}
    (hC : PolyRaw C) (hn : PolyRaw n) (hy : PolyRaw y) :
    PolyRaw fun a => isEdgeNode (C a) q (n a) (y a) := by
  unfold isEdgeNode
  fun_prop

private theorem polyBipartiteNodes (q : ℕ) {C : α → List (ℕ × ℕ × ℕ)} {n : α → ℕ}
    {p y : α → List Bool} (hC : PolyRaw C) (hn : PolyRaw n) (hp : PolyRaw p) (hy : PolyRaw y) :
    PolyRaw fun a => bipartiteNodes (C a) q (n a) (p a) (y a) := by
  unfold bipartiteNodes edgeNode
  refine .ite_comp (by fun_prop) (.take_comp (.append (by fun_prop) (.map_const _ fun _ _ => ?_))
    (.const _)) (.map_const _ fun e _ => .cons (.const _) (.take_comp (.append (.flatten_comp
      (.map_const _ fun j _ => ?_)) hp) hp.length_comp))
  all_goals fun_prop

private theorem subset_PPAMod {q : ℕ} (hq : 1 ≤ q) : syntacticClass (leafMod q) ⊆ PPAMod q := by
  have hp (I : LeafInstance) : (leafPad q I).length = q * I.1.length := by
    simp [leafPad, List.length_flatMap]
  have hpad : PolyRaw (leafPad q) := by
    unfold leafPad
    fun_prop
  obtain ⟨circ, hc, hC⟩ := exists_listedNodes (α := LeafInstance)
    (nodes := fun a => bipartiteNodes a.1.2 q a.1.1.length (leafPad q a.1) a.2)
    (polyBipartiteNodes q (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (pad := fun I => false :: leafPad q I) (by fun_prop) (Fintype.card (Choice q))
    fun I y _ => ⟨length_bipartiteNodes y, fun u hu => length_of_mem_bipartiteNodes hu⟩
  have hs : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := LeafInstance) p.1).elim [] Prod.fst :=
    .comp .fst (.of_bits (PolyRaw.decodeElim polyCanonical_leaf polyDecodable_leaf .fst []))
  refine syntacticClass_subset (A := fun x => (bitDecode (α := LeafInstance) x).elim [] fun I =>
      bitEncode ((vertexNode (leafPad q I) I.1, Fintype.card (Choice q), circ I) :
        BipartiteInstance))
    (B := fun p => (p.2.drop 1).take
      ((bitDecode (α := LeafInstance) p.1).elim [] Prod.fst).length) ?_ ?_ ?_ ?_
  · exact PolyRaw.decodeElim polyCanonical_leaf polyDecodable_leaf
      (.comp (.pair (by fun_prop) (.pair (.const _) hc)) polyEncodeRaw) []
  · exact PolyRaw.isPolyTime (by fun_prop)
  · intro x y hy
    cases hx : bitDecode (α := LeafInstance) x with
    | none => exact ⟨[], rfl⟩
    | some I =>
      obtain ⟨s, C⟩ := I
      obtain ⟨hl, h⟩ := (leafMod_iff hx y).mp hy
      refine ⟨vertexNode (leafPad q (s, C)) y, ?_⟩
      rw [Option.elim_some, bipartiteMod_iff (bitDecode_bitEncode _), length_vertexNode,
        length_vertexNode, ncard_edge_vertexNode (hp (s, C)) hq (hC (s, C)) hl]
      refine ⟨rfl, h.imp (fun h => ⟨by rw [h.1], h.2⟩) fun h => ⟨fun e => h.1 ?_, h.2⟩⟩
      rw [← take_vertexNode (hp (s, C)) hq hl, e, take_vertexNode (hp (s, C)) hq rfl]
  · intro x y hy
    cases hx : bitDecode (α := LeafInstance) x with
    | none =>
      rw [hx] at hy
      obtain rfl : y = [] := of_decide_eq_true hy
      simp [leafMod, hx]
    | some I =>
      obtain ⟨s, C⟩ := I
      rw [hx, Option.elim_some, bipartiteMod_iff (bitDecode_bitEncode _), length_vertexNode] at hy
      simp only [Option.elim_some]
      have hv : ∀ v : List Bool, v.length = s.length →
          (leafMod q x (((vertexNode (leafPad q (s, C)) v).drop 1).take s.length) = true ↔
            (v = s ∧ {u : List Bool | u.length = (leafPad q (s, C)).length + 1 ∧ Edge (circ (s, C))
              (Fintype.card (Choice q)) (vertexNode (leafPad q (s, C)) v) u}.ncard % q = 0) ∨
            (v ≠ s ∧ {u : List Bool | u.length = (leafPad q (s, C)).length + 1 ∧ Edge (circ (s, C))
              (Fintype.card (Choice q)) (vertexNode (leafPad q (s, C)) v) u}.ncard % q ≠ 0)) :=
          fun v hv => by
        rw [take_vertexNode (hp (s, C)) hq hv, leafMod_iff hx,
          ncard_edge_vertexNode (hp (s, C)) hq (hC (s, C)) hv]
        simp [hv]
      obtain ⟨hl, ⟨rfl, h⟩ | ⟨hne, h⟩⟩ := hy
      · exact (hv s rfl).mpr (Or.inl ⟨rfl, h⟩)
      · obtain ⟨u, hu, he⟩ := Set.nonempty_of_ncard_ne_zero fun h' => h (by rw [h', Nat.zero_mod])
        have hh : u.headD false = true := by
          by_contra hh
          refine h (ncard_edge_of_head (hp (s, C)) hq (hC (s, C)) hl ?_)
          by_contra hh'
          exact he.1 (by rw [Bool.not_eq_true] at hh hh'; rw [hh, hh'])
        obtain ⟨-, v, hv', rfl⟩ := (edge_iff (hp (s, C)) hq (hC (s, C)) hl hu hh).mp he
        exact (hv v (length_of_mem_blocksOf (hp (s, C)) hu hv')).mpr
          (Or.inr ⟨fun e => hne (by rw [e]), h⟩)

/-! ### From BIPARTITE_q to LEAF_q -/

-- A circuit with `m` gates lists the same nodes among the first `m` blocks as among more.
private theorem mem_listedNodes_min {C : List (ℕ × ℕ × ℕ)} {k n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hn : 1 ≤ n) :
    u ∈ listedNodes C (min k C.length) v ↔ u ∈ listedNodes C k v := by
  rcases Nat.le_total k C.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    have hl := length_evalCircuit v C
    have h₁ : C.length - C.length * n = 0 := Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_right _ hn)
    have h₂ : C.length - k * n = 0 :=
      Nat.sub_eq_zero_of_le (h.trans (Nat.le_mul_of_pos_right _ hn))
    simp only [listedNodes, hl, hv, h₁, h₂, List.drop_zero, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hi'
      have : C.length ≤ i * n := (not_lt.mp hi').trans (Nat.le_mul_of_pos_right _ hn)
      rw [List.drop_eq_nil_of_le (by omega)] at hu
      simp at hu
      omega

-- The neighbours of the node `v` in the instance `I = (s, k, C)`, without repetition.
private def nbrs (I : BipartiteInstance) (v : List Bool) : List (List Bool) :=
  ((listedNodes I.2.2 (min I.2.1 I.2.2.length) v).filter fun u =>
    decide (u.length = I.1.length) && (!decide (v.headD false = u.headD false) &&
      decide (v ∈ listedNodes I.2.2 (min I.2.1 I.2.2.length) u))).dedup

private theorem mem_nbrs {I : BipartiteInstance} {v u : List Bool} (hv : v.length = I.1.length) :
    u ∈ nbrs I v ↔ u.length = I.1.length ∧ Edge I.2.2 I.2.1 v u := by
  have h (hu : u.length = I.1.length) (hne : v.headD false ≠ u.headD false) : 1 ≤ I.1.length := by
    by_contra h
    rw [List.eq_nil_of_length_eq_zero (show v.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show u.length = 0 by omega)] at hne
    exact hne rfl
  simp only [nbrs, List.mem_dedup, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Edge]
  constructor
  · rintro ⟨h₁, hu, h₂, h₃⟩
    exact ⟨hu, h₂, (mem_listedNodes_min hv hu (h hu h₂)).mp h₃,
      (mem_listedNodes_min hu hv (h hu h₂)).mp h₁⟩
  · rintro ⟨hu, h₂, h₃, h₁⟩
    exact ⟨(mem_listedNodes_min hu hv (h hu h₂)).mpr h₁, hu, h₂,
      (mem_listedNodes_min hv hu (h hu h₂)).mpr h₃⟩

private theorem nodup_nbrs (I : BipartiteInstance) (v : List Bool) : (nbrs I v).Nodup :=
  List.nodup_dedup _

private theorem length_nbrs_le (I : BipartiteInstance) (v : List Bool) :
    (nbrs I v).length ≤ I.2.2.length := by
  refine ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans ?_
  simp [listedNodes]

private theorem mem_nbrs_symm {I : BipartiteInstance} {v u : List Bool}
    (hv : v.length = I.1.length) (hu : u ∈ nbrs I v) : u.length = I.1.length ∧ v ∈ nbrs I u ∧
      v.headD false ≠ u.headD false := by
  obtain ⟨hu, h⟩ := (mem_nbrs hv).mp hu
  exact ⟨hu, (mem_nbrs hu).mpr ⟨hv, h.symm⟩, h.1⟩

private theorem ncard_edge_eq {I : BipartiteInstance} {v : List Bool} (hv : v.length = I.1.length) :
    {u : List Bool | u.length = I.1.length ∧ Edge I.2.2 I.2.1 v u}.ncard = (nbrs I v).length := by
  rw [← List.toFinset_card_of_nodup (nodup_nbrs I v), ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [mem_nbrs hv]

-- The word of length `m` with a single true bit, at position `j`.
private def oneHot (m j : ℕ) : List Bool := (List.range m).map fun i => decide (i = j)

private theorem length_oneHot (m j : ℕ) : (oneHot m j).length = m := by simp [oneHot]

private theorem oneHot_injOn {m j j' : ℕ} (hj : j < m) (h : oneHot m j = oneHot m j') : j = j' := by
  have := congrArg (fun l => l[j]?) h
  simpa [oneHot, hj] using this

-- The node of the instance of LEAF_q that stands for the group `j` of `q` neighbours of `v`, in
-- its twin `c`.
private def splitNode (q : ℕ) (I : BipartiteInstance) (v : List Bool) (j c : ℕ) : List Bool :=
  v ++ (oneHot (I.2.2.length + 1) j ++ oneHot q c)

-- The group of the neighbour `u` of `v`.
private def group (q : ℕ) (I : BipartiteInstance) (v u : List Bool) : ℕ := (nbrs I v).idxOf u / q

-- The hyperedge of an edge between `v` and `u`: the twin `0` of the end on the side of the
-- designated node, and the twins `1, …, q - 1` of the other end.
private def splitEdge (q : ℕ) (I : BipartiteInstance) (v u : List Bool) : List (List Bool) :=
  (List.range q).map fun c =>
    if decide (c = 0) = decide (v.headD false = I.1.headD false) then
      splitNode q I v (group q I v u) c else splitNode q I u (group q I u v) c

-- The sets that the instance of LEAF_q lists at the node `y`.
private def leafSets (q : ℕ) (I : BipartiteInstance) (y : List Bool) : List (List (List Bool)) :=
  ((((nbrs I (y.take I.1.length)).filter fun u =>
      decide (oneHot (I.2.2.length + 1) (group q I (y.take I.1.length) u) =
        (y.drop I.1.length).take (I.2.2.length + 1))).map fun u =>
          splitEdge q I (y.take I.1.length) u) ++
    (List.range q).map fun _ => (List.range q).map fun _ => splitNode q I I.1 0 0).take q

section split

variable {q : ℕ} {I : BipartiteInstance}

private theorem length_splitNode {v : List Bool} (hv : v.length = I.1.length) (j c : ℕ) :
    (splitNode q I v j c).length = I.1.length + (I.2.2.length + 1 + q) := by
  simp [splitNode, length_oneHot, hv]

private theorem take_splitNode {v : List Bool} (hv : v.length = I.1.length) (j c : ℕ) :
    (splitNode q I v j c).take I.1.length = v := by
  rw [splitNode, ← hv, List.take_left]

private theorem take_drop_splitNode {v : List Bool} (hv : v.length = I.1.length) (j c : ℕ) :
    ((splitNode q I v j c).drop I.1.length).take (I.2.2.length + 1) =
      oneHot (I.2.2.length + 1) j := by
  rw [splitNode, ← hv, List.drop_left]
  exact List.take_left' (length_oneHot _ _)

private theorem splitNode_inj {v v' : List Bool} (hv : v.length = I.1.length)
    (hv' : v'.length = I.1.length) {j j' c c' : ℕ} (hj : j < I.2.2.length + 1) (hc : c < q)
    (h : splitNode q I v j c = splitNode q I v' j' c') : v = v' ∧ j = j' ∧ c = c' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (hv.trans hv'.symm)
  obtain ⟨h₂, h₃⟩ := List.append_inj h₂ (by simp only [length_oneHot])
  exact ⟨h₁, oneHot_injOn hj h₂, oneHot_injOn hc h₃⟩

private theorem group_lt (v u : List Bool) : group q I v u < I.2.2.length + 1 :=
  Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (List.idxOf_le_length.trans (length_nbrs_le I v)))

private theorem splitEdge_comm {v u : List Bool} (h : v.headD false ≠ u.headD false) :
    splitEdge q I v u = splitEdge q I u v := by
  refine List.map_congr_left fun c _ => ?_
  revert h
  generalize v.headD false = a
  generalize u.headD false = b
  generalize I.1.headD false = d
  by_cases hc : c = 0 <;> cases a <;> cases b <;> cases d <;> simp [hc]

-- The twins of `v` in a hyperedge.
private theorem mem_splitEdge {v u y : List Bool} (hv : v.length = I.1.length)
    (hu : u.length = I.1.length) (h : v ≠ u) :
    y ∈ splitEdge q I v u ∧ y.take I.1.length = v ↔
      ∃ c < q, decide (c = 0) = decide (v.headD false = I.1.headD false) ∧
        y = splitNode q I v (group q I v u) c := by
  simp only [splitEdge, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hy⟩
    split_ifs at hy ⊢ with hs
    · exact ⟨c, hc, hs, rfl⟩
    · rw [take_splitNode hu] at hy
      exact absurd hy.symm h
  · rintro ⟨c, hc, hs, rfl⟩
    exact ⟨⟨c, hc, ite_eq_left hs⟩, take_splitNode hv _ _⟩

private theorem card_splitEdge {v u : List Bool} (hv : v.length = I.1.length)
    (hu : u.length = I.1.length) : (splitEdge q I v u).toFinset.card = q := by
  rw [List.toFinset_card_of_nodup]
  · simp [splitEdge]
  · refine List.Nodup.map_on (fun c hc c' hc' h => ?_) List.nodup_range
    rw [List.mem_range] at hc
    split_ifs at h
    · exact (splitNode_inj hv hv (group_lt v u) hc h).2.2
    · exact (splitNode_inj hv hu (group_lt v u) hc h).2.2
    · exact (splitNode_inj hu hv (group_lt u v) hc h).2.2
    · exact (splitNode_inj hu hu (group_lt u v) hc h).2.2

private theorem length_of_mem_splitEdge {v u y : List Bool} (hv : v.length = I.1.length)
    (hu : u.length = I.1.length) (hy : y ∈ splitEdge q I v u) :
    y.length = I.1.length + (I.2.2.length + 1 + q) := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
  split_ifs
  · exact length_splitNode hv _ _
  · exact length_splitNode hu _ _

-- The neighbours of `v` in the group `j`.
private theorem ncard_group (hq : 1 ≤ q) (v : List Bool) (j : ℕ) :
    {u | u ∈ nbrs I v ∧ group q I v u = j}.ncard = min q ((nbrs I v).length - q * j) := by
  have h : {u | u ∈ nbrs I v ∧ group q I v u = j} =
      ((((nbrs I v).drop (q * j)).take q).toFinset : Finset (List Bool)) := by
    ext u
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, group]
    constructor
    · rintro ⟨hu, rfl⟩
      have h := List.idxOf_lt_length_iff.mpr hu
      have h₁ := Nat.div_add_mod ((nbrs I v).idxOf u) q
      have h₂ := Nat.mod_lt ((nbrs I v).idxOf u) hq
      refine List.mem_iff_getElem.mpr ⟨(nbrs I v).idxOf u % q, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop, h₁, List.getElem_idxOf]
    · intro hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      simp only [List.length_take, List.length_drop, lt_inf_iff] at hi
      simp only [List.getElem_take, List.getElem_drop]
      refine ⟨List.getElem_mem _, ?_⟩
      rw [(nodup_nbrs I v).idxOf_getElem, Nat.mul_add_div hq, Nat.div_eq_of_lt hi.1, Nat.add_zero]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup
    (((nodup_nbrs I v).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _))]
  simp

private theorem length_leafSets (q : ℕ) (I : BipartiteInstance) (y : List Bool) :
    (leafSets q I y).length = q := by simp [leafSets]

private theorem length_of_mem_leafSets {y : List Bool} {l : List (List Bool)}
    (hl : l ∈ leafSets q I y) : l.length = q := by
  rcases List.mem_append.mp (List.mem_of_mem_take hl) with h | h
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    simp [splitEdge]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp

private theorem length_of_mem_of_mem_leafSets {y u : List Bool} {l : List (List Bool)}
    (hy : y.length = I.1.length + (I.2.2.length + 1 + q)) (hl : l ∈ leafSets q I y) (hu : u ∈ l) :
    u.length = I.1.length + (I.2.2.length + 1 + q) := by
  have hv : (y.take I.1.length).length = I.1.length := by simp [hy]
  rcases List.mem_append.mp (List.mem_of_mem_take hl) with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact length_of_mem_splitEdge hv (mem_nbrs_symm hv (List.mem_of_mem_filter hw)).1 hu
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    exact length_splitNode rfl _ _

variable {C' : List (ℕ × ℕ × ℕ)} (hq : 2 ≤ q)
  (hC' : ∀ y, y.length = I.1.length + (I.2.2.length + 1 + q) →
    listedNodes C' (q * q) y = (leafSets q I y).flatten)

include hC' in
private theorem mem_listedSets_iff {y : List Bool}
    (hy : y.length = I.1.length + (I.2.2.length + 1 + q)) {e : Finset (List Bool)} :
    e ∈ listedSets C' q y ↔ ∃ l ∈ leafSets q I y, l.toFinset = e := by
  have hl := length_leafSets q I y
  simp only [mem_listedSets, listedBlock, hC' y hy,
    flatten_block _ fun l hl => length_of_mem_leafSets hl]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.getElem_mem (by omega : i < _), by rw [List.getD_eq_getElem _ _ (by omega)]⟩
  · rintro ⟨l, h, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, by omega, by rw [List.getD_eq_getElem _ _ hi]⟩

include hq hC' in
-- The hyperedges through `y` come from the neighbours of its first bits.
private theorem exists_of_isHyperedge {e : Finset (List Bool)} {y : List Bool}
    (he : IsHyperedge C' q (I.1.length + (I.2.2.length + 1 + q)) e) (hy : y ∈ e) :
    ∃ u ∈ nbrs I (y.take I.1.length), (splitEdge q I (y.take I.1.length) u).toFinset = e := by
  obtain ⟨h₁, h₂⟩ := he
  obtain ⟨hl, h₃⟩ := h₂ y hy
  obtain ⟨l, h₄, rfl⟩ := (mem_listedSets_iff hC' hl).mp h₃
  rcases List.mem_append.mp (List.mem_of_mem_take h₄) with h | h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨u, List.mem_of_mem_filter hu, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    have : ((List.range q).map fun _ => splitNode q I I.1 0 0).toFinset ⊆
        {splitNode q I I.1 0 0} := by
      intro u hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card this
    rw [h₁, Finset.card_singleton] at this
    omega

include hq hC' in
-- The set of each edge of the instance of BIPARTITE_q is a hyperedge.
private theorem isHyperedge_splitEdge {v u : List Bool} (hv : v.length = I.1.length)
    (hu : u ∈ nbrs I v) :
    IsHyperedge C' q (I.1.length + (I.2.2.length + 1 + q)) (splitEdge q I v u).toFinset := by
  obtain ⟨hu', hv', hne⟩ := mem_nbrs_symm hv hu
  refine ⟨card_splitEdge hv hu', fun y hy => ?_⟩
  have hl := length_of_mem_splitEdge hv hu' (List.mem_toFinset.mp hy)
  refine ⟨hl, (mem_listedSets_iff hC' hl).mpr ?_⟩
  -- The set is listed at each twin of an end.
  have key : ∀ (w x : List Bool) (c : ℕ), w.length = I.1.length → x ∈ nbrs I w →
      splitEdge q I w x ∈ leafSets q I (splitNode q I w (group q I w x) c) := by
    intro w x c hw hx
    rw [leafSets, take_splitNode hw, take_drop_splitNode hw, List.take_append]
    refine List.mem_append_left _ ?_
    rw [List.take_of_length_le]
    · exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup ((nodup_nbrs I w).filter _),
        ← Set.ncard_coe_finset]
      refine le_trans (le_of_eq ?_) ((ncard_group (I := I) (by omega) w (group q I w x)).le.trans
        (min_le_left _ _))
      congr 1
      ext z
      simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h => oneHot_injOn (group_lt w z) h, fun h => by rw [h]⟩
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  split_ifs
  · exact ⟨_, key v u c hv hu, rfl⟩
  · exact ⟨_, key u v c hu' hv', by rw [splitEdge_comm hne]⟩

include hq hC' in
-- A node on a hyperedge is a twin of a group of its first bits.
private theorem eq_splitNode_of_isHyperedge {e : Finset (List Bool)} {y : List Bool}
    (he : IsHyperedge C' q (I.1.length + (I.2.2.length + 1 + q)) e) (hy : y ∈ e) :
    (y.take I.1.length).length = I.1.length ∧ ∃ j < I.2.2.length + 1, ∃ c < q,
      decide (c = 0) = decide ((y.take I.1.length).headD false = I.1.headD false) ∧
        y = splitNode q I (y.take I.1.length) j c := by
  have hv : (y.take I.1.length).length = I.1.length := by simp [(he.2 y hy).1]
  obtain ⟨u, hu, rfl⟩ := exists_of_isHyperedge hq hC' he hy
  obtain ⟨hu', -, hne⟩ := mem_nbrs_symm hv hu
  obtain ⟨c, hc, hs, h⟩ := (mem_splitEdge hv hu' fun h => hne (by rw [← h])).mp
    ⟨List.mem_toFinset.mp hy, rfl⟩
  exact ⟨hv, _, group_lt _ _, c, hc, hs, h⟩

include hq hC' in
-- The degree of a twin of a group is the number of neighbours in the group.
private theorem ncard_isHyperedge {v : List Bool} (hv : v.length = I.1.length) {j c : ℕ}
    (hj : j < I.2.2.length + 1) (hc : c < q)
    (hs : decide (c = 0) = decide (v.headD false = I.1.headD false)) :
    {e | IsHyperedge C' q (I.1.length + (I.2.2.length + 1 + q)) e ∧
      splitNode q I v j c ∈ e}.ncard = min q ((nbrs I v).length - q * j) := by
  have hne : ∀ u ∈ nbrs I v, u.length = I.1.length ∧ v ≠ u := fun u hu =>
    ⟨(mem_nbrs_symm hv hu).1, fun h => (mem_nbrs_symm hv hu).2.2 (by rw [← h])⟩
  rw [← ncard_group (by omega) v j]
  symm
  refine Set.ncard_congr (fun u _ => (splitEdge q I v u).toFinset) (fun u hu => ?_)
    (fun u w hu hw h => ?_) fun e he => ?_
  · obtain ⟨hu, rfl⟩ := hu
    exact ⟨isHyperedge_splitEdge hq hC' hv hu, List.mem_toFinset.mpr
      ((mem_splitEdge hv (hne u hu).1 (hne u hu).2).mpr ⟨c, hc, hs, rfl⟩).1⟩
  · -- The other end of the edge is on its hyperedge, in some twin.
    obtain ⟨c', hc', hs'⟩ : ∃ c' < q,
        decide (c' = 0) ≠ decide (v.headD false = I.1.headD false) := by
      by_cases h : v.headD false = I.1.headD false
      · exact ⟨1, hq, by rw [decide_eq_true h]; decide⟩
      · exact ⟨0, by omega, by rw [decide_eq_false h]; decide⟩
    have hmem : splitNode q I u (group q I u v) c' ∈ splitEdge q I v u :=
      List.mem_map.mpr ⟨c', List.mem_range.mpr hc', ite_eq_right hs'⟩
    have h' : splitNode q I u (group q I u v) c' ∈ splitEdge q I v w := by
      rw [← List.mem_toFinset, ← h, List.mem_toFinset]
      exact hmem
    obtain ⟨d, _, hd⟩ := List.mem_map.mp h'
    split_ifs at hd
    · exact absurd (by rw [← take_splitNode hv, hd, take_splitNode (hne u hu.1).1]) (hne u hu.1).2
    · rw [← take_splitNode (q := q) (hne u hu.1).1 (group q I u v) c', ← hd,
        take_splitNode (hne w hw.1).1]
  · obtain ⟨he, hy⟩ := he
    obtain ⟨u, hu, rfl⟩ := exists_of_isHyperedge hq hC' he hy
    rw [take_splitNode hv] at hu hy ⊢
    obtain ⟨c', hc', _, h⟩ := (mem_splitEdge hv (hne u hu).1 (hne u hu).2).mp
      ⟨List.mem_toFinset.mp hy, take_splitNode hv _ _⟩
    exact ⟨u, ⟨hu, (splitNode_inj hv hv hj hc h).2.1.symm⟩, rfl⟩

end split

private theorem polyMin {C : α → List (ℕ × ℕ × ℕ)} {k : α → ℕ} (hC : PolyRaw C) (hk : PolyRaw k) :
    PolyRaw (fun a => List.range (min (k a) (C a).length)) ∧
      PolyRaw fun a => min (k a) (C a).length := by
  have h : PolyRaw fun a => List.range (min (k a) (C a).length) :=
    (PolyRaw.take_comp hC.range_length_comp hk).congr fun a => List.take_range
  exact ⟨h, h.length_comp.congr fun a => List.length_range⟩

@[local fun_prop]
private theorem polyNbrs {I : α → BipartiteInstance} {v : α → List Bool} (hI : PolyRaw I)
    (hv : PolyRaw v) : PolyRaw fun a => nbrs (I a) (v a) := by
  have h {γ : Type} [BitstringEncoding γ] {i : γ → α} {u : γ → List Bool} (hi : PolyRaw i)
      (hu : PolyRaw u) : PolyRaw fun a =>
        listedNodes (I (i a)).2.2 (min (I (i a)).2.1 (I (i a)).2.2.length) (u a) :=
    have hI := hi.comp hI
    have ⟨h₁, h₂⟩ := polyMin (C := fun a => (I (i a)).2.2) (by fun_prop)
      (k := fun a => (I (i a)).2.1) (by fun_prop)
    polyListedNodes (by fun_prop) h₂ h₁ hu
  have h₁ := h .id hv
  have h₂ := h (.fst (α := α) (β := List Bool)) .snd
  unfold nbrs
  fun_prop

@[local fun_prop]
private theorem polyOneHot {β : Type} [BitstringEncoding β] {l : α → List β} {j : α → ℕ}
    (hl : PolyRaw l) (hj : PolyRaw j) : PolyRaw fun a => oneHot ((l a).length + 1) (j a) := by
  have h : PolyRaw fun a => List.range ((l a).length + 1) :=
    (PolyRaw.append hl.range_length_comp (.singleton hl.length_comp)).congr fun a =>
      List.range_succ.symm
  unfold oneHot
  fun_prop

@[local fun_prop]
private theorem polySplitNode (q : ℕ) {I : α → BipartiteInstance} {v : α → List Bool} {j c : α → ℕ}
    (hI : PolyRaw I) (hv : PolyRaw v) (hj : PolyRaw j) (hc : PolyRaw c) :
    PolyRaw fun a => splitNode q (I a) (v a) (j a) (c a) := by
  have h : PolyRaw fun a => oneHot q (c a) := by
    unfold oneHot
    fun_prop
  unfold splitNode
  fun_prop

private theorem polyLeafSets (q : ℕ) :
    PolyRaw fun a : BipartiteInstance × List Bool => leafSets q a.1 a.2 := by
  unfold leafSets splitEdge group
  fun_prop

private theorem PPAMod_subset {q : ℕ} (hq : 2 ≤ q) : PPAMod q ⊆ syntacticClass (leafMod q) := by
  have hl (I : BipartiteInstance) : (splitNode q I I.1 0 0).length =
      I.1.length + (I.2.2.length + 1 + q) := length_splitNode rfl _ _
  obtain ⟨circ, hc, hC⟩ := exists_listedNodes (α := BipartiteInstance)
    (nodes := fun a => (leafSets q a.1 a.2).flatten) (polyLeafSets q).flatten_comp
    (pad := fun I => splitNode q I I.1 0 0) (by fun_prop) (q * q) fun I y hy => by
      rw [hl] at hy ⊢
      refine ⟨?_, fun u hu => ?_⟩
      · rw [List.length_flatten, List.map_congr_left fun l h => length_of_mem_leafSets h]
        simp [length_leafSets]
      · obtain ⟨l, h, hu⟩ := List.mem_flatten.mp hu
        exact length_of_mem_of_mem_leafSets hy h hu
  simp only [hl] at hC
  -- The degree of the last group of `v` is the remainder of the degree of `v`.
  have hdeg (I : BipartiteInstance) {v : List Bool} (hv : v.length = I.1.length) {c : ℕ}
      (hc : c < q) (hs : decide (c = 0) = decide (v.headD false = I.1.headD false)) :
      {e | IsHyperedge (circ I) q (I.1.length + (I.2.2.length + 1 + q)) e ∧
        splitNode q I v ((nbrs I v).length / q) c ∈ e}.ncard =
        {u : List Bool | u.length = I.1.length ∧ Edge I.2.2 I.2.1 v u}.ncard % q := by
    rw [ncard_isHyperedge hq (hC I) hv (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      (length_nbrs_le I v))) hc hs, ncard_edge_eq hv]
    have h₁ := Nat.div_add_mod (nbrs I v).length q
    have h₂ := Nat.mod_lt (nbrs I v).length (show 0 < q by omega)
    omega
  have hs : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := BipartiteInstance) p.1).elim [] Prod.fst :=
    .comp .fst (.of_bits
      (PolyRaw.decodeElim polyCanonical_bipartite polyDecodable_bipartite .fst []))
  refine syntacticClass_subset (A := fun x => (bitDecode (α := BipartiteInstance) x).elim []
      fun I => bitEncode ((splitNode q I I.1 ((nbrs I I.1).length / q) 0, circ I) : LeafInstance))
    (B := fun p => p.2.take ((bitDecode (α := BipartiteInstance) p.1).elim [] Prod.fst).length)
    ?_ ?_ ?_ ?_
  · exact PolyRaw.decodeElim polyCanonical_bipartite polyDecodable_bipartite
      (.comp (.pair (by fun_prop) hc) polyEncodeRaw) []
  · exact PolyRaw.isPolyTime (by fun_prop)
  · intro x y hy
    cases hx : bitDecode (α := BipartiteInstance) x with
    | none => exact ⟨[], rfl⟩
    | some I =>
      obtain ⟨hv, h⟩ := (bipartiteMod_iff hx y).mp hy
      obtain ⟨c, hc, hs⟩ : ∃ c < q,
          decide (c = 0) = decide (y.headD false = I.1.headD false) := by
        by_cases h : y.headD false = I.1.headD false
        · exact ⟨0, by omega, by rw [decide_eq_true h]; decide⟩
        · exact ⟨1, hq, by rw [decide_eq_false h]; decide⟩
      refine ⟨splitNode q I y ((nbrs I y).length / q) c, ?_⟩
      rw [Option.elim_some, leafMod_iff (bitDecode_bitEncode _), length_splitNode hv,
        length_splitNode rfl, hdeg I hv hc hs, Nat.mod_mod]
      refine ⟨rfl, h.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨fun e => h.1 ?_, h.2⟩⟩
      · obtain ⟨rfl, -⟩ := h
        rw [show c = 0 by simpa using hs]
      · rw [← take_splitNode hv, e, take_splitNode rfl]
  · intro x y hy
    cases hx : bitDecode (α := BipartiteInstance) x with
    | none =>
      rw [hx] at hy
      obtain rfl : y = [] := of_decide_eq_true hy
      simp [bipartiteMod, hx]
    | some I =>
      rw [hx, Option.elim_some, leafMod_iff (bitDecode_bitEncode _), length_splitNode rfl] at hy
      simp only [Option.elim_some]
      obtain ⟨hl, ⟨rfl, h⟩ | ⟨hne, h⟩⟩ := hy
      · rw [hdeg I rfl (by omega) (by simp), Nat.mod_mod] at h
        rw [take_splitNode rfl, bipartiteMod_iff hx]
        exact ⟨rfl, Or.inl ⟨rfl, h⟩⟩
      · obtain ⟨e, he, hy⟩ := Set.nonempty_of_ncard_ne_zero fun h' => h (by rw [h', Nat.zero_mod])
        obtain ⟨hv, j, hj, c, hc, hs, hy'⟩ := eq_splitNode_of_isHyperedge hq (hC I) he hy
        rw [hy', ncard_isHyperedge hq (hC I) hv hj hc hs] at h
        -- The group is not full, so it is the last one.
        have ht : (nbrs I (y.take I.1.length)).length - q * j < q := by
          by_contra ht
          rw [Nat.min_eq_left (not_lt.mp ht), Nat.mod_self] at h
          exact h rfl
        rw [Nat.min_eq_right ht.le, Nat.mod_eq_of_lt ht] at h
        obtain ⟨hj', hd⟩ := (Nat.div_mod_unique (show 0 < q by omega)).mpr
          ⟨show (nbrs I (y.take I.1.length)).length - q * j + q * j =
            (nbrs I (y.take I.1.length)).length by omega, ht⟩
        rw [bipartiteMod_iff hx, ncard_edge_eq hv]
        refine ⟨hv, Or.inr ⟨fun e => hne ?_, by rwa [hd]⟩⟩
        rw [hy', ← hj', e, show c = 0 by simpa [e] using hs]

/-! ### LEAF_q defines PPA_q -/

/-- **LEAF_q defines the class PPA_q.** For every integer $q \ge 2$, the class of the total search
problems that reduce to LEAF$_q$ is $\mathsf{PPA}_q$, the class of the total search problems that
reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP (polynomially
balanced, decidable in polynomial time, and total: every input has a solution), and it reduces to a
search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a solution, and
$B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5,
p. 11, proved in Appendix A, for its Definitions 2.1 and 2.3. The source does not prove the
statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node
here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and Definition 2.3 writes
the condition for the trivial solution of LEAF$_q$ with $\deg(v)$, read here as $\deg(v^*)$. -/
public theorem syntacticClass_leafMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (leafMod q) = PPAMod q :=
  (subset_PPAMod (by omega)).antisymm (PPAMod_subset hq)

end Cslib.Complexity.ModularTotalSearch
