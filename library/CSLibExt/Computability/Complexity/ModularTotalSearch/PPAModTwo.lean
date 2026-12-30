/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ModularTotalSearch
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.ModularTotalSearch.LeafMod
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.UniformCircuits
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PPA_2 is PPA

The total search problems that reduce to BIPARTITE_2 are those that reduce to LEAF
(`Cslib.Complexity.ModularTotalSearch.PPAMod_two_eq_PPA`). The problems and their classes are those
of `CSLibExt.Computability.Complexity.ModularTotalSearch`.

## References

* Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2.
-/

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity.PolynomialEncoding Cslib.SearchProblemsWanted

/-! ### LEAF -/

-- The potential neighbours of the node `y` of a LEAF instance, in the order in which `C` lists them
-- and with repetitions.
private def neighbors (C : List (ℕ × ℕ × ℕ)) (y : List Bool) : List (List Bool) :=
  (listedNodes C 2 y).filter fun u => decide (u.length = y.length) && !decide (u = y)

private theorem mem_neighbors {C : List (ℕ × ℕ × ℕ)} {n : ℕ} {v : Fin n → Bool} {y : List Bool} :
    y ∈ neighbors C (List.ofFn v) ↔ ∃ u ∈ leafNeighbors C v, List.ofFn u = y := by
  simp only [neighbors, leafNeighbors, List.mem_filter, Finset.mem_filter, Finset.mem_univ,
    true_and, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hy, rfl, hne⟩
    exact ⟨y.get, by simpa [← List.ofFn_injective.ne_iff] using ⟨hne, hy⟩, List.ofFn_get y⟩
  · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
    exact ⟨hu, List.length_ofFn, List.ofFn_injective.ne hne⟩

private theorem card_leafNeighbors (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) :
    (leafNeighbors C v).card = (neighbors C (List.ofFn v)).dedup.length := by
  classical
  rw [← Finset.card_image_of_injective _ List.ofFn_injective,
    ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext y
  simp [mem_neighbors]

private theorem card_leafNeighbors_le (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) :
    (leafNeighbors C v).card ≤ 2 := by
  rw [card_leafNeighbors]
  exact ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans
    (by simp [listedNodes])

private theorem leaf_iff {x d : List Bool} {C : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (d, C)) (y : List Bool) :
    leaf x y = true ↔ if (leafNeighbors C fun _ : Fin d.length => false).card = 1 then
      (∃ v : Fin d.length → Bool, List.ofFn v = y ∧ v ≠ (fun _ => false) ∧
        (leafNeighbors C v).card = 1) ∨
        ∃ u v : Fin d.length → Bool, List.ofFn u ++ List.ofFn v = y ∧ u ∈ leafNeighbors C v ∧
          v ∉ leafNeighbors C u
      else y = [] := by
  simp only [leaf, hx]
  split_ifs <;> simp

/-! ### LEAF_2 -/

-- The other one of `a` and `b` if `v` is one of them, and `v` otherwise.
private def partner (v a b : List Bool) : List Bool := if a = v then b else if b = v then a else v

-- The partners of the node `v` of a LEAF_2 instance in the two pairs that `C` lists at `v`.
private def partners (C : List (ℕ × ℕ × ℕ)) (v : List Bool) : List (List Bool) :=
  [partner v ((listedNodes C (2 * 2) v).getD 0 []) ((listedNodes C (2 * 2) v).getD 1 []),
    partner v ((listedNodes C (2 * 2) v).getD 2 []) ((listedNodes C (2 * 2) v).getD 3 [])]

private theorem mem_partners {C : List (ℕ × ℕ × ℕ)} {u v : List Bool} (h : u ≠ v) :
    u ∈ partners C v ↔ {u, v} ∈ listedSets C 2 v := by
  have key (a b : List Bool) :
      u = partner v a b ↔ ({u, v} : Finset (List Bool)) = {a, b} := by
    simp only [partner, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun e w => ?_, fun e => ?_⟩
    · split_ifs at e <;> grind
    · have h₁ := e u
      have h₂ := e v
      grind
  simp [partners, key, listedSets, listedNodes, List.range_succ]

-- The degree of a node of a LEAF_2 instance is the number of the other nodes that are its partners
-- and have it as a partner.
private theorem leafModDegree_two (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) :
    leafModDegree 2 C v = (Finset.univ.filter fun u : Fin n → Bool => u ≠ v ∧
      List.ofFn u ∈ partners C (List.ofFn v) ∧ List.ofFn v ∈ partners C (List.ofFn u)).card := by
  classical
  symm
  refine Finset.card_nbij (fun u => {u, v}) (fun u hu => ?_) (fun u hu u' _ h => ?_) fun e he => ?_
  · obtain ⟨huv, h₁, h₂⟩ := (Finset.mem_filter.mp hu).2
    rw [mem_partners (List.ofFn_injective.ne huv)] at h₁
    rw [mem_partners (List.ofFn_injective.ne huv.symm), Finset.pair_comm] at h₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
      ?_⟩, by simp⟩
    simp [h₁, h₂]
  · have h : ({u, v} : Finset (Fin n → Bool)) = {u', v} := h
    exact (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self u {v})).resolve_right fun h =>
      (Finset.mem_filter.mp hu).2.1 (Finset.mem_singleton.mp h)
  · obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨h₂, h⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨u, huv, rfl⟩ : ∃ u, u ≠ v ∧ e = {u, v} := by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h₂
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨b, hab.symm, Finset.pair_comm _ _⟩
      · exact ⟨a, Finset.mem_singleton.mp hv ▸ hab, by rw [Finset.mem_singleton.mp hv]⟩
    rw [Finset.image_insert, Finset.image_singleton] at h
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, ?_⟩, rfl⟩
    · exact (mem_partners (List.ofFn_injective.ne huv)).mpr (h v (by simp))
    · rw [mem_partners (List.ofFn_injective.ne huv.symm), Finset.pair_comm]
      exact h u (by simp)

private theorem leafMod_two_iff {x s : List Bool} {C : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (s, C)) {n : ℕ} {w : Fin n → Bool} (hw : List.ofFn w = s)
    (y : List Bool) : leafMod 2 x y = true ↔
      ∃ v : Fin n → Bool, List.ofFn v = y ∧ (v = w ↔ leafModDegree 2 C v % 2 = 0) := by
  obtain rfl : s.length = n := by rw [← hw, List.length_ofFn]
  simp only [leafMod, hx, decide_eq_true_eq]
  simp only [Nat.ModEq, Nat.zero_mod]
  refine exists_congr fun v => and_congr_right ?_
  rintro rfl
  have h : List.ofFn v = s ↔ v = w := by rw [← List.ofFn_injective.eq_iff, hw]
  rw [Ne, h]
  tauto

-- Every input of LEAF_q has a solution: the degrees add up to `q` times the number of hyperedges.
private theorem exists_leafMod (q : ℕ) (x : List Bool) : ∃ y, leafMod q x y = true := by
  classical
  cases hx : bitDecode (α := LeafInstance) x with
  | none => exact ⟨[], by simp [leafMod, hx]⟩
  | some I =>
    obtain ⟨s, C⟩ := I
    simp only [leafMod, hx, decide_eq_true_eq]
    by_cases h : ∃ v : Fin s.length → Bool, List.ofFn v ≠ s ∧ ¬leafModDegree q C v ≡ 0 [MOD q]
    · obtain ⟨v, hv⟩ := h
      exact ⟨_, v, rfl, Or.inr hv⟩
    · push Not at h
      refine ⟨s, s.get, List.ofFn_get s, Or.inl ⟨rfl, Nat.modEq_zero_iff_dvd.mpr ?_⟩⟩
      have hsum : ∑ v : Fin s.length → Bool, leafModDegree q C v =
          (leafModEdges q C s.length).card * q := by
        simp only [leafModDegree, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_const_nat fun e he => ?_
        rw [← (Finset.mem_filter.mp he).2.1]
        simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.get)] at hsum
      refine (Nat.dvd_add_left (Finset.dvd_sum fun v hv => ?_)).mp (hsum ▸ Nat.dvd_mul_left _ _)
      exact Nat.modEq_zero_iff_dvd.mp (h v fun h' => (Finset.mem_erase.mp hv).1
        (List.ofFn_injective (h'.trans (List.ofFn_get s).symm)))

/-! ### Reductions and circuits -/

-- If each input `A x` of `S'` has a solution and `B` sends all its solutions to solutions of the
-- input `x` of `S`, then the total search problems that reduce to `S` reduce to `S'`.
private theorem syntacticClass_mono {S S' : SearchRel} {A : List Bool → List Bool}
    {B : List Bool × List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (h₁ : ∀ x, ∃ y, S' (A x) y = true) (h₂ : ∀ x y, S' (A x) y = true → S x (B (x, y)) = true) :
    syntacticClass S ⊆ syntacticClass S' := by
  rintro R ⟨hR, A₀, B₀, hA₀, hB₀, h⟩
  refine ⟨hR, fun x => A (A₀ x), fun p => B₀ (p.1, B (A₀ p.1, p.2)), hA₀.comp hA, ?_, fun x =>
    ⟨fun hn => ?_, fun y hy => (h x).2 _ (h₂ _ _ hy)⟩⟩
  · have := PolyRaw.of_bits hA₀
    have := PolyRaw.of_bitsPair hB
    exact PolyRaw.isPolyTime (.comp (by fun_prop) (.of_bitsPair hB₀))
  · obtain ⟨y, hy⟩ := h₁ (A₀ x)
    simp [hn y] at hy

variable {α : Type} [BitstringEncoding α]

-- The blocks of `n` entries of the concatenation of lists of length `n` are these lists.
private theorem map_range_blocks {n : ℕ} (L : List (List Bool)) (hL : ∀ l ∈ L, l.length = n) :
    ((List.range L.length).map fun i => (L.flatten.drop (i * n)).take n) = L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have ih := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    obtain rfl := hL l List.mem_cons_self
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    refine congrArg₂ _ (by simp) (Eq.trans (List.map_congr_left fun i _ => ?_) ih)
    rw [Function.comp_apply, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left]

-- If `nodes` is a polynomial-time map to lists of `K` nodes, then a polynomial-time map sends every
-- `a` to a circuit that lists `nodes (a, v)` at each node `v` as long as `d a`.
private theorem exists_circuit {nodes : α × List Bool → List (List Bool)} (hn : PolyRaw nodes)
    {d : α → List Bool} (hd : PolyRaw d) (K : ℕ)
    (h : ∀ a v, v.length = (d a).length → (nodes (a, v)).length = K ∧
      ∀ u ∈ nodes (a, v), u.length = v.length) :
    ∃ circ : α → List (ℕ × ℕ × ℕ), PolyRaw circ ∧
      ∀ a v, v.length = (d a).length → listedNodes (circ a) K v = nodes (a, v) := by
  have hl (a : α) (v : List Bool) (hv : v.length = (d a).length) :
      (nodes (a, v)).flatten.length = K * v.length := by
    rw [List.length_flatten, List.sum_eq_length_nsmul _ v.length (by simpa using (h a v hv).2),
      List.length_map, (h a v hv).1, smul_eq_mul]
  obtain ⟨circ, hc, hC⟩ := UniformCircuits.exists_polyRaw_circuit hn.flatten_comp hd
    (r := fun a => ((List.range K).map fun _ => d a).flatten) (by fun_prop)
  refine ⟨circ, hc, fun a v hv => ?_⟩
  obtain ⟨t, ht⟩ := hC a v hv (by simp [hl a v hv, hv, List.length_flatten])
  have hd : (EvalCircuit v (circ a)).drop ((EvalCircuit v (circ a)).length - K * v.length) =
      (nodes (a, v)).flatten := by
    rw [← hl a v hv, ← ht, List.length_append, Nat.add_sub_cancel, List.drop_left]
  rw [listedNodes]
  simp only [hd]
  conv_rhs => rw [← map_range_blocks _ (h a v hv).2, (h a v hv).1]

@[local fun_prop]
private theorem polyListed (k : ℕ) {C : α → List (ℕ × ℕ × ℕ)} {v : α → List Bool} (hC : PolyRaw C)
    (hv : PolyRaw v) : PolyRaw fun a => listedNodes (C a) k (v a) :=
  .map_const (List.range k) fun _ _ => .take_comp (by fun_prop) hv.length_comp

@[local fun_prop]
private theorem polyNeighbors {C : α → List (ℕ × ℕ × ℕ)} {y : α → List Bool} (hC : PolyRaw C)
    (hy : PolyRaw y) : PolyRaw fun a => neighbors (C a) (y a) := by
  unfold neighbors
  fun_prop

@[local fun_prop]
private theorem polyPartners {C : α → List (ℕ × ℕ × ℕ)} {v : α → List Bool} (hC : PolyRaw C)
    (hv : PolyRaw v) : PolyRaw fun a => partners (C a) (v a) := by
  unfold partners partner
  fun_prop

private theorem polyEncodeInstance : PolyRaw fun I : LeafInstance => bitEncode I :=
  ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩

private theorem polyDecodeElim {β : Type} [BitstringEncoding β] {g : LeafInstance → β}
    (hg : PolyRaw g) (b : β) :
    IsPolyTime fun x => (bitDecode (α := LeafInstance) x).elim b g := by
  open FrameLoop in
  refine PolyRaw.decodeElim ?_ ?_ hg b
  · exact polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)))
  · exact polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)))

/-! ### From LEAF to LEAF_2 -/

-- The nodes that the LEAF_2 instance lists at `y`: the sets `{y, u}` for the two nodes `u` that `C`
-- lists at `y`, with `y` for a node that is cut short.
private def pairNodes (C : List (ℕ × ℕ × ℕ)) (y : List Bool) : List (List Bool) :=
  (listedNodes C 2 y).flatMap fun u => [y, if u.length = y.length then u else y]

-- The potential neighbours of `y` that do not have `y` as a potential neighbour.
private def oneWay (C : List (ℕ × ℕ × ℕ)) (y : List Bool) : List (List Bool) :=
  (neighbors C y).filter fun u => !decide (y ∈ neighbors C u)

@[local fun_prop]
private theorem polyOneWay {C : α → List (ℕ × ℕ × ℕ)} {y : α → List Bool} (hC : PolyRaw C)
    (hy : PolyRaw y) : PolyRaw fun a => oneWay (C a) (y a) := by
  unfold oneWay
  fun_prop

section pairNodes

variable {C C' : List (ℕ × ℕ × ℕ)} {n : ℕ}
  (hC : ∀ y : List Bool, y.length = n → listedNodes C' (2 * 2) y = pairNodes C y)

include hC in
private theorem mem_partners_pairNodes {u v : Fin n → Bool} (huv : u ≠ v) :
    List.ofFn u ∈ partners C' (List.ofFn v) ↔ u ∈ leafNeighbors C v := by
  have h : partners C' (List.ofFn v) = (listedNodes C 2 (List.ofFn v)).map fun w =>
      if w.length = n then w else List.ofFn v := by
    rw [partners, hC _ List.length_ofFn]
    simp [partner, pairNodes, listedNodes, List.range_succ]
  simp only [h, List.mem_map, leafNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, huv, Ne,
    not_false_eq_true]
  constructor
  · rintro ⟨w, hw, he⟩
    split_ifs at he
    · exact he ▸ hw
    · exact absurd (List.ofFn_injective he.symm) huv
  · exact fun hu => ⟨_, hu, ite_eq_left List.length_ofFn⟩

include hC in
private theorem leafModDegree_pairNodes {v : Fin n → Bool}
    (hv : ∀ u ∈ leafNeighbors C v, v ∈ leafNeighbors C u) :
    leafModDegree 2 C' v = (leafNeighbors C v).card := by
  rw [leafModDegree_two]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases huv : u = v
  · simp [huv, leafNeighbors]
  · rw [mem_partners_pairNodes hC huv, mem_partners_pairNodes hC (Ne.symm huv)]
    simpa [huv] using hv u

end pairNodes

private theorem syntacticClass_leaf_subset : syntacticClass leaf ⊆ syntacticClass (leafMod 2) := by
  obtain ⟨circ, hc, hC⟩ := exists_circuit (α := LeafInstance)
    (nodes := fun a => pairNodes a.1.2 a.2) (by unfold pairNodes; fun_prop) (d := fun I => I.1)
    (by fun_prop) (2 * 2) fun I v _ => by
      refine ⟨by simp [pairNodes, listedNodes, List.range_succ], fun u hu => ?_⟩
      simp only [pairNodes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
      obtain ⟨w, -, rfl | rfl⟩ := hu
      · rfl
      · split_ifs with h
        exacts [h, rfl]
  have hs : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := LeafInstance) p.1).elim [] Prod.snd :=
    .comp .fst (.of_bits (polyDecodeElim (by fun_prop) []))
  -- An instance in which `0ⁿ` is no leaf goes to the empty bit string.
  refine syntacticClass_mono
    (A := fun x => (bitDecode (α := LeafInstance) x).elim [] fun I =>
      if (neighbors I.2 (I.1.map fun _ => false)).dedup.length = 1 then
        bitEncode ((I.1.map fun _ => false, circ I) : LeafInstance) else [])
    (B := fun p => (oneWay ((bitDecode (α := LeafInstance) p.1).elim [] Prod.snd) p.2).headD [] ++
      p.2) (polyDecodeElim ?_ []) (PolyRaw.isPolyTime ?_) (fun x => exists_leafMod 2 _) ?_
  · exact .ite_comp (by fun_prop) (.comp (.pair (by fun_prop) hc) polyEncodeInstance) .nil
  · fun_prop
  intro x y hy
  cases hx : bitDecode (α := LeafInstance) x with
  | none =>
    simp only [hx, Option.elim_none] at hy ⊢
    obtain rfl : y = [] := of_decide_eq_true hy
    simp [leaf, hx, oneWay, neighbors, listedNodes]
  | some I =>
    obtain ⟨d, C⟩ := I
    have h₀ : (List.ofFn fun _ : Fin d.length => false) = d.map fun _ => false := by simp
    simp only [hx, Option.elim_some, ← h₀, ← card_leafNeighbors] at hy ⊢
    rw [leaf_iff hx]
    split_ifs at hy ⊢ with h₁
    · obtain ⟨v, rfl, hv⟩ := (leafMod_two_iff (bitDecode_bitEncode _) rfl y).mp hy
      cases ho : oneWay C (List.ofFn v) with
      | nil =>
        rw [leafModDegree_pairNodes (hC (d, C)) fun u hu => by
          by_contra h
          have : List.ofFn u ∈ oneWay C (List.ofFn v) := List.mem_filter.mpr
            ⟨mem_neighbors.mpr ⟨u, hu, rfl⟩, by simpa [mem_neighbors] using h⟩
          simp [ho] at this] at hv
        have := card_leafNeighbors_le C v
        have hne : v ≠ fun _ => false := by
          rintro rfl
          simp [h₁] at hv
        have := mt hv.mpr hne
        exact Or.inl ⟨v, rfl, hne, by omega⟩
      | cons u l =>
        obtain ⟨hu, h⟩ := List.mem_filter.mp (ho ▸ List.mem_cons_self : u ∈ oneWay C (List.ofFn v))
        obtain ⟨w, hw, rfl⟩ := mem_neighbors.mp hu
        exact Or.inr ⟨w, v, rfl, hw, by simpa [mem_neighbors] using h⟩
    · obtain rfl : y = [] := of_decide_eq_true hy
      simp [oneWay, neighbors, listedNodes]

/-! ### From LEAF_2 to LEAF -/

-- The exchange of the designated node `s` and the zero node.
private def exchange (s v : List Bool) : List Bool := Equiv.swap (s.map fun _ => false) s v

private theorem exchange_ofFn (s : List Bool) (v : Fin s.length → Bool) :
    exchange s (List.ofFn v) = List.ofFn (Equiv.swap (fun _ => false) s.get v) := by
  rw [exchange, ← List.ofFn_injective.swap_apply, List.ofFn_get]
  simp

@[local fun_prop]
private theorem polyExchange {s v : α → List Bool} (hs : PolyRaw s) (hv : PolyRaw v) :
    PolyRaw fun a => exchange (s a) (v a) := by
  simp only [exchange, Equiv.swap_apply_def]
  fun_prop

-- The nodes that the LEAF instance lists at `y`.
private def leafNodes (I : LeafInstance) (y : List Bool) : List (List Bool) :=
  (partners I.2 (exchange I.1 y)).map fun u =>
    if u.length = I.1.length ∧ exchange I.1 y ∈ partners I.2 u then exchange I.1 u else y

section leafNodes

variable {s : List Bool} {C C' : List (ℕ × ℕ × ℕ)}
  (hC : ∀ y : List Bool, y.length = s.length → listedNodes C' 2 y = leafNodes (s, C) y)

include hC in
private theorem mem_leafNeighbors_leafNodes {u v : Fin s.length → Bool} :
    u ∈ leafNeighbors C' v ↔ u ≠ v ∧
      exchange s (List.ofFn u) ∈ partners C (exchange s (List.ofFn v)) ∧
        exchange s (List.ofFn v) ∈ partners C (exchange s (List.ofFn u)) := by
  have he (y : List Bool) : exchange s (exchange s y) = y := Equiv.swap_apply_self _ _ _
  simp only [leafNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, hC _ List.length_ofFn,
    leafNodes, List.mem_map]
  refine and_congr_right fun huv => ⟨?_, fun ⟨h₁, h₂⟩ => ⟨_, h₁, ?_⟩⟩
  · rintro ⟨w, hw, h⟩
    split_ifs at h with hl
    · rw [← h, he]
      exact ⟨hw, hl.2⟩
    · exact absurd (List.ofFn_injective h.symm) huv
  · rw [ite_eq_left ⟨by rw [exchange_ofFn, List.length_ofFn], h₂⟩, he]

include hC in
private theorem card_leafNeighbors_leafNodes (v : Fin s.length → Bool) :
    (leafNeighbors C' v).card = leafModDegree 2 C (Equiv.swap (fun _ => false) s.get v) := by
  rw [leafModDegree_two]
  refine Finset.card_equiv (Equiv.swap (fun _ => false) s.get) fun u => ?_
  rw [mem_leafNeighbors_leafNodes hC, exchange_ofFn, exchange_ofFn]
  simp

end leafNodes

private theorem syntacticClass_leafMod_subset :
    syntacticClass (leafMod 2) ⊆ syntacticClass leaf := by
  obtain ⟨circ, hc, hC⟩ := exists_circuit (α := LeafInstance)
    (nodes := fun a => leafNodes a.1 a.2) (by unfold leafNodes; fun_prop) (d := fun I => I.1)
    (by fun_prop) 2 fun I v hv => by
      refine ⟨by simp [leafNodes, partners], fun u hu => ?_⟩
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
      split_ifs with h
      · simp only [exchange, Equiv.swap_apply_def]
        split_ifs <;> simp [h.1, hv]
      · rfl
  have hs : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := LeafInstance) p.1).elim [] Prod.fst :=
    .comp .fst (.of_bits (polyDecodeElim (by fun_prop) []))
  have hd {s : List Bool} {C : List (ℕ × ℕ × ℕ)} (v : Fin s.length → Bool) :
      (leafNeighbors (circ (s, C)) v).card =
        leafModDegree 2 C (Equiv.swap (fun _ => false) s.get v) :=
    card_leafNeighbors_leafNodes (hC (s, C)) v
  have hle {s : List Bool} (C : List (ℕ × ℕ × ℕ)) (v : Fin s.length → Bool) :
      leafModDegree 2 C v ≤ 2 := by
    have := card_leafNeighbors_le (circ (s, C)) (Equiv.swap (fun _ => false) s.get v)
    rwa [hd, Equiv.swap_apply_self] at this
  -- The empty solution of an instance of LEAF in which `0ⁿ` is no leaf goes to the designated node.
  refine syntacticClass_mono
    (A := fun x => (bitDecode (α := LeafInstance) x).elim [] fun I =>
      bitEncode ((I.1, circ I) : LeafInstance))
    (B := fun p => if p.2 = [] then (bitDecode (α := LeafInstance) p.1).elim [] Prod.fst else
      exchange ((bitDecode (α := LeafInstance) p.1).elim [] Prod.fst) p.2)
    (polyDecodeElim ?_ []) (PolyRaw.isPolyTime (by fun_prop)) (fun x => ?_) fun x y hy => ?_
  · exact .comp (.pair (by fun_prop) hc) polyEncodeInstance
  · cases hx : bitDecode (α := LeafInstance) x with
    | none => exact ⟨[], rfl⟩
    | some I =>
      obtain ⟨s, C⟩ := I
      simp only [Option.elim_some, leaf_iff (bitDecode_bitEncode _)]
      split_ifs with h₁
      · rw [hd, Equiv.swap_apply_left] at h₁
        obtain ⟨y, hy⟩ := exists_leafMod 2 x
        obtain ⟨v, -, hv⟩ := (leafMod_two_iff hx (List.ofFn_get s) y).mp hy
        have hne : v ≠ s.get := by
          rintro rfl
          simp [h₁] at hv
        refine ⟨_, Or.inl ⟨Equiv.swap (fun _ => false) s.get v, rfl, fun e => hne ?_, ?_⟩⟩
        · exact (Equiv.swap_apply_eq_iff.mp e).trans (Equiv.swap_apply_left _ _)
        · have := mt hv.mpr hne
          have := hle C v
          rw [hd, Equiv.swap_apply_self]
          omega
      · exact ⟨[], rfl⟩
  · cases hx : bitDecode (α := LeafInstance) x with
    | none =>
      simp only [hx, Option.elim_none] at hy ⊢
      obtain rfl : y = [] := of_decide_eq_true hy
      simp [leafMod, hx]
    | some I =>
      obtain ⟨s, C⟩ := I
      simp only [hx, Option.elim_some, leaf_iff (bitDecode_bitEncode _)] at hy ⊢
      rw [leafMod_two_iff hx (List.ofFn_get s)]
      split_ifs at hy with h₁
      · rcases hy with ⟨v, rfl, hv, hv'⟩ | ⟨u, v, -, hu, hv⟩
        · have hs : s.length ≠ 0 := fun h => hv (funext fun i => absurd i.2 (by omega))
          rw [ite_eq_right (by simpa using hs), exchange_ofFn]
          refine ⟨_, rfl, iff_of_false (fun e => hv ?_) (by rw [← hd, hv']; decide)⟩
          exact (Equiv.swap_apply_eq_iff.mp e).trans (Equiv.swap_apply_right _ _)
        · refine absurd ?_ hv
          rw [mem_leafNeighbors_leafNodes (hC (s, C))] at hu ⊢
          exact ⟨hu.1.symm, hu.2.2, hu.2.1⟩
      · subst hy
        rw [hd, Equiv.swap_apply_left] at h₁
        have := hle C s.get
        exact ⟨s.get, by simp, iff_of_true rfl (by omega)⟩

/-! ### PPA_2 is PPA -/

/-- **PPA_2 = PPA.** The class $\mathsf{PPA}_2$ of the total search problems that reduce to
BIPARTITE$_2$ equals the class PPA of the total search problems that reduce to LEAF. Here a total
search problem is a search relation in TFNP (polynomially balanced, decidable in polynomial time,
and total: every input has a solution), and it reduces to a search relation $S$ when it has a search
reduction to $S$: a pair of maps $A$ and $B$ computable in polynomial time such that, for every
input $x$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of $x$ for every
solution $y'$ of $A(x)$.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729v2: Proposition 1, §3.1, p. 6, for its definitions of PPA-2, by reductions to its
Bipartite-mod-2 (Definitions 1 and 2), a variant of BIPARTITE$_2$, and of PPA, by reductions to LEAF
(§2, p. 5). The source does not prove the statement for $\mathsf{PPA}_2$ defined by BIPARTITE$_2$ as
here. -/
public theorem PPAMod_two_eq_PPA : PPAMod 2 = PPA :=
  (syntacticClass_leafMod 2 le_rfl).symm.trans
    (syntacticClass_leafMod_subset.antisymm syntacticClass_leaf_subset)

end Cslib.Complexity.ModularTotalSearch
