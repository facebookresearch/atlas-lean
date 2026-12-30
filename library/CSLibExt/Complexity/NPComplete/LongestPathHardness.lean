/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestPathDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to LONGEST PATH

* `MetaMathlibExt.Complexity.NPComplete.LongestPath.satDec_polyManyOneRed_longestPath`: SAT has a
  polynomial-time many-one reduction to LONGEST PATH.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestPath

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance
  HamiltonianPathUndirectedFeasible hamiltonianPathUndirectedDec)

-- The reduction starts from HAMILTONIAN PATH (UNDIRECTED). A well-formed instance `(n, E)` with
-- `n ≤ 2 |E| + 1` becomes the graph on `n + 2` vertices with the edges `E`, and the edges joining
-- the new vertices `n` and `n + 1` to every old vertex, asking for a path with at least `n + 1`
-- edges from `n` to `n + 1`. Such a path visits all `n + 2` vertices, so the new vertices occur
-- only at its ends, and its inner part is a Hamiltonian path of `(n, E)`. Every other input goes
-- to a fixed no-instance; a Hamiltonian path needs `n ≤ 2 |E| + 1`, since then every vertex is
-- an endpoint of an edge, which keeps the image polynomial in size.

/-! ### The image of an instance -/

-- The number of entries of `E` equal to `e`.
private def hits (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  (E.flatMap fun f => if decide (f.1 = e.1) && decide (f.2 = e.2) then [true] else []).length

-- The conditions that `HamiltonianPathUndirected.WellFormed` puts on one entry `e` of `E`: its
-- endpoints are vertices, it occurs once, and its reverse does not occur (so it is not a loop).
private def edgeOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && decide (hits E e = 1) && decide (hits E (e.2, e.1) = 0)

-- `HamiltonianPathUndirected.WellFormed` as a Boolean test.
private def wellFormedB (i : HamiltonianPathUndirectedInstance) : Bool :=
  decide (0 < i.1) &&
    decide ((i.2.flatMap fun e => if edgeOk i.1 i.2 e then [] else [true]).length = 0)

-- The size condition `n ≤ 2 |E| + 1`.
private def small (i : HamiltonianPathUndirectedInstance) : Bool :=
  decide (i.1 < (i.2 ++ i.2).length + 2)

-- The number of old vertices that receive the new edges: `n` whenever the image uses it.
private def cap (i : HamiltonianPathUndirectedInstance) : ℕ :=
  if small i then i.1 else 0

-- The two new edges at the old vertex `v`.
private def spokes (n v : ℕ) : List (ℕ × ℕ) := [(n, v), (v, n + 1)]

-- The image of an instance.
private def image (i : HamiltonianPathUndirectedInstance) : LongestPathInstance :=
  if wellFormedB i && small i then
    (i.1 + 2, i.2 ++ (List.range (cap i)).flatMap (spokes i.1), i.1 + 1, i.1, i.1 + 1)
  else (0, [], 0, 0, 0)

-- The reduction on bit strings.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HamiltonianPathUndirectedInstance) x).elim (0, [], 0, 0, 0) image)

/-! ### The reduction runs in polynomial time -/

private theorem polyHits :
    PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => hits c.1.2 c.2) := by
  have hE : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => c.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have a₁ : PolyRaw (fun d : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (d.2.1 = d.1.2.1)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst)) PolyRaw.natEq).congr
      fun _ => rfl
  have a₂ : PolyRaw (fun d : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (d.2.2 = d.1.2.2)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
      (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)) PolyRaw.natEq).congr
      fun _ => rfl
  have hf : PolyRaw (fun d : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      if decide (d.2.1 = d.1.2.1) && decide (d.2.2 = d.1.2.2) then [true] else []) :=
    PolyRaw.ite (PolyRaw.boolOp (· && ·) a₁ a₂) (PolyRaw.singleton (PolyRaw.const true))
      PolyRaw.nil
  exact PolyRaw.comp (PolyRaw.listFlatMap
    (h := fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => c.1.2)
    (f := fun (c : HamiltonianPathUndirectedInstance × (ℕ × ℕ)) (f : ℕ × ℕ) =>
      if decide (f.1 = c.2.1) && decide (f.2 = c.2.2) then [true] else []) hE hf)
    PolyRaw.length

private theorem polyEdgeOk :
    PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => edgeOk c.1.1 c.1.2 c.2) := by
  have hn : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => c.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have he₁ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => c.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he₂ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => c.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have l₁ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      decide (c.2.1 < c.1.1)) :=
    (PolyRaw.comp (PolyRaw.pair he₁ hn) PolyRaw.natLt).congr fun _ => rfl
  have l₂ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      decide (c.2.2 < c.1.1)) :=
    (PolyRaw.comp (PolyRaw.pair he₂ hn) PolyRaw.natLt).congr fun _ => rfl
  have l₄ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      decide (hits c.1.2 c.2 = 1)) :=
    (PolyRaw.comp (PolyRaw.pair polyHits (PolyRaw.const 1)) PolyRaw.natEq).congr fun _ => rfl
  have hswap : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      (c.1, (c.2.2, c.2.1))) :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.pair he₂ he₁)
  have l₅ : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      decide (hits c.1.2 (c.2.2, c.2.1) = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hswap polyHits) (PolyRaw.const 0))
      PolyRaw.natEq).congr fun _ => rfl
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) l₁ l₂) l₄) l₅

private theorem polyWellFormedB : PolyRaw wellFormedB := by
  have h₀ : PolyRaw (fun i : HamiltonianPathUndirectedInstance => decide (0 < i.1)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.fst) PolyRaw.natLt).congr fun _ => rfl
  have hf : PolyRaw (fun c : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      if edgeOk c.1.1 c.1.2 c.2 then [] else [true]) :=
    PolyRaw.ite polyEdgeOk PolyRaw.nil (PolyRaw.singleton (PolyRaw.const true))
  have hl : PolyRaw (fun i : HamiltonianPathUndirectedInstance =>
      (i.2.flatMap fun e => if edgeOk i.1 i.2 e then [] else [true]).length) :=
    PolyRaw.comp (PolyRaw.listFlatMap (h := fun i : HamiltonianPathUndirectedInstance => i.2)
      (f := fun (i : HamiltonianPathUndirectedInstance) (e : ℕ × ℕ) =>
        if edgeOk i.1 i.2 e then [] else [true]) PolyRaw.snd hf) PolyRaw.length
  exact PolyRaw.boolOp (· && ·) h₀
    ((PolyRaw.comp (PolyRaw.pair hl (PolyRaw.const 0)) PolyRaw.natEq).congr fun _ => rfl)

private theorem polySmall : PolyRaw small :=
  (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp
    (PolyRaw.append PolyRaw.snd PolyRaw.snd) PolyRaw.length) PolyRaw.succ) PolyRaw.succ))
    PolyRaw.natLt).congr fun _ => rfl

private theorem polyImage : PolyRaw image := by
  have hcap : PolyRaw cap := PolyRaw.ite polySmall PolyRaw.fst (PolyRaw.const 0)
  have hcap_le : ∀ i : HamiltonianPathUndirectedInstance,
      cap i ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval (bitEncode i).length := by
    intro i
    have h₁ := PolyRaw.length_le_encode_list i.2
    have h₂ : (bitEncode i.2).length ≤ (bitEncode i).length := by
      rw [PolyRaw.encode_prod i, List.length_append]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold cap
    split
    · rename_i h
      simp only [small, decide_eq_true_eq, List.length_append] at h
      omega
    · omega
  have hspokes : PolyRaw (fun c : HamiltonianPathUndirectedInstance × ℕ => spokes c.1.1 c.2) :=
    (PolyRaw.cons (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
      (PolyRaw.singleton (PolyRaw.pair PolyRaw.snd
        (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.succ)))).congr fun _ => rfl
  have hedges : PolyRaw (fun i : HamiltonianPathUndirectedInstance =>
      i.2 ++ (List.range (cap i)).flatMap (spokes i.1)) :=
    PolyRaw.append PolyRaw.snd (PolyRaw.listFlatMap
      (h := fun i : HamiltonianPathUndirectedInstance => List.range (cap i))
      (f := fun (i : HamiltonianPathUndirectedInstance) (v : ℕ) => spokes i.1 v)
      (PolyRaw.range hcap _ hcap_le) hspokes)
  have hn₁ : PolyRaw (fun i : HamiltonianPathUndirectedInstance => i.1 + 1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.succ
  have hn₂ : PolyRaw (fun i : HamiltonianPathUndirectedInstance => i.1 + 2) :=
    (PolyRaw.comp hn₁ PolyRaw.succ).congr fun _ => rfl
  exact PolyRaw.ite (PolyRaw.boolOp (· && ·) polyWellFormedB polySmall)
    (PolyRaw.pair hn₂ (PolyRaw.pair hedges (PolyRaw.pair hn₁ (PolyRaw.pair PolyRaw.fst hn₁))))
    (PolyRaw.const _)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical HamiltonianPathUndirectedInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable HamiltonianPathUndirectedInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact IsPolyTime.comp (PolyRaw.decodeElim hc hd polyImage (0, [], 0, 0, 0))
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### The image decides the same question -/

private theorem hits_eq (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : hits E e = E.count e := by
  induction E with
  | nil => rfl
  | cons f E ih =>
    simp only [hits] at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
    by_cases h : f = e
    · subst h
      simp [Nat.add_comm]
    · have h' : ¬ (f.1 = e.1 ∧ f.2 = e.2) := fun h' => h (Prod.ext h'.1 h'.2)
      simp [h, h']

private theorem wellFormedB_iff (i : HamiltonianPathUndirectedInstance) :
    wellFormedB i = true ↔ HamiltonianPathUndirected.WellFormed i := by
  obtain ⟨n, E⟩ := i
  simp only [wellFormedB, edgeOk, hits_eq, HamiltonianPathUndirected.WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.count_eq_zero,
    List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨hn, h⟩
    have hok : ∀ e ∈ E, ((e.1 < n ∧ e.2 < n) ∧ E.count e = 1) ∧ (e.2, e.1) ∉ E := by
      intro e he
      have := h e he
      split at this
      · assumption
      · exact absurd this (List.cons_ne_nil _ _)
    refine ⟨hn, fun e he => (hok e he).1.2, fun e he => ?_⟩
    obtain ⟨⟨⟨h₁, h₂⟩, -⟩, h₄⟩ := hok e he
    -- a loop is its own reverse
    refine ⟨h₁, h₂, fun heq => h₄ ?_, h₄⟩
    rwa [show (e.2, e.1) = e from Prod.ext heq.symm heq]
  · rintro ⟨hn, hc, h⟩
    refine ⟨hn, fun e he => ?_⟩
    obtain ⟨h₁, h₂, -, h₄⟩ := h e he
    split
    · rfl
    · rename_i hno
      exact absurd ⟨⟨⟨h₁, h₂⟩, hc e he⟩, h₄⟩ hno

-- A Hamiltonian path on at least two vertices makes every vertex an endpoint of an edge.
private theorem lt_of_feasible {i : HamiltonianPathUndirectedInstance}
    (h : HamiltonianPathUndirectedFeasible i) : i.1 < (i.2 ++ i.2).length + 2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨p, -, hlen, hall, hadj⟩ := h
  dsimp only at hlen hall hadj ⊢
  rw [List.length_append]
  by_cases hn : n ≤ 1
  · omega
  have hcov : Finset.range n ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.1 (hall ⟨v, hv⟩)
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hk₁ : k + 1 < p.length
    · have ha := hadj k hk₁
      simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj, hpk] at ha
      rcases ha.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have ha := hadj j hk
      simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj, hpk] at ha
      rcases ha.2 with h | h
      · exact ⟨_, h, Or.inr rfl⟩
      · exact ⟨_, h, Or.inl rfl⟩
  have h₁ := Finset.card_le_card hcov
  have h₂ := List.toFinset_card_le (E.flatMap fun e => [e.1, e.2])
  have h₃ : ∀ F : List (ℕ × ℕ), (F.flatMap fun e => [e.1, e.2]).length = 2 * F.length := by
    intro F
    induction F with
    | nil => rfl
    | cons e F ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [Finset.card_range] at h₁
  have := h₃ E
  omega

private theorem mem_spokes {n m : ℕ} {e : ℕ × ℕ} :
    e ∈ (List.range m).flatMap (spokes n) ↔ ∃ v < m, e = (n, v) ∨ e = (v, n + 1) := by
  simp [spokes, List.mem_flatMap]

private theorem wellFormed_hub {n : ℕ} {E : List (ℕ × ℕ)}
    (h : HamiltonianPathUndirected.WellFormed (n, E)) :
    WellFormed (n + 2, E ++ (List.range n).flatMap (spokes n), n + 1, n, n + 1) := by
  obtain ⟨-, hnd, hE⟩ := h
  unfold WellFormed
  dsimp only
  refine ⟨?_, fun e he => ?_, by omega, by omega⟩
  · rw [List.nodup_append, List.nodup_flatMap]
    refine ⟨hnd, ⟨fun v hv => ?_, List.nodup_range.imp_of_mem fun ha hb hab => ?_⟩, ?_⟩
    · simp only [List.mem_range] at hv
      simp [spokes]
      omega
    · simp only [List.mem_range] at ha hb
      intro e h₁ h₂
      simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> simp only [Prod.mk.injEq] at h₂ <;>
        omega
    · intro a ha b hb hab
      subst hab
      obtain ⟨v, -, rfl | rfl⟩ := mem_spokes.1 hb <;> have := hE _ ha <;> simp at this
  · simp only [List.mem_append, mem_spokes] at he ⊢
    rcases he with he | ⟨v, hv, rfl | rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hE e he
      refine ⟨by omega, by omega, h₃, ?_⟩
      rintro (h | ⟨w, hw, h | h⟩)
      · exact h₄ h
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h | ⟨w, hw, h | h⟩)
      · have := hE _ h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h | ⟨w, hw, h | h⟩)
      · have := hE _ h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        omega

-- Adjacency in the image graph, in terms of vertex numbers.
private theorem adj_hub {n : ℕ} {E : List (ℕ × ℕ)} {K s t : ℕ} (u v : Fin (n + 2)) :
    (Graph (n + 2, E ++ (List.range n).flatMap (spokes n), K, s, t)).Adj u v ↔
      (u : ℕ) ≠ v ∧ ((((u : ℕ), (v : ℕ)) ∈ E ∨ ∃ w < n, ((u : ℕ), (v : ℕ)) = (n, w) ∨
        ((u : ℕ), (v : ℕ)) = (w, n + 1)) ∨ (((v : ℕ), (u : ℕ)) ∈ E ∨ ∃ w < n,
        ((v : ℕ), (u : ℕ)) = (n, w) ∨ ((v : ℕ), (u : ℕ)) = (w, n + 1))) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj,
    List.mem_append, mem_spokes]

private theorem feasible_hub {n : ℕ} {E : List (ℕ × ℕ)} (hn : 0 < n)
    (h : HamiltonianPathUndirectedFeasible (n, E)) :
    LongestPathFeasible (n + 2, E ++ (List.range n).flatMap (spokes n), n + 1, n, n + 1) := by
  obtain ⟨p, hnd, hlen, -, hadj⟩ := h
  dsimp only at hlen hadj
  -- the vertex numbers along the new path: `n`, then the Hamiltonian path, then `n + 1`
  obtain ⟨w, w₀, w₁, w₂, hw⟩ : ∃ w : ℕ → ℕ, w 0 = n ∧
      (∀ k (hk : k < n), w (k + 1) = (p[k]'(by omega) : ℕ)) ∧ w (n + 1) = n + 1 ∧
      ∀ k, w k < n + 2 := by
    refine ⟨fun k => if k = 0 then n else if k ≤ n then (p.map Fin.val).getD (k - 1) 0
      else n + 1, rfl, fun k hk => ?_, by simp, fun k => ?_⟩
    · simp only [Nat.add_one_ne_zero, show k + 1 ≤ n by omega, Nat.add_sub_cancel,
        ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    · dsimp only
      split
      · omega
      · split
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
          have := (p[k - 1]'(by omega)).isLt
          omega
        · omega
  refine ⟨List.ofFn fun k : Fin (n + 2) => (⟨w k, hw k⟩ : Fin (n + 2)), ?_, by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    -- the value at position `k` tells `k` apart: `n` at `0`, `n + 1` at `n + 1`, below `n` else
    have key : ∀ k : Fin (n + 2), (k : ℕ) = 0 ∧ w k = n ∨ (k : ℕ) = n + 1 ∧ w k = n + 1 ∨
        ∃ j, ∃ (hj : j < n), (k : ℕ) = j + 1 ∧ w k = (p[j]'(by omega) : ℕ) := by
      intro k
      rcases Nat.lt_or_ge (k : ℕ) 1 with h | h
      · exact Or.inl ⟨by omega, by rw [show (k : ℕ) = 0 by omega]; exact w₀⟩
      · rcases Nat.lt_or_ge (k : ℕ) (n + 1) with h' | h'
        · obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨k - 1, by omega⟩
          exact Or.inr (Or.inr ⟨j, by omega, hj, by rw [hj, w₁ j (by omega)]⟩)
        · have := k.isLt
          exact Or.inr (Or.inl ⟨by omega, by rw [show (k : ℕ) = n + 1 by omega]; exact w₂⟩)
    have hpv : ∀ j (hj : j < n), (p[j]'(by omega) : ℕ) < n := fun j hj => (p[j]'(by omega)).isLt
    rcases key a with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ | ⟨j, hj, ha₁, ha₂⟩ <;>
      rcases key b with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩ | ⟨j', hj', hb₁, hb₂⟩
    all_goals
      first
      | omega
      | (have := hpv j hj; omega)
      | (have := hpv j' hj'; omega)
      | (have h₁ : (p[j]'(by omega) : ℕ) = p[j']'(by omega) := by rw [← ha₂, ← hb₂, hab]
         rw [Fin.val_inj, hnd.getElem_inj_iff] at h₁
         omega)
  · simp [List.head?_eq_getElem?, w₀]
  · rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn,
      show n + 2 - 1 = n + 1 by omega]
    simp [w₂]
  · intro j hj
    simp only [List.length_ofFn] at hj
    rw [List.getElem_ofFn, List.getElem_ofFn, adj_hub]
    dsimp only
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · rw [w₀, w₁ 0 hn]
      have := (p[0]'(by omega)).isLt
      exact ⟨by omega, Or.inl (Or.inr ⟨_, this, Or.inl rfl⟩)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [w₁ k (by omega)]
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · rw [w₁ (k + 1) h]
        have ha := hadj k (by omega)
        simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj, ne_eq, ← Fin.val_inj] at ha
        exact ⟨ha.1, ha.2.imp Or.inl Or.inl⟩
      · rw [show k + 1 + 1 = n + 1 by omega, w₂]
        have := (p[k]'(by omega)).isLt
        exact ⟨by omega, Or.inl (Or.inr ⟨_, this, Or.inr rfl⟩)⟩

private theorem feasible_of_hub {n : ℕ} {E : List (ℕ × ℕ)}
    (h : LongestPathFeasible (n + 2, E ++ (List.range n).flatMap (spokes n), n + 1, n, n + 1)) :
    HamiltonianPathUndirectedFeasible (n, E) := by
  obtain ⟨q, hnd, hlen, hhead, hlast, hadj⟩ := h
  dsimp only at hlen hhead hlast hadj
  have hq : q.length = n + 2 :=
    le_antisymm (by simpa using hnd.length_le_card) (by omega)
  have h₀ : (q[0]'(by omega) : ℕ) = n := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    simpa using hhead
  have h₁ : (q[n + 1]'(by omega) : ℕ) = n + 1 := by
    rw [List.getLast?_eq_getElem?, hq, List.getElem?_eq_getElem (by omega)] at hlast
    simpa using hlast
  -- the inner vertices of the path are old vertices
  have hmid : ∀ k (hk : k < n), (q[k + 1]'(by omega) : ℕ) < n := by
    intro k hk
    have a₁ : (q[k + 1]'(by omega) : ℕ) ≠ q[0]'(by omega) := fun h => by
      rw [Fin.val_inj, hnd.getElem_inj_iff] at h
      omega
    have a₂ : (q[k + 1]'(by omega) : ℕ) ≠ q[n + 1]'(by omega) := fun h => by
      rw [Fin.val_inj, hnd.getElem_inj_iff] at h
      omega
    have a₃ := (q[k + 1]'(by omega)).isLt
    omega
  refine ⟨List.ofFn fun k : Fin n => (⟨q[(k : ℕ) + 1]'(by omega), hmid k k.isLt⟩ : Fin n), ?_,
    by simp, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro a b hab
    simp only [Fin.mk.injEq, Fin.val_inj, hnd.getElem_inj_iff] at hab
    exact Fin.ext (by omega)
  · intro v
    rw [List.mem_ofFn]
    have hall : (⟨v, by omega⟩ : Fin (n + 2)) ∈ q := by
      have hu : q.toFinset = Finset.univ := Finset.eq_univ_of_card _
        (by rw [List.toFinset_card_of_nodup hnd, hq, Fintype.card_fin])
      rw [← List.mem_toFinset, hu]
      exact Finset.mem_univ _
    obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.1 hall
    have hv := v.isLt
    have hk₀ : k ≠ 0 := by
      rintro rfl
      rw [hqk] at h₀
      simp at h₀
      omega
    have hk₁ : k ≠ n + 1 := by
      rintro rfl
      rw [hqk] at h₁
      simp at h₁
      omega
    refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
    simp only [show k - 1 + 1 = k by omega, hqk]
  · intro j hj
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    have ha := hadj (j + 1) (by omega)
    rw [adj_hub] at ha
    have b₁ := hmid j (by omega)
    have b₂ := hmid (j + 1) hj
    simp only [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
    refine ⟨ha.1, ?_⟩
    rcases ha.2 with (h | ⟨w, hw, h | h⟩) | (h | ⟨w, hw, h | h⟩)
    · exact Or.inl h
    · simp only [Prod.mk.injEq] at h
      omega
    · simp only [Prod.mk.injEq] at h
      omega
    · exact Or.inr h
    · simp only [Prod.mk.injEq] at h
      omega
    · simp only [Prod.mk.injEq] at h
      omega

private theorem reduce_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = longestPathDec (reduce x) := by
  rw [Bool.eq_iff_iff]
  unfold reduce
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none =>
    simp [hamiltonianPathUndirectedDec, hx, longestPathDec, bitDecode_bitEncode, WellFormed]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [hamiltonianPathUndirectedDec, hx, Option.elim, longestPathDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    unfold image
    by_cases hg : (wellFormedB (n, E) && small (n, E)) = true
    · simp only [hg, ↓reduceIte]
      rw [Bool.and_eq_true] at hg
      obtain ⟨hwf, hs⟩ := hg
      rw [wellFormedB_iff] at hwf
      have hcap : cap (n, E) = n := by simp [cap, hs]
      rw [hcap]
      exact ⟨fun h => ⟨wellFormed_hub hwf, feasible_hub hwf.1 h.2⟩,
        fun h => ⟨hwf, feasible_of_hub h.2⟩⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨hwf, hfe⟩
        exfalso
        apply hg
        rw [Bool.and_eq_true, wellFormedB_iff]
        exact ⟨hwf, by simpa [small] using lt_of_feasible hfe⟩
      · rintro ⟨⟨-, -, h, -⟩, -⟩
        exact absurd h (Nat.lt_irrefl 0)

/-- **SAT reduces to LONGEST PATH.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LONGEST PATH. -/
public theorem satDec_polyManyOneRed_longestPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestPathDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.LongestPath
