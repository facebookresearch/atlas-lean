/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT;
V. S. Gordon, Y. L. Orlovich, C. N. Potts and V. A. Strusevich, *Hamiltonian properties of
locally connected graphs with bounded vertex degree*, Discrete Applied Mathematics 159 (2011),
1759-1774, doi:10.1016/j.dam.2010.10.005 (NP-complete already for maximum degree 7)
(not read; unverified).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs

This module proves
`HamiltonianCircuitLocallyConnected.satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected`.

The reduction goes through undirected HAMILTONIAN PATH. To a graph `G` on `0, …, n - 1` add
two vertices `a = n` and `b = n + 1` adjacent to each other and to every vertex of `G`, and a
vertex `c = n + 2` adjacent to `a` and `b` only. Since `a` and `b` are universal, every
neighbourhood contains one of them together with all its other members as neighbours of it, so
the new graph is locally connected whatever `G` is. The vertex `c` has degree two, so a
Hamiltonian circuit runs `a, c, b` and then back from `b` to `a` through all of `G`: it exists
exactly when `G` has a Hamiltonian path.

The transducer copies the edge list and appends the new edges. It first checks that the input
decodes, that `0 < n`, that every edge lies in `0, …, n - 1`, and that `n` is at most the
number of edges plus one (a Hamiltonian path on `n` vertices uses `n - 1` distinct edges); other
inputs, all no-instances, go to the empty string. The last check bounds the loops that write the
`2 n` spokes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

section Helpers

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (encodeNat decodeNat)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (hamiltonianPathUndirectedDec HamiltonianPathUndirectedFeasible)

private abbrev Word := List Bool

private abbrev Edges := List (ℕ × ℕ)

/-! ### The added edges -/

/-- The edges `(i, n + k)` for `i < n`. -/
private def spokes (n k : ℕ) : Edges := (List.range n).map fun i => (i, n + k)

/-- Everything the reduction adds to an instance with `n` vertices. -/
private def gadget (n : ℕ) : Edges :=
  spokes n 0 ++ (spokes n 1 ++ [(n, n + 1), (n, n + 2), (n + 1, n + 2)])

private def Gad (n u v : ℕ) : Prop :=
  (u < n ∧ v = n) ∨ (u < n ∧ v = n + 1) ∨ (u = n ∧ v = n + 1) ∨ (u = n ∧ v = n + 2) ∨
    (u = n + 1 ∧ v = n + 2)

private theorem mem_spokes {n k : ℕ} {e : ℕ × ℕ} : e ∈ spokes n k ↔ e.1 < n ∧ e.2 = n + k := by
  obtain ⟨u, v⟩ := e
  simp only [spokes, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl, rfl⟩

private theorem mem_gadget {n u v : ℕ} : (u, v) ∈ gadget n ↔ Gad n u v := by
  simp only [gadget, Gad, List.mem_append, mem_spokes, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  omega

private theorem gadget_nodup (n : ℕ) : (gadget n).Nodup := by
  have hs (k : ℕ) : (spokes n k).Nodup :=
    List.Nodup.map (fun i j h => (Prod.ext_iff.mp h).1) List.nodup_range
  rw [gadget, List.nodup_append, List.nodup_append]
  refine ⟨hs 0, ⟨hs 1, by simp, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 he
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    have := mem_spokes.mp h1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    dsimp only at this
    omega
  · rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 he
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    have := mem_spokes.mp h1
    dsimp only at this
    rcases List.mem_append.mp h2 with h2 | h2
    · have := mem_spokes.mp h2
      dsimp only at this
      omega
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
      omega

/-! ### Adjacency in the new graph -/

private theorem hadj {n : ℕ} {E : Edges} {x y : Fin (n + 3)} :
    (Graph (n + 3, E ++ gadget n)).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ E ++ gadget n ∨ (y.val, x.val) ∈ E ++ gadget n) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem gadj {n : ℕ} {E : Edges} {x y : Fin n} :
    (HamiltonianPathUndirected.Graph (n, E)).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ E ∨ (y.val, x.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The vertices `n` and `n + 1` are adjacent to every other vertex. -/
private theorem hub_adj {n : ℕ} {E : Edges} {k : ℕ} (hk : k < 2) (x : Fin (n + 3))
    (hx : x.val ≠ n + k) : (Graph (n + 3, E ++ gadget n)).Adj ⟨n + k, by omega⟩ x := by
  refine hadj.mpr ⟨fun h => hx (by subst h; rfl), ?_⟩
  have := x.isLt
  rcases (show Gad n (n + k) x ∨ Gad n x (n + k) by unfold Gad; omega) with h | h
  · exact .inl (List.mem_append_right _ (mem_gadget.mpr h))
  · exact .inr (List.mem_append_right _ (mem_gadget.mpr h))

/-- The vertex `n + 2` is adjacent to `n` and `n + 1` only. -/
private theorem c_adj {n : ℕ} {E : Edges} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {x : Fin (n + 3)}
    (h : (Graph (n + 3, E ++ gadget n)).Adj ⟨n + 2, by omega⟩ x) :
    x.val = n ∨ x.val = n + 1 := by
  obtain ⟨-, h⟩ := hadj.mp h
  simp only [List.mem_append, mem_gadget] at h
  rcases h with (h | h) | (h | h)
  · have := hE _ h
    dsimp only at this
    omega
  · unfold Gad at h
    omega
  · have := hE _ h
    dsimp only at this
    omega
  · unfold Gad at h
    omega

/-- Between old vertices, the new graph has the old edges only. -/
private theorem inner_adj {n : ℕ} {E : Edges} {x y : Fin (n + 3)} (hx : x.val < n)
    (hy : y.val < n) (h : (Graph (n + 3, E ++ gadget n)).Adj x y) :
    (HamiltonianPathUndirected.Graph (n, E)).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  obtain ⟨hne, h⟩ := hadj.mp h
  refine gadj.mpr ⟨fun he => hne (Fin.ext (Fin.mk.inj he)), ?_⟩
  rcases h with h | h <;> rcases List.mem_append.mp h with h | h
  · exact .inl h
  · have := mem_gadget.mp h
    unfold Gad at this
    omega
  · exact .inr h
  · have := mem_gadget.mp h
    unfold Gad at this
    omega

/-! ### Local connectivity -/

private theorem induce_connected {V : Type*} {K : SimpleGraph V} {v h : V} (hv : v ≠ h)
    (hh : ∀ x, x ≠ h → K.Adj h x) : (K.induce (K.neighborSet v)).Connected := by
  have hm : h ∈ K.neighborSet v := (hh v hv).symm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨h, hm⟩, fun w => ?_⟩
  by_cases hw : (w : V) = h
  · obtain ⟨w, hw'⟩ := w
    dsimp only at hw
    subst hw
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (hh w hw))

private theorem locally_connected (n : ℕ) (E : Edges) (v : Fin (n + 3)) :
    ((Graph (n + 3, E ++ gadget n)).induce
      ((Graph (n + 3, E ++ gadget n)).neighborSet v)).Connected := by
  by_cases hv : v.val = n
  · refine induce_connected (h := ⟨n + 1, by omega⟩) (fun he => ?_)
      (fun x hx => hub_adj (by omega) x (fun h' => hx (Fin.ext h')))
    have := congrArg Fin.val he
    dsimp only at this
    omega
  · refine induce_connected (h := ⟨n + 0, by omega⟩) (fun he => ?_)
      (fun x hx => hub_adj (by omega) x (fun h' => hx (Fin.ext h')))
    have := congrArg Fin.val he
    dsimp only at this
    omega

/-! ### From a Hamiltonian path to a Hamiltonian circuit -/

private theorem cycle_of_path {n : ℕ} {E : Edges}
    (hp : HamiltonianPathUndirectedFeasible (n, E)) :
    (Graph (n + 3, E ++ gadget n)).IsHamiltonian := by
  obtain ⟨p, hd, hl, hm, ha⟩ := hp
  obtain ⟨q, hqdef⟩ : ∃ q : List (Fin (n + 3)), q = p.map (Fin.castAdd 3) := ⟨_, rfl⟩
  have hq (x) (h : x ∈ q) : x.val < n := by
    rw [hqdef] at h
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp h
    exact y.isLt
  have hql : q.length = n := by rw [hqdef, List.length_map, hl]
  have hqn : q.Nodup := hqdef ▸ hd.map (Fin.castAdd_injective _ _)
  have hqc : q.IsChain (Graph (n + 3, E ++ gadget n)).Adj := by
    rw [hqdef, List.isChain_map, List.isChain_iff_getElem]
    intro j hj
    obtain ⟨hne, he⟩ := gadj.mp (ha j hj)
    refine hadj.mpr ⟨fun h => hne (Fin.castAdd_injective _ _ h), ?_⟩
    rcases he with he | he
    · exact .inl (List.mem_append_left _ he)
    · exact .inr (List.mem_append_left _ he)
  have ha' (x : Fin (n + 3)) (hx : x.val ≠ n + 0) :
      (Graph (n + 3, E ++ gadget n)).Adj ⟨n + 0, by omega⟩ x := hub_adj (by omega) x hx
  have hb' (x : Fin (n + 3)) (hx : x.val ≠ n + 1) :
      (Graph (n + 3, E ++ gadget n)).Adj ⟨n + 1, by omega⟩ x := hub_adj (by omega) x hx
  refine SimpleGraph.IsHamiltonian.of_cyclic_list _
    (⟨n + 2, by omega⟩ :: ⟨n + 0, by omega⟩ :: (q ++ [⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩]))
    (by simp) (by simp) ?_ ?_ ?_ (by simp [hql])
  · rw [List.isChain_cons_cons, ← List.cons_append, List.isChain_append]
    refine ⟨(ha' _ (by simp)).symm, ?_, List.isChain_pair.mpr (hb' _ (by simp)), ?_⟩
    · rw [List.isChain_cons]
      exact ⟨fun y hy => ha' y (by have := hq y (List.mem_of_mem_head? hy); omega), hqc⟩
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      refine (hb' x ?_).symm
      rcases List.mem_cons.mp (List.mem_of_mem_getLast? hx) with rfl | hx'
      · simp
      · have := hq x hx'
        omega
  · rw [List.tail_cons, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨hqn, by simp, ?_⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => ?_, by simp, by simp⟩
      have := hq _ h
      simp at this
    · intro x hx y hy hxy
      subst hxy
      have := hq x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp at this
  · intro v
    rw [List.tail_cons]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    by_cases hv : v.val < n
    · exact .inr (.inl (hqdef ▸ List.mem_map.mpr ⟨⟨v.val, hv⟩, hm _, rfl⟩))
    · have := v.isLt
      rcases (show v.val = n + 0 ∨ v.val = n + 1 ∨ v.val = n + 2 by omega) with h | h | h
      · exact .inl (Fin.ext h)
      · exact .inr (.inr (.inl (Fin.ext h)))
      · exact .inr (.inr (.inr (Fin.ext h)))

/-! ### From a Hamiltonian circuit to a Hamiltonian path -/

private theorem path_of_cycle {n : ℕ} {E : Edges} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (h : (Graph (n + 3, E ++ gadget n)).IsHamiltonian) :
    HamiltonianPathUndirectedFeasible (n, E) := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp), Fintype.card_fin] at h
  obtain ⟨f⟩ := h
  have hinj : Function.Injective f.toHom := f.injective
  have hsurj : Function.Surjective f.toHom := Finite.injective_iff_surjective.mp hinj
  have hstep (i : Fin (n + 3)) :
      (Graph (n + 3, E ++ gadget n)).Adj (f.toHom i) (f.toHom (i + 1)) :=
    f.toHom.map_rel' (SimpleGraph.cycleGraph_adj'.mpr (.inr (by simp)))
  obtain ⟨k, hk⟩ := hsurj ⟨n + 2, by omega⟩
  let e : Fin (n + 3) → Fin (n + 3) := fun i => f.toHom (i + k)
  have he (i : Fin (n + 3)) : (Graph (n + 3, E ++ gadget n)).Adj (e i) (e (i + 1)) := by
    simpa only [e, add_right_comm] using hstep (i + k)
  have heinj : Function.Injective e := fun i j h => add_right_cancel (hinj h)
  have hesurj : Function.Surjective e := Finite.injective_iff_surjective.mp heinj
  have he0 : e 0 = ⟨n + 2, by omega⟩ := by
    simp only [e, zero_add]
    exact hk
  have h1 : (e 1).val = n ∨ (e 1).val = n + 1 := by
    have := he 0
    rw [zero_add, he0] at this
    exact c_adj hE this
  have hl : (e (Fin.last (n + 2))).val = n ∨ (e (Fin.last (n + 2))).val = n + 1 := by
    have := he (Fin.last (n + 2))
    rw [Fin.last_add_one, he0] at this
    exact c_adj hE this.symm
  have hne : (e 1).val ≠ (e (Fin.last (n + 2))).val := fun h => by
    have := congrArg Fin.val (heinj (Fin.ext h))
    simp at this
  have hmid (j : ℕ) (hj : j < n) : (e ⟨j + 2, by omega⟩).val < n := by
    have h0 : (e ⟨j + 2, by omega⟩).val ≠ (e 0).val := fun h => by
      have := congrArg Fin.val (heinj (Fin.ext h))
      simp at this
    have h1' : (e ⟨j + 2, by omega⟩).val ≠ (e 1).val := fun h => by
      have := congrArg Fin.val (heinj (Fin.ext h))
      simp at this
    have h2' : (e ⟨j + 2, by omega⟩).val ≠ (e (Fin.last (n + 2))).val := fun h => by
      have := congrArg Fin.val (heinj (Fin.ext h))
      simp at this
      omega
    rw [he0] at h0
    have := (e ⟨j + 2, by omega⟩).isLt
    dsimp only at h0
    omega
  refine ⟨List.ofFn fun j : Fin n => ⟨(e ⟨j.val + 2, by omega⟩).val, hmid j.val j.isLt⟩,
    ?_, by simp, ?_, ?_⟩
  · refine List.nodup_ofFn.mpr fun j j' hjj => ?_
    have := congrArg Fin.val (heinj (Fin.ext (Fin.mk.inj hjj)))
    dsimp only at this
    exact Fin.ext (by omega)
  · intro v
    have hvl := v.isLt
    obtain ⟨i, hi⟩ := hesurj (Fin.castAdd 3 v)
    have hv : (e i).val = v.val := by rw [hi]; rfl
    have hi0 : i.val ≠ 0 := fun h0 => by
      rw [show i = 0 from Fin.ext h0, he0] at hv
      dsimp only at hv
      omega
    have hi1 : i.val ≠ 1 := fun h0 => by
      rw [show i = 1 from Fin.ext (h0.trans (by simp))] at hv
      omega
    have hil : i.val ≠ n + 2 := fun h0 => by
      rw [show i = Fin.last (n + 2) from Fin.ext (h0.trans (Fin.val_last _).symm)] at hv
      omega
    have hi3 := i.isLt
    have key (m : ℕ) (hm : m < n + 3) (hmi : m = i.val) : (e ⟨m, hm⟩).val = v.val := by
      subst hmi
      exact hv
    exact List.mem_ofFn.mpr ⟨⟨i.val - 2, by omega⟩, Fin.ext (key _ _ (by dsimp only; omega))⟩
  · intro j hj
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    have hadj' := he ⟨j + 2, by omega⟩
    have hidx : (⟨j + 2, by omega⟩ : Fin (n + 3)) + 1 = ⟨j + 1 + 2, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt]; dsimp only; omega
    rw [hidx] at hadj'
    exact inner_adj (hmid j (by omega)) (hmid (j + 1) hj) hadj'

/-! ### A Hamiltonian path needs `n - 1` edges -/

private theorem count_bound {n : ℕ} {E : Edges} (hp : HamiltonianPathUndirectedFeasible (n, E)) :
    n < E.length + 2 := by
  obtain ⟨p, hd, hl, -, ha⟩ := hp
  let x (j : ℕ) : ℕ := (p.map Fin.val).getD j 0
  have hx (j : ℕ) (hj : j < n) : x j = (p[j]'(by omega)).val := by
    simp [x, hl, hj]
  let f (j : ℕ) : ℕ × ℕ := if (x j, x (j + 1)) ∈ E then (x j, x (j + 1)) else (x (j + 1), x j)
  have hmaps : ∀ j ∈ Finset.range (n - 1), f j ∈ E.toFinset := by
    intro j hj
    rw [Finset.mem_range] at hj
    have := (gadj.mp (ha j (by omega))).2
    rw [← hx j (by omega), ← hx (j + 1) (by omega)] at this
    simp only [f, List.mem_toFinset]
    split_ifs with h
    · exact h
    · exact this.resolve_left h
  have inj (a b : ℕ) (ha : a < n) (hb : b < n) (h : x a = x b) : a = b := by
    rw [hx a ha, hx b hb] at h
    exact (hd.getElem_inj_iff).mp (Fin.ext h)
  have hinj : Set.InjOn f (Finset.range (n - 1)) := by
    intro j hj k hk hjk
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    simp only [f] at hjk
    split_ifs at hjk <;> simp only [Prod.mk.injEq] at hjk
    all_goals
      have h1 := inj _ _ (by omega) (by omega) hjk.1
      have h2 := inj _ _ (by omega) (by omega) hjk.2
      omega
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at this
  have := List.toFinset_card_le E
  omega

/-! ### Well-formedness and the decision -/

private theorem wf_iff {n : ℕ} {E : Edges} (hn : 0 < n) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    HamiltonianPathUndirected.WellFormed (n, E) ↔
      HamiltonianCycleUndirected.WellFormed (n + 3, E ++ gadget n) := by
  constructor
  · rintro ⟨-, hd, hw⟩
    refine ⟨by omega, List.nodup_append.mpr ⟨hd, gadget_nodup n, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ he f hf rfl
      have := hE _ he
      have := mem_gadget.mp hf
      unfold Gad at this
      dsimp only at *
      omega
    · rintro ⟨u, v⟩ h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h1, h2, h3, h4⟩ := hw _ h
        dsimp only at h1 h2 h3 h4 ⊢
        refine ⟨by omega, by omega, h3, fun h' => ?_⟩
        rcases List.mem_append.mp h' with h' | h'
        · exact h4 h'
        · have := mem_gadget.mp h'
          unfold Gad at this
          omega
      · have hg := mem_gadget.mp h
        unfold Gad at hg
        dsimp only
        refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
        rcases List.mem_append.mp h' with h' | h'
        · have := hE _ h'
          dsimp only at this
          omega
        · have := mem_gadget.mp h'
          unfold Gad at this
          omega
  · rintro ⟨-, hd, hw⟩
    refine ⟨hn, (List.nodup_append.mp hd).1, fun e he => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := hw e (List.mem_append_left _ he)
    exact ⟨(hE e he).1, (hE e he).2, h3, fun h => h4 (List.mem_append_left _ h)⟩

private theorem main_iff {n : ℕ} {E : Edges} (hn : 0 < n) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (HamiltonianPathUndirected.WellFormed (n, E) ∧ HamiltonianPathUndirectedFeasible (n, E)) ↔
      (HamiltonianCircuitLocallyConnected.WellFormed (n + 3, E ++ gadget n) ∧
        HamiltonianCycleUndirectedFeasible (n + 3, E ++ gadget n)) := by
  rw [wf_iff hn hE]
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨⟨hw, locally_connected n E⟩, Nat.le_add_left 3 n, cycle_of_path hp⟩
  · rintro ⟨⟨hw, -⟩, -, hc⟩
    exact ⟨hw, path_of_cycle hE hc⟩

/-! ### The transducer -/

private def entry (u v : Word) : Word := delimit (delimit u ++ v)

private def num (x : Word) (k : ℕ) : Word := encodeNat (decodeNat (firstFrame x) + k)

private def spokeBits (k : ℕ) (x : Word) (i : ℕ) : Word :=
  if decide (i < decodeNat (firstFrame x)) then entry (encodeNat i) (num x k) else []

private def buildHC (x : Word) : Word :=
  delimit (num x 3) ++ (afterFrame x ++ ((List.range x.length).flatMap (spokeBits 0 x) ++
    ((List.range x.length).flatMap (spokeBits 1 x) ++
      (entry (num x 0) (num x 1) ++ (entry (num x 0) (num x 2) ++ entry (num x 1) (num x 2))))))

private def edgeOk (c b : Word) : Bool :=
  decide (decodeNat (firstFrame b) < decodeNat c) && decide (decodeNat (afterFrame b) < decodeNat c)

private def admits (x : Word) : Bool :=
  (bitDecode (α := ℕ × Edges) x).isSome && decide (decodeNat [] < decodeNat (firstFrame x)) &&
    frameLt (firstFrame x) (afterFrame x ++ [false, false]) &&
    allF edgeOk (firstFrame x) (afterFrame x)

private def reduceHC (x : Word) : Word := if admits x then buildHC x else []

private theorem firstFrame_delimit' (p : Word) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem poly_len : IsPolyTime fun s : Word => encodeNat (firstFrame s).length := by
  have h := (polyFirstFrame.comp
    MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simpa only [Function.comp_def, firstFrame_delimit'] using h

private theorem poly_num (k : ℕ) : IsPolyTime fun x => num x k := by
  have h := polyEncodeAdd polyFirstFrame (polyConst (encodeNat k))
  simpa only [num, Computability.decode_encodeNat] using h

private theorem polyEntry {u v : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => entry (u s) (v s) := (polyPack hu hv).comp polyDelimit

private theorem poly_spokes (k : ℕ) :
    IsPolyTime fun x : Word => (List.range x.length).flatMap (spokeBits k x) := by
  have hn : IsPolyTime fun x : Word => List.replicate x.length false := by
    simpa using polySize Polynomial.X
  have hf : IsPolyTime fun s => spokeBits k (afterFrame s) (firstFrame s).length := by
    have ht := polyNatLt poly_len (polyAfterFrame.comp polyFirstFrame)
    have he := polyEntry poly_len (polyAfterFrame.comp (poly_num k))
    have := polyIte ht he (polyConst [])
    simpa only [spokeBits, Computability.decode_encodeNat, Function.comp_def] using this
  exact polyFlatMapRange (n := List.length) (f := spokeBits k) hn hf

private theorem poly_admits : IsPolyTime admits := by
  have hid : IsPolyTime fun x : Word => x := polyDecode polyEncode
  have h1 := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ hid
  have h2 := polyNatLt (polyConst []) polyFirstFrame
  have h3 := polyFrameLt polyFirstFrame (polyAppend polyAfterFrame (polyConst [false, false]))
  have hP : IsPolyTime fun s => edgeOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)
  have h4 := polyAllF hP polyFirstFrame polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4

private theorem poly_build : IsPolyTime buildHC :=
  polyPack (poly_num 3) (polyAppend polyAfterFrame (polyAppend (poly_spokes 0)
    (polyAppend (poly_spokes 1) (polyAppend (polyEntry (poly_num 0) (poly_num 1))
      (polyAppend (polyEntry (poly_num 0) (poly_num 2)) (polyEntry (poly_num 1) (poly_num 2)))))))

private theorem poly_reduce : IsPolyTime reduceHC := polyIte poly_admits poly_build (polyConst [])

/-! ### What the transducer computes -/

private theorem decode_nat (l : Word) : bitDecode (α := ℕ) l = some (decodeNat l) := rfl

private theorem encode_append (l₁ l₂ : Edges) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change (((l₁ ++ l₂).map bitEncode).map delimit).flatten =
    ((l₁.map bitEncode).map delimit).flatten ++ ((l₂.map bitEncode).map delimit).flatten
  simp

private theorem encodeEdges (l : Edges) :
    bitEncode l = l.flatMap fun e => entry (encodeNat e.1) (encodeNat e.2) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem decode_append {u v : Word} {l₁ l₂ : Edges}
    (hu : bitDecode (α := Edges) u = some l₁) (hv : bitDecode (α := Edges) v = some l₂) :
    bitDecode (α := Edges) (u ++ v) = some (l₁ ++ l₂) := by
  change (undelimitBlocks u).bind (List.mapM bitDecode) = _ at hu
  change (undelimitBlocks v).bind (List.mapM bitDecode) = _ at hv
  obtain ⟨bs, hb, hbm⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨cs, hc, hcm⟩ := Option.bind_eq_some_iff.mp hv
  have eu := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have ev := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hc
  change (undelimitBlocks (u ++ v)).bind (List.mapM bitDecode) = _
  rw [eu, ev, ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit]
  simp [hbm, hcm]

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Word} {a : α} {b : β} (hp : bitDecode (α := α) p = some a)
    (hr : bitDecode (α := β) r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  rw [hp, hr]

private theorem decode_fields {x : Word} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := ℕ × Edges) x = some (n, E)) :
    decodeNat (firstFrame x) = n ∧ bitDecode (α := Edges) (afterFrame x) = some E := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hx
  exact ⟨Option.some.inj ((decode_nat _).symm.trans h1), h2⟩

private theorem length_bound {x : Word} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := ℕ × Edges) x = some (n, E)) : E.length + 1 ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  change (undelimitBlocks r).bind (List.mapM bitDecode) = _ at hr
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
  have h1 := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  have h2 := length_le_length_flatten_delimit bs
  rw [← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb] at h2
  simp only [List.length_append, length_delimit]
  omega

private theorem frameLt_eq {r j : Word} {E : Edges} (hr : bitDecode (α := Edges) r = some E) :
    frameLt j (r ++ [false, false]) = decide (decodeNat j < E.length + 2) := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = _ at hr
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
  have hlen := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  have e := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hr' : r ++ [false, false] = ((bs ++ [[], []]).map delimit).flatten := by
    rw [e]
    simp [delimit]
  rw [hr']
  unfold frameLt
  rw [undelimitBlocks_flatten_delimit]
  simp [hlen]

private theorem admits_iff {x : Word} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := ℕ × Edges) x = some (n, E)) :
    admits x = true ↔ (0 < n ∧ n < E.length + 2 ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n) := by
  obtain ⟨hn, hr⟩ := decode_fields hx
  have h4 : allF edgeOk (firstFrame x) (afterFrame x) =
      E.all fun e => decide (e.1 < n) && decide (e.2 < n) := by
    refine allF_decode hr fun b e he => ?_
    obtain ⟨u, v⟩ := e
    obtain ⟨h1, h2⟩ := decode_pair_fields he
    have e1 : decodeNat (firstFrame b) = u := Option.some.inj ((decode_nat _).symm.trans h1)
    have e2 : decodeNat (afterFrame b) = v := Option.some.inj ((decode_nat _).symm.trans h2)
    simp only [edgeOk, hn, e1, e2]
  have h0 : decodeNat [] = 0 := rfl
  simp [admits, hx, hn, frameLt_eq hr, h4, h0, and_assoc]

private theorem spokes_eq {x : Word} {n : ℕ} (k : ℕ) (hn : decodeNat (firstFrame x) = n)
    (hl : n ≤ x.length) :
    (List.range x.length).flatMap (spokeBits k x) = bitEncode (spokes n k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  rw [hd, List.range_add, List.flatMap_append, encodeEdges, spokes, List.flatMap_map,
    List.flatMap_map]
  have h2 : (List.range d).flatMap (fun a => spokeBits k x (n + a)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i _
    simp [spokeBits, hn]
  rw [h2, List.append_nil]
  apply List.flatMap_congr
  intro i hi
  simp [spokeBits, hn, List.mem_range.mp hi, num]

private theorem build_decode {x : Word} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := ℕ × Edges) x = some (n, E)) (hl : n < E.length + 2) :
    bitDecode (α := ℕ × Edges) (buildHC x) = some (n + 3, E ++ gadget n) := by
  obtain ⟨hn, hr⟩ := decode_fields hx
  have hlen : n ≤ x.length := by
    have := length_bound hx
    omega
  have hnum (k : ℕ) : num x k = encodeNat (n + k) := by simp [num, hn]
  have htail : entry (encodeNat (n + 0)) (encodeNat (n + 1)) ++
      (entry (encodeNat (n + 0)) (encodeNat (n + 2)) ++
        entry (encodeNat (n + 1)) (encodeNat (n + 2))) =
      bitEncode ([(n, n + 1), (n, n + 2), (n + 1, n + 2)] : Edges) := by
    simp [encodeEdges]
  have hbits :
      buildHC x = delimit (encodeNat (n + 3)) ++ (afterFrame x ++ bitEncode (gadget n)) := by
    rw [buildHC, spokes_eq 0 hn hlen, spokes_eq 1 hn hlen]
    simp only [hnum]
    rw [htail, gadget, encode_append, encode_append]
  rw [hbits, decode_pair (decode_nat _) (decode_append hr (bitDecode_bitEncode _)),
    Computability.decode_encodeNat]

private theorem reduce_correct (x : Word) :
    hamiltonianPathUndirectedDec x = hamiltonianCircuitLocallyConnectedDec (reduceHC x) := by
  have hempty : hamiltonianCircuitLocallyConnectedDec [] = false := rfl
  rcases hx : bitDecode (α := ℕ × Edges) x with _ | ⟨n, E⟩
  · have hg : admits x = false := by simp [admits, hx]
    have hred : reduceHC x = [] := by simp [reduceHC, hg]
    rw [hred, hempty]
    unfold hamiltonianPathUndirectedDec
    rw [hx]
  · have hg := admits_iff hx
    unfold hamiltonianPathUndirectedDec
    rw [hx]
    by_cases hc : 0 < n ∧ n < E.length + 2 ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n
    · have hred : reduceHC x = buildHC x := by simp [reduceHC, hg.mpr hc]
      rw [hred]
      unfold hamiltonianCircuitLocallyConnectedDec
      rw [build_decode hx hc.2.1]
      simp only [decide_eq_decide]
      exact main_iff hc.1 hc.2.2
    · have hg' : admits x = false := by
        cases h : admits x
        · rfl
        · exact absurd (hg.mp h) hc
      have hred : reduceHC x = [] := by simp [reduceHC, hg']
      rw [hred, hempty, decide_eq_false_iff_not]
      rintro ⟨⟨hn0, -, hw⟩, hp⟩
      exact hc ⟨hn0, count_bound hp, fun e he => ⟨(hw e he).1, (hw e he).2.1⟩⟩

end Helpers

/-- **SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gordon, Orlovich, Potts and Strusevich (2011), Theorem 8
(NP-complete already for maximum degree at most 7). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitLocallyConnectedDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨reduceHC, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
