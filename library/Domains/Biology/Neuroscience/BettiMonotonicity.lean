/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.GraphFiltrationDefs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


/-!
# Betti numbers along a graph filtration

## Main results

`Domains.Biology.Neuroscience.BettiMonotonicity.euler_characteristic_and_betti_monotonicity`
proves the graph Euler identity and the two possible Betti increments along supplied
single-edge-deletion filtrations of a finite nonempty weighted complete graph with
positive, pairwise distinct edge weights. The proof uses chain-space dimensions,
rank–nullity, and the dimension formula for a sum and intersection of subspaces.

## Supporting lemmas

`Domains.Biology.Neuroscience.BettiMonotonicity.chain_rank`,
`Domains.Biology.Neuroscience.BettiMonotonicity.chain_rank_zero`,
`Domains.Biology.Neuroscience.BettiMonotonicity.chain_rank_one`,
`Domains.Biology.Neuroscience.BettiMonotonicity.graph_cycles_zero`,
`Domains.Biology.Neuroscience.BettiMonotonicity.graph_boundaries_one`,
`Domains.Biology.Neuroscience.BettiMonotonicity.graph_ranks`,
`Domains.Biology.Neuroscience.BettiMonotonicity.graph_euler`,
`Domains.Biology.Neuroscience.BettiMonotonicity.graph_deletion`
compute the graph chain dimensions and control single-edge deletion.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Betti numbers”,
Theorem 1 and its proof. https://doi.org/10.1162/netn_a_00091
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.BettiMonotonicity

open WantedExt.Biology.GraphFiltrationWanted MathlibExt.Topology.TDA

private theorem chain_rank {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    Module.finrank (ZMod 2) (chains (graphComplex G) k) =
      Nat.card {s : Finset V // s ∈ graphComplex G ∧ s.card = k + 1} := by
  classical
  let _ := Fintype.ofFinite V
  let A := {s : Finset V // s ∈ graphComplex G ∧ s.card = k + 1}
  let f : chains (graphComplex G) k →ₗ[ZMod 2] (A → ZMod 2) :=
    { toFun := fun c s => c.val s.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      apply Subtype.ext
      funext s
      by_cases hs : s ∈ graphComplex G ∧ s.card = k + 1
      · exact congrFun h ⟨s, hs⟩
      · have hc : c.val s = 0 := by by_contra hn; exact hs (c.property s hn)
        have hd : d.val s = 0 := by by_contra hn; exact hs (d.property s hn)
        exact hc.trans hd.symm
    · intro c
      refine ⟨⟨fun s => if hs : s ∈ graphComplex G ∧ s.card = k + 1 then c ⟨s, hs⟩ else 0,
        ?_⟩, ?_⟩
      · intro s hn
        by_cases hs : s ∈ graphComplex G ∧ s.card = k + 1
        · exact hs
        · exact (hn (dite_eq_right hs)).elim
      · funext s
        exact dite_eq_left s.property
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

private theorem chain_rank_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Module.finrank (ZMod 2) (chains (graphComplex G) 0) =
      Fintype.card V := by
  classical
  rw [chain_rank]
  let f : V → {s : Finset V // s ∈ graphComplex G ∧ s.card = 0 + 1} :=
    fun v => ⟨{v}, by
      constructor
      · change ({v} : Finset V).Nonempty ∧ ({v} : Finset V).card ≤ 2 ∧ _
        simp
      · simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Finset.singleton_injective (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs.2
      exact ⟨v, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]

private theorem chain_rank_one {V : Type*} [Finite V]
    (G : SimpleGraph V) : Module.finrank (ZMod 2) (chains (graphComplex G) 1) =
      Nat.card G.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  rw [chain_rank]
  let f : G.edgeSet → {s : Finset V // s ∈ graphComplex G ∧ s.card = 1 + 1} :=
    fun e => ⟨e.val.toFinset, by
      refine ⟨⟨Finset.nonempty_iff_ne_empty.mpr e.val.toFinset_ne_empty,
        (e.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property)).le, ?_⟩,
        e.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property)⟩
      revert e
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
        intro x hx y hy hxy
        have hab := (G.mem_edgeSet).mp he
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e d h
      apply Subtype.ext
      apply Sym2.ext
      intro v
      simpa only [← Sym2.mem_toFinset] using
        (congrArg (fun s : Finset V => v ∈ s) (congrArg Subtype.val h)).to_iff
    · rintro ⟨s, hs⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have hadj := hs.1.2.2 a (by simp) b (by simp) hab
      refine ⟨⟨s(a, b), (G.mem_edgeSet).mpr hadj⟩, ?_⟩
      apply Subtype.ext
      exact Sym2.toFinset_mk_eq
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private theorem graph_cycles_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : cycles (graphComplex G) 0 = chains (graphComplex G) 0 := by
  classical
  apply inf_eq_left.mpr
  intro c hc
  apply LinearMap.mem_ker.mpr
  funext s
  change (if s = ∅ then 0 else ∑ v ∈ sᶜ, c (insert v s)) = 0
  split_ifs with hs
  · rfl
  · apply Finset.sum_eq_zero
    intro v hv
    by_contra hn
    have hcard := (hc _ hn).2
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hv' : v ∉ s := Finset.mem_compl.mp hv
    rw [Finset.card_insert_of_notMem hv'] at hcard
    have := Finset.card_pos.mpr hne
    omega

private theorem graph_boundaries_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : boundaries (graphComplex G) 1 = ⊥ := by
  have hc : chains (graphComplex G) (1 + 1) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro c hc
    change c = 0
    funext s
    by_contra hn
    obtain ⟨hs, hcard⟩ := hc s hn
    have hle := hs.2.1
    omega
  simp [boundaries, hc]

/-- For a finite graph complex over `ZMod 2`, the rank of the degree-zero boundaries
complements the zeroth Betti number to the number of vertices. The rank of the cycle space
is the first Betti number and complements that same boundary rank to the number of edges.

Sources: M. K. Chung et al., “Exact topological inference of the resting-state brain networks
in twins”, *Network Neuroscience* 3(3) (2019), § “Betti numbers”, Theorem 1. The chain-rank
identities here follow from rank–nullity for the graph boundary map. -/
theorem graph_ranks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    betti (graphComplex G) 0 + Module.finrank (ZMod 2) (boundaries (graphComplex G) 0)
        = Fintype.card V ∧
    betti (graphComplex G) 1 = Module.finrank (ZMod 2) (cycles (graphComplex G) 1) ∧
    Module.finrank (ZMod 2) (boundaries (graphComplex G) 0) +
      Module.finrank (ZMod 2) (cycles (graphComplex G) 1) = Nat.card G.edgeSet := by
  have hb := Submodule.finrank_mono (boundaries_le_cycles (graphComplex G) 0)
  rw [graph_cycles_zero, chain_rank_zero] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [betti, graph_cycles_zero G, chain_rank_zero G]
    exact Nat.sub_add_cancel hb
  · rw [betti, graph_boundaries_one G]
    simp
  · have h := LinearMap.finrank_range_add_finrank_ker
      ((boundary (V := V)).domRestrict (chains (graphComplex G) 1))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq (chains (graphComplex G) 1),
      Submodule.map_comap_subtype, chain_rank_one] at h
    change Module.finrank (ZMod 2) ((chains (graphComplex G) 1).map boundary) +
      Module.finrank (ZMod 2) ↥(chains (graphComplex G) 1 ⊓ LinearMap.ker boundary) = _
    exact h

private theorem graph_euler {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (betti (graphComplex G) 0 : ℤ) - (betti (graphComplex G) 1 : ℤ) =
      (Fintype.card V : ℤ) - (Nat.card G.edgeSet : ℤ) := by
  obtain ⟨hzero, hone, hrank⟩ := graph_ranks G
  omega

private theorem graph_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (betti (graphComplex (G.deleteEdges {e})) 0 : ℤ) -
      (betti (graphComplex G) 0 : ℤ) ∈ ({0, 1} : Set ℤ) ∧
    (betti (graphComplex (G.deleteEdges {e})) 1 : ℤ) -
      (betti (graphComplex G) 1 : ℤ) ∈ ({-1, 0} : Set ℤ) := by
  let D := G.deleteEdges {e}
  let S := chains (graphComplex D) 1
  let T := cycles (graphComplex G) 1
  have hs : S ≤ chains (graphComplex G) 1 := by
    intro c hc s hn
    obtain ⟨hface, hcard⟩ := hc s hn
    exact ⟨⟨hface.1, hface.2.1, fun x hx y hy hxy =>
      G.deleteEdges_le {e} (hface.2.2 x hx y hy hxy)⟩, hcard⟩
  have hz : cycles (graphComplex D) 1 ≤ T := inf_le_inf_right _ hs
  have hi : S ⊓ T = cycles (graphComplex D) 1 := by
    change S ⊓ (chains (graphComplex G) 1 ⊓ LinearMap.ker boundary) =
      S ⊓ LinearMap.ker boundary
    rw [← inf_assoc, inf_eq_left.mpr hs]
  have hu : S ⊔ T ≤ chains (graphComplex G) 1 := sup_le hs inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hi] at hdim
  have hle := Submodule.finrank_mono hu
  have hmono := Submodule.finrank_mono hz
  have hecard : Nat.card D.edgeSet + 1 = Nat.card G.edgeSet := by
    simpa only [D, SimpleGraph.edgeSet_deleteEdges, Nat.card_coe_set_eq] using
      Set.ncard_sdiff_singleton_add_one he
  have hsRank : Module.finrank (ZMod 2) S = Nat.card D.edgeSet := chain_rank_one D
  rw [chain_rank_one] at hle
  have hdrop : Module.finrank (ZMod 2) T ≤
      Module.finrank (ZMod 2) (cycles (graphComplex D) 1) + 1 := by omega
  have hG := (graph_ranks G).2.1
  have hD := (graph_ranks D).2.1
  change betti (graphComplex G) 1 = Module.finrank (ZMod 2) T at hG
  rw [← hG, ← hD] at hmono hdrop
  have hEG := graph_euler G
  have hED := graph_euler D
  have hedgeInt : (Nat.card D.edgeSet : ℤ) + 1 = (Nat.card G.edgeSet : ℤ) := by
    exact_mod_cast hecard
  have hbalance : (betti (graphComplex D) 0 : ℤ) - (betti (graphComplex G) 0 : ℤ) =
      1 + ((betti (graphComplex D) 1 : ℤ) - (betti (graphComplex G) 1 : ℤ)) := by
    omega
  change (betti (graphComplex D) 0 : ℤ) - (betti (graphComplex G) 0 : ℤ) ∈
    ({0, 1} : Set ℤ) ∧
    (betti (graphComplex D) 1 : ℤ) - (betti (graphComplex G) 1 : ℤ) ∈
    ({-1, 0} : Set ℤ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega


/-- **Euler characteristic and monotonicity of Betti numbers along a graph filtration.**
On a finite nonempty vertex type, positive weights on unordered pairs of distinct vertices
with pairwise distinct values give binary networks whose zeroth Betti number minus first
Betti number equals the number of vertices minus the number of edges, at every nonnegative
threshold. Along levels `level 0 < level 1 < …` deleting one edge at a time, the zeroth
Betti number rises by `0` or `1` and the first Betti number changes by `-1` or `0` at each
step, so the zeroth Betti curve is nondecreasing and the first Betti curve is
nonincreasing along the filtration.

The vertex bound `1 ≤ p` is supplied by the `Nonempty V` instance, and edge counts are
`Nat.card` of the threshold edge set. The filtration levels are universally quantified
over all level sequences with the single-edge-deletion property of
`WantedExt.Biology.GraphFiltrationWanted.graph_filtration_and_betti_curves`.

Source: M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo,
“Exact topological inference of the resting-state brain networks in twins”,
Network Neuroscience 3(3) (2019), 674–694, section “Betti numbers”,
Theorem 1 and its proof. https://doi.org/10.1162/netn_a_00091 -/
public theorem euler_characteristic_and_betti_monotonicity {V : Type*}
    [Fintype V] [DecidableEq V]
    -- The source assumes at least one vertex; the rank and edge-deletion identities do not need it.
    [_hV : Nonempty V] (w : Sym2 V → ℝ)
    (hpositive : ∀ e : Sym2 V, ¬e.IsDiag → 0 < w e)
    (hinj : Set.InjOn w {e : Sym2 V | ¬e.IsDiag}) :
    let p := Fintype.card V
    let q := p * (p - 1) / 2
    (∀ ε : ℝ, 0 ≤ ε →
      (bettiCurve w 0 ε : ℤ) - (bettiCurve w 1 ε : ℤ)
        = (p : ℤ) - (Nat.card ((binaryNetwork w ε).edgeSet) : ℤ)) ∧
    (∀ (order : Fin q ≃ {e : Sym2 V // ¬e.IsDiag}) (level : Fin (q + 1) → ℝ),
      level 0 = 0 →
      StrictMono level →
      (∀ k : Fin q, level k.succ = w (order k).val) →
      Antitone (fun k => binaryNetwork w (level k)) →
      (∀ k : Fin q,
        (order k).val ∈ (binaryNetwork w (level k.castSucc)).edgeSet ∧
        binaryNetwork w (level k.succ)
          = (binaryNetwork w (level k.castSucc)).deleteEdges {(order k).val}) →
      (∀ k : Fin q,
        (bettiCurve w 0 (level k.succ) : ℤ)
          - (bettiCurve w 0 (level k.castSucc) : ℤ) ∈ ({0, 1} : Set ℤ)) ∧
      (∀ k : Fin q,
        (bettiCurve w 1 (level k.succ) : ℤ)
          - (bettiCurve w 1 (level k.castSucc) : ℤ) ∈ ({-1, 0} : Set ℤ)) ∧
      Monotone (fun k => bettiCurve w 0 (level k)) ∧
      Antitone (fun k => bettiCurve w 1 (level k)))
    := by
  rcases And.intro hpositive hinj with ⟨_, _⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro ε _
    exact graph_euler (binaryNetwork w ε)
  · intro order level _ _ _ _ hdelete
    have hstep (k : Fin (Fintype.card V * (Fintype.card V - 1) / 2)) :=
      graph_deletion (binaryNetwork w (level k.castSucc)) (order k).val (hdelete k).1
    have hchanges (k : Fin (Fintype.card V * (Fintype.card V - 1) / 2)) :
        (bettiCurve w 0 (level k.succ) : ℤ) -
          (bettiCurve w 0 (level k.castSucc) : ℤ) ∈ ({0, 1} : Set ℤ) ∧
        (bettiCurve w 1 (level k.succ) : ℤ) -
          (bettiCurve w 1 (level k.castSucc) : ℤ) ∈ ({-1, 0} : Set ℤ) := by
      have h := hstep k
      rw [← (hdelete k).2] at h
      exact h
    refine ⟨fun k => (hchanges k).1, fun k => (hchanges k).2, ?_, ?_⟩
    · apply Fin.monotone_iff_le_succ.mpr
      intro k
      have h := (hchanges k).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega
    · apply Fin.antitone_iff_succ_le.mpr
      intro k
      have h := (hchanges k).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega


end Domains.Biology.Neuroscience.BettiMonotonicity
