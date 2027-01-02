/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.Push

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.OreWanted

/-!
# Ore's theorem

Hamiltonian cycle from degree sum of nonadjacent vertices.
-/

/-- A graph on at least three vertices is Hamiltonian if some cyclic enumeration `e` of its
vertices has every consecutive pair `e i`, `e (i + 1)` adjacent. -/
private theorem hamiltonian_of_cyclic {W : Type*} [Fintype W] [DecidableEq W]
    [NeZero (Fintype.card W)]
    (G : SimpleGraph W)
    (e : Fin (Fintype.card W) → W)
    (hN : 3 ≤ Fintype.card W)
    (hinj : Function.Injective e)
    (hadj : ∀ i : Fin (Fintype.card W), G.Adj (e i) (e (i + 1))) :
    G.IsHamiltonian := by
  refine (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hN).mpr ⟨⟨e, ?_⟩, hinj⟩
  intro i j hij
  have h1 : (1 : Fin (Fintype.card W)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simp only [SimpleGraph.cycleGraph_adj', ← h1, ← Fin.ext_iff, sub_eq_iff_eq_add'] at hij
  rcases hij with rfl | rfl
  · exact (hadj j).symm
  · exact hadj i

/-- **Path splicing.** A graph on at least three vertices is Hamiltonian if it has a Hamiltonian
path `p` from `a` to `b` and the degrees of `a` and `b` sum to at least the number of vertices. -/
private theorem ore_splice {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    {a b : W} (p : G.Walk a b) (hp_ham : p.IsHamiltonian)
    (hN : 3 ≤ Fintype.card W)
    (hdeg : Fintype.card W ≤ G.degree a + G.degree b) :
    G.IsHamiltonian := by
  have : NeZero (Fintype.card W) := ⟨by omega⟩
  have hlen : p.length = Fintype.card W - 1 := hp_ham.length_eq
  have gv_inj : ∀ x y : ℕ, x < Fintype.card W → y < Fintype.card W →
      p.getVert x = p.getVert y → x = y := by
    intro x y hx hy h
    exact hp_ham.isPath.getVert_injOn (show x ≤ p.length from by omega)
      (show y ≤ p.length from by omega) h
  have gv0 : p.getVert 0 = a := p.getVert_zero
  have gvL : p.getVert (Fintype.card W - 1) = b := hlen ▸ p.getVert_length
  set S' : Finset ℕ := (Finset.range (Fintype.card W - 1)).filter
    (fun j => G.Adj a (p.getVert (j + 1))) with hS'def
  set T : Finset ℕ := (Finset.range (Fintype.card W - 1)).filter
    (fun j => G.Adj (p.getVert j) b) with hT'def
  have hcardS : G.degree a ≤ S'.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card fun w hw => ?_).trans
      (Finset.card_image_le (f := fun j => p.getVert (j + 1)))
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨_ | j, rfl, hj⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp_ham.mem_support w)
    · exact (hw.ne gv0.symm).elim
    · exact Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩)
  have hcardT : G.degree b ≤ T.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card fun w hw => ?_).trans (Finset.card_image_le (f := p.getVert))
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨j, rfl, hj⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp_ham.mem_support w)
    have hjL : j ≠ Fintype.card W - 1 := fun h => hw.ne (h ▸ gvL.symm)
    exact Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw.symm⟩)
  have hsub : S' ∪ T ⊆ Finset.range (Fintype.card W - 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle : (S' ∪ T).card ≤ Fintype.card W - 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hunion := Finset.card_union_add_card_inter S' T
  have hinter : 0 < (S' ∩ T).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hinter
  obtain ⟨hkS, hkT⟩ := Finset.mem_inter.mp hk
  rw [hS'def, Finset.mem_filter, Finset.mem_range] at hkS
  rw [hT'def, Finset.mem_filter, Finset.mem_range] at hkT
  obtain ⟨hkR, hkA⟩ := hkS
  obtain ⟨-, hkB⟩ := hkT
  have hkN : k + 1 < Fintype.card W := by omega
  set f : Fin (Fintype.card W) → W := fun i =>
    if i.val ≤ k then p.getVert i.val
    else p.getVert (Fintype.card W - 1 - (i.val - (k + 1))) with hfdef
  have hf_val : ∀ i : Fin (Fintype.card W), f i =
      (if i.val ≤ k then p.getVert i.val
      else p.getVert (Fintype.card W - 1 - (i.val - (k + 1)))) := fun i => rfl
  have hinj_f : Function.Injective f := by
    intro i j hij
    rw [hf_val, hf_val] at hij
    by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
    · simp only [hi, hj, ite_true] at hij
      have hpos := gv_inj _ _ (by omega) (by omega) hij
      exact Fin.ext hpos
    · simp only [hi, hj, ite_true, ite_false] at hij
      have hpos := gv_inj _ _ (by omega) (by omega) hij
      have hcon : False := by omega
      exact hcon.elim
    · simp only [hi, hj, ite_true, ite_false] at hij
      have hpos := gv_inj _ _ (by omega) (by omega) hij
      have hcon : False := by omega
      exact hcon.elim
    · simp only [hi, hj, ite_false] at hij
      have hpos := gv_inj _ _ (by omega) (by omega) hij
      have heq : i.val = j.val := by omega
      exact Fin.ext heq
  have hsucc : ∀ i : Fin (Fintype.card W),
      ((i + 1 : Fin (Fintype.card W))).val = (i.val + 1) % Fintype.card W :=
    fun i => by simp [Fin.val_add]
  have hadj_f : ∀ i : Fin (Fintype.card W), G.Adj (f i) (f (i + 1)) := by
    intro i
    rw [hf_val, hf_val, hsucc i]
    by_cases hi : i.val < k
    · have h1 : i.val ≤ k := by omega
      have hmod : (i.val + 1) % Fintype.card W = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + 1) % Fintype.card W ≤ k := by rw [hmod]; omega
      rw [ite_eq_left h1, ite_eq_left h2, hmod]
      exact p.adj_getVert_succ (by omega)
    · by_cases hik : i.val = k
      · rw [hik]
        have hmod : (k + 1) % Fintype.card W = k + 1 := Nat.mod_eq_of_lt hkN
        have h2 : ¬ (k + 1) % Fintype.card W ≤ k := by rw [hmod]; omega
        rw [ite_eq_left (le_refl k), ite_eq_right h2, hmod]
        have hidx_eq : Fintype.card W - 1 - ((k + 1) - (k + 1))
            = Fintype.card W - 1 := by omega
        rw [hidx_eq, gvL]
        exact hkB
      · by_cases hiN : i.val = Fintype.card W - 1
        · have h1 : ¬ i.val ≤ k := by omega
          have hmod : (i.val + 1) % Fintype.card W = 0 := by
            rw [hiN, show Fintype.card W - 1 + 1 = Fintype.card W from by omega,
              Nat.mod_self]
          have h2 : (i.val + 1) % Fintype.card W ≤ k := by rw [hmod]; omega
          rw [ite_eq_right h1, ite_eq_left h2, hmod, hiN]
          have hmidx : Fintype.card W - 1 - ((Fintype.card W - 1) - (k + 1))
              = k + 1 := by omega
          rw [hmidx, gv0]
          exact hkA.symm
        · have h1 : ¬ i.val ≤ k := by omega
          have hmod : (i.val + 1) % Fintype.card W = i.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have h2 : ¬ (i.val + 1) % Fintype.card W ≤ k := by rw [hmod]; omega
          rw [ite_eq_right h1, ite_eq_right h2, hmod]
          have hm : Fintype.card W - 1 - ((i.val + 1) - (k + 1))
              = (Fintype.card W - 1 - (i.val - (k + 1))) - 1 := by omega
          rw [hm]
          have hstep := (p.adj_getVert_succ
            (show Fintype.card W - 1 - (i.val - (k + 1)) - 1 < p.length from by omega)).symm
          rw [show Fintype.card W - 1 - (i.val - (k + 1)) - 1 + 1
              = Fintype.card W - 1 - (i.val - (k + 1)) from by omega] at hstep
          exact hstep
  exact hamiltonian_of_cyclic G f hN hinj_f hadj_f

/-- **Bondy–Chvátal single-edge lemma.** Let $G$ be a simple graph on $n\ge3$ vertices.
If $u$ and $v$ are distinct vertices of degree sum at least $n$, adding the edge
$uv$ does not change whether $G$ is Hamiltonian.

Source: J. A. Bondy and V. Chvátal, as stated in L. Stacho and D. Szeszlér, *On a generalization
of Chvátal's condition giving new hamiltonian degree sequences*,
[§1, property (*) and Theorem 2, p. 2](https://www.sfu.ca/~lstacho/Ladislav_Stachos_site/Publications_files/chvatal05.pdf#page=2).
-/
theorem _root_.SimpleGraph.isHamiltonian_sup_edge_iff_of_degree_sum {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card W) {u v : W}
    (hne : u ≠ v) (hdeg : Fintype.card W ≤ G.degree u + G.degree v) :
    (G ⊔ SimpleGraph.edge u v).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  constructor
  · intro hG'Ham
    by_cases hnadj : G.Adj u v
    · simpa only [G.sup_edge_of_adj hnadj] using hG'Ham
    · have hnt : Nontrivial W :=
        Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨q, hq⟩ := hG'Ham.exists_isHamiltonianCycle u
      have classify {e : Sym2 W} (he : e ∈ (G ⊔ SimpleGraph.edge u v).edgeSet) :
          e ∈ G.edgeSet ∨ e = s(u, v) := by
        simpa only [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne,
          Set.mem_union, Set.mem_singleton_iff] using he
      by_cases used : s(u, v) ∈ q.edges
      · have along {p : (G ⊔ SimpleGraph.edge u v).Walk u u} (hp : p.IsHamiltonianCycle)
            (first : v = p.snd) : G.IsHamiltonian := by
          have nonempty := SimpleGraph.Walk.edges_eq_nil.not.mpr hp.isCycle.not_nil
          have no : s(u, v) ∉ p.edges.tail := by
            rw [show s(u, v) = p.edges.head nonempty from
              (congrArg (fun t => s(u, t)) first).trans
                (p.mk_start_snd_eq_head_edges hp.isCycle.not_nil)]
            have nodup := hp.isCycle.isTrail.edges_nodup
            have hcons := List.cons_head_tail nonempty
            have hd : (p.edges.head nonempty :: p.edges.tail).Nodup := hcons.symm ▸ nodup
            exact (List.nodup_cons.mp hd).1
          have allG : ∀ e ∈ p.tail.edges, e ∈ G.edgeSet := by
            intro e he
            rw [SimpleGraph.Walk.edges_tail] at he
            exact (classify (p.edges_subset_edgeSet (List.mem_of_mem_tail he))).resolve_right
              (fun eq => no (eq ▸ he))
          exact ore_splice G _ (hp.isHamiltonian_tail.transfer allG) hcard
            (by rw [← first]; omega)
        rcases hq.isHamiltonian_tail.isPath.eq_snd_or_eq_penultimate_of_end_mem_edges used with
          a | a
        · exact along hq a
        · exact along hq.reverse (q.snd_reverse ▸ a)
      · have allG (e) (he : e ∈ q.edges) : e ∈ G.edgeSet :=
          (classify (q.edges_subset_edgeSet he)).resolve_right (fun eq => used (eq ▸ he))
        exact (hq.transfer (H := G) allG).isHamiltonian
  · exact SimpleGraph.IsHamiltonian.mono le_sup_left

/--
**Ore's theorem.** Let $G$ be a simple graph on a finite vertex set $V$ with $|V| \ge 3$. If
$\deg u + \deg v \ge |V|$ for every pair of distinct nonadjacent vertices $u$ and $v$, then $G$
is Hamiltonian.

Proves `Wanted` entry `ore`.

Source: O. Ore, Note on Hamilton Circuits, Amer. Math. Monthly 67 (1960), 55, DOI 10.2307/2308928.
-/
theorem ore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hdeg : ∀ u v : V, u ≠ v → ¬G.Adj u v →
      Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  induction G using WellFoundedGT.induction generalizing ‹DecidableRel G.Adj› with
  | ind G ih =>
    by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
    · rw [SimpleGraph.eq_top_iff_forall_ne_adj.mpr hcomp]
      exact SimpleGraph.isHamiltonian_top hcard
    push Not at hcomp
    obtain ⟨u, v, hne, hnadj⟩ := hcomp
    refine (G.isHamiltonian_sup_edge_iff_of_degree_sum hcard hne (hdeg u v hne hnadj)).mp
      (ih _ (G.lt_sup_edge u v hne hnadj) fun x y hxy h => ?_)
    exact (hdeg x y hxy fun h' => h (Or.inl h')).trans (Nat.add_le_add
      (SimpleGraph.degree_le_of_le le_sup_left) (SimpleGraph.degree_le_of_le le_sup_left))

end MathlibExt.Combinatorics.SimpleGraph.OreWanted
