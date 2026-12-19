/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Push
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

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
    (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (hadj : ∀ i : Fin (Fintype.card W), G.Adj (e i) (e (i + 1))) :
    G.IsHamiltonian := by
  classical
  have hNpos : 0 < Fintype.card W := by omega
  have hval : ∀ i : Fin (Fintype.card W),
      ((i + 1 : Fin (Fintype.card W))).val = (i.val + 1) % Fintype.card W := by
    intro i
    simp [Fin.val_add]
  -- The cyclic vertex list: the enumeration order, closed by repeating the first vertex.
  set l : List W := List.ofFn e ++ [e 0] with hldef
  have hmlen : (List.ofFn e).length = Fintype.card W := List.length_ofFn
  have hllen : l.length = Fintype.card W + 1 := by simp [hldef, hmlen]
  have hmne : List.ofFn e ≠ [] := by
    intro hcon
    have h0 : (List.ofFn e).length = 0 := by simp [hcon]
    omega
  have hlne : l ≠ [] := by
    intro hcon
    have h0 : l.length = 0 := by simp [hcon]
    omega
  have hm_get : ∀ (i : ℕ) (h : i < (List.ofFn e).length),
      (List.ofFn e)[i]'h = e ⟨i, by omega⟩ := by
    intro i h
    exact List.getElem_ofFn h
  have hm_get' : ∀ j : Fin (Fintype.card W),
      (List.ofFn e)[j.val]'(by rw [List.length_ofFn]; exact j.isLt) = e j := by
    intro j
    exact hm_get j.val _
  have hm_head : (List.ofFn e).head hmne = e 0 := by
    rw [List.head_eq_getElem_zero hmne]
    exact hm_get 0 _
  have hm_last : (List.ofFn e).getLast hmne
      = e ⟨Fintype.card W - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem hmne]
    have h1 := hm_get ((List.ofFn e).length - 1) (by omega)
    refine h1.trans ?_
    congr 1
    ext
    change (List.ofFn e).length - 1 = Fintype.card W - 1
    omega
  have hchain_m : (List.ofFn e).IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    set j : Fin (Fintype.card W) := ⟨i, by omega⟩
    have h := hadj j
    have hfin : j + 1 = ⟨i + 1, hi⟩ := by
      ext
      rw [hval]
      change (i + 1) % Fintype.card W = i + 1
      exact Nat.mod_eq_of_lt hi
    rw [hfin] at h
    exact h
  have hclose : G.Adj ((List.ofFn e).getLast hmne) (e 0) := by
    rw [hm_last]
    set j : Fin (Fintype.card W) := ⟨Fintype.card W - 1, by omega⟩
    have h := hadj j
    have hfin : j + 1 = 0 := by
      ext
      rw [hval]
      change (Fintype.card W - 1 + 1) % Fintype.card W = (0 : Fin (Fintype.card W)).val
      rw [show Fintype.card W - 1 + 1 = Fintype.card W from by omega, Nat.mod_self]
      exact (Fin.val_zero _).symm
    rw [hfin] at h
    exact h
  have hmid : ∀ x ∈ (List.ofFn e).getLast?,
      ∀ y ∈ ([e 0] : List W).head?, G.Adj x y := by
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hmne] at hx
    rw [List.head?_singleton] at hy
    rw [Option.mem_some_iff] at hx hy
    subst hx
    subst hy
    exact hclose
  have hchain_l : l.IsChain G.Adj := by
    rw [hldef]
    exact List.IsChain.append hchain_m (List.isChain_singleton _) hmid
  have hclosed : l.head hlne = l.getLast hlne := by
    have hhead : l.head hlne = e 0 := by
      have h1 : (List.ofFn e ++ [e 0]).head hlne = e 0 := by
        rw [List.head_append_of_ne_nil hmne, hm_head]
      exact h1
    have hlast : l.getLast hlne = e 0 := by
      have h1 : (List.ofFn e ++ [e 0]).getLast hlne = e 0 := by
        rw [List.getLast_append_of_ne_nil _ (show [e 0] ≠ [] by simp),
          List.getLast_singleton]
      exact h1
    rw [hhead, hlast]
  have hm_nodup : (List.ofFn e).Nodup := List.nodup_ofFn_ofInjective hinj
  have htail_eq : l.tail = (List.ofFn e).tail ++ [e 0] := by
    rw [hldef, List.tail_append_of_ne_nil hmne]
  have h0_notmem : e 0 ∉ (List.ofFn e).tail := by
    have hcons := List.cons_head_tail hmne
    rw [hm_head] at hcons
    have hnd := hm_nodup
    rw [← hcons] at hnd
    exact (List.nodup_cons.mp hnd).1
  have hnodup : l.tail.Nodup := by
    rw [htail_eq]
    exact List.Nodup.append (List.Nodup.tail hm_nodup) (List.nodup_singleton _)
      (List.disjoint_singleton.2 h0_notmem)
  have hmem : ∀ v, v ∈ l.tail := by
    intro v
    obtain ⟨j, rfl⟩ := hsurj v
    rw [htail_eq]
    by_cases hj0 : j = 0
    · subst hj0
      exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
    · have hne_val : j.val ≠ 0 := by
        intro hcon
        apply hj0
        apply Fin.ext
        simpa using hcon
      have hmem_tail := List.getElem_mem_tail (List.ofFn e)
        (by omega : j.val ≠ 0) (by rw [List.length_ofFn]; exact j.isLt)
      have hget := hm_get' j
      rw [← hget]
      exact List.mem_append.mpr (Or.inl hmem_tail)
  have hthree : 3 ≤ l.length - 1 := by omega
  exact SimpleGraph.IsHamiltonian.of_cyclic_list G l hlne hclosed hchain_l hnodup hmem
    hthree

private theorem hamiltonian_of_complete {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W)
    (hN : 3 ≤ Fintype.card W)
    (hcomp : ∀ u v : W, u ≠ v → G.Adj u v) :
    G.IsHamiltonian := by
  classical
  have : NeZero (Fintype.card W) := ⟨by omega⟩
  have hval : ∀ i : Fin (Fintype.card W),
      ((i + 1 : Fin (Fintype.card W))).val = (i.val + 1) % Fintype.card W :=
    fun i => by simp [Fin.val_add]
  have hne_i : ∀ i : Fin (Fintype.card W), i ≠ i + 1 := by
    intro i hcon
    have hi := i.isLt
    have hv := congrArg Fin.val hcon
    rw [hval] at hv
    by_cases h : i.val + 1 < Fintype.card W
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · have hN1 : i.val + 1 = Fintype.card W := by omega
      rw [hN1, Nat.mod_self] at hv; omega
  exact hamiltonian_of_cyclic G (fun i => (Fintype.equivFin W).symm i) hN
    (Fintype.equivFin W).symm.injective (Fintype.equivFin W).symm.surjective
    (fun i => hcomp _ _ (fun h => hne_i i ((Fintype.equivFin W).symm.injective h)))

private theorem transfer_hampath {W : Type*} [DecidableEq W]
    (G G' : SimpleGraph W)
    {x y : W} (Q : G'.Walk x y) (hpath : Q.IsPath) (hham : Q.IsHamiltonian)
    (hprem : ∀ e ∈ Q.edges, e ∈ G.edgeSet) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.IsHamiltonian := by
  classical
  refine ⟨Q.transfer G hprem, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isPath_transfer hprem).mpr hpath
  · intro w
    have hsupp := SimpleGraph.Walk.support_transfer Q hprem
    rw [hsupp]
    exact hham w

private theorem ore_splice {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    {a b : W} (p : G.Walk a b) (hp_path : p.IsPath) (hp_ham : p.IsHamiltonian)
    (hN : 3 ≤ Fintype.card W)
    (_hne : a ≠ b) (_hnadj : ¬G.Adj a b)
    (hdeg : Fintype.card W ≤ G.degree a + G.degree b) :
    G.IsHamiltonian := by
  have : NeZero (Fintype.card W) := ⟨by omega⟩
  have hlen : p.length = Fintype.card W - 1 :=
    (SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp hp_ham).2
  have hsupplen : p.support.length = Fintype.card W := hp_ham.length_support
  have gv_inj : ∀ x y : ℕ, x < Fintype.card W → y < Fintype.card W →
      p.getVert x = p.getVert y → x = y := by
    intro x y hx hy h
    exact hp_path.getVert_injOn (show x ≤ p.length from by omega)
      (show y ≤ p.length from by omega) h
  have gv0 : p.getVert 0 = a := p.getVert_zero
  have gvL : p.getVert (Fintype.card W - 1) = b := by
    rw [show Fintype.card W - 1 = p.length from by omega]
    exact p.getVert_length
  set S' : Finset ℕ := (Finset.range (Fintype.card W - 1)).filter
    (fun j => G.Adj a (p.getVert (j + 1))) with hS'def
  set T : Finset ℕ := (Finset.range (Fintype.card W - 1)).filter
    (fun j => G.Adj (p.getVert j) b) with hT'def
  have hidx : ∀ j : ℕ, j < Fintype.card W → p.support.idxOf (p.getVert j) = j := by
    intro j hj
    have hmem : p.getVert j ∈ p.support := p.getVert_mem_support j
    have hm : p.support.idxOf (p.getVert j) < Fintype.card W := by
      have h3 := List.idxOf_lt_length_of_mem hmem
      rwa [hsupplen] at h3
    have heq := p.getVert_support_idxOf hmem
    exact gv_inj _ _ hm hj heq
  have hidx_ne : ∀ w : W, G.Adj a w → p.support.idxOf w ≠ 0 := by
    intro w hwa h0
    have hmem : w ∈ p.support := hp_ham.mem_support w
    have heq := p.getVert_support_idxOf hmem
    rw [h0, gv0] at heq
    exact hwa.ne heq
  have hidx_ne' : ∀ w : W, G.Adj w b → p.support.idxOf w ≠ Fintype.card W - 1 := by
    intro w hwb h0
    have hmem : w ∈ p.support := hp_ham.mem_support w
    have heq := p.getVert_support_idxOf hmem
    rw [h0, gvL] at heq
    exact hwb.ne heq.symm
  have hcardS : S'.card = G.degree a := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, eq_comm]
    apply Finset.card_bij (fun w _ => p.support.idxOf w - 1)
    · intro w hw
      have hwa : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hw
      have hmem : w ∈ p.support := hp_ham.mem_support w
      have hjN : p.support.idxOf w < Fintype.card W := by
        have h3 := List.idxOf_lt_length_of_mem hmem
        rwa [hsupplen] at h3
      have hj0 := hidx_ne w hwa
      have hmemS : p.support.idxOf w - 1 ∈ S' := by
        rw [hS'def, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have h1 : p.support.idxOf w - 1 + 1 = p.support.idxOf w := by omega
        rw [h1]
        have heq := p.getVert_support_idxOf hmem
        rw [heq]
        exact hwa
      exact hmemS
    · intro w1 hw1 w2 hw2 h12
      have hwa1 := (SimpleGraph.mem_neighborFinset G a w1).mp hw1
      have hwa2 := (SimpleGraph.mem_neighborFinset G a w2).mp hw2
      have e12 : p.support.idxOf w1 = p.support.idxOf w2 := by
        have n1 := hidx_ne w1 hwa1
        have n2 := hidx_ne w2 hwa2
        omega
      have m1 := hp_ham.mem_support w1
      have m2 := hp_ham.mem_support w2
      have g1 := p.getVert_support_idxOf m1
      have g2 := p.getVert_support_idxOf m2
      rw [e12] at g1
      exact g1.symm.trans g2
    · intro k hk
      rw [hS'def, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkR, hkA⟩ := hk
      have hk1 : k + 1 < Fintype.card W := by omega
      refine ⟨p.getVert (k + 1),
        (SimpleGraph.mem_neighborFinset G a _).mpr hkA, ?_⟩
      have hkk := hidx (k + 1) hk1
      change p.support.idxOf (p.getVert (k + 1)) - 1 = k
      omega
  have hcardT : T.card = G.degree b := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, eq_comm]
    apply Finset.card_bij (fun w _ => p.support.idxOf w)
    · intro w hw
      have hwb : G.Adj w b :=
        ((SimpleGraph.mem_neighborFinset G b w).mp hw).symm
      have hmem : w ∈ p.support := hp_ham.mem_support w
      have hjN : p.support.idxOf w < Fintype.card W := by
        have h3 := List.idxOf_lt_length_of_mem hmem
        rwa [hsupplen] at h3
      have hjN1 := hidx_ne' w hwb
      have hmemT : p.support.idxOf w ∈ T := by
        rw [hT'def, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have heq := p.getVert_support_idxOf hmem
        rw [heq]
        exact hwb
      exact hmemT
    · intro w1 hw1 w2 hw2 h12
      have m1 := hp_ham.mem_support w1
      have m2 := hp_ham.mem_support w2
      have g1 := p.getVert_support_idxOf m1
      have g2 := p.getVert_support_idxOf m2
      rw [h12] at g1
      exact g1.symm.trans g2
    · intro k hk
      rw [hT'def, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkR, hkA⟩ := hk
      have hk1 : k < Fintype.card W := by omega
      refine ⟨p.getVert k, (SimpleGraph.mem_neighborFinset G b _).mpr hkA.symm, ?_⟩
      have hkk := hidx k hk1
      change p.support.idxOf (p.getVert k) = k
      omega
  have hsub : S' ∪ T ⊆ Finset.range (Fintype.card W - 1) :=
    Finset.union_subset
      (by simp [hS'def])
      (by simp [hT'def])
  have hle : (S' ∪ T).card ≤ Fintype.card W - 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hunion := Finset.card_union_add_card_inter S' T
  rw [hcardS, hcardT] at hunion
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
  have hsurj_f : Function.Surjective f := by
    intro w
    obtain ⟨t, ht_eq, ht_le⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp_ham.mem_support w)
    have htN : t < Fintype.card W := by omega
    by_cases ht : t ≤ k
    · refine ⟨⟨t, htN⟩, ?_⟩
      rw [hf_val, ite_eq_left ht]
      exact ht_eq
    · refine ⟨⟨k + 1 + (Fintype.card W - 1 - t), by omega⟩, ?_⟩
      rw [hf_val]
      have hnk : ¬ (k + 1 + (Fintype.card W - 1 - t)) ≤ k := by omega
      rw [ite_eq_right hnk]
      have hidx_eq : Fintype.card W - 1 - ((k + 1 + (Fintype.card W - 1 - t)) - (k + 1))
          = t := by omega
      rw [hidx_eq]
      exact ht_eq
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
  exact hamiltonian_of_cyclic G f hN hinj_f hsurj_f hadj_f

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
          obtain ⟨path, isPath, ham⟩ := transfer_hampath G _ p.tail
            hp.isHamiltonian_tail.isPath hp.isHamiltonian_tail allG
          exact ore_splice G path isPath ham hcard (by rw [← first]; exact hne.symm)
            (by rw [← first]; exact fun e => hnadj e.symm) (by rw [← first]; omega)
        rcases hq.isHamiltonian_tail.isPath.eq_snd_or_eq_penultimate_of_end_mem_edges used with
          a | a
        · exact along hq a
        · exact along hq.reverse (q.snd_reverse ▸ a)
      · have allG (e) (he : e ∈ q.edges) : e ∈ G.edgeSet :=
          (classify (q.edges_subset_edgeSet he)).resolve_right (fun eq => used (eq ▸ he))
        exact (hq.transfer (H := G) allG).isHamiltonian
  · exact SimpleGraph.IsHamiltonian.mono le_sup_left

private theorem ore_aux {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ (m : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj],
    3 ≤ Fintype.card W →
    (∀ u v : W, u ≠ v → ¬G.Adj u v → Fintype.card W ≤ G.degree u + G.degree v) →
    ((⊤ : SimpleGraph W).edgeFinset.filter (fun e => e ∉ G.edgeSet)).card ≤ m →
    G.IsHamiltonian := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard hdeg hmiss
    have hempty : (⊤ : SimpleGraph W).edgeFinset.filter (fun e => e ∉ G.edgeSet)
        = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcomp : ∀ u v : W, u ≠ v → G.Adj u v := by
      intro u v hne
      have heTop : s(u, v) ∈ (⊤ : SimpleGraph W).edgeFinset :=
        (SimpleGraph.mem_edgeFinset).mpr
          ((SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj u v).mpr hne))
      have hnotin : s(u, v) ∉ (⊤ : SimpleGraph W).edgeFinset.filter
          (fun e => e ∉ G.edgeSet) := by
        rw [hempty]; exact Finset.notMem_empty _
      rw [Finset.mem_filter] at hnotin
      push Not at hnotin
      have hG : s(u, v) ∈ G.edgeSet := hnotin heTop
      exact (SimpleGraph.mem_edgeSet G).mp hG
    exact hamiltonian_of_complete G hcard hcomp
  | succ m ih =>
    intro G _ hcard hdeg hmiss
    by_cases hcomp : ∀ u v : W, u ≠ v → G.Adj u v
    · exact hamiltonian_of_complete G hcard hcomp
    · push Not at hcomp
      obtain ⟨u, v, hne, hnadj⟩ := hcomp
      have hmem_top : s(u, v) ∈ (⊤ : SimpleGraph W).edgeFinset :=
        (SimpleGraph.mem_edgeFinset).mpr
          ((SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj u v).mpr hne))
      have hmem_notG : s(u, v) ∉ G.edgeSet := by
        intro hc
        exact hnadj ((SimpleGraph.mem_edgeSet G).mp hc)
      have hmem_F : s(u, v) ∈ (SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr
          ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨(Set.mem_singleton_iff).mpr rfl, hne⟩)
      have hmem_G' : s(u, v) ∈ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet := by
        rw [SimpleGraph.edgeSet_sup]
        exact Or.inr hmem_F
      have hsub : (⊤ : SimpleGraph W).edgeFinset.filter
            (fun e => e ∉ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet) ⊆
          (⊤ : SimpleGraph W).edgeFinset.filter (fun e => e ∉ G.edgeSet) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        obtain ⟨heT, heG'⟩ := he
        refine ⟨heT, ?_⟩
        intro heG
        have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
        exact heG' ((SimpleGraph.edgeSet_mono hle) heG)
      have h1mem : s(u, v) ∈ (⊤ : SimpleGraph W).edgeFinset.filter
          (fun e => e ∉ G.edgeSet) :=
        Finset.mem_filter.mpr ⟨hmem_top, hmem_notG⟩
      have h1not : s(u, v) ∉ (⊤ : SimpleGraph W).edgeFinset.filter
          (fun e => e ∉ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet) := by
        intro hcon
        have h2 := (Finset.mem_filter.mp hcon).2
        exact h2 hmem_G'
      have hne_set : (⊤ : SimpleGraph W).edgeFinset.filter
            (fun e => e ∉ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet) ≠
          (⊤ : SimpleGraph W).edgeFinset.filter (fun e => e ∉ G.edgeSet) := by
        intro hcon
        exact h1not (hcon ▸ h1mem)
      have hss : (⊤ : SimpleGraph W).edgeFinset.filter
            (fun e => e ∉ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet) ⊂
          (⊤ : SimpleGraph W).edgeFinset.filter (fun e => e ∉ G.edgeSet) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩
      have hlt := Finset.card_lt_card hss
      have hmiss' : ((⊤ : SimpleGraph W).edgeFinset.filter
          (fun e => e ∉ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet)).card
          ≤ m := by omega
      have hdeg' : ∀ u1 v1 : W, u1 ≠ v1 →
          ¬(G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u1 v1 →
          Fintype.card W ≤ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).degree u1 +
            (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).degree v1 := by
        intro u1 v1 hne1 hnadj1
        have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
        have hnG : ¬G.Adj u1 v1 := fun h =>
          hnadj1 ((SimpleGraph.mem_edgeSet _).mp
            ((SimpleGraph.edgeSet_mono hle) ((SimpleGraph.mem_edgeSet G).mpr h)))
        have hdo := hdeg u1 v1 hne1 hnG
        have hle_deg := Nat.add_le_add
          (SimpleGraph.degree_le_of_le (v := u1) hle)
          (SimpleGraph.degree_le_of_le (v := v1) hle)
        omega
      have hG'Ham := ih (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) hcard hdeg' hmiss'
      exact (G.isHamiltonian_sup_edge_iff_of_degree_sum hcard hne
        (hdeg u v hne hnadj)).mp hG'Ham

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
  exact ore_aux ((⊤ : SimpleGraph V).edgeFinset.filter (fun e => e ∉ G.edgeSet)).card
    G hcard hdeg le_rfl

end MathlibExt.Combinatorics.SimpleGraph.OreWanted
