/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Combinatorics.SimpleGraph.BondyChvatal
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# Hamilton paths with prescribed endpoints

A degree-two auxiliary vertex marks the endpoints in a dense side. Its degree-sum closure
contains a clique on the original vertices; removing the marker from a spanning cycle of the
original auxiliary graph gives the desired path.
-/

namespace SimpleGraph
open Finset
variable {V : Type*}

private def pinRel (G : SimpleGraph V) (a b : V) : Option V → Option V → Prop
  | some x, some y => G.Adj x y
  | some x, none | none, some x => x = a ∨ x = b
  | none, none => False

private def pin (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj := pinRel G a b
  symm.symm x y h := by cases x <;> cases y <;> first | exact h | exact G.symm.symm _ _ h
  loopless.irrefl x := by cases x <;> first | exact id | exact G.loopless.irrefl _

private theorem some_list (l : List (Option V)) (h : none ∉ l) :
    ∃ t : List V, t.map some = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := ih (fun hn ↦ h (List.mem_cons_of_mem _ hn))
    cases x with
    | none => exact (h (List.mem_cons_self ..)).elim
    | some x => exact ⟨x :: t, by simp [ht]⟩

private theorem path_of_pin_cycle [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (hc : (pin G a b).IsHamiltonian) : ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hv : Nonempty V := ⟨a⟩
  obtain ⟨c, h⟩ := hc.exists_isHamiltonianCycle none
  have h₃ := h.isCycle.three_le_length
  have ht : ¬ c.tail.Nil := Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_tail]; omega)
  let q := c.tail.dropLast
  have hq : q.IsPath := h.isCycle.isPath_tail.dropLast
  have hsupport : q.support ++ [none] = c.tail.support := Walk.support_dropLast_concat ht
  have hend : none ∉ q.support := by
    have hn := h.isCycle.isPath_tail.support_nodup
    rw [← hsupport, List.nodup_append] at hn
    exact fun hx ↦ hn.2.2 _ hx _ (List.mem_singleton_self none) rfl
  obtain ⟨l, hl⟩ := some_list q.support hend
  have hn : l ≠ [] := by rintro rfl; exact q.support_ne_nil hl.symm
  have chain : l.IsChain G.Adj := by
    have hz := q.isChain_adj_support
    rw [← hl, List.isChain_map] at hz
    exact hz
  let p := Walk.ofSupport l hn chain
  have hp : p.IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_ofSupport]
    have hz := hq.support_nodup
    rw [← hl] at hz
    exact hz.of_map _
  have hham : p.IsHamiltonian := by
    apply hp.isHamiltonian_of_mem
    intro v
    have hz := h.isHamiltonian_tail.mem_support (some v)
    rw [← hsupport, ← hl] at hz
    simpa [p] using hz
  have hfirst : some (l.head hn) = c.snd := by simpa only [← hl, List.head_map] using q.head_support
  have hlast : some (l.getLast hn) = c.tail.penultimate := by
    simpa only [← hl, List.getLast_map] using q.getLast_support
  have hsa : l.head hn = a ∨ l.head hn = b := by
    change (pin G a b).Adj none (some (l.head hn))
    rw [hfirst]
    exact c.adj_snd h.isCycle.not_nil
  have hsb : l.getLast hn = a ∨ l.getLast hn = b := by
    change (pin G a b).Adj (some (l.getLast hn)) none
    rw [hlast]
    exact c.tail.adj_penultimate ht
  have hiff : l.head hn ≠ l.getLast hn := by
    intro eq
    have hnil := hp.nil_iff_eq.mpr eq
    have hz := hham.length_add_one_eq
    have hcard : 1 < Fintype.card V :=
      Fintype.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne a b hab)
    have hlen := Walk.length_eq_zero_iff.mpr hnil
    omega
  rcases hsa with ha | hb <;> rcases hsb with ha' | hb'
  · exact (hiff (ha.trans ha'.symm)).elim
  · exact ⟨p.copy ha hb', hham.copy ha hb'⟩
  · exact ⟨p.reverse.copy ha' hb, hham.reverse.copy ha' hb⟩
  · exact (hiff (hb.trans hb'.symm)).elim


private theorem clique_with_connector {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph (Option V)) {a b : V} (hab : a ≠ b) (ha : C.Adj none (some a))
    (hb : C.Adj (some b) none)
    (hcl : ∀ x y : V, x ≠ y → C.Adj (some x) (some y)) : C.IsHamiltonian := by
  classical
  let M := ((univ.erase a).erase b).toList
  let L := (a :: M) ++ [b]
  have hna : a ∉ M := by simp [M]
  have hnb : b ∉ M := by simp [M]
  have hnd : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨hna, Finset.nodup_toList _⟩, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    have he := List.mem_singleton.mp hy
    subst y
    subst x
    exact (List.mem_cons.mp hx).elim hab.symm hnb
  have hmem (v : V) : v ∈ L := by by_cases h : v = a <;> by_cases h' : v = b <;> simp [L, M, h, h']
  let P := L.map some
  have hp : P.IsChain C.Adj := (List.isChain_map _).mpr (hnd.imp fun {_ _} h ↦ hcl _ _ h).isChain
  have hpn : P.Nodup := hnd.map (Option.some_injective V)
  have headP : P.head? = some (some a) := by simp [P, L]
  have lastP : P.getLast? = some (some b) := by
    change (((a :: M) ++ [b]).map some).getLast? = _
    rw [List.map_append]
    exact List.getLast?_concat
  have hnP : P ≠ [] := by intro eq; simp [eq] at headP
  have hnil : (none : Option V) ∉ P := by simp [P]
  have h₁ : (none :: P).IsChain C.Adj := by simpa only [List.isChain_cons, headP, Option.mem_def,
    Option.some.injEq, forall_eq', hp, and_true] using ha
  have h₂ : ((none :: P) ++ [none]).IsChain C.Adj := by
    apply h₁.append (List.isChain_singleton _)
    intro x hx y hy
    have hx' : some b = x := by simpa [List.getLast?_cons_of_ne_nil hnP, lastP] using hx
    have hy' : none = y := by simpa using hy
    simpa only [← hx', ← hy'] using hb
  apply IsHamiltonian.of_cyclic_list C ((none :: P) ++ [none]) (by simp) (by simp) h₂
  · change (P ++ [none]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hpn, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    exact hnil ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)
  · intro v
    cases v with
    | none => simp
    | some x => simp [P, hmem]
  · have hl : 2 ≤ P.length := by simp [P, L]
    simp
    omega


/-- A graph is Hamilton-connected if each core vertex has degree at least `(|V|+1)/2`,
the core itself has strict majority, and the minimum degree exceeds the number of vertices
outside the core by at least two. -/
public theorem exists_hamiltonian_path_of_dense_core [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Finset V) (hK : Fintype.card V + 1 ≤ 2 * K.card)
    (hhigh : ∀ v ∈ K, Fintype.card V + 1 ≤ 2 * G.degree v)
    (hmin : ∀ v, Kᶜ.card + 2 ≤ G.degree v) {a b : V} (hab : a ≠ b) :
    ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let H := pin G a b
  let C := H.bondyChvatalClosure
  have hinc : H ≤ C := (bondyChvatalClosure_isLeast H).1.1
  have hclosed : ∀ T, ¬ BondyChvatalStep C T := (bondyChvatalClosure_isLeast H).1.2
  have close {x y : V} (hne : x ≠ y)
      (hsum : Fintype.card V + 1 ≤ C.degree (some x) + C.degree (some y)) :
      C.Adj (some x) (some y) := by
    by_contra hnon
    apply hclosed (C ⊔ edge (some x) (some y))
    refine ⟨_, _, (fun h ↦ hne (Option.some.inj h)), hnon, ?_, rfl⟩
    simpa only [Fintype.card_option, C.ncard_neighborSet] using hsum
  have memdeg (D : Finset V) (v : V) (h : ∀ x ∈ D, C.Adj (some v) (some x)) :
      D.card ≤ C.degree (some v) := by
    have hsub : D.map Function.Embedding.some ⊆ C.neighborFinset (some v) := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
      exact (C.mem_neighborFinset _ _).mpr (h z hz)
    simpa only [card_map, card_neighborFinset_eq_degree] using card_le_card hsub
  have base (v : V) : G.degree v ≤ C.degree (some v) := by
    rw [← G.card_neighborFinset_eq_degree]
    apply memdeg
    intro x hx
    exact hinc (show H.Adj (some v) (some x) from (G.mem_neighborFinset v x).mp hx)
  have hh {v w : V} (hv : v ∈ K) (hw : w ∈ K) (hne : v ≠ w) : C.Adj (some v) (some w) := by
    apply close hne
    have hv' := hhigh v hv
    have hw' := hhigh w hw
    have dv := base v
    have dw := base w
    omega
  have large {v : V} (hv : v ∈ K) {w : V} (hne : v ≠ w) : C.Adj (some v) (some w) := by
    apply close hne
    have h₁ := memdeg (K.erase v) v (fun x hx ↦ hh hv (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm)
    have hs := card_erase_add_one hv
    have h₂ := (hmin w).trans (base w)
    have ht := card_add_card_compl K
    omega
  have low {v : V} (hv : v ∉ K) : K.card ≤ C.degree (some v) :=
    memdeg K v (fun x hx ↦ (large hx (fun (e : x = v) ↦ hv (e ▸ hx))).symm)
  have full (v w : V) (hne : v ≠ w) : C.Adj (some v) (some w) := by
    by_cases hv : v ∈ K
    · exact large hv hne
    by_cases hw : w ∈ K
    · exact (large hw hne.symm).symm
    · exact close hne ((by omega : Fintype.card V + 1 ≤ K.card + K.card).trans
        (Nat.add_le_add (low hv) (low hw)))
  have ha : H.Adj none (some a) := Or.inl rfl
  have hb : H.Adj (some b) none := Or.inr rfl
  have hC := clique_with_connector C hab (hinc ha) (hinc hb) full
  have hcard : 1 < Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne a b hab)
  exact path_of_pin_cycle G hab ((isHamiltonian_iff_bondyChvatalClosure H
    (by rw [Fintype.card_option]; omega)).mpr hC)

/-- A finite graph of order `m ≥ 3` and minimum degree at least `m/2+1` has a Hamilton path
between any two distinct prescribed vertices.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 3.5)][draganic2025cyclic]. -/
public theorem exists_hamiltonian_path_of_half_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 3 ≤ Fintype.card V)
    (hd : ∀ v, Fintype.card V + 2 ≤ 2 * G.degree v)
    {a b : V} (hab : a ≠ b) : ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply G.exists_hamiltonian_path_of_dense_core univ _ _ _ hab
  · rw [card_univ]
    omega
  · intro v _
    have h := hd v
    omega
  · intro v
    simp only [compl_univ, card_empty, Nat.zero_add]
    have h := hd v
    omega

end SimpleGraph
