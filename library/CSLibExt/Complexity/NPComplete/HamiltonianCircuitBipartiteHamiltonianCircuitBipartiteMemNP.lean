/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT for bipartite graphs belongs to NP

`hamiltonianCircuitBipartite_mem_NP` uses a cyclic vertex listing and a two-coloring as its
certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite

open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

section Helpers

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Edge := ℕ × ℕ
private abbrev Certificate := List ℕ × List Bool

private abbrev edgeOK (n : ℕ) (cs : List Bool) (e : Edge) : Prop :=
  e.1 < n ∧ e.2 < n ∧ cs.getD e.1 false ≠ cs.getD e.2 false

private abbrev edgeRel (es : List Edge) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

private theorem zip_chain {α : Type} {R : α → α → Prop} (l : List α) :
    (∀ e ∈ l.zip l.tail, R e.1 e.2) ↔ l.IsChain R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simpa [List.isChain_cons_cons] using and_congr Iff.rfl ih

private abbrev Good (i : HamiltonianCycleUndirectedInstance) (vs : List ℕ)
    (cs : List Bool) : Prop :=
  3 ≤ i.1 ∧ vs.length = i.1 ∧ cs.length = i.1 ∧ (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧
    i.2.Nodup ∧ (∀ e ∈ i.2, (e.2, e.1) ∉ i.2) ∧ (∀ e ∈ i.2, edgeOK i.1 cs e) ∧
    (vs ++ vs.take 1).IsChain (edgeRel i.2)

private def check (z : HamiltonianCycleUndirectedInstance × Certificate) : Bool :=
  decide (Good z.1 z.2.1 z.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw check := by
  unfold check Good edgeOK edgeRel
  simp only [← zip_chain, ← List.dedup_eq_self, ↓List.decide_forall_mem, ↓Bool.decide_and,
    ↓Bool.decide_or, ↓decide_not]
  fun_prop

private theorem edgeOK_ne {n : ℕ} {cs : List Bool} {e : Edge} (h : edgeOK n cs e) :
    e.1 ≠ e.2 := fun he => h.2.2 (by rw [he])

private theorem adj_iff {i : HamiltonianCycleUndirectedInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ edgeRel i.2 u.val v.val := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, edgeRel]

private theorem adj_of_edgeRel {i : HamiltonianCycleUndirectedInstance}
    {u v : Fin i.1} (hne : ∀ e ∈ i.2, e.1 ≠ e.2) (h : edgeRel i.2 u.val v.val) :
    (Graph i).Adj u v := by
  refine adj_iff.mpr ⟨?_, h⟩
  rintro rfl
  exact h.elim (fun he => hne _ he rfl) (fun he => hne _ he rfl)

private theorem bipartite_of_colors {i : HamiltonianCycleUndirectedInstance} {cs : List Bool}
    (hc : ∀ e ∈ i.2, edgeOK i.1 cs e) : (Graph i).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if cs.getD v.val false then 1 else 0) ?_⟩
  intro u v huv h
  have heq : cs.getD u.val false = cs.getD v.val false := by
    cases hu : cs.getD u.val false <;> cases hv : cs.getD v.val false <;> simp_all
  exact (adj_iff.mp huv).2.elim (fun he => (hc _ he).2.2 heq)
    (fun he => (hc _ he).2.2 heq.symm)

private theorem colors_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i) :
    ∃ cs : List Bool, cs.length = i.1 ∧ ∀ e ∈ i.2, edgeOK i.1 cs e := by
  obtain ⟨c⟩ := hw.2
  let cs := List.ofFn fun v : Fin i.1 => decide ((c v).val = 1)
  refine ⟨cs, List.length_ofFn, ?_⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv, huv, _⟩ := hw.1.2.2 _ he
  refine ⟨hu, hv, ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa [cs] using hu),
    List.getD_eq_getElem _ _ (by simpa [cs] using hv)]
  simp only [cs, List.getElem_ofFn]
  let a : Fin i.1 := ⟨u, hu⟩
  let b : Fin i.1 := ⟨v, hv⟩
  change decide ((c a).val = 1) ≠ decide ((c b).val = 1)
  have hne := c.valid (adj_iff.mpr ⟨fun h => huv (congrArg Fin.val h), Or.inl he⟩ :
    (Graph i).Adj a b)
  generalize c a = A at hne ⊢
  generalize c b = B at hne ⊢
  revert A B
  decide

private theorem hamiltonian_of_listing {i : HamiltonianCycleUndirectedInstance}
    {vs : List ℕ} (h₃ : 3 ≤ i.1) (hlen : vs.length = i.1)
    (hbound : ∀ v ∈ vs, v < i.1) (hnd : vs.Nodup)
    (hne : ∀ e ∈ i.2, e.1 ≠ e.2) (hch : (vs ++ vs.take 1).IsChain (edgeRel i.2)) :
    (Graph i).IsHamiltonian := by
  let f (v : ℕ) : Fin i.1 := ⟨v % i.1, Nat.mod_lt _ (by omega)⟩
  have hval : (vs.map f).map Fin.val = vs := by
    rw [List.map_map]
    calc
      _ = vs.map id := List.map_congr_left (fun v hv => Nat.mod_eq_of_lt (hbound _ hv))
      _ = vs := List.map_id _
  have hmaplen : (vs.map f).length = i.1 := by simpa using hlen
  have hmapnd : (vs.map f).Nodup := List.Nodup.of_map Fin.val (hval.symm ▸ hnd)
  have hcover : ∀ v : Fin i.1, v ∈ vs.map f := by
    classical
    have hcard : (vs.map f).toFinset.card = Fintype.card (Fin i.1) := by
      rw [List.toFinset_card_of_nodup hmapnd, hmaplen, Fintype.card_fin]
    intro v
    have hv : v ∈ (vs.map f).toFinset := by rw [Finset.eq_univ_of_card _ hcard]; simp
    simpa using hv
  have hch' : ((vs.map f) ++ (vs.map f).take 1).IsChain (Graph i).Adj := by
    refine List.IsChain.imp (R := fun a b : Fin i.1 => edgeRel i.2 a.val b.val)
      (fun _ _ h => adj_of_edgeRel hne h) ?_
    rw [← List.isChain_map, List.map_append, List.map_take, hval]
    exact hch
  generalize vs.map f = fs at hmaplen hmapnd hcover hch'
  cases fs with
  | nil => simp at hmaplen; omega
  | cons a l =>
    have hperm : (l ++ [a]).Perm (a :: l) := by simp
    refine SimpleGraph.IsHamiltonian.of_cyclic_list _ ((a :: l) ++ [a]) (by simp)
      (by simp) ?_ (by simpa using hperm.nodup_iff.mpr hmapnd)
      (fun v => by simpa using hperm.mem_iff.mpr (hcover v))
      (by simpa using h₃.trans_eq hmaplen.symm)
    simpa using hch'

private theorem good_sound {i : HamiltonianCycleUndirectedInstance} {vs : List ℕ}
    {cs : List Bool} (h : Good i vs cs) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨h₃, hlen, _, hb, hd, hed, hrev, hc, hch⟩ := h
  have hn : ∀ e ∈ i.2, e.1 ≠ e.2 := fun e he => edgeOK_ne (hc e he)
  refine ⟨⟨⟨by omega, hed, fun e he => ?_⟩, bipartite_of_colors hc⟩,
    h₃, hamiltonian_of_listing h₃ hlen hb hd hn hch⟩
  exact ⟨(hc e he).1, (hc e he).2.1, hn e he, hrev e he⟩

private theorem listing_complete {i : HamiltonianCycleUndirectedInstance}
    (h₃ : 3 ≤ i.1) (hh : (Graph i).IsHamiltonian) :
    ∃ vs : List ℕ, vs.length = i.1 ∧ (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧
      (vs ++ vs.take 1).IsChain (edgeRel i.2) := by
  obtain ⟨v, p, hp⟩ := hh (by simp; omega)
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    have hnd := hp.isHamiltonian_tail.isPath.support_nodup
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil,
      SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
    have hlen : q.support.length = i.1 := by
      rw [SimpleGraph.Walk.length_support]
      simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
    refine ⟨q.support.map Fin.val, by simpa using hlen, ?_,
      hnd.map Fin.val_injective, ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ j _ rfl
      exact j.isLt
    · rw [← List.map_take, ← List.map_append, List.isChain_map]
      refine List.IsChain.imp (R := (Graph i).Adj) (fun _ _ hab => (adj_iff.mp hab).2) ?_
      rw [List.isChain_append]
      refine ⟨q.isChain_adj_support, ?_, ?_⟩
      · cases q.support <;> simp
      · intro a ha b hb
        have ha' : a = v := by
          simpa [List.getLast?_eq_some_getLast, q.support_ne_nil] using ha.symm
        have hb' : b = q.support.head q.support_ne_nil := by
          rw [List.head?_take, ite_eq_right (by decide : ¬ (1 : ℕ) = 0),
            List.head?_eq_some_head q.support_ne_nil] at hb
          exact (Option.some.inj hb).symm
        subst a b
        simpa using h

private theorem subset_endpoints {es : List Edge} {vs : List ℕ}
    (h : (vs ++ vs.take 1).IsChain (edgeRel es)) :
    vs ⊆ es.flatMap (fun e => [e.1, e.2]) := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hs : j + 1 < (vs ++ vs.take 1).length := by
    simp only [List.length_append, List.length_take]
    omega
  have he := List.isChain_iff_getElem.mp h j hs
  rw [List.getElem_append_left hj] at he
  rcases he with he | he
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

private theorem cert_length {i : HamiltonianCycleUndirectedInstance}
    {vs : List ℕ} {cs : List Bool} (hg : Good i vs cs) :
    (bitEncode (vs, cs)).length ≤ 32 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨_, hvs, hcs, hb, hd, _, _, _, he⟩ := hg
  have hn : i.1 ≤ 2 * i.2.length := by
    simpa [hvs, List.length_flatMap, Nat.mul_comm] using
      hd.length_le_of_subset (subset_endpoints he)
  have hE := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
  have hn' := hn.trans (Nat.mul_le_mul_left 2 hE)
  have hvs' := bounded_nat_list_encode_length_le vs i.1 hvs.le hb
  rw [PolyRaw.length_encode_prod, length_bitEncode_bits, hcs]
  nlinarith [Nat.mul_le_mul hn' hn']

private theorem membership : hamiltonianCircuitBipartiteDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_bool))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool))
    ?_ polyCheck ?_ (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitBipartiteDec, hx]
  · intro i c h
    exact good_sound (of_decide_eq_true h)
  · rintro i ⟨hw, h₃, hh⟩
    obtain ⟨vs, hv, hb, hd, hch⟩ := listing_complete h₃ hh
    obtain ⟨cs, hc, he⟩ := colors_complete hw
    have hg : Good i vs cs := ⟨h₃, hv, hc, hb, hd, hw.1.2.1,
      fun e h => (hw.1.2.2 e h).2.2.2, he, hch⟩
    exact ⟨(vs, cs), decide_eq_true hg, by simpa using cert_length hg⟩

end Helpers

/-- **HAMILTONIAN CIRCUIT for bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitBipartite_mem_NP :
    hamiltonianCircuitBipartiteDec ∈ Cslib.Complexity.NP
    := by exact membership

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
