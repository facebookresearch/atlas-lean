/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/570.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Cycle versus graph Ramsey numbers

For a fixed cycle of length `k ≥ 3`, the Ramsey number against any sufficiently large
`m`-edge graph without isolated vertices is at most `2 * m + (k - 1) / 2`.
-/

open Finset SimpleGraph

namespace SimpleGraph.CycleRamseySize

/-! ## Sparse neighbourhoods in graphs avoiding a fixed cycle -/

section

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

open Classical in
/-- Number of neighbours of `x` inside `S`. -/
noncomputable def dg (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := #{y ∈ S | G.Adj x y}

open Classical in
lemma dg_mono {S T : Finset V} (h : S ⊆ T) (x : V) : dg G S x ≤ dg G T x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Closing a path of length `k - 2` through an outside vertex. -/
lemma cycle_of_path (hk : 3 ≤ k) {x y v : V} (p : G.Walk x y) (hp : p.IsPath)
    (hl : p.length = k - 2) (hv : v ∉ p.support) (hx : G.Adj v x) (hy : G.Adj y v) :
    cycleGraph k ⊑ G := by
  classical
  rw [cycleGraph_isContained_iff (by omega)]
  refine ⟨v, Walk.cons hx (p.concat hy), ?_, by simp; omega⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp.concat hv hy, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact hv (p.fst_mem_support_of_mem_edges h)
  · rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hy.ne rfl
    · have := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp)
      omega

/-- Greedy paths in a set of large minimum degree, avoiding a small set. -/
lemma exists_path {S : Finset V} {D : ℕ} (hS : ∀ x ∈ S, D ≤ dg G S x) :
    ∀ (l : ℕ) (F : Finset V) (x : V), x ∈ S → x ∉ F → l + #F ≤ D →
      ∃ y, ∃ p : G.Walk x y, p.IsPath ∧ p.length = l ∧ ∀ z ∈ p.support, z ∈ S ∧ z ∉ F := by
  classical
  intro l
  induction l with
  | zero => exact fun F x hx hF _ => ⟨x, Walk.nil, by simp, rfl, by simp [hx, hF]⟩
  | succ l ih =>
    intro F x hx hF hD
    obtain ⟨z, hz, hzF⟩ : ∃ z ∈ ({y ∈ S | G.Adj x y} : Finset V), z ∉ F := by
      by_contra! h
      have := Finset.card_le_card (show ({y ∈ S | G.Adj x y} : Finset V) ⊆ F from h)
      have := hS x hx
      unfold dg at this
      omega
    obtain ⟨hzS, hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨y, p, hp, hpl, hps⟩ := ih (insert x F) z hzS (by simp [hzF, hxz.ne.symm])
      (by have := Finset.card_insert_le x F; omega)
    refine ⟨y, Walk.cons hxz p, ?_, by simp [hpl], ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨hp, fun h => (hps x h).2 (Finset.mem_insert_self x F)⟩
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨hx, hF⟩
      · exact ⟨(hps w hw).1, fun h => (hps w hw).2 (Finset.mem_insert_of_mem h)⟩

/-- Every nonempty subset of `A` has a vertex with fewer than `D` neighbours in it. -/
def Sp (G : SimpleGraph V) (D : ℕ) (A : Finset V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∃ x ∈ S, dg G S x < D

open Classical in
lemma Sp.mono {D : ℕ} {A B : Finset V} (h : Sp G D A) (hB : B ⊆ A) : Sp G D B :=
  fun S hS => h S (hS.trans hB)

lemma sp_nbhd (hk : 3 ≤ k) (hG : ¬ cycleGraph k ⊑ G) {v : V} {A : Finset V}
    (hA : ∀ x ∈ A, G.Adj v x) : Sp G k A := by
  classical
  intro S hSA ⟨x, hx⟩
  by_contra! h
  obtain ⟨y, p, hp, hpl, hps⟩ := exists_path h (k - 2) ∅ x hx (by simp) (by simp)
  refine hG (cycle_of_path hk p hp hpl (fun hv => ?_) (hA x (hSA hx))
    (hA y (hSA (hps y p.end_mem_support).1)).symm)
  exact (hA v (hSA (hps v hv).1)).ne rfl

lemma sp_second (hk : 5 ≤ k) (hG : ¬ cycleGraph k ⊑ G) {v : V} {A : Finset V} (p : V → V)
    (hvA : v ∉ A) (h1 : ∀ x ∈ A, G.Adj v (p x)) (h2 : ∀ x ∈ A, G.Adj (p x) x)
    (h3 : ∀ x ∈ A, p x ∉ A) : Sp G k A := by
  classical
  intro S hSA ⟨x₀, hx₀⟩
  by_contra! h
  -- a path of length `k - 4` inside `S` has ends with equal parents
  have key : ∀ x y (q : G.Walk x y), q.IsPath → q.length = k - 4 → (∀ z ∈ q.support, z ∈ S) →
      p x = p y := by
    intro x y q hq hql hqs
    by_contra hne
    have hx := hSA (hqs x q.start_mem_support)
    have hy := hSA (hqs y q.end_mem_support)
    have hs : ∀ z ∈ A, p z ∉ q.support := fun z hz hz' => h3 z hz (hSA (hqs _ hz'))
    have hq' : (q.concat (h2 y hy).symm).IsPath := hq.concat (hs y hy) _
    have hs' : p x ∉ (q.concat (h2 y hy).symm).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h | h)
      exacts [hs x hx h, hne h]
    refine hG (cycle_of_path (by omega) (Walk.cons (h2 x hx) (q.concat (h2 y hy).symm))
      ((Walk.cons_isPath_iff _ _).mpr ⟨hq', hs'⟩) (by simp; omega) ?_ (h1 x hx) (h1 y hy).symm)
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h | h)
    · exact (h1 x hx).ne h
    · exact hvA (hSA (hqs v h))
    · exact (h1 y hy).ne h
  -- vertices of `S` with a common neighbour in `S` have equal parents
  have key2 : ∀ u ∈ S, ∀ x ∈ S, ∀ z ∈ S, G.Adj u x → G.Adj u z → p x = p z := by
    intro u hu x hx z hz hux huz
    obtain ⟨w, q, hq, hql, hqs⟩ := exists_path h (k - 5) {x, z} u hu
      (by simp [hux.ne, huz.ne]) (by have := Finset.card_le_two (a := x) (b := z); omega)
    have step : ∀ y ∈ S, G.Adj u y → y ∉ q.support → p y = p w := by
      intro y hy huy hyq
      refine key y w (Walk.cons huy.symm q) ((Walk.cons_isPath_iff _ _).mpr ⟨hq, hyq⟩)
        (by simp; omega) fun a ha => ?_
      rw [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      exacts [hy, (hqs a ha).1]
    rw [step x hx hux fun h => (hqs x h).2 (by simp), step z hz huz fun h => (hqs z h).2 (by simp)]
  obtain ⟨y, q, hq, hql, hqs⟩ := exists_path h (k - 2) ∅ x₀ hx₀ (by simp) (by simp)
  have hmem (i : ℕ) : q.getVert i ∈ S := (hqs _ (q.getVert_mem_support i)).1
  have e1 : p x₀ = p (q.getVert (k - 4)) := by
    refine key _ _ (q.take (k - 4)) (hq.take _) (by simp [hql]; omega) fun z hz => ?_
    exact (hqs z ((q.isSubwalk_take _).support_subset hz)).1
  have e2 : p (q.getVert (k - 4)) = p y := by
    have a1 := q.adj_getVert_succ (i := k - 4) (by omega)
    have a2 := q.adj_getVert_succ (i := k - 4 + 1) (by omega)
    have hy : q.getVert (k - 4 + 1 + 1) = y := by
      rw [show k - 4 + 1 + 1 = q.length by omega]; exact q.getVert_length
    rw [hy] at a2
    exact key2 _ (hmem _) _ (hmem _) _ (hqs y q.end_mem_support).1 a1.symm a2
  have hx₀A := hSA hx₀
  refine hG (cycle_of_path (v := p x₀) (by omega) q hq hql
    (fun hv => h3 x₀ hx₀A (hSA (hqs _ hv).1)) (h2 x₀ hx₀A) ?_)
  rw [e1, e2]
  exact (h2 y (hSA (hqs y q.end_mem_support).1)).symm

/-! ### Consequences of sparseness -/

open Classical in
lemma dg_eq_sum (S : Finset V) (x : V) : dg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  rw [dg, Finset.card_filter]

open Classical in
lemma dg_insert_le (S : Finset V) (a x : V) :
    dg G (insert a S) x ≤ dg G S x + if G.Adj x a then 1 else 0 := by
  unfold dg
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_le _ _
  · exact le_rfl

open Classical in
lemma Sp.sum_le {D : ℕ} {A : Finset V} (h : Sp G D A) : ∑ x ∈ A, dg G A x ≤ 2 * D * #A := by
  induction hn : #A generalizing A with
  | zero => simp [Finset.card_eq_zero.mp hn]
  | succ n ih =>
    obtain ⟨a, ha, had⟩ := h A Finset.Subset.rfl (Finset.card_pos.mp (by omega))
    have h1 := ih (h.mono (Finset.erase_subset a A)) (by rw [Finset.card_erase_of_mem ha]; omega)
    have h2 : ∀ x, dg G A x ≤ dg G (A.erase a) x + if G.Adj x a then 1 else 0 := by
      intro x
      have := dg_insert_le (G := G) (A.erase a) a x
      rwa [Finset.insert_erase ha] at this
    have h3 : ∑ x ∈ A.erase a, (if G.Adj x a then 1 else 0) ≤ dg G A a := by
      rw [dg_eq_sum]
      refine (Finset.sum_le_sum_of_subset (Finset.erase_subset a A)).trans (Finset.sum_le_sum ?_)
      intro x _
      simp only [G.adj_comm a x, le_refl]
    calc ∑ x ∈ A, dg G A x = dg G A a + ∑ x ∈ A.erase a, dg G A x :=
          (Finset.add_sum_erase A _ ha).symm
      _ ≤ dg G A a + ∑ x ∈ A.erase a, (dg G (A.erase a) x + if G.Adj x a then 1 else 0) := by
          gcongr with x; exact h2 x
      _ ≤ dg G A a + (2 * D * n + dg G A a) := by
          rw [Finset.sum_add_distrib]; gcongr
      _ ≤ 2 * D * (n + 1) := by nlinarith

open Classical in
/-- The vertices of small degree inside a sparse set. -/
noncomputable def low (G : SimpleGraph V) (C : ℕ) (A : Finset V) : Finset V :=
  {x ∈ A | dg G A x < C}

open Classical in
lemma low_subset (C : ℕ) (A : Finset V) : low G C A ⊆ A := Finset.filter_subset _ _

open Classical in
lemma low_dg {C : ℕ} {A : Finset V} {x : V} (hx : x ∈ low G C A) : dg G (low G C A) x < C :=
  (dg_mono (low_subset C A) x).trans_lt (Finset.mem_filter.mp hx).2

lemma Sp.low_card {D C : ℕ} {A : Finset V} (h : Sp G D A) :
    C * #A ≤ C * #(low G C A) + 2 * D * #A := by
  classical
  have h1 := h.sum_le
  have h2 : C * #(A \ low G C A) ≤ ∑ x ∈ A, dg G A x := by
    calc C * #(A \ low G C A) = ∑ _x ∈ A \ low G C A, C := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ A \ low G C A, dg G A x := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
          by_contra! hlt
          exact hx2 (Finset.mem_filter.mpr ⟨hx1, hlt⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have h3 := Finset.card_sdiff_add_card_eq_card (low_subset (G := G) C A)
  calc C * #A = C * #(A \ low G C A) + C * #(low G C A) := by rw [← h3]; ring
    _ ≤ _ := by omega

def Indep (G : SimpleGraph V) (I : Finset V) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

/-- If every vertex in `A` has fewer than `C` neighbours in `A`, then `A` contains an
independent set `I` with `#A ≤ C * #I`. -/
lemma exists_indep {C : ℕ} {A : Finset V} (h : ∀ x ∈ A, dg G A x < C) :
    ∃ I ⊆ A, Indep G I ∧ #A ≤ C * #I := by
  classical
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih => ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, by simp, by simp [Indep], by rw [← hn]; simp⟩
  let B := ({y ∈ A | ¬ G.Adj a y} : Finset V).erase a
  have hBA : B ⊆ A := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hBc : #A ≤ #B + C := by
    have h1 := h a ha
    have h2 := Finset.card_filter_add_card_filter_not (s := A) (fun y => G.Adj a y)
    have h3 : #({y ∈ A | ¬ G.Adj a y} : Finset V) = #B + 1 :=
      (Finset.card_erase_add_one (by simp [ha])).symm
    unfold dg at h1
    omega
  have haB : a ∉ B := by simp [B]
  have hlt : #B < n := hn ▸ Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hBA).mpr ⟨a, ha, haB⟩)
  obtain ⟨I, hI, hI1, hI2⟩ := ih #B hlt (fun x hx => (dg_mono hBA x).trans_lt (h x (hBA hx))) rfl
  have haI : a ∉ I := fun h => haB (hI h)
  refine ⟨insert a I, Finset.insert_subset ha (hI.trans hBA), ?_, ?_⟩
  · have hna : ∀ y ∈ I, ¬ G.Adj a y := fun y hy =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hI hy))).2
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx' | hx' <;>
      rcases Finset.mem_insert.mp hy with hy' | hy'
    · exact hxy.ne (hx'.trans hy'.symm)
    · exact hna y hy' (hx' ▸ hxy)
    · exact hna x hx' (hy' ▸ hxy.symm)
    · exact hI1 x hx' y hy' hxy
  · rw [Finset.card_insert_of_notMem haI, mul_add, mul_one]
    omega

lemma Sp.exists_indep {D : ℕ} (hD : 0 < D) {A : Finset V} (h : Sp G D A) :
    ∃ I ⊆ A, Indep G I ∧ #A ≤ 8 * D * #I := by
  classical
  obtain ⟨I, hI, hI1, hI2⟩ := CycleRamseySize.exists_indep (G := G) (C := 4 * D)
    (A := low G (4 * D) A) fun x hx => low_dg hx
  refine ⟨I, hI.trans (low_subset _ _), hI1, ?_⟩
  have h1 := h.low_card (C := 4 * D)
  have h2 : 2 * D * #A ≤ 2 * D * (2 * #(low G (4 * D) A)) := by nlinarith
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
  nlinarith

open Classical in
/-- The part of the second neighbourhood of `v` inside `U`. -/
noncomputable def second (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  {y ∈ U | y ≠ v ∧ ¬ G.Adj v y ∧ ∃ x ∈ U, G.Adj v x ∧ G.Adj x y}

lemma sp_second' (hk : 5 ≤ k) (hG : ¬ cycleGraph k ⊑ G) (U : Finset V) (v : V) :
    Sp G k (second G U v) := by
  classical
  have h : ∀ y ∈ second G U v, ∃ x, G.Adj v x ∧ G.Adj x y := fun y hy => by
    obtain ⟨-, -, -, x, -, h⟩ := Finset.mem_filter.mp hy
    exact ⟨x, h⟩
  have : Nonempty V := ⟨v⟩
  choose! p hp using h
  refine sp_second hk hG p (fun hv => (Finset.mem_filter.mp hv).2.1 rfl) (fun x hx => (hp x hx).1)
    (fun x hx => (hp x hx).2) fun x hx hx' => (Finset.mem_filter.mp hx').2.2.1 (hp x hx).1

/-- **Sparse regime.** After deleting few vertices there is an independent set much larger than
the maximum degree. -/
lemma sparse_regime (hk : 5 ≤ k) (C : ℕ) : ∃ K : ℕ, ∀ (V : Type) (G : SimpleGraph V),
    ¬ cycleGraph k ⊑ G → ∀ (Δ : ℕ) (U : Finset V), (∀ x ∈ U, dg G U x ≤ Δ) →
      ∃ U' ⊆ U, ∃ Δ' : ℕ, ∃ I ⊆ U', #U ≤ #U' + K * Δ ∧ (∀ x ∈ U', dg G U' x ≤ Δ') ∧
        Indep G I ∧ C * Δ' ≤ #I := by
  classical
  set K₁ := 8 * k * C + 2 with hK₁
  set J := 16 * k * C with hJ
  refine ⟨2 * J * K₁, fun V G hG Δ => ?_⟩
  induction Δ using Nat.strong_induction_on with
  | _ Δ ih => ?_
  intro U hU
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact ⟨U, Finset.Subset.rfl, 0, ∅, by simp, by simp, hU, by simp [Indep], by simp⟩
  have good : ∀ Y ⊆ U, Indep G Y → C * Δ ≤ #Y → ∃ U' ⊆ U, ∃ Δ' : ℕ, ∃ I ⊆ U',
      #U ≤ #U' + 2 * J * K₁ * Δ ∧ (∀ x ∈ U', dg G U' x ≤ Δ') ∧ Indep G I ∧ C * Δ' ≤ #I :=
    fun Y hY hYI hYc => ⟨U, Finset.Subset.rfl, Δ, Y, hY, by omega, hU, hYI, hYc⟩
  by_contra hcon
  have main : ∀ j ≤ J, ∃ I U₁, I ⊆ U ∧ U₁ ⊆ U ∧ Indep G I ∧ Disjoint I U₁ ∧
      (∀ x ∈ I, ∀ y ∈ U₁, ¬ G.Adj x y) ∧ j * Δ ≤ 16 * k * #I ∧ #U ≤ #U₁ + j * (K₁ * Δ) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨∅, U, by simp, Finset.Subset.rfl, by simp [Indep], by simp, by simp,
        by simp, by simp⟩
    | succ j ihj =>
      intro hj
      obtain ⟨I, U₁, hI, hU₁, hI1, hd, hIU, hIc, hUc⟩ := ihj (by omega)
      by_cases hall : ∀ x ∈ U₁, dg G U₁ x ≤ Δ / 2
      · obtain ⟨U', hU', Δ', I', hI', h1, h2, h3, h4⟩ := ih (Δ / 2) (by omega) U₁ hall
        refine absurd ⟨U', hU'.trans hU₁, Δ', I', hI', ?_, h2, h3, h4⟩ hcon
        have h5 : j * (K₁ * Δ) ≤ J * (K₁ * Δ) := Nat.mul_le_mul_right _ (by omega)
        have h6 : 2 * J * K₁ * (Δ / 2) ≤ J * (K₁ * Δ) := by
          calc 2 * J * K₁ * (Δ / 2) = J * (K₁ * (2 * (Δ / 2))) := by ring
            _ ≤ _ := by gcongr; omega
        calc #U ≤ #U₁ + j * (K₁ * Δ) := hUc
          _ ≤ #U' + 2 * J * K₁ * (Δ / 2) + J * (K₁ * Δ) := by omega
          _ ≤ #U' + J * (K₁ * Δ) + J * (K₁ * Δ) := by omega
          _ = _ := by ring
      · push Not at hall
        obtain ⟨v, hv, hvd⟩ := hall
        set X : Finset V := {x ∈ U₁ | G.Adj v x} with hX
        have hXc : #X = dg G U₁ v := rfl
        have hXΔ : #X ≤ Δ := hXc ▸ (dg_mono hU₁ v).trans (hU v (hU₁ hv))
        set Y := second G U₁ v with hY
        have hYU : Y ⊆ U₁ := Finset.filter_subset _ _
        obtain ⟨IY, hIY, hIY1, hIY2⟩ := (sp_second' hk hG U₁ v).exists_indep (by omega)
        obtain ⟨IX, hIX, hIX1, hIX2⟩ := (sp_nbhd (by omega) hG (v := v) (A := X)
          fun x hx => (Finset.mem_filter.mp hx).2).exists_indep (by omega)
        have hYs : #IY < C * Δ := by
          by_contra! h
          exact hcon (good IY (hIY.trans (hYU.trans hU₁)) hIY1 h)
        have hXU : X ⊆ U₁ := Finset.filter_subset _ _
        have hIXU : IX ⊆ U₁ := hIX.trans hXU
        have hdisj : Disjoint I IX := hd.mono_right hIXU
        refine ⟨I ∪ IX, U₁ \ (insert v (X ∪ Y)), Finset.union_subset hI (hIXU.trans hU₁),
          Finset.sdiff_subset.trans hU₁, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
          · exact hI1 x hx y hy hxy
          · exact hIU x hx y (hIXU hy) hxy
          · exact hIU y hy x (hIXU hx) hxy.symm
          · exact hIX1 x hx y hy hxy
        · rw [Finset.disjoint_union_left]
          refine ⟨hd.mono_right Finset.sdiff_subset, ?_⟩
          rw [Finset.disjoint_left]
          intro x hx hx'
          exact (Finset.mem_sdiff.mp hx').2 (by simp [hIX hx])
        · intro x hx y hy hxy
          obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
          rcases Finset.mem_union.mp hx with hx | hx
          · exact hIU x hx y hy1 hxy
          · simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy2
            obtain ⟨hyv, hyX, hyY⟩ := hy2
            refine hyY (Finset.mem_filter.mpr ⟨hy1, hyv, fun h => hyX ?_, x, hIXU hx, ?_, hxy⟩)
            · exact Finset.mem_filter.mpr ⟨hy1, h⟩
            · exact (Finset.mem_filter.mp (hIX hx)).2
        · rw [Finset.card_union_of_disjoint hdisj, add_mul, one_mul, mul_add]
          have : Δ ≤ 2 * #X := by omega
          have : 2 * #X ≤ 16 * k * #IX := by nlinarith
          omega
        · have h1 : #(insert v (X ∪ Y)) ≤ #X + #Y + 1 :=
            (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le X Y; omega)
          have h2 := Finset.le_card_sdiff (insert v (X ∪ Y)) U₁
          have h3 : #Y ≤ 8 * k * (C * Δ) := hIY2.trans (Nat.mul_le_mul_left _ hYs.le)
          have h4 : K₁ * Δ = 8 * k * (C * Δ) + 2 * Δ := by rw [hK₁]; ring
          rw [add_mul, one_mul]
          omega
  obtain ⟨I, U₁, hI, -, hI1, -, -, hIc, -⟩ := main J le_rfl
  refine hcon (good I hI hI1 ?_)
  have : 16 * k * (C * Δ) ≤ 16 * k * #I := by rw [hJ] at hIc; linarith
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-! ### Partial embeddings into the complement -/

variable {W : Type*} {H : SimpleGraph W}

/-- `f` embeds `H[A]` into the complement of `G`. -/
def PE (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset W) (f : W → V) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b) ∧ ∀ a ∈ A, ∀ b ∈ A, H.Adj a b → ¬ G.Adj (f a) (f b)

open Classical in
lemma PE.isContained [Fintype W] {f : W → V} (h : PE H G Finset.univ f) : H ⊑ Gᶜ := by
  have inj : Function.Injective f := fun a b hab => h.1 a (by simp) b (by simp) hab
  exact ⟨⟨⟨f, fun {a b} hab => (compl_adj _ _ _).mpr
    ⟨inj.ne hab.ne, h.2 a (by simp) b (by simp) hab⟩⟩, inj⟩⟩

open Classical in
lemma PE.empty (f : W → V) : PE H G ∅ f := ⟨by simp, by simp⟩

open Classical in
lemma PE.mono {A B : Finset W} {f : W → V} (h : PE H G A f) (hB : B ⊆ A) : PE H G B f :=
  ⟨fun a ha b hb => h.1 a (hB ha) b (hB hb), fun a ha b hb => h.2 a (hB ha) b (hB hb)⟩

open Classical in
lemma PE.congr {A : Finset W} {f g : W → V} (h : PE H G A f) (hfg : ∀ a ∈ A, g a = f a) :
    PE H G A g :=
  ⟨fun a ha b hb hab => h.1 a ha b hb (by rw [← hfg a ha, ← hfg b hb, hab]),
    fun a ha b hb hab => by rw [hfg a ha, hfg b hb]; exact h.2 a ha b hb hab⟩

open Classical in
lemma PE.insert {A : Finset W} {f : W → V} (h : PE H G A f) {w : W} (hw : w ∉ A) {z : V}
    (hz : z ∉ A.image f) (hzA : ∀ a ∈ A, H.Adj w a → ¬ G.Adj z (f a)) :
    PE H G (insert w A) (Function.update f w z) := by
  have hu : ∀ a ∈ A, Function.update f w z a = f a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hw ha) _ _
  have hz' : ∀ a ∈ A, z ≠ f a := fun a ha e => hz (Finset.mem_image.mpr ⟨a, ha, e.symm⟩)
  constructor
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact hb'.symm
    · rw [Function.update_self, hu b hb'] at hab
      exact absurd hab (hz' b hb')
    · rw [hb', Function.update_self, hu a ha'] at hab
      exact absurd hab.symm (hz' a ha')
    · rw [hu a ha', hu b hb'] at hab
      exact h.1 a ha' b hb' hab
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact absurd hab (by rw [hb']; exact H.loopless.irrefl _)
    · rw [Function.update_self, hu b hb']
      exact hzA b hb' hab
    · rw [hb', Function.update_self, hu a ha']
      exact fun e => hzA a ha' (hb' ▸ hab.symm) e.symm
    · rw [hu a ha', hu b hb']
      exact h.2 a ha' b hb' hab

open Classical in
/-- **Greedy extension.** It suffices to be able to add, for every set `T'` of new vertices, some
vertex of `T'` after all the others. -/
lemma PE.greedy {A T : Finset W} {f : W → V} (hf : PE H G A f) (hAT : Disjoint A T)
    (U : W → Finset V)
    (step : ∀ T' ⊆ T, T'.Nonempty → ∃ w ∈ T', ∀ g, PE H G (A ∪ T'.erase w) g →
      (∀ a ∈ A, g a = f a) → (∀ a ∈ T'.erase w, g a ∈ U a) →
        ∃ z ∈ U w, z ∉ (A ∪ T'.erase w).image g ∧
          ∀ a ∈ A ∪ T'.erase w, H.Adj w a → ¬ G.Adj z (g a)) :
    ∃ g, PE H G (A ∪ T) g ∧ (∀ a ∈ A, g a = f a) ∧ ∀ a ∈ T, g a ∈ U a := by
  suffices h : ∀ n, ∀ T' ⊆ T, #T' = n →
      ∃ g, PE H G (A ∪ T') g ∧ (∀ a ∈ A, g a = f a) ∧ ∀ a ∈ T', g a ∈ U a from
    h _ T Finset.Subset.rfl rfl
  intro n
  induction n with
  | zero =>
    intro T' _ h0
    rw [Finset.card_eq_zero.mp h0]
    exact ⟨f, by simpa using hf, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    intro T' hT' hn
    obtain ⟨w, hw, hstep⟩ := step T' hT' (Finset.card_pos.mp (by omega))
    obtain ⟨g, hg, hgA, hgT⟩ := ih (T'.erase w) ((Finset.erase_subset _ _).trans hT')
      (by rw [Finset.card_erase_of_mem hw]; omega)
    obtain ⟨z, hz, hz1, hz2⟩ := hstep g hg hgA hgT
    have hwA : w ∉ A := fun h => Finset.disjoint_left.mp hAT h (hT' hw)
    have hwn : w ∉ A ∪ T'.erase w := by simp [hwA]
    refine ⟨Function.update g w z, ?_, ?_, ?_⟩
    · have := hg.insert hwn hz1 hz2
      rwa [← Finset.union_insert, Finset.insert_erase hw] at this
    · intro a ha
      rw [Function.update_of_ne (by rintro rfl; exact hwA ha), hgA a ha]
    · intro a ha
      by_cases haw : a = w
      · rw [haw, Function.update_self]; exact hz
      · rw [Function.update_of_ne haw]; exact hgT a (Finset.mem_erase.mpr ⟨haw, ha⟩)

open Classical in
/-- Choosing an unused vertex of `U` without conflicts. -/
lemma exists_free {S : Finset W} {g : W → V} {U : Finset V} {w : W} (c : W → ℕ)
    (h : ∀ a ∈ S, H.Adj w a → dg G U (g a) ≤ c a)
    (hlt : #S + ∑ a ∈ S with H.Adj w a, c a < #U) :
    ∃ z ∈ U, z ∉ S.image g ∧ ∀ a ∈ S, H.Adj w a → ¬ G.Adj z (g a) := by
  let Bad : Finset V := S.image g ∪ ({a ∈ S | H.Adj w a} : Finset W).biUnion
    fun a => {z ∈ U | G.Adj (g a) z}
  have hB : #Bad < #U := by
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans ?_) hlt
    refine Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    exact h a h1 h2
  obtain ⟨z, hz, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  simp only [Bad, Finset.mem_union, not_or, Finset.mem_biUnion, not_exists, not_and] at hzB
  exact ⟨z, hz, hzB.1, fun a ha hwa hza =>
    hzB.2 a (Finset.mem_filter.mpr ⟨ha, hwa⟩) (Finset.mem_filter.mpr ⟨hz, hza.symm⟩)⟩

/-- Embedding into an independent set. -/
lemma PE.of_indep {A : Finset W} {I : Finset V} (hI : Indep G I) (hA : #A ≤ #I) [Nonempty V] :
    ∃ f, PE H G A f ∧ ∀ a ∈ A, f a ∈ I := by
  classical
  obtain ⟨g⟩ : Nonempty (A ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa using hA)
  let f : W → V := fun w => if h : w ∈ A then (g ⟨w, h⟩).1 else Classical.arbitrary V
  have hf : ∀ a (h : a ∈ A), f a = (g ⟨a, h⟩).1 := fun a h => dite_eq_left h
  have hfI : ∀ a ∈ A, f a ∈ I := fun a ha => by rw [hf a ha]; exact (g _).2
  refine ⟨f, ⟨fun a ha b hb hab => ?_, fun a ha b hb _ => hI _ (hfI a ha) _ (hfI b hb)⟩, hfI⟩
  rw [hf a ha, hf b hb] at hab
  exact congrArg Subtype.val (g.injective (Subtype.ext hab))

open Classical in
/-- Few vertices have large degree. -/
lemma card_large_degree [Fintype W] {A : Finset W} {q N : ℕ}
    (hN : ∑ w, dg H Finset.univ w ≤ N) : (q + 1) * #{w ∈ A | q < dg H Finset.univ w} ≤ N := by
  calc (q + 1) * #{w ∈ A | q < dg H Finset.univ w}
      = ∑ _w ∈ A with q < dg H Finset.univ _w, (q + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ A with q < dg H Finset.univ w, dg H Finset.univ w :=
        Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    _ ≤ ∑ w, dg H Finset.univ w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ N := hN

open Classical in
/-- **Hosting.** A set of small maximum degree with linear room hosts `H[A]`. -/
lemma host (hk : 5 ≤ k) (e : ℕ) (he : 0 < e) : ∃ s : ℕ, 0 < s ∧ ∀ (V : Type) (G : SimpleGraph V),
    ¬ cycleGraph k ⊑ G → ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (N : ℕ),
      ∑ w, dg H Finset.univ w ≤ N → ∀ (A : Finset W) (U : Finset V),
        (∀ x ∈ U, s * dg G U x ≤ N) → e * #A + N ≤ e * #U → 0 < #U →
          ∃ f, PE H G A f ∧ ∀ a ∈ A, f a ∈ U := by
  obtain ⟨K, hK⟩ := sparse_regime hk (2 * e)
  refine ⟨2 * e * (K + 1), by positivity, fun V G hG W _ H N hN A U hU hc hU0 => ?_⟩
  set s := 2 * e * (K + 1) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨x₀, -⟩ := Finset.card_pos.mp hU0
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨U', hU', Δ', I, hI, h1, h2, h3, h4⟩ := hK V G hG (N / s) U fun x hx =>
    (Nat.le_div_iff_mul_le hs0).mpr (by rw [mul_comm]; exact hU x hx)
  have h5 : 2 * e * (K * (N / s)) ≤ N := by
    calc 2 * e * (K * (N / s)) = 2 * e * K * (N / s) := by ring
      _ ≤ s * (N / s) := by rw [hs]; gcongr; omega
      _ ≤ N := Nat.mul_div_le _ _
  have h6 : 2 * e * #A + N ≤ 2 * e * #U' := by nlinarith
  rcases Nat.eq_zero_or_pos Δ' with rfl | hΔ
  · have hUI : Indep G U' := by
      intro x hx y hy hxy
      have := h2 x hx
      rw [Nat.le_zero, dg, Finset.card_eq_zero] at this
      exact (Finset.notMem_empty y) (this ▸ Finset.mem_filter.mpr ⟨hy, hxy⟩)
    obtain ⟨f, hf, hfU⟩ := PE.of_indep (H := H) (A := A) hUI (by nlinarith)
    exact ⟨f, hf, fun a ha => hU' (hfU a ha)⟩
  · set q := N / (2 * e * Δ') with hq
    have hq1 : 2 * e * (q * Δ') ≤ N := by
      calc 2 * e * (q * Δ') = 2 * e * Δ' * q := by ring
        _ ≤ N := Nat.mul_div_le _ _
    have hq2 : N < 2 * e * Δ' * (q + 1) := Nat.lt_mul_div_succ N (by positivity)
    set B : Finset W := {w ∈ A | q < dg H Finset.univ w} with hB
    have hBc : #B ≤ #I := by
      have h7 := card_large_degree (H := H) (A := A) (q := q) hN
      have h8 : (q + 1) * #B < (q + 1) * (2 * e * Δ') := by
        calc (q + 1) * #B ≤ N := h7
          _ < _ := hq2
          _ = _ := by ring
      exact (Nat.lt_of_mul_lt_mul_left h8).le.trans h4
    obtain ⟨f, hf, hfI⟩ := PE.of_indep (H := H) (A := B) h3 hBc
    have hBA : B ⊆ A := Finset.filter_subset _ _
    obtain ⟨g, hg, hg1, hg2⟩ := hf.greedy (T := A \ B) Finset.disjoint_sdiff (fun _ => U')
      (by
        intro T' hT' ⟨w, hw⟩
        refine ⟨w, hw, fun g hg hgA hgT => ?_⟩
        have hgU : ∀ a ∈ B ∪ T'.erase w, g a ∈ U' := by
          intro a ha
          rcases Finset.mem_union.mp ha with ha | ha
          · rw [hgA a ha]; exact hI (hfI a ha)
          · exact hgT a ha
        refine exists_free (fun _ => Δ') (fun a ha _ => h2 _ (hgU a ha)) ?_
        have hwA := Finset.mem_sdiff.mp (hT' hw)
        have hwq : dg H Finset.univ w ≤ q := by
          by_contra! h
          exact hwA.2 (Finset.mem_filter.mpr ⟨hwA.1, h⟩)
        have c1 : #(B ∪ T'.erase w) < #A := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨w, hwA.1, ?_⟩)
          · exact Finset.union_subset hBA ((Finset.erase_subset _ _).trans
              (hT'.trans Finset.sdiff_subset))
          · simp [hwA.2]
        have c2 : ∑ a ∈ B ∪ T'.erase w with H.Adj w a, Δ' ≤ q * Δ' := by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ (le_trans ?_ hwq)
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        have c3 : 2 * e * (#(B ∪ T'.erase w) + q * Δ') < 2 * e * #U' := by
          have : 2 * e * (#(B ∪ T'.erase w) + 1) ≤ 2 * e * #A := Nat.mul_le_mul_left _ c1
          nlinarith
        have c4 := Nat.lt_of_mul_lt_mul_left c3
        omega)
    rw [Finset.union_sdiff_of_subset hBA] at hg
    refine ⟨g, hg, fun a ha => hU' ?_⟩
    by_cases haB : a ∈ B
    · rw [hg1 a haB]; exact hI (hfI a haB)
    · exact hg2 a (Finset.mem_sdiff.mpr ⟨ha, haB⟩)

open Classical in
/-- Hosting in a sparse set `Z`, landing in its low-degree part. -/
lemma host_sp (hk : 5 ≤ k) (e : ℕ) (he : 0 < e) : ∃ N₀ : ℕ,
    ∀ (V : Type) (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (N : ℕ), N₀ ≤ N →
        ∑ w, dg H Finset.univ w ≤ N → ∀ (A : Finset W) (Z : Finset V), Sp G k Z →
          e * #A + N ≤ e * #Z → #Z ≤ N → ∃ f, PE H G A f ∧
            ∀ a ∈ A, f a ∈ low G (4 * k * e) Z := by
  obtain ⟨s, hs, hhost⟩ := host hk (2 * e) (by omega)
  refine ⟨s * (4 * k * e) + 1, ?_⟩
  intro V G hG W _ H N hN hH A Z hZ hc hZN
  have h1 := hZ.low_card (C := 4 * k * e)
  have h2 : 2 * e * #Z ≤ 2 * e * #(low G (4 * k * e) Z) + N := by
    have : 2 * k * (2 * e * #Z) ≤ 2 * k * (2 * e * #(low G (4 * k * e) Z) + N) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  refine hhost V G hG W H N hH A _ (fun x hx => ?_) (by nlinarith) ?_
  · calc s * dg G (low G (4 * k * e) Z) x ≤ s * (4 * k * e) := by gcongr; exact (low_dg hx).le
      _ ≤ N := by omega
  · by_contra! h0
    have h3 : #(low G (4 * k * e) Z) = 0 := by omega
    rw [h3] at h2
    have h4 : 2 * e * #Z = 2 * (e * #Z) := by ring
    simp only [mul_zero, zero_add] at h2
    omega

end

/-! ## Two almost completely joined parts -/

section

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {W : Type*} {H : SimpleGraph W}

open Classical in
/-- Number of non-neighbours of `x` in `S`. -/
noncomputable def ndg (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := #{y ∈ S | ¬ G.Adj x y}

open Classical in
lemma dg_add_ndg (S : Finset V) (x : V) : dg G S x + ndg G S x = #S :=
  Finset.card_filter_add_card_filter_not _

open Classical in
lemma ndg_mono {S T : Finset V} (h : S ⊆ T) (x : V) : ndg G S x ≤ ndg G T x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A vertex adjacent to two given vertices and avoiding a small set. -/
lemma exists_common {S F : Finset V} {x y : V} (h : #F + ndg G S x + ndg G S y < #S) :
    ∃ z ∈ S, z ∉ F ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  let B : Finset V := (F ∪ {z ∈ S | ¬ G.Adj x z}) ∪ {z ∈ S | ¬ G.Adj y z}
  have hB : #B < #S := lt_of_le_of_lt ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) h
  obtain ⟨z, hz, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  simp only [B, Finset.mem_union, not_or, Finset.mem_filter, not_and, not_not] at hzB
  exact ⟨z, hz, hzB.1.1, hzB.1.2 hz, hzB.2 hz⟩

/-- Odd paths across an almost complete bipartite pair. -/
lemma exists_odd_path {P Q : Finset V} {t : ℕ} (hPQ : Disjoint P Q)
    (hP : ∀ x ∈ P, ndg G Q x ≤ t) (hQ : ∀ x ∈ Q, ndg G P x ≤ t) :
    ∀ (i : ℕ) (F : Finset V) (x y : V), x ∈ P → y ∈ Q → x ∉ F → y ∉ F →
      #F + 2 * i + 4 + 2 * t < #P → #F + 2 * i + 4 + 2 * t < #Q →
        ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * i + 3 ∧ ∀ z ∈ p.support, z ∉ F := by
  classical
  intro i
  induction i with
  | zero =>
    intro F x y hx hy hxF hyF h1 h2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hPQ hx (h ▸ hy)
    obtain ⟨a, ha, haF, hxa, -⟩ := exists_common (G := G) (S := Q)
      (F := insert y F) (x := x) (y := x)
      (by have := hP x hx; have := Finset.card_insert_le y F; omega)
    obtain ⟨b, hb, hbF, hab, hyb⟩ := exists_common (G := G) (S := P)
      (F := insert x F) (x := a) (y := y)
      (by have := hQ a ha; have := hQ y hy; have := Finset.card_insert_le x F; omega)
    simp only [Finset.mem_insert, not_or] at haF hbF
    have hbQ : b ∉ Q := Finset.disjoint_left.mp hPQ hb
    have hby : b ≠ y := fun h => hbQ (h ▸ hy)
    have hxa' : x ≠ a := hxa.ne
    refine ⟨Walk.cons hxa (Walk.cons hab (Walk.cons hyb.symm Walk.nil)), ?_, by simp, ?_⟩
    · simp [Walk.cons_isPath_iff, hxy, hxa', haF.1, hab.ne, hby, Ne.symm hbF.1]
    · intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hxF, haF.2, hbF.2, hyF]
  | succ i ih =>
    intro F x y hx hy hxF hyF h1 h2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hPQ hx (h ▸ hy)
    obtain ⟨a, ha, haF, hxa, -⟩ := exists_common (G := G) (S := Q)
      (F := insert y F) (x := x) (y := x)
      (by have := hP x hx; have := Finset.card_insert_le y F; omega)
    obtain ⟨b, hb, hbF, hab, -⟩ := exists_common (G := G) (S := P)
      (F := insert x F) (x := a) (y := a)
      (by have := hQ a ha; have := Finset.card_insert_le x F; omega)
    simp only [Finset.mem_insert, not_or] at haF hbF
    have hF' : #(insert x (insert a F)) ≤ #F + 2 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le a F; omega)
    obtain ⟨p, hp, hpl, hpF⟩ := ih (insert x (insert a F)) b y hb hy
      (by simp [hbF, hab.ne.symm]) (by simp [hyF, hxy.symm, Ne.symm haF.1])
      (by omega) (by omega)
    simp only [Finset.mem_insert, not_or] at hpF
    refine ⟨Walk.cons hxa (Walk.cons hab p), ?_, by simp [hpl]; omega, ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hp, fun h => (hpF a h).2.1 rfl⟩, ?_⟩
      rw [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hxa.ne, fun h => (hpF x h).1 rfl⟩
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      exacts [hxF, haF.2, (hpF z hz).2.2]

/-- An almost complete bipartite pair contains every even cycle `C_k`, `k ≥ 6`. -/
lemma cycle_even {P Q : Finset V} {t i : ℕ} (hPQ : Disjoint P Q)
    (hP : ∀ x ∈ P, ndg G Q x ≤ t) (hQ : ∀ x ∈ Q, ndg G P x ≤ t) (hk : k = 2 * i + 6)
    (h1 : 2 * i + 10 + 2 * t < #P) (h2 : 2 * i + 10 + 2 * t < #Q) : cycleGraph k ⊑ G := by
  classical
  obtain ⟨x, hx⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, -, hxw, -⟩ := exists_common (G := G) (S := Q) (F := ∅) (x := x) (y := x)
    (by have := hP x hx; simp; omega)
  obtain ⟨u, hu, huw⟩ : ∃ u ∈ Q, u ∉ ({w} : Finset V) :=
    Finset.exists_mem_notMem_of_card_lt_card (by simp; omega)
  have huw' : u ≠ w := by simpa using huw
  obtain ⟨p, hp, hpl, hpF⟩ := exists_odd_path hPQ hP hQ i {w} x u hx hu
    (by simp [hxw.ne]) huw (by simp; omega) (by simp; omega)
  have hsc : #(p.support.toFinset) ≤ 2 * i + 4 :=
    (List.toFinset_card_le _).trans (by simp [hpl])
  obtain ⟨y, hy, hyF, huy, hwy⟩ := exists_common (G := G) (S := P) (F := p.support.toFinset)
    (x := u) (y := w) (by have := hQ u hu; have := hQ w hw; omega)
  rw [List.mem_toFinset] at hyF
  refine cycle_of_path (v := w) (by omega) (p.concat huy) (hp.concat hyF huy)
    (by simp [hpl]; omega) ?_ hxw.symm hwy.symm
  rw [Walk.support_concat, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact hpF w h (by simp)
  · exact hwy.ne h

open Classical in
/-- Place an independent set `J` of `H` on `B` and the rest on the independent set `A`. -/
lemma embed_two [Fintype W] {J : Finset W} {A B : Finset V} (hAB : Disjoint A B)
    (hA : Indep G A) (hABn : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ H.Adj x y) (hJB : #J ≤ #B) (hJA : #Jᶜ ≤ #A) : H ⊑ Gᶜ := by
  obtain ⟨g₁⟩ : Nonempty (J ↪ B) := Function.Embedding.nonempty_of_card_le (by simpa using hJB)
  obtain ⟨g₂⟩ : Nonempty (↥Jᶜ ↪ A) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hJA)
  let f : W → V := fun w => if h : w ∈ J then (g₁ ⟨w, h⟩).1
    else (g₂ ⟨w, Finset.mem_compl.mpr h⟩).1
  have f1 : ∀ w (h : w ∈ J), f w = (g₁ ⟨w, h⟩).1 := fun w h => dite_eq_left h
  have f2 : ∀ w (h : w ∉ J), f w = (g₂ ⟨w, Finset.mem_compl.mpr h⟩).1 := fun w h => dite_eq_right h
  have m1 : ∀ w ∈ J, f w ∈ B := fun w h => by rw [f1 w h]; exact (g₁ _).2
  have m2 : ∀ w ∉ J, f w ∈ A := fun w h => by rw [f2 w h]; exact (g₂ _).2
  refine PE.isContained (f := f) ⟨fun a _ b _ hab => ?_, fun a _ b _ hab => ?_⟩
  · by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · rw [f1 a ha, f1 b hb] at hab
      exact congrArg Subtype.val (g₁.injective (Subtype.ext hab))
    · exact absurd (hab ▸ m1 a ha) (Finset.disjoint_left.mp hAB (m2 b hb))
    · exact absurd (hab ▸ m2 a ha) (fun h => Finset.disjoint_left.mp hAB h (m1 b hb))
    · rw [f2 a ha, f2 b hb] at hab
      exact congrArg Subtype.val (g₂.injective (Subtype.ext hab))
  · by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · exact absurd hab (hJ a ha b hb)
    · exact fun h => hABn _ (m2 b hb) _ (m1 a ha) h.symm
    · exact hABn _ (m2 a ha) _ (m1 b hb)
    · exact hA _ (m2 a ha) _ (m2 b hb)

open Classical in
/-- **Extremal case.** `G` is almost complete bipartite. -/
lemma extremal (hk : 5 ≤ k) (hG : ¬ cycleGraph k ⊑ G) [Fintype V] [Fintype W] {P Q : Finset V}
    {t : ℕ} (hPQ : Disjoint P Q) (hP : ∀ x ∈ P, ndg G Q x ≤ t) (hQ : ∀ x ∈ Q, ndg G P x ≤ t)
    (h1 : k + 10 + 2 * t < #P) (h2 : k + 10 + 2 * t < #Q) {A : Finset W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) (hAc : Fintype.card V ≤ #P + #Q + #A)
    (hn : 2 * Fintype.card W ≤ Fintype.card V + 1) : H ⊑ Gᶜ := by
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · exact absurd (cycle_even (i := j - 3) hPQ hP hQ (by omega) (by omega) (by omega)) hG
  have key : ∀ x ∈ P, ∀ y ∈ Q, ∀ z, G.Adj z x → G.Adj z y → False := by
    intro x hx y hy z hzx hzy
    obtain ⟨p, hp, hpl, hpF⟩ := exists_odd_path hPQ hP hQ (j - 2) {z} x y hx hy
      (by simp [hzx.ne.symm]) (by simp [hzy.ne.symm]) (by simp; omega) (by simp; omega)
    exact hG (cycle_of_path (by omega) p hp (by omega) (fun h => hpF z h (by simp)) hzx hzy.symm)
  -- the part of one side, with everything having no neighbour there
  have side : ∀ P Q : Finset V, Disjoint P Q → (∀ x ∈ P, ndg G Q x ≤ t) →
      (∀ x ∈ Q, ndg G P x ≤ t) → k + 10 + 2 * t < #P → k + 10 + 2 * t < #Q →
      (∀ x ∈ P, ∀ y ∈ Q, ∀ z, G.Adj z x → G.Adj z y → False) →
      Fintype.card V ≤ #P + #Q + #A →
      Fintype.card W ≤ #{z : V | ∀ x ∈ P, ¬ G.Adj z x} → H ⊑ Gᶜ := by
    intro P Q hPQ hP hQ h1 h2 key hAc hV
    set V₁ : Finset V := {z : V | ∀ x ∈ P, ¬ G.Adj z x} with hV₁
    have hPV : P ⊆ V₁ := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hxy => ?_⟩
      obtain ⟨w, hw, -, hxw, -⟩ := exists_common (G := G) (S := Q) (F := ∅) (x := x) (y := x)
        (by have := hP x hx; simp; omega)
      exact key y hy w hw x hxy hxw
    have hQV : Disjoint V₁ Q := by
      rw [Finset.disjoint_left]
      intro y hy hyQ
      obtain ⟨x, hx, -, hyx, -⟩ := exists_common (G := G) (S := P) (F := ∅) (x := y) (y := y)
        (by have := hQ y hyQ; simp; omega)
      exact (Finset.mem_filter.mp hy).2 x hx hyx
    have hc1 : #V₁ + #Q ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hQV]; exact Finset.card_le_univ _
    have hc2 := Finset.card_sdiff_add_card_eq_card hPV
    obtain ⟨J, hJA, hJc⟩ := Finset.exists_subset_card_eq (s := A) (n := Fintype.card W - #P)
      (by omega)
    refine embed_two (J := J) (A := P) (B := V₁ \ P) Finset.disjoint_sdiff ?_ ?_ ?_ (by omega) ?_
    · intro x hx y hy
      exact (Finset.mem_filter.mp (hPV hx)).2 y hy
    · intro x hx y hy hxy
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2 x hx hxy.symm
    · exact fun x hx y hy => hA x (hJA hx) y (hJA hy)
    · rw [Finset.card_compl]; omega
  set V₁ : Finset V := {z : V | ∀ x ∈ P, ¬ G.Adj z x}
  set V₂ : Finset V := {z : V | ∀ x ∈ Q, ¬ G.Adj z x}
  have hcov : Fintype.card V ≤ #V₁ + #V₂ := by
    rw [← Finset.card_univ]
    refine (Finset.card_le_card fun z _ => ?_).trans (Finset.card_union_le V₁ V₂)
    by_contra hz
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_forall, not_not] at hz
    obtain ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩ := hz
    exact key x hx y hy z hzx hzy
  by_cases hc : Fintype.card W ≤ #V₁
  · exact side P Q hPQ hP hQ h1 h2 key hAc hc
  · exact side Q P hPQ.symm hQ hP h2 h1 (fun x hx y hy z hzx hzy => key y hy x hx z hzy hzx)
      (by omega) (by change _ ≤ #V₂; omega)

end

/-! ## Low-degree vertices and degeneracy -/

section

variable {W : Type*} [Fintype W] {H : SimpleGraph W}

/-- The degree of `w` in `H`. -/
noncomputable abbrev dH (H : SimpleGraph W) (w : W) : ℕ := dg H Finset.univ w

open Classical in
lemma sum_dH (H : SimpleGraph W) : ∑ w, dH H w = 2 * H.edgeSet.ncard := by
  have h := H.sum_degrees_eq_twice_card_edges
  have h2 : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [h2, ← h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dH, dg, ← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp

open Classical in
/-- Vertices of degree above `q` are few. -/
lemma card_above (h1 : ∀ w, 1 ≤ dH H w) (q : ℕ) :
    q * #{w | q < dH H w} + Fintype.card W ≤ ∑ w, dH H w := by
  have : ∑ w, dH H w = ∑ w, (dH H w - 1) + Fintype.card W := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => (Nat.sub_add_cancel (h1 w)).symm
  rw [this]
  gcongr
  calc q * #{w | q < dH H w} = ∑ _w with q < dH H _w, q := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w with q < dH H w, (dH H w - 1) :=
        Finset.sum_le_sum fun w hw => by have := (Finset.mem_filter.mp hw).2; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open Classical in
/-- Near-trees have many leaves, or many vertices of degree two with disjoint neighbourhoods. -/
lemma low_degree_set (hc : H.Connected) (h3 : 3 ≤ Fintype.card W) {a x : ℕ}
    (hx : ∑ w, dH H w ≤ 2 * Fintype.card W + x) (ha : 16 * a + 4 * x ≤ Fintype.card W) :
    ∃ A : Finset W, #A = a ∧ (∀ u ∈ A, ∀ w ∈ A, ¬ H.Adj u w) ∧
      ((∀ w ∈ A, dH H w = 1) ∨ ((∀ w ∈ A, dH H w = 2) ∧
        ∀ u ∈ A, ∀ w ∈ A, u ≠ w → ∀ c, H.Adj u c → ¬ H.Adj w c)) := by
  have hpos : ∀ w, 1 ≤ dH H w := by
    intro w
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu⟩ := hc.preconnected.exists_adj_of_nontrivial w
    exact Finset.card_pos.mpr ⟨u, by simp [hu]⟩
  set L : Finset W := {w | dH H w = 1} with hL
  by_cases hLa : a ≤ #L
  · obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hLa
    have hA1 : ∀ w ∈ A, dH H w = 1 := fun w hw => (Finset.mem_filter.mp (hA hw)).2
    refine ⟨A, hAc, ?_, Or.inl hA1⟩
    intro u hu w hw huw
    -- two adjacent leaves would be a component
    have only : ∀ u w, dH H u = 1 → H.Adj u w → ∀ z, H.Adj u z → z = w := by
      intro u w hu huw z huz
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hu
      have h1 : z ∈ ({b} : Finset W) := hb ▸ (by simp [huz])
      have h2 : w ∈ ({b} : Finset W) := hb ▸ (by simp [huw])
      rw [Finset.mem_singleton] at h1 h2
      rw [h1, h2]
    have hreach : ∀ z, H.Reachable u z → z = u ∨ z = w := by
      rintro z ⟨p⟩
      have : ∀ (x y : W) (p : H.Walk x y), (x = u ∨ x = w) → (y = u ∨ y = w) := by
        intro x y p
        induction p with
        | nil => exact id
        | cons h p ih =>
          rintro (rfl | rfl)
          · exact ih (Or.inr (only _ _ (hA1 _ hu) huw _ h))
          · exact ih (Or.inl (only _ _ (hA1 _ hw) huw.symm _ h))
      exact this u z p (Or.inl rfl)
    have : Fintype.card W ≤ 2 := by
      rw [← Finset.card_univ]
      refine (Finset.card_le_card (t := {u, w}) fun z _ => ?_).trans Finset.card_le_two
      simpa using hreach z (hc.preconnected u z)
    omega
  push Not at hLa
  set T : Finset W := {w | 2 < dH H w} with hT
  have hsum : ∑ w ∈ T, (dH H w - 2) ≤ x + a := by
    have e1 : ∑ w, (dH H w + if w ∈ L then 1 else 0) =
        ∑ w, (2 + if w ∈ T then dH H w - 2 else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have := hpos w
      simp only [hL, hT, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, smul_eq_mul] at e1
    omega
  have hTc : #T ≤ x + a := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w hw => by have := (Finset.mem_filter.mp hw).2; omega
  have hTd : ∑ w ∈ T, dH H w ≤ 3 * (x + a) := by
    refine le_trans ?_ (Nat.mul_le_mul_left 3 hsum)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw => by have := (Finset.mem_filter.mp hw).2; omega
  set D : Finset W := {w | dH H w = 2 ∧ ∀ u, H.Adj w u → dH H u = 2} with hD
  have hDc : Fintype.card W ≤ #D + (6 * a + 4 * x) := by
    have hcov : (Finset.univ : Finset W) ⊆ D ∪ ((L ∪ T) ∪
        (L ∪ T).biUnion fun u => {w | H.Adj u w}) := by
      intro w _
      by_contra hw
      simp only [hD, hL, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, not_or, not_and, not_forall, not_exists] at hw
      obtain ⟨h1, ⟨h2, h4⟩, h5⟩ := hw
      have := hpos w
      obtain ⟨u, hu, hu2⟩ := h1 (by omega)
      have := hpos u
      exact h5 u (by omega) hu.symm
    have hbi : #((L ∪ T).biUnion fun u => ({w | H.Adj u w} : Finset W)) ≤
        #L + 3 * (x + a) := by
      refine Finset.card_biUnion_le.trans ?_
      change ∑ u ∈ L ∪ T, dH H u ≤ _
      have hd : Disjoint L T := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        have := (Finset.mem_filter.mp hw).2
        have := (Finset.mem_filter.mp hw').2
        omega
      rw [Finset.sum_union hd]
      have : ∑ u ∈ L, dH H u = #L := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
      omega
    have c1 := Finset.card_le_card hcov
    have c2 := Finset.card_union_le D ((L ∪ T) ∪ (L ∪ T).biUnion fun u => {w | H.Adj u w})
    have c3 := Finset.card_union_le (L ∪ T) ((L ∪ T).biUnion fun u => {w | H.Adj u w})
    have c4 := Finset.card_union_le L T
    rw [Finset.card_univ] at c1
    omega
  -- conflict graph
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph W, ∀ u w,
      K.Adj u w ↔ u ≠ w ∧ (H.Adj u w ∨ ∃ c, H.Adj u c ∧ H.Adj w c) :=
    ⟨{ Adj := fun u w => u ≠ w ∧ (H.Adj u w ∨ ∃ c, H.Adj u c ∧ H.Adj w c)
       symm := ⟨fun u w ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (·.symm) fun ⟨c, h, h'⟩ => ⟨c, h', h⟩⟩⟩
       loopless := ⟨fun u h => h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  obtain ⟨A₁, hA₁, hA2, hA3⟩ := exists_indep (G := K) (C := 10) (A := D) (by
    intro w hw
    have hw2 := (Finset.mem_filter.mp hw).2
    have h3 : dg K D w ≤ #(({y | H.Adj w y} : Finset W) ∪
        ({c | H.Adj w c} : Finset W).biUnion fun c => {y | H.Adj c y}) := by
      refine Finset.card_le_card ?_
      intro y hy
      obtain ⟨-, h | ⟨c, h, h'⟩⟩ := (hK _ _).mp (Finset.mem_filter.mp hy).2
      · exact Finset.mem_union_left _ (by simp [h])
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, by simp [h], by simp [h'.symm]⟩)
    have h1 : #({c | H.Adj w c} : Finset W) = 2 := hw2.1
    have h2 : #(({c | H.Adj w c} : Finset W).biUnion fun c => ({y | H.Adj c y} : Finset W)) ≤
        2 * 2 := by
      rw [← h1]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun c hc => ?_
      rw [h1]
      exact (hw2.2 c (by simpa using hc)).le
    have h4 := h3.trans (Finset.card_union_le _ _)
    omega)
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := A₁) (n := a) (by omega)
  refine ⟨A, hAc, fun u hu w hw huw => hA2 u (hA hu) w (hA hw)
    ((hK _ _).mpr ⟨huw.ne, Or.inl huw⟩),
    Or.inr ⟨fun w hw => (Finset.mem_filter.mp (hA₁ (hA hw))).2.1, ?_⟩⟩
  intro u hu w hw huw c huc hwc
  exact hA2 u (hA hu) w (hA hw) ((hK _ _).mpr ⟨huw, Or.inr ⟨c, huc, hwc⟩⟩)

/-! ### Edges inside a set -/

/-- `q`-degenerate on `A`. -/
def Deg (H : SimpleGraph W) (q : ℕ) (A : Finset W) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ∃ w ∈ T, dg H T w ≤ q

open Classical in
omit [Fintype W] in
lemma sum_erase_le {A : Finset W} {w : W} (hw : w ∈ A) :
    ∑ x ∈ A.erase w, dg H (A.erase w) x + 2 * dg H A w ≤ ∑ x ∈ A, dg H A x := by
  have h1 : ∀ x ∈ A.erase w, dg H (A.erase w) x + (if H.Adj x w then 1 else 0) = dg H A x := by
    intro x _
    unfold dg
    rw [← Finset.insert_erase hw, Finset.filter_insert, Finset.erase_insert (by simp)]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have h2 : ∑ x ∈ A.erase w, (if H.Adj x w then 1 else 0) = dg H A w := by
    rw [dg_eq_sum, ← Finset.add_sum_erase A _ hw]
    simp only [SimpleGraph.irrefl, ite_false, zero_add]
    exact Finset.sum_congr rfl fun x _ => by simp only [H.adj_comm]
  rw [← Finset.add_sum_erase A _ hw, ← Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2]
  omega

open Classical in
omit [Fintype W] in
/-- Deleting few vertices leaves a `q`-degenerate graph. -/
lemma exists_deg_deletion {q : ℕ} (hq : 1 ≤ q) : ∀ (n : ℕ) (A : Finset W), #A = n →
    ∃ B ⊆ A, 2 * (q + 2) * #B ≤ ∑ x ∈ A, dg H A x ∧ Deg H q (A \ B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro A hA
  by_cases hdeg : Deg H q A
  · exact ⟨∅, by simp, by simp, by simpa using hdeg⟩
  simp only [Deg, not_forall, not_exists, not_and, not_le] at hdeg
  obtain ⟨T₀, hT₀, hTn₀, hTd₀⟩ := hdeg
  -- a minimal set of minimum degree at least `q + 1`
  let 𝒯 := A.powerset.filter fun T => T.Nonempty ∧ ∀ w ∈ T, q < dg H T w
  obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image 𝒯 (fun T => #T)
    ⟨T₀, by simp only [𝒯, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hT₀, hTn₀, hTd₀⟩⟩
  simp only [𝒯, Finset.mem_filter, Finset.mem_powerset] at hT hTmin
  obtain ⟨hTA, hTn, hTd⟩ := hT
  by_cases hbig : ∃ w ∈ T, q + 2 ≤ dg H A w
  · obtain ⟨w, hw, hwd⟩ := hbig
    have hwA := hTA hw
    obtain ⟨B, hB, hBc, hBd⟩ := ih #(A.erase w)
      (by rw [Finset.card_erase_of_mem hwA]; have := Finset.card_pos.mpr ⟨w, hwA⟩; omega) _ rfl
    have hwB : w ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
    refine ⟨insert w B, Finset.insert_subset hwA (hB.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwB]
      have := sum_erase_le (H := H) hwA
      nlinarith
    · convert hBd using 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
  · push Not at hbig
    -- `T` has no edges to the rest of `A`
    have hreg : ∀ w ∈ T, ∀ y ∈ A, H.Adj w y → y ∈ T := by
      intro w hw y hy hwy
      by_contra hyT
      have h1 : dg H T w < dg H A w := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ hTA)).mpr ⟨y, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨hy, hwy⟩
        · exact fun h => hyT (Finset.mem_filter.mp h).1
      have := hbig w hw
      have := hTd w hw
      omega
    obtain ⟨w, hw⟩ := hTn
    have hTc : q + 2 ≤ #T := by
      have h1 := hTd w hw
      have h2 : dg H T w < #T := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨w, hw, by simp⟩)
      omega
    have hlt : #(A \ T) < n := by
      rw [← hA]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨w, hTA hw, by simp [hw]⟩)
    obtain ⟨B, hB, hBc, hBd⟩ := ih _ hlt (A \ T) rfl
    have hwB : w ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 hw
    refine ⟨insert w B, Finset.insert_subset (hTA hw) (hB.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwB]
      have h1 : ∑ x ∈ A \ T, dg H (A \ T) x + ∑ x ∈ T, dg H T x ≤ ∑ x ∈ A, dg H A x := by
        rw [← Finset.sum_sdiff hTA]
        exact Nat.add_le_add (Finset.sum_le_sum fun x _ => dg_mono Finset.sdiff_subset x)
          (Finset.sum_le_sum fun x _ => dg_mono hTA x)
      have h2 : (q + 1) * #T ≤ ∑ x ∈ T, dg H T x := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x hx => hTd x hx
      have h3 : 2 * (q + 2) ≤ (q + 1) * #T := by nlinarith
      nlinarith
    · intro S hS hSn
      by_cases hST : (S ∩ T).Nonempty
      · have hnot : ¬ ∀ x ∈ S ∩ T, q < dg H (S ∩ T) x := by
          intro hall
          have hle := hTmin (S ∩ T) ⟨Finset.inter_subset_right.trans hTA, hST, hall⟩
          have hlt : #(S ∩ T) < #T := by
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
              Finset.inter_subset_right).mpr ⟨w, hw, fun h => ?_⟩)
            have := hS (Finset.mem_inter.mp h).1
            simp at this
          omega
        push Not at hnot
        obtain ⟨x, hx, hxd⟩ := hnot
        obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
        refine ⟨x, hxS, le_trans (Finset.card_le_card ?_) hxd⟩
        intro y hy
        obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyS,
          hreg x hxT y (Finset.mem_sdiff.mp (hS hyS)).1 hxy⟩, hxy⟩
      · refine hBd S (fun x hx => ?_) hSn
        have hx1 := Finset.mem_sdiff.mp (hS hx)
        simp only [Finset.mem_insert, not_or] at hx1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1.1, fun h => hST ⟨x, ?_⟩⟩, hx1.2.2⟩
        exact Finset.mem_inter.mpr ⟨hx, h⟩

end

/-! ## Common non-neighbours and partial embeddings -/

section

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {W : Type*} [Fintype W] {H : SimpleGraph W}

open Classical in
/-- Common non-neighbours in `X` of the images of the neighbours of `a`. -/
noncomputable def cand (H : SimpleGraph W) (G : SimpleGraph V) (X : Finset V) (f : W → V)
    (a : W) : Finset V := {z ∈ X | ∀ c, H.Adj a c → ¬ G.Adj (f c) z}

open Classical in
/-- Among many vertices with many non-neighbours in `X`, two have many common ones. -/
lemma exists_good_pair {X T : Finset V} {b N : ℕ} (hb : 0 < b) (hX : #X ≤ N) (hN : 0 < N)
    (hT : 2 * b + 1 ≤ #T) (h : ∀ y ∈ T, N ≤ b * ndg G X y) :
    ∃ y ∈ T, ∃ y' ∈ T, y ≠ y' ∧ N ≤ 4 * b ^ 2 * #{z ∈ X | ¬ G.Adj y z ∧ ¬ G.Adj y' z} := by
  obtain ⟨T', hT', hTc⟩ := Finset.exists_subset_card_eq hT
  by_contra! hcon
  let B : V → Finset V := fun y => {z ∈ X | ¬ G.Adj y z}
  let P : V → Finset V := fun y => B y \ (T'.erase y).biUnion B
  have hP : ∀ y ∈ T', N ≤ 2 * b * #(P y) := by
    intro y hy
    have h1 : #(B y) ≤ #(P y) + ∑ y' ∈ T'.erase y, #(B y ∩ B y') := by
      have h2 : #(P y) + #(B y ∩ (T'.erase y).biUnion B) = #(B y) :=
        Finset.card_sdiff_add_card_inter (B y) ((T'.erase y).biUnion B)
      have h3 : #(B y ∩ (T'.erase y).biUnion B) ≤ ∑ y' ∈ T'.erase y, #(B y ∩ B y') := by
        rw [Finset.inter_biUnion]; exact Finset.card_biUnion_le
      omega
    have h4 : 4 * b ^ 2 * ∑ y' ∈ T'.erase y, #(B y ∩ B y') ≤ 2 * b * N := by
      rw [Finset.mul_sum]
      calc ∑ y' ∈ T'.erase y, 4 * b ^ 2 * #(B y ∩ B y') ≤ ∑ _y' ∈ T'.erase y, N := by
            refine Finset.sum_le_sum fun y' hy' => ?_
            obtain ⟨h5, h6⟩ := Finset.mem_erase.mp hy'
            have := hcon y (hT' hy) y' (hT' h6) h5.symm
            rw [← Finset.filter_and] at *
            exact this.le
        _ = 2 * b * N := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hy, hTc, smul_eq_mul]; simp
    have h5 : N ≤ b * #(B y) := h y (hT' hy)
    have h6 : 2 * b * (2 * b * #(B y)) ≤ 2 * b * (2 * b * #(P y) + N) := by nlinarith
    have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
    nlinarith
  have hdis : (T' : Set V).PairwiseDisjoint P := by
    intro y hy y' hy' hne
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨-, h2⟩ := Finset.mem_sdiff.mp hz'
    exact h2 (Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩,
      (Finset.mem_sdiff.mp hz).1⟩)
  have h1 : ∑ y ∈ T', #(P y) ≤ N := by
    rw [← Finset.card_biUnion hdis]
    refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun y _ => ?_)).trans hX
    exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h2 : (2 * b + 1) * N ≤ 2 * b * ∑ y ∈ T', #(P y) := by
    rw [Finset.mul_sum, ← hTc, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hP
  nlinarith

lemma ndg_pos_of_indep {I : Finset V} (hI : Indep G I) {y : V} (hy : y ∈ I) : dg G I y = 0 := by
  classical
  rw [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun z hz => hI y hy z hz

open Classical in
omit [Fintype W] in
/-- Extending a partial embedding inside an independent set. -/
lemma PE.extend_indep {A T : Finset W} {f : W → V} {I : Finset V} (hf : PE H G A f)
    (hI : Indep G I) (hfI : ∀ a ∈ A, f a ∈ I) (hAT : Disjoint A T) (hc : #A + #T ≤ #I) :
    ∃ g, PE H G (A ∪ T) g ∧ (∀ a ∈ A, g a = f a) ∧ ∀ a ∈ T, g a ∈ I := by
  refine hf.greedy hAT (fun _ => I) fun T' hT' ⟨w, hw⟩ => ⟨w, hw, fun g _ hgA hgT => ?_⟩
  refine exists_free (fun _ => 0) (fun a ha _ => ?_) ?_
  · rw [ndg_pos_of_indep hI]
    rcases Finset.mem_union.mp ha with ha | ha
    · rw [hgA a ha]; exact hfI a ha
    · exact hgT a ha
  · rw [Finset.sum_const_zero, add_zero]
    have h1 := Finset.card_union_le A (T'.erase w)
    have h2 := Finset.card_erase_add_one hw
    have h3 := Finset.card_le_card hT'
    omega

open Classical in
/-- Placing the neighbourhoods of a set `A` of vertices of degree one, or of vertices of degree
two with disjoint neighbourhoods, so that every `a ∈ A` keeps many candidates in `X`. -/
lemma place_nbhds [Nonempty V] {A : Finset W} {I X : Finset V} {b N : ℕ} (hb : 0 < b)
    (hX : #X ≤ N) (hN : 0 < N) (hI : Indep G I) (hIX : ∀ y ∈ I, N ≤ b * ndg G X y)
    (hA : (∀ w ∈ A, dH H w = 1) ∨ ((∀ w ∈ A, dH H w = 2) ∧
        ∀ u ∈ A, ∀ w ∈ A, u ≠ w → ∀ c, H.Adj u c → ¬ H.Adj w c))
    (hc : 2 * #A + 2 * b + 1 ≤ #I) :
    ∃ f, PE H G (A.biUnion fun a => {c | H.Adj a c}) f ∧
      (∀ c ∈ A.biUnion fun a => ({c | H.Adj a c} : Finset W), f c ∈ I) ∧
      ∀ a ∈ A, N ≤ 4 * b ^ 2 * #(cand H G X f a) := by
  rcases hA with hA | ⟨hA, hdis⟩
  · have hcard : #(A.biUnion fun a => ({c | H.Adj a c} : Finset W)) ≤ #A * 1 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun a ha => (hA a ha).le
    obtain ⟨f, hf, hfI⟩ := PE.of_indep (H := H)
      (A := A.biUnion fun a => ({c | H.Adj a c} : Finset W))
      hI (by omega)
    refine ⟨f, hf, hfI, fun a ha => ?_⟩
    obtain ⟨c, hc'⟩ := Finset.card_eq_one.mp (hA a ha)
    have hac : ∀ c', H.Adj a c' ↔ c' = c := by
      intro c'
      have : c' ∈ ({y | H.Adj a y} : Finset W) ↔ c' ∈ ({c} : Finset W) := by rw [hc']
      simpa using this
    have hcI : f c ∈ I := hfI c (Finset.mem_biUnion.mpr ⟨a, ha, by simp [hac]⟩)
    have h1 : cand H G X f a = {z ∈ X | ¬ G.Adj (f c) z} := by
      unfold cand
      refine Finset.filter_congr fun z _ => ?_
      simp only [hac, forall_eq]
    rw [h1]
    have h2 := hIX _ hcI
    have h3 : b * ndg G X (f c) ≤ 4 * b ^ 2 * ndg G X (f c) := by
      refine Nat.mul_le_mul_right _ ?_
      nlinarith
    exact h2.trans h3
  · -- one pair at a time
    suffices h : ∀ n, ∀ A' ⊆ A, #A' = n → ∃ f, PE H G (A'.biUnion fun a => {c | H.Adj a c}) f ∧
        (∀ c ∈ A'.biUnion fun a => ({c | H.Adj a c} : Finset W), f c ∈ I) ∧
        ∀ a ∈ A', N ≤ 4 * b ^ 2 * #(cand H G X f a) from h _ A Finset.Subset.rfl rfl
    intro n
    induction n with
    | zero =>
      intro A' _ h0
      rw [Finset.card_eq_zero.mp h0]
      exact ⟨fun _ => Classical.arbitrary V, by simpa using PE.empty _, by simp, by simp⟩
    | succ n ih =>
      intro A' hA' hn
      obtain ⟨a, ha⟩ : A'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨f, hf, hfI, hfc⟩ := ih (A'.erase a) ((Finset.erase_subset _ _).trans hA')
        (by rw [Finset.card_erase_of_mem ha]; omega)
      set F : Finset W := (A'.erase a).biUnion fun a => ({c | H.Adj a c} : Finset W) with hF
      have hFc : #F ≤ 2 * #A := by
        have h1 : #F ≤ #(A'.erase a) * 2 := Finset.card_biUnion_le_card_mul _ _ _
          fun w hw => (hA w (hA' (Finset.mem_of_mem_erase hw))).le
        have h2 := Finset.card_le_card ((Finset.erase_subset a A').trans hA')
        omega
      obtain ⟨c, c', hcc, hac'⟩ := Finset.card_eq_two.mp (hA a (hA' ha))
      have hac : ∀ z, H.Adj a z ↔ z = c ∨ z = c' := by
        intro z
        have : z ∈ ({y | H.Adj a y} : Finset W) ↔ z ∈ ({c, c'} : Finset W) := by rw [hac']
        simpa using this
      have hFd : ∀ z, H.Adj a z → z ∉ F := by
        intro z haz hz
        obtain ⟨w, hw, hwz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hne, hw'⟩ := Finset.mem_erase.mp hw
        exact hdis a (hA' ha) w (hA' hw') hne.symm z haz (by simpa using hwz)
      have hcF : c ∉ F := hFd c ((hac c).mpr (Or.inl rfl))
      have hcF' : c' ∉ F := hFd c' ((hac c').mpr (Or.inr rfl))
      have hroom : 2 * b + 1 ≤ #(I \ F.image f) := by
        have h1 := Finset.le_card_sdiff (F.image f) I
        have h2 : #(F.image f) ≤ #F := Finset.card_image_le
        omega
      obtain ⟨y, hy, y', hy', hyy, hgood⟩ := exists_good_pair (G := G) hb hX hN hroom
        fun y hy => hIX y (Finset.mem_sdiff.mp hy).1
      obtain ⟨hyI, hyF⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hyI', hyF'⟩ := Finset.mem_sdiff.mp hy'
      have g1 := hf.insert hcF hyF fun x hx _ => hI y hyI _ (hfI x hx)
      have hfcI : ∀ x ∈ insert c F, Function.update f c y x ∈ I := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (by rintro rfl; exact hcF hx')]; exact hfI x hx'
      have g2 := g1.insert (w := c') (z := y') (by simp [hcF', hcc.symm]) (by
          intro h
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp h
          rcases Finset.mem_insert.mp hx with hx' | hx'
          · rw [hx', Function.update_self] at hxy; exact hyy hxy
          · rw [Function.update_of_ne (by rintro rfl; exact hcF hx')] at hxy
            exact hyF' (Finset.mem_image.mpr ⟨x, hx', hxy⟩))
        fun x hx _ => hI y' hyI' _ (hfcI x hx)
      have hset : (A'.biUnion fun a => ({c | H.Adj a c} : Finset W)) = insert c' (insert c F) := by
        conv_lhs => rw [← Finset.insert_erase ha]
        rw [Finset.biUnion_insert, hac', ← hF]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      set g := Function.update (Function.update f c y) c' y' with hg
      have gc : g c = y := by rw [hg, Function.update_of_ne hcc, Function.update_self]
      have gc' : g c' = y' := by rw [hg, Function.update_self]
      have gF : ∀ x ∈ F, g x = f x := fun x hx => by
        rw [hg, Function.update_of_ne (by rintro rfl; exact hcF' hx),
          Function.update_of_ne (by rintro rfl; exact hcF hx)]
      refine ⟨g, hset ▸ g2, ?_, ?_⟩
      · intro x hx
        rw [hset] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rwa [gc']
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rwa [gc]
        · rw [gF x hx]; exact hfI x hx
      · intro w hw
        by_cases hwa : w = a
        · subst hwa
          have : cand H G X g w = {z ∈ X | ¬ G.Adj y z ∧ ¬ G.Adj y' z} := by
            unfold cand
            refine Finset.filter_congr fun z _ => ?_
            constructor
            · intro h
              exact ⟨gc ▸ h c ((hac c).mpr (Or.inl rfl)), gc' ▸ h c' ((hac c').mpr (Or.inr rfl))⟩
            · rintro ⟨h1, h2⟩ x hx
              rcases (hac x).mp hx with rfl | rfl
              exacts [gc.symm ▸ h1, gc'.symm ▸ h2]
          rw [this]; exact hgood
        · have hw' : w ∈ A'.erase a := Finset.mem_erase.mpr ⟨hwa, hw⟩
          have : cand H G X g w = cand H G X f w := by
            unfold cand
            refine Finset.filter_congr fun z _ => ?_
            refine forall_congr' fun x => forall_congr' fun hx => ?_
            rw [gF x (Finset.mem_biUnion.mpr ⟨w, hw', by simp [hx]⟩)]
          rw [this]; exact hfc w hw'

open Classical in
/-- **Using the blue edges between a sparse set `Y` and its complement.** -/
lemma blue_host [Fintype V] {Y I : Finset V} {A : Finset W} {b N C D : ℕ} (hb : 0 < b) (hN : 0 < N)
    (hV : Fintype.card V ≤ N) (hIY : I ⊆ low G C Y) (hI : Indep G I)
    (hIX : ∀ y ∈ I, N ≤ b * ndg G Yᶜ y) (hAi : ∀ u ∈ A, ∀ w ∈ A, ¬ H.Adj u w)
    (hA : (∀ w ∈ A, dH H w = 1) ∨ ((∀ w ∈ A, dH H w = 2) ∧
        ∀ u ∈ A, ∀ w ∈ A, u ≠ w → ∀ c, H.Adj u c → ¬ H.Adj w c))
    (hc : 2 * #A + #{w | D < dH H w} + 2 * b + 1 ≤ #I) (hAN : 4 * b ^ 2 * #A ≤ N)
    (hroom : Fintype.card W + D * C ≤ #(low G C Y) + #A) : H ⊑ Gᶜ := by
  obtain ⟨y₀, -⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty V := ⟨y₀⟩
  obtain ⟨f, hf, hfI, hfc⟩ := place_nbhds (H := H) (X := Yᶜ) hb
    ((Finset.card_le_univ _).trans hV) hN hI hIX hA (by omega)
  set F : Finset W := A.biUnion fun a => ({c | H.Adj a c} : Finset W) with hF
  have hFA : ∀ a ∈ A, ∀ c, H.Adj a c → c ∈ F := fun a ha c hac =>
    Finset.mem_biUnion.mpr ⟨a, ha, by simp [hac]⟩
  have hFc : #F ≤ 2 * #A := by
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun a ha => ?_
    rcases hA with hA | ⟨hA, -⟩
    · exact (hA a ha).le.trans (by norm_num)
    · exact (hA a ha).le
  have hAF : Disjoint A F := by
    rw [Finset.disjoint_left]
    intro a ha haF
    obtain ⟨w, hw, hwa⟩ := Finset.mem_biUnion.mp haF
    exact hAi w hw a ha (by simpa using hwa)
  -- the vertices of large degree
  set L : Finset W := (({w | D < dH H w} : Finset W) \ A) \ F with hL
  obtain ⟨f₂, hf₂, hf₂F, hf₂L⟩ := hf.extend_indep (T := L) hI hfI Finset.disjoint_sdiff (by
    have h1 : #L ≤ #({w | D < dH H w} : Finset W) :=
      Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset)
    omega)
  have hf₂I : ∀ a ∈ F ∪ L, f₂ a ∈ I := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rw [hf₂F a ha]; exact hfI a ha
    · exact hf₂L a ha
  -- everything else outside `A`
  set R : Finset W := Aᶜ \ (F ∪ L) with hR
  have hFLA : F ∪ L ⊆ Aᶜ := by
    refine Finset.union_subset (fun x hx => ?_) fun x hx => ?_
    · exact Finset.mem_compl.mpr fun h => Finset.disjoint_left.mp hAF h hx
    · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
  obtain ⟨f₃, hf₃, hf₃F, hf₃R⟩ := hf₂.greedy (T := R) Finset.disjoint_sdiff (fun _ => low G C Y) (by
    intro T' hT' ⟨w, hw⟩
    refine ⟨w, hw, fun g _ hgA hgT => ?_⟩
    have hwR := Finset.mem_sdiff.mp (hT' hw)
    have hgU : ∀ a ∈ (F ∪ L) ∪ T'.erase w, g a ∈ low G C Y := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rw [hgA a ha]; exact hIY (hf₂I a ha)
      · exact hgT a ha
    refine exists_free (fun _ => C) (fun a ha _ => (low_dg (hgU a ha)).le) ?_
    have hwD : dH H w ≤ D := by
      by_contra! h
      have hwn : w ∉ F ∪ L := hwR.2
      simp only [hL, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_and, not_not] at hwn
      exact hwn.1 (hwn.2 ⟨h, Finset.mem_compl.mp hwR.1⟩)
    have c1 : #((F ∪ L) ∪ T'.erase w) < #Aᶜ := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨w, hwR.1, ?_⟩)
      · exact Finset.union_subset hFLA ((Finset.erase_subset _ _).trans
          (hT'.trans Finset.sdiff_subset))
      · rw [Finset.mem_union, not_or]; exact ⟨hwR.2, by simp⟩
    have c2 : ∑ a ∈ (F ∪ L) ∪ T'.erase w with H.Adj w a, C ≤ D * C := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_univ _))) hwD)
    have c3 := Finset.card_add_card_compl A
    omega)
  rw [Finset.union_sdiff_of_subset hFLA] at hf₃
  have hf₃Y : ∀ a ∈ Aᶜ, f₃ a ∈ Y := by
    intro a ha
    by_cases haF : a ∈ F ∪ L
    · rw [hf₃F a haF]; exact low_subset _ _ (hIY (hf₂I a haF))
    · exact low_subset _ _ (hf₃R a (Finset.mem_sdiff.mpr ⟨ha, haF⟩))
  -- finally `A`
  obtain ⟨f₄, hf₄, -, -⟩ := hf₃.greedy (T := A) disjoint_compl_left (fun _ => Yᶜ) (by
    intro T' hT' ⟨w, hw⟩
    refine ⟨w, hw, fun g _ hgA hgT => ?_⟩
    have hwA := hT' hw
    have hcand : cand H G Yᶜ f w ⊆ cand H G Yᶜ g w := by
      refine Finset.monotone_filter_right _ fun z _ hz c hwc => ?_
      have hcF := hFA w hwA c hwc
      rw [hgA c (hFLA (Finset.mem_union_left _ hcF)), hf₃F c (Finset.mem_union_left _ hcF),
        hf₂F c hcF]
      exact hz c hwc
    have h1 : #((T'.erase w).image g) < #(cand H G Yᶜ f w) := by
      have h2 := Finset.card_erase_add_one hw
      have h3 := Finset.card_le_card hT'
      have h4 : #((T'.erase w).image g) ≤ #(T'.erase w) := Finset.card_image_le
      have h5 : 4 * b ^ 2 * #A ≤ 4 * b ^ 2 * #(cand H G Yᶜ f w) := hAN.trans (hfc w hwA)
      have h6 := Nat.le_of_mul_le_mul_left h5 (by positivity)
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    have hzg := Finset.mem_filter.mp (hcand hz)
    refine ⟨z, hzg.1, ?_, fun a _ hwa h => hzg.2 a hwa h.symm⟩
    rw [Finset.image_union, Finset.mem_union, not_or]
    refine ⟨fun h => ?_, hz'⟩
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp h
    rw [hgA a ha] at haz
    exact Finset.mem_compl.mp hzg.1 (haz ▸ hf₃Y a ha))
  rw [Finset.union_comm, Finset.union_compl] at hf₄
  exact hf₄.isContained

end

/-! ## Maximum degree near half the order -/

section

variable {k : ℕ}

open Classical in
lemma sum_ndg_comm {V : Type*} {G : SimpleGraph V} (P Q : Finset V) :
    ∑ x ∈ P, ndg G Q x = ∑ y ∈ Q, ndg G P y := by
  simp only [ndg, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm]

lemma one_le_dH {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.Connected)
    (hW : 2 ≤ Fintype.card W) (w : W) : 1 ≤ dH H w := by
  classical
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := hH.preconnected.exists_adj_of_nontrivial w
  exact Finset.card_pos.mpr ⟨u, by simp [hu]⟩

private lemma arith_many {k N s i h t D : ℕ} (hk : 0 < k) (hN : 25600 * k * 8001 ≤ N)
    (ht : 64000000 * k * t ≤ N) (hh : D * h ≤ N) (hD : D = 25600 * k) (hs : N ≤ 800 * s)
    (hi : s ≤ 8 * k * i) : 2 * t + h + 2 * 4000 + 1 ≤ i := by
  classical
  subst hD
  have h1 : 25600 * k * (2 * t + h + 2 * 4000 + 1) ≤ 25600 * k * i := by
    have e1 : 25600 * k * (2 * t) ≤ N := by
      refine le_trans ?_ ht
      have : 51200 * (k * t) ≤ 64000000 * (k * t) := Nat.mul_le_mul_right _ (by norm_num)
      linarith
    have e3 : 4 * N ≤ 25600 * k * i := by
      have : 4 * (800 * s) ≤ 4 * (800 * (8 * k * i)) := by gcongr
      linarith
    linarith
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

open Classical in
/-- First case: many vertices of `Y` have many blue neighbours outside `Y`. -/
lemma near_half_many (hk : 5 ≤ k) {V : Type*} [Fintype V] {G : SimpleGraph V}
    {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.Connected)
    (hW : 3 ≤ Fintype.card W) {N C D α : ℕ} (hN : Fintype.card V = N) (hdeg : ∑ w, dH H w ≤ N)
    (hα : α = 64000000 * k) (hD : D = 25600 * k) (hNbig : 25600 * k * 8001 ≤ N) {Y S : Finset V}
    (hY : Sp G k Y) (hSl : S ⊆ low G C Y) (hSX : ∀ y ∈ S, N ≤ 4000 * ndg G Yᶜ y)
    (hSc : N ≤ 800 * #S) {A : Finset W} (hAc : #A = N / α) (hAi : ∀ u ∈ A, ∀ w ∈ A, ¬ H.Adj u w)
    (hA : (∀ w ∈ A, dH H w = 1) ∨ ((∀ w ∈ A, dH H w = 2) ∧
        ∀ u ∈ A, ∀ w ∈ A, u ≠ w → ∀ c, H.Adj u c → ¬ H.Adj w c))
    (hroom : Fintype.card W + D * C ≤ #(low G C Y) + #A) : H ⊑ Gᶜ := by
  obtain ⟨I, hIS, hI, hIc⟩ := (hY.mono (hSl.trans (low_subset _ _))).exists_indep (by omega)
  have hαN : α * (N / α) ≤ N := Nat.mul_div_le _ _
  have hhigh := card_above (H := H) (one_le_dH hH (by omega)) D
  refine blue_host (Y := Y) (I := I) (A := A) (b := 4000) (N := N) (C := C) (D := D)
    (by norm_num) (by omega) hN.le (hIS.trans hSl) hI
    (fun y hy => hSX y (hIS hy)) hAi hA ?_ ?_ hroom
  · rw [hAc]
    exact arith_many (by omega) hNbig (hα ▸ hαN) (by omega) hD hSc hIc
  · rw [hAc]
    have h1 : 64000000 * (N / α) ≤ N := by
      refine (Nat.mul_le_mul_right _ ?_).trans hαN
      rw [hα]
      exact Nat.le_mul_of_pos_right _ (by omega)
    norm_num
    exact h1

open Classical in
/-- Second case: `G` is almost complete bipartite between `Y` and its complement. -/
lemma near_half_few (hk : 5 ≤ k) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ cycleGraph k ⊑ G) {W : Type*} [Fintype W] {H : SimpleGraph W} {N : ℕ}
    (hN : Fintype.card V = N) (hn : 2 * Fintype.card W ≤ N) (hNbig : 1000 * k + 100000 ≤ N)
    {Y P : Finset V} (hPY : P ⊆ Y) (hPc : N ≤ 2 * #P + N / 300)
    (hYc : N ≤ 2 * #Yᶜ + N / 150)
    (hPd : ∀ y ∈ P, 4000 * ndg G Yᶜ y ≤ N) {A : Finset W}
    (hAc : #A = N / 100) (hAi : ∀ u ∈ A, ∀ w ∈ A, ¬ H.Adj u w) : H ⊑ Gᶜ := by
  set Q : Finset V := {w ∈ Yᶜ | 10 * ndg G P w ≤ N} with hQ
  have hQs : Q ⊆ Yᶜ := Finset.filter_subset _ _
  have hPN : #P ≤ N := hN ▸ Finset.card_le_univ _
  have hQc : 400 * #(Yᶜ \ Q) ≤ N := by
    have h1 : #(Yᶜ \ Q) * N ≤ 10 * ∑ w ∈ Yᶜ, ndg G P w := by
      rw [← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (g := fun w => 10 * ndg G P w) fun w hw => ?_)
        (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
      by_contra! h
      exact h2 (Finset.mem_filter.mpr ⟨h1, h.le⟩)
    rw [sum_ndg_comm] at h1
    have h2 : 4000 * ∑ y ∈ P, ndg G Yᶜ y ≤ #P * N := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hPd
    have h3 : N * (400 * #(Yᶜ \ Q)) ≤ N * #P := by nlinarith
    have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  have hQc' := Finset.card_sdiff_add_card_eq_card hQs
  refine extremal (P := P) (Q := Q) (t := N / 10) hk hG ?_ ?_ ?_ ?_ ?_ hAi ?_ (by omega)
  · exact Finset.disjoint_left.mpr fun x hx hx' => Finset.mem_compl.mp (hQs hx') (hPY hx)
  · intro x hx
    have h1 := hPd x hx
    have h2 := ndg_mono (G := G) hQs x
    omega
  · intro x hx
    have := (Finset.mem_filter.mp hx).2
    omega
  · omega
  · omega
  · omega

private lemma div_bound {N y l α c : ℕ} (hα : 0 < α) (h : c * α * y ≤ c * α * l + N) (hc : 0 < c) :
    y ≤ l + N / (c * α) + 1 := by
  classical
  have h3 : c * α * y ≤ c * α * (l + N / (c * α) + 1) := by
    have := Nat.lt_mul_div_succ N (show 0 < c * α by positivity)
    linarith
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

private lemma low_loss {k N y l α C : ℕ} (hk : 0 < k) (hC : C = 16 * k * α) (hy : y ≤ N)
    (h : C * y ≤ C * l + 2 * k * y) : 8 * α * y ≤ 8 * α * l + N := by
  classical
  have h2 : 2 * k * (8 * α * y) ≤ 2 * k * (8 * α * l + N) := by
    calc 2 * k * (8 * α * y) = C * y := by rw [hC]; ring
      _ ≤ C * l + 2 * k * y := h
      _ ≤ C * l + 2 * k * N := by gcongr
      _ = _ := by rw [hC]; ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

open Classical in
/-- **A sparse set with almost half of the vertices.** -/
lemma near_half (hk : 5 ≤ k) : ∃ E N₁ : ℕ, 0 < E ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ cycleGraph k ⊑ G → ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected →
      3 ≤ Fintype.card W → N₁ ≤ Fintype.card V → ∑ w, dH H w ≤ Fintype.card V →
      2 * Fintype.card W ≤ Fintype.card V → ∀ Y : Finset V, Sp G k Y →
        E * Fintype.card V ≤ 2 * E * #Y + Fintype.card V → H ⊑ Gᶜ := by
  obtain ⟨N₂, hhost⟩ := host_sp hk 400 (by norm_num)
  obtain ⟨α, hα⟩ : ∃ α, α = 64000000 * k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 16 * k * α := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 25600 * k := ⟨_, rfl⟩
  have hα0 : 0 < α := by omega
  refine ⟨4 * α, N₂ + (1000 * k + 100000) + 8 * α * (D * C + 2) + 25600 * k * 8001,
    by positivity, ?_⟩
  intro V _ G hG W _ H hH hW hNN hdeg hn Y hY hYc
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  rw [hN] at hNN hdeg hn hYc
  have hN1 : N₂ ≤ N := by omega
  have hN2 : 1000 * k + 100000 ≤ N := by omega
  have hN3 : 8 * α * (D * C + 2) ≤ N := by omega
  have hN4 : 25600 * k * 8001 ≤ N := by omega
  clear hNN
  have hYN : #Y ≤ N := hN ▸ Finset.card_le_univ Y
  have hYc' : N ≤ 2 * #Y + N / (4 * α) + 1 := div_bound hα0 (by linarith) (by norm_num)
  have hαbig : N / (4 * α) ≤ N / 256000000 := Nat.div_le_div_left (by omega) (by norm_num)
  by_cases hhostable : 400 * Fintype.card W + N ≤ 400 * #Y
  · obtain ⟨f, hf, -⟩ := hhost V G hG W H N hN1 hdeg Finset.univ Y hY
      (by rw [Finset.card_univ]; exact hhostable) hYN
    exact hf.isContained
  push Not at hhostable
  have hYlow : #Y ≤ #(low G C Y) + N / (8 * α) + 1 :=
    div_bound hα0 (low_loss (by omega) hC hYN (hY.low_card (C := C))) (by norm_num)
  have hαbig' : N / (8 * α) ≤ N / 256000000 := Nat.div_le_div_left (by omega) (by norm_num)
  have hYcompl : #Yᶜ + #Y = N := by rw [add_comm, ← hN]; exact Finset.card_add_card_compl Y
  have hx : ∑ w, dH H w ≤ 2 * Fintype.card W + N / 150 := by omega
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = {y ∈ low G C Y | N ≤ 4000 * ndg G Yᶜ y} := ⟨_, rfl⟩
  have hSl : S ⊆ low G C Y := hS ▸ Finset.filter_subset _ _
  by_cases hSc : N ≤ 800 * #S
  · have hαb : N / α ≤ N / 64000000 := Nat.div_le_div_left (by omega) (by norm_num)
    obtain ⟨A, hAc, hAi, hA⟩ := low_degree_set hH hW hx (a := N / α) (by omega)
    refine near_half_many hk hH hW hN hdeg hα hD hN4 hY hSl (fun y hy => ?_) hSc hAc hAi hA ?_
    · rw [hS] at hy
      exact (Finset.mem_filter.mp hy).2
    · rw [hAc]
      have h1 : 8 * (N / (8 * α)) ≤ N / α := by
        rw [mul_comm 8 α, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _
      have h2 : 4 * (N / (4 * α)) ≤ N / α := by
        rw [mul_comm 4 α, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _
      have h3 : 8 * (D * C + 2) ≤ N / α := by
        rw [Nat.le_div_iff_mul_le hα0]
        linarith
      omega
  · push Not at hSc
    obtain ⟨A, hAc, hAi, -⟩ := low_degree_set hH hW hx (a := N / 100) (by omega)
    have hPc : #(low G C Y \ S) + #S = #(low G C Y) := Finset.card_sdiff_add_card_eq_card hSl
    refine near_half_few hk hG hN hn hN2 (Y := Y) (P := low G C Y \ S)
      (Finset.sdiff_subset.trans (low_subset _ _)) (by omega) (by omega)
      (fun y hy => ?_) hAc hAi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
    by_contra! h
    rw [hS] at h2
    exact h2 (Finset.mem_filter.mpr ⟨h1, h.le⟩)

end

/-! ## Hosts and vertex covers -/

section

variable {k : ℕ}

open Classical in
/-- **Linear Ramsey bound.** Every large set hosts every much smaller graph. -/
lemma host_any (hk : 5 ≤ k) : ∃ c N₀ : ℕ, 0 < c ∧ ∀ (V : Type) (G : SimpleGraph V),
    ¬ cycleGraph k ⊑ G → ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (A : Finset W)
      (U : Finset V), N₀ ≤ #U → c * #A ≤ #U → c * ∑ w, dH H w ≤ #U →
        ∃ f, PE H G A f ∧ ∀ a ∈ A, f a ∈ U := by
  obtain ⟨s, hs, h1⟩ := host hk 2 (by norm_num)
  obtain ⟨N₀, h2⟩ := host_sp hk 2 (by norm_num)
  refine ⟨2 * s + 2, s * (N₀ + 1) + 1, by omega, fun V G hG W _ H A U hU hA hH => ?_⟩
  have hsum : ∑ w, dH H w ≤ #U := by nlinarith [Nat.zero_le (∑ w, dH H w)]
  by_cases hall : ∀ x ∈ U, s * dg G U x ≤ #U
  · exact h1 V G hG W H #U hsum A U hall (by nlinarith) (by omega)
  · push Not at hall
    obtain ⟨x, hx, hxd⟩ := hall
    have hle : #U / s ≤ #({y ∈ U | G.Adj x y} : Finset V) :=
      Nat.div_le_of_le_mul hxd.le
    obtain ⟨Z, hZ, hZc⟩ := Finset.exists_subset_card_eq hle
    have hdiv := Nat.lt_mul_div_succ #U hs
    have hZs : Sp G k Z := sp_nbhd (by omega) hG (v := x)
      fun y hy => (Finset.mem_filter.mp (hZ hy)).2
    have key : ∀ t, (2 * s + 2) * t ≤ #U → 2 * t ≤ #U / s := by
      intro t ht
      rw [Nat.le_div_iff_mul_le hs]
      nlinarith
    have hN₀ : N₀ ≤ #U / s := by
      rw [Nat.le_div_iff_mul_le hs]
      nlinarith
    obtain ⟨f, hf, hfZ⟩ := h2 V G hG W H (#U / s) hN₀
      ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (key _ hH)) A Z hZs
      (by have := key _ hA; omega) hZc.le
    exact ⟨f, hf, fun a ha => (Finset.mem_filter.mp (hZ (low_subset _ _ (hfZ a ha)))).1⟩

/-! ### Vertex covers of connected graphs -/

section Cover

variable {W : Type*} [Fintype W] {H : SimpleGraph W}

open Classical in
/-- Number of edges assigned to `u` by `h`. -/
noncomputable def out (H : SimpleGraph W) (h : Sym2 W → W) (u : W) : ℕ :=
  #{e ∈ H.edgeFinset | h e = u}

open Classical in
lemma out_update {h : Sym2 W → W} {e : Sym2 W} (he : e ∈ H.edgeFinset) (y z : W) :
    out H (Function.update h e y) z + (if h e = z then 1 else 0) =
      out H h z + (if y = z then 1 else 0) := by
  have key : ∀ h' : Sym2 W → W, out H h' z =
      #{e' ∈ H.edgeFinset.erase e | h' e' = z} + (if h' e = z then 1 else 0) := by
    intro h'
    unfold out
    conv_lhs => rw [← Finset.insert_erase he, Finset.filter_insert]
    split_ifs with h1
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have h2 : ({e' ∈ H.edgeFinset.erase e | Function.update h e y e' = z} : Finset (Sym2 W)) =
      {e' ∈ H.edgeFinset.erase e | h e' = z} := by
    refine Finset.filter_congr fun e' he' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [key, key h, h2, Function.update_self]
  omega

open Classical in
/-- Flipping the assignment along a walk changes the parity at its two ends only. -/
lemma flip_walk {u w : W} (p : H.Walk u w) : ∀ h : Sym2 W → W, (∀ e ∈ H.edgeFinset, h e ∈ e) →
    ∃ h' : Sym2 W → W, (∀ e ∈ H.edgeFinset, h' e ∈ e) ∧ ∀ z,
      (out H h' z) % 2 = (out H h z + (if u = z then 1 else 0) + (if w = z then 1 else 0)) % 2 := by
  induction p with
  | nil =>
    intro h hh
    exact ⟨h, hh, fun z => by split_ifs <;> omega⟩
  | @cons u x w hux p ih =>
    intro h hh
    obtain ⟨h₁, hh₁, hp₁⟩ := ih h hh
    have he : s(u, x) ∈ H.edgeFinset := by simpa using hux
    have hor : h₁ s(u, x) = u ∨ h₁ s(u, x) = x := by simpa using hh₁ _ he
    obtain ⟨y, hy, hyx⟩ : ∃ y, y ∈ s(u, x) ∧ ∀ z, ((if h₁ s(u, x) = z then 1 else 0) +
        (if y = z then 1 else 0)) = (if u = z then 1 else 0) + (if x = z then 1 else 0) := by
      rcases hor with h1 | h1
      · exact ⟨x, by simp, fun z => by rw [h1]⟩
      · exact ⟨u, by simp, fun z => by rw [h1, add_comm]⟩
    refine ⟨Function.update h₁ s(u, x) y, fun e he' => ?_, fun z => ?_⟩
    · by_cases hee : e = s(u, x)
      · rw [hee, Function.update_self]; exact hy
      · rw [Function.update_of_ne hee]; exact hh₁ e he'
    · have h1 := out_update (h := h₁) he y z
      have h2 := hyx z
      have h3 := hp₁ z
      split_ifs at * <;> omega

open Classical in
/-- In a connected graph the edges can be assigned to end-vertices with at most one odd load. -/
lemma exists_even_assignment (hH : H.Connected) : ∃ h : Sym2 W → W, (∀ e ∈ H.edgeFinset, h e ∈ e) ∧
    #{u | out H h u % 2 = 1} ≤ 1 := by
  let 𝒮 : Set ℕ := {n | ∃ h : Sym2 W → W, (∀ e ∈ H.edgeFinset, h e ∈ e) ∧
    #{u | out H h u % 2 = 1} = n}
  have hne : 𝒮.Nonempty := ⟨_, fun e => (Quot.out e).1, fun e _ => Sym2.out_fst_mem e, rfl⟩
  obtain ⟨h, hh, hc⟩ := Nat.sInf_mem hne
  refine ⟨h, hh, ?_⟩
  by_contra! hlt
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨p⟩ := hH.preconnected u w
  obtain ⟨h', hh', hp⟩ := flip_walk p h hh
  have hmin : #{u | out H h u % 2 = 1} ≤ #{u | out H h' u % 2 = 1} := by
    rw [hc]; exact Nat.sInf_le ⟨h', hh', rfl⟩
  refine absurd hmin (not_le.mpr (Finset.card_lt_card ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
  refine (Finset.ssubset_iff_of_subset fun z hz => ?_).mpr ⟨u, by simp [hu], ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h1 := hp z
    by_cases huz : u = z
    · subst huz; exact hu
    · by_cases hwz : w = z
      · subst hwz; exact hw
      · simp only [huz, hwz, ite_false] at h1; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hp u
    simp only [ite_true, huw.symm, ite_false] at h1
    omega

open Classical in
lemma sum_out (h : Sym2 W → W) : ∑ u, out H h u = #H.edgeFinset :=
  (Finset.card_eq_sum_card_fiberwise (f := h) (t := Finset.univ) fun _ _ => by simp).symm

open Classical in
lemma sum_dg_le {A : Finset W} (h : Sym2 W → W) (hh : ∀ e ∈ H.edgeFinset, h e ∈ e) :
    ∑ w ∈ A, dg H A w ≤ 2 * ∑ u ∈ A, out H h u := by
  have h1 : ∀ w ∈ A, dg H A w ≤ out H h w + #{u ∈ A | H.Adj w u ∧ h s(w, u) = u} := by
    intro w _
    have hsub : ({u ∈ A | H.Adj w u} : Finset W) ⊆
        ({u ∈ A | H.Adj w u ∧ h s(w, u) = w} : Finset W) ∪
        ({u ∈ A | H.Adj w u ∧ h s(w, u) = u} : Finset W) := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      have := hh s(w, u) (by simpa using hu2)
      rw [Sym2.mem_iff] at this
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact this.imp (fun e => ⟨hu1, hu2, e⟩) fun e => ⟨hu1, hu2, e⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ?_ _))
    refine Finset.card_le_card_of_injOn (fun u => s(w, u)) ?_ ?_
    · intro u hu
      have := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨by simpa using this.1, this.2⟩
    · intro u _ u' _ huu
      rcases Sym2.eq_iff.mp huu with ⟨-, h⟩ | ⟨h1, h2⟩
      exacts [h, h2.trans h1]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  refine Nat.add_le_add_left ?_ _
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.card_filter]
  refine Finset.card_le_card_of_injOn (fun w => s(w, u)) ?_ ?_
  · intro w hw
    have := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨by simpa using this.1, this.2⟩
  · intro w _ w' _ hww
    rcases Sym2.eq_iff.mp hww with ⟨h, -⟩ | ⟨h1, h2⟩
    exacts [h, h1.trans h2]

open Classical in
/-- Let `H` be a finite connected graph with `m` edges. For `s : ℕ` with `2 * s ≤ m`, there is
a set `B` of at most `(m + 1) / 2 - s` vertices such that at most `4 * s + 2` edges avoid `B`. -/
lemma exists_near_cover (hH : H.Connected) (s : ℕ) (hs : 4 * s ≤ ∑ w, dH H w) : ∃ B : Finset W,
    4 * #B + 4 * s ≤ ∑ w, dH H w + 2 ∧ ∑ w ∈ Bᶜ, dg H Bᶜ w ≤ 8 * s + 4 := by
  obtain ⟨h, hh, hodd⟩ := exists_even_assignment hH
  have hm : ∑ w, dH H w = 2 * #H.edgeFinset := by
    rw [sum_dH, ← Set.ncard_coe_finset, coe_edgeFinset]
  set B₀ : Finset W := {u | 0 < out H h u} with hB₀
  have hsum : ∑ u ∈ B₀, out H h u = #H.edgeFinset := by
    rw [← sum_out h]
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    simpa [hB₀] using hu
  have h2 : 2 * #B₀ ≤ #H.edgeFinset + 1 := by
    have h3 : ∑ u ∈ B₀, 2 ≤ ∑ u ∈ B₀, (out H h u + if out H h u % 2 = 1 then 1 else 0) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have := (Finset.mem_filter.mp hu).2
      split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, hsum, ← Finset.card_filter] at h3
    have h4 : #{u ∈ B₀ | out H h u % 2 = 1} ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hodd
    omega
  -- delete some vertices from the cover
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := B₀)
    (n := #B₀ - ((#H.edgeFinset + 1) / 2 - s)) (Nat.sub_le _ _)
  have hJs : #J ≤ s := by omega
  have hc := Finset.card_sdiff_add_card_eq_card hJ
  refine ⟨B₀ \ J, by omega, ?_⟩
  refine (sum_dg_le h hh).trans ?_
  have h5 : ∑ u ∈ (B₀ \ J)ᶜ, out H h u = ∑ u ∈ J, out H h u := by
    symm
    refine Finset.sum_subset (fun u hu => by simp [hu]) fun u hu huJ => ?_
    simp only [Finset.mem_compl, Finset.mem_sdiff, not_and, not_not] at hu
    by_contra hne
    exact huJ (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  rw [h5]
  -- the excess over two is small
  have h6 : ∑ u ∈ J, out H h u + 2 * #(B₀ \ J) ≤ #H.edgeFinset + 1 := by
    have h7 : ∑ u ∈ B₀ \ J, 2 ≤
        ∑ u ∈ B₀ \ J, (out H h u + if out H h u % 2 = 1 then 1 else 0) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
      split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.card_filter] at h7
    have h4 : #{u ∈ B₀ \ J | out H h u % 2 = 1} ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hodd
    have h8 := Finset.sum_sdiff (f := out H h) hJ
    omega
  by_cases hJ0 : #J = 0
  · rw [Finset.card_eq_zero.mp hJ0]; simp
  · omega

end Cover

end

/-! ## The high-degree case -/

section

variable {k : ℕ}

section Split

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The neighbours of `v`. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := {x | G.Adj v x}

open Classical in
/-- The vertices at distance more than two from `v`. -/
noncomputable def far (G : SimpleGraph V) (v : V) : Finset V :=
  (insert v (nb G v ∪ second G Finset.univ v))ᶜ

open Classical in
lemma card_nb (v : V) : #(nb G v) = dg G Finset.univ v := rfl

lemma nb_far {v x y : V} (hx : x ∈ nb G v) (hy : y ∈ far G v) : ¬ G.Adj x y := by
  classical
  intro hxy
  have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
  simp only [far, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, not_or] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  refine h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun h => h2 ?_, x, by simp, hvx, hxy⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

open Classical in
lemma nb_far_disjoint (v : V) : Disjoint (nb G v) (far G v) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [far, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, not_or] at hx'
  exact hx'.2.1 hx

lemma card_parts (v : V) :
    #(nb G v) + #(second G Finset.univ v) + #(far G v) + 1 = Fintype.card V := by
  classical
  have h1 : Disjoint (nb G v) (second G Finset.univ v) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2.2.1 (Finset.mem_filter.mp hx).2
  have h2 : v ∉ nb G v ∪ second G Finset.univ v := by
    simp [nb, second]
  have h3 := Finset.card_add_card_compl (insert v (nb G v ∪ second G Finset.univ v))
  rw [Finset.card_insert_of_notMem h2, Finset.card_union_of_disjoint h1] at h3
  unfold far
  omega

open Classical in
lemma dg_union_far {C : ℕ} {v x : V} (hx : x ∈ low G C (nb G v)) :
    dg G (low G C (nb G v) ∪ far G v) x ≤ C := by
  refine le_trans ?_ (low_dg hx).le
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
  rcases Finset.mem_union.mp h1 with h1 | h1
  · exact Finset.mem_filter.mpr ⟨h1, h2⟩
  · exact absurd h2 (nb_far (low_subset _ _ hx) h1)

open Classical in
lemma dg_union_far' {C : ℕ} {v x : V} (hx : x ∈ far G v) :
    dg G (low G C (nb G v) ∪ far G v) x ≤ dg G (far G v) x := by
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
  rcases Finset.mem_union.mp h1 with h1 | h1
  · exact absurd h2.symm (nb_far (low_subset _ _ h1) hx)
  · exact Finset.mem_filter.mpr ⟨h1, h2⟩

open Classical in
lemma card_union_far (C : ℕ) (v : V) :
    #(low G C (nb G v) ∪ far G v) = #(low G C (nb G v)) + #(far G v) :=
  Finset.card_union_of_disjoint ((nb_far_disjoint v).mono_left (low_subset _ _))

open Classical in
lemma sp_nb (hk : 5 ≤ k) (hG : ¬ cycleGraph k ⊑ G) (v : V) : Sp G k (nb G v) :=
  sp_nbhd (by omega) hG fun _ hx => (Finset.mem_filter.mp hx).2

end Split

open Classical in
lemma card_high {W : Type*} [Fintype W] {H : SimpleGraph W} {N D : ℕ} (hdeg : ∑ w, dH H w ≤ N) :
    D * #{w | D < dH H w} ≤ N :=
  (Nat.mul_le_mul_right _ (Nat.le_succ D)).trans (card_large_degree (A := Finset.univ) hdeg)

/-- `low` loses little. -/
lemma low_loss' {V : Type*} {G : SimpleGraph V} {Z : Finset V} (hk : 0 < k) (hZ : Sp G k Z)
    (e : ℕ) : 2 * e * #Z ≤ 2 * e * #(low G (4 * k * e) Z) + #Z := by
  classical
  have h := hZ.low_card (C := 4 * k * e)
  have h2 : 2 * k * (2 * e * #Z) ≤ 2 * k * (2 * e * #(low G (4 * k * e) Z) + #Z) := by linarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma arith_high1 {N e s x b h : ℕ} (he : 0 < e) (hN : 100 * e ≤ N)
    (hs : 2 * N < e * (s + 1)) (hx : N * e ≤ 4 * e * x + 4 * N) (hb : 4 * b + 4 * s ≤ N + 2)
    (hh : 4 * e * h ≤ N) : 4 * e * (b + h) + N ≤ 4 * e * x := by
  classical
  have h1 : e * (4 * b + 4 * s) ≤ e * (N + 2) := Nat.mul_le_mul_left _ hb
  nlinarith

private lemma arith_high2 {N E e c s r x y : ℕ} (he : e = 32 * c * E)
    (hs : e * s ≤ 2 * N) (hN : 100 * c * E ≤ N) (hx : 2 * E * x + N < E * N)
    (hy : 2 * E * y + N < E * N) (hsum : x + y + r + 1 = N) : c * (8 * s + 4) ≤ r := by
  classical
  have h1 : N < E * (r + 1) := by nlinarith
  have h2 : E * (c * (8 * s + 4)) < E * (r + 1) := by
    refine lt_of_le_of_lt ?_ h1
    subst he
    nlinarith
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

private lemma arith_high3 {N E e n x l y r M : ℕ} (hE : 0 < E) (he : 32 * E ≤ e) (hn : 2 * n ≤ N)
    (hl : 2 * (4 * e) * x ≤ 2 * (4 * e) * l + x) (hy : 2 * E * y + N < E * N)
    (hsum : x + y + r + 1 = N) (hN : 8 * E * (M + 3) ≤ N) : n + M ≤ l + r := by
  classical
  have h1 : x ≤ l + N / (8 * e) + 1 := by
    have h2 : 8 * e * x ≤ 8 * e * (l + N / (8 * e) + 1) := by
      have := Nat.lt_mul_div_succ N (show 0 < 8 * e by omega)
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have h3 : N / (8 * e) ≤ N / (8 * E) := Nat.div_le_div_left (by omega) (by omega)
  have h4 : 8 * E * (N / (8 * E)) ≤ N := Nat.mul_div_le _ _
  have h5 : 8 * E * (n + M) ≤ 8 * E * (l + r) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

open Classical in
/-- **A vertex of degree about `N / 4` or more**, when no sparse set has almost `N / 2` vertices. -/
lemma case_high (hk : 5 ≤ k) (E : ℕ) (hE : 0 < E) : ∃ e N₁ : ℕ, 0 < e ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected →
        N₁ ≤ Fintype.card V → ∑ w, dH H w ≤ Fintype.card V → 2 * Fintype.card W ≤ Fintype.card V →
        (∀ Y : Finset V, Sp G k Y → 2 * E * #Y + Fintype.card V < E * Fintype.card V) →
        ∀ v : V, Fintype.card V * e ≤ 4 * e * dg G Finset.univ v + 4 * Fintype.card V →
          H ⊑ Gᶜ := by
  obtain ⟨c, N₂, hc, hany⟩ := host_any hk
  obtain ⟨e, he⟩ : ∃ e, e = 32 * c * E := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨N₃, hsp⟩ := host_sp hk (4 * e) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * e * (4 * k * (4 * e)) := ⟨_, rfl⟩
  refine ⟨e, E * (N₂ + 1) + N₃ + 100 * e + 100 * c * E + 8 * E * (M + 3), he0, ?_⟩
  intro V _ G hG W _ H hH hNN hdeg hn hY v hv
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  rw [hN] at hNN hdeg hn hY hv
  have n1 : E * (N₂ + 1) ≤ N := by omega
  have n2 : N₃ ≤ N := by omega
  have n3 : 100 * e ≤ N := by omega
  have n4 : 100 * c * E ≤ N := by omega
  have n5 : 8 * E * (M + 3) ≤ N := by omega
  clear hNN
  have hparts := card_parts (G := G) v
  rw [hN] at hparts
  have hXs := hY _ (sp_nb hk hG v)
  have hYs := hY _ (sp_second' hk hG Finset.univ v)
  have hXN : #(nb G v) ≤ N := by omega
  have hRc : N < E * (#(far G v) + 1) := by nlinarith
  have hs1 : e * (2 * N / e) ≤ 2 * N := Nat.mul_div_le _ _
  have hs2 : 2 * N < e * (2 * N / e + 1) := Nat.lt_mul_div_succ _ he0
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * N / e := ⟨_, rfl⟩
  rw [← hs] at hs1 hs2
  have hcs : c * (8 * s + 4) ≤ #(far G v) := arith_high2 he hs1 n4 hXs hYs hparts
  have hN₂R : N₂ ≤ #(far G v) := by
    have : E * (N₂ + 1) < E * (#(far G v) + 1) := lt_of_le_of_lt n1 hRc
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  by_cases hsmall : 4 * s ≤ ∑ w, dH H w
  swap
  · -- `H` is tiny
    push Not at hsmall
    have hW : Fintype.card W ≤ ∑ w, dH H w + 1 := by
      have h1 := hH.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
      rw [sum_dH]; omega
    obtain ⟨f, hf, -⟩ := hany V G hG W H Finset.univ (far G v) hN₂R
      (by rw [Finset.card_univ]; exact (Nat.mul_le_mul_left _ (by omega)).trans hcs)
      ((Nat.mul_le_mul_left _ (by omega)).trans hcs)
    exact hf.isContained
  obtain ⟨B₂, hB₂, hB₂'⟩ := exists_near_cover hH s hsmall
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * e := ⟨_, rfl⟩
  have hhigh : 4 * e * #({w | D < dH H w} : Finset W) ≤ N := by
    rw [← hD]; exact card_high (H := H) (D := D) hdeg
  set B₃ : Finset W := B₂ ∪ ({w | D < dH H w} : Finset W) with hB₃
  have hB₃c : #B₃ ≤ #B₂ + #({w | D < dH H w} : Finset W) := Finset.card_union_le _ _
  obtain ⟨f, hf, hfX⟩ := hsp V G hG W H N n2 hdeg B₃ (nb G v) (sp_nb hk hG v) (by
    have h1 := arith_high1 he0 n3 hs2 hv (by omega : 4 * #B₂ + 4 * s ≤ N + 2) hhigh
    rw [card_nb]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB₃c) _).trans h1) hXN
  -- the few remaining edges go to `far`
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : SimpleGraph W, ∀ u w, H₁.Adj u w ↔ H.Adj u w ∧ u ∉ B₃ ∧ w ∉ B₃ :=
    ⟨{ Adj := fun u w => H.Adj u w ∧ u ∉ B₃ ∧ w ∉ B₃
       symm := ⟨fun u w ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
       loopless := ⟨fun u h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hsum₁ : ∑ w, dH H₁ w ≤ 8 * s + 4 := by
    refine le_trans ?_ hB₂'
    rw [← Finset.sum_subset (Finset.subset_univ B₂ᶜ)]
    · refine Finset.sum_le_sum fun w _ => Finset.card_le_card fun u hu => ?_
      obtain ⟨h1, -, h3⟩ := (hH₁ _ _).mp (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun h => h3 (Finset.mem_union_left _ h), h1⟩
    · intro w _ hw
      rw [Finset.mem_compl, not_not] at hw
      rw [dH, dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u _ h => ((hH₁ _ _).mp h).2.1 (Finset.mem_union_left _ hw)
  set K₁ : Finset W := {w | 1 ≤ dH H₁ w} with hK₁
  have hK₁c : #K₁ ≤ 8 * s + 4 := by
    refine le_trans ?_ hsum₁
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  obtain ⟨g, hg, hgR⟩ := hany V G hG W H₁ K₁ (far G v) hN₂R
    ((Nat.mul_le_mul_left _ hK₁c).trans hcs) ((Nat.mul_le_mul_left _ hsum₁).trans hcs)
  have hK₁B : ∀ w ∈ K₁, w ∉ B₃ := by
    intro w hw
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hw).2
    exact ((hH₁ _ _).mp (Finset.mem_filter.mp hu).2).2.1
  have hK₁n : ∀ w u, w ∉ B₃ → u ∉ B₃ → H.Adj w u → w ∈ K₁ := by
    intro w u hw hu hwu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨u, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH₁ _ _).mpr ⟨hwu, hw, hu⟩⟩
  let φ : W → V := fun w => if w ∈ B₃ then f w else g w
  have φ1 : ∀ w ∈ B₃, φ w = f w := fun w h => ite_eq_left h
  have φ2 : ∀ w ∉ B₃, φ w = g w := fun w h => ite_eq_right h
  have hφ : PE H G (B₃ ∪ K₁) φ := by
    have hfn : ∀ w ∈ B₃, f w ∈ nb G v := fun w hw => low_subset _ _ (hfX w hw)
    constructor
    · intro a ha b hb hab
      by_cases ha' : a ∈ B₃ <;> by_cases hb' : b ∈ B₃
      · rw [φ1 a ha', φ1 b hb'] at hab; exact hf.1 a ha' b hb' hab
      · rw [φ1 a ha', φ2 b hb'] at hab
        have hbK : b ∈ K₁ := (Finset.mem_union.mp hb).resolve_left hb'
        exact absurd (hgR b hbK) (Finset.disjoint_left.mp (nb_far_disjoint v) (hab ▸ hfn a ha'))
      · rw [φ2 a ha', φ1 b hb'] at hab
        have haK : a ∈ K₁ := (Finset.mem_union.mp ha).resolve_left ha'
        exact absurd (hgR a haK) (Finset.disjoint_left.mp (nb_far_disjoint v)
          (hab.symm ▸ hfn b hb'))
      · rw [φ2 a ha', φ2 b hb'] at hab
        exact hg.1 a ((Finset.mem_union.mp ha).resolve_left ha') b
          ((Finset.mem_union.mp hb).resolve_left hb') hab
    · intro a ha b hb hab
      by_cases ha' : a ∈ B₃ <;> by_cases hb' : b ∈ B₃
      · rw [φ1 a ha', φ1 b hb']; exact hf.2 a ha' b hb' hab
      · rw [φ1 a ha', φ2 b hb']
        exact nb_far (hfn a ha') (hgR b ((Finset.mem_union.mp hb).resolve_left hb'))
      · rw [φ2 a ha', φ1 b hb']
        exact fun h => nb_far (hfn b hb') (hgR a ((Finset.mem_union.mp ha).resolve_left ha')) h.symm
      · rw [φ2 a ha', φ2 b hb']
        exact hg.2 a ((Finset.mem_union.mp ha).resolve_left ha') b
          ((Finset.mem_union.mp hb).resolve_left hb') ((hH₁ _ _).mpr ⟨hab, ha', hb'⟩)
  -- the rest only has neighbours in `B₃`
  obtain ⟨φ', hφ', -, -⟩ := hφ.greedy (T := (B₃ ∪ K₁)ᶜ) disjoint_compl_right
    (fun _ => low G (4 * k * (4 * e)) (nb G v) ∪ far G v) (by
      intro T' hT' ⟨w, hw⟩
      refine ⟨w, hw, fun g' _ hg'A _ => ?_⟩
      have hwn := Finset.mem_compl.mp (hT' hw)
      rw [Finset.mem_union, not_or] at hwn
      refine exists_free (fun _ => 4 * k * (4 * e)) (fun a ha hwa => ?_) ?_
      · have haB : a ∈ B₃ := by
          by_contra h
          exact hwn.2 (hK₁n w a hwn.1 h hwa)
        rw [hg'A a (Finset.mem_union_left _ haB), φ1 a haB]
        exact dg_union_far (hfX a haB)
      · have c1 : #((B₃ ∪ K₁) ∪ T'.erase w) < Fintype.card W := by
          rw [← Finset.card_univ]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
            ⟨w, Finset.mem_univ _, ?_⟩)
          simp [hwn.1, hwn.2]
        have hwD : dH H w ≤ D := by
          by_contra! h
          exact hwn.1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have c2 : ∑ a ∈ (B₃ ∪ K₁) ∪ T'.erase w with H.Adj w a, 4 * k * (4 * e) ≤ M := by
          rw [Finset.sum_const, smul_eq_mul, hM, ← hD]
          exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ _))) hwD)
        have c3 : Fintype.card W + M ≤ #(low G (4 * k * (4 * e)) (nb G v)) + #(far G v) :=
          arith_high3 hE (by rw [he]; nlinarith) hn
            (low_loss' (by omega) (sp_nb hk hG v) (4 * e)) hYs hparts n5
        rw [card_union_far]
        omega)
  rw [Finset.union_compl] at hφ'
  exact hφ'.isContained

/-! ### Smaller maximum degree -/

open Classical in
lemma Sp.union {V : Type*} {G : SimpleGraph V} {D : ℕ} {A B : Finset V} (hA : Sp G D A)
    (hB : Sp G D B) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : Sp G D (A ∪ B) := by
  intro S hS hSn
  by_cases hSA : (S ∩ A).Nonempty
  · obtain ⟨x, hx, hxd⟩ := hA (S ∩ A) Finset.inter_subset_right hSA
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    refine ⟨x, hx1, lt_of_le_of_lt (Finset.card_le_card fun y hy => ?_) hxd⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hy1, ?_⟩, hy2⟩
    exact (Finset.mem_union.mp (hS hy1)).resolve_right fun hyB => h x hx2 y hyB hy2
  · refine hB S (fun x hx => ?_) hSn
    exact (Finset.mem_union.mp (hS hx)).resolve_left fun hxA =>
      hSA ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩

open Classical in
/-- Vertices of large degree on a sparse set `Z`, the others greedily. -/
lemma threshold (hk : 5 ≤ k) (e : ℕ) (he : 0 < e) : ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V), ¬ cycleGraph k ⊑ G → ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card V → ∑ w, dH H w ≤ Fintype.card V → ∀ Δ q : ℕ,
      (∀ x : V, dg G Finset.univ x ≤ Δ) → Fintype.card W + q * Δ ≤ Fintype.card V →
      ∀ Z : Finset V, Sp G k Z → e * #{w | q < dH H w} + Fintype.card V ≤ e * #Z → H ⊑ Gᶜ := by
  obtain ⟨N₀, hsp⟩ := host_sp hk e he
  refine ⟨N₀, fun V _ G hG W _ H hN hdeg Δ q hΔ hq Z hZ hZc => ?_⟩
  set B : Finset W := {w | q < dH H w} with hB
  obtain ⟨f, hf, -⟩ := hsp V G hG W H _ hN hdeg B Z hZ hZc (Finset.card_le_univ _)
  obtain ⟨g, hg, -, -⟩ := hf.greedy (T := Bᶜ) disjoint_compl_right (fun _ => Finset.univ) (by
    intro T' hT' ⟨w, hw⟩
    refine ⟨w, hw, fun g _ _ _ => exists_free (fun _ => Δ) (fun a _ _ => hΔ _) ?_⟩
    have hwB := Finset.mem_compl.mp (hT' hw)
    have hwq : dH H w ≤ q := by
      by_contra! h
      exact hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have c1 : #(B ∪ T'.erase w) < Fintype.card W := by
      rw [← Finset.card_univ]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨w, Finset.mem_univ _, ?_⟩)
      simp [hwB]
    have c2 : ∑ a ∈ B ∪ T'.erase w with H.Adj w a, Δ ≤ q * Δ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_univ _))) hwq)
    rw [Finset.card_univ]
    omega)
  rw [Finset.union_compl] at hg
  exact hg.isContained

lemma arith_low1 {N n Δ q b : ℕ} (hq : q = (N - n) / Δ) (hΔ : 0 < Δ) (hn : 2 * n ≤ N)
    (h4 : 4 * Δ ≤ N) (hb : q * b + n ≤ N) : 2 * b ≤ 3 * Δ := by
  classical
  have h1 : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hΔ]; omega
  have h2 : N - n < Δ * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ hΔ
  have h3 : q * b < Δ * (q + 1) := by omega
  have h5 : q * (2 * b) ≤ q * (3 * Δ) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

lemma arith_low2 {N e s₀ q Δ b h : ℕ}
    (hq : e * N + 2 * N ≤ 2 * e * (q + 2) * Δ) (hqs : q + 2 ≤ s₀) (hb : 2 * (q + 2) * b ≤ N)
    (hh : 4 * s₀ * e * h ≤ N) : 4 * s₀ * e * (b + h) + N ≤ 4 * s₀ * e * Δ := by
  classical
  have h1 : 2 * (q + 2) * (4 * s₀ * e * (b + h) + N) ≤ 2 * (q + 2) * (4 * s₀ * e * Δ) := by
    have e1 : 4 * s₀ * e * (2 * (q + 2) * b) ≤ 4 * s₀ * e * N := Nat.mul_le_mul_left _ hb
    have e2 : 2 * (q + 2) * (4 * s₀ * e * h) ≤ 2 * (q + 2) * N := Nat.mul_le_mul_left _ hh
    have e3 : 4 * s₀ * (e * N + 2 * N) ≤ 4 * s₀ * (2 * e * (q + 2) * Δ) := Nat.mul_le_mul_left _ hq
    have e4 : (q + 2) * N ≤ s₀ * N := Nat.mul_le_mul_right _ hqs
    nlinarith
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

lemma arith_low3 {N n Δ Δ₂ e s₀ q x l y r M : ℕ} (he : 0 < e) (hs₀ : 0 < s₀)
    (hn : 2 * n ≤ N) (hq : e * (q + 3) * Δ + N ≤ e * N) (hqs : q + 2 ≤ s₀)
    (hy : 2 * (16 * s₀ * e) * y ≤ 3 * (16 * s₀ * e) * Δ + 2 * N)
    (hz : 2 * (16 * s₀ * e) * Δ₂ ≤ (16 * s₀ * e) * Δ + 2 * N) (hx : x = Δ)
    (hl : 2 * (4 * s₀ * e) * x ≤ 2 * (4 * s₀ * e) * l + x)
    (hsum : x + y + r + 1 = N) (hM : 32 * s₀ * e * (M + 3) ≤ N) :
    n + (q * Δ₂ + M) ≤ l + r := by
  classical
  subst hx
  have e1 : x ≤ l + N / (8 * s₀ * e) + 1 := by
    have h2 : 8 * s₀ * e * x ≤ 8 * s₀ * e * (l + N / (8 * s₀ * e) + 1) := by
      have := Nat.lt_mul_div_succ N (show 0 < 8 * s₀ * e by positivity)
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have e2 : 8 * s₀ * e * (N / (8 * s₀ * e)) ≤ N := Nat.mul_div_le _ _
  have h1 : 32 * s₀ * e * (n + (q * Δ₂ + M)) ≤ 32 * s₀ * e * (l + r) := by
    have a1 : 16 * s₀ * e * (2 * n) ≤ 16 * s₀ * e * N := Nat.mul_le_mul_left _ hn
    have a2 : q * (2 * (16 * s₀ * e) * Δ₂) ≤ q * ((16 * s₀ * e) * x + 2 * N) :=
      Nat.mul_le_mul_left _ hz
    have a3 : 16 * s₀ * (e * (q + 3) * x + N) ≤ 16 * s₀ * (e * N) := Nat.mul_le_mul_left _ hq
    have a4 : (q + 2) * N ≤ s₀ * N := Nat.mul_le_mul_right _ hqs
    have a5 : 32 * s₀ * e * (x + y + r + 1) = 32 * s₀ * e * N := by rw [hsum]
    have a6 : 32 * s₀ * e * x ≤ 32 * s₀ * e * (l + N / (8 * s₀ * e) + 1) :=
      Nat.mul_le_mul_left _ e1
    have a7 : N ≤ s₀ * N := Nat.le_mul_of_pos_left _ hs₀
    nlinarith
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

end

/-! ## Bounds for cycles of length at least five -/

section

variable {k : ℕ}

private lemma exists_level {N e s₀ Δ : ℕ} (he : 0 < e) (hN : 0 < N) (h4 : 4 * e * Δ + 4 * N < e * N)
    (hs : N < s₀ * Δ) : ∃ q, 1 ≤ q ∧ e * N + 2 * N ≤ 2 * e * (q + 2) * Δ ∧
      e * (q + 3) * Δ + N ≤ e * N ∧ q + 2 ≤ s₀ := by
  classical
  have hΔ : 0 < Δ := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · subst h; omega
    · exact h
  let P : ℕ → Prop := fun q => 1 ≤ q ∧ e * N + 2 * N ≤ 2 * e * (q + 2) * Δ
  have hP : ∃ q, P q := by
    refine ⟨2 * N + 1, by omega, ?_⟩
    have h1 : 2 * e * (2 * N + 1 + 2) * 1 ≤ 2 * e * (2 * N + 1 + 2) * Δ := Nat.mul_le_mul_left _ hΔ
    have h2 : N ≤ e * N := Nat.le_mul_of_pos_left _ he
    nlinarith
  obtain ⟨h1, h2⟩ := Nat.find_spec hP
  set q := Nat.find hP with hq
  have h3 : e * (q + 3) * Δ + N ≤ e * N := by
    rcases h1.eq_or_lt with h | h
    · rw [← h]; nlinarith
    · have h5 : ¬ P (q - 1) := Nat.find_min hP (by omega)
      have h6 : 2 * e * (q - 1 + 2) * Δ < e * N + 2 * N := by
        by_contra! h7
        exact h5 ⟨by omega, h7⟩
      obtain ⟨t, ht⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
      rw [ht] at h6 ⊢
      have h7 : t + 2 - 1 + 2 = t + 3 := by omega
      rw [h7] at h6
      nlinarith
  refine ⟨q, h1, h2, h3, ?_⟩
  have h5 : e * ((q + 3) * Δ) < e * (s₀ * Δ) := by nlinarith
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  have h7 := Nat.lt_of_mul_lt_mul_right h6
  omega

open Classical in
/-- **Maximum degree between a constant fraction of `N` and about `N / 4`.** -/
lemma case_low (hk : 5 ≤ k) (e s₀ : ℕ) (he : 0 < e) (hs₀ : 0 < s₀) : ∃ N₁ : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected → 3 ≤ Fintype.card W →
        N₁ ≤ Fintype.card V → ∑ w, dH H w ≤ Fintype.card V → 2 * Fintype.card W ≤ Fintype.card V →
        ∀ v : V, (∀ x : V, dg G Finset.univ x ≤ dg G Finset.univ v) →
          4 * e * dg G Finset.univ v + 4 * Fintype.card V < e * Fintype.card V →
          Fintype.card V < s₀ * dg G Finset.univ v → H ⊑ Gᶜ := by
  obtain ⟨N₂, hthr⟩ := threshold hk (16 * s₀ * e) (by positivity)
  obtain ⟨N₃, hsp⟩ := host_sp hk (4 * s₀ * e) (by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * k * (4 * s₀ * e) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * s₀ * e := ⟨_, rfl⟩
  refine ⟨N₂ + N₃ + 1 + 32 * s₀ * e * (D * C + 3), ?_⟩
  intro V _ G hG W _ H hH hW hNN hdeg hn v hmax hlow hbig
  by_contra hcon
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  have hthr' := hthr V G hG W H (by omega) hdeg (dg G Finset.univ v)
  have hparts := card_parts (G := G) v
  rw [card_nb] at hparts
  rw [hN] at hNN hdeg hn hlow hbig hparts hthr'
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, dg G Finset.univ v = Δ := ⟨_, rfl⟩
  rw [hΔ] at hmax hlow hbig hthr' hparts
  have n0 : 0 < N := by omega
  have n2 : N₃ ≤ N := by omega
  have n3 : 32 * s₀ * e * (D * C + 3) ≤ N := by omega
  clear hNN
  have hΔ0 : 0 < Δ := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · subst h; omega
    · exact h
  have hΔN : 4 * Δ ≤ N := by
    have : e * (4 * Δ) < e * N := by nlinarith
    exact (Nat.lt_of_mul_lt_mul_left this).le
  -- every sparse set has at most about `3Δ/2` vertices
  have hsmall : ∀ Z : Finset V, Sp G k Z →
      2 * (16 * s₀ * e) * #Z ≤ 3 * (16 * s₀ * e) * Δ + 2 * N := by
    intro Z hZ
    set q := (N - Fintype.card W) / Δ with hq
    have h1 := card_above (H := H) (one_le_dH hH (by omega)) q
    have h2 := arith_low1 hq hΔ0 hn hΔN (h1.trans hdeg)
    by_contra! h3
    refine hcon (hthr' q hmax ?_ Z hZ ?_)
    · have h5 : q * Δ ≤ N - Fintype.card W := Nat.div_mul_le_self _ _
      omega
    · nlinarith [Nat.mul_le_mul_left (16 * s₀ * e) h2]
  have hy := hsmall _ (sp_second' hk hG Finset.univ v)
  obtain ⟨Δ₂, hΔ₂, hz⟩ : ∃ Δ₂, (∀ x ∈ far G v, dg G (far G v) x ≤ Δ₂) ∧
      2 * (16 * s₀ * e) * Δ₂ ≤ (16 * s₀ * e) * Δ + 2 * N := by
    rcases (far G v).eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h], by simp⟩
    · obtain ⟨u, hu, humax⟩ := Finset.exists_max_image (far G v) (dg G (far G v)) h
      refine ⟨dg G (far G v) u, humax, ?_⟩
      have h1 : Sp G k (nb G v ∪ {y ∈ far G v | G.Adj u y}) :=
        (sp_nb hk hG v).union (sp_nbhd (by omega) hG fun x hx => (Finset.mem_filter.mp hx).2)
          fun a ha b hb => nb_far ha (Finset.mem_filter.mp hb).1
      have h2 := hsmall _ h1
      rw [Finset.card_union_of_disjoint ((nb_far_disjoint v).mono_right (Finset.filter_subset _ _)),
        card_nb, hΔ] at h2
      change 2 * (16 * s₀ * e) * (Δ + dg G (far G v) u) ≤ _ at h2
      linarith
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_level he n0 hlow hbig
  obtain ⟨B₂, -, hB₂, hB₂d⟩ := exists_deg_deletion (H := H) hq1 _ Finset.univ rfl
  have hhigh : 4 * s₀ * e * #({w | D < dH H w} : Finset W) ≤ N := by
    rw [← hD]; exact card_high (H := H) (D := D) hdeg
  set B₃ : Finset W := B₂ ∪ ({w | D < dH H w} : Finset W) with hB₃
  have hB₃c : #B₃ ≤ #B₂ + #({w | D < dH H w} : Finset W) := Finset.card_union_le _ _
  obtain ⟨f, hf, hfX⟩ := hsp V G hG W H N n2 hdeg B₃ (nb G v) (sp_nb hk hG v) (by
    rw [card_nb, hΔ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB₃c) _).trans
      (arith_low2 hq2 hq4 (hB₂.trans hdeg) hhigh)) (by rw [card_nb, hΔ]; omega)
  rw [← hC] at hfX
  obtain ⟨g, hg, -, -⟩ := hf.greedy (T := B₃ᶜ) disjoint_compl_right
    (fun _ => low G C (nb G v) ∪ far G v) (by
      intro T' hT' hT'n
      obtain ⟨w, hw, hwq⟩ := hB₂d T' (fun x hx => by
        have := Finset.mem_compl.mp (hT' hx)
        rw [hB₃, Finset.mem_union, not_or] at this
        simp [this.1]) hT'n
      refine ⟨w, hw, fun g' _ hg'A hg'T => ?_⟩
      have hwB := Finset.mem_compl.mp (hT' hw)
      refine exists_free (fun a => C + if a ∈ B₃ then 0 else Δ₂) (fun a ha _ => ?_) ?_
      · by_cases haB : a ∈ B₃
        · rw [hg'A a haB, ite_eq_left haB, add_zero]
          exact dg_union_far (hfX a haB)
        · rw [ite_eq_right haB]
          have h1 := hg'T a ((Finset.mem_union.mp ha).resolve_left haB)
          rcases Finset.mem_union.mp h1 with h2 | h2
          · exact (dg_union_far h2).trans (Nat.le_add_right _ _)
          · exact ((dg_union_far' h2).trans (hΔ₂ _ h2)).trans (Nat.le_add_left _ _)
      · have c1 : #(B₃ ∪ T'.erase w) < Fintype.card W := by
          rw [← Finset.card_univ]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
            ⟨w, Finset.mem_univ _, ?_⟩)
          simp [hwB]
        have hwD : dH H w ≤ D := by
          by_contra! h
          exact hwB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have c2 : ∑ a ∈ B₃ ∪ T'.erase w with H.Adj w a, (C + if a ∈ B₃ then 0 else Δ₂) ≤
            D * C + q * Δ₂ := by
          rw [Finset.sum_add_distrib]
          refine Nat.add_le_add ?_ ?_
          · rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ _))) hwD)
          · have h1 : ∀ a ∈ ({a ∈ B₃ ∪ T'.erase w | H.Adj w a} : Finset W),
                (if a ∈ B₃ then 0 else Δ₂) = if a ∉ B₃ then Δ₂ else 0 := by
              intro a _
              split_ifs <;> simp_all
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card fun a ha => ?_) hwq)
            obtain ⟨h2, h3⟩ := Finset.mem_filter.mp ha
            obtain ⟨h4, h5⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase
              ((Finset.mem_union.mp h4).resolve_left h3), h5⟩
        have hl := low_loss' (by omega : 0 < k) (sp_nb hk hG v) (4 * s₀ * e)
        rw [← hC, card_nb, hΔ] at hl
        have c3 : Fintype.card W + (q * Δ₂ + D * C) ≤ #(low G C (nb G v)) + #(far G v) :=
          arith_low3 he hs₀ hn hq3 hq4 hy hz rfl hl hparts n3
        rw [card_union_far]
        omega)
  rw [Finset.union_compl] at hg
  exact hcon hg.isContained

/-- The bound for connected graphs. -/
def ConnectedBound (k M : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected → M ≤ H.edgeSet.ncard →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
      2 * H.edgeSet.ncard + (k - 1) / 2 ≤ Fintype.card V → H ⊑ Gᶜ

open Classical in
lemma isContained_of_induce {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (h : H ⊑ (G.induce S)ᶜ) : H ⊑ Gᶜ := by
  obtain ⟨f⟩ := h
  have inj : Function.Injective fun w => (f w).1 := Subtype.val_injective.comp f.injective
  refine ⟨⟨⟨fun w => (f w).1, fun {a b} hab => (compl_adj _ _ _).mpr ⟨inj.ne hab.ne, ?_⟩⟩, inj⟩⟩
  exact ((compl_adj _ _ _).mp (f.toHom.map_adj hab)).2

open Classical in
lemma three_le_card {W : Type*} [Fintype W] {H : SimpleGraph W} (h : 2 ≤ H.edgeSet.ncard) :
    3 ≤ Fintype.card W := by
  by_contra! hlt
  have h1 := H.card_edgeFinset_le_card_choose_two
  have h2 : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have h3 : (Fintype.card W).choose 2 ≤ (2).choose 2 := Nat.choose_le_choose 2 (by omega)
  simp at h3
  omega

theorem connected_large (hk : 5 ≤ k) : ∃ M, ConnectedBound k M := by
  classical
  obtain ⟨s, hs, hhost⟩ := host hk 3 (by norm_num)
  obtain ⟨E, N₁, hE, hhalf⟩ := near_half hk
  obtain ⟨e, N₂, he, hhigh⟩ := case_high hk E hE
  obtain ⟨N₃, hlow⟩ := case_low hk e s he hs
  refine ⟨N₁ + N₂ + N₃ + 2, fun W _ H hH hm V _ G hG hV => ?_⟩
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
    (show 2 * H.edgeSet.ncard + (k - 1) / 2 ≤ #(Finset.univ : Finset V) by simpa using hV)
  refine isContained_of_induce (S := (U : Set V)) ?_
  have hG' : ¬ cycleGraph k ⊑ G.induce (U : Set V) := fun h =>
    hG (h.trans ⟨(Embedding.induce (U : Set V)).toCopy⟩)
  have hNc : Fintype.card ↥(U : Set V) = 2 * H.edgeSet.ncard + (k - 1) / 2 := by
    rw [← hU]; simp
  generalize G.induce (U : Set V) = G' at hG' ⊢
  have hdeg : ∑ w, dH H w ≤ Fintype.card ↥(U : Set V) := by rw [sum_dH, hNc]; omega
  have hW := three_le_card (H := H) (by omega)
  have hn : 2 * Fintype.card W ≤ Fintype.card ↥(U : Set V) := by
    have h1 := hH.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
    omega
  have hpos : 0 < Fintype.card ↥(U : Set V) := by omega
  have : Nonempty ↥(U : Set V) := Fintype.card_pos_iff.mp hpos
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset ↥(U : Set V))
    (dg G' Finset.univ) Finset.univ_nonempty
  have hv : ∀ x, dg G' Finset.univ x ≤ dg G' Finset.univ v := fun x => hv x (Finset.mem_univ x)
  by_cases h1 : s * dg G' Finset.univ v ≤ Fintype.card ↥(U : Set V)
  · obtain ⟨f, hf, -⟩ := hhost _ G' hG' W H _ hdeg Finset.univ Finset.univ
      (fun x _ => (Nat.mul_le_mul_left _ (hv x)).trans h1)
      (by rw [Finset.card_univ, Finset.card_univ]; omega) (by rw [Finset.card_univ]; exact hpos)
    exact hf.isContained
  push Not at h1
  by_cases h2 : ∃ Y : Finset ↥(U : Set V), Sp G' k Y ∧
      E * Fintype.card ↥(U : Set V) ≤ 2 * E * #Y + Fintype.card ↥(U : Set V)
  · obtain ⟨Y, hY, hYc⟩ := h2
    exact hhalf _ G' hG' W H hH hW (by omega) hdeg hn Y hY hYc
  push Not at h2
  by_cases h3 : Fintype.card ↥(U : Set V) * e ≤
      4 * e * dg G' Finset.univ v + 4 * Fintype.card ↥(U : Set V)
  · exact hhigh _ G' hG' W H hH (by omega) hdeg hn h2 v h3
  · push Not at h3
    exact hlow _ G' hG' W H hH hW (by omega) hdeg hn v hv (by rw [mul_comm e]; exact h3) h1

end

/-! ## Four-cycles and large independent sets -/

section

section Colour

variable {ι : Type*} [Fintype ι] {Q : ℕ}

open Classical in
/-- Colourings constant on `S`. -/
noncomputable def monoCol (Q : ℕ) (S : Finset ι) : Finset (ι → Fin Q) :=
  {χ | ∀ x ∈ S, ∀ y ∈ S, χ x = χ y}

lemma mem_monoCol {S : Finset ι} {χ : ι → Fin Q} :
    χ ∈ monoCol Q S ↔ ∀ x ∈ S, ∀ y ∈ S, χ x = χ y := by simp [monoCol]

open Classical in
lemma monoCol_insert {S : Finset ι} (hS : S.Nonempty) {a : ι} (ha : a ∉ S) :
    #(monoCol Q (insert a S)) * Q = #(monoCol Q S) := by
  obtain ⟨s, hs⟩ := hS
  have hsa : s ≠ a := by rintro rfl; exact ha hs
  have h : #(monoCol Q (insert a S) ×ˢ (Finset.univ : Finset (Fin Q))) = #(monoCol Q S) := by
    refine Finset.card_bij' (fun p _ => Function.update p.1 a p.2)
      (fun χ _ => (Function.update χ a (χ s), χ a)) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact ha hx),
        Function.update_of_ne (by rintro rfl; exact ha hy)]
      exact h1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    · intro χ hχ
      have h1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      have key : ∀ x ∈ insert a S, Function.update χ a (χ s) x = χ s := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · rw [Function.update_of_ne (by rintro rfl; exact ha hx')]; exact h1 x hx' s hs
      intro x hx y hy
      change Function.update χ a (χ s) x = Function.update χ a (χ s) y
      rw [key x hx, key y hy]
    · rintro ⟨χ, c⟩ hp
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have h2 : χ s = χ a := h1 s (Finset.mem_insert_of_mem hs) a (Finset.mem_insert_self _ _)
      simp only [Function.update_self, Function.update_of_ne hsa, Function.update_idem, h2,
        Function.update_eq_self]
    · intro χ _
      simp
  rw [← h, Finset.card_product, Finset.card_univ, Fintype.card_fin]

lemma monoCol_card (S : Finset ι) (hS : S.Nonempty) :
    #(monoCol Q S) * Q ^ #S = Q * Q ^ Fintype.card ι := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    have : monoCol Q ({a} : Finset ι) = Finset.univ := by
      ext χ; simp [monoCol]
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [mul_comm]
  | cons a S ha hS ih =>
    rw [Finset.cons_eq_insert, Finset.card_insert_of_notMem ha, pow_succ', ← ih,
      ← monoCol_insert hS ha]
    ring

end Colour

section FourCycle

variable {V : Type*} {G : SimpleGraph V}

/-- Two vertices have at most one common neighbour. -/
def Codeg (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ∀ z w, G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w

lemma codeg_of_free (hG : ¬ cycleGraph 4 ⊑ G) : Codeg G := by
  classical
  intro x y hxy z w hxz hyz hxw hyw
  by_contra hzw
  refine hG (cycle_of_path (v := w) (by norm_num) (Walk.cons hxz (Walk.cons hyz.symm Walk.nil))
    ?_ (by simp) ?_ hxw.symm hyw)
  · simp [Walk.cons_isPath_iff, hxz.ne, hxy, hyz.ne.symm]
  · simp [hxw.ne.symm, hyw.ne.symm, Ne.symm hzw]

open Classical in
/-- Ordered pairs with a common neighbour. -/
lemma Codeg.sum_sq (hG : Codeg G) (S U : Finset V) :
    ∑ v ∈ U, dg G S v * (dg G S v - 1) ≤ #S * (#S - 1) := by
  have h1 : ∀ v, dg G S v * (dg G S v - 1) = #(({x ∈ S | G.Adj v x} : Finset V).offDiag) := by
    intro v
    rw [Finset.offDiag_card, dg, Nat.mul_sub_one]
  simp only [h1]
  rw [Nat.mul_sub_one, ← Finset.offDiag_card, ← Finset.card_biUnion]
  · refine Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ => ?_)
    exact Finset.offDiag_mono (Finset.filter_subset _ _)
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ hv hw
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hv hw
    exact hvw (hG x y hv.2.2 v w hv.1.2.symm hv.2.1.2.symm hw.1.2.symm hw.2.1.2.symm)

open Classical in
lemma Codeg.card_large (hG : Codeg G) (S U : Finset V) (D : ℕ) :
    D * D * #{v ∈ U | D < dg G S v} ≤ #S * #S := by
  calc D * D * #{v ∈ U | D < dg G S v} = ∑ _v ∈ U with D < dg G S _v, D * D := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ U with D < dg G S v, dg G S v * (dg G S v - 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have := (Finset.mem_filter.mp hv).2
        exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ ∑ v ∈ U, dg G S v * (dg G S v - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ #S * (#S - 1) := hG.sum_sq S U
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

open Classical in
/-- The total degree into `S`. -/
lemma Codeg.sum_dg (hG : Codeg G) (S U : Finset V) : ∑ v ∈ U, dg G S v ≤ #U + #S * #S := by
  calc ∑ v ∈ U, dg G S v ≤ ∑ v ∈ U, (1 + dg G S v * (dg G S v - 1)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rcases Nat.lt_or_ge (dg G S v) 2 with h | h
        · omega
        · have : dg G S v * 1 ≤ dg G S v * (dg G S v - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
    _ = #U + ∑ v ∈ U, dg G S v * (dg G S v - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left ((hG.sum_sq S U).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _

/-- `I` is an independent set of maximum size in `U`. -/
def MaxIndep (G : SimpleGraph V) (U I : Finset V) : Prop :=
  I ⊆ U ∧ Indep G I ∧ ∀ J ⊆ U, Indep G J → #J ≤ #I

lemma exists_maxIndep (G : SimpleGraph V) (U : Finset V) : ∃ I, MaxIndep G U I := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (U.powerset.filter (Indep G)) (fun I => #I)
    ⟨∅, by simp [Indep]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI hmax
  exact ⟨I, hI.1, hI.2, fun J h1 h2 => hmax J ⟨h1, h2⟩⟩

open Classical in
/-- Exchanging `J` against the vertices all of whose neighbours in `I` lie in `J`. -/
lemma MaxIndep.swap {U I : Finset V} (h : MaxIndep G U I) {J Z : Finset V} (hJ : J ⊆ I)
    (hZU : Z ⊆ U) (hZI : Disjoint Z I) (hZ : ∀ z ∈ Z, ∀ x ∈ I, G.Adj z x → x ∈ J) :
    #Z ≤ #J + ∑ z ∈ Z, dg G Z z := by
  set Z₀ : Finset V := {z ∈ Z | dg G Z z = 0} with hZ₀
  have h1 : #Z ≤ #Z₀ + ∑ z ∈ Z, dg G Z z := by
    have h2 : #Z₀ + #{z ∈ Z | ¬ dg G Z z = 0} = #Z :=
      Finset.card_filter_add_card_filter_not (s := Z) (fun z => dg G Z z = 0)
    have h3 : #{z ∈ Z | ¬ dg G Z z = 0} ≤ ∑ z ∈ Z, dg G Z z := by
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum fun z hz => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have := (Finset.mem_filter.mp hz).2
      omega
    omega
  have hZ₀Z : Z₀ ⊆ Z := Finset.filter_subset _ _
  have h4 : #((I \ J) ∪ Z₀) ≤ #I := by
    refine h.2.2 _ (Finset.union_subset (Finset.sdiff_subset.trans h.1) (hZ₀Z.trans hZU)) ?_
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact h.2.1 x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy
    · exact (Finset.mem_sdiff.mp hx).2 (hZ y (hZ₀Z hy) x (Finset.mem_sdiff.mp hx).1 hxy.symm)
    · exact (Finset.mem_sdiff.mp hy).2 (hZ x (hZ₀Z hx) y (Finset.mem_sdiff.mp hy).1 hxy)
    · have h5 := (Finset.mem_filter.mp hx).2
      rw [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h5
      exact h5 (hZ₀Z hy) hxy
  rw [Finset.card_union_of_disjoint ((hZI.mono_left hZ₀Z).symm.mono_left Finset.sdiff_subset)] at h4
  have h6 := Finset.card_sdiff_add_card_eq_card hJ
  omega

open Classical in
/-- The neighbours of `v` in `I`, as a set of elements of `I`. -/
noncomputable def tr (G : SimpleGraph V) (I : Finset V) (v : V) : Finset I := {x | G.Adj v x.1}

lemma card_tr (I : Finset V) (v : V) : #(tr G I v) = dg G I v := by
  classical
  unfold tr dg
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

open Classical in
/-- The exchange inequality for one colouring of `I`. -/
lemma MaxIndep.colour {U I : Finset V} (h : MaxIndep G U I) {Z : Finset V} (hZU : Z ⊆ U)
    (hZI : Disjoint Z I) (hZ1 : ∀ z ∈ Z, (tr G I z).Nonempty) {Q : ℕ} (χ : I → Fin Q) :
    #{z ∈ Z | χ ∈ monoCol Q (tr G I z)} ≤ #I +
      ∑ z ∈ Z, #{y ∈ Z | G.Adj z y ∧ χ ∈ monoCol Q (tr G I z ∪ tr G I y)} := by
  let J : Fin Q → Finset V := fun c => ({x | χ x = c} : Finset I).map (Function.Embedding.subtype _)
  let A : Fin Q → Finset V := fun c => {z ∈ Z | ∀ x ∈ tr G I z, χ x = c}
  have hA : ∀ c, #(A c) ≤ #(J c) + ∑ z ∈ A c, dg G (A c) z := by
    intro c
    refine h.swap (J := J c) (fun x hx => ?_) ((Finset.filter_subset _ _).trans hZU)
      (hZI.mono_left (Finset.filter_subset _ _)) ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · intro z hz x hx hzx
      refine Finset.mem_map.mpr ⟨⟨x, hx⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hz).2 ⟨x, hx⟩ (by simp [tr, hzx])⟩
  have h1 : #{z ∈ Z | χ ∈ monoCol Q (tr G I z)} ≤ ∑ c, #(A c) := by
    refine le_trans (Finset.card_le_card fun z hz => ?_) Finset.card_biUnion_le
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨x, hx⟩ := hZ1 z hz1
    exact Finset.mem_biUnion.mpr ⟨χ x, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hz1, fun y hy => mem_monoCol.mp hz2 y hy x hx⟩⟩
  have h2 : ∑ c, #(J c) = #I := by
    simp only [J, Finset.card_map]
    rw [← Finset.card_eq_sum_card_fiberwise (f := χ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    simp
  have h3 : ∑ c, ∑ z ∈ A c, dg G (A c) z ≤
      ∑ z ∈ Z, #{y ∈ Z | G.Adj z y ∧ χ ∈ monoCol Q (tr G I z ∪ tr G I y)} := by
    have h4 : ∀ c, ∑ z ∈ A c, dg G (A c) z =
        ∑ z ∈ Z, if (∀ x ∈ tr G I z, χ x = c) then dg G (A c) z else 0 := fun c =>
      Finset.sum_filter _ _
    simp only [h4]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨x, hx⟩ := hZ1 z hz
    rw [Finset.sum_eq_single (χ x)]
    · split_ifs with h5
      · refine Finset.card_le_card fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy3, hy4⟩ := Finset.mem_filter.mp hy1
        refine Finset.mem_filter.mpr ⟨hy3, hy2, mem_monoCol.mpr ?_⟩
        have h6 : ∀ a ∈ tr G I z ∪ tr G I y, χ a = χ x := fun a ha =>
          (Finset.mem_union.mp ha).elim (h5 a) (hy4 a)
        intro a ha b hb
        rw [h6 a ha, h6 b hb]
      · exact Nat.zero_le _
    · intro c _ hc
      split_ifs with h5
      · exact absurd (h5 x hx).symm hc
      · rfl
    · simp
  calc _ ≤ ∑ c, #(A c) := h1
    _ ≤ ∑ c, (#(J c) + ∑ z ∈ A c, dg G (A c) z) := Finset.sum_le_sum fun c _ => hA c
    _ = #I + ∑ c, ∑ z ∈ A c, dg G (A c) z := by rw [Finset.sum_add_distrib, h2]
    _ ≤ _ := Nat.add_le_add_left h3 _

end FourCycle

end

/-! ## Independent sets and traces -/

section

variable {V : Type*} {G : SimpleGraph V}

/-- Averaging the exchange inequality over all colourings. -/
lemma MaxIndep.average {U I : Finset V} (h : MaxIndep G U I) (hG : Codeg G) {Z : Finset V}
    (hZU : Z ⊆ U) (hZI : Disjoint Z I) {i Δ Q : ℕ} (hi : 1 ≤ i) (hZi : ∀ z ∈ Z, dg G I z = i)
    (hZΔ : ∀ z ∈ Z, dg G Z z ≤ Δ) (hQ : 0 < Q) :
    #Z * Q ^ (i + 1) ≤ #I * Q ^ (2 * i) + Q * (#Z * Δ) + Q ^ 2 * (i * #Z) := by
  classical
  have hne : ∀ z ∈ Z, (tr G I z).Nonempty := fun z hz => by
    rw [← Finset.card_pos, card_tr, hZi z hz]; omega
  set a := Fintype.card I with ha
  have hsum : ∑ z ∈ Z, #(monoCol Q (tr G I z)) ≤ #I * Q ^ a +
      ∑ z ∈ Z, ∑ y ∈ Z with G.Adj z y, #(monoCol Q (tr G I z ∪ tr G I y)) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Fin Q)))
      fun χ _ => h.colour hZU hZI hne χ
    have hswap : ∀ (S : Finset V) (P : V → Finset I),
        ∑ χ : I → Fin Q, #{z ∈ S | χ ∈ monoCol Q (P z)} = ∑ z ∈ S, #(monoCol Q (P z)) := by
      intro S P
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext χ
      simp
    rw [hswap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul, mul_comm (Q ^ _)] at h1
    refine h1.trans (Nat.add_le_add_left (le_of_eq ?_) _)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hswap]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.filter_filter]
  have hz : ∀ z ∈ Z, #(monoCol Q (tr G I z)) * Q ^ i = Q * Q ^ a := fun z hz => by
    rw [← hZi z hz, ← card_tr]; exact monoCol_card _ (hne z hz)
  -- adjacent pairs with a common neighbour in `I`
  let Sh : V → V → Prop := fun z y => ∃ x ∈ I, G.Adj z x ∧ G.Adj y x
  have hpair : ∀ z ∈ Z, ∀ y ∈ Z, G.Adj z y → #(monoCol Q (tr G I z ∪ tr G I y)) * Q ^ (2 * i) ≤
      Q * Q ^ a * (1 + if Sh z y then Q else 0) := by
    intro z hzZ y hyZ hzy
    have h1 := monoCol_card (Q := Q) (tr G I z ∪ tr G I y)
      ((hne z hzZ).mono Finset.subset_union_left)
    have h2 := Finset.card_union_add_card_inter (tr G I z) (tr G I y)
    rw [card_tr, card_tr, hZi z hzZ, hZi y hyZ] at h2
    by_cases hs : Sh z y
    · have h3 : #(tr G I z ∩ tr G I y) ≤ 1 := by
        rw [Finset.card_le_one]
        intro b hb c hc
        simp only [tr, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc
        exact Subtype.ext (hG z y hzy.ne _ _ hb.1 hb.2 hc.1 hc.2)
      rw [ite_eq_left hs]
      calc #(monoCol Q (tr G I z ∪ tr G I y)) * Q ^ (2 * i)
          ≤ #(monoCol Q (tr G I z ∪ tr G I y)) * Q ^ (#(tr G I z ∪ tr G I y) + 1) := by
            gcongr
            omega
        _ = Q * Q ^ a * Q := by rw [pow_succ, ← mul_assoc, h1]
        _ ≤ _ := by gcongr; omega
    · have h3 : #(tr G I z ∩ tr G I y) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro b hb
        simp only [tr, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact hs ⟨b.1, b.2, hb.1, hb.2⟩
      rw [ite_eq_right hs, add_zero, mul_one, ← h1]
      gcongr
      omega
  have hSh : ∑ z ∈ Z, #{y ∈ Z | G.Adj z y ∧ Sh z y} ≤ i * #Z := by
    have h1 : ∀ z ∈ Z, #{y ∈ Z | G.Adj z y ∧ Sh z y} ≤ i := by
      intro z hzZ
      rw [← hZi z hzZ]
      have h2 : ({y ∈ Z | G.Adj z y ∧ Sh z y} : Finset V) ⊆
          ({x ∈ I | G.Adj z x} : Finset V).biUnion fun x => {y ∈ Z | G.Adj z y ∧ G.Adj x y} := by
        intro y hy
        obtain ⟨hy1, hy2, x, hx, hzx, hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hzx⟩,
          Finset.mem_filter.mpr ⟨hy1, hy2, hyx.symm⟩⟩
      refine (Finset.card_le_card h2).trans ((Finset.card_biUnion_le_card_mul _ _ 1
        fun x hx => ?_).trans (by rw [mul_one]; rfl))
      rw [Finset.card_le_one]
      intro b hb c hc
      simp only [Finset.mem_filter] at hb hc hx
      exact hG z x hx.2.ne b c hb.2.1 hb.2.2 hc.2.1 hc.2.2
    calc _ ≤ ∑ _z ∈ Z, i := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- multiply everything by `Q ^ (2 * i)`
  have h1 : (Q * Q ^ a) * (#Z * Q ^ i) ≤ (Q ^ a) * (#I * Q ^ (2 * i)) +
      (Q * Q ^ a) * (#Z * Δ + Q * (i * #Z)) := by
    calc (Q * Q ^ a) * (#Z * Q ^ i) = (∑ z ∈ Z, #(monoCol Q (tr G I z))) * Q ^ (2 * i) := by
          rw [Finset.sum_mul, two_mul, pow_add]
          rw [Finset.sum_congr rfl fun z hzZ => by rw [← mul_assoc, hz z hzZ]]
          rw [Finset.sum_const, smul_eq_mul]
          ring
      _ ≤ (#I * Q ^ a + ∑ z ∈ Z, ∑ y ∈ Z with G.Adj z y,
          #(monoCol Q (tr G I z ∪ tr G I y))) * Q ^ (2 * i) := Nat.mul_le_mul_right _ hsum
      _ = Q ^ a * (#I * Q ^ (2 * i)) + ∑ z ∈ Z, ∑ y ∈ Z with G.Adj z y,
          #(monoCol Q (tr G I z ∪ tr G I y)) * Q ^ (2 * i) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
      _ ≤ Q ^ a * (#I * Q ^ (2 * i)) + ∑ z ∈ Z, ∑ y ∈ Z with G.Adj z y,
          Q * Q ^ a * (1 + if Sh z y then Q else 0) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun z hzZ => Finset.sum_le_sum
            fun y hy => ?_) _
          exact hpair z hzZ y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
      _ = Q ^ a * (#I * Q ^ (2 * i)) + Q * Q ^ a * (∑ z ∈ Z, dg G Z z +
          Q * ∑ z ∈ Z, #{y ∈ Z | G.Adj z y ∧ Sh z y}) := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, smul_eq_mul]
          unfold dg
          ring
      _ ≤ _ := by
          have h3 : ∑ z ∈ Z, dg G Z z ≤ #Z * Δ := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum hZΔ
          gcongr
  have hQa : 0 < Q ^ a := by positivity
  have h2 : Q ^ a * (#Z * Q ^ (i + 1)) ≤
      Q ^ a * (#I * Q ^ (2 * i) + Q * (#Z * Δ) + Q ^ 2 * (i * #Z)) := by
    calc Q ^ a * (#Z * Q ^ (i + 1)) = (Q * Q ^ a) * (#Z * Q ^ i) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h2 hQa

open Classical in
/-- Few vertices have exactly one neighbour in a maximum independent set. -/
lemma MaxIndep.card_one {U I : Finset V} (h : MaxIndep G U I) (hG : Codeg G) :
    #{v ∈ U \ I | dg G I v ≤ 1} ≤ 2 * #I := by
  have h1 : ({v ∈ U \ I | dg G I v ≤ 1} : Finset V) ⊆
      I.biUnion fun x => {v ∈ U \ I | G.Adj v x ∧ dg G I v ≤ 1} := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvU, hvI⟩ := Finset.mem_sdiff.mp hv1
    by_contra hcon
    have hno : ∀ x ∈ I, ¬ G.Adj v x := fun x hx hvx => hcon (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_filter.mpr ⟨hv1, hvx, hv2⟩⟩)
    have h2 := h.2.2 (insert v I) (Finset.insert_subset hvU h.1) (by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx' | hx' <;>
        rcases Finset.mem_insert.mp hy with hy' | hy'
      · exact hxy.ne (hx'.trans hy'.symm)
      · exact hno y hy' (hx' ▸ hxy)
      · exact hno x hx' (hy' ▸ hxy.symm)
      · exact h.2.1 x hx' y hy' hxy)
    rw [Finset.card_insert_of_notMem hvI] at h2
    omega
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 2
    fun x hx => ?_).trans (by omega))
  set A : Finset V := {v ∈ U \ I | G.Adj v x ∧ dg G I v ≤ 1} with hA
  obtain ⟨B, hB, hB1, hB2⟩ := exists_indep (G := G) (C := 2) (A := A) (by
    intro v hv
    have hvx := (Finset.mem_filter.mp hv).2.1
    refine Nat.lt_succ_of_le (Finset.card_le_one.mpr fun b hb c hc => ?_)
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    exact hG v x hvx.ne b c hb'.2 (Finset.mem_filter.mp hb'.1).2.1.symm hc'.2
      (Finset.mem_filter.mp hc'.1).2.1.symm)
  have hAU : A ⊆ U \ I := Finset.filter_subset _ _
  have h3 := h.swap (J := {x}) (Z := B) (by simpa using hx)
    (hB.trans (hAU.trans Finset.sdiff_subset))
    (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hAU (hB hz))).2) (by
      intro z hz y hy hzy
      have hz' := (Finset.mem_filter.mp (hB hz)).2
      rw [Finset.mem_singleton]
      exact Finset.card_le_one.mp hz'.2 y (Finset.mem_filter.mpr ⟨hy, hzy⟩) x
        (Finset.mem_filter.mpr ⟨hx, hz'.1⟩))
  rw [Finset.sum_eq_zero fun z hz => ndg_pos_of_indep hB1 hz, Finset.card_singleton] at h3
  omega

/-- The colour number used in the averaging argument. -/
private lemma exists_colours {i D s Q₀ : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D) (hQ₀ : 1 ≤ Q₀)
    (hs : Q₀ ^ D ≤ s) : ∃ Q, Q₀ ≤ Q ∧ s ≤ Q ^ i ∧ Q ^ i ≤ 2 ^ D * s := by
  classical
  have hex : ∃ Q, Q₀ ≤ Q ∧ s ≤ Q ^ i :=
    ⟨max Q₀ s, le_max_left _ _, (Nat.le_self_pow (by omega) s).trans
      (Nat.pow_le_pow_left (le_max_right _ _) i)⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set Q := Nat.find hex with hQ
  refine ⟨Q, h1, h2, ?_⟩
  rcases h1.eq_or_lt with h | h
  · rw [← h]
    calc Q₀ ^ i ≤ Q₀ ^ D := Nat.pow_le_pow_right hQ₀ hiD
      _ ≤ s := hs
      _ ≤ 2 ^ D * s := Nat.le_mul_of_pos_left _ (by positivity)
  · have h3 : ¬ (Q₀ ≤ Q - 1 ∧ s ≤ (Q - 1) ^ i) := Nat.find_min hex (by omega)
    have h4 : (Q - 1) ^ i ≤ s := by
      by_contra! h5
      exact h3 ⟨by omega, h5.le⟩
    calc Q ^ i ≤ (2 * (Q - 1)) ^ i := Nat.pow_le_pow_left (by omega) i
      _ = 2 ^ i * (Q - 1) ^ i := mul_pow _ _ _
      _ ≤ 2 ^ D * s := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hiD) h4

private lemma arith_avg {z a i Δ Q : ℕ}
    (h : z * Q ^ (i + 1) ≤ a * Q ^ (2 * i) + Q * (z * Δ) + Q ^ 2 * (i * z)) (hΔ : 4 * Δ ≤ Q ^ i)
    (hi : 2 ≤ i) (hQi : 4 * i ≤ Q) (hQ : 0 < Q) : z * Q ≤ 2 * a * Q ^ i := by
  classical
  have e1 : 4 * (Q * (z * Δ)) ≤ Q ^ i * (z * Q) := by
    calc 4 * (Q * (z * Δ)) = z * Q * (4 * Δ) := by ring
      _ ≤ z * Q * Q ^ i := Nat.mul_le_mul_left _ hΔ
      _ = _ := by ring
  have e2 : 4 * (Q ^ 2 * (i * z)) ≤ Q ^ i * (z * Q) := by
    have h4 : 4 * i ≤ Q ^ (i - 1) := by
      calc 4 * i ≤ Q := hQi
        _ = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ (i - 1) := Nat.pow_le_pow_right hQ (by omega)
    calc 4 * (Q ^ 2 * (i * z)) = z * (Q ^ 2 * (4 * i)) := by ring
      _ ≤ z * (Q ^ 2 * Q ^ (i - 1)) := by gcongr
      _ = z * Q ^ (i + 1) := by rw [← pow_add]; congr 2; omega
      _ = _ := by ring
  have h4 : z * Q ^ (i + 1) = Q ^ i * (z * Q) := by ring
  have h5 : a * Q ^ (2 * i) = Q ^ i * (a * Q ^ i) := by ring
  rw [h4, h5] at h
  have e3 : Q ^ i * (z * Q) ≤ Q ^ i * (2 * a * Q ^ i) := by
    have : Q ^ i * (2 * a * Q ^ i) = 2 * (Q ^ i * (a * Q ^ i)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left e3 (by positivity)

private lemma arith_final {M D C z a r Q p : ℕ} (hM : 0 < M) (hZM : M ≤ 8 * D * z)
    (h : z * Q ≤ 2 * a * p) (hp : p ≤ 2 ^ D * (16 * r)) (ha : a ≤ C * r) (hr : r * r ≤ 4 * M) :
    Q ≤ 1024 * C * D * 2 ^ D := by
  classical
  have e5 : M * Q ≤ M * (1024 * C * D * 2 ^ D) := by
    calc M * Q ≤ 8 * D * z * Q := Nat.mul_le_mul_right _ hZM
      _ = 8 * D * (z * Q) := by ring
      _ ≤ 8 * D * (2 * a * p) := Nat.mul_le_mul_left _ h
      _ ≤ 8 * D * (2 * (C * r) * (2 ^ D * (16 * r))) := by gcongr
      _ = 256 * C * D * 2 ^ D * (r * r) := by ring
      _ ≤ 256 * C * D * 2 ^ D * (4 * M) := Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left e5 hM

/-- **Independent sets in `C₄`-free graphs** are larger than any constant times `√M`. -/
lemma Codeg.exists_large_indep (C : ℕ) (hC : 1 ≤ C) : ∃ M₀ : ℕ, ∀ (V : Type) (G : SimpleGraph V),
    Codeg G → ∀ U : Finset V, M₀ ≤ #U → ∃ I ⊆ U, Indep G I ∧ C * (Nat.sqrt #U + 1) ≤ #I := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = 8 * C := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = 1024 * C * D * 2 ^ D + 4 * D + 1 := ⟨_, rfl⟩
  refine ⟨(Q₀ ^ D + 100 * C + 100) ^ 2, fun V G hG U hU => ?_⟩
  obtain ⟨I, hI⟩ := exists_maxIndep G U
  refine ⟨I, hI.1, hI.2.1, ?_⟩
  by_contra! hlt
  obtain ⟨M, hM⟩ : ∃ M, #U = M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt M + 1 := ⟨_, rfl⟩
  rw [hM] at hU hlt
  rw [← hr] at hlt
  have hr1 : M < r * r := by rw [hr]; exact Nat.lt_succ_sqrt M
  have hsq : Q₀ ^ D + 100 * C + 100 ≤ Nat.sqrt M := Nat.le_sqrt'.mpr hU
  have hsqM : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
  have hsq' : 100 * C + 100 ≤ Nat.sqrt M := by
    have := Nat.zero_le (Q₀ ^ D)
    omega
  have hr2 : r * r ≤ 4 * M := by
    calc r * r ≤ (2 * Nat.sqrt M) * (2 * Nat.sqrt M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (Nat.sqrt M * Nat.sqrt M) := by ring
      _ ≤ 4 * M := Nat.mul_le_mul_left _ hsqM
  have hrM : 50 * C * r ≤ M := by
    calc 50 * C * r ≤ 50 * C * (2 * Nat.sqrt M) := Nat.mul_le_mul_left _ (by omega)
      _ = 100 * C * Nat.sqrt M := by ring
      _ ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul_right _ (by omega)
      _ ≤ M := hsqM
  have hDpos : 1 ≤ D := by omega
  have hQ₀D : 8 * D ≤ M := by nlinarith
  -- the exceptional sets
  have h1 := hI.card_one hG
  have h2 : 16 * #{v ∈ U | D < dg G I v} ≤ M := by
    have h3 := hG.card_large I U D
    have h4 : #I * #I ≤ (C * r) * (C * r) := Nat.mul_le_mul hlt.le hlt.le
    have h5 : 4 * (C * C) * (16 * #{v ∈ U | D < dg G I v}) ≤ 4 * (C * C) * M := by
      rw [hD] at h3 ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  have h3 : 16 * #{v ∈ U | 4 * r < dg G U v} ≤ M := by
    have h4 := hG.card_large U U (4 * r)
    rw [hM] at h4
    have h5 : M * (16 * #{v ∈ U | 4 * r < dg G U v}) ≤ M * M := by nlinarith
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  set W : Finset V := {v ∈ U \ I | 2 ≤ dg G I v ∧ dg G I v ≤ D ∧ dg G U v ≤ 4 * r} with hW
  have hWc : M ≤ 2 * #W := by
    have h4 : U ⊆ ((I ∪ ({v ∈ U \ I | dg G I v ≤ 1} : Finset V)) ∪
        (({v ∈ U | D < dg G I v} : Finset V) ∪ ({v ∈ U | 4 * r < dg G U v} : Finset V))) ∪ W := by
      intro v hv
      by_contra hcon
      simp only [hW, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, not_or, not_and,
        not_lt, not_le] at hcon
      obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hcon
      have := c2 ⟨hv, c1⟩
      have := c3 hv
      have := c4 hv
      have := c5 ⟨hv, c1⟩ (by omega) (by omega)
      omega
    have h5 := Finset.card_le_card h4
    have h6 := Finset.card_union_le ((I ∪ ({v ∈ U \ I | dg G I v ≤ 1} : Finset V)) ∪
        (({v ∈ U | D < dg G I v} : Finset V) ∪ ({v ∈ U | 4 * r < dg G U v} : Finset V))) W
    have h7 := Finset.card_union_le (I ∪ ({v ∈ U \ I | dg G I v ≤ 1} : Finset V))
        (({v ∈ U | D < dg G I v} : Finset V) ∪ ({v ∈ U | 4 * r < dg G U v} : Finset V))
    have h8 := Finset.card_union_le I ({v ∈ U \ I | dg G I v ≤ 1} : Finset V)
    have h9 := Finset.card_union_le ({v ∈ U | D < dg G I v} : Finset V)
      ({v ∈ U | 4 * r < dg G U v} : Finset V)
    rw [hM] at h5
    have h10 : 50 * #I ≤ M := by nlinarith
    omega
  -- a popular number of neighbours in `I`
  obtain ⟨i, hi, hZc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := W)
    (t := Finset.Icc 2 D) (f := dg G I) (n := M / (4 * D)) (fun v hv => by
      have := (Finset.mem_filter.mp hv).2
      exact Finset.mem_Icc.mpr ⟨this.1, this.2.1⟩) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (by
      have h4 : 4 * D * (M / (4 * D)) ≤ M := Nat.mul_div_le _ _
      have h5 : #(Finset.Icc 2 D) ≤ D := by rw [Nat.card_Icc]; omega
      have h6 : #(Finset.Icc 2 D) * (M / (4 * D)) ≤ D * (M / (4 * D)) := Nat.mul_le_mul_right _ h5
      nlinarith)
  obtain ⟨hi2, hiD⟩ := Finset.mem_Icc.mp hi
  set Z : Finset V := {v ∈ W | dg G I v = i} with hZ
  have hZM : M ≤ 8 * D * #Z := by
    have h4 := Nat.lt_mul_div_succ M (show 0 < 4 * D by omega)
    have h5 : 4 * D * (M / (4 * D)) ≤ 4 * D * #Z := Nat.mul_le_mul_left _ hZc
    nlinarith
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_colours (i := i) (D := D) (s := 16 * r) (Q₀ := Q₀)
    (by omega) hiD (by omega) (by omega)
  have hZW : Z ⊆ W := Finset.filter_subset _ _
  have hWU : W ⊆ U \ I := Finset.filter_subset _ _
  have havg := hI.average hG (Z := Z) (i := i) (Δ := 4 * r) (Q := Q)
    ((hZW.trans hWU).trans Finset.sdiff_subset)
    (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hWU (hZW hz))).2) (by omega)
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => (dg_mono ((hZW.trans hWU).trans Finset.sdiff_subset) z).trans
      (Finset.mem_filter.mp (hZW hz)).2.2.2) (by omega)
  have e6 := arith_final (by omega) hZM (arith_avg havg (by omega) hi2 (by omega) (by omega))
    hQ3 hlt.le hr2
  omega

end

/-! ## The four-cycle bound -/

section

open Classical in
/-- Vertices of large degree on an independent set `I ⊆ U`, the others greedily in `U`. -/
lemma greedy_host {V : Type*} {G : SimpleGraph V} {W : Type*} [Fintype W] {H : SimpleGraph W}
    {U I : Finset V} {Δ q : ℕ} (hIU : I ⊆ U) (hI : Indep G I) (hΔ : ∀ x ∈ U, dg G U x ≤ Δ)
    (hB : #{w | q < dH H w} ≤ #I) (hU : Fintype.card W + q * Δ ≤ #U) (hV : 0 < #U) : H ⊑ Gᶜ := by
  obtain ⟨x₀, -⟩ := Finset.card_pos.mp hV
  have : Nonempty V := ⟨x₀⟩
  set B : Finset W := {w | q < dH H w} with hBdef
  obtain ⟨f, hf, hfI⟩ := PE.of_indep (H := H) (A := B) hI hB
  obtain ⟨g, hg, -, -⟩ := hf.greedy (T := Bᶜ) disjoint_compl_right (fun _ => U) (by
    intro T' hT' ⟨w, hw⟩
    refine ⟨w, hw, fun g _ hgA hgT => exists_free (fun _ => Δ) (fun a ha _ => ?_) ?_⟩
    · refine hΔ _ ?_
      rcases Finset.mem_union.mp ha with ha | ha
      · rw [hgA a ha]; exact hIU (hfI a ha)
      · exact hgT a ha
    have hwB := Finset.mem_compl.mp (hT' hw)
    have hwq : dH H w ≤ q := by
      by_contra! h
      exact hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have c1 : #(B ∪ T'.erase w) < Fintype.card W := by
      rw [← Finset.card_univ]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨w, Finset.mem_univ _, ?_⟩)
      simp [hwB]
    have c2 : ∑ a ∈ B ∪ T'.erase w with H.Adj w a, Δ ≤ q * Δ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_univ _))) hwq)
    omega)
  rw [Finset.union_compl] at hg
  exact hg.isContained

theorem connected_four : ∃ M, ConnectedBound 4 M := by
  classical
  obtain ⟨M₀, hM₀⟩ := Codeg.exists_large_indep 384 (by norm_num)
  refine ⟨M₀ + 1000000, fun W _ H hH hm V _ G hG hV => ?_⟩
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
    (show 2 * H.edgeSet.ncard + (4 - 1) / 2 ≤ #(Finset.univ : Finset V) by simpa using hV)
  obtain ⟨N, hN⟩ : ∃ N, N = #U := ⟨_, rfl⟩
  rw [← hN] at hU
  have hcod := codeg_of_free hG
  have hdeg : ∑ w, dH H w ≤ N := by rw [sum_dH]; omega
  have hn : 2 * Fintype.card W ≤ N + 1 := by
    have h1 := hH.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
    omega
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt N + 1 := ⟨_, rfl⟩
  have hr1 : N < r * r := by rw [hr]; exact Nat.lt_succ_sqrt N
  have hq1 : 1000 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
  have hr2 : r * r ≤ 4 * N := by
    calc r * r ≤ (2 * Nat.sqrt N) * (2 * Nat.sqrt N) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (Nat.sqrt N * Nat.sqrt N) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul_left _ (Nat.sqrt_le N)
  -- vertices of moderate degree
  set U₁ : Finset V := {x ∈ U | dg G U x ≤ 16 * r} with hU₁
  have hU₁U : U₁ ⊆ U := Finset.filter_subset _ _
  have hbad : 256 * #{x ∈ U | 16 * r < dg G U x} ≤ N := by
    have h1 := hcod.card_large U U (16 * r)
    rw [← hN] at h1
    have h2 : N * (256 * #{x ∈ U | 16 * r < dg G U x}) ≤ N * N := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hU₁c : #U₁ + #{x ∈ U | 16 * r < dg G U x} = N := by
    rw [hN]
    have := Finset.card_filter_add_card_filter_not (s := U) (fun x => dg G U x ≤ 16 * r)
    simpa only [not_le] using this
  obtain ⟨I, hIU, hI, hIc⟩ := hM₀ V G hcod U₁ (by omega)
  have hIr : 128 * r ≤ #I := by
    refine le_trans ?_ hIc
    have h1 : #U₁ < (Nat.sqrt #U₁ + 1) * (Nat.sqrt #U₁ + 1) := Nat.lt_succ_sqrt _
    have h2 : r ≤ 3 * (Nat.sqrt #U₁ + 1) := by
      by_contra! h3
      have h4 : (3 * (Nat.sqrt #U₁ + 1)) * (3 * (Nat.sqrt #U₁ + 1)) ≤ r * r :=
        Nat.mul_le_mul h3.le h3.le
      nlinarith
    omega
  have hr0 : 0 < 128 * r := by omega
  refine greedy_host (U := U₁) (I := I) (Δ := 16 * r) (q := N / (128 * r)) hIU hI
    (fun x hx => (dg_mono hU₁U x).trans (Finset.mem_filter.mp hx).2) ?_ ?_ (by omega)
  · refine le_trans ?_ hIr
    have h1 := card_large_degree (H := H) (A := Finset.univ) (q := N / (128 * r)) hdeg
    have h2 := Nat.lt_mul_div_succ N hr0
    have h3 : (N / (128 * r) + 1) * #{w | N / (128 * r) < dg H Finset.univ w} ≤
        (N / (128 * r) + 1) * (128 * r) := by
      refine h1.trans ?_
      rw [mul_comm]; exact h2.le
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos _)
  · have h1 : 8 * (N / (128 * r) * (16 * r)) ≤ N := by
      calc 8 * (N / (128 * r) * (16 * r)) = 128 * r * (N / (128 * r)) := by ring
        _ ≤ N := Nat.mul_div_le _ _
    omega

end

/-! ## Independent neighbourhoods -/

section

lemma indep_nbhd {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : ¬ cycleGraph 3 ⊑ G) (v : V) :
    Indep G (nb G v) := by
  classical
  intro x hx y hy hxy
  have hvx := (Finset.mem_filter.mp hx).2
  have hvy := (Finset.mem_filter.mp hy).2
  exact hG (cycle_of_path (v := v) le_rfl (Walk.cons hxy Walk.nil) (by simp [hxy.ne]) (by simp)
    (by simp [hvx.ne, hvy.ne]) hvx hvy.symm)

end

/-! ## Minimal obstructions for triangles -/

section

variable {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}

open Classical in
/-- Properties of a set `A` for which `Gᶜ` contains no copy of the subgraph of `H` induced
by `A`, as in `obstruction`. -/
structure Tight (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset W) (I : Finset V)
    (d p r : ℕ) : Prop where
  indep : Indep G I
  largest : MaxIndep G Finset.univ I
  maxdeg : ∀ x, dH G x ≤ #I
  pos : 0 < p
  size : #A = #I + p
  two : 2 ≤ d
  mindeg : ∀ w ∈ A, d ≤ dg H A w
  sum : (∑ w ∈ A, dg H A w) = d * #A + r
  room : d * #A + r + 1 ≤ Fintype.card V
  many : d * p + 2 ≤ #{w ∈ A | dg H A w = d}
  fails : ¬ ∃ f, PE H G A f

open Classical in
lemma obstruction {G : SimpleGraph V} (hG : ¬ cycleGraph 3 ⊑ G)
    (hV : 2 * H.edgeSet.ncard + 1 ≤ Fintype.card V)
    (h2 : 2 * Fintype.card W ≤ Fintype.card V + 1) (hno : ¬ H ⊑ Gᶜ) :
    ∃ A I d p r, Tight H G A I d p r := by
  have hV0 : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hV0
  obtain ⟨I, hi⟩ := exists_maxIndep G Finset.univ
  have hI := hi.2.1
  have hΔ : ∀ y, dH G y ≤ #I := fun y => hi.2.2 _ (Finset.subset_univ _) (indep_nbhd hG y)
  let 𝒜 := (Finset.univ : Finset (Finset W)).filter fun A => ¬ ∃ f, PE H G A f
  have h𝒜 : (Finset.univ : Finset W) ∈ 𝒜 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨f, hf⟩; exact hno hf.isContained
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image 𝒜 Finset.card ⟨_, h𝒜⟩
  have hfail : ¬ ∃ f, PE H G A f := (Finset.mem_filter.mp hA).2
  have hsm : ∀ B ⊂ A, ∃ f, PE H G B f := by
    intro B hB
    by_contra hn
    exact (Finset.card_lt_card hB).not_ge (hmin B (Finset.mem_filter.mpr ⟨by simp, hn⟩))
  have hsize : #I < #A := by
    by_contra! hc
    obtain ⟨f, hf, -⟩ := PE.of_indep (H := H) hI hc
    exact hfail ⟨f, hf⟩
  obtain ⟨w, hw, hd⟩ := Finset.exists_min_image A (dg H A) (Finset.card_pos.mp (by omega))
  let d := dg H A w
  have hroom : (∑ a ∈ A, dg H A a) + 1 ≤ Fintype.card V := by
    rw [← sum_dH] at hV
    refine le_trans (Nat.add_le_add_right ?_ _) hV
    exact le_trans (Finset.sum_le_sum fun a _ => dg_mono (Finset.subset_univ _) a)
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hsum : d * #A ≤ ∑ a ∈ A, dg H A a := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hd
  have ht : Fintype.card V < #A + d * #I := by
    by_contra! hn
    obtain ⟨f, hf⟩ := hsm _ (Finset.erase_ssubset hw)
    obtain ⟨y, -, hy, hy'⟩ := exists_free (H := H) (G := G) (U := Finset.univ) (w := w)
      (S := A.erase w) (g := f) (fun _ => #I) (fun a _ _ => hΔ _) (by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_erase_of_mem hw]
        have h1 : dg H (A.erase w) w ≤ d := dg_mono (Finset.erase_subset _ _) w
        unfold dg at h1
        have h3 := Nat.mul_le_mul_right (#I) h1
        omega)
    have hi := hf.insert (Finset.notMem_erase _ _) hy hy'
    rw [Finset.insert_erase hw] at hi
    exact hfail ⟨_, hi⟩
  have hd2 : 2 ≤ d := by
    have h3 := Finset.card_le_univ A
    by_contra! hn
    have h4 := Nat.mul_le_mul_right (#I) (show d ≤ 1 by omega)
    omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hsize.le
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum
  refine ⟨A, I, d, p, r, hI, hi, hΔ, by omega, hp, hd2, hd, hr, by omega, ?_, hfail⟩
  have hmany : (d + 1) * #A ≤ (∑ a ∈ A, dg H A a) + #{a ∈ A | dg H A a = d} := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have : d ≤ dg H A a := hd a ha
    split <;> omega
  rw [Nat.add_mul, one_mul, hp, Nat.mul_add] at hmany
  omega

end

/-! ## Boundaries and complete bipartite subgraphs -/

section

variable {W V : Type} [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {A : Finset W} {I : Finset V} {d p r : ℕ}

open Classical in
noncomputable def bd (H : SimpleGraph W) (A Q : Finset W) : Finset W :=
  {w ∈ A \ Q | ∃ u ∈ Q, H.Adj u w}

lemma Tight.boundary (h : Tight H G A I d p r) : ∃ Q ⊆ A, #Q = p ∧
    #(bd H A Q) + p ≤ d * p + r + 1 := by
  classical
  let e := fun w => dg H A w - d
  have hsum : ∑ w ∈ A, e w = r := by
    have h1 : (∑ w ∈ A, (d + e w)) = ∑ w ∈ A, dg H A w :=
      Finset.sum_congr rfl fun w hw => Nat.add_sub_of_le (h.mindeg w hw)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, h.sum] at h1
    omega
  suffices aux : ∀ i ≤ #A, ∃ Q ⊆ A, #Q = i ∧ #(bd H A Q) + i ≤ d * i + (∑ w ∈ Q, e w) + 1 by
    obtain ⟨Q, hQ, hQc, hb⟩ := aux p (by have := h.size; omega)
    have h1 := Finset.sum_le_sum_of_subset (f := e) hQ
    exact ⟨Q, hQ, hQc, by omega⟩
  intro i hi
  induction i with
  | zero => exact ⟨∅, by simp, by simp, by simp [bd]⟩
  | succ i ih =>
    obtain ⟨Q, hQ, hQc, hb⟩ := ih (by omega)
    obtain ⟨u, hu, hpick⟩ : ∃ u ∈ A \ Q, bd H A Q = ∅ ∨ u ∈ bd H A Q := by
      rcases Finset.eq_empty_or_nonempty (bd H A Q) with h0 | ⟨u, hu⟩
      · obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show #Q < #A by omega)
        exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu'⟩, Or.inl h0⟩
      · exact ⟨u, (Finset.mem_filter.mp hu).1, Or.inr hu⟩
    obtain ⟨huA, huQ⟩ := Finset.mem_sdiff.mp hu
    refine ⟨insert u Q, Finset.insert_subset huA hQ,
      by rw [Finset.card_insert_of_notMem huQ, hQc], ?_⟩
    have h1 : #(bd H A (insert u Q)) ≤ #((bd H A Q).erase u) + dg H A u := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro x hx
      obtain ⟨hx1, y, hy, hyx⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx1
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx1.1, hyx⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx1.2.1, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hx1.1, hx1.2.2⟩, y, hy, hyx⟩⟩)
    rw [Nat.mul_succ, Finset.sum_insert huQ]
    have h2 : dg H A u ≤ d + e u := by unfold e; omega
    rcases hpick with h0 | hu'
    · rw [h0, Finset.erase_empty, Finset.card_empty] at h1
      have := Nat.mul_le_mul_right i h.two
      omega
    · have := Finset.card_erase_add_one hu'; omega

open Classical in
omit [Fintype V] in
lemma PE.join {B C : Finset W} {f g : W → V} (hf : PE H G B f) (hg : PE H G C g)
    (hd : Disjoint B C) (hd' : ∀ a ∈ B, ∀ b ∈ C, f a ≠ g b)
    (hc : ∀ a ∈ B, ∀ b ∈ C, H.Adj a b → ¬ G.Adj (f a) (g b)) : ∃ l, PE H G (B ∪ C) l := by
  let l := fun w => if w ∈ B then f w else g w
  have h1 : ∀ w ∈ B, l w = f w := fun w hw => ite_eq_left hw
  have h2 : ∀ w ∈ C, l w = g w := fun w hw =>
    ite_eq_right (fun hw' => Finset.disjoint_left.mp hd hw' hw)
  refine ⟨l, ?_, ?_⟩
  · intro a ha b hb e
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · rw [h1 a ha, h1 b hb] at e; exact hf.1 _ ha _ hb e
    · rw [h1 a ha, h2 b hb] at e; exact absurd e (hd' _ ha _ hb)
    · rw [h2 a ha, h1 b hb] at e; exact absurd e.symm (hd' _ hb _ ha)
    · rw [h2 a ha, h2 b hb] at e; exact hg.1 _ ha _ hb e
  · intro a ha b hb e
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · rw [h1 a ha, h1 b hb]; exact hf.2 _ ha _ hb e
    · rw [h1 a ha, h2 b hb]; exact hc _ ha _ hb e
    · rw [h2 a ha, h1 b hb]; exact fun hh => hc _ hb _ ha e.symm hh.symm
    · rw [h2 a ha, h2 b hb]; exact hg.2 _ ha _ hb e

lemma Tight.no_biclique (h : Tight H G A I d p r) (hG : ¬ cycleGraph 3 ⊑ G)
    {Y Z : Finset V} (hy : Disjoint Y I) (hz : Disjoint Z I)
    (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, G.Adj y z)
    (hY : d * p + r + 1 ≤ #Y + p) (hZ : p ≤ #Z) : False := by
  classical
  have h2 := Nat.mul_le_mul_right p h.two
  have hp := h.pos
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < #Y by omega)
  obtain ⟨z, hz'⟩ := Finset.card_pos.mp (show 0 < #Z by omega)
  have : Nonempty V := ⟨z⟩
  have hiY : Indep G Y := fun a ha b hb => indep_nbhd hG z a
    (by simp [nb, (hYZ a ha z hz').symm]) b (by simp [nb, (hYZ b hb z hz').symm])
  have hiZ : Indep G Z := fun a ha b hb => indep_nbhd hG y a
    (by simp [nb, hYZ y hy' a ha]) b (by simp [nb, hYZ y hy' b hb])
  let J := {x ∈ I | ∃ a ∈ Y, G.Adj a x}
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hJc : #Y ≤ #J := by
    have hs := h.largest.swap hJ (Finset.subset_univ _) hy
      (fun a ha x hx he => Finset.mem_filter.mpr ⟨hx, a, ha, he⟩)
    rw [Finset.sum_eq_zero (fun a ha => ndg_pos_of_indep hiY ha), add_zero] at hs
    exact hs
  obtain ⟨Q, hQ, hQc, hB⟩ := h.boundary
  have hB' : bd H A Q ⊆ A \ Q := Finset.filter_subset _ _
  obtain ⟨g, hg, hgZ⟩ := PE.of_indep (H := H) (A := Q) hiZ (by omega)
  obtain ⟨f, hf, hfJ⟩ := PE.of_indep (H := H) (A := bd H A Q)
    (show Indep G J from fun a ha b hb => h.indep a (hJ ha) b (hJ hb)) (by omega)
  obtain ⟨l, hl, hlB, hlI⟩ := hf.extend_indep h.indep (fun a ha => hJ (hfJ a ha))
    (T := (A \ Q) \ bd H A Q) Finset.disjoint_sdiff (by
      have := Finset.card_sdiff_add_card_eq_card hB'
      have := Finset.card_sdiff_add_card_eq_card hQ
      have := h.size; omega)
  rw [Finset.union_sdiff_of_subset hB'] at hl
  apply h.fails
  rw [← Finset.union_sdiff_of_subset hQ]
  refine hg.join hl Finset.disjoint_sdiff ?_ ?_
  · intro a ha b hb e
    apply Finset.disjoint_left.mp hz (hgZ a ha)
    rw [e]
    by_cases hb' : b ∈ bd H A Q
    · rw [hlB _ hb']; exact hJ (hfJ b hb')
    · exact hlI b (Finset.mem_sdiff.mpr ⟨hb, hb'⟩)
  · intro a ha b hb hab
    have hb' : b ∈ bd H A Q := Finset.mem_filter.mpr ⟨hb, a, ha, hab⟩
    rw [hlB _ hb']
    obtain ⟨u, hu, hu'⟩ := (Finset.mem_filter.mp (hfJ b hb')).2
    exact indep_nbhd hG u _ (by simp [nb, hYZ u hu _ (hgZ a ha)]) _ (by simp [nb, hu'])

end

/-! ## Extension by an adjacent pair -/

section

variable {W V : Type} [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {A : Finset W} {I : Finset V} {d p r : ℕ}

omit [Fintype V] in
lemma dg_lt_of_missing {B : Finset W} (hB : B ⊆ A) {x y : W} (hy : y ∈ A) (hy' : y ∉ B)
    (hxy : H.Adj x y) : dg H B x < dg H A x := by
  classical
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hB)).mpr
    ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, fun hyB => hy' (Finset.mem_filter.mp hyB).1⟩

open Classical in
omit [Fintype V] in
noncomputable def avail (H : SimpleGraph W) (G : SimpleGraph V) (U : Finset V)
    (B : Finset W) (f : W → V) (x : W) := {z ∈ U | ∀ a ∈ B, H.Adj x a → ¬ G.Adj z (f a)}

omit [Fintype V] in
lemma avail_card {U : Finset V} {B : Finset W} {f : W → V} {x : W} {D : ℕ}
    (hD : ∀ a ∈ B, dg G U (f a) ≤ D) :
    #U ≤ #(avail H G U B f x) + dg H B x * D := by
  classical
  let C := {a ∈ B | H.Adj x a}
  let M := C.biUnion fun a => {z ∈ U | G.Adj (f a) z}
  have h1 : #M ≤ dg H B x * D := Finset.card_biUnion_le_card_mul _ _ _ fun a ha =>
    hD a (Finset.mem_filter.mp ha).1
  refine le_trans (Finset.card_le_card ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _))
  intro z hz
  by_cases hn : z ∈ avail H G U B f x
  · exact Finset.mem_union_left _ hn
  simp only [avail, Finset.mem_filter, hz, true_and, not_forall, not_not] at hn
  obtain ⟨a, ha, hxa, haz⟩ := hn
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hxa⟩,
    Finset.mem_filter.mpr ⟨hz, haz.symm⟩⟩)

open Classical in
lemma Tight.pairs (h : Tight H G A I d p r) (hG : ¬ cycleGraph 3 ⊑ G)
    {B : Finset W} {f : W → V} (hf : PE H G B f) (hB : B ⊆ A)
    (hBsize : #I ≤ #(B.image f ∩ I) + 1)
    (hdeg : ∀ x ∈ A \ B, dg H A x = d)
    (hn : ∀ x ∈ A \ B, ∃ y ∈ A \ B, H.Adj x y) : False := by
  let 𝒯 := (A \ B).powerset.filter fun T => ¬ ∃ g, PE H G (B ∪ T) g ∧ ∀ a ∈ B, g a = f a
  have h𝒯 : A \ B ∈ 𝒯 := by
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    rintro ⟨g, hg, -⟩
    rw [Finset.union_sdiff_of_subset hB] at hg
    exact h.fails ⟨_, hg⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image 𝒯 Finset.card ⟨_, h𝒯⟩
  obtain ⟨ht, hfail⟩ := Finset.mem_filter.mp ht
  have hT := Finset.mem_powerset.mp ht
  have small : ∀ D ⊂ T, ∃ g, PE H G (B ∪ D) g ∧ ∀ a ∈ B, g a = f a := by
    intro D hD
    by_contra hno
    exact (Finset.card_lt_card hD).not_ge (hmin D (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hD.1.trans hT), hno⟩))
  obtain ⟨x, hx⟩ : T.Nonempty := by
    by_contra! h0; rw [h0, Finset.union_empty] at hfail; exact hfail ⟨f, hf, fun _ _ => rfl⟩
  have hxt := Finset.mem_sdiff.mp (hT hx)
  have hds := h.size
  have hr := h.room
  rw [hds, Nat.mul_add] at hr
  have hdp := Nat.mul_le_mul_right p h.two
  have hpos := h.pos
  obtain ⟨y, hy, hxy⟩ := hn x (hT hx)
  have hyt := Finset.mem_sdiff.mp hy
  by_cases hyT : y ∈ T
  · let D := (T.erase x).erase y
    have hD : D ⊂ T := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
    obtain ⟨g, hg, hgf⟩ := small _ hD
    let C := B ∪ D
    have hc : C ⊆ A := Finset.union_subset hB (hD.1.trans (hT.trans Finset.sdiff_subset))
    have hxc : x ∉ C := by simp [C, D, hxt.2]
    have hyc : y ∉ C := by simp [C, D, hyt.2]
    have hcs : #C + 2 ≤ #A := by
      have h1 := Finset.card_le_card (Finset.insert_subset hxt.1 (Finset.insert_subset hyt.1 hc))
      rw [Finset.card_insert_of_notMem (by simp [hxc, hxy.ne]),
        Finset.card_insert_of_notMem hyc] at h1
      omega
    let U := (I ∪ C.image g)ᶜ
    have hu : Fintype.card V ≤ #U + #C + 1 := by
      have h1 : B.image f ∩ I ⊆ I ∩ C.image g := by
        intro z hz
        obtain ⟨hz, hzI⟩ := Finset.mem_inter.mp hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_inter.mpr ⟨hzI,
          Finset.mem_image.mpr ⟨a, Finset.mem_union_left _ ha, hgf a ha⟩⟩
      have := Finset.card_le_card h1
      have := Finset.card_union_add_card_inter I (C.image g)
      have : #(C.image g) ≤ #C := Finset.card_image_le
      unfold U; rw [Finset.card_compl]; omega
    let Y := fun w => avail H G U C g w
    have hbound : ∀ w, dg H C w < d → d * p + r + 2 ≤ #(Y w) + p := by
      intro w hw
      have h1 := avail_card (H := H) (G := G) (U := U) (B := C) (x := w) (f := g)
        (fun a _ => (dg_mono (Finset.subset_univ _) _).trans (h.maxdeg _))
      have h2 := Nat.mul_le_mul_right (#I) hw
      rw [Nat.succ_mul] at h2
      unfold Y; omega
    have h1 := hbound x ((dg_lt_of_missing hc hyt.1 hyc hxy).trans_eq (hdeg _ (hT hx)))
    have h2 := hbound y ((dg_lt_of_missing hc hxt.1 hxc hxy.symm).trans_eq (hdeg _ hy))
    have hdj : ∀ w, Disjoint (Y w) I := by
      intro w; rw [Finset.disjoint_left]; intro z hz hzI
      exact Finset.mem_compl.mp (Finset.mem_filter.mp hz).1 (Finset.mem_union_left _ hzI)
    have hmany : ∀ w z, z ∈ Y w → z ∉ C.image g := fun _ _ hz hz' =>
      Finset.mem_compl.mp (Finset.mem_filter.mp hz).1 (Finset.mem_union_right _ hz')
    apply h.no_biclique hG (hdj x) (hdj y) _ (by omega) (by omega)
    intro a ha b hb
    obtain ⟨b', hb', hne⟩ : ∃ b' ∈ Y y, b' ≠ a := by
      obtain ⟨b', hb', hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show #({a} : Finset V) < #(Y y) by rw [Finset.card_singleton]; omega)
      exact ⟨b', hb', by simpa using hne⟩
    have key : ∀ c ∈ Y x, ∀ z ∈ Y y, c ≠ z → G.Adj c z := by
      intro c hc' z hz hcz
      by_contra hno
      have hi := hg.insert hxc (hmany _ _ hc') (Finset.mem_filter.mp hc').2
      have hi' := hi.insert (w := y) (z := z) (by simp [D, hyt.2, hxy.ne.symm]) (by
        intro hmem
        obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [Function.update_self] at he; exact hcz he
        · rw [Function.update_of_ne (by rintro rfl; exact hxc hw)] at he
          exact hmany _ _ hz (Finset.mem_image.mpr ⟨w, hw, he⟩)) (by
        intro w hw he
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [Function.update_self]; exact fun e => hno e.symm
        · rw [Function.update_of_ne (by rintro rfl; exact hxc hw)]
          exact (Finset.mem_filter.mp hz).2 w hw he)
      have he : insert y (insert x C) = B ∪ T := by
        ext z; simp only [C, D, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]; grind
      rw [he] at hi'
      refine hfail ⟨_, hi', fun w hw => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact hyt.2 hw),
        Function.update_of_ne (by rintro rfl; exact hxt.2 hw), hgf w hw]
    by_cases e : a = b
    · subst b
      obtain ⟨a', ha', hae⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show #({a, b'} : Finset V) < #(Y x)
          by have := Finset.card_le_two (a := a) (b := b'); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hae
      exact absurd (key a' ha' b' hb' hae.2) (indep_nbhd hG a _
        (by simp [nb, (key a' ha' a hb hae.1).symm]) _ (by simp [nb, key a ha b' hb' hne.symm]))
    · exact key _ ha _ hb e
  · obtain ⟨g, hg, hgf⟩ := small _ (Finset.erase_ssubset hx)
    have hc := Finset.union_subset hB
      ((Finset.erase_subset x T).trans (hT.trans Finset.sdiff_subset))
    have hwdeg := (dg_lt_of_missing hc hyt.1 (by simp [hyT, hyt.2]) hxy).trans_eq (hdeg _ (hT hx))
    have h1 := Nat.mul_le_mul_right (#I) hwdeg
    rw [Nat.succ_mul] at h1
    have hxc : x ∉ B ∪ T.erase x := by simp [hxt.2]
    obtain ⟨z, -, hz, hz'⟩ := exists_free (H := H) (G := G) (U := Finset.univ) (w := x)
      (S := B ∪ T.erase x) (g := g) (fun _ => #I) (fun a _ _ => h.maxdeg _) (by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
        change #(B ∪ T.erase x) + dg H (B ∪ T.erase x) x * #I < _
        have := Finset.card_le_card hc; omega)
    have hi := hg.insert hxc hz hz'
    rw [← Finset.union_insert, Finset.insert_erase hx] at hi
    refine hfail ⟨_, hi, fun w hw => ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact hxt.2 hw), hgf w hw]

end

/-! ## Counting compatible pairs -/

section

variable {α V : Type}

open Classical in
lemma small_inter {F : α → Finset V} {T : Finset α} {q : ℕ}
    (hi : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → #(F x ∩ F y) ≤ q) :
    2 * (∑ x ∈ T, #(F x)) + #T * q ≤ 2 * #(T.biUnion F) + #T * #T * q := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have h1 : #(F x ∩ T.biUnion F) ≤ #T * q := by
      rw [Finset.inter_biUnion]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun y hy => ?_
      exact hi _ (by simp) _ (by simp [hy]) (by rintro rfl; exact hx hy)
    have h2 := ih (fun a ha b hb => hi a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb))
    have h3 := Finset.card_union_add_card_inter (F x) (T.biUnion F)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.biUnion_insert]
    nlinarith

open Classical in
lemma many_good [Fintype α] {S : Finset V} (F : α → Finset V) {a k c : ℕ}
    (hF : ∀ x, F x ⊆ S) (hsize : ∀ x, #S ≤ #(F x) + a) (hk : 0 < k)
    (hc : 0 < c) (hcrit : 2 * (c + 1) * a + (c + 1) * c * (k - 1) < 2 * c * #S)
    (g : α → α → ℕ) (hg : ∀ x y, x ≠ y → k ≤ #(F x ∩ F y) → 1 ≤ g x y) :
    Fintype.card α ^ 2 ≤ c * Fintype.card α + c * ∑ x, ∑ y, g x y := by
  let K : SimpleGraph α := {
    Adj := fun x y => x ≠ y ∧ #(F x ∩ F y) < k
    symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  have hK : K.CliqueFree (c + 1) := by
    intro T ht
    have h1 := small_inter (F := F) (T := T) (q := k - 1) (by
      intro x hx y hy hxy
      have h2 : #(F x ∩ F y) < k := (ht.isClique hx hy hxy).2
      omega)
    have h2 := Finset.card_le_card (Finset.biUnion_subset.mpr (fun x (_ : x ∈ T) => hF x))
    have h3 := Finset.sum_le_sum (s := T) (fun x _ => hsize x)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      ht.card_eq] at h3
    rw [ht.card_eq] at h1
    nlinarith
  have hbound := (Nat.mul_le_mul_left (2 * c) hK.card_edgeFinset_le).trans mul_turanNumber_le
  have h1 : Fintype.card α ^ 2 ≤ 2 * #K.edgeFinset + Fintype.card α + ∑ x, ∑ y, g x y := by
    have hdiag (x : α) : 1 = ∑ y : α, if x = y then 1 else 0 := by simp
    have hsum : Fintype.card α ^ 2 = ∑ _x : α, ∑ _y : α, (1 : ℕ) := by simp [pow_two]
    have hcard : Fintype.card α = ∑ _x : α, (1 : ℕ) := by simp
    rw [hsum, ← K.sum_degrees_eq_twice_card_edges, hcard, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← K.card_neighborFinset_eq_degree]
    have haux : K.neighborFinset x = ({y | K.Adj x y} : Finset α) := by ext; simp
    rw [haux, Finset.card_filter]
    conv_rhs => lhs; rhs; rw [hdiag x]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst y; simp
    by_cases he : K.Adj x y
    · simp [he, hxy]
    · have h2 := hg x y hxy (le_of_not_gt (fun h => he ⟨hxy, h⟩))
      simp only [he, ite_false]; omega
  have h2 := Nat.mul_le_mul_left c h1
  rw [Nat.sub_mul, one_mul] at hbound
  have h3 := Nat.mul_le_mul_right (Fintype.card α ^ 2) hc
  change 1 * Fintype.card α ^ 2 ≤ _ at h3
  rw [one_mul] at h3
  nlinarith [Nat.sub_add_cancel h3]

lemma choose_c {a d p r k l m : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (hkp : k ≤ p)
    (hr : 2 * (a + k) ≤ 5 * r) (hl : 2 * k + 2 ≤ l) (hm : l + 2 ≤ m + k)
    (ha : a + k ≤ l + r) :
    ∃ c : ℕ, 0 < c ∧ 2 * (c + 1) * a + (c + 1) * c * (k - 1) <
      2 * c * (a + d * p + r + 1) ∧
      c * ((k - 1) * m ^ 2) + l * (c * m) < l * m ^ 2 := by
  classical
  have hd' := Nat.mul_le_mul_right p hd
  have aux : ∀ c, 0 < c → c * k + 2 ≤ l → c ≤ m → c * (c * k + 2) < (c + 2) * m →
      c * ((k - 1) * m ^ 2) + l * (c * m) < l * m ^ 2 := by
    intro c hc h1 h2 h3
    have h4 := Nat.mul_le_mul_right (m - c) h1
    rw [Nat.mul_sub, Nat.mul_sub] at h4
    have h5 : c * ((k - 1) * m) + l * c < l * m := by
      have hh := Nat.mul_le_mul_left (c * k + 2) h2
      have hh' := Nat.mul_le_mul_left l h2
      nlinarith [Nat.sub_add_cancel hh, Nat.sub_add_cancel hh',
        congrArg (fun z => c * (z * m)) (Nat.sub_add_cancel hk)]
    nlinarith [Nat.mul_lt_mul_of_pos_right h5 (show 0 < m by omega)]
  by_cases h : a + 3 * (k - 1) < 2 * (d * p + r + 1)
  · have h1 := aux 2 (by omega) hl (by omega) (by omega)
    exact ⟨2, by omega, by omega, h1⟩
  · have h1 := aux 3 (by omega) (by omega) (by omega) (by omega)
    exact ⟨3, by omega, by omega, h1⟩

end

/-! ## Averaging over permutations -/

section

variable {α V : Type}

open Classical in
lemma perm_pair {T : Finset α} {x y : α} (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y)
    (a b : α) (ha : a ∉ T) (hb : b ∉ T) :
    ∃ τ : Equiv.Perm α, (∀ t ∈ T, τ t = t) ∧ (a ≠ b → τ x = a ∧ τ y = b) := by
  let e := Equiv.swap x a
  let e' := Equiv.swap (e y) b
  have he : ∀ t ∈ T, e t = t := fun t ht => Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact hx ht) (by rintro rfl; exact ha ht)
  refine ⟨e.trans e', fun t ht => ?_, fun hab => ?_⟩
  · rw [Equiv.trans_apply, he t ht]
    exact Equiv.swap_apply_of_ne_of_ne (by
      intro h; have := e.injective ((he t ht).trans h); exact hy (this ▸ ht))
      (by rintro rfl; exact hb ht)
  · have ex : e x = a := Equiv.swap_apply_left _ _
    refine ⟨?_, Equiv.swap_apply_left _ _⟩
    rw [Equiv.trans_apply, ex]
    exact Equiv.swap_apply_of_ne_of_ne (by rw [← ex]; exact e.injective.ne hxy) hab

open Classical in
noncomputable def good [DecidableEq α] [Fintype α] (G : SimpleGraph V)
    (S : Finset V) (f : α → V) (L : Finset α) (k : ℕ)
    (σ : Equiv.Perm α) : ℕ := if k ≤ #{z ∈ S | ∀ x ∈ L, ¬ G.Adj z (f (σ x))} then 1 else 0

open Classical in
lemma good_sum [DecidableEq α] [Fintype α] [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {f : α → V}
    {k c m d b : ℕ} (hmax : ∀ v, dH G v ≤ Fintype.card α)
    (hS : d * Fintype.card α + b ≤ #S + Fintype.card α)
    (hm : m + d = Fintype.card α + 2) (hk : 0 < k) (hd : 2 ≤ d) (hc : 0 < c)
    (hcrit : 2 * (c + 1) * Fintype.card α + (c + 1) * c * (k - 1) <
      2 * c * (Fintype.card α + b)) {L : Finset α} (hL : #L = d) :
    Fintype.card (Equiv.Perm α) * m ^ 2 ≤ Fintype.card (Equiv.Perm α) * (c * m) +
      c * (m ^ 2 * ∑ σ, good G S f L k σ) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #L by omega)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (show 0 < #(L.erase x) by rw [Finset.card_erase_of_mem hx]; omega)
  let T := (L.erase x).erase y
  have hxT : x ∉ T := by simp [T]
  have hyT : y ∉ T := by simp [T]
  have hT : #T + 2 = d := by
    unfold T; rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
  let M := Tᶜ
  have hM : Fintype.card M = m := by
    change Fintype.card ↥Tᶜ = m
    rw [Fintype.card_coe, Finset.card_compl]; omega
  choose τ htau htau' using fun (a b : M) =>
    perm_pair hxT hyT (Finset.mem_erase.mp hy).1.symm a.1 b.1
    (Finset.mem_compl.mp a.2) (Finset.mem_compl.mp b.2)
  have haux : ∀ σ : Equiv.Perm α, m ^ 2 ≤ c * m + c *
      ∑ a : M, ∑ b : M, good G S f L k (σ * τ a b) := by
    intro σ
    let U := {z ∈ S | ∀ i ∈ T, ¬ G.Adj z (f (σ i))}
    let F := fun a : M => {z ∈ U | ¬ G.Adj z (f (σ a.1))}
    have hu : Fintype.card α + b ≤ #U := by
      let bad := T.biUnion fun i => {z ∈ S | G.Adj z (f (σ i))}
      have h1 : #bad ≤ #T * Fintype.card α := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
        refine le_trans (Finset.card_le_card ?_) (hmax (f (σ i)))
        intro z hz; exact Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hz).2.symm⟩
      have h2 : #S ≤ #U + #bad := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro z hz
        simp only [U, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, hz, true_and]
        by_cases h : ∃ a ∈ T, G.Adj z (f (σ a))
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      rw [← hT, Nat.add_mul] at hS
      omega
    have hF : ∀ a, #U ≤ #(F a) + Fintype.card α := by
      intro a
      have h1 := dg_add_ndg (G := G) U (f (σ a.1))
      have h2 := (dg_mono (G := G) (Finset.subset_univ U) _).trans (hmax (f (σ a.1)))
      have h3 : #(F a) = ndg G U (f (σ a.1)) := by
        unfold F ndg; congr 1; ext; simp only [Finset.mem_filter, G.adj_comm]
      omega
    rw [← hM]
    refine many_good (S := U) F (fun _ => Finset.filter_subset _ _) hF hk hc
      (hcrit.trans_le (Nat.mul_le_mul_left _ hu)) _ ?_
    intro a b hab hcount
    have hsub : F a ∩ F b ⊆ {z ∈ S | ∀ i ∈ L, ¬ G.Adj z (f ((σ * τ a b) i))} := by
      intro z hz
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzU, hza⟩ := Finset.mem_filter.mp ha
      obtain ⟨hzS, ht⟩ := Finset.mem_filter.mp hzU
      obtain ⟨hax, hby⟩ := htau' a b (Subtype.val_injective.ne hab)
      refine Finset.mem_filter.mpr ⟨hzS, fun i hi => ?_⟩
      rw [Equiv.Perm.mul_apply]
      by_cases hix : i = x
      · rw [hix, hax]; exact hza
      by_cases hiy : i = y
      · rw [hiy, hby]; exact (Finset.mem_filter.mp hb).2
      have hiT : i ∈ T := by simp [T, hix, hiy, hi]
      rw [htau _ _ i hiT]; exact ht i hiT
    unfold good
    rw [ite_eq_left (hcount.trans (Finset.card_le_card hsub))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => haux σ)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ (α := Equiv.Perm α))
    (t := Finset.univ (α := M))] at hsum
  have hper : ∀ a b : M, (∑ σ, good G S f L k (σ * τ a b)) = ∑ σ, good G S f L k σ :=
    fun a b => Equiv.sum_comp (Equiv.mulRight (τ a b)) (good G S f L k)
  have he : (∑ a : M, ∑ σ, ∑ b : M, good G S f L k (σ * τ a b)) =
      m ^ 2 * ∑ σ, good G S f L k σ := by
    calc _ = ∑ a : M, ∑ b : M, ∑ σ, good G S f L k (σ * τ a b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [hper, Finset.sum_const, Finset.card_univ, hM,
        smul_eq_mul, pow_two, mul_assoc]
  simp only [he, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum

end

/-! ## Embedding the vertices of higher degree -/

section

variable {W V : Type} [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {A : Finset W} {I : Finset V} {d p r k : ℕ}

open Classical in
lemma Tight.select (h : Tight H G A I d p r) {D : Finset W} (L : W → Finset I)
    (hl : ∀ w ∈ D, #(L w) = d) (hk : 0 < k) (hkp : k ≤ p) (hr : 2 * (#I + k) ≤ 5 * r)
    (hlc : 2 * k + 2 ≤ #D) (hm : #D + d ≤ #I + k) (ha : #I + k ≤ #D + r) :
    ∃ σ : Equiv.Perm I, ∃ P ⊆ D, #P = k ∧ ∀ w ∈ P,
      k ≤ #{z ∈ Iᶜ | ∀ x ∈ L w, ¬ G.Adj z (σ x).1} := by
  let m := #I + 2 - d
  have hmc : m + d = #I + 2 := by unfold m; omega
  obtain ⟨c, hc, hcrit, harith⟩ := choose_c h.two hk hkp hr hlc
    (show #D + 2 ≤ m + k by omega) ha
  let F := fun w => good G Iᶜ (fun x : I => x.1) (L w) k
  let M := Fintype.card (Equiv.Perm I)
  have h1 : ∀ w ∈ D, M * m ^ 2 ≤ M * (c * m) + c * (m ^ 2 * ∑ σ, F w σ) := by
    intro w hw
    refine good_sum (α := I) (G := G) (S := Iᶜ) (f := fun x : I => x.1) (m := m)
      (L := L w) (b := d * p + r + 1) (d := d) ?_ ?_ ?_ hk h.two hc ?_ (hl w hw)
    · intro v; rw [Fintype.card_coe]; exact h.maxdeg v
    · rw [Fintype.card_coe, Finset.card_compl]
      have := h.room
      rw [h.size, Nat.mul_add] at this
      omega
    · rw [Fintype.card_coe]; exact hmc
    · rw [Fintype.card_coe]; simpa only [Nat.add_assoc] using hcrit
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h2
  have h3 : ∃ σ, k ≤ ∑ w ∈ D, F w σ := by
    by_contra! hn
    have h4 := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => show ∑ w ∈ D, F w σ ≤ k - 1 by
      have := hn σ; omega)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h4
    have h5 := Nat.mul_le_mul_left c (Nat.mul_le_mul_left (m ^ 2) h4)
    have hM : 0 < M := Fintype.card_pos
    have h6 := Nat.mul_lt_mul_of_pos_left harith hM
    unfold M at *
    linarith only [h2, h5, h6]
  obtain ⟨σ, hσ⟩ := h3
  let R := fun w => k ≤ #{z ∈ Iᶜ | ∀ x ∈ L w, ¬ G.Adj z (σ x).1}
  have hR : k ≤ #(D.filter R) := by
    rw [Finset.card_filter]; exact hσ
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hR
  exact ⟨σ, P, hP.trans (Finset.filter_subset _ _), hPc,
    fun w hw => (Finset.mem_filter.mp (hP hw)).2⟩

open Classical in
lemma Tight.place_high (h : Tight H G A I d p r) {C D : Finset W}
    (hC : C ⊆ A) (hD : D ⊆ A) (hDC : #D + #C = #I + k)
    (hCd : ∀ w ∈ C, d < dg H A w) (hDd : ∀ w ∈ D, dg H A w = d)
    (hn : ∀ w ∈ D, ∀ x ∈ A, H.Adj w x → x ∈ C)
    (hk : 0 < k) (hkp : k ≤ p) (hlc : 2 * k + 2 ≤ #D) :
    ∃ f, PE H G C f ∧ (∀ a ∈ C, f a ∈ I) ∧ ∃ P ⊆ D, #P = k ∧
      ∀ w ∈ P, k ≤ #(avail H G Iᶜ C f w) := by
  have he : ∑ w ∈ C, dg H A w ≤ d * #C + r := by
    have h1 : d * #(A \ C) ≤ ∑ w ∈ A \ C, dg H A w := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun w hw => h.mindeg w (Finset.mem_sdiff.mp hw).1
    have h2 := h.sum
    rw [← Finset.sum_sdiff hC, ← Finset.card_sdiff_add_card_eq_card hC, Nat.mul_add] at h2
    omega
  have hCr : #C ≤ r := by
    have h1 : (d + 1) * #C ≤ ∑ w ∈ C, dg H A w := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hCd
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hdeg : ∀ w ∈ D, dg H C w = d := by
    intro w hw
    rw [← hDd w hw]
    apply le_antisymm (dg_mono hC w)
    exact Finset.card_le_card fun a ha => Finset.mem_filter.mpr
      ⟨hn w hw _ (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2,
        (Finset.mem_filter.mp ha).2⟩
  have h5 : 2 * (#I + k) ≤ 5 * r := by
    have h1 : #D * d ≤ d * #C + r := by
      have h2 : #D * d = ∑ w ∈ D, dg H C w := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun w hw => (hdeg _ hw).symm
      rw [h2]
      have h3 : (∑ w ∈ D, dg H C w) = ∑ x ∈ C, dg H D x := by
        simp only [dg_eq_sum]; rw [Finset.sum_comm]; simp only [H.adj_comm]
      rw [h3]; exact le_trans (Finset.sum_le_sum fun _ _ => dg_mono hD _) he
    by_cases h' : #D ≤ #C
    · omega
    have h6 := Nat.mul_le_mul_right (#D - #C) h.two
    rw [Nat.mul_sub, Nat.mul_sub d, mul_comm d (#D)] at h6
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < #D by omega)
  have hCd' : d ≤ #C := (hdeg u hu).symm.le.trans (Finset.card_filter_le _ _)
  have hI : 0 < #I := by have := h.two; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hI
  obtain ⟨e⟩ : Nonempty (C ↪ I) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_coe]; omega)
  let g : W → I := fun w => if hw : w ∈ C then e ⟨w, hw⟩ else ⟨i, hi⟩
  have hinj : Set.InjOn g C := by
    intro x hx y hy heq
    simp only [g, dite_eq_left (show x ∈ C from hx), dite_eq_left (show y ∈ C from hy)] at heq
    exact congrArg Subtype.val (e.injective heq)
  let L := fun w => ({x ∈ C | H.Adj w x} : Finset W).image g
  obtain ⟨σ, P, hP, hc, hav⟩ := h.select L (by
    intro w hw; unfold L
    rw [Finset.card_image_of_injOn (hinj.mono (by exact Finset.filter_subset _ _))]
    exact hdeg w hw) hk hkp h5 hlc (by omega) (by omega)
  let f := fun w => (σ (g w)).1
  refine ⟨f, ⟨fun a ha b hb hab => hinj ha hb (σ.injective (Subtype.ext hab)),
    fun a _ b _ _ => h.indep _ (σ (g a)).2 _ (σ (g b)).2⟩,
    fun a _ => (σ (g a)).2, P, hP, hc, fun w hw => (hav w hw).trans (Finset.card_le_card ?_)⟩
  intro z hz
  obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz, fun a ha he' => hz' (g a) (Finset.mem_image.mpr
    ⟨a, Finset.mem_filter.mpr ⟨ha, he'⟩, rfl⟩)⟩

end

/-! ## The triangle bound -/

section

variable {W V : Type} [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {A : Finset W} {I : Finset V} {d p r : ℕ}

lemma Tight.few_pairs (h : Tight H G A I d p r) (hG : ¬ cycleGraph 3 ⊑ G)
    {J : Finset W} (hJ : J ⊆ A) (hJd : ∀ w ∈ J, dg H A w = d)
    (hn : ∀ w ∈ J, ∃ u ∈ J, H.Adj w u) : #J < p := by
  classical
  by_contra! hlarge
  let 𝒯 := J.powerset.filter fun T => #T < p ∧ ∀ w ∈ T, ∃ u ∈ T, H.Adj w u
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card
    ⟨∅, by simp [𝒯, h.pos]⟩
  obtain ⟨ht, htc, htn⟩ := Finset.mem_filter.mp ht
  have hT := Finset.mem_powerset.mp ht
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show #T < #J by omega)
  obtain ⟨u, hu, hwu⟩ := hn w hw
  let Q := insert w (insert u T)
  have hQ : Q ⊆ J := Finset.insert_subset hw (Finset.insert_subset hu hT)
  have hQn : ∀ x ∈ Q, ∃ y ∈ Q, H.Adj x y := by
    intro x hx
    simp only [Q, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | ht'
    · exact ⟨u, by simp [Q], hwu⟩
    · exact ⟨w, by simp [Q], hwu.symm⟩
    · obtain ⟨y, hy, hxy⟩ := htn _ ht'
      exact ⟨y, by simp [Q, hy], hxy⟩
  have hQc : p ≤ #Q := by
    by_contra! he
    have h1 := hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ, he, hQn⟩)
    exact (Finset.card_lt_card (show T ⊂ Q from (Finset.ssubset_iff_of_subset
      (by intro a ha; simp [Q, ha])).mpr ⟨w, by simp [Q], hw'⟩)).not_ge h1
  have h2 : #Q ≤ p + 1 := by
    have := Finset.card_insert_le w (insert u T)
    have := Finset.card_insert_le u T
    unfold Q; omega
  have hs := h.size
  have h3 := Finset.card_sdiff_add_card_eq_card (hQ.trans hJ)
  have hV := h.room
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f, hf, hfI⟩ := PE.of_indep (H := H) (A := A \ Q) h.indep (by omega)
  refine h.pairs hG hf Finset.sdiff_subset ?_ ?_ ?_
  · have hfi : (A \ Q).image f ⊆ I := Finset.image_subset_iff.mpr hfI
    rw [Finset.inter_eq_left.mpr hfi, Finset.card_image_of_injOn (by
      intro a ha b hb; exact hf.1 a ha b hb)]
    omega
  · rw [Finset.sdiff_sdiff_eq_self (hQ.trans hJ)]
    exact fun x hx => hJd x (hQ hx)
  · rwa [Finset.sdiff_sdiff_eq_self (hQ.trans hJ)]

lemma Tight.finish (h : Tight H G A I d p r) (hG : ¬ cycleGraph 3 ⊑ G) : False := by
  classical
  let L := {w ∈ A | dg H A w = d}
  let J := {w ∈ L | ∃ u ∈ L, H.Adj w u}
  let D := L \ J
  let C := A \ L
  have hL : L ⊆ A := Finset.filter_subset _ _
  have hJ : J ⊆ L := Finset.filter_subset _ _
  have hD : D ⊆ L := Finset.sdiff_subset
  have hC : C ⊆ A := Finset.sdiff_subset
  have hLd : ∀ w ∈ L, dg H A w = d := fun _ hw => (Finset.mem_filter.mp hw).2
  have hCd : ∀ w ∈ C, d < dg H A w := by
    intro w hw
    obtain ⟨hw, hw'⟩ := Finset.mem_sdiff.mp hw
    exact lt_of_le_of_ne (h.mindeg _ hw) (fun he => hw' (Finset.mem_filter.mpr ⟨hw, he.symm⟩))
  have hn : ∀ w ∈ J, ∃ u ∈ J, H.Adj w u := by
    intro w hw
    obtain ⟨hwL, u, hu, hwu⟩ := Finset.mem_filter.mp hw
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, w, hwL, hwu.symm⟩, hwu⟩
  have hn' : ∀ w ∈ D, ∀ x ∈ A, H.Adj w x → x ∈ C := by
    intro w hw x hx hwx
    obtain ⟨hwL, hwJ⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hx, fun hxL => hwJ (Finset.mem_filter.mpr ⟨hwL, x, hxL, hwx⟩)⟩
  have hj := h.few_pairs hG (hJ.trans hL) (fun w hw => hLd _ (hJ hw)) hn
  have hs := h.size
  have h1 : #D + #J = #L := Finset.card_sdiff_add_card_eq_card hJ
  have h2 : #C + #L = #A := Finset.card_sdiff_add_card_eq_card hL
  have h3 : d * p + 2 ≤ #L := h.many
  have h4 := Nat.mul_le_mul_right p h.two
  let k := p - #J
  have hk : k + #J = p := Nat.sub_add_cancel hj.le
  obtain ⟨f, hf, hfI, P, hP, hPc, hav⟩ := h.place_high hC (hD.trans hL)
    (show #D + #C = #I + k by omega) hCd (fun w hw => hLd _ (hD hw)) hn'
    (by omega) (by omega) (by omega)
  let B := A \ (J ∪ P)
  have hp : P ⊆ A := hP.trans (hD.trans hL)
  have hPJ : Disjoint J P := Finset.disjoint_left.mpr fun w hw hw' =>
    (Finset.mem_sdiff.mp (hP hw')).2 hw
  have hBc : #B = #I := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.union_subset (hJ.trans hL) hp)
    rw [Finset.card_union_of_disjoint hPJ] at hc
    unfold B; omega
  have hCB : C ⊆ B := by
    intro w hw
    obtain ⟨hwA, hwL⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hwA, fun hm => hwL (Finset.union_subset hJ (hP.trans hD) hm)⟩
  obtain ⟨g, hg, hgf, hgI⟩ := hf.extend_indep (T := B \ C) h.indep hfI Finset.disjoint_sdiff
    (by have := Finset.card_sdiff_add_card_eq_card hCB; omega)
  rw [Finset.union_sdiff_of_subset hCB] at hg
  have hgB : ∀ w ∈ B, g w ∈ I := by
    intro w hw
    by_cases hc : w ∈ C
    · rw [hgf _ hc]; exact hfI w hc
    · exact hgI _ (Finset.mem_sdiff.mpr ⟨hw, hc⟩)
  have hdj : Disjoint B P := Finset.disjoint_left.mpr fun w hw hw' =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hw')
  obtain ⟨l, hl, hlg, -⟩ := hg.greedy hdj (fun _ => Iᶜ) (by
    intro T hT ⟨w, hw⟩
    refine ⟨w, hw, fun g' _ hg' _ => ?_⟩
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := (T.erase w).image g')
      (t := avail H G Iᶜ C f w) (by
        have := Finset.card_erase_add_one hw
        have := Finset.card_le_card hT
        have := hav w (hT hw)
        exact lt_of_le_of_lt Finset.card_image_le (by omega))
    obtain ⟨hzS, hzC⟩ := Finset.mem_filter.mp hz
    refine ⟨z, hzS, ?_, ?_⟩
    · rw [Finset.image_union, Finset.mem_union, not_or]
      refine ⟨?_, hz'⟩
      rintro hmem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
      rw [hg' a ha] at hzS
      exact Finset.mem_compl.mp hzS (hgB a ha)
    · intro a ha hwa
      have haA : a ∈ A := Finset.union_subset (show B ⊆ A from Finset.sdiff_subset)
        ((Finset.erase_subset _ _).trans (hT.trans hp)) ha
      have haC := hn' _ (hP (hT hw)) _ haA hwa
      rw [hg' a (hCB haC), hgf a haC]
      exact hzC a haC hwa)
  have hEq : B ∪ P = A \ J := by
    ext w
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    have : w ∈ P → w ∈ A ∧ w ∉ J := fun hw => ⟨hp hw, (Finset.mem_sdiff.mp (hP hw)).2⟩
    tauto
  rw [hEq] at hl
  refine h.pairs hG hl Finset.sdiff_subset ?_ ?_ ?_
  · have hc : B.image g ⊆ (A \ J).image l ∩ I := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨a, hEq ▸ Finset.mem_union_left _ ha, hlg a ha⟩,
        hgB a ha⟩
    have hc' := Finset.card_le_card hc
    rw [Finset.card_image_of_injOn (by intro a ha b hb; exact hg.1 a ha b hb), hBc] at hc'
    omega
  · rw [Finset.sdiff_sdiff_eq_self (hJ.trans hL)]
    exact fun w hw => hLd _ (hJ hw)
  · rwa [Finset.sdiff_sdiff_eq_self (hJ.trans hL)]

theorem connected_three : ∃ M, ConnectedBound 3 M := by
  classical
  refine ⟨0, fun W _ H hc _ V _ G hG hV => ?_⟩
  have hn := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hn
  by_contra hno
  obtain ⟨A, I, d, p, r, h⟩ := obstruction hG hV (by omega) hno
  exact h.finish hG

end

/-! ## Matching components and the general bound -/

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A clique `S` completely joined to `T` contains `C_k` as soon as `|S| ≥ ⌈k/2⌉`, `|T| ≥ ⌊k/2⌋`. -/
private lemma cycle_of_join {S T : Finset V} (hST : Disjoint S T)
    (hS : (k + 1) / 2 ≤ #S) (hT : k / 2 ≤ #T)
    (hSS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) (hSTa : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) :
    cycleGraph k ⊑ G := by
  classical
  let s := S.equivFin.symm
  let t := T.equivFin.symm
  let f : Fin k → V := fun i =>
    if h : i.val % 2 = 0 then (s ⟨i.val / 2, by omega⟩ : V)
    else (t ⟨i.val / 2, by omega⟩ : V)
  have fe (i : Fin k) (h : i.val % 2 = 0) : f i = s ⟨i.val / 2, by omega⟩ := dite_eq_left h
  have fo (i : Fin k) (h : ¬ i.val % 2 = 0) : f i = t ⟨i.val / 2, by omega⟩ := dite_eq_right h
  have ms (i : Fin k) (h : i.val % 2 = 0) : f i ∈ S := by rw [fe i h]; exact (s _).2
  have mt (i : Fin k) (h : ¬ i.val % 2 = 0) : f i ∈ T := by rw [fo i h]; exact (t _).2
  have inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · rw [fe i hi, fe j hj] at hij
      have := congrArg Fin.val (s.injective (Subtype.ext hij))
      simp only at this
      exact Fin.ext (by omega)
    · exact absurd (hij ▸ ms i hi) (Finset.disjoint_right.mp hST (mt j hj))
    · exact absurd (hij ▸ mt i hi) (Finset.disjoint_left.mp hST (ms j hj))
    · rw [fo i hi, fo j hj] at hij
      have := congrArg Fin.val (t.injective (Subtype.ext hij))
      simp only at this
      exact Fin.ext (by omega)
  have key (i j : Fin k) (h : (i - j).val = 1) : G.Adj (f i) (f j) := by
    have hne : i ≠ j := by
      rintro rfl
      have hz : (i - i).val = 0 := by rw [Fin.val_sub]; simp [Nat.sub_add_cancel i.2.le]
      omega
    rw [Fin.val_sub] at h
    have hi := i.2
    have hj := j.2
    by_cases hei : i.val % 2 = 0 <;> by_cases hej : j.val % 2 = 0
    · exact hSS _ (ms i hei) _ (ms j hej) (inj.ne hne)
    · exact hSTa _ (ms i hei) _ (mt j hej)
    · exact (hSTa _ (ms j hej) _ (mt i hei)).symm
    · exfalso
      by_cases hle : j.val ≤ i.val
      · rw [show k - j.val + i.val = (i.val - j.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  exact ⟨⟨⟨f, fun {i j} h => by
    rcases cycleGraph_adj'.mp h with h | h
    · exact key i j h
    · exact (key j i h).symm⟩, inj⟩⟩

/-- A red clique with `k` vertices contains `C_k`. -/
private lemma cycle_of_clique {S : Finset V} (hS : k ≤ #S)
    (hSS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : cycleGraph k ⊑ G := by
  classical
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := S) (n := (k + 1) / 2) (by omega)
  have h1 : #(S \ A) = #S - #A := Finset.card_sdiff_of_subset hA
  refine cycle_of_join (S := A) (T := S \ A) Finset.disjoint_sdiff hAc.ge (by omega)
    (fun x hx y hy => hSS x (hA hx) y (hA hy)) fun x hx y hy => ?_
  rw [Finset.mem_sdiff] at hy
  exact hSS x (hA hx) y hy.1 (by rintro rfl; exact hy.2 hx)

/-- A set of pairwise disjoint non-edges of `G` inside `U`. -/
private structure IsBlueMatching (G : SimpleGraph V) (U : Finset V)
    (P : Finset (V × V)) : Prop where
  left : ∀ p ∈ P, p.1 ∈ U
  right : ∀ p ∈ P, p.2 ∈ U
  ne : ∀ p ∈ P, p.1 ≠ p.2
  blue : ∀ p ∈ P, ¬ G.Adj p.1 p.2
  disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private lemma IsBlueMatching.insert [DecidableEq V] {U : Finset V} {P : Finset (V × V)}
    (h : IsBlueMatching G U P) {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hb : ¬ G.Adj x y) (hx' : ∀ p ∈ P, p.1 ≠ x ∧ p.2 ≠ x) (hy' : ∀ p ∈ P, p.1 ≠ y ∧ p.2 ≠ y) :
    IsBlueMatching G U (insert (x, y) P) ∧ #(insert (x, y) P) = #P + 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Finset.card_insert_of_notMem fun hm => (hx' _ hm).1 rfl⟩
  · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp; exacts [hx, h.left p hp]
  · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp; exacts [hy, h.right p hp]
  · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp; exacts [hxy, h.ne p hp]
  · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp; exacts [hb, h.blue p hp]
  · intro p hp q hq hpq
    rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hq with rfl | hq
    · exact absurd rfl hpq
    · exact ⟨(hx' q hq).1.symm, (hx' q hq).2.symm, (hy' q hq).1.symm, (hy' q hq).2.symm⟩
    · exact ⟨(hx' p hp).1, (hy' p hp).1, (hx' p hp).2, (hy' p hp).2⟩
    · exact h.disj p hp q hq hpq

private lemma IsBlueMatching.mono {U : Finset V} {P Q : Finset (V × V)}
    (h : IsBlueMatching G U P) (hQ : Q ⊆ P) : IsBlueMatching G U Q :=
  ⟨fun p hp => h.left p (hQ hp), fun p hp => h.right p (hQ hp), fun p hp => h.ne p (hQ hp),
    fun p hp => h.blue p (hQ hp), fun p hp q hq => h.disj p (hQ hp) q (hQ hq)⟩

/-- **Matchings.** In a `C_k`-free graph, every set of `2t + ⌊(k-1)/2⌋` vertices contains `t`
disjoint non-edges, once `t` is large. -/
private lemma exists_blueMatching (hk : 3 ≤ k) (hG : ¬ cycleGraph k ⊑ G) {t : ℕ}
    (ht : k * k + k ≤ t) {U : Finset V} (hU : 2 * t + (k - 1) / 2 ≤ #U) :
    ∃ P, IsBlueMatching G U P ∧ #P = t := by
  classical
  let Good : ℕ → Prop := fun s => ∃ P, IsBlueMatching G U P ∧ #P = s
  have h0 : Good 0 := ⟨∅, ⟨by simp, by simp, by simp, by simp, by simp⟩, rfl⟩
  set s := Nat.findGreatest Good t with hs
  have hgs : Good s := Nat.findGreatest_spec (Nat.zero_le t) h0
  have hst : s ≤ t := Nat.findGreatest_le t
  rcases hst.lt_or_eq with hlt | heq
  swap
  · rw [← heq]; exact hgs
  exfalso
  have hmax : ¬ Good (s + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self s) hlt
  obtain ⟨P, hP, hPs⟩ := hgs
  let C := P.biUnion fun p => ({p.1, p.2} : Finset V)
  have hCc : #C ≤ 2 * s := by
    refine (Finset.card_biUnion_le_card_mul _ _ 2 fun p _ => Finset.card_le_two).trans ?_
    rw [hPs, mul_comm]
  let R := U \ C
  have hRc : (k - 1) / 2 + 2 ≤ #R := by
    have := Finset.le_card_sdiff C U
    change _ ≤ #(U \ C)
    omega
  have hRc' : 2 * t + (k - 1) / 2 ≤ #R + 2 * s := by
    have := Finset.le_card_sdiff C U
    change _ ≤ #(U \ C) + _
    omega
  have hRU : ∀ x ∈ R, x ∈ U := fun x hx => (Finset.mem_sdiff.mp hx).1
  have hRC : ∀ x ∈ R, ∀ p ∈ P, p.1 ≠ x ∧ p.2 ≠ x := by
    intro x hx p hp
    have := (Finset.mem_sdiff.mp hx).2
    simp only [C, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists,
      not_and, not_or] at this
    exact ⟨Ne.symm (this p hp).1, Ne.symm (this p hp).2⟩
  have hRR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hb
    obtain ⟨h1, h2⟩ := hP.insert (hRU x hx) (hRU y hy) hxy hb (hRC x hx) (hRC y hy)
    exact hmax ⟨_, h1, by rw [h2, hPs]⟩
  have hRk : #R < k := by
    by_contra! h
    exact hG (cycle_of_clique h hRR)
  have hswap : ∀ p ∈ P, ∀ u ∈ R, ∀ w ∈ R, u ≠ w → G.Adj p.1 u ∨ G.Adj p.2 w := by
    intro p hp u hu w hw huw
    by_contra! hb
    have hE := hP.mono (Finset.erase_subset p P)
    have hd : ∀ q ∈ P.erase p, q.1 ≠ p.1 ∧ q.2 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.2 := by
      intro q hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
      have := hP.disj q hq p hp hne
      exact ⟨this.1, this.2.2.1, this.2.1, this.2.2.2⟩
    obtain ⟨h1, h2⟩ := hE.insert (hP.left p hp) (hRU u hu) (hRC u hu p hp).1 hb.1
      (fun q hq => ⟨(hd q hq).1, (hd q hq).2.1⟩)
      (fun q hq => hRC u hu q (Finset.mem_of_mem_erase hq))
    obtain ⟨h3, h4⟩ := h1.insert (hP.right p hp) (hRU w hw) (hRC w hw p hp).2 hb.2
      (by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hP.ne p hp, (hRC u hu p hp).2.symm⟩
        · exact ⟨(hd q hq).2.2.1, (hd q hq).2.2.2⟩)
      (by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨(hRC w hw p hp).1, huw⟩
        · exact hRC w hw q (Finset.mem_of_mem_erase hq))
    have h5 := Finset.card_erase_add_one hp
    exact hmax ⟨_, h3, by omega⟩
  obtain ⟨r₀, hr₀⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have hchoice : ∀ p ∈ P, ∃ c u, (c = p.1 ∨ c = p.2) ∧ u ∈ R ∧ ∀ w ∈ R, w ≠ u → G.Adj c w := by
    intro p hp
    by_cases h1 : ∀ w ∈ R, G.Adj p.1 w
    · exact ⟨p.1, r₀, Or.inl rfl, hr₀, fun w hw _ => h1 w hw⟩
    · push Not at h1
      obtain ⟨u, hu, hub⟩ := h1
      exact ⟨p.2, u, Or.inr rfl, hu, fun w hw hwu =>
        (hswap p hp u hu w hw hwu.symm).resolve_left hub⟩
  have : Nonempty V := ⟨r₀⟩
  choose! c u hc hu hcu using hchoice
  have hPk : #R * k ≤ #P := by
    have : #R * k ≤ k * k := Nat.mul_le_mul_right k hRk.le
    omega
  obtain ⟨u₀, hu₀, hfib⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := P) (t := R)
    (n := k) hu ⟨r₀, hr₀⟩ hPk
  let T := (P.filter fun p => u p = u₀).image c
  have hcinj : Set.InjOn c (P.filter fun p => u p = u₀ : Finset (V × V)) := by
    intro p hp q hq hpq
    have hp := (Finset.mem_filter.mp hp).1
    have hq := (Finset.mem_filter.mp hq).1
    by_contra hne
    have := hP.disj p hp q hq hne
    rcases hc p hp with h1 | h1 <;> rcases hc q hq with h2 | h2 <;> rw [h1, h2] at hpq <;> tauto
  have hTc : k ≤ #T := by rw [Finset.card_image_of_injOn hcinj]; exact hfib
  refine hG (cycle_of_join (S := R.erase u₀) (T := T) ?_ ?_ (by omega) ?_ ?_)
  · rw [Finset.disjoint_left]
    intro x hx hxT
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxT
    have hp := (Finset.mem_filter.mp hp).1
    have := hRC _ (Finset.mem_of_mem_erase hx) p hp
    rcases hc p hp with h1 | h1 <;> rw [h1] at this <;> tauto
  · rw [Finset.card_erase_of_mem hu₀]; omega
  · exact fun x hx y hy => hRR x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, hpu⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
    exact (hcu p hp x h2 (by rw [hpu]; exact h1)).symm

/-! ### Gluing over connected components -/

variable {W : Type*} {H : SimpleGraph W}

/-- Embed a union of components first and the rest into the unused vertices. -/
private lemma glue {S : Set W} (hS : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S)
    (f : S → V) (hf : Function.Injective f) (hfa : ∀ a b, H.Adj a.1 b.1 → ¬ G.Adj (f a) (f b))
    (h : H.induce Sᶜ ⊑ (G.induce (Set.range f)ᶜ)ᶜ) : H ⊑ Gᶜ := by
  classical
  obtain ⟨g⟩ := h
  have hg (x) : (g x).1 ∉ Set.range f := (g x).2
  let F : W → V := fun w => if h : w ∈ S then f ⟨w, h⟩ else (g ⟨w, h⟩).1
  have Fp (w) (h : w ∈ S) : F w = f ⟨w, h⟩ := dite_eq_left h
  have Fn (w) (h : w ∉ S) : F w = (g ⟨w, h⟩).1 := dite_eq_right h
  have inj : Function.Injective F := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [Fp a ha, Fp b hb] at hab
      exact congrArg Subtype.val (hf hab)
    · rw [Fp a ha, Fn b hb] at hab
      exact absurd ⟨_, hab⟩ (hg _)
    · rw [Fn a ha, Fp b hb] at hab
      exact absurd ⟨_, hab.symm⟩ (hg _)
    · rw [Fn a ha, Fn b hb] at hab
      exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  refine ⟨⟨⟨F, fun {a b} hab => ?_⟩, inj⟩⟩
  rw [compl_adj]
  refine ⟨inj.ne hab.ne, ?_⟩
  by_cases ha : a ∈ S
  · have hb := hS a ha b hab
    rw [Fp a ha, Fp b hb]
    exact hfa _ _ hab
  · have hb : b ∉ S := fun hb => ha (hS b hb a hab.symm)
    rw [Fn a ha, Fn b hb]
    have := g.toHom.map_adj (show (H.induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    exact ((compl_adj _ _ _).mp this).2

private lemma edges_split [Finite W] {S : Set W} :
    (H.induce S).edgeSet.ncard + (H.induce Sᶜ).edgeSet.ncard ≤ H.edgeSet.ncard := by
  classical
  let i (T : Set W) : Sym2 T → Sym2 W := Sym2.map Subtype.val
  have hi (T : Set W) : Function.Injective (i T) := Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ (hi S), ← Set.ncard_image_of_injective _ (hi Sᶜ),
    ← Set.ncard_union_eq]
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;>
    · induction e with | _ x y => exact he
  · rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', h⟩
    induction e with | _ x y => ?_
    induction e' with | _ x' y' => ?_
    simp only [i, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact x'.2 (h ▸ x.2)
    · exact x'.2 (h ▸ y.2)

private lemma isContained_of_card_le [Fintype W] {I : Finset V} (hI : Fintype.card W ≤ #I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : H ⊑ Gᶜ := by
  obtain ⟨g⟩ : Nonempty (W ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa using hI)
  have inj : Function.Injective fun w => (g w).1 := Subtype.val_injective.comp g.injective
  exact ⟨⟨⟨fun w => (g w).1, fun {a b} hab => (compl_adj _ _ _).mpr
    ⟨inj.ne hab.ne, h _ (g a).2 _ (g b).2⟩⟩, inj⟩⟩

/-- Finite Ramsey theorem, in the form used here. -/
private lemma exists_ramsey (k s : ℕ) : ∃ R, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ cycleGraph k ⊑ G → R ≤ Fintype.card V →
      ∃ I : Finset V, #I = s ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey k s
  refine ⟨N, fun V _ G hG hV => ?_⟩
  obtain ⟨g⟩ : Nonempty (Fin N ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases hN (G.comap g) with h | h
  · refine absurd ?_ hG
    obtain ⟨c⟩ := h
    exact ⟨⟨⟨fun x => g (c x), fun {a b} hab => c.toHom.map_adj
      (show (completeGraph (Fin k)).Adj a b
      from hab.ne)⟩, g.injective.comp c.injective⟩⟩
  · obtain ⟨c⟩ := h
    refine ⟨Finset.univ.image fun x => g (c x), ?_, ?_⟩
    · exact (Finset.card_image_of_injective _ (g.injective.comp c.injective)).trans (by simp)
    · intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := by rintro rfl; exact hxy.ne rfl
      exact ((compl_adj _ _ _).mp (c.toHom.map_adj (show (completeGraph (Fin s)).Adj a b
        from hab))).2 hxy

private lemma free_induce (hG : ¬ cycleGraph k ⊑ G) (S : Set V) :
    ¬ cycleGraph k ⊑ G.induce S := fun h => hG (h.trans ⟨(Embedding.induce S).toCopy⟩)

/-- Every edge has an end of degree at least two, and no vertex is isolated. -/
private def NoSmall (H : SimpleGraph W) : Prop :=
  ∀ v, ∃ w, H.Adj v w ∧ ∃ u, (u ≠ w ∧ H.Adj v u) ∨ (u ≠ v ∧ H.Adj w u)

private lemma exists_component [Nonempty W] (H : SimpleGraph W) :
    ∃ S : Set W, S.Nonempty ∧ (∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) ∧ (H.induce S).Connected := by
  let c := H.connectedComponentMk (Classical.arbitrary W)
  refine ⟨c.supp, c.nonempty_supp, fun a ha b hab => ?_, c.maximal_connected_induce_supp.prop⟩
  exact (c.mem_supp_congr_adj hab).mp ha

private lemma NoSmall.induce {S : Set W} (h : NoSmall H)
    (hS : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) : NoSmall (H.induce S) := by
  intro v
  obtain ⟨w, hw, u, hu⟩ := h v
  have hwS := hS v v.2 w hw
  refine ⟨⟨w, hwS⟩, hw, ?_⟩
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨u, hS v v.2 u h2⟩, Or.inl ⟨fun e => h1 (congrArg Subtype.val e), h2⟩⟩
  · exact ⟨⟨u, hS w hwS u h2⟩, Or.inr ⟨fun e => h1 (congrArg Subtype.val e), h2⟩⟩

private lemma NoSmall.two_le [Finite W] [Nonempty W] (h : NoSmall H) :
    2 ≤ H.edgeSet.ncard := by
  obtain ⟨w, hw, u, hu⟩ := h (Classical.arbitrary W)
  set v : W := Classical.arbitrary W
  have key : ∃ e ∈ H.edgeSet, e ≠ s(v, w) := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s(v, u), h2, by simp [h1, hw.ne]⟩
    · exact ⟨s(w, u), h2, by simp [h1, hw.ne.symm]⟩
  obtain ⟨e, he, hne⟩ := key
  rw [← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (by rintro _ (rfl | rfl); exacts [he, hw]) (Set.toFinite _)

private lemma closed_compl {S : Set W} (hS : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) :
    ∀ a ∈ Sᶜ, ∀ b, H.Adj a b → b ∈ Sᶜ := fun a ha b hab hb => ha (hS b hb a hab.symm)

private lemma card_compl_range [Fintype V] {S : Set W} [Fintype S] (f : S → V)
    (hf : Function.Injective f) [Fintype ↥(Set.range f)ᶜ] :
    Fintype.card ↥(Set.range f)ᶜ + Fintype.card S = Fintype.card V := by
  classical
  rw [← Set.card_range_of_injective hf, Fintype.card_compl_set]
  exact Nat.sub_add_cancel (set_fintype_card_le_univ _)

private lemma card_split [Fintype W] (S : Set W) [Fintype S] [Fintype ↥Sᶜ] :
    Fintype.card S + Fintype.card ↥Sᶜ = Fintype.card W := by
  classical
  rw [Fintype.card_compl_set]
  exact Nat.add_sub_cancel' (set_fintype_card_le_univ _)

private lemma nonsmall_card : ∀ (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → NoSmall H → 2 * Fintype.card W ≤ 3 * H.edgeSet.ncard := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro W _ H hn hH
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  obtain ⟨S, hSn, hS, hc⟩ := exists_component H
  have : Nonempty S := hSn.to_subtype
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
  have h2 := (hH.induce hS).two_le
  have h3 := card_split S
  have h4 : 0 < Fintype.card S := Fintype.card_pos
  have h5 := ih (Fintype.card ↥Sᶜ) (by omega) ↥Sᶜ (H.induce Sᶜ) rfl
    (hH.induce (closed_compl hS))
  have h6 := edges_split (H := H) (S := S)
  omega

private lemma bound_noSmall {M R : ℕ} (hM : ConnectedBound k M)
    (hR : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G → R ≤ Fintype.card V →
      ∃ I : Finset V, #I = M + 1 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∀ (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W = n → NoSmall H →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
        2 * H.edgeSet.ncard + (k - 1) / 2 ≤ Fintype.card V →
        Fintype.card W + R ≤ Fintype.card V → H ⊑ Gᶜ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro W _ H hn hH V _ G hG hV hV'
  rcases isEmpty_or_nonempty W with hW | hW
  · exact isContained_of_card_le (I := ∅) (by simp) (by simp)
  obtain ⟨S, hSn, hS, hc⟩ := exists_component H
  have : Nonempty S := hSn.to_subtype
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
  have h2 := (hH.induce hS).two_le
  have h3 := card_split S
  have h4 : 0 < Fintype.card S := Fintype.card_pos
  have h6 := edges_split (H := H) (S := S)
  have hcopy : H.induce S ⊑ Gᶜ := by
    by_cases hb : M ≤ (H.induce S).edgeSet.ncard
    · exact hM S (H.induce S) hc hb V G hG (by omega)
    · obtain ⟨I, hI, hI'⟩ := hR V G hG (by omega)
      exact isContained_of_card_le (I := I) (by omega) hI'
  obtain ⟨f⟩ := hcopy
  have h7 := card_compl_range f f.injective
  refine glue hS f f.injective (fun a b hab =>
    ((compl_adj _ _ _).mp (f.toHom.map_adj (show (H.induce S).Adj a b from hab))).2) ?_
  exact ih (Fintype.card ↥Sᶜ) (by omega) ↥Sᶜ (H.induce Sᶜ) rfl (hH.induce (closed_compl hS))
    _ _ (free_induce hG _) (by omega) (by omega)

private lemma edges_split_eq [Finite W] {S : Set W} (hS : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) :
    H.edgeSet.ncard ≤ (H.induce S).edgeSet.ncard + (H.induce Sᶜ).edgeSet.ncard := by
  classical
  let i (T : Set W) : Sym2 T → Sym2 W := Sym2.map Subtype.val
  have hi (T : Set W) : Function.Injective (i T) := Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ (hi S), ← Set.ncard_image_of_injective _ (hi Sᶜ)]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
  intro e he
  induction e with | _ x y => ?_
  by_cases hx : x ∈ S
  · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hS x hx y he⟩), he, rfl⟩
  · exact Or.inr ⟨s(⟨x, hx⟩, ⟨y, closed_compl hS x hx y he⟩), he, rfl⟩

/-- A perfect matching: every vertex has exactly one neighbour. -/
private lemma matching_labels (h : ∀ v, ∃ w, H.Adj v w ∧ ∀ u, H.Adj v u → u = w) :
    ∃ J : W → H.edgeSet × Bool, Function.Injective J ∧ ∀ v w, H.Adj v w → (J v).1 = (J w).1 := by
  classical
  choose p hp hpu using h
  let e (v : W) : H.edgeSet := ⟨s(v, p v), hp v⟩
  have he {v w} (hvw : H.Adj v w) : e v = e w := by
    have h1 := hpu v w hvw
    have h2 := hpu w v hvw.symm
    exact Subtype.ext (by simp only [e, ← h1, ← h2]; exact Sym2.eq_swap)
  refine ⟨fun v => (e v, decide ((Quot.out (e v).1).1 = v)), ?_, fun v w hvw => he hvw⟩
  intro v w hvw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  have h3 : s(v, p v) = s(w, p w) := congrArg Subtype.val h1
  by_contra hne
  have h4 : v = p w ∧ p v = w := by
    rcases Sym2.eq_iff.mp h3 with ⟨h, -⟩ | h
    exacts [absurd h hne, h]
  have h5 : (Quot.out (e v).1) = (v, p v) ∨ (Quot.out (e v).1) = (p v, v) := by
    have : s((Quot.out (e v).1).1, (Quot.out (e v).1).2) = s(v, p v) := Quot.out_eq (e v).1
    rcases Sym2.eq_iff.mp this with h | h
    exacts [Or.inl (Prod.ext h.1 h.2), Or.inr (Prod.ext h.1 h.2)]
  have h6 : (Quot.out (e w).1) = (Quot.out (e v).1) := by rw [h1]
  rw [decide_eq_decide, h6] at h2
  rcases h5 with h5 | h5 <;> rw [h5] at h2 <;> simp only at h2
  · exact hne (by simpa using h2)
  · exact (hp v).ne (h2.mpr h4.2).symm

private lemma isContained_of_blueMatching [Finite W] {U : Finset V} {P : Finset (V × V)}
    (hP : IsBlueMatching G U P) (h : ∀ v, ∃ w, H.Adj v w ∧ ∀ u, H.Adj v u → u = w)
    (hPc : H.edgeSet.ncard ≤ #P) : H ⊑ Gᶜ := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨J, hJ, hJa⟩ := matching_labels h
  obtain ⟨g⟩ : Nonempty (H.edgeSet ↪ P) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hPc)
  let K : H.edgeSet × Bool → V := fun x => if x.2 then (g x.1).1.1 else (g x.1).1.2
  have hK : Function.Injective K := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ hab
    by_cases hee : e = e'
    · subst hee
      have hne := hP.ne _ (g e).2
      cases b <;> cases b' <;> simp only [K, ite_true, Bool.false_eq_true, ite_false] at hab
      exacts [rfl, absurd hab.symm hne, absurd hab hne, rfl]
    · have := hP.disj _ (g e).2 _ (g e').2 (fun h => hee (g.injective (Subtype.ext h)))
      cases b <;> cases b' <;> simp_all [K]
  refine ⟨⟨⟨fun v => K (J v), fun {v w} hvw => ?_⟩, hK.comp hJ⟩⟩
  rw [compl_adj]
  refine ⟨(hK.comp hJ).ne hvw.ne, ?_⟩
  have h1 := hJa v w hvw
  have h2 : (J v).2 ≠ (J w).2 := fun h2 => hvw.ne (hJ (Prod.ext h1 h2))
  have h3 := hP.blue _ (g (J v).1).2
  simp only [K, ← h1]
  cases hv : (J v).2 <;> cases hw : (J w).2 <;> simp_all [G.adj_comm]

private lemma card_le_of_matching [Fintype W]
    (h : ∀ v, ∃ w, H.Adj v w ∧ ∀ u, H.Adj v u → u = w) :
    Fintype.card W ≤ 2 * H.edgeSet.ncard := by
  classical
  obtain ⟨J, hJ, -⟩ := matching_labels h
  have := Fintype.card_le_of_injective J hJ
  rwa [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card (α := H.edgeSet),
    Nat.card_coe_set_eq, mul_comm] at this

/-- Reduction to connected graphs. -/
private lemma bound_of_connected (hk : 3 ≤ k) (h : ∃ M, ConnectedBound k M) :
    ∃ M, ∀ (W : Type) [Fintype W] (H : SimpleGraph W), (∀ v, ∃ w, H.Adj v w) →
      M ≤ H.edgeSet.ncard → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ cycleGraph k ⊑ G →
        2 * H.edgeSet.ncard + (k - 1) / 2 ≤ Fintype.card V → H ⊑ Gᶜ := by
  classical
  obtain ⟨M₁, hM₁⟩ := h
  obtain ⟨R, hR⟩ := exists_ramsey k (M₁ + 1)
  obtain ⟨R', hR'⟩ := exists_ramsey k (2 * (k * k + k))
  refine ⟨2 * R + 2 * R' + 2 * (k * k + k), fun W _ H hH hm V _ G hG hV => ?_⟩
  let S : Set W := {v | ∃ w, H.Adj v w ∧ ∃ u, (u ≠ w ∧ H.Adj v u) ∨ (u ≠ v ∧ H.Adj w u)}
  have hS : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S := by
    rintro v ⟨w, hw, u, hu⟩ b hb
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hbw : b = w
      · exact ⟨v, hb.symm, u, Or.inr ⟨hbw ▸ h1, h2⟩⟩
      · exact ⟨v, hb.symm, w, Or.inr ⟨Ne.symm hbw, hw⟩⟩
    · by_cases hbw : b = w
      · exact ⟨v, hb.symm, u, Or.inl ⟨h1, hbw ▸ h2⟩⟩
      · exact ⟨v, hb.symm, w, Or.inr ⟨Ne.symm hbw, hw⟩⟩
  have hS1 : NoSmall (H.induce S) := by
    rintro ⟨v, w, hw, u, hu⟩
    have hwS := hS v ⟨w, hw, u, hu⟩ w hw
    refine ⟨⟨w, hwS⟩, hw, ?_⟩
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨u, hS v ⟨w, hw, u, Or.inl ⟨h1, h2⟩⟩ u h2⟩,
        Or.inl ⟨fun e => h1 (congrArg Subtype.val e), h2⟩⟩
    · exact ⟨⟨u, hS w hwS u h2⟩, Or.inr ⟨fun e => h1 (congrArg Subtype.val e), h2⟩⟩
  have hS2 : ∀ v : ↥Sᶜ, ∃ w, (H.induce Sᶜ).Adj v w ∧ ∀ u, (H.induce Sᶜ).Adj v u → u = w := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hH v
    refine ⟨⟨w, closed_compl hS v hv w hw⟩, hw, fun u hu => ?_⟩
    by_contra hne
    exact hv ⟨w, hw, u, Or.inl ⟨fun e => hne (Subtype.ext e), hu⟩⟩
  have h1 := nonsmall_card _ _ (H.induce S) rfl hS1
  have h2 := card_le_of_matching hS2
  have h3 := edges_split (H := H) (S := S)
  have h4 := edges_split_eq hS
  obtain ⟨f⟩ : H.induce S ⊑ Gᶜ :=
    bound_noSmall hM₁ hR _ _ (H.induce S) rfl hS1 V G hG (by omega) (by omega)
  have h7 := card_compl_range f f.injective
  refine glue hS f f.injective (fun a b hab =>
    ((compl_adj _ _ _).mp (f.toHom.map_adj (show (H.induce S).Adj a b from hab))).2) ?_
  by_cases ht : k * k + k ≤ (H.induce Sᶜ).edgeSet.ncard
  · obtain ⟨P, hP, hPc⟩ := exists_blueMatching hk (free_induce hG (Set.range f)ᶜ) ht
      (U := Finset.univ) (by rw [Finset.card_univ]; omega)
    exact isContained_of_blueMatching hP hS2 hPc.ge
  · obtain ⟨I, hI, hI'⟩ := hR' _ _ (free_induce hG (Set.range f)ᶜ) (by omega)
    exact isContained_of_card_le (I := I) (by omega) hI'

private lemma connected_bound (hk : 3 ≤ k) : ∃ M, ConnectedBound k M := by
  rcases lt_or_ge k 5 with h | h
  · interval_cases k
    exacts [connected_three, connected_four]
  · exact connected_large h

private theorem cycle_bound (hk : 3 ≤ k) : ∀ᶠ (m : ℕ) in Filter.atTop,
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
        graphPairRamsey (cycleGraph k) H ≤ 2 * m + (k - 1) / 2 := by
  obtain ⟨M, hM⟩ := bound_of_connected hk (connected_bound hk)
  filter_upwards [Filter.eventually_ge_atTop M] with m hm W _ H _ hd hHm
  refine Nat.sInf_le fun C => ?_
  by_cases hC : cycleGraph k ⊑ C
  · exact Or.inl hC
  · refine Or.inr (hM W H (fun v => ?_) (hHm ▸ hm) (Fin _) C hC (by simp [hHm]))
    exact (H.degree_pos_iff_exists_adj v).mp (hd v)

end SimpleGraph.CycleRamseySize

@[expose] public section

open Filter SimpleGraph

namespace MathlibExt.Combinatorics.ErdosProblem570Wanted

/-! Source record `FC-ErdosProblem570`, ported from FormalConjectures
`ErdosProblems/570.lean` (`theorem erdos_570`) and checked against
erdosproblems.com/570. `graphPairRamsey` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `cycleGraph` is Mathlib's. The `answer(True)`
wrapper is elaborated to a direct proposition. Status: resolved true (even
`k` by Erdős–Faudree–Rousseau–Schelp; `k = 3`, `k = 5`, and all odd `k ≥ 7`
by Goddard–Kleitman, Sidorenko, Jayawardene, and Cambie–Freschi–Morawski–
Petrova–Pokrovskiy). -/

/-- **Erdős Problem 570 (cycle versus graph Ramsey bound).** The statement that for every natural
number $k \ge 3$ there is an $M$ such that for every $m \ge M$ and every finite simple graph $H$
with exactly $m$ edges and no isolated vertices, the Ramsey number $R(C_k, H)$ of the cycle $C_k$
on $k$ vertices and $H$ is at most $2m + \lfloor (k-1)/2 \rfloor$. -/
def conjecture : Prop :=
  ∀ (k : ℕ) (_ : 3 ≤ k),
    ∀ᶠ (m : ℕ) in atTop,
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        (∀ v, 0 < H.degree v) →
        H.edgeSet.ncard = m →
        graphPairRamsey (cycleGraph k) H ≤ 2 * m + (k - 1) / 2

/--
**Resolution of Erdős Problem 570.** For every natural number $k \ge 3$ there is an $M$ such that
for every $m \ge M$ and every finite simple graph $H$ with exactly $m$ edges and no isolated
vertices, the Ramsey number $R(C_k, H)$ of the cycle $C_k$ on $k$ vertices and $H$ is at most
$2m + \lfloor (k-1)/2 \rfloor$.

Source: S. Cambie, A. Freschi, P. Morawski, K. Petrova, A. Pokrovskiy, Ramsey number
of a cycle versus a graph of a given size, arXiv:2601.10238 (2026),
https://arxiv.org/abs/2601.10238. Moved from `OpenConjectures/Combinatorics/ErdosProblem570`.
-/
public theorem conjecture_holds : conjecture :=
  fun _ hk => SimpleGraph.CycleRamseySize.cycle_bound hk

end MathlibExt.Combinatorics.ErdosProblem570Wanted
