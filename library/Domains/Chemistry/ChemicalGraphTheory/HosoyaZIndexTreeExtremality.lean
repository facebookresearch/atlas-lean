/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Hosoya's $Z$-index tree extremality theorem

Among trees with $n$ vertices, the Hosoya index, the number of matchings with the empty one
included, is minimized by the star, with value $n$, and maximized by the path, with value the
Fibonacci number $F_{n+1}$; for $n \ge 4$ only these trees attain the bounds.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

private noncomputable def matchingFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset (Sym2 V)) :=
  letI := Classical.decPred fun M : Finset (Sym2 V) ↦
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f) ∧
      ∀ e ∈ M, ∀ x ∈ e, x ∈ S
  G.edgeFinset.powerset.filter fun M ↦
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f) ∧
      ∀ e ∈ M, ∀ x ∈ e, x ∈ S

private noncomputable def matchingOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (matchingFinset G S).card

private theorem mem_matchingFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {M : Finset (Sym2 V)} :
    M ∈ matchingFinset G S ↔
      M ⊆ G.edgeFinset ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f) ∧
        ∀ e ∈ M, ∀ x ∈ e, x ∈ S := by
  classical
  simp only [matchingFinset, Finset.mem_filter, Finset.mem_powerset]

private theorem matchingOn_univ_eq_hosoya {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    matchingOn G Finset.univ = hosoyaMatchingIndex G := by
  classical
  unfold matchingOn matchingFinset hosoyaMatchingIndex
  congr 1
  ext M
  simp

private theorem matchingOn_congr {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    matchingOn G Finset.univ = matchingOn H Finset.univ := by
  classical
  unfold matchingOn
  refine Finset.card_bij (fun M _ ↦ M.image (Sym2.map e)) ?_ ?_ ?_
  · intro M hM
    rw [mem_matchingFinset] at hM ⊢
    refine ⟨?_, ?_, fun _ _ _ _ ↦ Finset.mem_univ _⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyE := hM.1 hy
      induction y using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeFinset, e.map_rel_iff] using hyE
    · intro x₁ hx₁ x₂ hx₂ hne w hw₁ hw₂
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
      have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg (Sym2.map e) h)
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hw₁
      obtain ⟨v, hv, huv⟩ := Sym2.mem_map.mp hw₂
      have huv' : u = v := e.injective huv.symm
      subst huv'
      exact hM.2.1 y₁ hy₁ y₂ hy₂ hyne u hu hv
  · intro M₁ _ M₂ _ h
    ext y
    have hinj : Function.Injective (Sym2.map (e : V → W)) := Sym2.map.injective e.injective
    constructor <;> intro hy
    · have : Sym2.map e y ∈ M₂.image (Sym2.map e) := h ▸ Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hze⟩
      exact (hinj hze) ▸ hz
    · have : Sym2.map e y ∈ M₁.image (Sym2.map e) := h.symm ▸ Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hze⟩
      exact (hinj hze) ▸ hz
  · intro N hN
    rw [mem_matchingFinset] at hN
    refine ⟨N.image (Sym2.map e.symm), ?_, ?_⟩
    · rw [mem_matchingFinset]
      refine ⟨?_, ?_, fun _ _ _ _ ↦ Finset.mem_univ _⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hyE := hN.1 hy
        induction y using Sym2.ind with
        | _ a b =>
          simpa [SimpleGraph.mem_edgeFinset, e.symm.map_rel_iff] using hyE
      · intro x₁ hx₁ x₂ hx₂ hne w hw₁ hw₂
        rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
        have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg (Sym2.map e.symm) h)
        obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hw₁
        obtain ⟨v, hv, huv⟩ := Sym2.mem_map.mp hw₂
        have huv' : u = v := e.symm.injective huv.symm
        subst huv'
        exact hN.2.1 y₁ hy₁ y₂ hy₂ hyne u hu hv
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hz
      · intro hx
        refine ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, ?_⟩
        simp [Sym2.map_map]

private theorem hosoyaMatchingIndex_congr {n m : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    hosoyaMatchingIndex G = hosoyaMatchingIndex H := by
  rw [← matchingOn_univ_eq_hosoya, ← matchingOn_univ_eq_hosoya]
  exact matchingOn_congr e

private theorem matchingOn_eq_matchingOn_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    matchingOn G S = matchingOn (G.induce (S : Set V)) Finset.univ := by
  classical
  unfold matchingOn
  let f : Sym2 (↥(S : Set V)) → Sym2 V := Sym2.map Subtype.val
  have hfinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  refine Finset.card_bij (fun M _ ↦ M.image f) ?_ ?_ ?_ |>.symm
  · intro M hM
    rw [mem_matchingFinset] at hM ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyE := hM.1 hy
      induction y using Sym2.ind with
      | _ a b =>
        simpa [f, SimpleGraph.mem_edgeFinset] using hyE
    · intro x₁ hx₁ x₂ hx₂ hne w hw₁ hw₂
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
      have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg f h)
      obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hw₁
      obtain ⟨v, hv, huv⟩ := Sym2.mem_map.mp hw₂
      have huv' : u = v := Subtype.val_injective huv.symm
      subst huv'
      exact hM.2.1 y₁ hy₁ y₂ hy₂ hyne u hu hv
    · intro x hx w hw
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hw
      exact u.2
  · intro M₁ _ M₂ _ h
    ext y
    constructor <;> intro hy
    · have : f y ∈ M₂.image f := h ▸ Finset.mem_image_of_mem f hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hze⟩
      exact (hfinj hze) ▸ hz
    · have : f y ∈ M₁.image f := h.symm ▸ Finset.mem_image_of_mem f hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hze⟩
      exact (hfinj hze) ▸ hz
  · intro N hN
    rw [mem_matchingFinset] at hN
    have hex : ∀ e ∈ N, ∃ y : Sym2 (↥(S : Set V)), f y = e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        exact ⟨s(⟨a, hN.2.2 s(a, b) he a (by simp)⟩,
          ⟨b, hN.2.2 s(a, b) he b (by simp)⟩), rfl⟩
    let M : Finset (Sym2 (↥(S : Set V))) :=
      Finset.univ.filter fun y ↦ f y ∈ N
    refine ⟨M, ?_, ?_⟩
    · rw [mem_matchingFinset]
      refine ⟨?_, ?_, fun _ _ _ _ ↦ Finset.mem_univ _⟩
      · intro y hy
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hfE := hN.1 hy
        induction y using Sym2.ind with
        | _ a b =>
          simpa [f, SimpleGraph.mem_edgeFinset] using hfE
      · intro y₁ hy₁ y₂ hy₂ hne w hw₁ hw₂
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        have hfne : f y₁ ≠ f y₂ := fun h ↦ hne (hfinj h)
        exact hN.2.1 (f y₁) hy₁ (f y₂) hy₂ hfne w.1 (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩)
          (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
    · ext e
      simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro he
        obtain ⟨y, rfl⟩ := hex e he
        exact ⟨y, he, rfl⟩

private theorem matchingOn_empty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : matchingOn G ∅ = 1 := by
  classical
  unfold matchingOn
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext M
  rw [Finset.mem_singleton, mem_matchingFinset]
  constructor
  · rintro ⟨_, _, hsub⟩
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.ind with
    | _ a b =>
      exact absurd (hsub s(a, b) he a (by simp)) (Finset.notMem_empty a)
  · rintro rfl
    exact ⟨Finset.empty_subset _, by simp, by simp⟩

private theorem matchingOn_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : matchingOn G {v} = 1 := by
  classical
  unfold matchingOn
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext M
  rw [Finset.mem_singleton, mem_matchingFinset]
  constructor
  · rintro ⟨hE, _, hsub⟩
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have heE := hE he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using heE
      have ha : a = v := Finset.mem_singleton.mp (hsub s(a, b) he a (by simp))
      have hb : b = v := Finset.mem_singleton.mp (hsub s(a, b) he b (by simp))
      rw [ha, hb] at hadj
      exact G.loopless.irrefl v hadj
  · rintro rfl
    exact ⟨Finset.empty_subset _, by simp, by simp⟩

private theorem matchingOn_erase_add_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    matchingOn G S =
      matchingOn G (S.erase v) +
        ∑ u ∈ S.filter (G.Adj v), matchingOn G ((S.erase v).erase u) := by
  classical
  let A : Finset (Finset (Sym2 V)) := (matchingFinset G S).filter fun M ↦ ∀ e ∈ M, v ∉ e
  let B : Finset (Finset (Sym2 V)) := (matchingFinset G S).filter fun M ↦ ¬ ∀ e ∈ M, v ∉ e
  have hsplit : matchingOn G S = A.card + B.card := by
    unfold matchingOn
    rw [← Finset.card_filter_add_card_filter_not (s := matchingFinset G S)
      (fun M ↦ ∀ e ∈ M, v ∉ e)]
  have hA : A = matchingFinset G (S.erase v) := by
    ext M
    simp only [A, Finset.mem_filter, mem_matchingFinset, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hE, hM, hS⟩, hno⟩
      exact ⟨hE, hM, fun e he x hx ↦ ⟨fun hxv ↦ hno e he (hxv ▸ hx), hS e he x hx⟩⟩
    · rintro ⟨hE, hM, hS⟩
      exact ⟨⟨hE, hM, fun e he x hx ↦ (hS e he x hx).2⟩,
        fun e he hve ↦ (hS e he v hve).1 rfl⟩
  let withEdge : V → Finset (Finset (Sym2 V)) :=
    fun u ↦ (matchingFinset G ((S.erase v).erase u)).image (insert s(v, u))
  have hB : B = (S.filter (G.Adj v)).biUnion withEdge := by
    ext M
    simp only [B, withEdge, Finset.mem_filter, mem_matchingFinset, Finset.mem_biUnion,
      Finset.mem_image, not_forall, not_not]
    constructor
    · rintro ⟨⟨hE, hM, hS⟩, ⟨e, heM, hve⟩⟩
      have heE := hE heM
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using heE
        have he_eq : ∃ u ∈ S, G.Adj v u ∧ s(a, b) = s(v, u) := by
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, hS _ heM b (by simp), hadj, rfl⟩
          · exact ⟨a, hS _ heM a (by simp), hadj.symm, Sym2.eq_swap⟩
        rcases he_eq with ⟨u, huS, hvu, hevu⟩
        rw [hevu] at heM
        refine ⟨u, ⟨huS, hvu⟩, M.erase s(v, u), ⟨?_, ?_, ?_⟩, Finset.insert_erase heM⟩
        · exact (Finset.erase_subset _ _).trans hE
        · intro e₁ he₁ e₂ he₂ hne x hx
          exact hM e₁ (Finset.mem_of_mem_erase he₁)
            e₂ (Finset.mem_of_mem_erase he₂) hne x hx
        · intro f hf x hx
          obtain ⟨hf_ne, hfM⟩ := Finset.mem_erase.mp hf
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hS f hfM x hx⟩⟩
          · intro hxu
            rw [hxu] at hx
            exact hM f hfM s(v, u) heM hf_ne u hx (by simp)
          · intro hxv
            rw [hxv] at hx
            exact hM f hfM s(v, u) heM hf_ne v hx (by simp)
    · rintro ⟨u, ⟨huS, hvu⟩, M', ⟨hE', hM', hS'⟩, rfl⟩
      have hnot : s(v, u) ∉ M' := fun h ↦
        (Finset.mem_erase.mp (hS' s(v, u) h u (by simp))).1 rfl
      refine ⟨⟨Finset.insert_subset ?_ hE', ?_, ?_⟩,
        ⟨s(v, u), Finset.mem_insert_self _ _, by simp⟩⟩
      · simpa [SimpleGraph.mem_edgeFinset] using hvu
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        rcases Finset.mem_insert.mp he₁ with rfl | he₁'
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact hne rfl
          · have h2 := hS' e₂ he₂' x hx₂
            rcases Sym2.mem_iff.mp hx₁ with hxv | hxu
            · rw [hxv] at h2
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
            · rw [hxu] at h2
              exact (Finset.mem_erase.mp h2).1 rfl
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · have h1 := hS' e₁ he₁' x hx₁
            rcases Sym2.mem_iff.mp hx₂ with hxv | hxu
            · rw [hxv] at h1
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
            · rw [hxu] at h1
              exact (Finset.mem_erase.mp h1).1 rfl
          · exact hM' e₁ he₁' e₂ he₂' hne x hx₁ hx₂
      · intro e he x hx
        rcases Finset.mem_insert.mp he with rfl | he'
        · simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS' e he' x hx))
  have hdisj : Set.PairwiseDisjoint (S.filter (G.Adj v) : Set V) withEdge := by
    intro u₁ _ u₂ _ hne
    change Disjoint (withEdge u₁) (withEdge u₂)
    rw [Finset.disjoint_left]
    intro M h1 h2
    rcases Finset.mem_image.mp h1 with ⟨M₁, hM₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨M₂, hM₂, hM12⟩
    have hmem2 : s(v, u₂) ∈ insert s(v, u₁) M₁ := hM12 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem2 with hvu | hmemM1
    · have hmemu2 : u₂ ∈ s(v, u₁) := hvu ▸ (by simp : u₂ ∈ s(v, u₂))
      simp only [Sym2.mem_iff] at hmemu2
      rcases hmemu2 with rfl | rfl
      · exact hM₂ |> fun h ↦ G.loopless.irrefl u₂
          ((Finset.mem_filter.mp (‹u₂ ∈ S.filter (G.Adj u₂)›)).2)
      · exact hne rfl
    · rw [mem_matchingFinset] at hM₁
      have hv_er := (Finset.mem_erase.mp (hM₁.2.2 s(v, u₂) hmemM1 v (by simp))).2
      exact (Finset.mem_erase.mp hv_er).1 rfl
  have hcardB : B.card = ∑ u ∈ S.filter (G.Adj v), matchingOn G ((S.erase v).erase u) := by
    rw [hB, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    unfold matchingOn
    dsimp only [withEdge]
    rw [Finset.card_image_of_injOn]
    intro M₁ hM₁ M₂ hM₂ hins
    have hnot1 : s(v, u) ∉ M₁ := fun h ↦ by
      simp only [Finset.mem_coe, mem_matchingFinset] at hM₁
      exact (Finset.mem_erase.mp (hM₁.2.2 s(v, u) h u (by simp))).1 rfl
    have hnot2 : s(v, u) ∉ M₂ := fun h ↦ by
      simp only [Finset.mem_coe, mem_matchingFinset] at hM₂
      exact (Finset.mem_erase.mp (hM₂.2.2 s(v, u) h u (by simp))).1 rfl
    have heq := congrArg (fun T : Finset (Sym2 V) ↦ T.erase s(v, u)) hins
    simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using heq
  rw [hsplit, hA, hcardB]
  rfl

private theorem matchingOn_union_of_no_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hd : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    matchingOn G (A ∪ B) = matchingOn G A * matchingOn G B := by
  classical
  unfold matchingOn
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ |>.symm
  · rintro ⟨M₁, M₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [mem_matchingFinset] at h1 h2 ⊢
    refine ⟨Finset.union_subset h1.1 h2.1, ?_, ?_⟩
    · intro e he f hf hne v hv1 hv2
      rcases Finset.mem_union.mp he with he1 | he2 <;>
        rcases Finset.mem_union.mp hf with hf1 | hf2
      · exact h1.2.1 e he1 f hf1 hne v hv1 hv2
      · exact Finset.disjoint_left.mp hd (h1.2.2 e he1 v hv1) (h2.2.2 f hf2 v hv2)
      · exact Finset.disjoint_right.mp hd (h2.2.2 e he2 v hv1) (h1.2.2 f hf1 v hv2)
      · exact h2.2.1 e he2 f hf2 hne v hv1 hv2
    · intro e he x hx
      rcases Finset.mem_union.mp he with he1 | he2
      · exact Finset.mem_union_left B (h1.2.2 e he1 x hx)
      · exact Finset.mem_union_right A (h2.2.2 e he2 x hx)
  · rintro ⟨M₁, M₂⟩ h1 ⟨N₁, N₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hM1, hM2⟩
    rcases Finset.mem_product.mp h2 with ⟨hN1, hN2⟩
    rw [mem_matchingFinset] at hM1 hM2 hN1 hN2
    have hA_eq : M₁ = N₁ := by
      have hflt := congrArg (Finset.filter fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ A) heq
      have hf : ∀ (X Y : Finset (Sym2 V)),
          (∀ e ∈ X, ∀ x ∈ e, x ∈ A) → (∀ e ∈ Y, ∀ x ∈ e, x ∈ B) →
          (X ∪ Y).filter (fun e ↦ ∀ x ∈ e, x ∈ A) = X := by
        intro X Y hXA hYB
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨heX | heY, _⟩
          · exact heX
          · induction e using Sym2.ind with
            | _ a b =>
              have : a ∈ A := ‹∀ x ∈ s(a, b), x ∈ A› a (by simp)
              have : a ∈ B := hYB s(a, b) heY a (by simp)
              exact absurd this (Finset.disjoint_left.mp hd ‹a ∈ A›)
        · intro heX
          exact ⟨Or.inl heX, hXA e heX⟩
      rwa [hf M₁ M₂ hM1.2.2 hM2.2.2, hf N₁ N₂ hN1.2.2 hN2.2.2] at hflt
    have hB_eq : M₂ = N₂ := by
      have hflt := congrArg (Finset.filter fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ B) heq
      have hf : ∀ (X Y : Finset (Sym2 V)),
          (∀ e ∈ X, ∀ x ∈ e, x ∈ A) → (∀ e ∈ Y, ∀ x ∈ e, x ∈ B) →
          (X ∪ Y).filter (fun e ↦ ∀ x ∈ e, x ∈ B) = Y := by
        intro X Y hXA hYB
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨heX | heY, _⟩
          · induction e using Sym2.ind with
            | _ a b =>
              have : a ∈ B := ‹∀ x ∈ s(a, b), x ∈ B› a (by simp)
              have : a ∈ A := hXA s(a, b) heX a (by simp)
              exact absurd this (Finset.disjoint_right.mp hd ‹a ∈ B›)
          · exact heY
        · intro heY
          exact ⟨Or.inr heY, hYB e heY⟩
      rwa [hf M₁ M₂ hM1.2.2 hM2.2.2, hf N₁ N₂ hN1.2.2 hN2.2.2] at hflt
    exact Prod.ext hA_eq hB_eq
  · intro M hM
    rw [mem_matchingFinset] at hM
    let M₁ := M.filter fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ A
    let M₂ := M.filter fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ B
    refine ⟨(M₁, M₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_matchingFinset]
      refine ⟨(Finset.filter_subset _ _).trans hM.1, ?_, ?_⟩
      · intro e he f hf hne v hv1 hv2
        exact hM.2.1 e (Finset.mem_of_mem_filter _ he) f
          (Finset.mem_of_mem_filter _ hf) hne v hv1 hv2
      · intro e he
        exact (Finset.mem_filter.mp he).2
    · rw [mem_matchingFinset]
      refine ⟨(Finset.filter_subset _ _).trans hM.1, ?_, ?_⟩
      · intro e he f hf hne v hv1 hv2
        exact hM.2.1 e (Finset.mem_of_mem_filter _ he) f
          (Finset.mem_of_mem_filter _ hf) hne v hv1 hv2
      · intro e he
        exact (Finset.mem_filter.mp he).2
    · ext e
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        have heE := hM.1 he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using heE
          have haAB := Finset.mem_union.mp (hM.2.2 s(a, b) he a (by simp))
          have hbAB := Finset.mem_union.mp (hM.2.2 s(a, b) he b (by simp))
          rcases haAB with haA | haB <;> rcases hbAB with hbA | hbB
          · left
            refine ⟨he, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> assumption
          · exact absurd hadj (hno a haA b hbB)
          · exact absurd hadj.symm (hno b hbA a haB)
          · right
            refine ⟨he, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> assumption

/-- **Hosoya index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has Hosoya index $Z(K_{1,n-1}) = n$.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(S_n) = n$. -/
public theorem hosoyaMatchingIndex_starGraph (n : ℕ) (r : Fin n) :
    hosoyaMatchingIndex (SimpleGraph.starGraph r) = n := by
  classical
  let S := SimpleGraph.starGraph r
  rw [← matchingOn_univ_eq_hosoya]
  have hmem_r : ∀ e ∈ S.edgeFinset, r ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : S.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
      rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl <;> simp
  have hset : matchingFinset S Finset.univ = insert ∅ (S.edgeFinset.image singleton) := by
    ext M
    rw [Finset.mem_insert, Finset.mem_image, mem_matchingFinset]
    constructor
    · rintro ⟨hE, hM, _⟩
      by_cases hne : M = ∅
      · left; exact hne
      · right
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        refine ⟨e, hE he, Eq.symm ?_⟩
        ext f
        rw [Finset.mem_singleton]
        constructor
        · intro hf
          by_contra hfe
          exact hM f hf e he hfe r (hmem_r f (hE hf)) (hmem_r e (hE he))
        · rintro rfl; exact he
    · rintro (rfl | ⟨e, heE, rfl⟩)
      · exact ⟨Finset.empty_subset _, by simp, by simp⟩
      · refine ⟨Finset.singleton_subset_iff.mpr heE, ?_, fun _ _ _ _ ↦ Finset.mem_univ _⟩
        intro f₁ hf₁ f₂ hf₂ hne
        rw [Finset.mem_singleton] at hf₁ hf₂
        exact absurd (hf₁.trans hf₂.symm) hne
  have hnot_emp : (∅ : Finset (Sym2 (Fin n))) ∉ S.edgeFinset.image singleton := by
    simp
  have hcard : S.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using (SimpleGraph.isTree_starGraph r).card_edgeFinset
  unfold matchingOn
  rw [hset, Finset.card_insert_of_notMem hnot_emp,
    Finset.card_image_of_injOn (fun a _ b _ h ↦ Finset.singleton_injective h)]
  omega

private theorem matchingOn_pathGraph_prefix (n : ℕ) :
    ∀ k ≤ n,
      matchingOn (SimpleGraph.pathGraph n) (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
        Nat.fib (k + 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have hempty : (Finset.univ.filter fun i : Fin n ↦ i.val < 0) = ∅ := by
        ext i; simp
      rw [hempty, matchingOn_empty, Nat.fib_one]
    | 1 =>
      have hsing : (Finset.univ.filter fun i : Fin n ↦ i.val < 1) = {⟨0, hk⟩} := by
        ext i
        simp [Fin.ext_iff]
      rw [hsing, matchingOn_singleton, Nat.fib_two]
    | k + 2 =>
      let S := Finset.univ.filter fun i : Fin n ↦ i.val < k + 2
      let v : Fin n := ⟨k + 1, by omega⟩
      have hv : v ∈ S := by simp [S, v]
      have hrec := matchingOn_erase_add_sum (SimpleGraph.pathGraph n) hv
      have hSv : S.erase v = Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 := by
        have hv_val : v.val = k + 1 := rfl
        ext i
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ne_eq, Fin.ext_iff, hv_val]
        omega
      let u : Fin n := ⟨k, by omega⟩
      have hflt : (S.filter fun i ↦ (SimpleGraph.pathGraph n).Adj v i) = {u} := by
        have hv_val : v.val = k + 1 := rfl
        have hu_val : u.val = k := rfl
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          SimpleGraph.pathGraph_adj, Fin.ext_iff]
        rw [hv_val, hu_val]
        omega
      have hSvu : (S.erase v).erase u = Finset.univ.filter fun i : Fin n ↦ i.val < k := by
        have hu_val : u.val = k := rfl
        rw [hSv]
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ne_eq, Fin.ext_iff, hu_val]
        omega
      have hfib : Nat.fib (k + 2 + 1) = Nat.fib (k + 1 + 1) + Nat.fib (k + 1) := by
        rw [Nat.fib_add_two, add_comm]
      rw [hrec, hflt, Finset.sum_singleton, hSvu, hSv,
        ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega), hfib]

/-- **Hosoya index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Hosoya index $Z(P_n) = F_{n+1}$, where $F_0 = 0$, $F_1 = 1$ and
$F_{j+2} = F_{j+1} + F_j$ are the Fibonacci numbers.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(P_n) = F_{n+1}$ with $F_0 = 0$ and
$F_1 = 1$. The source does not treat $n = 0$, where both sides are $1$. -/
public theorem hosoyaMatchingIndex_pathGraph (n : ℕ) :
    hosoyaMatchingIndex (SimpleGraph.pathGraph n) = Nat.fib (n + 1) := by
  rw [← matchingOn_univ_eq_hosoya]
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter fun i : Fin n ↦ i.val < n := by
    ext i
    simp
  rw [huniv]
  exact matchingOn_pathGraph_prefix n n le_rfl

private theorem isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic :=
  hG.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective

private theorem exists_deg_le_one_of_isAcyclic {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {S : Finset V}
    (hS : S.Nonempty) : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1 := by
  classical
  let H := G.induce (S : Set V)
  have hH : H.IsAcyclic := isAcyclic_induce hG (S : Set V)
  have : Nonempty ↥(S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hle := hH.ncard_edgeSet_add_one_le_card
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hle
  have hsum : ∑ v : ↥(S : Set V), H.degree v = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : ↥(S : Set V), H.degree v = (S.filter (G.Adj v.1)).card := by
    intro v
    change (H.neighborFinset v).card = (S.filter (G.Adj v.1)).card
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v.1 u.1 := (H.mem_neighborFinset v u).mp hu
      exact Finset.mem_filter.mpr ⟨u.2, hadj⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.val_injective h
    · intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huS⟩, (H.mem_neighborFinset v ⟨u, huS⟩).mpr hadj, rfl⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∑ v : ↥(S : Set V), 2 ≤ ∑ v : ↥(S : Set V), H.degree v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [hdeg v]
    exact hcon v.1 v.2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

private theorem matchingOn_le_fib_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k → matchingOn G S ≤ Nat.fib (k + 1) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hcard
    match k with
    | 0 =>
      rw [Finset.card_eq_zero.mp hcard, matchingOn_empty]
      simp
    | 1 =>
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [matchingOn_singleton]
      decide
    | m + 2 =>
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hG hSne
      have hrec := matchingOn_erase_add_sum G hvS
      have hcard_v : (S.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hvS, hcard]
        omega
      have hle_v : matchingOn G (S.erase v) ≤ Nat.fib (m + 2) :=
        ih (m + 1) (by omega) (S.erase v) hcard_v
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvdeg with h0 | h1
      · have hemp : S.filter (G.Adj v) = ∅ := Finset.card_eq_zero.mp h0
        rw [hrec, hemp, Finset.sum_empty, add_zero]
        exact hle_v.trans Nat.fib_le_fib_succ
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hu' := Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)
        have huv : u ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hu'.2)
        have hu_er : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, hu'.1⟩
        have hcard_vu : ((S.erase v).erase u).card = m := by
          rw [Finset.card_erase_of_mem hu_er, hcard_v]
          omega
        have hle_vu : matchingOn G ((S.erase v).erase u) ≤ Nat.fib (m + 1) :=
          ih m (by omega) ((S.erase v).erase u) hcard_vu
        have hfib : Nat.fib (m + 2 + 1) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
          rw [Nat.fib_add_two, add_comm]
        rw [hrec, hu, Finset.sum_singleton, hfib]
        omega

private theorem matchingOn_lt_fib_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {S : Finset V}
    (h2 : 2 ≤ S.card) (hdisc : ¬ (G.induce (S : Set V)).Connected) :
    matchingOn G S < Nat.fib (S.card + 1) := by
  classical
  let H := G.induce (S : Set V)
  have hne : Nonempty ↥(S : Set V) := by
    have := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨this.choose, this.choose_spec⟩⟩
  have hnot_pre : ¬ H.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x₀, y₀, hnreach⟩ := hnot_pre
  let A : Finset V := S.filter fun x ↦ ∃ hx : x ∈ S, H.Reachable x₀ ⟨x, hx⟩
  let B : Finset V := S \ A
  have hx₀A : x₀.1 ∈ A :=
    Finset.mem_filter.mpr ⟨x₀.2, x₀.2, SimpleGraph.Reachable.refl x₀⟩
  have hy₀B : y₀.1 ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨y₀.2, fun h ↦ ?_⟩
    rcases (Finset.mem_filter.mp h).2 with ⟨_, hr⟩
    exact hnreach hr
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x₀.1, hx₀A⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y₀.1, hy₀B⟩
  have hAB : A ∪ B = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases (Finset.mem_filter.mp ha).2 with ⟨haS, hra⟩
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hba : H.Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
      SimpleGraph.Adj.reachable (by simpa [H] using hadj)
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbS, hbS, hra.trans hba⟩)
  have hmul : matchingOn G S = matchingOn G A * matchingOn G B := by
    rw [← hAB]
    exact matchingOn_union_of_no_adj G hdisj hno
  have hcard_sum : A.card + B.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hAB]
  have hleA := matchingOn_le_fib_of_isAcyclic hG A.card A rfl
  have hleB := matchingOn_le_fib_of_isAcyclic hG B.card B rfl
  have hprod_le : matchingOn G A * matchingOn G B ≤
      Nat.fib (A.card + 1) * Nat.fib (B.card + 1) :=
    Nat.mul_le_mul hleA hleB
  have hfib_add := Nat.fib_add A.card B.card
  have hfib_pos : 0 < Nat.fib A.card * Nat.fib B.card :=
    Nat.mul_pos (Nat.fib_pos.mpr hA_pos) (Nat.fib_pos.mpr hB_pos)
  calc matchingOn G S
      = matchingOn G A * matchingOn G B := hmul
    _ ≤ Nat.fib (A.card + 1) * Nat.fib (B.card + 1) := hprod_le
    _ < Nat.fib A.card * Nat.fib B.card + Nat.fib (A.card + 1) * Nat.fib (B.card + 1) :=
          Nat.lt_add_of_pos_left hfib_pos
    _ = Nat.fib (S.card + 1) := by rw [← hcard_sum, hfib_add]

private theorem not_mem_support_of_isPath_of_degree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v ≤ 1) :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath → x ≠ v → y ≠ v → v ∉ p.support
  | _, _, .nil, _, hx, _, h => hx (List.mem_singleton.mp h).symm
  | x, y, .cons hxw p', hp, hx, hy, hmem => by
    classical
    rename_i w
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact hx rfl
    · by_cases hwv : w = v
      · subst w
        cases p' with
        | nil => exact hy rfl
        | cons hvz q =>
          rename_i z
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hxz : x ≠ z := by
            rintro rfl
            exact hnodup.1 (by simp)
          have h2 : ({x, z} : Finset V) ⊆ G.neighborFinset v := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hxw.symm
            · exact (G.mem_neighborFinset _ _).mpr hvz
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hxz] at hle
          change 2 ≤ G.degree v at hle
          omega
      · exact not_mem_support_of_isPath_of_degree_le_one G hv p' hp.of_cons hwv hy hmem'

private def walk_induce_of_not_mem_support {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ≠ v) →
      ∀ (hx : x ≠ v) (hy : y ≠ v), (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _, hx, _ => .nil
  | _, _, .cons hxw p', hsupp, hx, hy => by
    rename_i w
    have hw : w ≠ v := hsupp w (by simp)
    let edge : (G.induce ({v}ᶜ : Set V)).Adj ⟨_, hx⟩ ⟨w, hw⟩ := hxw
    exact .cons edge (walk_induce_of_not_mem_support p' (fun z hz ↦ hsupp z (by simp [hz])) hw hy)

private theorem isTree_induce_compl_singleton_of_degree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {v : V} (hv : G.degree v ≤ 1) (h2 : 2 ≤ Fintype.card V) :
    (G.induce ({v}ᶜ : Set V)).IsTree := by
  classical
  have hne : Nonempty ↥({v}ᶜ : Set V) := by
    have hpos : 0 < ({v} : Finset V)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_singleton]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨x, Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, isAcyclic_induce hG.isAcyclic ({v}ᶜ : Set V)⟩
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path x.1 y.1
  have hnot := not_mem_support_of_isPath_of_degree_le_one G hv p hp x.2 y.2
  exact ⟨walk_induce_of_not_mem_support p (fun z hz hzv ↦ by subst z; exact hnot hz) x.2 y.2⟩

private theorem degree_eq_one_of_induce_compl_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (h2 : 2 ≤ Fintype.card V)
    {u : V} (hconn : (G.induce ({u}ᶜ : Set V)).Connected) : G.degree u = 1 := by
  classical
  have hpos : 1 ≤ G.degree u := by
    have hcard : 0 < ({u} : Finset V)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_singleton]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    have hwne : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_compl.mp hw)
    obtain ⟨p, hp, _⟩ := hG.existsUnique_path u w
    cases p with
    | nil => exact absurd rfl hwne.symm
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
  have hle : G.degree u ≤ 1 := by
    by_contra hgt
    have h2deg : 2 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h2deg
    have hw₁' : w₁ ≠ u :=
      fun h ↦ G.loopless.irrefl u (h ▸ (G.mem_neighborFinset u w₁).mp hw₁)
    have hw₂' : w₂ ≠ u :=
      fun h ↦ G.loopless.irrefl u (h ▸ (G.mem_neighborFinset u w₂).mp hw₂)
    obtain ⟨q⟩ := hconn.preconnected ⟨w₁, hw₁'⟩ ⟨w₂, hw₂'⟩
    let q' := q.toPath
    let f : G.induce ({u}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
    let q₁ : G.Walk w₁ w₂ := q'.1.map f
    have hq₁_path : q₁.IsPath := q'.2.map (f := f) Subtype.val_injective
    have hu_not_supp : u ∉ q₁.support := by
      intro hu
      rw [SimpleGraph.Walk.support_map] at hu
      rcases List.mem_map.mp hu with ⟨⟨z, hz⟩, _, hzu⟩
      exact hz hzu
    let q₂ : G.Walk w₁ w₂ :=
      .cons ((G.mem_neighborFinset _ _).mp hw₁).symm
        (.cons ((G.mem_neighborFinset _ _).mp hw₂) .nil)
    have hq₂_path : q₂.IsPath := by
      simp [q₂, SimpleGraph.Walk.cons_isPath_iff, hne, hw₁', hw₂'.symm]
    have heq : q₁ = q₂ := (hG.existsUnique_path w₁ w₂).unique hq₁_path hq₂_path
    have hu2 : u ∈ q₂.support := by simp [q₂]
    exact hu_not_supp (heq ▸ hu2)
  omega

private def pathRevIso (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {a b} := by
    simp only [Fin.revPerm_apply, SimpleGraph.pathGraph_adj, Fin.val_rev]
    omega

private theorem degree_eq_one_pathGraph {m : ℕ} {j : Fin (m + 2)}
    (hj : (SimpleGraph.pathGraph (m + 2)).degree j = 1) :
    j = 0 ∨ j = Fin.last (m + 1) := by
  by_contra h
  push Not at h
  have h1 : j.val ≠ 0 := fun h0 ↦ h.1 (Fin.ext h0)
  have h2 : j.val ≠ m + 1 := fun hm ↦ h.2 (Fin.ext hm)
  let a : Fin (m + 2) := ⟨j.val - 1, by omega⟩
  let b : Fin (m + 2) := ⟨j.val + 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hsub : {a, b} ⊆ (SimpleGraph.pathGraph (m + 2)).neighborFinset j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      right; dsimp only [a]; omega
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      left; rfl
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hle
  change 2 ≤ (SimpleGraph.pathGraph (m + 2)).degree j at hle
  omega

private theorem iso_pathGraph_of_matchingOn_eq_fib :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → T.IsTree → matchingOn T Finset.univ = Nat.fib (n + 1) →
        Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ T _ hcard hT hZ
    classical
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      have := hT.nonempty
      rw [Fintype.card_eq_zero_iff] at hcard
      exact isEmptyElim this.some
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
      refine ⟨{ toEquiv :=
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ v
            left_inv := fun a ↦ (hv a).symm
            right_inv := fun j ↦ Fin.ext (by omega) }, map_rel_iff' := ?_ }⟩
      intro a b
      rw [hv a, hv b]
      simp
    by_cases hn2 : n = 2
    · subst hn2
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
      have hadj : ∀ x y : V, x ≠ y → T.Adj x y := by
        intro x y hxy
        obtain ⟨p⟩ := hT.connected x y
        cases p with
        | nil => exact absurd rfl hxy
        | cons hxw q =>
          rename_i w
          have hwy : w = y := by
            by_contra hne
            have h3 : ({x, y, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            have hw_ne_x : w ≠ x := hxw.ne.symm
            rw [Finset.card_insert_of_notMem (by simp [hxy, hw_ne_x.symm]),
              Finset.card_pair (Ne.symm hne), hcard] at h3
            omega
          exact hwy ▸ hxw
      refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
      intro a b
      rw [SimpleGraph.pathGraph_adj]
      constructor
      · intro h
        have hab : a ≠ b := fun he ↦ by subst he; omega
        exact hadj a b hab
      · intro h
        have hab : e a ≠ e b := fun he ↦ T.loopless.irrefl a ((e.injective he) ▸ h)
        have ha := (e a).isLt
        have hb := (e b).isLt
        simp only [ne_eq, Fin.ext_iff] at hab
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      classical
      have hSne : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
      obtain ⟨v, _, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hT.isAcyclic hSne
      have hv_filt : (Finset.univ.filter (T.Adj v)) = T.neighborFinset v := by
        ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hv_filt] at hvdeg
      have hv1 : T.degree v = 1 := by
        have hpos : 1 ≤ T.degree v := by
          have hne_oth : ∃ w : V, w ≠ v := by
            by_contra h
            push Not at h
            have hc : Fintype.card V ≤ 1 :=
              Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
            omega
          obtain ⟨w, hwv⟩ := hne_oth
          obtain ⟨p⟩ := hT.connected v w
          cases p with
          | nil => exact absurd rfl hwv.symm
          | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
        rw [← T.card_neighborFinset_eq_degree] at hpos ⊢
        omega
      obtain ⟨u, hu_nbr⟩ := Finset.card_eq_one.mp hv1
      have huv : u ≠ v := by
        have h := (T.mem_neighborFinset v u).mp (hu_nbr ▸ Finset.mem_singleton_self u)
        exact h.ne.symm
      have hrec := matchingOn_erase_add_sum T (Finset.mem_univ v)
      have hfilt_eq : Finset.univ.filter (T.Adj v) = {u} := by
        rw [hv_filt, hu_nbr]
      rw [hfilt_eq, Finset.sum_singleton] at hrec
      let T' := T.induce ({v}ᶜ : Set V)
      have hT' : T'.IsTree := isTree_induce_compl_singleton_of_degree_le_one hT hvdeg (by omega)
      have hcard_er : (Finset.univ.erase v).card = m + 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        omega
      let e_fin : ↥(Finset.univ.erase v) ≃ ↥({v}ᶜ : Set V) :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard' : Fintype.card ↥({v}ᶜ : Set V) = m + 2 := by
        rw [← Fintype.card_congr e_fin, Fintype.card_coe, hcard_er]
      have hZ_v : matchingOn T (Finset.univ.erase v) = matchingOn T' Finset.univ := by
        have h' := matchingOn_eq_matchingOn_induce T (Finset.univ.erase v)
        let e' : T.induce ((Finset.univ.erase v : Finset V) : Set V) ≃g T' :=
          { toEquiv :=
              { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1⟩
                invFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨x.2, Finset.mem_univ _⟩)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        rw [h', matchingOn_congr e']
      have hle_v : matchingOn T (Finset.univ.erase v) ≤ Nat.fib (m + 3) := by
        apply matchingOn_le_fib_of_isAcyclic hT.isAcyclic
        exact hcard_er
      have hle_vu : matchingOn T ((Finset.univ.erase v).erase u) ≤ Nat.fib (m + 2) := by
        refine matchingOn_le_fib_of_isAcyclic hT.isAcyclic (m + 1) _ ?_
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩), hcard_er]
        omega
      have hfib : Nat.fib (m + 3 + 1) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
        rw [Nat.fib_add_two, add_comm]
      have hEq_v : matchingOn T' Finset.univ = Nat.fib (m + 3) := by
        rw [← hZ_v]
        omega
      have hEq_vu : matchingOn T ((Finset.univ.erase v).erase u) = Nat.fib (m + 2) := by
        omega
      obtain ⟨φ⟩ := ih (m + 2) (by omega) T' hcard' hT' hEq_v
      let u' : ↥({v}ᶜ : Set V) := ⟨u, huv⟩
      have hu'_deg : T'.degree u' = 1 := by
        cases m with
        | zero =>
          have hcard2 : Fintype.card ↥({v}ᶜ : Set V) = 2 := hcard'
          have hne_oth : ∃ w : ↥({v}ᶜ : Set V), w ≠ u' := by
            by_contra h
            push Not at h
            have hc := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
            omega
          obtain ⟨w, hwu⟩ := hne_oth
          have hsub : T'.neighborFinset u' = {w} := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hzu
              by_contra hzw
              have h3 : ({u', w, z} : Finset ↥({v}ᶜ : Set V)).card ≤
                  Fintype.card ↥({v}ᶜ : Set V) := Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hzu.ne]),
                Finset.card_pair (Ne.symm hzw), hcard2] at h3
              omega
            · intro hzw
              rw [hzw]
              obtain ⟨p⟩ := hT'.connected u' w
              cases p with
              | nil => exact absurd rfl hwu.symm
              | cons huz q =>
                rename_i z'
                have hzw' : z' = w := by
                  by_contra hne
                  have h3 : ({u', w, z'} : Finset ↥({v}ᶜ : Set V)).card ≤
                      Fintype.card ↥({v}ᶜ : Set V) := Finset.card_le_univ _
                  rw [Finset.card_insert_of_notMem (by simp [hwu.symm, huz.ne]),
                    Finset.card_pair (Ne.symm hne), hcard2] at h3
                  omega
                exact hzw' ▸ huz
          change (T'.neighborFinset u').card = 1
          rw [hsub, Finset.card_singleton]
        | succ m' =>
          have h2vu : 2 ≤ ((Finset.univ.erase v).erase u).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
              hcard_er]
            omega
          have hconn_vu :
              (T.induce (((Finset.univ.erase v).erase u : Finset V) : Set V)).Connected := by
            by_contra hdisc
            have hlt := matchingOn_lt_fib_of_not_connected hT.isAcyclic h2vu hdisc
            have hc : ((Finset.univ.erase v).erase u).card + 1 = m' + 1 + 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
                hcard_er]
              omega
            rw [hc] at hlt
            omega
          let e'' : T.induce (((Finset.univ.erase v).erase u : Finset V) : Set V) ≃g
              T'.induce ({u'}ᶜ : Set ↥({v}ᶜ : Set V)) :=
            { toEquiv :=
                { toFun := fun x ↦
                    ⟨⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp
                        (Finset.mem_coe.mp x.2)).2).1⟩,
                      fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1
                        (congrArg Subtype.val h)⟩
                  invFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
                    ⟨fun h ↦ x.2 (Subtype.ext h),
                      Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩⟩)⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              map_rel_iff' := Iff.rfl }
          have hconn_u' : (T'.induce ({u'}ᶜ : Set ↥({v}ᶜ : Set V))).Connected :=
            { preconnected := fun x y ↦ by
                obtain ⟨p⟩ := hconn_vu.preconnected (e''.symm x) (e''.symm y)
                exact ⟨(p.map e''.toHom).copy (by simp) (by simp)⟩
              nonempty := ⟨e'' hconn_vu.nonempty.some⟩ }
          exact degree_eq_one_of_induce_compl_connected hT' (by omega) hconn_u'
      have hdeg_phi : (SimpleGraph.pathGraph (m + 2)).degree (φ u') = 1 := by
        rw [φ.degree_eq u', hu'_deg]
      have ⟨ψ, hψ⟩ :
          ∃ ψ : T' ≃g SimpleGraph.pathGraph (m + 2), ψ u' = Fin.last (m + 1) := by
        rcases degree_eq_one_pathGraph hdeg_phi with h0 | hlast
        · exact ⟨φ.trans (pathRevIso (m + 2)), by simp [pathRevIso, h0]⟩
        · exact ⟨φ, hlast⟩
      let f : V ≃ Fin (m + 3) :=
        { toFun := fun x ↦ if hx : x = v then Fin.last (m + 2) else (ψ ⟨x, hx⟩).castSucc
          invFun := fun j ↦
            if hj : j.val = m + 2 then v else (ψ.symm ⟨j.val, by omega⟩).1
          left_inv := fun x ↦ by
            by_cases hx : x = v
            · subst x; simp
            · dsimp only
              have h1 : (if hx' : x = v then Fin.last (m + 2) else (ψ ⟨x, hx'⟩).castSucc) =
                  (ψ ⟨x, hx⟩).castSucc := by split_ifs; rfl
              rw [h1]
              split_ifs with hj
              · rw [Fin.val_castSucc] at hj
                exact absurd hj (Nat.ne_of_lt (ψ ⟨x, hx⟩).isLt)
              · simp
          right_inv := fun j ↦ by
            by_cases hj : j.val = m + 2
            · simp [hj, Fin.ext_iff]
            · simp only [hj, ↓reduceDIte, Subtype.coe_eta]
              have hne : (ψ.symm ⟨j.val, by omega⟩).1 ≠ v := (ψ.symm _).2
              simp [hne] }
      have hf_v : f v = Fin.last (m + 2) := by simp [f]
      have hf_ne : ∀ z (hz : z ≠ v), f z = (ψ ⟨z, hz⟩).castSucc := fun z hz ↦ by
        simp [f, hz]
      refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
      · intro x y
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst x y; simp
        · subst x
          have hTadj : T.Adj v y ↔ y = u := by
            rw [← T.mem_neighborFinset, hu_nbr, Finset.mem_singleton]
          rw [hf_v, hf_ne y hy, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.val_castSucc, hTadj]
          have hlim : (ψ ⟨y, hy⟩).val < m + 2 := (ψ ⟨y, hy⟩).isLt
          constructor
          · intro hord
            have hvval : (ψ ⟨y, hy⟩).val = m + 1 := by omega
            have hyeq : ψ ⟨y, hy⟩ = ψ u' := by rw [hψ]; exact Fin.ext hvval
            exact congrArg Subtype.val (ψ.injective hyeq)
          · rintro rfl
            right
            change (ψ u').val + 1 = m + 2
            rw [hψ, Fin.val_last]
        · subst y
          have hTadj : T.Adj x v ↔ x = u := by
            rw [T.adj_comm, ← T.mem_neighborFinset, hu_nbr, Finset.mem_singleton]
          rw [hf_ne x hx, hf_v, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.val_castSucc, hTadj]
          have hlim : (ψ ⟨x, hx⟩).val < m + 2 := (ψ ⟨x, hx⟩).isLt
          constructor
          · intro hord
            have hvval : (ψ ⟨x, hx⟩).val = m + 1 := by omega
            have hxeq : ψ ⟨x, hx⟩ = ψ u' := by rw [hψ]; exact Fin.ext hvval
            exact congrArg Subtype.val (ψ.injective hxeq)
          · rintro rfl
            left
            change (ψ u').val + 1 = m + 2
            rw [hψ, Fin.val_last]
        · rw [hf_ne x hx, hf_ne y hy, SimpleGraph.pathGraph_adj, Fin.val_castSucc,
            Fin.val_castSucc]
          rw [← SimpleGraph.pathGraph_adj (n := m + 2), ψ.map_rel_iff]
          rfl

private theorem le_hosoya_and_star_iff {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) := by
  classical
  rw [← matchingOn_univ_eq_hosoya]
  let small : Finset (Finset (Sym2 (Fin n))) := insert ∅ (T.edgeFinset.image singleton)
  have hsub : small ⊆ matchingFinset T Finset.univ := by
    intro M hM
    rw [mem_matchingFinset]
    rcases Finset.mem_insert.mp hM with rfl | hM'
    · exact ⟨Finset.empty_subset _, by simp, by simp⟩
    · rcases Finset.mem_image.mp hM' with ⟨e, he, rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr he, ?_, fun _ _ _ _ ↦ Finset.mem_univ _⟩
      intro f₁ hf₁ f₂ hf₂ hne
      rw [Finset.mem_singleton] at hf₁ hf₂
      exact absurd (hf₁.trans hf₂.symm) hne
  have hnot_emp : (∅ : Finset (Sym2 (Fin n))) ∉ T.edgeFinset.image singleton := by simp
  have hcard_small : small.card = n := by
    have hcardE : T.edgeFinset.card + 1 = n := by simpa [Fintype.card_fin] using hT.card_edgeFinset
    rw [Finset.card_insert_of_notMem hnot_emp,
      Finset.card_image_of_injOn (fun a _ b _ h ↦ Finset.singleton_injective h)]
    omega
  have hle : n ≤ matchingOn T Finset.univ := by
    change n ≤ (matchingFinset T Finset.univ).card
    exact (le_of_eq hcard_small.symm).trans (Finset.card_le_card hsub)
  refine ⟨hle, fun hn4 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hfin_eq : matchingFinset T Finset.univ = small := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      unfold matchingOn at heq
      omega
    have hinter : ∀ e ∈ T.edgeFinset, ∀ f ∈ T.edgeFinset,
        e ≠ f → ∃ v : Fin n, v ∈ e ∧ v ∈ f := by
      intro e he f hf hne
      by_contra hdisj
      push Not at hdisj
      have hM : ({e, f} : Finset (Sym2 (Fin n))) ∈ matchingFinset T Finset.univ := by
        rw [mem_matchingFinset]
        refine ⟨Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf), ?_,
          fun _ _ _ _ ↦ Finset.mem_univ _⟩
        intro g₁ hg₁ g₂ hg₂ hgne v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
        rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
        · exact hgne rfl
        · exact hdisj v hv1 hv2
        · exact hdisj v hv2 hv1
        · exact hgne rfl
      rw [hfin_eq] at hM
      rcases Finset.mem_insert.mp hM with h0 | h1
      · exact (Finset.insert_ne_empty _ _ h0).elim
      · rcases Finset.mem_image.mp h1 with ⟨g, _, hsing⟩
        have he_eq : e = g := by
          have := hsing ▸ Finset.mem_insert_self e {f}
          exact Finset.mem_singleton.mp this
        have hf_eq : f = g := by
          have := hsing ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
          exact Finset.mem_singleton.mp this
        exact hne (he_eq.trans hf_eq.symm)
    have hcardE : 3 ≤ T.edgeFinset.card := by
      have := hT.card_edgeFinset
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < T.edgeFinset.card)
    obtain ⟨c, hc1, hc2⟩ := hinter e₁ he₁ e₂ he₂ hne12
    have he1' := he₁
    have he2' := he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hadj1 : T.Adj x₁ y₁ := by simpa [SimpleGraph.mem_edgeFinset] using he₁
        have hadj2 : T.Adj x₂ y₂ := by simpa [SimpleGraph.mem_edgeFinset] using he₂
        obtain ⟨a, hac, hca_ne⟩ : ∃ a, T.Adj c a ∧ s(x₁, y₁) = s(c, a) := by
          simp only [Sym2.mem_iff] at hc1
          rcases hc1 with rfl | rfl
          · exact ⟨y₁, hadj1, rfl⟩
          · exact ⟨x₁, hadj1.symm, Sym2.eq_swap⟩
        obtain ⟨b, hbc, hcb_ne⟩ : ∃ b, T.Adj c b ∧ s(x₂, y₂) = s(c, b) := by
          simp only [Sym2.mem_iff] at hc2
          rcases hc2 with rfl | rfl
          · exact ⟨y₂, hadj2, rfl⟩
          · exact ⟨x₂, hadj2.symm, Sym2.eq_swap⟩
        have hab_ne : a ≠ b := fun h ↦ hne12 (hca_ne.trans (h ▸ hcb_ne.symm))
        have hc_mem_all : ∀ e ∈ T.edgeFinset, c ∈ e := by
          intro e he
          by_contra hnc
          obtain ⟨v₁, hv1e, hv1e1⟩ :=
            hinter e he s(x₁, y₁) he1' (fun h ↦ hnc (h ▸ hc1))
          obtain ⟨v₂, hv2e, hv2e2⟩ :=
            hinter e he s(x₂, y₂) he2' (fun h ↦ hnc (h ▸ hc2))
          rw [hca_ne] at hv1e1
          rw [hcb_ne] at hv2e2
          have hv1a : v₁ = a := by
            simp only [Sym2.mem_iff] at hv1e1
            rcases hv1e1 with rfl | rfl
            · exact absurd hv1e hnc
            · rfl
          have hv2b : v₂ = b := by
            simp only [Sym2.mem_iff] at hv2e2
            rcases hv2e2 with rfl | rfl
            · exact absurd hv2e hnc
            · rfl
          rw [hv1a] at hv1e
          rw [hv2b] at hv2e
          induction e using Sym2.ind with
          | _ p q =>
            have hadj_pq : T.Adj p q := by simpa [SimpleGraph.mem_edgeFinset] using he
            have hadj_ab : T.Adj a b := by
              simp only [Sym2.mem_iff] at hv1e hv2e
              rcases hv1e with rfl | rfl <;> rcases hv2e with rfl | rfl
              · exact absurd rfl hab_ne
              · exact hadj_pq
              · exact hadj_pq.symm
              · exact absurd rfl hab_ne
            let p₁ : T.Walk a b := .cons hadj_ab .nil
            let p₂ : T.Walk a b := .cons hac.symm (.cons hbc .nil)
            have hp1 : p₁.IsPath := by simp [p₁, SimpleGraph.Walk.isPath_def, hab_ne]
            have hp2 : p₂.IsPath := by
              simp [p₂, SimpleGraph.Walk.isPath_def, hab_ne, hac.ne.symm, hbc.ne]
            have hlen := congrArg SimpleGraph.Walk.length
              ((hT.existsUnique_path a b).unique hp1 hp2)
            simp [p₁, p₂] at hlen
        have hT_le_star : T.edgeFinset ⊆ (SimpleGraph.starGraph c).edgeFinset := by
          intro e he
          have hce := hc_mem_all e he
          induction e using Sym2.ind with
          | _ p q =>
            have hadj : T.Adj p q := by simpa [SimpleGraph.mem_edgeFinset] using he
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
            exact ⟨hadj.ne, by simpa [eq_comm] using hce⟩
        have hcard_star : (SimpleGraph.starGraph c).edgeFinset.card = T.edgeFinset.card := by
          have h1 := (SimpleGraph.isTree_starGraph c).card_edgeFinset
          have h2 := hT.card_edgeFinset
          omega
        have hE_eq : T.edgeFinset = (SimpleGraph.starGraph c).edgeFinset :=
          Finset.eq_of_subset_of_card_le hT_le_star (le_of_eq hcard_star)
        have hT_eq : T = SimpleGraph.starGraph c := by
          ext p q
          have := congrArg (fun E : Finset (Sym2 (Fin n)) ↦ s(p, q) ∈ E) hE_eq
          simpa [SimpleGraph.mem_edgeFinset] using this
        exact ⟨c, ⟨hT_eq ▸ SimpleGraph.Iso.refl⟩⟩
  · rintro ⟨c, ⟨e⟩⟩
    rw [matchingOn_congr e, matchingOn_univ_eq_hosoya]
    exact hosoyaMatchingIndex_starGraph n c

/-- **Hosoya's $Z$-index tree extremality theorem.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$,

$$n \le Z(T) \le F_{n+1},$$

where $Z$ is the Hosoya index, the number of matchings of $T$ with the empty one included, and
$F_{n+1}$ is the Fibonacci number with $F_0 = 0$ and $F_1 = 1$. For $n \ge 4$, equality on the
left holds if and only if $T$ is isomorphic to a star $K_{1,n-1}$, and equality on the right if
and only if $T$ is isomorphic to the path $P_n$ on $0, \dots, n - 1$. For $n \le 3$, $T$ is
isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and both bounds are equalities.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the Merrifield-Simmons
index: a survey of results and techniques*, Acta Applicandae Mathematicae 112(3) (2010) 323–346,
https://doi.org/10.1007/s10440-010-9575-5; read in the authors' preprint (Section 2.2, Theorem 2,
with the convention stated at the start of Section 2 that the extremal graphs of its theorems
are unique unless stated otherwise), which states that among trees on $n$ vertices the star
minimizes and the path maximizes $Z$, crediting I. Gutman (1977) and I. Gutman and O. E. Polansky
(1986). The source does not state the case $n \le 3$. -/
public theorem extremal_hosoyaMatchingIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧ hosoyaMatchingIndex T ≤ Nat.fib (n + 1) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = Nat.fib (n + 1) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        hosoyaMatchingIndex T = n ∧ hosoyaMatchingIndex T = Nat.fib (n + 1)) := by
  have hlow := le_hosoya_and_star_iff T hT
  have hupp : hosoyaMatchingIndex T ≤ Nat.fib (n + 1) := by
    rw [← matchingOn_univ_eq_hosoya]
    exact matchingOn_le_fib_of_isAcyclic hT.isAcyclic n Finset.univ (Finset.card_fin n)
  refine ⟨hlow.1, hupp, hlow.2, fun hn4 ↦ ⟨fun heq ↦ ?_, ?_⟩, fun hn3 ↦ ?_⟩
  · rw [← matchingOn_univ_eq_hosoya] at heq
    exact iso_pathGraph_of_matchingOn_eq_fib n T (Finset.card_fin n) hT heq
  · rintro ⟨e⟩
    rw [hosoyaMatchingIndex_congr e]
    exact hosoyaMatchingIndex_pathGraph n
  · interval_cases n
    · exfalso; exact isEmptyElim (hT.nonempty).some
    · have hiso_s : T ≃g SimpleGraph.starGraph (0 : Fin 1) :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a; fin_cases b; simp }
      have hiso_p : T ≃g SimpleGraph.pathGraph 1 :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a; fin_cases b; simp }
      refine ⟨⟨0, ⟨hiso_s⟩⟩, ⟨hiso_p⟩, ?_, ?_⟩
      · rw [hosoyaMatchingIndex_congr hiso_s, hosoyaMatchingIndex_starGraph]
      · rw [hosoyaMatchingIndex_congr hiso_p, hosoyaMatchingIndex_pathGraph]
    · have h01 : T.Adj 0 1 := by
        obtain ⟨p⟩ := hT.connected (0 : Fin 2) 1
        cases p with
        | cons h0w q =>
          rename_i w
          clear q
          fin_cases w
          · exact absurd h0w (T.loopless.irrefl 0)
          · exact h0w
      have hiso_s : T ≃g SimpleGraph.starGraph (0 : Fin 2) :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a <;> fin_cases b <;> simp [h01, h01.symm] }
      have hiso_p : T ≃g SimpleGraph.pathGraph 2 :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a <;> fin_cases b <;>
              simp [h01, h01.symm, SimpleGraph.pathGraph_adj] }
      refine ⟨⟨0, ⟨hiso_s⟩⟩, ⟨hiso_p⟩, ?_, ?_⟩
      · rw [hosoyaMatchingIndex_congr hiso_s, hosoyaMatchingIndex_starGraph]
      · rw [hosoyaMatchingIndex_congr hiso_p, hosoyaMatchingIndex_pathGraph]
    · have hcardE : T.edgeFinset.card = 2 := by
        have := hT.card_edgeFinset
        simp only [Fintype.card_fin] at this
        omega
      have hex_star : ∃ c : Fin 3, Nonempty (T ≃g SimpleGraph.starGraph c) := by
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < T.edgeFinset.card)
        have hinter : ∃ c : Fin 3, c ∈ e₁ ∧ c ∈ e₂ := by
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d =>
              have hadj1 : T.Adj a b := by
                simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he₁
              have hadj2 : T.Adj c d := by
                simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he₂
              have hab : a ≠ b := hadj1.ne
              have hcd : c ≠ d := hadj2.ne
              by_contra hnone
              push Not at hnone
              fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
        obtain ⟨c, hc1, hc2⟩ := hinter
        have hmem_star : ∀ e ∈ T.edgeFinset, c ∈ e →
            e ∈ (SimpleGraph.starGraph c).edgeFinset := by
          intro e he hce
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : T.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
            exact ⟨hadj.ne, by simpa [eq_comm] using hce⟩
        have hT_le : T.edgeFinset ⊆ (SimpleGraph.starGraph c).edgeFinset := by
          have hpair : ({e₁, e₂} : Finset (Sym2 (Fin 3))) = T.edgeFinset := by
            refine Finset.eq_of_subset_of_card_le
              (Finset.insert_subset he₁ (Finset.singleton_subset_iff.mpr he₂)) ?_
            rw [Finset.card_pair hne, hcardE]
          rw [← hpair]
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with he_eq | he_eq
          · exact hmem_star e (he_eq ▸ he₁) (he_eq ▸ hc1)
          · exact hmem_star e (he_eq ▸ he₂) (he_eq ▸ hc2)
        have hcard_star : (SimpleGraph.starGraph c).edgeFinset.card = T.edgeFinset.card := by
          have h1 := (SimpleGraph.isTree_starGraph c).card_edgeFinset
          simp only [Fintype.card_fin] at h1
          omega
        have hE_eq : T.edgeFinset = (SimpleGraph.starGraph c).edgeFinset :=
          Finset.eq_of_subset_of_card_le hT_le (le_of_eq hcard_star)
        refine ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
        intro p q
        have := congrArg (fun E : Finset (Sym2 (Fin 3)) ↦ s(p, q) ∈ E) hE_eq
        simpa [SimpleGraph.mem_edgeFinset] using this.symm
      obtain ⟨c, ⟨hiso_s⟩⟩ := hex_star
      have hstar_iso_path : ∀ c : Fin 3,
          Nonempty (SimpleGraph.starGraph c ≃g SimpleGraph.pathGraph 3) := by
        intro c
        fin_cases c
        · refine ⟨{ toEquiv :=
              { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
                invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun i ↦ by fin_cases i <;> rfl }, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
        · refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
        · refine ⟨{ toEquiv :=
              { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
                invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun i ↦ by fin_cases i <;> rfl }, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
      have hZ : hosoyaMatchingIndex T = 3 := by
        rw [hosoyaMatchingIndex_congr hiso_s, hosoyaMatchingIndex_starGraph]
      obtain ⟨hiso_sp⟩ := hstar_iso_path c
      exact ⟨⟨c, ⟨hiso_s⟩⟩, ⟨hiso_s.trans hiso_sp⟩, hZ, by rw [hZ]; rfl⟩

end WantedExt.Chemistry.ChemicalGraphTheory
