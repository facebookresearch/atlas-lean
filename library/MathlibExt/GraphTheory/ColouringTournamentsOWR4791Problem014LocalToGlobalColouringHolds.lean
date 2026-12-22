/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Local-to-global colouring of tournaments

This module defines tournaments, transitive sets and colourings, and proves the uniform
local-to-global colouring bound.

Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky, J. Fox, M. Loebl, A.
Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach Reports 8 (2011), no.
1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01.
A. Harutyunyan, T.-N. Le, S. Thomassé and H. Wu, Coloring tournaments: from local to global,
J. Combin. Theory Ser. B 138 (2019), 166-171, arXiv:1702.01607, Theorem 6.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted

/-- `G` is a tournament: no loops, and for distinct `u, v` exactly one of the edges `uv`, `vu`. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

/-- `X` is transitive in `G`: the subtournament induced on `X` has no directed cycle (no closed
directed walk `c 0 → c 1 → ⋯ → c k → c 0` inside `X`). -/
def IsTransitiveSet {V : Type*} (G : Digraph V) (X : Set V) : Prop :=
  ∀ (k : ℕ) (c : Fin (k + 1) → V), (∀ i, c i ∈ X) → ¬ ∀ i, G.Adj (c i) (c (finRotate (k + 1) i))

/-- The subtournament of `G` induced on `X` admits a `k`-colouring: `X` is the union of at most `k`
transitive subsets, the colour classes of some `col : X → Fin k` (so `∅` is `0`-colourable). -/
def IsColourableOn {V : Type*} (G : Digraph V) (X : Set V) (k : ℕ) : Prop :=
  ∃ col : X → Fin k, ∀ i : Fin k, IsTransitiveSet G {v | ∃ h : v ∈ X, col ⟨v, h⟩ = i}

/-- Statement 7 of Seymour's abstract (Oberwolfach Report 1/2011, pp. 27-28): for every `k` there is
`c` such that every tournament in which the out-neighbourhood of each vertex has chromatic number at
most `k` has chromatic number at most `c`. -/
def localToGlobalColouring : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : Digraph V), IsTournament G →
    (∀ v, IsColourableOn G {u | G.Adj v u} k) → IsColourableOn G Set.univ c

private theorem transitive_mono {V : Type*} {G : Digraph V} {X Y : Set V}
    (h : IsTransitiveSet G Y) (hXY : X ⊆ Y) : IsTransitiveSet G X := by
  intro n c hc
  exact h n c fun i => hXY (hc i)

private theorem colourable_mono_set {V : Type*} {G : Digraph V} {X Y : Set V}
    {k : ℕ} (h : IsColourableOn G Y k) (hXY : X ⊆ Y) : IsColourableOn G X k := by
  obtain ⟨col, hc⟩ := h
  refine ⟨fun v => col ⟨v, hXY v.property⟩, fun i => transitive_mono (hc i) ?_⟩
  rintro v ⟨hv, he⟩
  exact ⟨hXY hv, he⟩

private theorem colourable_relabel {V : Type*} {G : Digraph V} {X : Set V}
    {k l : ℕ} (h : IsColourableOn G X k) (f : Fin k → Fin l)
    (hf : Function.Injective f) : IsColourableOn G X l := by
  classical
  obtain ⟨col, hc⟩ := h
  refine ⟨fun v => f (col v), ?_⟩
  intro j n c hm he
  obtain ⟨h₀, e₀⟩ := hm 0
  apply hc (col ⟨c 0, h₀⟩) n c _ he
  intro i
  obtain ⟨hi, ei⟩ := hm i
  exact ⟨hi, hf (ei.trans e₀.symm)⟩

private theorem colourable_mono {V : Type*} {G : Digraph V} {X : Set V}
    {k l : ℕ} (h : IsColourableOn G X k) (hkl : k ≤ l) : IsColourableOn G X l := by
  exact colourable_relabel h (Fin.castLE hkl) (Fin.castLE_injective hkl)

private theorem transitive_singleton {V : Type*} {G : Digraph V}
    (ht : IsTournament G) (v : V) : IsTransitiveSet G {v} := by
  intro n c hc he
  have h₀ : c 0 = v := hc 0
  have h₁ : c (finRotate (n + 1) 0) = v := hc _
  exact ht.1 v (by simpa only [h₀, h₁] using he 0)

private theorem colourable_empty {V : Type*} (G : Digraph V) (k : ℕ) :
    IsColourableOn G ∅ k := by
  refine ⟨fun v => False.elim v.property, ?_⟩
  intro i n c hc
  obtain ⟨h, _⟩ := hc 0
  exact False.elim h

private theorem colourable_singleton {V : Type*} {G : Digraph V}
    (ht : IsTournament G) (v : V) : IsColourableOn G {v} 1 := by
  refine ⟨fun _ => 0, fun _ => transitive_mono (transitive_singleton ht v) ?_⟩
  rintro u ⟨hu, _⟩
  exact hu

private theorem triangle_not_transitive {V : Type*} {G : Digraph V} {X : Set V}
    {u v w : V} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    ¬ IsTransitiveSet G X := by
  intro ht
  let c : Fin 3 → V := ![u, v, w]
  apply ht 2 c
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    · simpa [c, finRotate_apply] using huv
    · simpa [c, finRotate_apply] using hvw
    · simpa [c, finRotate_apply] using hwu

private theorem colourable_union {V : Type*} {G : Digraph V} {X Y : Set V}
    {k l : ℕ} (hX : IsColourableOn G X k) (hY : IsColourableOn G Y l) :
    IsColourableOn G (X ∪ Y) (k + l) := by
  classical
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  let col : ↥(X ∪ Y) → Fin (k + l) := fun v =>
    if h : v.val ∈ X then (a ⟨v, h⟩).castAdd l
    else (b ⟨v, v.property.resolve_left h⟩).natAdd k
  refine ⟨col, ?_⟩
  intro j
  by_cases hj : j.val < k
  · apply transitive_mono (ha ⟨j.val, hj⟩)
    rintro v ⟨hv, he⟩
    by_cases hx : v ∈ X
    · refine ⟨hx, Fin.ext ?_⟩
      have hh := congrArg Fin.val he
      simpa [col, hx] using hh
    · have hh := congrArg Fin.val he
      simp [col, hx] at hh
      omega
  · apply transitive_mono (hb ⟨j.val - k, by omega⟩)
    rintro v ⟨hv, he⟩
    by_cases hx : v ∈ X
    · have hh := congrArg Fin.val he
      simp [col, hx] at hh
      have := (a ⟨v, hx⟩).isLt
      omega
    · refine ⟨hv.resolve_left hx, Fin.ext ?_⟩
      have hh := congrArg Fin.val he
      simp [col, hx] at hh
      dsimp only
      omega

private theorem colourable_zero_iff {V : Type*} (G : Digraph V) (X : Set V) :
    IsColourableOn G X 0 ↔ X = ∅ := by
  constructor
  · rintro ⟨col, _⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (col ⟨v, hv⟩).elim0
  · rintro rfl
    exact colourable_empty G 0

private theorem colourable_all_colours {V : Type*} {G : Digraph V} {X : Set V}
    {k : ℕ} (hX : ¬ IsColourableOn G X k) (col : X → Fin (k + 1))
    (hc : ∀ i, IsTransitiveSet G {v | ∃ h : v ∈ X, col ⟨v, h⟩ = i}) :
    Function.Surjective col := by
  classical
  intro i
  by_contra hi
  have hne : ∀ v, col v ≠ i := by simpa using hi
  apply hX
  let e := finSuccAboveEquiv i
  refine ⟨fun v => e.symm ⟨col v, hne v⟩, ?_⟩
  intro j
  apply transitive_mono (hc (e j).val)
  rintro v ⟨hv, he⟩
  refine ⟨hv, ?_⟩
  have hh := congrArg (fun x => (e x).val) he
  simpa only [Equiv.apply_symm_apply] using hh

private def Dominates {V : Type*} (G : Digraph V) (D X : Finset V) : Prop :=
  ∀ v ∈ X, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

private def LargeDom {V : Type*} (G : Digraph V) (X : Finset V) (K : ℕ) : Prop :=
  ∀ D : Finset V, D ⊆ X → Dominates G D X → K ≤ D.card

private noncomputable def closedOut {V : Type*} (G : Digraph V) (X D : Finset V) :
    Finset V := by
  classical
  exact X.filter fun v => v ∈ D ∨ ∃ u ∈ D, G.Adj u v

private noncomputable def out {V : Type*} (G : Digraph V) (X D : Finset V) :
    Finset V := by
  classical
  exact X.filter fun v => ∃ u ∈ D, G.Adj u v

private theorem minimal_dominating {V : Type*} (G : Digraph V) (X : Finset V) :
    ∃ D : Finset V, D ⊆ X ∧ Dominates G D X ∧
      ∀ R : Finset V, R ⊆ X → Dominates G R X → D.card ≤ R.card := by
  classical
  have hex : ∃ n : ℕ, ∃ D : Finset V, D ⊆ X ∧ Dominates G D X ∧ D.card = n :=
    ⟨X.card, X, Finset.Subset.refl _, fun v hv => Or.inl hv, rfl⟩
  obtain ⟨D, hDX, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hDX, hD, fun R hRX hR => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨R, hRX, hR, rfl⟩

open scoped Classical in
private theorem residual_large {V : Type*} {G : Digraph V} {X W : Finset V}
    {K : ℕ} (hW : W ⊆ X) (hX : LargeDom G X (W.card + K)) :
    LargeDom G (X \ closedOut G X W) K := by
  classical
  intro R hR hdom
  have hRX : R ⊆ X := hR.trans Finset.sdiff_subset
  have hcov : Dominates G (W ∪ R) X := by
    intro v hv
    by_cases hc : v ∈ closedOut G X W
    · obtain hw | ⟨u, hu, huv⟩ := (Finset.mem_filter.mp hc).2
      · exact Or.inl (Finset.mem_union_left _ hw)
      · exact Or.inr ⟨u, Finset.mem_union_left _ hu, huv⟩
    · obtain hr | ⟨u, hu, huv⟩ := hdom v (Finset.mem_sdiff.mpr ⟨hv, hc⟩)
      · exact Or.inl (Finset.mem_union_right _ hr)
      · exact Or.inr ⟨u, Finset.mem_union_right _ hu, huv⟩
  have hh := hX (W ∪ R) (Finset.union_subset hW hRX) hcov
  have hb := Finset.card_union_le W R
  omega

private theorem outside_closed_points_back {V : Type*} {G : Digraph V}
    (ht : IsTournament G) {X A : Finset V} {v a : V} (hvX : v ∈ X)
    (hv : v ∉ closedOut G X A) (ha : a ∈ A) : G.Adj v a := by
  classical
  have hn : ¬ (v ∈ A ∨ ∃ u ∈ A, G.Adj u v) := by
    intro h
    exact hv (Finset.mem_filter.mpr ⟨hvX, h⟩)
  have hne : v ≠ a := fun he => hn (Or.inl (he.symm ▸ ha))
  exact (ht.2 v a hne).mpr fun hav => hn (Or.inr ⟨a, ha, hav⟩)

private theorem colourable_closed {V : Type*} {G : Digraph V} (ht : IsTournament G)
    {k : ℕ} (hloc : ∀ v, IsColourableOn G {u | G.Adj v u} k) (X D : Finset V) :
    IsColourableOn G (closedOut G X D : Set V) (D.card * (k + 1)) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simpa [closedOut] using colourable_empty G 0
  | @insert v D hv ih =>
    have hc : IsColourableOn G ({v} ∪ {u | G.Adj v u}) (k + 1) := by
      simpa only [Nat.add_comm 1 k] using colourable_union (colourable_singleton ht v) (hloc v)
    have hh := colourable_union hc ih
    have he : (k + 1) + D.card * (k + 1) = (insert v D).card * (k + 1) := by
      rw [Finset.card_insert_of_notMem hv, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [he] at hh
    apply colourable_mono_set hh
    intro u hu
    obtain ⟨huX, huD | ⟨a, ha, hau⟩⟩ := Finset.mem_filter.mp hu
    · obtain rfl | huD := Finset.mem_insert.mp huD
      · exact Or.inl (Or.inl (Set.mem_singleton _))
      · exact Or.inr (Finset.mem_filter.mpr ⟨huX, Or.inl huD⟩)
    · obtain rfl | ha := Finset.mem_insert.mp ha
      · exact Or.inl (Or.inr hau)
      · exact Or.inr (Finset.mem_filter.mpr ⟨huX, Or.inr ⟨a, ha, hau⟩⟩)

private theorem colourable_dominating {V : Type*} {G : Digraph V} (ht : IsTournament G)
    {k : ℕ} (hloc : ∀ v, IsColourableOn G {u | G.Adj v u} k) {X D : Finset V}
    (hD : Dominates G D X) : IsColourableOn G (X : Set V) (D.card * (k + 1)) := by
  classical
  apply colourable_mono_set (colourable_closed ht hloc X D)
  intro v hv
  exact Finset.mem_filter.mpr ⟨hv, hD v hv⟩

open scoped Classical in
private theorem replacement_large {V : Type*} {G : Digraph V} {X D S A : Finset V}
    {K L : ℕ} (hDX : D ⊆ X) (hD : Dominates G D X)
    (hmin : ∀ R : Finset V, R ⊆ X → Dominates G R X → D.card ≤ R.card)
    (hSD : S ⊆ D) (hAX : A ⊆ X) (hA : A.Nonempty) (hcardA : A.card ≤ L)
    (hcardS : S.card = K + L + 1) (hAS : ∀ a ∈ A, ∀ s ∈ S, G.Adj a s) :
    LargeDom G (out G X S \ closedOut G X A) K := by
  classical
  intro R hR hdom
  have hRX : R ⊆ X := hR.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  let E := (D \ S) ∪ R ∪ A
  have hEX : E ⊆ X := Finset.union_subset
    (Finset.union_subset (Finset.sdiff_subset.trans hDX) hRX) hAX
  have hE : Dominates G E X := by
    intro v hv
    by_cases he : v ∈ E
    · exact Or.inl he
    have hnA : v ∉ A := fun h => he (Finset.mem_union_right _ h)
    have hnR : v ∉ R := fun h => he (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnd : v ∉ D \ S := fun h =>
      he (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    obtain hd | ⟨d, hd, hdv⟩ := hD v hv
    · have hs : v ∈ S := by
        by_contra hs
        exact hnd (Finset.mem_sdiff.mpr ⟨hd, hs⟩)
      obtain ⟨a, ha⟩ := hA
      exact Or.inr ⟨a, Finset.mem_union_right _ ha, hAS a ha v hs⟩
    · by_cases hs : d ∈ S
      · have ho : v ∈ out G X S := Finset.mem_filter.mpr ⟨hv, d, hs, hdv⟩
        by_cases hc : v ∈ closedOut G X A
        · obtain hm | ⟨a, ha, hav⟩ := (Finset.mem_filter.mp hc).2
          · exact False.elim (hnA hm)
          · exact Or.inr ⟨a, Finset.mem_union_right _ ha, hav⟩
        · obtain hr | ⟨r, hr, hrv⟩ := hdom v (Finset.mem_sdiff.mpr ⟨ho, hc⟩)
          · exact False.elim (hnR hr)
          · exact Or.inr ⟨r, Finset.mem_union_left _ (Finset.mem_union_right _ hr), hrv⟩
      · exact Or.inr ⟨d, Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd, hs⟩)), hdv⟩
  have hm := hmin E hEX hE
  have hb₁ := Finset.card_union_le (D \ S) R
  have hb₂ := Finset.card_union_le ((D \ S) ∪ R) A
  have hdiff := Finset.card_sdiff_of_subset hSD
  have hSDcard := Finset.card_le_card hSD
  dsimp only [E] at hm
  omega

private theorem noncolourable_nonempty {V : Type*} {G : Digraph V} {X : Finset V}
    {k : ℕ} (h : ¬ IsColourableOn G (X : Set V) k) : X.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  subst X
  exact h (by simpa using colourable_empty G k)

private theorem restricted_surjective {V : Type*} {G : Digraph V} {A B : Finset V}
    {k : ℕ} (hA : ¬ IsColourableOn G (A : Set V) k) (hAB : A ⊆ B)
    (col : ↥(B : Set V) → Fin (k + 1))
    (hc : ∀ i, IsTransitiveSet G {v | ∃ h : v ∈ (B : Set V), col ⟨v, h⟩ = i})
    (i : Fin (k + 1)) : ∃ a, ∃ ha : a ∈ A, col ⟨a, hAB ha⟩ = i := by
  let f : ↥(A : Set V) → Fin (k + 1) := fun a => col ⟨a, hAB a.property⟩
  have hf : ∀ j, IsTransitiveSet G {v | ∃ h : v ∈ (A : Set V), f ⟨v, h⟩ = j} := by
    intro j
    apply transitive_mono (hc j)
    rintro v ⟨hv, he⟩
    exact ⟨hAB hv, he⟩
  obtain ⟨a, ha⟩ := colourable_all_colours hA f hf i
  exact ⟨a, a.property, ha⟩

private theorem large_dom_obstruction (k : ℕ) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ ∀ {V : Type*} (G : Digraph V), IsTournament G →
      ∀ X : Finset V, LargeDom G X K →
        ∃ A : Finset V, A ⊆ X ∧ A.card ≤ L ∧ ¬ IsColourableOn G (A : Set V) k := by
  classical
  induction k with
  | zero =>
    refine ⟨1, 1, by omega, by omega, ?_⟩
    intro V G ht X hX
    have hxcard := hX X (Finset.Subset.refl _) (fun v hv => Or.inl hv)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
    intro h
    have hh := (colourable_zero_iff G (({v} : Finset V) : Set V)).mp h
    have hv' : v ∈ (({v} : Finset V) : Set V) := by simp
    simp only [hh, Set.mem_empty_iff_false] at hv'
  | succ k ih =>
    obtain ⟨K, L, hK, hL, ih⟩ := ih
    let m := K + L + 1
    let w := (k + 1) * m
    refine ⟨w + K, L + w + 2 ^ w * L, by omega, by omega, ?_⟩
    intro V G ht X hX
    obtain ⟨D, hDX, hD, hmin⟩ := minimal_dominating G X
    have hDcard := hX D hDX hD
    obtain ⟨W, hWD, hWcard⟩ := Finset.exists_subset_card_eq (by omega : w ≤ D.card)
    have hWX := hWD.trans hDX
    have hres : LargeDom G (X \ closedOut G X W) K := by
      apply residual_large hWX
      simpa only [hWcard] using hX
    obtain ⟨A, hAres, hAcard, hAbad⟩ := ih G ht _ hres
    have hAX : A ⊆ X := hAres.trans Finset.sdiff_subset
    have hAne := noncolourable_nonempty hAbad
    have hAW : ∀ a ∈ A, ∀ s ∈ W, G.Adj a s := by
      intro a ha s hs
      obtain ⟨haX, haout⟩ := Finset.mem_sdiff.mp (hAres ha)
      exact outside_closed_points_back ht haX haout hs
    let F := W.powerset.filter fun S => S.card = m
    have hsets : ∀ S ∈ F, ∃ B : Finset V,
        B ⊆ out G X S \ closedOut G X A ∧ B.card ≤ L ∧
          ¬ IsColourableOn G (B : Set V) k := by
      intro S hS
      obtain ⟨hSW, hScard⟩ := Finset.mem_filter.mp hS
      have hSW := Finset.mem_powerset.mp hSW
      apply ih G ht
      apply replacement_large hDX hD hmin (hSW.trans hWD) hAX hAne hAcard hScard
      intro a ha s hs
      exact hAW a ha s (hSW hs)
    let B : Finset V → Finset V := fun S => if h : S ∈ F then (hsets S h).choose else ∅
    have hB : ∀ S ∈ F, B S ⊆ out G X S \ closedOut G X A ∧
        (B S).card ≤ L ∧ ¬ IsColourableOn G (B S : Set V) k := by
      intro S hS
      simpa only [B, dite_eq_left hS] using (hsets S hS).choose_spec
    let Z := A ∪ W ∪ F.biUnion B
    have hAZ : A ⊆ Z := fun a ha =>
      Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    have hWZ : W ⊆ Z := fun a ha =>
      Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    have hBZ : ∀ S ∈ F, B S ⊆ Z := fun S hS a ha =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, ha⟩)
    have hZX : Z ⊆ X := by
      apply Finset.union_subset (Finset.union_subset hAX hWX)
      intro a ha
      obtain ⟨S, hS, ha⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_filter.mp (Finset.mem_sdiff.mp ((hB S hS).1 ha)).1 |>.1
    have hFcard : F.card ≤ 2 ^ w := by
      calc
        F.card ≤ W.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ w := by rw [Finset.card_powerset, hWcard]
    have hUcard : (F.biUnion B).card ≤ 2 ^ w * L := by
      calc
        (F.biUnion B).card ≤ ∑ S ∈ F, (B S).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ F, L := Finset.sum_le_sum fun S hS => (hB S hS).2.1
        _ = F.card * L := by simp
        _ ≤ 2 ^ w * L := Nat.mul_le_mul_right L hFcard
    have hZcard : Z.card ≤ L + w + 2 ^ w * L := by
      have h₁ := Finset.card_union_le A W
      have h₂ := Finset.card_union_le (A ∪ W) (F.biUnion B)
      dsimp only [Z]
      omega
    refine ⟨Z, hZX, hZcard, ?_⟩
    rintro ⟨col, hc⟩
    let f : V → Fin (k + 1) := fun v => if h : v ∈ Z then col ⟨v, h⟩ else 0
    obtain ⟨i, _, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := W) (t := Finset.univ) (f := f) (n := m) (by simp)
      Finset.univ_nonempty (by simp [hWcard, w])
    obtain ⟨S, hSfib, hScard⟩ := Finset.exists_subset_card_eq hi
    have hSW : S ⊆ W := hSfib.trans (Finset.filter_subset _ _)
    have hSF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSW, hScard⟩
    obtain ⟨a, ha, hai⟩ := restricted_surjective hAbad hAZ col hc i
    obtain ⟨b, hb, hbi⟩ := restricted_surjective (hB S hSF).2.2 (hBZ S hSF) col hc i
    obtain ⟨hbo, hbc⟩ := Finset.mem_sdiff.mp ((hB S hSF).1 hb)
    obtain ⟨hbX, s, hs, hsb⟩ := Finset.mem_filter.mp hbo
    have hsi : col ⟨s, hWZ (hSW hs)⟩ = i := by
      have hh := (Finset.mem_filter.mp (hSfib hs)).2
      simpa only [f, dite_eq_left (hWZ (hSW hs))] using hh
    have hba := outside_closed_points_back ht hbX hbc ha
    exact triangle_not_transitive (X := {v | ∃ h : v ∈ (Z : Set V), col ⟨v, h⟩ = i})
      ⟨hAZ ha, hai⟩ ⟨hWZ (hSW hs), hsi⟩
      ⟨hBZ S hSF hb, hbi⟩ (hAW a ha s (hSW hs)) hsb hba (hc i)

/--
Resolved true: Harutyunyan, Le, Thomassé and Wu (Theorem 6) prove that there is a function `f` such
that every tournament whose out-neighbourhoods all have chromatic number at most `t` has chromatic
number at most `f(t)`. Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky,
J. Fox, M. Loebl, A. Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach
Reports 8 (2011), no. 1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01;
resolution: A. Harutyunyan, T.-N. Le, S. Thomassé and H. Wu, Coloring tournaments: from local to
global, J. Combin. Theory Ser. B 138 (2019), 166-171, DOI 10.1016/j.jctb.2019.01.005,
arXiv:1702.01607, Theorem 6: there is a function f such that every t-local tournament T (every
out-neighbourhood has chromatic number at most t) has chromatic number at most f(t); the abstract
states that this answers a question of Berger et al., https://arxiv.org/abs/1702.01607.
-/
public theorem localToGlobalColouring_holds : localToGlobalColouring := by
  classical
  intro k
  obtain ⟨K, L, _, _, hob⟩ := large_dom_obstruction k
  refine ⟨max K L * (k + 1), ?_⟩
  intro V _ G ht hloc
  let := Fintype.ofFinite V
  let X : Finset V := Finset.univ
  obtain ⟨D, hDX, hD, hmin⟩ := minimal_dominating G X
  by_cases hK : K ≤ D.card
  · have hlarge : LargeDom G X K := fun R hRX hR => hK.trans (hmin R hRX hR)
    obtain ⟨A, _, hAcard, hAbad⟩ := hob G ht X hlarge
    have hdom : Dominates G A X := by
      intro v _
      by_cases hv : v ∈ A
      · exact Or.inl hv
      · by_cases he : ∃ a ∈ A, G.Adj a v
        · exact Or.inr he
        · exfalso
          apply hAbad
          apply colourable_mono_set (hloc v)
          intro a ha
          have hne : v ≠ a := fun h => hv (h.symm ▸ ha)
          exact (ht.2 v a hne).mpr fun hav => he ⟨a, ha, hav⟩
    have hc : IsColourableOn G Set.univ (A.card * (k + 1)) := by
      simpa only [X, Finset.coe_univ] using colourable_dominating ht hloc hdom
    exact colourable_mono hc (Nat.mul_le_mul_right (k + 1)
      (hAcard.trans (Nat.le_max_right K L)))
  · have hc : IsColourableOn G Set.univ (D.card * (k + 1)) := by
      simpa only [X, Finset.coe_univ] using colourable_dominating ht hloc hD
    exact colourable_mono hc (Nat.mul_le_mul_right (k + 1)
      ((Nat.le_of_lt (Nat.lt_of_not_ge hK)).trans (Nat.le_max_left K L)))

end MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted
