/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.Graph.Fans
import MathlibExt.Combinatorics.SimpleGraph.MaderConnectedSubgraph

/-!
# Covering by monochromatic paths of one colour (Erdős Problem 518)

Erdős Problem 518 (Erdős and Gyárfás): in every 2-colouring of the edges of `K_n`, are there `√n`
monochromatic paths, all of the same colour, covering all vertices?
`sameColourPathCoverSqrt_holds` shows that there are for all large `n`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.MonochromaticPathCoverErdosProblem518Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #518, https://www.erdosproblems.com/518 (status
PROVED). UnsolvedMath record UM-30006914 (`EP-518`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Stated for all large `n`, which is what is proved (for `n > 20^40`). A colouring is a graph `G` (red
edges) and its complement (blue). Paths need not be disjoint, single vertices are paths, and "`√n`
paths" means at most `√n`.
-/

/-- The vertices of `H` are covered by at most `m` paths of `H` (paths of length `0` allowed; the
paths need not be disjoint). -/
def HasPathCover {V : Type*} (H : SimpleGraph V) (m : ℝ) : Prop :=
  ∃ (k : ℕ) (u v : Fin k → V) (p : ∀ i, H.Walk (u i) (v i)),
    (k : ℝ) ≤ m ∧ (∀ i, (p i).IsPath) ∧ ∀ x : V, ∃ i, x ∈ (p i).support

/-- Erdős Problem 518 (Erdős-Gyárfás), for large `n`: for all large `n`, in every red/blue colouring
of the edges of `K_n` (red edges `G`, blue edges `Gᶜ`) the vertices are covered by at most `√n`
paths of one colour. -/
def sameColourPathCoverSqrt : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
    HasPathCover G (Real.sqrt n) ∨ HasPathCover Gᶜ (Real.sqrt n)

open Finset
open MathlibExt.Combinatorics.Graph.Fans (exists_fan_of_isVertexConnected)
open MathlibExt.Combinatorics.MatchingCutGirthWanted (avgDegree)

section

variable {V : Type*} {H R S : SimpleGraph V} {κ : ℕ}

/-! ### Covers by few paths, each given by its list of vertices -/

/-- At most `m` paths of `H` cover `X`; each path is given by its list of vertices. -/
private def Cov (H : SimpleGraph V) (X : Finset V) (m : ℕ) : Prop :=
  ∃ L : List (List V), L.length ≤ m ∧ (∀ l ∈ L, l.Nodup ∧ l.IsChain H.Adj) ∧
    ∀ x ∈ X, ∃ l ∈ L, x ∈ l

private theorem Cov.mono {X Y : Finset V} {m k : ℕ} (h : Cov H X m) (hY : Y ⊆ X) (hm : m ≤ k) :
    Cov H Y k :=
  let ⟨L, h1, h2, h3⟩ := h
  ⟨L, h1.trans hm, h2, fun x hx ↦ h3 x (hY hx)⟩

private theorem Cov.path {X : Finset V} {l : List V} (h1 : l.Nodup) (h2 : l.IsChain H.Adj)
    (hX : ∀ x ∈ X, x ∈ l) : Cov H X 1 :=
  ⟨[l], by simp, by simp [h1, h2], by simpa using hX⟩

private theorem Cov.empty (m : ℕ) : Cov H ∅ m :=
  ⟨[], by simp, by simp, by simp⟩

variable [DecidableEq V]

private theorem Cov.union {X Y : Finset V} {m k : ℕ} (h : Cov H X m) (h' : Cov H Y k) :
    Cov H (X ∪ Y) (m + k) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', h1', h2', h3'⟩ := h'
  exact ⟨L ++ L', by grind, by grind, by grind⟩

-- If one path covers any `g` vertices of `X`, then `q` paths cover `X` when `#X ≤ q * g`.
omit [DecidableEq V] in
private theorem Cov.groups {g : ℕ} (q : ℕ) {X : Finset V} (h : ∀ T ⊆ X, #T ≤ g → Cov H T 1)
    (hX : #X ≤ q * g) : Cov H X q := by
  classical
  induction q generalizing X with
  | zero => exact (show X = ∅ by simpa using hX) ▸ Cov.empty 0
  | succ q ih =>
    by_cases hg : #X ≤ g
    · exact (h X subset_rfl hg).mono subset_rfl (by omega)
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show g ≤ #X by omega)
    have h1 := (h T hT hTc.le).union (ih (fun T' hT' ↦ h T' (hT'.trans sdiff_subset)) (by
      rw [card_sdiff_of_subset hT, hTc]
      have : (q + 1) * g = q * g + g := by ring
      omega))
    rwa [union_sdiff_of_subset hT, add_comm] at h1

omit [DecidableEq V] in
private theorem Cov.singles (X : Finset V) : Cov H X #X := by
  refine Cov.groups (g := 1) _ (fun T _ hT ↦ ?_) (by simp)
  rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Cov.empty 1
  · exact Cov.path (l := [a]) (by simp) (by simp)
      fun x hx ↦ by simpa using card_le_one.mp hT x hx a ha

/-! ### Paths alternating between two sets -/

-- One path runs through all of `A` and through `#A + 1` vertices of a large set `C`.
private theorem alternating_path [DecidableRel H.Adj] {A C : Finset V} (hAC : Disjoint A C)
    (hdeg : ∀ a ∈ A, #{c ∈ C | ¬ H.Adj a c} ≤ κ) (hC : 2 * κ + #A + 1 ≤ #C) :
    ∃ T ⊆ C, #T = #A + 1 ∧ Cov H (A ∪ T) 1 := by
  -- `D` holds the vertices excluded as first vertex, so that the path can be prolonged
  have key : ∀ l : List V, l.Nodup → (∀ a ∈ l, a ∈ A) → ∀ D : Finset V, #D ≤ κ →
      ∃ c p, ∃ T ⊆ C, (c :: p).Nodup ∧ (c :: p).IsChain H.Adj ∧ c ∉ D ∧ c ∈ C ∧
        #T = l.length + 1 ∧ ∀ v, v ∈ c :: p ↔ v ∈ l ∨ v ∈ T := by
    intro l
    induction l with
    | nil =>
      intro _ _ D hD
      obtain ⟨c, hc, hcD⟩ := exists_mem_notMem_of_card_lt_card (show #D < #C by omega)
      exact ⟨c, [], {c}, by simpa using hc, by simp, by simp, hcD, hc, by simp, by simp⟩
    | cons a l ih =>
      intro hnd hl D hD
      have ha : a ∈ A := hl a (by simp)
      have haC : a ∉ C := disjoint_left.mp hAC ha
      obtain ⟨c, p, T, hTC, h1, h2, h3, h4, h5, h6⟩ := ih hnd.of_cons
        (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) _ (hdeg a ha)
      have hac : H.Adj a c := by simpa [h4] using h3
      have hlen : (a :: l).length ≤ #A := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact card_le_card fun s hs ↦ hl s (by simpa using hs)
      obtain ⟨d, hdC, hd⟩ : ∃ d ∈ C, d ∉ D ∪ {c ∈ C | ¬ H.Adj a c} ∪ T := by
        apply exists_mem_notMem_of_card_lt_card
        have h7 := card_union_le (D ∪ {c ∈ C | ¬ H.Adj a c}) T
        have h8 := card_union_le D {c ∈ C | ¬ H.Adj a c}
        have h9 := hdeg a ha
        rw [List.length_cons] at hlen
        omega
      simp only [mem_union, mem_filter, hdC, true_and, not_or, not_not] at hd
      refine ⟨d, a :: c :: p, insert d T, insert_subset hdC hTC, ?_, ?_, hd.1.1, hdC, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, h1⟩⟩
        · rw [List.mem_cons, h6]
          rintro (rfl | h | h)
          · exact haC hdC
          · exact disjoint_left.mp hAC (hl d (List.mem_cons_of_mem _ h)) hdC
          · exact hd.2 h
        · rw [h6]
          exact fun h ↦ h.elim (List.nodup_cons.mp hnd).1 fun h ↦ haC (hTC h)
      · exact List.isChain_cons_cons.mpr ⟨hd.1.2.symm, List.isChain_cons_cons.mpr ⟨hac, h2⟩⟩
      · rw [card_insert_of_notMem hd.2, h5, List.length_cons]
      · intro v
        rw [List.mem_cons, List.mem_cons, h6, List.mem_cons, mem_insert]
        tauto
  obtain ⟨c, p, T, hTC, h1, h2, -, -, h3, h4⟩ := key A.toList A.nodup_toList (by simp) ∅ (by simp)
  refine ⟨T, hTC, by simpa using h3, Cov.path h1 h2 fun x hx ↦ (h4 x).mpr ?_⟩
  simpa using hx

-- Repeated use of `alternating_path` covers all but few vertices of `C`, each path taking up
-- `#A + 1` new ones.
private theorem alternating_paths [DecidableRel H.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hdeg : ∀ a ∈ A, #{r ∈ B | ¬ H.Adj a r} ≤ κ) (C : Finset V) (hCB : C ⊆ B) :
    ∃ i, ∃ C' ⊆ C, #C = #C' + i * (#A + 1) ∧ #C' ≤ 2 * κ + #A ∧ Cov H (C \ C') i ∧
      (0 < i → Cov H (A ∪ C \ C') i) := by
  induction hn : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hC : #C ≤ 2 * κ + #A
    · exact ⟨0, C, subset_rfl, by simp [hn], hC, by simpa using Cov.empty 0, by simp⟩
    obtain ⟨T, hTC, hTc, hT⟩ := alternating_path (H := H) (hAB.mono_right hCB)
      (fun a ha ↦ (card_le_card (filter_subset_filter _ hCB)).trans (hdeg a ha)) (by omega)
    have hcard := card_sdiff_add_card_eq_card hTC
    obtain ⟨i, C', hC', hi1, hi2, hi3, -⟩ := ih #(C \ T) (by omega) (C \ T)
      (sdiff_subset.trans hCB) rfl
    have hcov : Cov H (A ∪ C \ C') (i + 1) := by
      refine (hT.union hi3).mono (fun x hx ↦ ?_) (by omega)
      by_cases hxT : x ∈ T
      · simp [hxT]
      · simp only [mem_union, mem_sdiff] at hx ⊢
        tauto
    refine ⟨i + 1, C', hC'.trans sdiff_subset, ?_, hi2, hcov.mono subset_union_right le_rfl,
      fun _ ↦ hcov⟩
    have : (i + 1) * (#A + 1) = i * (#A + 1) + (#A + 1) := by ring
    omega

/-! ### Highly connected sets -/

/-- `H` is `κ`-connected on `B`: a nonempty part of `B` whose neighbours in `B` lie in the part
itself and in fewer than `κ` further vertices leaves no other vertex of `B`. The subgraph induced
on `B` is then `κ`-connected (`ConnectedOn.isVertexConnected`). -/
private def ConnectedOn (H : SimpleGraph V) (κ : ℕ) (B : Finset V) : Prop :=
  κ < #B ∧ ∀ X ⊆ B, ∀ N : Finset V, X.Nonempty → (∀ x ∈ X, ∀ u ∈ B, H.Adj x u → u ∈ X ∪ N) →
    #N < κ → B ⊆ X ∪ N

private theorem ConnectedOn.mono {B : Finset V} {k : ℕ} (h : ConnectedOn H κ B) (hk : k ≤ κ) :
    ConnectedOn H k B :=
  ⟨hk.trans_lt h.1, fun X hX N hX' hN hNk ↦ h.2 X hX N hX' hN (hNk.trans_le hk)⟩

private theorem ConnectedOn.insert_vertex [DecidableRel H.Adj] {B : Finset V}
    (h : ConnectedOn H κ B) {v : V} (hd : κ ≤ #{u ∈ B | H.Adj v u}) :
    ConnectedOn H κ (insert v B) := by
  refine ⟨h.1.trans_le (card_le_card (subset_insert _ _)), fun X hX N ⟨x, hx⟩ hN hNκ ↦ ?_⟩
  -- a neighbour of `v` in `B` outside `N`
  obtain ⟨w, hw, hwN⟩ := exists_mem_notMem_of_card_lt_card (hNκ.trans_le hd)
  rw [mem_filter] at hw
  have hne : (X ∩ B).Nonempty := by
    rcases mem_insert.mp (hX hx) with rfl | hxB
    · have := hN x hx w (mem_insert_of_mem hw.1) hw.2
      exact ⟨w, mem_inter.mpr ⟨(mem_union.mp this).resolve_right hwN, hw.1⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩
  have hB : B ⊆ X ∪ N := by
    refine (h.2 (X ∩ B) inter_subset_right N hne (fun y hy u hu hyu ↦ ?_) hNκ).trans
      (union_subset_union_left inter_subset_left)
    have := hN y (mem_inter.mp hy).1 u (mem_insert_of_mem hu) hyu
    simp only [mem_union, mem_inter] at this ⊢
    tauto
  have hwX := (mem_union.mp (hB hw.1)).resolve_right hwN
  exact insert_subset (hN w hwX v (mem_insert_self _ _) hw.2.symm) hB

-- Enlarge `B` until every outside vertex has fewer than `κ` neighbours in it.
private theorem ConnectedOn.exists_closed [Finite V] [DecidableRel H.Adj] {B : Finset V}
    (h : ConnectedOn H κ B) :
    ∃ B', B ⊆ B' ∧ ConnectedOn H κ B' ∧ ∀ v ∉ B', #{u ∈ B' | H.Adj v u} < κ := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨B', hB', hmax⟩ := exists_max_image
    (univ.filter fun B' : Finset V ↦ B ⊆ B' ∧ ConnectedOn H κ B') card ⟨B, by simp [h]⟩
  simp only [mem_filter, mem_univ, true_and] at hB' hmax
  refine ⟨B', hB'.1, hB'.2, fun v hv ↦ ?_⟩
  by_contra! hd
  have := hmax (insert v B') ⟨hB'.1.trans (subset_insert _ _), hB'.2.insert_vertex hd⟩
  rw [card_insert_of_notMem hv] at this
  omega

private theorem ConnectedOn.isVertexConnected {B : Finset V} (h : ConnectedOn H κ B) :
    (H.induce (B : Set V)).IsVertexConnected κ := by
  classical
  have hcB : Fintype.card (B : Set V) = #B := by simp
  refine ⟨hcB ▸ h.1, fun D hD ↦ ?_⟩
  have hDc : 0 < #Dᶜ := by
    have := card_add_card_compl D
    have := h.1
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hDc
  let a' : ((D : Set (B : Set V))ᶜ : Set (B : Set V)) := ⟨a, by simpa using ha⟩
  let G' := (H.induce (B : Set V)).induce (D : Set (B : Set V))ᶜ
  refine G'.connected_iff_exists_forall_reachable.mpr ⟨a', fun b ↦ ?_⟩
  let X : Finset V := {x ∈ B | ∃ (hx : x ∈ B) (hxD : ⟨x, hx⟩ ∉ D), G'.Reachable a' ⟨⟨x, hx⟩, hxD⟩}
  have hb : (b.1 : V) ∈ X ∪ D.image Subtype.val := by
    refine h.2 X (filter_subset _ _) (D.image Subtype.val) ⟨a, ?_⟩ (fun x hx u hu hxu ↦ ?_)
      (card_image_le.trans_lt hD) b.1.2
    · exact mem_filter.mpr ⟨a.2, a.2, a'.2, .rfl⟩
    · obtain ⟨-, hxB, hxD, hr⟩ := mem_filter.mp hx
      by_cases huD : (⟨u, hu⟩ : (B : Set V)) ∈ D
      · exact mem_union_right _ (mem_image.mpr ⟨_, huD, rfl⟩)
      · have hadj : G'.Adj ⟨⟨x, hxB⟩, hxD⟩ ⟨⟨u, hu⟩, huD⟩ := hxu
        exact mem_union_left _ (mem_filter.mpr ⟨hu, hu, huD, hr.trans hadj.reachable⟩)
  rcases mem_union.mp hb with hb | hb
  · obtain ⟨-, _, _, hr⟩ := mem_filter.mp hb
    exact hr
  · obtain ⟨u, hu, he⟩ := mem_image.mp hb
    exact absurd (Subtype.ext he ▸ hu) b.2

-- Mader's theorem gives a highly connected set.
private theorem exists_connectedOn_of_avgDegree [Fintype V] [DecidableRel H.Adj] (hκ : 0 < κ)
    (hd : 4 * (κ : ℚ) ≤ avgDegree H) :
    ∃ B, ConnectedOn H κ B := by
  classical
  obtain ⟨K, ⟨hK, hKc⟩, -⟩ := H.exists_vertexConnected_subgraph_of_avgDegree_ge hκ hd
  refine ⟨K.verts.toFinset, by rw [Set.toFinset_card]; omega, fun X hX N ⟨x, hx⟩ hN hNκ y hy ↦ ?_⟩
  by_contra hyN
  rw [mem_union, not_or] at hyN
  have hxK : x ∈ K.verts := by simpa using hX hx
  let D : Finset K.verts := {v | (v : V) ∈ N ∧ (v : V) ∉ X}
  have hD : #D < κ + 1 := by
    have : #D ≤ #N := card_le_card_of_injOn Subtype.val (fun v hv ↦ by simp_all [D])
      Subtype.val_injective.injOn
    omega
  obtain ⟨p⟩ := (hKc D hD).preconnected ⟨⟨x, hxK⟩, by simp [D, hx]⟩
    ⟨⟨y, by simpa using hy⟩, by simp [D, hyN]⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | (v.1 : V) ∈ X} hx hyN.1
  have hadj : K.Adj d.fst.1 d.snd.1 := d.adj
  have h1 := hN _ hd1 _ (by simp) hadj.adj_sub
  have h2 : (d.snd.1 : V) ∉ X := hd2
  have h3 : d.snd.1 ∉ D := d.snd.2
  simp only [D, mem_filter, mem_univ, true_and, not_and, not_not] at h3
  simp only [mem_union, h2, false_or] at h1
  exact h2 (h3 h1)

omit [DecidableEq V] in
private theorem card_filter_not_adj_le [DecidableRel R.Adj] [DecidableRel S.Adj]
    (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) {a : V} {X : Finset V} (ha : a ∉ X) :
    #{x ∈ X | ¬ S.Adj a x} ≤ #{x ∈ X | R.Adj a x} := by
  refine card_le_card fun x hx ↦ ?_
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, (hRS a x fun h ↦ ha (h ▸ hx.1)).resolve_right hx.2⟩

-- If colour `R` has few edges between `P` and `U`, colour `S` is highly connected on most of
-- their union.
private theorem connectedOn_of_bipartite [DecidableRel R.Adj]
    (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) (hκ : 0 < κ) {P U : Finset V}
    (hPU : Disjoint P U) (hP : #P = 4 * κ) (hU : 5 * κ ≤ #U)
    (hdeg : ∀ p ∈ P, #{u ∈ U | R.Adj p u} < κ) :
    ∃ B, #P + #U ≤ #B + 2 * κ ∧ ConnectedOn S κ B := by
  classical
  let U₁ : Finset V := {u ∈ U | κ ≤ #{p ∈ P | S.Adj u p}}
  let U₂ : Finset V := {u ∈ U | ¬ κ ≤ #{p ∈ P | S.Adj u p}}
  have hU12 : #U₁ + #U₂ = #U := card_filter_add_card_filter_not _
  -- each vertex of `U₂` has more than `2 * κ` neighbours of colour `R` in `P`
  have hU2 : #U₂ ≤ 2 * κ := by
    have h1 : #U₂ * (2 * κ) ≤ #P * κ := by
      refine card_mul_le_card_mul (fun u p ↦ R.Adj u p) (fun u hu ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨huU, hu⟩ := mem_filter.mp hu
        have h1 := card_filter_add_card_filter_not (s := P) (fun p ↦ S.Adj u p)
        have h2 := card_filter_not_adj_le hRS fun h ↦ disjoint_left.mp hPU h huU
        change 2 * κ ≤ #{p ∈ P | R.Adj u p}
        omega
      · refine (card_le_card fun u hu ↦ ?_).trans (hdeg p hp).le
        simp only [bipartiteBelow, U₂, mem_filter] at hu ⊢
        exact ⟨hu.1.1, hu.2.symm⟩
    refine Nat.le_of_mul_le_mul_right (h1.trans_eq ?_) (show 0 < 2 * κ by omega)
    rw [hP]; ring
  have hPU₁ : Disjoint P U₁ := hPU.mono_right (filter_subset _ _)
  have hB : #(P ∪ U₁) = #P + #U₁ := card_union_of_disjoint hPU₁
  refine ⟨P ∪ U₁, by omega, by omega, fun X hX N ⟨x, hx⟩ hN hNκ ↦ ?_⟩
  -- every vertex of `U₁` has a neighbour in `P` outside `N`
  have hU₁N : ∀ u ∈ U₁, ∃ q ∈ P, q ∉ N ∧ S.Adj u q := fun u hu ↦ by
    obtain ⟨q, hq, hqN⟩ := exists_mem_notMem_of_card_lt_card
      (hNκ.trans_le (mem_filter.mp hu).2)
    exact ⟨q, (mem_filter.mp hq).1, hqN, (mem_filter.mp hq).2⟩
  obtain ⟨p, hp, hpX⟩ : ∃ p ∈ P, p ∈ X := by
    rcases mem_union.mp (hX hx) with h | h
    · exact ⟨x, h, hx⟩
    · obtain ⟨q, hq, hqN, hxq⟩ := hU₁N x h
      exact ⟨q, hq, (mem_union.mp (hN x hx q (mem_union_left _ hq) hxq)).resolve_right hqN⟩
  have hPX : P ⊆ X ∪ N := by
    intro q hq
    -- a common neighbour of `p` and `q`
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ U₁, u ∉ {u ∈ U | R.Adj p u} ∪ {u ∈ U | R.Adj q u} ∪ N := by
      apply exists_mem_notMem_of_card_lt_card
      have h1 := hdeg p hp
      have h2 := hdeg q hq
      have h3 := card_union_le ({u ∈ U | R.Adj p u} ∪ {u ∈ U | R.Adj q u}) N
      have h4 := card_union_le {u ∈ U | R.Adj p u} {u ∈ U | R.Adj q u}
      omega
    have huU := (mem_filter.mp hu).1
    have hne : ∀ r ∈ P, r ≠ u := fun r hr h ↦ disjoint_left.mp hPU hr (h ▸ huU)
    simp only [mem_union, mem_filter, huU, true_and, not_or] at hu'
    have h1 := (hRS p u (hne p hp)).resolve_left hu'.1.1
    have h2 := (hRS q u (hne q hq)).resolve_left hu'.1.2
    have h3 := (mem_union.mp (hN p hpX u (mem_union_right _ hu) h1)).resolve_right hu'.2
    exact hN u h3 q (mem_union_left _ hq) h2.symm
  refine union_subset hPX fun u hu ↦ ?_
  obtain ⟨q, hq, hqN, huq⟩ := hU₁N u hu
  exact hN q ((mem_union.mp (hPX hq)).resolve_right hqN) u (mem_union_right _ hu) huq.symm

-- One of two colours of a complete graph is highly connected on almost all of it.
private theorem exists_connectedOn [Fintype V]
    (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) (hκ : 0 < κ)
    (hn : 40 * κ < Fintype.card V) :
    ∃ B : Finset V, #Bᶜ ≤ 4 * κ ∧ (ConnectedOn R κ B ∨ ConnectedOn S κ B) := by
  classical
  -- one colour has large average degree
  obtain ⟨B₀, hB₀⟩ : ∃ B, ConnectedOn R (5 * κ) B ∨ ConnectedOn S (5 * κ) B := by
    by_contra! hcon
    have hnq : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hE : (Fintype.card V).choose 2 ≤ #R.edgeFinset + #S.edgeFinset := by
      rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
      induction e with | _ x y
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        mem_union] at he ⊢
      exact hRS x y he
    have hdeg : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (∀ B, ¬ ConnectedOn H (5 * κ) B) →
        #H.edgeFinset < 10 * κ * Fintype.card V := by
      intro H _ hH
      by_contra! hlt
      obtain ⟨B, hB⟩ := exists_connectedOn_of_avgDegree (H := H) (κ := 5 * κ) (by omega) (by
        rw [avgDegree, le_div_iff₀ hnq]
        have : ((10 * κ * Fintype.card V : ℕ) : ℚ) ≤ #H.edgeFinset := by exact_mod_cast hlt
        push_cast at this ⊢
        linarith)
      exact hH B hB
    have h1 := hdeg R fun B ↦ (hcon B).1
    have h2 := hdeg S fun B ↦ (hcon B).2
    rw [Nat.choose_two_right] at hE
    have h3 : 40 * κ * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : 10 * κ * Fintype.card V * 4 = 40 * κ * Fintype.card V := by ring
    omega
  -- a largest highly connected set
  obtain ⟨B, hB, hmax⟩ := exists_max_image
    (univ.filter fun B : Finset V ↦ ConnectedOn R κ B ∨ ConnectedOn S κ B) card
    ⟨B₀, by simpa using hB₀.imp (·.mono (by omega)) (·.mono (by omega))⟩
  simp only [mem_filter, mem_univ, true_and] at hB hmax
  have hBc : 5 * κ < #B :=
    (hB₀.elim (·.1) (·.1)).trans_le (hmax _ (hB₀.imp (·.mono (by omega)) (·.mono (by omega))))
  have key : ∀ R S : SimpleGraph V, (∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) →
      ConnectedOn R κ B → (∀ B', ConnectedOn R κ B' ∨ ConnectedOn S κ B' → #B' ≤ #B) →
      #Bᶜ ≤ 4 * κ := by
    intro R S hRS hB hmax
    by_contra! hlt
    obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq hlt.le
    have hPB : Disjoint P B := disjoint_left.mpr fun x hx ↦ mem_compl.mp (hP hx)
    obtain ⟨B', hB', hl⟩ := connectedOn_of_bipartite hRS hκ hPB hPc hBc.le fun p hp ↦ by
      by_contra! hd
      have := hmax _ (Or.inl (hB.insert_vertex hd))
      rw [card_insert_of_notMem (disjoint_left.mp hPB hp)] at this
      omega
    have := hmax B' (Or.inr hl)
    omega
  exact ⟨B, hB.elim (key R S hRS · hmax)
    (key S R (fun x y h ↦ (hRS x y h).symm) · fun B' h ↦ hmax B' h.symm), hB⟩

/-! ### Long paths inside a highly connected set -/

omit [DecidableEq V] in
private theorem exists_first {p : V → Prop} {l : List V} (h : ∃ t ∈ l, p t) :
    ∃ l₁ t l₂, l = l₁ ++ t :: l₂ ∧ p t ∧ ∀ v ∈ l₁, ¬ p v := by
  classical
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun v ↦ decide (p v)).mpr (by simpa using h))
  obtain ⟨h1, l₁, l₂, h2, h3⟩ := List.find?_eq_some_iff_append.mp ht
  exact ⟨l₁, t, l₂, h2, by simpa using h1, by simpa using h3⟩

-- Paths from `x` to different vertices `t i` of `P`, sharing only `x` with each other and only
-- `t i` with `P`. The list `f i` holds the inner vertices.
private theorem ConnectedOn.exists_fan {B P : Finset V} (h : ConnectedOn H κ B) (hP : P ⊆ B) {x : V}
    (hx : x ∈ B) (hxP : x ∉ P) {s : ℕ} (hs : s ≤ κ) (hsP : s ≤ #P) :
    ∃ (t : Fin s → V) (f : Fin s → List V), t.Injective ∧ (∀ i, t i ∈ P) ∧
      (∀ i, (x :: (f i ++ [t i])).IsChain H.Adj ∧ (x :: f i).Nodup ∧ ∀ v ∈ f i, v ∈ B ∧ v ∉ P) ∧
      ∀ i j, i ≠ j → ∀ v ∈ f i, v ∉ f j := by
  classical
  let P' : Finset (B : Set V) := {w | (w : V) ∈ P}
  have hP' : #P' = #P := by
    rw [← card_image_of_injective P' Subtype.val_injective]
    congr 1
    ext u
    simp only [P', mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨w, hw, he⟩ ↦ he ▸ hw, fun hu ↦ ⟨⟨u, hP hu⟩, hu, rfl⟩⟩
  obtain ⟨F⟩ := exists_fan_of_isVertexConnected (h.mono hs).isVertexConnected ⟨x, hx⟩ P'
    (by simpa [P'] using hxP) (hP'.symm ▸ hsP)
  let σ (i : Fin s) : List V := (F.path i).val.support.map Subtype.val
  have hσ (i) : σ i = x :: (σ i).tail := by
    simp only [σ, ← List.map_tail]
    conv_lhs => rw [← (F.path i).val.cons_tail_support, List.map_cons]
  -- cut each path at its first vertex in `P`
  have hcut : ∀ i, ∃ l₁ t l₂, σ i = x :: (l₁ ++ t :: l₂) ∧ t ∈ P ∧ ∀ v ∈ l₁, v ∉ P := by
    intro i
    have hend : (F.endpoint i : V) ∈ σ i :=
      List.mem_map.mpr ⟨_, (F.path i).val.end_mem_support, rfl⟩
    have hendP : (F.endpoint i : V) ∈ P := by simpa [P'] using F.endpoint_mem i
    rw [hσ i] at hend
    obtain ⟨l₁, t, l₂, h1, h2, h3⟩ := exists_first (p := (· ∈ P)) ⟨_, (List.mem_cons.mp
      hend).resolve_left fun he ↦ hxP (he ▸ hendP), hendP⟩
    exact ⟨l₁, t, l₂, by rw [hσ i, h1], h2, h3⟩
  choose f t r hd htP hfP using hcut
  have hnd (i) : (x :: (f i ++ t i :: r i)).Nodup :=
    hd i ▸ (F.path i).property.support_nodup.map Subtype.val_injective
  have hch (i) : (x :: (f i ++ t i :: r i)).IsChain H.Adj :=
    hd i ▸ List.isChain_map_of_isChain Subtype.val (fun _ _ h ↦ h)
      (F.path i).val.isChain_adj_support
  have hdis : ∀ i j, i ≠ j → ∀ v ∈ f i ++ t i :: r i, v ∉ f j ++ t j :: r j := by
    intro i j hij v hv hv'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (show v ∈ σ i from hd i ▸ List.mem_cons_of_mem _ hv)
    obtain ⟨w', hw', he⟩ := List.mem_map.mp
      (show (w : V) ∈ σ j from hd j ▸ List.mem_cons_of_mem _ hv')
    rw [F.disjoint i j hij w hw (Subtype.ext he ▸ hw')] at hv
    exact (List.nodup_cons.mp (hnd i)).1 hv
  refine ⟨t, f, fun i j hij ↦ ?_, htP, fun i ↦ ⟨?_, ?_, fun v hv ↦ ⟨?_, hfP i v hv⟩⟩,
    fun i j hij v hv hv' ↦ hdis i j hij v (by simp [hv]) (by simp [hv'])⟩
  · by_contra hne
    exact hdis i j hne (t i) (by simp) (by simp [hij])
  · have := hch i
    rw [show x :: (f i ++ t i :: r i) = (x :: (f i ++ [t i])) ++ r i by simp] at this
    exact this.left_of_append
  · exact (hnd i).sublist (by simp)
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp (show v ∈ σ i by rw [hd i]; simp [hv])
    exact w.2

/-- A path of `H` inside `B` with first vertex `b`, given by its list of vertices. -/
private def PathFrom (H : SimpleGraph V) (B : Finset V) (b : V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain H.Adj ∧ (∀ v ∈ P, v ∈ B) ∧ P.head? = some b

omit [DecidableEq V] in
private theorem nodup_splice {A f N : List V} {t x : V} (hA : A.Nodup) (htA : t ∉ A)
    (hf : (x :: f).Nodup) (hN : N.Nodup) (hxA : x ∉ A) (hxt : x ≠ t) (hxN : x ∉ N)
    (hfA : ∀ v ∈ f, v ∉ A ∧ v ≠ t ∧ v ∉ N) (hNA : ∀ v ∈ N, v ∉ A ∧ v ≠ t) :
    (A ++ t :: (f.reverse ++ x :: N)).Nodup := by
  rw [List.nodup_cons] at hf
  simp only [List.nodup_append, List.nodup_cons, List.nodup_reverse, List.mem_append,
    List.mem_reverse, List.mem_cons, not_or]
  refine ⟨hA, ⟨⟨fun h ↦ (hfA t h).2.1 rfl, hxt.symm, fun h ↦ (hNA t h).2 rfl⟩, hf.2, ⟨hxN, hN⟩,
    ?_⟩, ?_⟩
  · rintro a ha b (rfl | hb) rfl
    exacts [hf.1 ha, (hfA a ha).2.2 hb]
  · rintro a ha b (rfl | hb | rfl | hb) rfl
    exacts [htA ha, (hfA a hb).1 ha, hxA ha, (hNA a hb).1 ha]

omit [DecidableEq V] in
private theorem chain_splice {A L f N : List V} {t x : V} (hA : (A ++ t :: L).IsChain H.Adj)
    (hf : (x :: (f ++ [t])).IsChain H.Adj) (hN : (x :: N).IsChain H.Adj) :
    (A ++ t :: (f.reverse ++ x :: N)).IsChain H.Adj := by
  rw [List.isChain_split] at hA ⊢
  refine ⟨hA.1, ?_⟩
  rw [← List.cons_append, List.isChain_split]
  refine ⟨?_, hN⟩
  rw [show t :: f.reverse ++ [x] = (x :: (f ++ [t])).reverse by simp, List.isChain_reverse]
  exact hf.imp fun _ _ h ↦ h.symm

-- Some path from `b` covers `X`, or some path from `b` contains `κ` pairwise nonadjacent vertices
-- of `X`. Take a path that meets `X` in as many vertices as possible. If it misses `x ∈ X`, let
-- `t i` be the ends of a fan from `x` to it: the first vertices of `X` after the `t i` will do.
private theorem ConnectedOn.path_or_indep {B X : Finset V} (h : ConnectedOn H κ B) (hX : X ⊆ B)
    {b : V} (hb : b ∈ B) : ∃ P, PathFrom H B b P ∧ ((∀ x ∈ X, x ∈ P) ∨
      ∃ Q ⊆ X, #Q = κ ∧ (∀ q ∈ Q, q ∈ P) ∧ ∀ q ∈ Q, ∀ q' ∈ Q, ¬ H.Adj q q') := by
  classical
  obtain ⟨P, hP, hmin⟩ := (measure fun P : List V ↦ #X - #{x ∈ X | x ∈ P}).wf.has_min
    {P | PathFrom H B b P} ⟨[b], by simp, by simp, by simpa using hb, by simp⟩
  obtain ⟨hnd, hch, hPB, hhd⟩ := id hP
  refine ⟨P, hP, or_iff_not_imp_left.mpr fun hcov ↦ ?_⟩
  push Not at hcov
  obtain ⟨x, hxX, hxP⟩ := hcov
  -- no path from `b` contains `x` and all vertices of `X` on `P`
  have hmax : ∀ P', PathFrom H B b P' → x ∈ P' → ¬ ∀ v ∈ X, v ∈ P → v ∈ P' := by
    intro P' hP' hxP' hsub
    refine hmin P' hP' ?_
    have h1 : #{x ∈ X | x ∈ P} < #{x ∈ X | x ∈ P'} := by
      refine card_lt_card ⟨fun v hv ↦ ?_, fun hc ↦
        hxP (mem_filter.mp (hc (mem_filter.mpr ⟨hxX, hxP'⟩))).2⟩
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, hsub v hv.1 hv.2⟩
    have h2 : #{x ∈ X | x ∈ P'} ≤ #X := card_filter_le _ _
    change #X - #{x ∈ X | x ∈ P'} < #X - #{x ∈ X | x ∈ P}
    omega
  obtain ⟨t, f, htinj, htP, hF, hFd⟩ := h.exists_fan (P := P.toFinset)
    (fun v hv ↦ hPB v (by simpa using hv)) (hX hxX) (by simpa using hxP)
    (min_le_left κ #P.toFinset) (min_le_right _ _)
  simp only [List.mem_toFinset] at htP hF
  -- a path that turns to `x` at `t i` and goes on along `N` loses a vertex of `X`
  have reroute : ∀ i A L N, P = A ++ t i :: L → N.Nodup → (x :: N).IsChain H.Adj →
      (∀ v ∈ N, v ∈ B ∧ v ∉ A ∧ v ≠ t i ∧ v ≠ x ∧ v ∉ f i) → ¬ ∀ v ∈ X, v ∈ L → v ∈ N := by
    intro i A L N hL hN hNch hNB hall
    obtain ⟨hF1, hF2, hF3⟩ := hF i
    have hnd' := hL ▸ hnd
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd'
    have hPm : ∀ v, v ∈ P ↔ v ∈ A ∨ v = t i ∨ v ∈ L := fun v ↦ by simp [hL]
    refine hmax (A ++ t i :: ((f i).reverse ++ x :: N)) ⟨?_, chain_splice (hL ▸ hch) hF1 hNch,
      ?_, ?_⟩ (by simp) ?_
    · refine nodup_splice hnd'.1 (fun h ↦ hnd'.2.2 _ h _ (Or.inl rfl) rfl) hF2 hN
        (fun h ↦ hxP ((hPm x).mpr (Or.inl h))) (fun h ↦ hxP ((hPm x).mpr (Or.inr (Or.inl h))))
        (fun h ↦ (hNB x h).2.2.2.1 rfl) (fun v hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩)
        (fun v hv ↦ ⟨(hNB v hv).2.1, (hNB v hv).2.2.1⟩)
      · exact (hF3 v hv).2 ((hPm v).mpr (Or.inl h))
      · exact (hF3 v hv).2 ((hPm v).mpr (Or.inr (Or.inl h)))
      · exact (hNB v h).2.2.2.2 hv
    · intro v hv
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv
      rcases hv with hv | rfl | hv | rfl | hv
      exacts [hPB v ((hPm v).mpr (Or.inl hv)), hPB _ (htP i), (hF3 v hv).1, hX hxX, (hNB v hv).1]
    · rw [hL] at hhd
      cases A <;> simpa using hhd
    · intro v hvX hvP
      simp only [List.mem_append, List.mem_cons]
      rcases (hPm v).mp hvP with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inr (hall v hvX h))))]
  -- the same for a path that comes back at `t j`
  have splice : ∀ i j, i ≠ j → ∀ A L M, P = A ++ t i :: L → (t j :: M).Nodup →
      (t j :: M).IsChain H.Adj → (∀ v ∈ t j :: M, v ∈ L) → ¬ ∀ v ∈ X, v ∈ L → v ∈ t j :: M := by
    intro i j hij A L M hL hM hMch hML hall
    obtain ⟨hF1, hF2, hF3⟩ := hF j
    have hnd' := hL ▸ hnd
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd' hF2
    have hPm : ∀ v, v ∈ P ↔ v ∈ A ∨ v = t i ∨ v ∈ L := fun v ↦ by simp [hL]
    refine reroute i A L (f j ++ t j :: M) hL (List.nodup_append.mpr ⟨hF2.2, hM, ?_⟩) ?_ ?_
      fun v hv hvL ↦ List.mem_append.mpr (Or.inr (hall v hv hvL))
    · rintro a ha b hb rfl
      exact (hF3 a ha).2 ((hPm a).mpr (Or.inr (Or.inr (hML a hb))))
    · rw [← List.cons_append, List.isChain_split]
      exact ⟨by simpa using hF1, hMch⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨h1, h2⟩ := hF3 v hv
        exact ⟨h1, fun h ↦ h2 ((hPm v).mpr (Or.inl h)), fun h ↦ h2 (h ▸ htP i),
          fun h ↦ hF2.1 (h ▸ hv), hFd j i hij.symm v hv⟩
      · have hvL := hML v hv
        have hvP := (hPm v).mpr (Or.inr (Or.inr hvL))
        exact ⟨hPB v hvP, fun h ↦ hnd'.2.2 v h v (Or.inr hvL) rfl, fun h ↦ hnd'.2.1.1 (h ▸ hvL),
          fun h ↦ hxP (h ▸ hvP), fun h ↦ ((hF i).2.2 v h).2 hvP⟩
  -- each `t i` is followed on `P` by a vertex `y i` of `X`
  have hnext : ∀ i, ∃ A C y D, P = A ++ t i :: (C ++ y :: D) ∧ (∀ c ∈ C, c ∉ X) ∧ y ∈ X := by
    intro i
    obtain ⟨A, L, hL⟩ := List.append_of_mem (htP i)
    by_cases hLX : ∃ y ∈ L, y ∈ X
    · obtain ⟨C, y, D, rfl, h2, h3⟩ := exists_first (p := (· ∈ X)) hLX
      exact ⟨A, C, y, D, hL, h3, h2⟩
    · push Not at hLX
      exact absurd (fun v hv hvL ↦ absurd hv (hLX v hvL))
        (reroute i A L [] hL (by simp) (by simp) (by simp))
  choose A C y D hPeq hCX hyX using hnext
  have huniq : ∀ i A' L, P = A' ++ t i :: L → L = C i ++ y i :: D i := by
    intro i A' L hL
    have h1 := hL ▸ hnd
    simp only [List.nodup_append, List.nodup_cons] at h1
    exact ((List.append_cons_inj_of_notMem (fun h ↦ h1.2.2 _ h _ (by simp) rfl) h1.2.1.1).mp
      (hL.symm.trans (hPeq i))).2.2
  -- these vertices are different and pairwise nonadjacent
  have later : ∀ i j, i ≠ j → t j ∈ C i ++ y i :: D i → y i ≠ y j ∧ ¬ H.Adj (y i) (y j) := by
    intro i j hij hmem
    have hsuf : C i ++ y i :: D i <:+ P := ⟨A i ++ [t i], by simp [← hPeq i]⟩
    have hjC : t j ∉ C i := by
      intro hC
      obtain ⟨C₁, C₂, hC12⟩ := List.append_of_mem hC
      have hsuf' : t j :: (C₂ ++ y i :: D i) <:+ C i ++ y i :: D i := ⟨C₁, by simp [hC12]⟩
      refine splice i j hij (A i) _ (C₂ ++ y i :: D i) (hPeq i)
        (hnd.sublist (hsuf'.trans hsuf).sublist) (hch.suffix (hsuf'.trans hsuf))
        (fun v hv ↦ hsuf'.subset hv) fun v hvX hv ↦ ?_
      rcases List.mem_append.mp hv with hv | hv
      · exact absurd hvX (hCX i v hv)
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hv))
    obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem ((List.mem_append.mp hmem).resolve_left hjC)
    obtain rfl := huniq j (A i ++ t i :: (C i ++ S₁)) S₂ (by rw [hPeq i, hS]; simp)
    have hsuf' : S₁ ++ t j :: (C j ++ y j :: D j) <:+ P :=
      List.IsSuffix.trans ⟨C i, by rw [hS]⟩ hsuf
    have hnd' := hnd.sublist hsuf'.sublist
    have hch' := hch.suffix hsuf'
    have hhead : (S₁ ++ [t j]).head? = some (y i) := by
      have := congrArg List.head? hS
      cases S₁ <;> simpa using this.symm
    simp only [List.nodup_append, List.nodup_cons] at hnd'
    refine ⟨fun he ↦ ?_, fun hadj ↦ ?_⟩
    · rcases List.mem_append.mp (List.mem_of_mem_head? hhead) with h | h
      · exact hnd'.2.2 _ h (y j) (by simp) he
      · exact hnd'.2.1.1 (List.mem_append.mpr (Or.inr (List.mem_cons.mpr
          (Or.inl ((List.mem_singleton.mp h).symm.trans he)))))
    · -- run back from `t j` to `y i` and step to `y j`
      refine splice i j hij (A i) _ (S₁.reverse ++ y j :: D j) (hPeq i) ?_ ?_ ?_ ?_
      · simp only [List.nodup_cons, List.nodup_append, List.nodup_reverse, List.mem_append,
          List.mem_reverse, not_or]
        exact ⟨⟨fun h ↦ hnd'.2.2 _ h _ List.mem_cons_self rfl,
          fun h ↦ hnd'.2.1.1 (List.mem_append.mpr (Or.inr h))⟩, hnd'.1, hnd'.2.1.2.2.1,
          fun a ha b hb ↦ hnd'.2.2 a ha b (List.mem_cons_of_mem _ (List.mem_append.mpr
            (Or.inr hb)))⟩
      · rw [show t j :: (S₁.reverse ++ y j :: D j) = (S₁ ++ [t j]).reverse ++ y j :: D j by simp,
          List.isChain_append, List.isChain_reverse, List.getLast?_reverse, hhead]
        refine ⟨(List.isChain_split.mp hch').1.imp fun _ _ h ↦ h.symm,
          hch'.suffix ⟨S₁ ++ t j :: C j, by simp⟩, ?_⟩
        simpa using hadj
      · intro v hv
        rw [hS]
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢
        tauto
      · intro v hvX hv
        rw [hS] at hv
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢
        have h1 := hCX i v
        have h2 := hCX j v
        tauto
  have hpair : ∀ i j, i ≠ j → y i ≠ y j ∧ ¬ H.Adj (y i) (y j) := by
    intro i j hij
    have hmem : t j ∈ A i ++ t i :: (C i ++ y i :: D i) := hPeq i ▸ htP j
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem h
      have := later j i hij.symm (by
        rw [← huniq j A₁ (A₂ ++ t i :: (C i ++ y i :: D i)) (by
          conv_lhs => rw [hPeq i, hA]
          simp)]
        simp)
      exact ⟨this.1.symm, fun h ↦ this.2 h.symm⟩
    · exact later i j hij ((List.mem_cons.mp h).resolve_left fun h ↦ hij (htinj h.symm))
  have hyinj : y.Injective := fun i j he ↦ by_contra fun hne ↦ (hpair i j hne).1 he
  -- the last vertex of `P` is no `t i`, so the fan is not cut short by the length of `P`
  have hκ : min κ #P.toFinset = κ := by
    refine min_eq_left (le_of_not_gt fun hlt ↦ ?_)
    have himg : univ.image t = P.toFinset := by
      refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        simpa using htP i
      · rw [card_image_of_injective _ htinj, card_univ, Fintype.card_fin, min_eq_right hlt.le]
    obtain ⟨l, hl⟩ : ∃ l, P.getLast? = some l :=
      ⟨_, List.getLast?_eq_some_getLast (by rintro rfl; simp at hhd)⟩
    have hlP : l ∈ P.toFinset := by simpa using List.mem_of_getLast? hl
    obtain ⟨i, -, rfl⟩ := mem_image.mp (himg ▸ hlP)
    rw [hPeq i] at hl hnd
    simp only [List.nodup_append, List.nodup_cons] at hnd
    refine hnd.2.1.1 (List.mem_of_getLast? (hl ▸ ?_))
    simp [List.getLast?_append, List.getLast?_cons]
  refine ⟨univ.image y, fun u hu ↦ ?_, ?_, fun u hu ↦ ?_, fun u hu u' hu' hadj ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact hyX i
  · rw [card_image_of_injective _ hyinj, card_univ, Fintype.card_fin, hκ]
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    rw [hPeq i]; simp
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := mem_image.mp hu'
    by_cases hij : i = j
    · exact H.irrefl (hij ▸ hadj)
    · exact (hpair i j hij).2 hadj

private theorem ConnectedOn.exists_pathFrom {B X : Finset V} (h : ConnectedOn H κ B) (hX : X ⊆ B)
    (hXκ : #X ≤ κ) {b : V} (hb : b ∈ B) : ∃ P, PathFrom H B b P ∧ ∀ x ∈ X, x ∈ P := by
  obtain ⟨P, hP, h1 | ⟨Q, hQX, hQκ, hQP, -⟩⟩ := h.path_or_indep hX hb
  · exact ⟨P, hP, h1⟩
  · exact ⟨P, hP, eq_of_subset_of_card_le hQX (hXκ.trans hQκ.ge) ▸ hQP⟩

private theorem ConnectedOn.cov {B X : Finset V} (h : ConnectedOn H κ B) (hX : X ⊆ B) (q : ℕ)
    (hq : #X ≤ q * κ) : Cov H X q := by
  refine Cov.groups q (fun T hT hTκ ↦ ?_) hq
  obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by have := h.1; omega)
  obtain ⟨P, hP, hTP⟩ := h.exists_pathFrom (hT.trans hX) hTκ hb
  exact Cov.path hP.1 hP.2.1 hTP

-- Outside vertices with a neighbour in `B` are covered two at a time.
private theorem ConnectedOn.cov_pendant {A B : Finset V} (h : ConnectedOn H κ B) (hκ : 1 ≤ κ)
    (hAB : Disjoint A B) (hnb : ∀ a ∈ A, ∃ b ∈ B, H.Adj a b) (q : ℕ) (hq : #A ≤ q * 2) :
    Cov H A q := by
  refine Cov.groups q (fun T hT hT2 ↦ ?_) hq
  by_cases hT1 : #T ≤ 1
  · exact (Cov.singles T).mono subset_rfl hT1
  obtain ⟨a, a', haa, rfl⟩ := card_eq_two.mp (show #T = 2 by omega)
  have ha : a ∈ A := hT (by simp)
  have ha' : a' ∈ A := hT (by simp)
  obtain ⟨b, hb, hab⟩ := hnb a ha
  obtain ⟨b', hb', hab'⟩ := hnb a' ha'
  obtain ⟨P, ⟨hP1, hP2, hP3, hP4⟩, hPb⟩ := h.exists_pathFrom (X := {b'}) (by simpa using hb')
    (by simpa using hκ) hb
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem (hPb b' (by simp))
  have hnot : ∀ c ∈ A, c ∉ P₁ ++ [b'] := fun c hc h ↦ disjoint_left.mp hAB hc (hP3 c (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))
  have hhd : (P₁ ++ [b']).head? = some b := by cases P₁ <;> simpa using hP4
  refine Cov.path (l := a :: ((P₁ ++ [b']) ++ [a'])) ?_ ?_ (by simp)
  · rw [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_singleton]
    refine ⟨fun h ↦ h.elim (hnot a ha) haa, hP1.sublist (by simp), by simp, ?_⟩
    rintro x hx y hy rfl
    exact hnot a' ha' (List.mem_singleton.mp hy ▸ hx)
  · rw [List.isChain_cons, List.isChain_append, List.head?_append, hhd]
    refine ⟨fun y hy ↦ ?_, (List.isChain_split.mp hP2).1, by simp, by simpa using hab'.symm⟩
    simp only [Option.some_or, Option.mem_def, Option.some_inj] at hy
    exact hy ▸ hab

omit [DecidableEq V] in
private theorem cov_one_of_indep (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) {Q : Finset V}
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, ¬ R.Adj q q') : Cov S Q 1 := by
  refine Cov.path Q.nodup_toList (List.Pairwise.imp_of_mem ?_ Q.nodup_toList).isChain (by simp)
  intro a b ha hb hab
  exact (hRS a b hab).resolve_left (hQ a (by simpa using ha) b (by simpa using hb))

-- Either a path of colour `R` from `b` and `m` further ones cover `X`, or `X` contains `m + 1`
-- disjoint cliques of colour `S` and size `κ`; their union is `U`.
private theorem ConnectedOn.paths_or_cliques (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y)
    {B : Finset V} (h : ConnectedOn R κ B) {b : V} (hb : b ∈ B) (m : ℕ) (X : Finset V)
    (hX : X ⊆ B) :
    (∃ P, PathFrom R B b P ∧ Cov R (X \ P.toFinset) m) ∨
      ∃ U ⊆ X, #U = (m + 1) * κ ∧ Cov S U (m + 1) := by
  induction m generalizing X with
  | zero =>
    obtain ⟨P, hP, h1 | ⟨Q, hQX, hQκ, -, hQ⟩⟩ := h.path_or_indep hX hb
    · refine Or.inl ⟨P, hP, ?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr fun x hx ↦ by simpa using h1 x hx]
      exact Cov.empty _
    · exact Or.inr ⟨Q, hQX, by simpa using hQκ, cov_one_of_indep hRS hQ⟩
  | succ m ih =>
    obtain ⟨P, hP, h1 | ⟨Q, hQX, hQκ, hQP, hQ⟩⟩ := h.path_or_indep hX hb
    · refine Or.inl ⟨P, hP, ?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr fun x hx ↦ by simpa using h1 x hx]
      exact Cov.empty _
    rcases ih (X \ P.toFinset) (sdiff_subset.trans hX) with ⟨P', hP', h2⟩ | ⟨U, hU, hUc, h2⟩
    · refine Or.inl ⟨P, hP, (h2.union (Cov.path (X := P'.toFinset) hP'.1 hP'.2.1 (by simp))).mono
        (fun x hx ↦ ?_) le_rfl⟩
      rw [sdiff_union_self_eq_union]
      exact mem_union_left _ hx
    · refine Or.inr ⟨Q ∪ U, union_subset hQX (hU.trans sdiff_subset), ?_,
        ((cov_one_of_indep hRS hQ).union h2).mono subset_rfl (by omega)⟩
      rw [card_union_of_disjoint, hQκ, hUc]
      · ring
      · refine disjoint_left.mpr fun x hx hx' ↦ (mem_sdiff.mp (hU hx')).2 ?_
        simpa using hQP x hx

/-! ### Counting the paths -/

-- The count for `cov_of_card_compl_le`: `m` cliques, `i` paths taking up `a + 1` new vertices and
-- `k - m - i` paths taking up `z + 1` new vertices suffice for colour `S`, or `k` paths suffice
-- for colour `R`.
private theorem count_aux {k n a f z m i r : ℕ} (hk : 1000 ≤ k) (h0 : a = f + z)
    (h1 : n ≤ k * k + 2 * k) (h2 : k < f / 2 + 1 + m + z)
    (h3 : a + m * (8 * k) + (r + i * (a + 1)) = n) (h4 : r ≤ 2 * (8 * k) + a)
    (h5 : 2 * a ≤ 3 * k) :
    8 * m ≤ k + 2 ∧ k ≤ 4 * (z + 1) ∧ m + i ≤ k ∧ r ≤ (k - m - i) * (z + 1) := by
  have h6 : 2 * k + f ≤ 2 * m + 2 * a := by omega
  have h7 : 8 * m ≤ k + 2 := by
    by_contra! hlt
    have : (k + 3) * k ≤ 8 * m * k := Nat.mul_le_mul_right _ hlt
    nlinarith
  have h8 : k + 2 ≤ 4 * (z + 1) := by omega
  refine ⟨h7, by omega, ?_⟩
  zify at h0 h1 h3 h4 h5 h6 h7 h8 hk
  set u : ℤ := (k : ℤ) - m - i with hu
  have hz : (z : ℤ) = a - f := by linarith
  -- the slack
  set s : ℤ := u * (a + 1) - r with hs
  have hs1 : (k + 1) * (f : ℤ) ≤ 2 * s := by
    have e1 : 2 * s = 2 * (k * k + 2 * k - n) + (k + 1) * (2 * a - 2 * k)
        + 2 * m * (8 * k - a - 1) := by
      rw [hs, hu, ← h3]; ring
    have e2 : (k + 1) * ((f : ℤ) - 2 * m) ≤ (k + 1) * (2 * a - 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : (0 : ℤ) ≤ m * (7 * k - a - 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hf : (0 : ℤ) ≤ f := by positivity
  have hs0 : 0 ≤ s := by
    have : (0 : ℤ) ≤ (k + 1) * f := by positivity
    linarith
  have hu0 : 0 ≤ u := by
    by_contra! hlt
    have h9 : u * (a + 1) ≤ -1 * (a + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h10 : (0 : ℤ) ≤ a := by positivity
    have h11 : (0 : ℤ) ≤ r := by positivity
    linarith
  have hmi : m + i ≤ k := by zify; linarith
  refine ⟨hmi, ?_⟩
  have hcast : ((k - m - i : ℕ) : ℤ) = u := by
    rw [hu, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  zify
  rw [hcast]
  by_contra! hlt
  have h9 : s < u * f := by
    rw [hz] at hlt
    linarith
  have hfpos : (0 : ℤ) < f := by
    rcases hf.eq_or_lt with h | h
    · rw [← h, mul_zero] at h9
      linarith
    · exact h
  have h10 : s * (a + 1) < (r + s) * f := by
    calc s * (a + 1) < u * f * (a + 1) := mul_lt_mul_of_pos_right h9 (by positivity)
      _ = (r + s) * f := by rw [hs]; ring
  have h11 : s * (z + 1) < r * f := by rw [hz]; linarith
  have h12 : (k + 1) * (f : ℤ) * (z + 1) ≤ 2 * s * (z + 1) :=
    mul_le_mul_of_nonneg_right hs1 (by positivity)
  have h13 : (k + 1) * ((z : ℤ) + 1) < 2 * r :=
    lt_of_mul_lt_mul_right (a := (f : ℤ)) (by linarith) hf
  have h14 : ((k : ℤ) + 1) * (k + 2) ≤ (k + 1) * (4 * (z + 1)) :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  have h15 : (1000 : ℤ) * k ≤ k * k := mul_le_mul_of_nonneg_right hk (by positivity)
  linarith

variable [Fintype V]

-- The case where the highly connected set misses at most `3 * k / 2` vertices.
private theorem cov_of_card_compl_le [DecidableRel R.Adj]
    (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) {k : ℕ}
    (hk : 1000 ≤ k) (hn : Fintype.card V ≤ k * k + 2 * k) (hn' : k * k ≤ Fintype.card V)
    {B : Finset V} (h : ConnectedOn R (8 * k) B) (hdeg : ∀ a ∉ B, #{u ∈ B | R.Adj a u} < 8 * k)
    (ha : 2 * #Bᶜ ≤ 3 * k) : Cov R univ k ∨ Cov S univ k := by
  classical
  -- the outside vertices with and without a neighbour of colour `R` in `B`
  let A₁ : Finset V := {a ∈ Bᶜ | ∃ b ∈ B, R.Adj a b}
  let A₀ : Finset V := {a ∈ Bᶜ | ¬ ∃ b ∈ B, R.Adj a b}
  have hAcard : #Bᶜ = #A₁ + #A₀ := (card_filter_add_card_filter_not _).symm
  have hA : A₁ ∪ A₀ = Bᶜ := filter_union_filter_not_eq _ _
  have hA₁ : ∀ a ∈ A₁, a ∉ B ∧ ∃ b ∈ B, R.Adj a b := fun a ha ↦ by simpa [A₁] using ha
  have hA₀ : ∀ a ∈ A₀, a ∉ B ∧ ∀ b ∈ B, ¬ R.Adj a b := fun a ha ↦ by simpa [A₀] using ha
  -- for a suitable `b₀`, half as many paths as `A₁` has vertices, and one more, cover `A₁` and any
  -- given path from `b₀`
  obtain ⟨b₀, hb₀, hstart⟩ : ∃ b₀ ∈ B, ∀ P, PathFrom R B b₀ P →
      Cov R (A₁ ∪ P.toFinset) (#A₁ / 2 + 1) := by
    rcases A₁.eq_empty_or_nonempty with hA | ⟨x₀, hx₀⟩
    · obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by have := h.1; omega)
      exact ⟨b, hb, fun P hP ↦ (Cov.path hP.1 hP.2.1 (by simp [hA])).mono subset_rfl (by omega)⟩
    · obtain ⟨hx₀B, b, hb, hxb⟩ := hA₁ x₀ hx₀
      refine ⟨b, hb, fun P hP ↦ ?_⟩
      have h1 : Cov R (insert x₀ P.toFinset) 1 := by
        refine Cov.path (l := x₀ :: P) (List.nodup_cons.mpr ⟨fun hx ↦ hx₀B (hP.2.2.1 _ hx), hP.1⟩)
          (List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hP.2.1⟩) (by simp)
        rw [hP.2.2.2, Option.mem_def, Option.some_inj] at hy
        exact hy ▸ hxb
      have h2 : Cov R (A₁.erase x₀) (#A₁ / 2) := h.cov_pendant (by omega)
        (disjoint_left.mpr fun a ha ↦ (hA₁ a (mem_of_mem_erase ha)).1)
        (fun a ha ↦ (hA₁ a (mem_of_mem_erase ha)).2) _ (by rw [card_erase_of_mem hx₀]; omega)
      refine (h2.union h1).mono (fun x hx ↦ ?_) le_rfl
      simp only [mem_union, mem_insert, mem_erase] at hx ⊢
      tauto
  -- the least number `m` of further paths of colour `R` needed for `B`
  have hex : ∃ m, ∃ P, PathFrom R B b₀ P ∧ Cov R (B \ P.toFinset) m :=
    ⟨_, [b₀], ⟨by simp, by simp, by simpa using hb₀, by simp⟩, Cov.singles _⟩
  obtain ⟨m, ⟨P, hP, hPm⟩, hmin⟩ : ∃ m, (∃ P, PathFrom R B b₀ P ∧ Cov R (B \ P.toFinset) m) ∧
      ∀ m' < m, ¬ ∃ P, PathFrom R B b₀ P ∧ Cov R (B \ P.toFinset) m' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h ↦ Nat.find_min hex h⟩
  obtain ⟨U, hUB, hUc, hU⟩ : ∃ U ⊆ B, #U = m * (8 * k) ∧ Cov S U m := by
    cases m with
    | zero => exact ⟨∅, by simp, by simp, Cov.empty 0⟩
    | succ m =>
      exact (h.paths_or_cliques hRS hb₀ m B subset_rfl).resolve_left (hmin m (by omega))
  by_cases hred : #A₁ / 2 + 1 + m + #A₀ ≤ k
  · refine Or.inl ((((hstart P hP).union hPm).union (Cov.singles A₀)).mono (fun x _ ↦ ?_) hred)
    have := Finset.ext_iff.mp hA x
    simp only [mem_union, mem_sdiff, mem_compl] at this ⊢
    tauto
  right
  have hdegS : ∀ a ∈ Bᶜ, #{r ∈ B | ¬ S.Adj a r} ≤ 8 * k := fun a ha ↦
    (card_filter_not_adj_le hRS (mem_compl.mp ha)).trans (hdeg a (mem_compl.mp ha)).le
  have hcB := card_add_card_compl B
  have hcU := card_sdiff_add_card_eq_card hUB
  obtain ⟨i, C, hC, hi1, hi2, hi3, hi4⟩ := alternating_paths (H := S) disjoint_compl_left hdegS
    (B \ U) sdiff_subset
  obtain ⟨hm, hz, hmi, hr⟩ := count_aux (a := #Bᶜ) (m := m) (i := i) (r := #C) hk hAcard hn
    (by omega) (by omega) hi2 ha
  -- the last vertices are reached through `A₀`, which has no edge of colour `R` to `B`
  have hlast : ∀ q, #C ≤ q * (#A₀ + 1) → Cov S C q := by
    intro q hq
    refine Cov.groups q (fun T hT hTc ↦ ?_) hq
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · exact Cov.empty 1
    have hTB : T ⊆ B := hT.trans (hC.trans sdiff_subset)
    obtain ⟨A₂, hA₂, hA₂c⟩ := exists_subset_card_eq (show #T - 1 ≤ #A₀ by omega)
    have hT'c := hT'.card_pos
    have hA₂T : ∀ a ∈ A₂, #{x ∈ T | ¬ S.Adj a x} ≤ 0 := fun a ha ↦ by
      obtain ⟨h1, h2⟩ := hA₀ a (hA₂ ha)
      refine (card_filter_not_adj_le hRS fun h ↦ h1 (hTB h)).trans_eq ?_
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx ↦ h2 x (hTB hx))
    obtain ⟨T', hT', hT'c, hcov⟩ := alternating_path (H := S)
      (disjoint_left.mpr fun a ha haT ↦ (hA₀ a (hA₂ ha)).1 (hTB haT)) hA₂T (by omega)
    obtain rfl := eq_of_subset_of_card_le hT' (by omega)
    exact hcov.mono subset_union_right le_rfl
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨T, -, -, hT⟩ := alternating_path (H := S) disjoint_compl_left hdegS (by
      have : 1000 * k ≤ k * k := Nat.mul_le_mul_right _ hk
      omega)
    refine ((hU.union hT).union (hlast 100 (by omega))).mono (fun x _ ↦ ?_) (by omega)
    have hCU : C = B \ U := eq_of_subset_of_card_le hC (by omega)
    simp only [hCU, mem_union, mem_compl, mem_sdiff]
    tauto
  · refine ((hU.union (hi4 hi)).union (hlast (k - m - i) hr)).mono (fun x _ ↦ ?_) (by omega)
    simp only [mem_union, mem_compl, mem_sdiff]
    tauto

-- The case where the highly connected set misses more vertices.
private theorem cov_of_lt_card_compl [DecidableRel R.Adj]
    (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) {k : ℕ}
    (hk : 10000 ≤ k) (hn : Fintype.card V ≤ k * k + 2 * k) (hn' : k * k ≤ Fintype.card V)
    {B : Finset V} (h : ConnectedOn R (8 * k) B) (hdeg : ∀ a ∉ B, #{u ∈ B | R.Adj a u} < 8 * k)
    (ha : 3 * k < 2 * #Bᶜ) (ha' : #Bᶜ ≤ 32 * k) : Cov R univ k ∨ Cov S univ k := by
  classical
  obtain ⟨t, ht, ht'⟩ : ∃ t, 100 * t ≤ k ∧ k < 100 * t + 100 := ⟨k / 100, by omega, by omega⟩
  -- a larger set on which `R` is less connected
  obtain ⟨B', hBB', hB', hdeg'⟩ := (h.mono (show t ≤ 8 * k by omega)).exists_closed
  have hcB := card_add_card_compl B
  have hkk : 10000 * k ≤ k * k := Nat.mul_le_mul_right _ hk
  have hR1 : Cov R B (k / 8 + 2) := h.cov subset_rfl _ (by
    have h1 : k * k ≤ 8 * (k / 8 + 1) * k := Nat.mul_le_mul_right _ (by omega)
    have h2 : (k / 8 + 2) * (8 * k) = 8 * (k / 8 + 1) * k + 8 * k := by ring
    omega)
  have hR2 : Cov R (B' \ B) 3300 := hB'.cov sdiff_subset _ (by
    have : #(B' \ B) ≤ #Bᶜ := card_le_card fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
    omega)
  by_cases hred : k / 8 + 2 + 3300 + #B'ᶜ ≤ k
  · refine Or.inl (((hR1.union hR2).union (Cov.singles B'ᶜ)).mono (fun x _ ↦ ?_) hred)
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  right
  obtain ⟨i, C, hC, hi1, hi2, -, hi4⟩ := alternating_paths (H := S) (κ := 8 * k)
    disjoint_compl_left (fun a ha ↦ (card_filter_not_adj_le hRS (mem_compl.mp ha)).trans
      (hdeg a (mem_compl.mp ha)).le) B subset_rfl
  have hi : 0 < i := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
  have hi5 : 3 * i ≤ 2 * k + 4 := by
    by_contra! hlt
    have h1 : i * (3 * k) ≤ i * (2 * (#Bᶜ + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 * k + 5) * k ≤ 3 * i * k := Nat.mul_le_mul_right _ hlt
    have h3 : i * (2 * (#Bᶜ + 1)) = 2 * (i * (#Bᶜ + 1)) := by ring
    have h4 : i * (3 * k) = 3 * i * k := by ring
    have h5 : (2 * k + 5) * k = 2 * (k * k) + 5 * k := by ring
    omega
  -- the few vertices of `B'` with many neighbours of colour `R` outside `B'`
  let W : Finset V := {w ∈ B' | #B'ᶜ ≤ 4 * #{x ∈ B'ᶜ | R.Adj w x}}
  have hW : #W ≤ 4 * t := by
    have h1 : #W * ((#B'ᶜ + 3) / 4) ≤ #B'ᶜ * t := by
      refine card_mul_le_card_mul (fun w x ↦ R.Adj w x) (fun w hw ↦ ?_) (fun x hx ↦ ?_)
      · have := (mem_filter.mp hw).2
        change (#B'ᶜ + 3) / 4 ≤ #{x ∈ B'ᶜ | R.Adj w x}
        omega
      · refine (card_le_card fun w hw ↦ ?_).trans (hdeg' x (mem_compl.mp hx)).le
        simp only [bipartiteBelow, W, mem_filter] at hw ⊢
        exact ⟨hw.1.1, hw.2.symm⟩
    refine Nat.le_of_mul_le_mul_right (c := #B'ᶜ) ?_ (by omega)
    calc #W * #B'ᶜ ≤ #W * (4 * ((#B'ᶜ + 3) / 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (#W * ((#B'ᶜ + 3) / 4)) := by ring
      _ ≤ 4 * (#B'ᶜ * t) := Nat.mul_le_mul_left _ h1
      _ = 4 * t * #B'ᶜ := by ring
  have hlast : Cov S (C \ W) 250 := by
    refine Cov.groups (g := k / 5) 250 (fun T hT hTc ↦ ?_) (by
      have := card_le_card (sdiff_subset (s := C) (t := W))
      omega)
    have hTB : ∀ s ∈ T, s ∈ B' ∧ 4 * #{x ∈ B'ᶜ | R.Adj s x} < #B'ᶜ := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (hT hs)
      have h3 := hBB' (hC h1)
      simp only [W, mem_filter, h3, true_and, not_le] at h2
      exact ⟨h3, h2⟩
    obtain ⟨_, -, -, hcov⟩ := alternating_path (H := S) (κ := #B'ᶜ / 4) (A := T) (C := B'ᶜ)
      (disjoint_left.mpr fun s hs hs' ↦ mem_compl.mp hs' (hTB s hs).1) (fun s hs ↦ by
        have h1 := card_filter_not_adj_le hRS fun h ↦ mem_compl.mp h (hTB s hs).1
        have h2 := (hTB s hs).2
        omega) (by omega)
    exact hcov.mono subset_union_left le_rfl
  refine (((hi4 hi).union hlast).union (Cov.singles W)).mono (fun x _ ↦ ?_) (by omega)
  simp only [mem_union, mem_compl, mem_sdiff]
  tauto

-- In a complete graph on at least `10 ^ 8` vertices whose edges are covered by two colours, some
-- `k` paths of one colour cover all vertices, where `k` is the integer part of the square root of
-- the number of vertices.
omit [DecidableEq V] in
private theorem cov_same_colour (hRS : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) {k : ℕ}
    (hk : 10000 ≤ k) (hn : Fintype.card V ≤ k * k + 2 * k) (hn' : k * k ≤ Fintype.card V) :
    Cov R univ k ∨ Cov S univ k := by
  classical
  have key : ∀ R S : SimpleGraph V, (∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) →
      ∀ B : Finset V, #Bᶜ ≤ 4 * (8 * k) → ConnectedOn R (8 * k) B →
      Cov R univ k ∨ Cov S univ k := by
    intro R S hRS B hB h
    obtain ⟨B', hBB', hB', hdeg⟩ := h.exists_closed
    have hc := card_le_card (compl_subset_compl.mpr hBB')
    by_cases ha : 2 * #B'ᶜ ≤ 3 * k
    · exact cov_of_card_compl_le hRS (by omega) hn hn' hB' hdeg ha
    · exact cov_of_lt_card_compl hRS hk hn hn' hB' hdeg (by omega) (by omega)
  have hkk : 10000 * k ≤ k * k := Nat.mul_le_mul_right _ hk
  obtain ⟨B, hB, h | h⟩ := exists_connectedOn hRS (κ := 8 * k) (by omega) (by omega)
  · exact key R S hRS B hB h
  · exact (key S R (fun x y hxy ↦ (hRS x y hxy).symm) B hB h).symm

omit [DecidableEq V] in
private theorem Cov.hasPathCover {k : ℕ} {m : ℝ} (h : Cov H univ k) (hk : (k : ℝ) ≤ m) :
    HasPathCover H m := by
  obtain ⟨L, hL1, hL2, hL3⟩ := h
  have hW : ∀ i : Fin (L.filter (· ≠ [])).length, ∃ u v, ∃ p : H.Walk u v, p.IsPath ∧
      p.support = (L.filter (· ≠ [])).get i := by
    intro i
    have h1 := List.mem_filter.mp (List.get_mem (L.filter (· ≠ [])) i)
    obtain ⟨h2, h3⟩ := hL2 _ h1.1
    refine ⟨_, _, .ofSupport _ (by simpa using h1.2) h3, ?_, SimpleGraph.Walk.support_ofSupport ..⟩
    rwa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
  choose u v p hp hps using hW
  refine ⟨_, u, v, p, (Nat.cast_le.mpr ((List.length_filter_le _ _).trans hL1)).trans hk, hp,
    fun x ↦ ?_⟩
  obtain ⟨l, hl, hxl⟩ := hL3 x (mem_univ x)
  obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.mpr ⟨hl, by
    simpa using List.ne_nil_of_mem hxl⟩ : l ∈ L.filter (· ≠ []))
  exact ⟨i, by rwa [hps i, hi]⟩

end

/--
Resolved true for large `n`: Pokrovskiy, Versteegen and Williams (Theorem 1.3) proved that for `n >
20^40` the vertices of every 2-edge-coloured `K_n` are covered by `√n` monochromatic paths of one
colour (not necessarily disjoint); `⌊√n⌋` paths can be necessary. Source: T. F. Bloom, Erdős
Problems, Problem #518, https://www.erdosproblems.com/518 (status PROVED); resolution: A.
Pokrovskiy, L. Versteegen and E. Williams, A proof of a conjecture of Erdős and Gyárfás on
monochromatic path covers, arXiv:2409.03623 (2024), Theorem 1.3: for all n > 20^40, every
2-edge-coloured K_n is covered by √n monochromatic paths of the same colour,
https://arxiv.org/abs/2409.03623.
-/
theorem sameColourPathCoverSqrt_holds : sameColourPathCoverSqrt := by
  refine ⟨10000 * 10000, fun n hn G ↦ ?_⟩
  have h1 := Nat.sqrt_le_add n
  refine (cov_same_colour (R := G) (S := Gᶜ) (k := n.sqrt) (fun x y hxy ↦ ?_)
    (Nat.le_sqrt.mpr hn) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; exact Nat.sqrt_le n)).imp
    (·.hasPathCover Real.nat_sqrt_le_real_sqrt) (·.hasPathCover Real.nat_sqrt_le_real_sqrt)
  rw [SimpleGraph.compl_adj]
  tauto

end MathlibExt.GraphTheory.MonochromaticPathCoverErdosProblem518Wanted
