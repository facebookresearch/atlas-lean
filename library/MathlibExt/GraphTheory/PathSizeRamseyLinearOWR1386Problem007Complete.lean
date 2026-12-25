/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Size-Ramsey numbers of paths (Oberwolfach Reports 48/2006)

Oberwolfach workshop Combinatorics, Probability and Computing (2006), Y. Kohayakawa (with V. Rödl
and E. Tengan), Problem 1 of Erdős, Faudree, Rousseau and Schelp (1978): is it true that `r̂(P_n)/n
→ ∞` and `r̂(P_n)/n² → 0`, where `r̂(P_n)` is the size-Ramsey number of the path on `n` vertices?
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted

open Filter

@[expose] public section

/-!
Source: Y. Kohayakawa (with V. Rödl and E. Tengan), in Combinatorics, Probability and Computing,
Oberwolfach Reports 3 (2006), no. 48, p. 2914, Problem 1, DOI 10.4171/OWR/2006/48. UnsolvedMath
record UM-30000603 (`OWR-1386-007`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`r̂(P_n)` is the least number of edges of a graph `G` with `G → (P_n)₂`; the two limits are stated
without it: `r̂(P_n)/n → ∞` says that for every `C` and all large `n` every graph arrowing `P_n` has
more than `C n` edges, and `r̂(P_n)/n² → 0` that for every `ε > 0` and all large `n` some graph
arrowing `P_n` has at most `ε n²` edges. Graphs live on `Fin m` for arbitrary `m`; copies need not
be induced.

Proof note: the proof follows A. Dudek and P. Prałat, "An alternative proof of the linearity of
the size-Ramsey number of paths", Combinatorics, Probability and Computing 24 (2015), 551–555,
DOI 10.1017/S096354831400056X (arXiv:1405.1663), Lemma 2.1 and the proof of Theorem 1.1, with a
counting argument in place of their random graph.
-/

/-- The edges of `G` that the colouring `c` gives colour `b`, as a graph on the vertices of `G`. -/
def colourClass {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Bool) (b : Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ G.edgeSet ∧ c e = b}

/-- `G → P_n`: every 2-colouring of the edges of `G` has a monochromatic copy (not necessarily
induced) of the path `P_n` on `n` vertices. -/
def ArrowsPath {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ c : Sym2 V → Bool, ∃ b, (SimpleGraph.pathGraph n).IsContained (colourClass G c b)

/-- Part (a), Erdős, Faudree, Rousseau and Schelp: `r̂(P_n) / n → ∞`, where `r̂(P_n)` is the least
number of edges of a graph `G` with `G → P_n`; that is, for every `C` and all large `n`, every graph
`G → P_n` has more than `C n` edges. -/
def sizeRamseyPathSuperlinear : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ArrowsPath G n →
    C * n < G.edgeSet.ncard

/-- Part (b): `r̂(P_n) / n² → 0`; that is, for every `ε > 0` and all large `n` some graph
`G → P_n` has at most `ε n²` edges. -/
def sizeRamseyPathSubquadratic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (G : SimpleGraph (Fin m)), ArrowsPath G n ∧
    (G.edgeSet.ncard : ℝ) ≤ ε * n ^ 2

end

section PrivateHelpers

attribute [local instance] Classical.propDecidable

/-- A nodup list of length `ℓ` whose consecutive elements are adjacent in `H` yields a copy of
`pathGraph ℓ` in `H`. -/
private lemma pathGraph_isContained_of_chain {V : Type*} {H : SimpleGraph V} {ℓ : ℕ}
    (P : List V) (hlen : P.length = ℓ) (hnodup : P.Nodup) (hchain : List.IsChain H.Adj P) :
    (SimpleGraph.pathGraph ℓ).IsContained H := by
  refine ⟨⟨⟨fun i => P[i.val]'(by omega), ?_⟩, ?_⟩⟩
  · intro a b hab
    rw [SimpleGraph.pathGraph_adj] at hab
    have hch := List.isChain_iff_getElem.mp hchain
    rcases hab with h | h
    · have hlt : a.val + 1 < P.length := by omega
      have hadj := hch a.val hlt
      simpa [h] using hadj
    · have hlt : b.val + 1 < P.length := by omega
      have hadj := hch b.val hlt
      exact (by simpa [h] using hadj : H.Adj (P[b.val]'(by omega)) (P[a.val]'(by omega))).symm
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)

/-- DFS step lemma: given a partition `(A, U, P)` of `S` with no `H`-edges between `A` and `U`,
either `H` has a simple path of length `ℓ` inside `S` or disjoint subsets `A', B' ⊆ S` of size `k`
with no `H`-edges between them. -/
private lemma dfs_step {V : Type*}
    (H : SimpleGraph V) (S : Finset V) (k ℓ : ℕ) (hS : 2 * k + ℓ ≤ S.card) :
    ∀ (φ : ℕ) (A U : Finset V) (P : List V),
      2 * U.card + P.length = φ →
      A ⊆ S → U ⊆ S → (∀ x ∈ P, x ∈ S) →
      P.Nodup → List.IsChain H.Adj P →
      Disjoint A U → (∀ x ∈ P, x ∉ A) → (∀ x ∈ P, x ∉ U) →
      A.card + U.card + P.length = S.card →
      (∀ a ∈ A, ∀ u ∈ U, ¬ H.Adj a u) →
      A.card ≤ k → k ≤ U.card →
      (∃ Q : List V, Q.length = ℓ ∧ Q.Nodup ∧ (∀ x ∈ Q, x ∈ S) ∧ List.IsChain H.Adj Q) ∨
      (∃ A' B' : Finset V, A' ⊆ S ∧ B' ⊆ S ∧ Disjoint A' B' ∧ A'.card = k ∧ B'.card = k ∧
        ∀ a ∈ A', ∀ b ∈ B', ¬ H.Adj a b) := by
  classical
  intro φ
  induction φ using Nat.strong_induction_on with
  | ind φ ih =>
    intro A U P hφ hAS hUS hPS hPnd hPch hAU hPA hPU hcard hno hAk hkU
    by_cases hPl : ℓ ≤ P.length
    · refine Or.inl ⟨P.take ℓ, by simp [hPl], hPnd.take,
        fun x hx => hPS x (List.mem_of_mem_take hx), hPch.take ℓ⟩
    · by_cases hAeq : A.card = k
      · obtain ⟨B', hB'U, hB'card⟩ := Finset.exists_subset_card_eq hkU
        refine Or.inr ⟨A, B', hAS, hB'U.trans hUS, hAU.mono_right hB'U, hAeq, hB'card, ?_⟩
        exact fun a ha b hb => hno a ha b (hB'U hb)
      · have hAlt : A.card < k := lt_of_le_of_ne hAk hAeq
        have hPlt : P.length < ℓ := Nat.lt_of_not_ge hPl
        have hUgt : k + 1 ≤ U.card := by omega
        cases P with
        | nil =>
          have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨u, huU⟩ := hUne
          have hUcard : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
          refine ih (2 * (U.erase u).card + 1) (by simp at hφ; omega)
            A (U.erase u) [u] rfl hAS ((Finset.erase_subset u U).trans hUS)
            (fun x hx => by simp only [List.mem_singleton] at hx; exact hUS (hx ▸ huU))
            (List.nodup_singleton u) (List.isChain_singleton u)
            (hAU.mono_right (Finset.erase_subset u U))
            (fun x hx => by
              simp only [List.mem_singleton] at hx
              exact Finset.disjoint_right.mp hAU (hx ▸ huU))
            (fun x hx => by simp only [List.mem_singleton] at hx; simp [hx])
            (by simp only [List.length_nil, add_zero] at hcard; simp [hUcard]; omega)
            (fun a ha w hw => hno a ha w (Finset.mem_of_mem_erase hw))
            hAk (by omega)
        | cons v rest =>
          by_cases hex : ∃ u ∈ U, H.Adj u v
          · obtain ⟨u, huU, huv⟩ := hex
            have hUcard : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
            have hu_not_P : u ∉ v :: rest := fun huP => hPU u huP huU
            refine ih (2 * (U.erase u).card + (u :: v :: rest).length)
              (by simp only [List.length_cons] at hφ ⊢; omega)
              A (U.erase u) (u :: v :: rest) rfl hAS ((Finset.erase_subset u U).trans hUS)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hUS huU
                · exact hPS x hx')
              (List.nodup_cons.mpr ⟨hu_not_P, hPnd⟩)
              (List.isChain_cons_cons.mpr ⟨huv, hPch⟩)
              (hAU.mono_right (Finset.erase_subset u U))
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact Finset.disjoint_right.mp hAU huU
                · exact hPA x hx')
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · simp
                · exact fun h => hPU x hx' (Finset.mem_of_mem_erase h))
              (by simp only [List.length_cons] at hcard ⊢; omega)
              (fun a ha w hw => hno a ha w (Finset.mem_of_mem_erase hw))
              hAk (by omega)
          · push Not at hex
            have hv_not_A : v ∉ A := hPA v (List.mem_cons_self)
            have hv_not_U : v ∉ U := hPU v (List.mem_cons_self)
            have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hPnd).1
            have hAcard : (insert v A).card = A.card + 1 := Finset.card_insert_of_notMem hv_not_A
            refine ih (2 * U.card + rest.length)
              (by simp only [List.length_cons] at hφ; omega)
              (insert v A) U rest rfl
              (Finset.insert_subset (hPS v List.mem_cons_self) hAS) hUS
              (fun x hx => hPS x (List.mem_cons_of_mem v hx))
              (List.nodup_cons.mp hPnd).2 (List.IsChain.tail hPch)
              (Finset.disjoint_insert_left.mpr ⟨hv_not_U, hAU⟩)
              (fun x hx => by
                simp only [Finset.mem_insert, not_or]
                exact ⟨fun h => hv_not_rest (h ▸ hx), hPA x (List.mem_cons_of_mem v hx)⟩)
              (fun x hx => hPU x (List.mem_cons_of_mem v hx))
              (by simp only [List.length_cons] at hcard; omega)
              (fun a ha u hu => by
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact fun h => hex u hu h.symm
                · exact hno a ha' u hu)
              (by omega) hkU

/-- **DFS Long-Path Lemma**: in any graph `H` on a subset `S` with `|S| ≥ 2k + ℓ`, either `H`
contains a copy of `pathGraph ℓ` or `S` contains disjoint `k`-sets with no `H`-edge between them. -/
private lemma pathGraph_or_bipartite_hole {V : Type*}
    (H : SimpleGraph V) (S : Finset V) (k ℓ : ℕ) (hS : 2 * k + ℓ ≤ S.card) :
    (SimpleGraph.pathGraph ℓ).IsContained H ∨
    (∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = k ∧ B.card = k ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) := by
  rcases dfs_step H S k ℓ hS (2 * S.card) ∅ S [] (by simp)
    (Finset.empty_subset S) (Finset.Subset.refl S) (by simp) List.nodup_nil List.isChain_nil
    (Finset.disjoint_empty_left S) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega)
    with ⟨Q, hQlen, hQnd, _, hQch⟩ | hhole
  · exact Or.inl (pathGraph_isContained_of_chain Q hQlen hQnd hQch)
  · exact Or.inr hhole

/-- Two-colour reduction (after Dudek and Prałat): if `G` on `11 * n` vertices has an edge between
every pair of disjoint `n`-element vertex sets, then `ArrowsPath G n`. -/
private lemma arrowsPath_of_disjoint_edge {n : ℕ} (G : SimpleGraph (Fin (11 * n)))
    (hex : ∀ X Y : Finset (Fin (11 * n)), Disjoint X Y → X.card = n → Y.card = n →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    ArrowsPath G n := by
  intro c
  rcases pathGraph_or_bipartite_hole (colourClass G c false) Finset.univ (5 * n) n
    (by simp; omega) with hfalse | ⟨A₁, B₁, _, _, hdisj₁, hA₁card, hB₁card, hno_false⟩
  · exact ⟨false, hfalse⟩
  · have hAB_card : (A₁ ∪ B₁).card = 10 * n := by
      rw [Finset.card_union_of_disjoint hdisj₁, hA₁card, hB₁card]; omega
    rcases pathGraph_or_bipartite_hole (colourClass G c true) (A₁ ∪ B₁) (4 * n) n
      (by omega) with htrue | ⟨X, Y, hXsub, hYsub, hXYdisj, hXcard, hYcard, hno_true⟩
    · exact ⟨true, htrue⟩
    · exfalso
      -- Helper: if `A' ⊆ A₁` and `B' ⊆ B₁` both have size `≥ n`, we get a `G`-edge between them.
      have hcontra : ∀ (U W : Finset (Fin (11 * n))),
          U ⊆ X → W ⊆ Y → ((U ⊆ A₁ ∧ W ⊆ B₁) ∨ (U ⊆ B₁ ∧ W ⊆ A₁)) →
          n ≤ U.card → n ≤ W.card → False := by
        intro U W hUX hWY hAB hU hW
        obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hU
        obtain ⟨W', hW'W, hW'card⟩ := Finset.exists_subset_card_eq hW
        have hU'W' : Disjoint U' W' := hXYdisj.mono (hU'U.trans hUX) (hW'W.trans hWY)
        obtain ⟨u, hu, w, hw, hadj⟩ := hex U' W' hU'W' hU'card hW'card
        have hne : u ≠ w := G.ne_of_adj hadj
        cases hcol : c s(u, w)
        · have hf : (colourClass G c false).Adj u w := by
            rw [colourClass, SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨G.mem_edgeSet.mpr hadj, hcol⟩, hne⟩
          rcases hAB with ⟨hUA, hWB⟩ | ⟨hUB, hWA⟩
          · exact hno_false u (hUA (hU'U hu)) w (hWB (hW'W hw)) hf
          · exact hno_false w (hWA (hW'W hw)) u (hUB (hU'U hu)) hf.symm
        · have ht : (colourClass G c true).Adj u w := by
            rw [colourClass, SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨G.mem_edgeSet.mpr hadj, hcol⟩, hne⟩
          exact hno_true u (hUX (hU'U hu)) w (hWY (hW'W hw)) ht
      have hXpart : (X ∩ A₁).card + (X ∩ B₁).card = 4 * n := by
        have hd : Disjoint (X ∩ A₁) (X ∩ B₁) :=
          hdisj₁.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr hXsub, hXcard]
      have hYpart : (Y ∩ A₁).card + (Y ∩ B₁).card = 4 * n := by
        have hd : Disjoint (Y ∩ A₁) (Y ∩ B₁) :=
          hdisj₁.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr hYsub, hYcard]
      have hA₁bound : (X ∩ A₁).card + (Y ∩ A₁).card ≤ 5 * n := by
        have hd : Disjoint (X ∩ A₁) (Y ∩ A₁) :=
          hXYdisj.mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hd, ← hA₁card]
        exact Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hB₁bound : (X ∩ B₁).card + (Y ∩ B₁).card ≤ 5 * n := by
        have hd : Disjoint (X ∩ B₁) (Y ∩ B₁) :=
          hXYdisj.mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hd, ← hB₁card]
        exact Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      by_cases hXA : n ≤ (X ∩ A₁).card
      · by_cases hYB : n ≤ (Y ∩ B₁).card
        · exact hcontra (X ∩ A₁) (Y ∩ B₁) Finset.inter_subset_left Finset.inter_subset_left
            (Or.inl ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) hXA hYB
        · have hYA : n ≤ (Y ∩ A₁).card := by omega
          by_cases hXB : n ≤ (X ∩ B₁).card
          · exact hcontra (X ∩ B₁) (Y ∩ A₁) Finset.inter_subset_left Finset.inter_subset_left
              (Or.inr ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) hXB hYA
          · omega
      · have hXB : n ≤ (X ∩ B₁).card := by omega
        by_cases hYA : n ≤ (Y ∩ A₁).card
        · exact hcontra (X ∩ B₁) (Y ∩ A₁) Finset.inter_subset_left Finset.inter_subset_left
            (Or.inr ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) hXB hYA
        · omega

/-- Bernoulli inequality bound: `2 ^ 22 * 120 ^ e < 121 ^ e` for `e = 120 * 23 = 2760`. -/
private lemma pow_bernoulli_bound {e : ℕ} (he : e = 120 * 23) :
    2 ^ 22 * 120 ^ e < 121 ^ e := by
  have h1 : (2 : ℝ) * (120 : ℝ) ^ 120 ≤ (121 : ℝ) ^ 120 := by
    have hb : (1 : ℝ) + (120 : ℕ) * (1 / 120 : ℝ) ≤ (1 + 1 / 120 : ℝ) ^ 120 :=
      one_add_mul_le_pow (by norm_num) 120
    have h2 : (2 : ℝ) ≤ (121 / 120 : ℝ) ^ 120 := by
      have : (1 : ℝ) + (120 : ℕ) * (1 / 120 : ℝ) = 2 := by norm_num
      have h121 : (1 + 1 / 120 : ℝ) = 121 / 120 := by norm_num
      linarith [h121 ▸ this ▸ hb]
    rw [div_pow] at h2
    have hpos : (0 : ℝ) < (120 : ℝ) ^ 120 := by positivity
    exact (le_div_iff₀ hpos).mp h2
  have h1nat : 2 * 120 ^ 120 ≤ 121 ^ 120 := by exact_mod_cast h1
  have h23 : (2 * 120 ^ 120) ^ 23 ≤ (121 ^ 120) ^ 23 := Nat.pow_le_pow_left h1nat 23
  rw [mul_pow, ← pow_mul, ← pow_mul, ← he] at h23
  have hstrict : 2 ^ 22 * 120 ^ e < 2 ^ 23 * 120 ^ e := by
    have hpos : 0 < 120 ^ e := Nat.pow_pos (Nat.succ_pos 119)
    have hlt : 2 ^ 22 < 2 ^ 23 := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.mul_lt_mul_of_pos_right hlt hpos
  exact lt_of_lt_of_le hstrict h23

/-- Graph on `Fin m` built from a sequence of `E` ordered vertex pairs. -/
private def graphOfPairs {m E : ℕ} (f : Fin E → Fin m × Fin m) : SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet (Set.range fun i => s((f i).1, (f i).2))

private lemma card_edgeSet_graphOfPairs_le {m E : ℕ} (f : Fin E → Fin m × Fin m) :
    (graphOfPairs f).edgeSet.ncard ≤ E := by
  have hsub : (graphOfPairs f).edgeSet ⊆
      ((Finset.univ.image fun i : Fin E => s((f i).1, (f i).2)) : Set (Sym2 (Fin m))) := by
    intro e he
    rw [graphOfPairs, SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i, rfl⟩ := he.1
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  calc (graphOfPairs f).edgeSet.ncard
      ≤ ((Finset.univ.image fun i : Fin E => s((f i).1, (f i).2)) : Set (Sym2 (Fin m))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image fun i : Fin E => s((f i).1, (f i).2)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
    _ = E := by simp

/-- Existence by counting: for every `n ≥ 1`, there exists a graph on `11 * n` vertices with at
most `2760 * n` edges that arrows `P_n`. -/
private lemma exists_linear_ramsey_path (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin (11 * n)), ArrowsPath G n ∧ G.edgeSet.ncard ≤ 2760 * n := by
  set m := 11 * n
  set E := 2760 * n
  let Ω := Fin E → Fin m × Fin m
  let badFor (X Y : Finset (Fin m)) : Finset Ω :=
    Finset.univ.filter fun f => ∀ i : Fin E, (f i) ∉ X ×ˢ Y
  let goodPairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter fun p => Disjoint p.1 p.2 ∧ p.1.card = n ∧ p.2.card = n
  have hbad_card : ∀ p ∈ goodPairs, (badFor p.1 p.2).card ≤ (120 * n ^ 2) ^ E := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    let allowed : Finset (Fin m × Fin m) := Finset.univ \ (p.1 ×ˢ p.2)
    have hall_card : allowed.card = 120 * n ^ 2 := by
      have hsub : p.1 ×ˢ p.2 ⊆ (Finset.univ : Finset (Fin m × Fin m)) := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Finset.card_product, h1, h2]
      dsimp only [m]
      have : 11 * n * (11 * n) = 121 * n ^ 2 := by ring
      have : n * n = n ^ 2 := by ring
      omega
    have hsub : badFor p.1 p.2 ⊆ Fintype.piFinset (fun _ : Fin E => allowed) := by
      intro f hf
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2 i⟩
    calc (badFor p.1 p.2).card
        ≤ (Fintype.piFinset (fun _ : Fin E => allowed)).card := Finset.card_le_card hsub
      _ = ∏ _i : Fin E, allowed.card := Fintype.card_piFinset _
      _ = (120 * n ^ 2) ^ E := by simp [hall_card]
  have hgoodPairs_card : goodPairs.card ≤ 2 ^ (22 * n) := by
    calc goodPairs.card
        ≤ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ m * 2 ^ m := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      _ = 2 ^ (22 * n) := by
          rw [← pow_add]
          dsimp only [m]
          ring_nf
  have hunion_lt : (goodPairs.biUnion fun p => badFor p.1 p.2).card <
      (Finset.univ : Finset Ω).card := by
    have h1 : (goodPairs.biUnion fun p => badFor p.1 p.2).card ≤
        ∑ p ∈ goodPairs, (badFor p.1 p.2).card := Finset.card_biUnion_le
    have h2 : ∑ p ∈ goodPairs, (badFor p.1 p.2).card ≤ goodPairs.card * (120 * n ^ 2) ^ E := by
      calc ∑ p ∈ goodPairs, (badFor p.1 p.2).card
          ≤ ∑ _p ∈ goodPairs, (120 * n ^ 2) ^ E := Finset.sum_le_sum hbad_card
        _ = goodPairs.card * (120 * n ^ 2) ^ E := by simp
    have h3 : goodPairs.card * (120 * n ^ 2) ^ E ≤ 2 ^ (22 * n) * (120 * n ^ 2) ^ E :=
      Nat.mul_le_mul_right _ hgoodPairs_card
    let e : ℕ := 2760
    have he : e = 120 * 23 := rfl
    have hbase : 2 ^ 22 * (120 * n ^ 2) ^ e < (121 * n ^ 2) ^ e := by
      rw [mul_pow, mul_pow, ← mul_assoc]
      have hpos : 0 < (n ^ 2) ^ e := Nat.pow_pos (Nat.pow_pos (by omega))
      exact Nat.mul_lt_mul_of_pos_right (pow_bernoulli_bound he) hpos
    have h4 : 2 ^ (22 * n) * (120 * n ^ 2) ^ E < (121 * n ^ 2) ^ E := by
      have hpow := Nat.pow_lt_pow_left hbase (by omega : n ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
      exact hpow
    have hΩ : (Finset.univ : Finset Ω).card = (121 * n ^ 2) ^ E := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      dsimp only [m]
      have : 11 * n * (11 * n) = 121 * n ^ 2 := by ring
      rw [this]
    rw [hΩ]
    exact lt_of_le_of_lt (h1.trans (h2.trans h3)) h4
  have hex_good : ∃ f : Ω, f ∉ goodPairs.biUnion fun p => badFor p.1 p.2 := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset Ω) ⊆ goodPairs.biUnion fun p => badFor p.1 p.2 :=
      fun f _ => hno f
    exact (Finset.card_le_card hsub).not_gt hunion_lt
  obtain ⟨f, hf⟩ := hex_good
  refine ⟨graphOfPairs f, arrowsPath_of_disjoint_edge (graphOfPairs f) ?_,
    card_edgeSet_graphOfPairs_le f⟩
  intro X Y hXY hX hY
  have hp : (X, Y) ∈ goodPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY, hX, hY⟩
  have hnotbad : f ∉ badFor X Y := fun hb => hf (Finset.mem_biUnion.mpr ⟨(X, Y), hp, hb⟩)
  simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotbad
  obtain ⟨i, hi⟩ := hnotbad
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hi
  have hne : (f i).1 ≠ (f i).2 := fun heq => Finset.disjoint_left.mp hXY h1 (heq ▸ h2)
  refine ⟨(f i).1, h1, (f i).2, h2, ?_⟩
  rw [graphOfPairs, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨i, rfl⟩, hne⟩

end PrivateHelpers

/--
Resolved false: Beck proved `r̂(P_n) ≤ c n` for an absolute constant `c`, as the source records
right after the problem, so `r̂(P_n)/n` stays bounded. Source: Y. Kohayakawa (with V. Rödl and E.
Tengan), in Combinatorics, Probability and Computing, Oberwolfach Reports 3 (2006), no. 48, p. 2914,
Problem 1, DOI 10.4171/OWR/2006/48; resolution: J. Beck, On size Ramsey number of paths, trees, and
circuits. I, J. Graph Theory 7 (1983), 115-129, https://doi.org/10.1002/jgt.3190070115, as quoted
in the source (p. 2914): Beck proved r̂(P_n) ≤ c n for an absolute constant c; explicit linear-size
Ramsey graphs for paths are due to N. Alon and F. R. K. Chung, Explicit construction of linear
sized tolerant networks, Discrete Mathematics 72 (1988), 15–19,
https://doi.org/10.1016/0012-365X(88)90189-6.
-/
public theorem sizeRamseyPathSuperlinear_refuted : ¬ sizeRamseyPathSuperlinear := by
  intro h
  have h2760 := h 2760
  rw [Filter.eventually_atTop] at h2760
  obtain ⟨N₀, hN₀⟩ := h2760
  let n := max N₀ 1
  obtain ⟨G, hGarr, hGcard⟩ := exists_linear_ramsey_path n (le_max_right N₀ 1)
  have hlt := hN₀ n (le_max_left N₀ 1) (11 * n) G hGarr
  have hle : (G.edgeSet.ncard : ℝ) ≤ 2760 * (n : ℝ) := by exact_mod_cast hGcard
  linarith

/--
Resolved true: Beck's bound `r̂(P_n) ≤ c n`, recorded in the source right after the problem, gives
`r̂(P_n)/n² ≤ c / n → 0`. Source: Y. Kohayakawa (with V. Rödl and E. Tengan), in Combinatorics,
Probability and Computing, Oberwolfach Reports 3 (2006), no. 48, p. 2914, Problem 1, DOI
10.4171/OWR/2006/48; resolution: J. Beck, On size Ramsey number of paths, trees, and circuits. I,
J. Graph Theory 7 (1983), 115-129, https://doi.org/10.1002/jgt.3190070115, as quoted in the source
(p. 2914): Beck proved r̂(P_n) ≤ c n for an absolute constant c; explicit linear-size Ramsey graphs
for paths are due to N. Alon and F. R. K. Chung, Explicit construction of linear sized tolerant
networks, Discrete Mathematics 72 (1988), 15–19, https://doi.org/10.1016/0012-365X(88)90189-6.
-/
public theorem sizeRamseyPathSubquadratic_holds : sizeRamseyPathSubquadratic := by
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2760 / ε)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  obtain ⟨G, hGarr, hGcard⟩ := exists_linear_ramsey_path n hn1
  refine ⟨11 * n, G, hGarr, ?_⟩
  have hle1 : (G.edgeSet.ncard : ℝ) ≤ 2760 * (n : ℝ) := by exact_mod_cast hGcard
  have hdiv : 2760 / ε ≤ (n : ℝ) := by
    have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left N₀ 1) hn)
    linarith
  have h2760 : (2760 : ℝ) ≤ ε * (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hdiv
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle2 : 2760 * (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by nlinarith
  exact hle1.trans hle2

end MathlibExt.GraphTheory.PathSizeRamseyLinearOWR1386Problem007Wanted
