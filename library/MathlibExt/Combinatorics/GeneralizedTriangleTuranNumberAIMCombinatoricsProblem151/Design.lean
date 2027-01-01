/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.CongrExclamation
import MathlibExt.Combinatorics.Matroid.LorentzianShared
public import MathlibExt.Combinatorics.SetFamily.UniformHypergraph

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

/-- **Generalized triangle $\mathcal{T}_r$.** Let $r, n \in \mathbb{N}$ and let $G$ be a family of
subsets of $\{0, \dots, n-1\}$, typically an $r$-uniform hypergraph. Then $G$ contains a
generalized triangle $\mathcal{T}_r$ (the book $B_{r,2}$) when there are edges
$D_1, D_2, D_3 \in G$, not necessarily distinct, with $|D_1 \cap D_2| + 1 = r$,
$D_1 \triangle D_2 \subseteq D_3$ and $D_3 \cap D_1 \cap D_2 = \emptyset$. -/
def ContainsGeneralizedTriangle {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∃ D₁ ∈ G, ∃ D₂ ∈ G, ∃ D₃ ∈ G,
    (D₁ ∩ D₂).card + 1 = r ∧ symmDiff D₁ D₂ ⊆ D₃ ∧ Disjoint D₃ (D₁ ∩ D₂)

/-- **Turán number of the generalized triangle.** For $r, n \in \mathbb{N}$, the Turán number
$\mathrm{ex}(n, \mathcal{T}_r)$ is the largest number of edges of an $r$-uniform hypergraph on the
vertex set $\{0, \dots, n-1\}$ that contains no generalized triangle $\mathcal{T}_r$. -/
noncomputable def generalizedTriangleTuranNumber (r n : ℕ) : ℕ :=
  sSup {m | ∃ G : Finset (Finset (Fin n)),
    SetFamily.IsUniform G r ∧ ¬ ContainsGeneralizedTriangle r G ∧ G.card = m}

/-- **Steiner system $S(t, r, m)$.** Let $t, r, m \in \mathbb{N}$ and let $D$ be a family of
subsets of $\{0, \dots, m-1\}$. Then $D$ is a Steiner system $S(t, r, m)$ when every block of $D$
has exactly $r$ elements and every $t$-element subset of $\{0, \dots, m-1\}$ is contained in
exactly one block of $D$. -/
def IsSteinerSystem (t r m : ℕ) (D : Finset (Finset (Fin m))) : Prop :=
  SetFamily.IsUniform D r ∧ ∀ T : Finset (Fin m), T.card = t → ∃! B, B ∈ D ∧ T ⊆ B

/-- **Blow-up of a hypergraph along a map.** Let $D$ be a family of subsets of
$\{0, \dots, m-1\}$, let $r \in \mathbb{N}$ and let $\varphi : \{0, \dots, n-1\} \to
\{0, \dots, m-1\}$. The $r$-uniform blow-up of $D$ along $\varphi$ is the family of $r$-element
subsets $e \subseteq \{0, \dots, n-1\}$ such that $\varphi$ is injective on $e$ and the image
$\varphi(e)$ is a block of $D$. -/
def blowUp {n m : ℕ} (D : Finset (Finset (Fin m))) (r : ℕ) (φ : Fin n → Fin m) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter fun e => (e.image φ).card = r ∧ e.image φ ∈ D

/-- **Largest blow-up of a hypergraph.** Let $D$ be a family of subsets of $\{0, \dots, m-1\}$
and let $r, n \in \mathbb{N}$. The largest blow-up size of $D$ is the maximum, over all maps
$\varphi : \{0, \dots, n-1\} \to \{0, \dots, m-1\}$, of the number of edges of the $r$-uniform
blow-up of $D$ along $\varphi$; it is $0$ when there is no such map. -/
def maxBlowUpSize {m : ℕ} (D : Finset (Finset (Fin m))) (r n : ℕ) : ℕ :=
  Finset.univ.sup fun φ : Fin n → Fin m => (blowUp D r φ).card

/-- **Turán number of $\mathcal{T}_5$ via blow-ups of $S(4, 5, 11)$.** There exist a Steiner system
$D$ of type $S(4, 5, 11)$ on $\{0, \dots, 10\}$ and an $n_0 \in \mathbb{N}$ such that for every
$n \ge n_0$, the Turán number $\mathrm{ex}(n, \mathcal{T}_5)$ of the generalized triangle
$\mathcal{T}_5$ (the book $B_{5,2}$) equals the largest number of edges of a $5$-uniform blow-up
of $D$ along a map $\{0, \dots, n-1\} \to \{0, \dots, 10\}$.

Source: AimPL Problem 2.1 (Hypergraph Turán problem), case `k = 5`. -/
def generalizedTriangleFiveTuranNumber : Prop :=
  ∃ D : Finset (Finset (Fin 11)), IsSteinerSystem 4 5 11 D ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, generalizedTriangleTuranNumber 5 n = maxBlowUpSize D 5 n

namespace FiveTriangle

open Finset

variable {α : Type*} [DecidableEq α]

/-- Five-sets in `s` in which a four-set determines at most one block. -/
def Packing (s : Finset α) (D : Finset (Finset α)) : Prop :=
  (∀ B ∈ D, B ⊆ s ∧ B.card = 5) ∧
    ∀ B ∈ D, ∀ C ∈ D, ∀ T : Finset α, T.card = 4 → T ⊆ B → T ⊆ C → B = C

/-- The sum of the block monomials. -/
noncomputable def weight (D : Finset (Finset α)) (x : α → ℝ) : ℝ :=
  ∑ B ∈ D, ∏ i ∈ B, x i

/-- The four-sets occurring in blocks. -/
def faces (D : Finset (Finset α)) := D.biUnion (powersetCard 4)

variable {m n : ℕ}

/-- Sizes of the parts of a coloring. -/
def sizes (φ : Fin n → Fin m) (i : Fin m) := (univ.filter fun j => φ j = i).card

/-- The part sizes sum to the number of vertices, by
`Finset.sum_card_fiberwise_eq_card_filter` applied to both full sets. -/
lemma sum_sizes (φ : Fin n → Fin m) : ∑ i, sizes φ i = n := by
  simpa [sizes] using sum_card_fiberwise_eq_card_filter univ univ φ

private lemma realize (x : Fin m → ℕ) (hx : ∑ i, x i = n) : ∃ φ : Fin n → Fin m, sizes φ = x := by
  let e : Fin n ≃ Σ i, Fin (x i) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hx])
  refine ⟨fun j => (e j).1, ?_⟩
  funext i
  unfold sizes
  change (univ.filter fun j => (e j).1 = i).card = x i
  have h : (univ.filter fun j => (e j).1 = i) =
      univ.image (fun k : Fin (x i) => e.symm ⟨i, k⟩) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, Equiv.symm_apply_eq]
    generalize e j = v
    rcases v with ⟨k, a⟩
    constructor
    · rintro rfl
      exact ⟨a, rfl⟩
    · rintro ⟨b, hb⟩
      exact (congrArg Sigma.fst hb).symm
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro k l he
  simpa using e.symm.injective he

/-- Natural block weight for counting blow-ups. -/
def count (D : Finset (Finset (Fin m))) (x : Fin m → ℕ) : ℕ := ∑ B ∈ D, ∏ i ∈ B, x i

open MathlibExt.Combinatorics.LorentzianToolboxWanted in
/-- For a `k`-uniform template, the size of a blow-up is the block weight of the fiber sizes.
This specializes `LorentzianToolboxWanted.prod_fiber_sums` to unit weights in each fiber. -/
lemma card_blowUp {k : ℕ} {D : Finset (Finset (Fin m))} (hd : SetFamily.IsUniform D k)
    (φ : Fin n → Fin m) : (blowUp D k φ).card = count D (sizes φ) := by
  rw [card_eq_sum_card_fiberwise (f := fun T => T.image φ) (t := D)
    (fun T ht => (mem_filter.mp ht).2.2)]
  refine sum_congr rfl fun B hb => ?_
  have h : (blowUp D k φ).filter (fun T => T.image φ = B) =
      (selections univ φ).filter (fun T => T.image φ = B) := by
    ext T
    simp only [blowUp, mem_filter, mem_powersetCard, subset_univ, true_and, mem_selections]
    apply and_congr_left
    intro he
    rw [he, hd B hb, ← card_image_iff, he, hd B hb]
    simp [hb, eq_comm]
  rw [h]
  have hs := prod_fiber_sums univ φ B (fun _ => (1 : ℕ))
  simp only [prod_const_one, sum_const, smul_eq_mul, mul_one] at hs
  unfold sizes
  convert hs.symm using 1 <;> congr!

lemma count_le_max {D : Finset (Finset (Fin m))} (hd : SetFamily.IsUniform D 5)
    (x : Fin m → ℕ) (hx : ∑ i, x i = n) : count D x ≤ maxBlowUpSize D 5 n := by
  obtain ⟨φ, rfl⟩ := realize x hx
  rw [← card_blowUp hd]
  exact le_sup (f := fun φ => (blowUp D 5 φ).card) (mem_univ φ)

variable {D : Finset (Finset (Fin 11))}

/-- In an `S(4,5,11)`, double counting four-set extensions of a set `T` with at most four
points relates the number of blocks through `T` to the number of all its four-set extensions. -/
lemma incidence (hd : IsSteinerSystem 4 5 11 D) (T : Finset (Fin 11)) (ht : T.card ≤ 4) :
    (D.filter (T ⊆ ·)).card * (5 - T.card).choose (4 - T.card) =
      (11 - T.card).choose (4 - T.card) := by
  let S := (univ.powersetCard 4).filter (T ⊆ ·)
  have hS : S.card = (11 - T.card).choose (4 - T.card) := by
    unfold S
    rw [card_filter_powersetCard_subset T univ 4 (subset_univ T) ht, card_univ, Fintype.card_fin]
  rw [← hS, ← Nat.mul_one S.card]
  apply card_mul_eq_card_mul (fun B U => U ⊆ B)
  · intro B hb
    obtain ⟨hb, htb⟩ := mem_filter.mp hb
    have he : S.filter (· ⊆ B) = (B.powersetCard 4).filter (T ⊆ ·) := by
      ext U
      simp [S, mem_powersetCard, and_assoc, and_comm, and_left_comm]
    change (S.filter (· ⊆ B)).card = _
    rw [he, card_filter_powersetCard_subset _ _ _ htb ht, hd.1 B hb]
  · intro U hu
    obtain ⟨hu, htu⟩ := mem_filter.mp hu
    obtain ⟨B, ⟨hb, hub⟩, he⟩ := hd.2 U (mem_powersetCard.mp hu).2
    apply card_eq_one.mpr
    refine ⟨B, ?_⟩
    ext C
    change C ∈ (D.filter (T ⊆ ·)).filter (U ⊆ ·) ↔ _
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => he C ⟨h.1.1, h.2⟩, by rintro rfl; exact ⟨⟨hb, htu.trans hub⟩, hub⟩⟩

lemma card_design (hd : IsSteinerSystem 4 5 11 D) : D.card = 66 := by
  have he := incidence hd ∅ (by simp)
  norm_num [Nat.choose] at he
  omega

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
