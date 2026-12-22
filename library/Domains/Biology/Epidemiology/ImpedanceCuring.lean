/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.Impedance
public import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# Impedance-based dynamic curing of SIS epidemics on networks

In the networked SIS model of Yi, Shan, Wang, Paré and Johansson, a contact network has symmetric
edge weights `w u v ∈ [0, 1]`; a susceptible node `v` becomes infected at rate
`∑_{u ∈ I(t)} w u v`, and a controller cures each infected node `u` at a rate `ρ u(t) ≥ 0` with
`∑_u ρ u(t) ≤ r`. Curing along a crusade of small width keeps the cut `c(I(t))`, which is the
total infection rate of the susceptible nodes, small. This module states the model's quantities,
the bound of Lemma 2 of the source on the cut during a curing segment, and the `γ`-fair crusades
and the `γ`-fair impedance of Section 2.1, on top of the cuts, crusades and impedance of
`MathlibExt.Combinatorics.Graph.Impedance`.

## Main definitions

* `ContactNetwork`, with `degree`, `maxDegree`, `infectionRate` and `IsCuringAllocation`.
* `IsFairCrusade`: `γ`-fair crusades with respect to demographic groups and checkpoints.
* `fairOrderings`, `fairImpedance`: the `γ`-fair impedance, in `WithTop ℝ`.

## Main results

* `sum_infectionRate_eq_cut`: the infection rates of the susceptible nodes add up to `c(I)`.
* `cut_union_le`, `cut_union_le_maxDegree`: `c(C ∪ D) ≤ c(C) + c(D) ≤ c(C) + d_max |D|`.
* `cut_le_half_budget`: Lemma 2 of the source: for `α, L > 0`, `c(I) ≤ r / 2` when
  `α 𝒲 L ≤ r`, `c(B) ≤ r / (2 α L)`, `C ⊆ I` is a bag of a sequence of width at most
  `(α / 4) L δ(B)`, and `|I \ C| < r / (8 d_max)`.
* `fairImpedance_le_width`, `exists_isFairCrusade_width_eq`, `impedance_le_fairImpedance`,
  `fairImpedance_nil`, `fairImpedance_anti`: the fair impedance is the least width of a fair
  crusade when there is one, at least the impedance, equal to it without checkpoints, and
  antitone in `γ`.

The `O(log² k)` approximation of the impedance by recursive balanced cuts (Theorem 2 of the
source) is `MathlibExt.Combinatorics.Graph.Impedance.width_order_le_log_sq`, relative to the
guarantee of the balanced-cut step. Not formalized: the stochastic SIS process and the expected
extinction time of Theorem 1, running times, and the fair approximation algorithms of Theorems 3
and 4 (tree embeddings and dynamic programming). The fairness inequality keeps the source's
`+ 1` (Eq. (2)) and constrains the sets `Sᵢ` for `i < s`, as there.

## References

* Y. Yi, L. Shan, S. Wang, P. E. Paré and K. H. Johansson, *Dynamic Curing and Network Design in
  SIS Epidemic Processes*, arXiv:2211.06028, Section 2.1 (degrees, crusades, `γ`-fair crusades
  (Eq. (2)) and Definition 6), Section 2.2 (the epidemic model) and Section 4.1 (Lemma 2).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ImpedanceCuring

open Finset MathlibExt.Combinatorics.Graph.Impedance

/-- A **contact network** on the nodes `V`: symmetric edge weights `w u v = w v u` with
`0 ≤ w u v ≤ 1`. In the networked SIS process, an infected node `u` infects a susceptible node
`v` at rate `w u v`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1 and §2.2. -/
structure ContactNetwork (V : Type*) where
  /-- The weight `w u v` of the edge between `u` and `v`. -/
  w : V → V → ℝ
  /-- The edge weights are symmetric. -/
  symm : ∀ u v, w u v = w v u
  /-- The edge weights are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ w u v
  /-- The edge weights are at most `1`. -/
  le_one : ∀ u v, w u v ≤ 1

namespace ContactNetwork

variable {V : Type*} [Fintype V] (N : ContactNetwork V)

/-- The weighted degree `d_u = ∑_v w u v` of the node `u`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1. -/
def degree (u : V) : ℝ :=
  ∑ v, N.w u v

/-- The maximum degree `d_max = max_u d_u` of a network on a nonempty set of nodes.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1. -/
def maxDegree [Nonempty V] : ℝ :=
  univ.sup' univ_nonempty N.degree

/-- The rate `∑_{u ∈ I} w u v` at which the susceptible node `v` becomes infected when `I` is the
set of infected nodes.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.2. -/
def infectionRate (I : Finset V) (v : V) : ℝ :=
  ∑ u ∈ I, N.w u v

/-- A **curing allocation** within the budget `r`: curing rates `ρ u ≥ 0` with
`∑_u ρ u ≤ r`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.2. -/
def IsCuringAllocation (r : ℝ) (ρ : V → ℝ) : Prop :=
  (∀ u, 0 ≤ ρ u) ∧ ∑ u, ρ u ≤ r

theorem degree_nonneg (u : V) : 0 ≤ N.degree u :=
  sum_nonneg fun _ _ => N.nonneg _ _

theorem degree_le_maxDegree [Nonempty V] (u : V) : N.degree u ≤ N.maxDegree :=
  le_sup' N.degree (mem_univ u)

theorem maxDegree_nonneg [Nonempty V] : 0 ≤ N.maxDegree :=
  (N.degree_nonneg (Classical.arbitrary V)).trans (N.degree_le_maxDegree _)

variable [DecidableEq V]

/-- **The infection pressure is the cut.** When `I` is the set of infected nodes, the infection
rates of the susceptible nodes `v ∉ I` add up to the cut: `∑_{v ∉ I} ∑_{u ∈ I} w u v = c(I)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.2 and Definition 1. -/
theorem sum_infectionRate_eq_cut (I : Finset V) :
    ∑ v ∈ Iᶜ, N.infectionRate I v = cut N.w I := by
  unfold infectionRate cut
  exact sum_comm

/-- The cut of a bag `D` is at most the sum `∑_{u ∈ D} d_u` of the degrees of its nodes.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, proof of Lemma 2 (§4.1). -/
theorem cut_le_sum_degree (D : Finset V) : cut N.w D ≤ ∑ u ∈ D, N.degree u :=
  sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => N.nonneg _ _

/-- **Cuts are subadditive:** `c(C ∪ D) ≤ c(C) + c(D)` for bags `C` and `D`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, proof of Lemma 2 (§4.1). -/
theorem cut_union_le (C D : Finset V) : cut N.w (C ∪ D) ≤ cut N.w C + cut N.w D := by
  unfold cut
  have hf : ∀ u, 0 ≤ ∑ v ∈ (C ∪ D)ᶜ, N.w u v := fun _ => sum_nonneg fun _ _ => N.nonneg _ _
  calc ∑ u ∈ C ∪ D, ∑ v ∈ (C ∪ D)ᶜ, N.w u v
      ≤ ∑ u ∈ C, ∑ v ∈ (C ∪ D)ᶜ, N.w u v + ∑ u ∈ D, ∑ v ∈ (C ∪ D)ᶜ, N.w u v := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun u _ => hf u)
    _ ≤ _ := by
        refine add_le_add (sum_le_sum fun u _ => ?_) (sum_le_sum fun u _ => ?_)
        · exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 subset_union_left)
            fun _ _ _ => N.nonneg _ _
        · exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 subset_union_right)
            fun _ _ _ => N.nonneg _ _

/-- **Adding a few infected nodes.** For bags `C` and `D` of a network on a nonempty set of
nodes, `c(C ∪ D) ≤ c(C) + d_max * |D|`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, proof of Lemma 2 (§4.1). -/
theorem cut_union_le_maxDegree [Nonempty V] (C D : Finset V) :
    cut N.w (C ∪ D) ≤ cut N.w C + N.maxDegree * D.card := by
  refine (N.cut_union_le C D).trans (add_le_add le_rfl ((N.cut_le_sum_degree D).trans ?_))
  calc ∑ u ∈ D, N.degree u ≤ ∑ _u ∈ D, N.maxDegree := sum_le_sum fun u _ => N.degree_le_maxDegree u
    _ = N.maxDegree * D.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The cut stays below half the budget during a curing segment** (Yi, Shan, Wang, Paré and
Johansson, Lemma 2). Let `N` be a network on a nonempty set of nodes, `α > 0`, `L > 0` (the source
takes `L = log₂² n` for a network on `n` nodes), and `r` a curing budget with `α 𝒲 L ≤ r` for the
cutwidth `𝒲`. Let `B` be a bag with `c(B) ≤ r / (2 α L)`, let `p` be a sequence of bags (in the
source, the crusade from `B` to `∅` that the segment follows) of width `z(p) ≤ (α / 4) L δ(B)`,
let `C` be a bag of `p`, and let `I ⊇ C` be a set of infected nodes with
`|I \ C| < r / (8 d_max)`. Then `c(I) ≤ r / 2`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, Lemma 2 and its proof (§4.1). -/
theorem cut_le_half_budget [Nonempty V] {α L r : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hr : α * cutwidth N.w * L ≤ r) {B C I : Finset V} {p : List (Finset V)}
    (hz : width N.w p ≤ α / 4 * L * impedance N.w B)
    (hB : cut N.w B ≤ r / (2 * α * L)) (hC : C ∈ p) (hCI : C ⊆ I)
    (hD : ((I \ C).card : ℝ) < r / (8 * N.maxDegree)) : cut N.w I ≤ r / 2 := by
  have hW : 0 ≤ cutwidth N.w := impedance_nonneg N.w univ
  have hdpos : 0 < N.maxDegree := by
    rcases N.maxDegree_nonneg.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, div_zero] at hD
      exact absurd hD (not_lt.2 (Nat.cast_nonneg _))
  have hD' : N.maxDegree * (I \ C).card ≤ r / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hD
    nlinarith
  have hC' : cut N.w C ≤ α / 4 * L * (cutwidth N.w + cut N.w B) :=
    ((cut_le_width N.w hC).trans hz).trans (mul_le_mul_of_nonneg_left
      (impedance_le_cutwidth_add_cut N.nonneg B) (by positivity))
  have hrB : α / 4 * L * (r / (2 * α * L)) = r / 8 := by
    field_simp
    ring
  have hC'' : cut N.w C ≤ 3 * r / 8 := by
    have := mul_le_mul_of_nonneg_left hB (show 0 ≤ α / 4 * L by positivity)
    nlinarith
  rw [← union_sdiff_of_subset hCI]
  linarith [N.cut_union_le_maxDegree C (I \ C)]

end ContactNetwork

/-! ### Fair crusades -/

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- A **`γ`-fair crusade** with respect to the demographic groups `V_h = {v | g v = h}` and the
checkpoints `τ = [τ₁, …, τₛ]`: the sequence of bags `p = [p₀, …, pₖ]` has
`0 < τ₁ < ⋯ < τₛ < k`, and for `τ₀ = 0`, every `i < s` and every group `h`, the set
`Sᵢ = p_{τᵢ} \ p_{τᵢ₊₁}` satisfies `|Sᵢ ∩ V_h| < γ * (|p₀ ∩ V_h| / |p₀|) * |Sᵢ| + 1`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Eq. (2). -/
def IsFairCrusade (g : V → ι) (γ : ℝ) (τ : List ℕ) (p : List (Finset V)) : Prop :=
  (0 :: τ).IsChain (· < ·) ∧ (∀ t ∈ τ, t + 1 < p.length) ∧
    ∀ ab ∈ (0 :: τ).zip τ, ∀ h : ι,
      (((p.getD ab.1 ∅ \ p.getD ab.2 ∅).filter (g · = h)).card : ℝ) <
        γ * (((p.headD ∅).filter (g · = h)).card / (p.headD ∅).card) *
          (p.getD ab.1 ∅ \ p.getD ab.2 ∅).card + 1

/-- For groups `g` and checkpoints `τ`, a `γ`-fair crusade is `γ'`-fair for every `γ' ≥ γ`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Eq. (2). -/
theorem IsFairCrusade.mono {g : V → ι} {γ γ' : ℝ} (hγ : γ ≤ γ') {τ : List ℕ}
    {p : List (Finset V)} (hp : IsFairCrusade g γ τ p) : IsFairCrusade g γ' τ p := by
  refine ⟨hp.1, hp.2.1, fun ab hab h => (hp.2.2 ab hab h).trans_le ?_⟩
  gcongr

section FairImpedance

variable [Fintype V]

/-- The orderings `l` of the bag `A` whose crusade `crusadeOf l` is `γ`-fair with respect to the
groups `g` and the checkpoints `τ`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definition 6. -/
noncomputable def fairOrderings (g : V → ι) (γ : ℝ) (τ : List ℕ) (A : Finset V) :
    Finset (List V) :=
  @Finset.filter _ (fun l => IsFairCrusade g γ τ (crusadeOf l)) (Classical.decPred _)
    (orderings A)

/-- The **`γ`-fair impedance** `δ_{γ,τ}(A)` of the bag `A` (in `WithTop ℝ`): the least width of
`crusadeOf l` over the orderings `l` of `A` whose crusade `crusadeOf l` is `γ`-fair with respect
to the groups `g` and the checkpoints `τ`, and `⊤` when there is none.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definition 6. -/
noncomputable def fairImpedance (N : ContactNetwork V) (g : V → ι) (γ : ℝ) (τ : List ℕ)
    (A : Finset V) : WithTop ℝ :=
  (fairOrderings g γ τ A).inf fun l => ((width N.w (crusadeOf l) : ℝ) : WithTop ℝ)

variable (N : ContactNetwork V) (g : V → ι) (γ : ℝ) (τ : List ℕ)

omit [Fintype V] in
theorem mem_fairOrderings {A : Finset V} {l : List V} :
    l ∈ fairOrderings g γ τ A ↔ l ∈ orderings A ∧ IsFairCrusade g γ τ (crusadeOf l) := by
  classical
  unfold fairOrderings
  convert mem_filter

/-- **The fair impedance is at most the width of every fair crusade.** For a network `N`, groups
`g`, a factor `γ` and checkpoints `τ`, every crusade `p` from `A` to `∅` that is `γ`-fair has
`δ_{γ,τ}(A) ≤ z(p)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definition 6. -/
theorem fairImpedance_le_width {A : Finset V} {p : List (Finset V)} (hp : IsCrusade A ∅ p)
    (hf : IsFairCrusade g γ τ p) :
    fairImpedance N g γ τ A ≤ ((width N.w p : ℝ) : WithTop ℝ) := by
  obtain ⟨l, hl, hlA, rfl⟩ := isCrusade_iff.1 hp
  exact inf_le ((mem_fairOrderings g γ τ).2 ⟨mem_orderings.2 ⟨hl, hlA⟩, hf⟩)

/-- **Fairness can only raise the impedance.** For a network `N`, groups `g`, a factor `γ`,
checkpoints `τ` and a bag `A`, `δ(A) ≤ δ_{γ,τ}(A)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definitions 5 and 6. -/
theorem impedance_le_fairImpedance (A : Finset V) :
    ((impedance N.w A : ℝ) : WithTop ℝ) ≤ fairImpedance N g γ τ A := by
  refine Finset.le_inf fun l hl => WithTop.coe_le_coe.2 (impedance_le_width N.w (A := A) ?_)
  obtain ⟨hn, hlA⟩ := mem_orderings.1 ((mem_fairOrderings g γ τ).1 hl).1
  exact hlA ▸ isCrusade_crusadeOf hn

/-- **An optimal fair crusade exists.** For a network `N`, groups `g`, a factor `γ` and
checkpoints `τ`, if some `γ`-fair crusade goes from `A` to `∅`, then some `γ`-fair crusade `p`
from `A` to `∅` has width `z(p) = δ_{γ,τ}(A)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definition 6. -/
theorem exists_isFairCrusade_width_eq {A : Finset V}
    (h : ∃ p, IsCrusade A ∅ p ∧ IsFairCrusade g γ τ p) :
    ∃ p, IsCrusade A ∅ p ∧ IsFairCrusade g γ τ p ∧
      ((width N.w p : ℝ) : WithTop ℝ) = fairImpedance N g γ τ A := by
  obtain ⟨p, hp, hf⟩ := h
  obtain ⟨l, hl, hlA, rfl⟩ := isCrusade_iff.1 hp
  have hne : (fairOrderings g γ τ A).Nonempty :=
    ⟨l, (mem_fairOrderings g γ τ).2 ⟨mem_orderings.2 ⟨hl, hlA⟩, hf⟩⟩
  obtain ⟨l', hl', he⟩ := exists_mem_eq_inf' hne fun l => width N.w (crusadeOf l)
  obtain ⟨hmem, hf'⟩ := (mem_fairOrderings g γ τ).1 hl'
  obtain ⟨hn', hlA'⟩ := mem_orderings.1 hmem
  refine ⟨crusadeOf l', hlA' ▸ isCrusade_crusadeOf hn', hf', ?_⟩
  rw [fairImpedance, ← he, coe_inf']
  rfl

/-- **No checkpoints, no constraint.** For a network `N`, groups `g`, a factor `γ` and a bag
`A`, the fair impedance without checkpoints is the impedance: `δ_{γ,[]}(A) = δ(A)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Definitions 5 and 6. -/
theorem fairImpedance_nil (A : Finset V) :
    fairImpedance N g γ [] A = ((impedance N.w A : ℝ) : WithTop ℝ) := by
  have hall : fairOrderings g γ [] A = orderings A := by
    ext l
    rw [mem_fairOrderings]
    exact ⟨fun h => h.1, fun h => ⟨h, List.isChain_singleton _, by simp, by simp⟩⟩
  rw [fairImpedance, hall, impedance, coe_inf']
  rfl

/-- **More slack, lower fair impedance.** For a network `N`, groups `g`, checkpoints `τ`, a bag
`A` and factors `γ ≤ γ'`, `δ_{γ',τ}(A) ≤ δ_{γ,τ}(A)`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.1, Eq. (2) and Definition 6. -/
theorem fairImpedance_anti {γ γ' : ℝ} (hγ : γ ≤ γ') (A : Finset V) :
    fairImpedance N g γ' τ A ≤ fairImpedance N g γ τ A :=
  inf_mono fun _ hl => (mem_fairOrderings g γ' τ).2
    ⟨((mem_fairOrderings g γ τ).1 hl).1, ((mem_fairOrderings g γ τ).1 hl).2.mono hγ⟩

end FairImpedance

end Domains.Biology.Epidemiology.ImpedanceCuring
