/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.AffineInvariantPolynomialSpaces
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bellman closedness and moments for finite families of continuous `h_i` (`γ ≠ 0`, `|γ| ≠ 1`)

A finite family of functions `h_i : ℝ → ℝ` gives the statistics `s_i(μ) = E_μ[h_i(Z)]` of a
finitely supported probability law `μ`, represented by its weights `μ : ℝ →₀ ℝ`. The family is
Bellman closed for the discount `γ` (`IsBellmanClosed`) when, for every reward `r`, the statistics
of the law of `r + γ Z` depend only on the statistics of the law of `Z`.

`isBellmanClosed_iff`: with `W` the span of the constant `1` and the `h_i`,
1. the family is Bellman closed if and only if `z ↦ h_i (r + γ z)` lies in `W` for every `i` and
   `r`;
2. when the `h_i` are continuous, `γ ≠ 0` and `|γ| ≠ 1`, this holds if and only if `W` is the space
   of polynomial functions of degree less than `dim W`
   (`Real.mem_iff_polynomial_of_affine_stable`).

So, for continuous `h_i`, `γ ≠ 0` and `|γ| ≠ 1`, Bellman-closed statistics of expectation type and
the first `dim W - 1` moments determine each other through affine maps. Item 2 is a form of
Theorem 4.3 of Rowland et al. (see the references), here for continuous `h_i`, `γ ≠ 0`, `|γ| ≠ 1`
and finitely supported laws; the notion of Bellman closedness is adapted from their Definition 4.1.
`MathlibExt.Probability.MarkovChain.RewardMomentRecursion` proves the converse kind of statement
for Markov chains: the moments of the total reward satisfy a recursion.

For the first part, if `g = h_i (r + γ ·)` is not in `W`, a finitely supported signed measure `ν`
annihilates `1` and every `h_j` but not `g` (`mem_span_of_iInf_ker_le_ker`); its positive and
negative parts, normalized, are two probability laws with the same statistics whose images under
`z ↦ r + γ z` have different expectations of `h_i`.

## References

* M. Rowland, R. Dadashi, S. Kumar, R. Munos, M. G. Bellemare and W. Dabney, *Statistics and
  Samples in Distributional Reinforcement Learning*, International Conference on Machine Learning,
  PMLR 97, 2019, Definition 4.1 and Theorem 4.3 in Section 4.1 (not read; unverified).
-/

@[expose] public section

open Polynomial

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Bellman-closed statistics.** Let $\gamma$ be a real number and let
$h_i : \mathbb{R} \to \mathbb{R}$, for $i$ in an index set $I$, be functions. For a probability law
$\mu$ on $\mathbb{R}$ with finite support, given by weights $\mu(z) \ge 0$ summing to $1$, the
statistics of $\mu$ are the expectations $s_i(\mu) = \sum_z \mu(z) h_i(z)$. The family is Bellman
closed for the discount $\gamma$ when any two such laws $\mu$ and $\mu'$ with $s_i(\mu) = s_i(\mu')$
for every $i$ satisfy $\sum_z \mu(z) h_i(r + \gamma z) = \sum_z \mu'(z) h_i(r + \gamma z)$ for every
real reward $r$ and every $i$. That is, the statistics of the law of $r + \gamma Z$ are determined
by those of the law of $Z$.

Source: M. Rowland, R. Dadashi, S. Kumar, R. Munos, M. G. Bellemare and W. Dabney, *Statistics and
Samples in Distributional Reinforcement Learning*, International Conference on Machine Learning,
PMLR 97, 2019, Definition 4.1 in Section 4.1 (not read; unverified); adapted: here the laws have
finite support and are given by their weights. -/
def IsBellmanClosed {ι : Type*} (γ : ℝ) (h : ι → ℝ → ℝ) : Prop :=
  ∀ μ μ' : ℝ →₀ ℝ, (∀ z, 0 ≤ μ z) → (μ.sum fun _ w ↦ w) = 1 → (∀ z, 0 ≤ μ' z) →
    (μ'.sum fun _ w ↦ w) = 1 →
    (∀ i, (μ.sum fun z w ↦ w * h i z) = μ'.sum fun z w ↦ w * h i z) →
    ∀ (r : ℝ) (i : ι),
      (μ.sum fun z w ↦ w * h i (r + γ * z)) = μ'.sum fun z w ↦ w * h i (r + γ * z)

/- The expectation `φ ↦ ∑_z μ(z) φ(z)` as a linear functional. -/
private noncomputable def expectation (μ : ℝ →₀ ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z ∈ μ.support, μ z • LinearMap.proj z

/- The expectation in the form used in the definition. -/
private lemma expectation_apply (μ : ℝ →₀ ℝ) (φ : ℝ → ℝ) :
    expectation μ φ = μ.sum fun z w ↦ w * φ z := by
  simp [expectation, Finsupp.sum, LinearMap.sum_apply]

/- A signed measure that annihilates `1` and every `h_j` annihilates every `h_i (r + γ ·)` when
the family is Bellman closed. -/
private lemma sum_eq_zero_of_isBellmanClosed {ι : Type*} {γ : ℝ} {h : ι → ℝ → ℝ}
    (hc : IsBellmanClosed γ h) (r : ℝ) (i : ι) (ν : ℝ →₀ ℝ) (h1 : (ν.sum fun _ w ↦ w) = 0)
    (hj : ∀ j, (ν.sum fun z w ↦ w * h j z) = 0) :
    (ν.sum fun z w ↦ w * h i (r + γ * z)) = 0 := by
  set c := ν.sum fun _ w ↦ max w 0
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun z _ ↦ le_max_right _ _
  rcases hc0.eq_or_lt with hc0 | hcpos
  · have hpos := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ le_max_right (ν z) 0).1 hc0.symm
    have hz := (Finset.sum_eq_zero_iff_of_nonpos fun z hz ↦
      max_eq_right_iff.1 (hpos z hz)).1 h1
    exact Finset.sum_eq_zero fun z hz' ↦ by simp [hz z hz']
  let μ := Finsupp.mapRange (fun w ↦ max w 0 / c) (by simp) ν
  let μ' := Finsupp.mapRange (fun w ↦ max (-w) 0 / c) (by simp) ν
  have hdiff : ∀ φ : ℝ → ℝ, ((μ.sum fun z w ↦ w * φ z) - μ'.sum fun z w ↦ w * φ z) =
      c⁻¹ * ν.sum fun z w ↦ w * φ z := by
    intro φ
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp),
      ← Finsupp.sum_sub, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only
    rw [← sub_mul, div_sub_div_same, max_zero_sub_eq_self]
    ring
  have hμ1 : (μ.sum fun _ w ↦ w) = 1 := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hcpos.ne'
  have hμ'1 : (μ'.sum fun _ w ↦ w) = 1 := by
    have h2 := hdiff fun _ ↦ 1
    simp only [mul_one] at h2
    rw [hμ1, h1, mul_zero, sub_eq_zero] at h2
    exact h2.symm
  have hclosed := hc μ μ' (fun z ↦ div_nonneg (le_max_right _ _) hcpos.le) hμ1
    (fun z ↦ div_nonneg (le_max_right _ _) hcpos.le) hμ'1
    (fun j ↦ sub_eq_zero.1 (by rw [hdiff, hj, mul_zero])) r i
  have h3 := hdiff fun z ↦ h i (r + γ * z)
  rw [hclosed, sub_self] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (inv_ne_zero hcpos.ne')

/-- **A finite family of expectation statistics is Bellman closed for a discount $\gamma$ exactly
when every function $z \mapsto h_i(r + \gamma z)$ lies in the span $W$ of $1$ and the $h_i$; for
continuous $h_i$, $\gamma \ne 0$ and $|\gamma| \ne 1$, this holds exactly when $W$ is the space of
polynomial functions of degree less than its dimension.** Let $\gamma$ be a real number, let $I$ be
a finite index set and let $h_i : \mathbb{R} \to \mathbb{R}$, $i \in I$, be functions. Let $W$ be
the real vector space of functions spanned by the constant function $1$ and the $h_i$. For a
probability law $\mu$ on $\mathbb{R}$ with finite support, write $s_i(\mu) = \sum_z \mu(z) h_i(z)$.
Call the family Bellman closed when any two such laws $\mu$ and $\mu'$ with $s_i(\mu) = s_i(\mu')$
for every $i$ also satisfy $\sum_z \mu(z) h_i(r + \gamma z) = \sum_z \mu'(z) h_i(r + \gamma z)$ for
every real $r$ and every $i$. Then:

1. the family is Bellman closed if and only if, for every real $r$ and every $i$, the function
   $z \mapsto h_i(r + \gamma z)$ belongs to $W$;
2. if moreover every $h_i$ is continuous, $\gamma \ne 0$ and $|\gamma| \ne 1$, the family is Bellman
   closed if and only if $W$ is the space of polynomial functions of degree less than the dimension
   of $W$.

Source: item 2 is M. Rowland, R. Dadashi, S. Kumar, R. Munos, M. G. Bellemare and W. Dabney,
*Statistics and Samples in Distributional Reinforcement Learning*, International Conference on
Machine Learning, PMLR 97, 2019, Theorem 4.3 in Section 4.1 (not read; unverified), there for finite
families of expectation statistics; here for continuous functions $h_i$, a discount with
$\gamma \ne 0$ and $|\gamma| \ne 1$, and laws with finite support. Derived here: item 1. -/
theorem isBellmanClosed_iff {ι : Type*} [Finite ι] (γ : ℝ) (h : ι → ℝ → ℝ) :
    let W := Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range h))
    (IsBellmanClosed γ h ↔ ∀ (r : ℝ) (i : ι), (fun z ↦ h i (r + γ * z)) ∈ W) ∧
    ((∀ i, Continuous (h i)) → γ ≠ 0 → |γ| ≠ 1 →
      (IsBellmanClosed γ h ↔ ∀ f : ℝ → ℝ,
        f ∈ W ↔ ∃ p : ℝ[X], p.degree < Module.finrank ℝ W ∧ f = fun x ↦ p.eval x)) := by
  intro W
  -- Item 1, from the closedness to the span.
  have closed_to_mem : IsBellmanClosed γ h → ∀ (r : ℝ) (i : ι),
      (fun z ↦ h i (r + γ * z)) ∈ W := by
    intro hc r i
    classical
    let u : Option ι → ℝ → ℝ := fun o ↦ o.elim (fun _ ↦ 1) h
    let L : Option ι → (ℝ →₀ ℝ) →ₗ[ℝ] ℝ := fun o ↦ Finsupp.linearCombination ℝ (u o)
    have hker : ⨅ o, LinearMap.ker (L o) ≤
        LinearMap.ker (Finsupp.linearCombination ℝ fun z ↦ h i (r + γ * z)) := by
      intro ν hν
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, L, Finsupp.linearCombination_apply,
        smul_eq_mul] at hν ⊢
      refine sum_eq_zero_of_isBellmanClosed hc r i ν ?_ fun j ↦ hν (some j)
      simpa [u] using hν none
    let ev : ((ℝ →₀ ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
      LinearMap.pi fun z ↦ LinearMap.applyₗ (Finsupp.single z 1)
    have hev : ∀ φ : ℝ → ℝ, ev (Finsupp.linearCombination ℝ φ) = φ := by
      intro φ
      funext z
      simp [ev]
    have hmem := Submodule.mem_map_of_mem (f := ev) (mem_span_of_iInf_ker_le_ker hker)
    rw [Submodule.map_span, hev, ← Set.range_comp] at hmem
    have hrange : Set.range (ev ∘ L) = insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range h) := by
      have hu : ev ∘ L = u := funext fun o ↦ hev (u o)
      rw [hu, Option.range_eq]
      rfl
    rwa [hrange] at hmem
  -- Item 1, from the span to the closedness.
  have mem_to_closed : (∀ (r : ℝ) (i : ι), (fun z ↦ h i (r + γ * z)) ∈ W) →
      IsBellmanClosed γ h := by
    intro hmem μ μ' _ hμ1 _ hμ'1 hs r i
    have hle : W ≤ LinearMap.ker (expectation μ - expectation μ') := by
      rw [Submodule.span_le]
      rintro f (rfl | ⟨j, rfl⟩)
      · simp [expectation_apply, hμ1, hμ'1]
      · simp [expectation_apply, hs j]
    have h1 := hle (hmem r i)
    simpa [expectation_apply, sub_eq_zero] using h1
  refine ⟨⟨closed_to_mem, mem_to_closed⟩, fun hcont hγ0 hγ1 ↦ ?_⟩
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range h).insert _)
  have hcontW : ∀ f ∈ W, Continuous f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨j, rfl⟩
      · exact continuous_const
      · exact hcont j
    | zero => exact continuous_const
    | add f g _ _ hf hg => exact hf.add hg
    | smul a f _ hf => exact hf.const_smul a
  -- A polynomial of degree less than `d` stays so after an affine substitution.
  have hcomp : ∀ (p : ℝ[X]) (r : ℝ) (n : ℕ), p.degree < n →
      (p.comp (C r + C γ * X)).degree < n := by
    intro p r n hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    have hn := (natDegree_lt_iff_degree_lt hp0).2 hp
    have hq : (C r + C γ * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 ?_)
    calc (p.comp (C r + C γ * X)).natDegree ≤ p.natDegree * 1 :=
          natDegree_comp_le.trans (Nat.mul_le_mul_left _ hq)
      _ < n := by rw [mul_one]; exact hn
  constructor
  · intro hc
    have hstab : ∀ f ∈ W, ∀ r : ℝ, (fun x ↦ f (r + γ * x)) ∈ W := by
      intro f hf r
      have hle : W.map (LinearMap.funLeft ℝ ℝ fun x ↦ r + γ * x) ≤ W := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with rfl | ⟨j, rfl⟩
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact closed_to_mem hc r j
      exact hle (Submodule.mem_map_of_mem hf)
    exact Real.mem_iff_polynomial_of_affine_stable hcontW hγ0 hγ1 hstab
  · intro hW
    refine mem_to_closed fun r i ↦ ?_
    obtain ⟨p, hp, hpf⟩ := (hW (h i)).1 (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    refine (hW _).2 ⟨p.comp (C r + C γ * X), hcomp p r _ hp, ?_⟩
    funext z
    simp [hpf]

end Cslib.Algorithms.Lean.MarkovDecision
