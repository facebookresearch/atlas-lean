/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# The maximin share is at most the proportional share

Agents form a nonempty finite type `ι` and goods a finite type `γ`. Agent `i` values a good `g`
at `v i g`, a real number of any sign, and a bundle at the sum of its goods' values
(`bundleValue`). An allocation `A : γ → ι` splits the goods into one bundle per agent, empty
bundles allowed, and agent `i`'s maximin share `maximinShare v i` is the largest, over all
allocations, of the smallest value to `i` of a bundle.

`maximinShare_le_proportional_and_scaling` states that the maximin share is at most the
proportional share, the value of all goods divided by the number of agents; that multiplying one
agent's valuation by `c > 0` multiplies that agent's maximin share by `c`; and that the
valuations can be multiplied by positive factors so that every agent with a positive maximin
share gets maximin share `1`, or gets value `card ι` for all goods.

## Implementation notes

The undocumented lemmas before it are its proof, stated for reuse. Some allocation gives every
bundle at least the maximin share in agent `i`'s valuation (`exists_forall_maximinShare_le`), and
every allocation has a bundle worth at most the maximin share to `i` (`exists_le_maximinShare`).
The first, with the bundles' values summing to the value of all goods
(`sum_bundleValue_bundle`), gives `card_mul_maximinShare_le`; both give the scaling for every
`c ≥ 0` (`maximinShare_eq_mul_of_eq_mul`).

## References

* J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
  Intelligence 300 (2021), 103547; arXiv:1903.00029v3, Section 2.1.
* D. Kurokawa, A. D. Procaccia and J. Wang, *Fair enough: Guaranteeing approximate maximin
  shares*, Journal of the ACM 65(2) (2018), Article 8.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]

/-! ### The maximin share as a maximum over allocations -/

-- Some allocation gives every agent a bundle that agent `i` values at least `maximinShare v i`.
theorem exists_forall_maximinShare_le (v : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare v i ≤ bundleValue v i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue v i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

-- Every allocation gives some agent a bundle that agent `i` values at most `maximinShare v i`.
theorem exists_le_maximinShare (v : ι → γ → ℝ) (i : ι) (A : γ → ι) :
    ∃ j, bundleValue v i (bundle A j) ≤ maximinShare v i := by
  unfold maximinShare
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image fun j : ι => bundleValue v i (bundle A j))
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨j, ?_⟩
  rw [hj]
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ A)

-- With nonnegative values, maximin shares are nonnegative.
theorem maximinShare_nonneg_of_nonneg {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) (i : ι) :
    0 ≤ maximinShare v i := by
  obtain ⟨j, hj⟩ := exists_le_maximinShare v i fun _ => i
  exact (Finset.sum_nonneg fun g _ => hv i g).trans hj

-- The bundles of an allocation together hold every good once.
omit [DecidableEq γ] [Nonempty ι] in
theorem sum_bundleValue_bundle (v : ι → γ → ℝ) (i : ι) (A : γ → ι) :
    ∑ j, bundleValue v i (bundle A j) = ∑ g, v i g := by
  simp only [bundleValue, bundle]
  exact Finset.sum_fiberwise Finset.univ A (v i)

/-! ### The three statements -/

-- `n μ_i ≤ v_i(M)`, the division-free form of `μ_i ≤ v_i(M) / n`.
theorem card_mul_maximinShare_le (v : ι → γ → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * maximinShare v i ≤ ∑ g, v i g := by
  obtain ⟨A, hA⟩ := exists_forall_maximinShare_le v i
  rw [← sum_bundleValue_bundle v i A]
  have h := Finset.card_nsmul_le_sum Finset.univ (fun j => bundleValue v i (bundle A j))
    (maximinShare v i) (fun j _ => hA j)
  simpa [nsmul_eq_mul] using h

-- `μ_i ≤ v_i(M) / n`.
theorem maximinShare_le_sum_div_card (v : ι → γ → ℝ) (i : ι) :
    maximinShare v i ≤ (∑ g, v i g) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hn, mul_comm]
  exact card_mul_maximinShare_le v i

-- Agent `i`'s maximin share is multiplied by `c ≥ 0` when its valuation is.
theorem maximinShare_eq_mul_of_eq_mul (v w : ι → γ → ℝ) (i : ι) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ g, w i g = c * v i g) : maximinShare w i = c * maximinShare v i := by
  have hb : ∀ B : Finset γ, bundleValue w i B = c * bundleValue v i B := fun B => by
    simp only [bundleValue, hw, Finset.mul_sum]
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_forall_maximinShare_le w i
    obtain ⟨j, hj⟩ := exists_le_maximinShare v i A
    calc maximinShare w i ≤ bundleValue w i (bundle A j) := hA j
      _ = c * bundleValue v i (bundle A j) := hb _
      _ ≤ c * maximinShare v i := mul_le_mul_of_nonneg_left hj hc
  · obtain ⟨A, hA⟩ := exists_forall_maximinShare_le v i
    obtain ⟨j, hj⟩ := exists_le_maximinShare w i A
    calc c * maximinShare v i ≤ c * bundleValue v i (bundle A j) :=
          mul_le_mul_of_nonneg_left (hA j) hc
      _ = bundleValue w i (bundle A j) := (hb _).symm
      _ ≤ maximinShare w i := hj

/-- **Proportional bound and scale invariance of the maximin share.** Let the agents form a
nonempty finite set $N$ of $n$ agents and the goods a finite set $M$, and let agent $i$ value a
bundle $S$ at $v_i(S) = \sum_{g \in S} v_i(g)$, with real values $v_i(g)$ of any sign. Let $\mu_i$
be agent $i$'s maximin share: the maximum, over all allocations of the goods to the agents, of the
smallest value $v_i(S)$ of a bundle $S$ of the allocation. Then:

1. $\mu_i \le v_i(M)/n$ for every agent $i$;
2. for every agent $i$, every $\lambda > 0$ and every profile of valuations $w$ with
   $w_i(g) = \lambda v_i(g)$ for every good $g$, agent $i$'s maximin share for $w$ is
   $\lambda \mu_i$;
3. there are factors $c_j > 0$, one for each agent $j$, such that for the valuations $c_j v_j$
   every agent $j$ with $\mu_j > 0$ has maximin share $1$; and there are factors $c_j > 0$ with
   $c_j v_j(M) = n$ for every agent $j$ with $\mu_j > 0$.

Source's version: Garg and Taki state 1 for every agent (Lemma 2.3, p. 4) and 2 for the instance in
which every agent $i$'s valuation is multiplied by its own factor $c_i > 0$ (Lemma 2.4, p. 4);
Kurokawa, Procaccia and Wang take valuations with values in $\mathbb{R}_+$ (Section 1.1, p. 8:2).

Source: J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
Intelligence 300 (2021), 103547, with the numbering of arXiv:1903.00029v3, the version read:
Lemmas 2.3 and 2.4, p. 4, for 1 and 2. Statement 3 is derived here from 1 and 2. Garg and Taki
normalize the valuations so that $\mu_i = 1$ (Section 3, p. 5) or $v_i(M) = n$ (Definition 4.1,
p. 16).

Source: D. Kurokawa, A. D. Procaccia and J. Wang, *Fair enough: Guaranteeing approximate maximin
shares*, Journal of the ACM 65(2) (2018), Article 8. In the proof of Theorem 3.1 they normalize
one player's maximin share to $1$ (Section 3.1, p. 8:14). -/
theorem maximinShare_le_proportional_and_scaling (v : ι → γ → ℝ) :
    (∀ i, maximinShare v i ≤ (∑ g, v i g) / Fintype.card ι) ∧
      (∀ (w : ι → γ → ℝ) (i : ι) (c : ℝ), 0 < c → (∀ g, w i g = c * v i g) →
        maximinShare w i = c * maximinShare v i) ∧
      (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
        ∀ i, 0 < maximinShare v i → maximinShare (fun j g => c j * v j g) i = 1) ∧
      (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
        ∀ i, 0 < maximinShare v i → ∑ g, c i * v i g = Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨maximinShare_le_sum_div_card v, fun w i c hc hw =>
    maximinShare_eq_mul_of_eq_mul v w i hc.le hw, ?_, ?_⟩
  · refine ⟨fun j => if 0 < maximinShare v j then (maximinShare v j)⁻¹ else 1,
      fun j => ?_, fun i hi => ?_⟩
    · beta_reduce
      split_ifs with h
      · exact inv_pos.mpr h
      · exact one_pos
    · rw [maximinShare_eq_mul_of_eq_mul v _ i (c := (maximinShare v i)⁻¹)
        (inv_nonneg.mpr hi.le) (fun g => by simp [hi])]
      exact inv_mul_cancel₀ hi.ne'
  · have htot : ∀ i, 0 < maximinShare v i → 0 < ∑ g, v i g := fun i hi => by
      have := card_mul_maximinShare_le v i
      have := mul_pos hn hi
      linarith
    refine ⟨fun j => if 0 < maximinShare v j then Fintype.card ι / ∑ g, v j g else 1,
      fun j => ?_, fun i hi => ?_⟩
    · beta_reduce
      split_ifs with h
      · exact div_pos hn (htot j h)
      · exact one_pos
    · simp only [hi, ↓reduceIte, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ (htot i hi).ne'

end MathlibExt.GameTheory.FairDivision.Indivisible
