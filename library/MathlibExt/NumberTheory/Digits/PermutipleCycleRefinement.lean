/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.Permutiple
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-!
# Cycle-preserving permutiple permutations

Swapping two equal-digit outputs on a cycle preserves the whole permuted digit word and splits
that cycle. To formalize termination, minimize the number of ordered pairs of positions in the
same cycle among all permutations inducing that word. This counts fixed points as singleton
cycles and strictly decreases whenever a cycle splits.

## References

* Benjamin V. Holt, *Finding Permutiples of a Known Base and Multiplier*, INTEGERS 25 (2025),
  Article A13, Definition 5 and Theorem 5 (pp. 6–7).
* Benjamin V. Holt, *On Permutiples Having a Fixed Set of Digits*, INTEGERS 17 (2017),
  Article A20, §1 (the definition of a permutiple, cited by Holt).
-/

namespace MetaMathlibExt

open Equiv Equiv.Perm

private theorem exists_distinct_digit_cycles {α : Type*} [Finite α]
    (d : α → ℕ) (σ : Perm α) :
    ∃ π : Perm α, (∀ x, d (π x) = d (σ x)) ∧
      ∀ x (i : ℕ), d ((π ^ i) x) = d x → (π ^ i) x = x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let pairs (π : Perm α) : Finset (α × α) := Finset.univ.filter fun x => π.SameCycle x.1 x.2
  have hex : ∃ c, ∃ π : Perm α, (∀ x, d (π x) = d (σ x)) ∧ (pairs π).card = c :=
    ⟨(pairs σ).card, σ, fun _ => rfl, rfl⟩
  obtain ⟨π, hπ, hcount⟩ := Nat.find_spec hex
  refine ⟨π, hπ, fun a i hd => ?_⟩
  by_contra! hne
  let b := (π ^ i) a
  let τ := swap a b * π
  have hab : a ≠ b := hne.symm
  have hcycle : π.SameCycle a b := (SameCycle.refl π a).pow_right
  have hword (x : α) : d (τ x) = d (σ x) := by
    change d (swap a b (π x)) = d (σ x)
    rw [← hπ x, swap_apply_def]
    split_ifs <;> simp_all [b]
  have href : SameCycle.setoid τ ≤ SameCycle.setoid π := by
    rw [sameCycle_setoid_eq_swap_mul_sup hcycle]
    exact le_sup_left
  have hsub : pairs τ ⊆ pairs π :=
    Finset.monotone_filter_right _ fun _ _ hx => href hx
  have hs : pairs τ ⊂ pairs π := by
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨(a, b), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcycle⟩
    · intro hmem
      exact (sameCycle_swap_mul_iff (σ := π) hab).mp (Finset.mem_filter.mp hmem).2 hcycle
  have hlt := Finset.card_lt_card hs
  exact (not_lt_of_ge (Nat.find_min' hex ⟨τ, hword, rfl⟩)) (hcount ▸ hlt)

/-- **Every permutiple has a cycle-preserving digit permutation.** Let $n$, $b$ and
$d_0, \dots, d_k$ be natural numbers and let $\sigma$ be a permutation of $\{0, \dots, k\}$ such
that $(d_k, \dots, d_0)_b$ is an $(n, b, \sigma)$-permutiple. Then there is a permutation
$\hat\sigma$ of $\{0, \dots, k\}$ such that $(d_k, \dots, d_0)_b$ is also an
$(n, b, \hat\sigma)$-permutiple and the digits along each cycle of $\hat\sigma$ are distinct:
for all $j \in \{0, \dots, k\}$ and all $i \ge 0$, if $d_{\hat\sigma^i(j)} = d_j$ then
$\hat\sigma^i(j) = j$.

Unlike the paper, no assumption $1 < n < b$ is made.

Source: B. V. Holt, *Finding Permutiples of a Known Base and Multiplier*, INTEGERS 25
(2025), Article A13, Theorem 5 (`integers-2025-A13-thm-5`), with Definition 5
(cycle-preserving permutations). -/
public theorem exists_cyclePreserving_permutiple (n b : ℕ) {k : ℕ}
    (d : Fin (k + 1) → ℕ) (σ : Equiv.Perm (Fin (k + 1))) (hp : IsPermutiple n b d σ) :
    ∃ σ' : Equiv.Perm (Fin (k + 1)), IsPermutiple n b d σ' ∧
      ∀ (j : Fin (k + 1)) (i : ℕ), d ((σ' ^ i) j) = d j → (σ' ^ i) j = j := by
  obtain ⟨π, hword, hcycles⟩ := exists_distinct_digit_cycles d σ
  refine ⟨π, ⟨hp.1, ?_⟩, hcycles⟩
  simpa only [hword] using hp.2

end MetaMathlibExt
