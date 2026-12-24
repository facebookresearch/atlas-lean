/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Proportionality up to any item

Agents form a finite type `ι` with `n` elements and items a finite type `γ`. A complete allocation
`A : γ → ι` gives agent `i` the bundle `bundle A i`, and `bundleValue c i S` is the sum of `c i`
over a set `S` of items.

* `Chores.IsPROPX`: an allocation of chores with costs `c` is proportional up to any item (PROPX)
  when, for every agent, removing any one chore from its bundle leaves a cost of at most its cost
  for all chores divided by `n`.
* `Chores.IsWeightedPROPX`: the weighted version for entitlements `w`, with the share `w i` times
  the cost of all chores.
* `Indivisible.IsPROPX`: an allocation of goods with values `v` is PROPX when, for every agent,
  adding any one good outside its bundle gives a value of at least its value for all goods divided
  by `n`.
* `Indivisible.exists_forall_not_isPROPX`: some instance with at least one agent and positive values
  of the goods has no PROPX allocation.

## References

* [B. Li, Y. Li, X. Wu, *Almost (Weighted) Proportional Allocations for Indivisible
  Chores*][li2021almost]
* [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a Pareto
  optimal and almost proportional allocation*][aziz2020polynomial]
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision

namespace Chores

open Indivisible (bundle bundleValue)

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-- **PROPX for chores.** Let agents form a finite type $\iota$ with $n$ elements and chores a
finite type $\gamma$, possibly empty, the set $M$ of all chores. Let agent $i$ have cost
$c_i(e) \in \mathbb{R}$ for chore $e$ and $c_i(S) = \sum_{e \in S} c_i(e)$ for a set $S$ of chores.
A complete allocation $A : \gamma \to \iota$ gives agent $i$ the bundle
$X_i = \{e \in M : A(e) = i\}$. It is proportional up to any item (PROPX) if for every agent $i$ and
every chore $e \in X_i$,

$$c_i(X_i \setminus \{e\}) \le \frac{c_i(M)}{n}.$$

Source: [B. Li, Y. Li, X. Wu, *Almost (Weighted) Proportional Allocations for Indivisible Chores*
(arXiv:2103.11849v3, Definitions 2.1 and 2.3)][li2021almost]. -/
def IsPROPX [Fintype ι] (c : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ∀ i, ∀ e ∈ bundle A i,
    bundleValue c i ((bundle A i).erase e) ≤ bundleValue c i Finset.univ / Fintype.card ι

/-- **Weighted PROPX for chores.** Let agents form a type $\iota$ and chores a finite type $\gamma$,
possibly empty, the set $M$ of all chores. Let agent $i$ have entitlement $w_i \in \mathbb{R}$, cost
$c_i(e) \in \mathbb{R}$ for chore $e$ and $c_i(S) = \sum_{e \in S} c_i(e)$ for a set $S$ of chores.
A complete allocation $A : \gamma \to \iota$, giving agent $i$ the bundle
$X_i = \{e \in M : A(e) = i\}$, is weighted proportional up to any item (weighted PROPX) for $w$ if
for every agent $i$ and every chore $e \in X_i$,

$$c_i(X_i \setminus \{e\}) \le w_i \, c_i(M).$$

Source: [B. Li, Y. Li, X. Wu, *Almost (Weighted) Proportional Allocations for Indivisible Chores*
(arXiv:2103.11849v3, §4, Definition 4.1)][li2021almost]. -/
def IsWeightedPROPX (c : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) : Prop :=
  ∀ i, ∀ e ∈ bundle A i,
    bundleValue c i ((bundle A i).erase e) ≤ w i * bundleValue c i Finset.univ

end Chores

namespace Indivisible

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-- **PROPX for goods.** Let agents form a finite type $\iota$ with $n$ elements and goods a finite
type $\gamma$, possibly empty, the set $M$ of all goods. Let agent $i$ value good $g$ at
$v_i(g) \in \mathbb{R}$ and a set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$. A complete
allocation $A : \gamma \to \iota$, giving agent $i$ the bundle $X_i = \{g \in M : A(g) = i\}$, is
proportional up to any item (PROPX) if for every agent $i$ and every good $g \notin X_i$,

$$v_i(X_i \cup \{g\}) \ge \frac{v_i(M)}{n}.$$

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a Pareto
optimal and almost proportional allocation* (arXiv:1909.00740v2, Appendix A, the definition before
Example 4)][aziz2020polynomial]. The source defines PROPX for items of either sign; for positive
values $v_i(g)$ its definition is this one. -/
def IsPROPX [Fintype ι] (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ∀ i, ∀ g ∉ bundle A i,
    bundleValue v i Finset.univ / Fintype.card ι ≤ bundleValue v i (insert g (bundle A i))

/-- **PROPX allocations of goods need not exist.** For some number $n \ge 1$ of agents
$0, \dots, n - 1$, number $m$ of goods $0, \dots, m - 1$ and values $v_i(g) > 0$ of the goods to the
agents, with $v_i(S) = \sum_{g \in S} v_i(g)$ for a set $S$ of goods and $M$ the set of all goods,
no complete allocation is PROPX for goods, as defined above: for every complete allocation $A$,
giving agent $i$ the bundle $X_i = \{g \in M : A(g) = i\}$, there are an agent $i$ and a good
$g \notin X_i$ with $v_i(X_i \cup \{g\}) < v_i(M) / n$.

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a Pareto
optimal and almost proportional allocation* (arXiv:1909.00740v2, §4 and
Example 4)][aziz2020polynomial]. -/
theorem exists_forall_not_isPROPX :
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n ∧ (∀ i g, 0 < v i g) ∧
      ∀ A : Fin m → Fin n, ¬ IsPROPX v A := by
  -- The source's instance: three agents value four goods at `3` and one good at `1`.
  refine ⟨3, 5, fun _ g ↦ ((![3, 3, 3, 3, 1] : Fin 5 → ℕ) g : ℝ), by norm_num,
    fun _ g ↦ by fin_cases g <;> norm_num, fun A hA ↦ ?_⟩
  -- Some agent `i` misses a good `g` worth so little that `3 (v(X_i) + v(g)) < 13`.
  have key : ∀ a₀ a₁ a₂ a₃ a₄ : Fin 3, ∃ i : Fin 3, ∃ g : Fin 5, ![a₀, a₁, a₂, a₃, a₄] g ≠ i ∧
      3 * ((![3, 3, 3, 3, 1] : Fin 5 → ℕ) g + ∑ x ∈ Finset.univ.filter
        (fun x ↦ ![a₀, a₁, a₂, a₃, a₄] x = i), (![3, 3, 3, 3, 1] : Fin 5 → ℕ) x) < 13 := by
    decide
  obtain ⟨i, g, hgi, hlt⟩ := key (A 0) (A 1) (A 2) (A 3) (A 4)
  have hA' : ![A 0, A 1, A 2, A 3, A 4] = A := by
    ext x
    fin_cases x <;> rfl
  rw [hA'] at hgi hlt
  have hg : g ∉ bundle A i := by simp [bundle, hgi]
  have h := hA i g hg
  have hM : ∑ x : Fin 5, ((![3, 3, 3, 3, 1] : Fin 5 → ℕ) x : ℝ) = 13 := by
    have : ∑ x : Fin 5, (![3, 3, 3, 3, 1] : Fin 5 → ℕ) x = 13 := by decide
    exact_mod_cast this
  rw [bundleValue, bundleValue, Finset.sum_insert hg, hM, Fintype.card_fin] at h
  have hlt' : ((3 * ((![3, 3, 3, 3, 1] : Fin 5 → ℕ) g + ∑ x ∈ bundle A i,
      (![3, 3, 3, 3, 1] : Fin 5 → ℕ) x) : ℕ) : ℝ) < 13 := by
    exact_mod_cast hlt
  push_cast at hlt' h
  linarith

end Indivisible

end MathlibExt.GameTheory.FairDivision

end
