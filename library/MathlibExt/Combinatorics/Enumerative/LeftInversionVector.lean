/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Left inversion vectors of permutations

The left inversion count of a permutation $\sigma$ of $\{0, \dots, n - 1\}$ at a position $i$ is
$l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$ (`leftInversion`), and the left inversion
vector lists $l_i(\sigma) - 1 \in \{0, \dots, i\}$ (`leftInversionVector`).

* `leftInversionEquiv`: the left inversion vector is a bijection from the permutations of $n$
  letters onto $[1] \times [2] \times \dots \times [n]$, written as `∀ i : Fin n, Fin (i + 1)`.
* `leftInversionProd σ`: the product $R(\sigma) = \prod_i l_i(\sigma)$, which the source calls the
  tree realization number of $\sigma$ (not read; unverified).
* `sum_leftInversionProd_mul_two_pow`: $\left(\sum_\sigma R(\sigma)\right) 2^n = (n + 1)!\,n!$.
* `card_leftInversionProd_eq`: as many permutations have $R(\sigma) = c$ as tuples of
  $[1] \times \dots \times [n]$ have product $c$; `leftInversionProdLaw_succ`: the law $\pi_n$ of
  $R(\sigma)$ for a uniform permutation satisfies $\pi_{n+1} = U_{n+1} * \pi_n$, a Dirichlet
  convolution with the uniform law on $\{1, \dots, n + 1\}$ (`leftInversionProdLaw_zero`,
  `leftInversionProdLaw_one`).

## References

* [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes and
  back again II: Combinatorial and probabilistic aspects of a topological inverse
  problem*][curry2021trees2] (not read; unverified)
-/

public section

namespace MetaMathlibExt.LeftInversionVector

open Finset
open scoped Nat

variable {n : ℕ}

/-- **Left inversion count of a permutation.** For a permutation $\sigma$ of
$\{0, \dots, n - 1\}$ and a position $i$, $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$
is the number of positions up to $i$ whose value is at least $\sigma(i)$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 3.1, p. 19) (not read; unverified)][curry2021trees2]. -/
def leftInversion (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  #{j | j ≤ i ∧ σ i ≤ σ j}

/-- **Left inversion counts, unfolded**: $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$.

Source: derived here. -/
theorem leftInversion_def (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    leftInversion σ i = #{j | j ≤ i ∧ σ i ≤ σ j} := by
  unfold leftInversion; rfl

/-- **A left inversion count is at least one.**

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 20) (not read; unverified)][curry2021trees2]. -/
theorem one_le_leftInversion (σ : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ leftInversion σ i :=
  card_pos.mpr ⟨i, by simp⟩

/-- **A left inversion count is at most its position plus one.** For positions counted from $0$,
$l_i(\sigma) \le i + 1$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 20) (not read; unverified)][curry2021trees2]. -/
theorem leftInversion_le (σ : Equiv.Perm (Fin n)) (i : Fin n) : leftInversion σ i ≤ i + 1 := by
  calc leftInversion σ i ≤ #(Iic i) :=
        card_le_card fun j hj => by
          simp only [mem_filter, mem_univ, true_and] at hj
          simpa using hj.1
    _ = i + 1 := Fin.card_Iic i

/-- **Left inversion vector of a permutation.** For a permutation $\sigma$ of
$\{0, \dots, n - 1\}$, the vector whose $i$-th entry is $l_i(\sigma) - 1 \in \{0, \dots, i\}$:
an element of $[1] \times [2] \times \dots \times [n]$, with $[k] = \{1, \dots, k\}$ shifted to
$\{0, \dots, k - 1\}$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 3.1 and Section 3.1) (not read; unverified)][curry2021trees2]. -/
def leftInversionVector (σ : Equiv.Perm (Fin n)) : ∀ i : Fin n, Fin (i + 1) := fun i =>
  ⟨leftInversion σ i - 1, by have := one_le_leftInversion σ i; have := leftInversion_le σ i; omega⟩

/-- **The entries of the left inversion vector are the left inversion counts minus one.**

Source: derived here. -/
theorem leftInversionVector_val (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (leftInversionVector σ i : ℕ) + 1 = leftInversion σ i := by
  have := one_le_leftInversion σ i
  simp only [leftInversionVector]
  omega

/-- The positions before `p` whose value exceeds that of `p`. -/
private def above (σ : Equiv.Perm (Fin n)) (p : Fin n) : Finset (Fin n) :=
  {j | j < p ∧ σ p < σ j}

/-- **A left inversion count is one more than the number of earlier larger values**:
$l_p(\sigma) = \#\{j < p : \sigma(j) > \sigma(p)\} + 1$.

Source: derived here. -/
theorem leftInversion_eq_card_add_one (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    leftInversion σ p = #{j | j < p ∧ σ p < σ j} + 1 := by
  change leftInversion σ p = #(above σ p) + 1
  have h : ({j | j ≤ p ∧ σ p ≤ σ j} : Finset (Fin n)) = insert p (above σ p) := by
    ext j
    simp only [above, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hj, hσ⟩
      rcases hj.lt_or_eq with hj | rfl
      · exact Or.inr ⟨hj, lt_of_le_of_ne hσ fun h => hj.ne (σ.injective h.symm)⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hj, hσ⟩)
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨hj.le, hσ.le⟩
  rw [leftInversion, h, card_insert_of_notMem (by simp [above])]

/-- Permutations with the same relative order on all positions are equal. -/
private theorem eq_of_lt_iff {σ τ : Equiv.Perm (Fin n)} (h : ∀ j k, σ j < σ k ↔ τ j < τ k) :
    σ = τ := by
  have hmono : StrictMono (σ.symm.trans τ) := by
    intro a b hab
    simp only [Equiv.trans_apply]
    exact (h _ _).mp (by simpa using hab)
  refine Equiv.ext fun j => ?_
  have hj := Fin.coe_orderIso_apply (hmono.orderIsoOfSurjective _ (Equiv.surjective _)) (σ j)
  simp only [StrictMono.coe_orderIsoOfSurjective, Equiv.trans_apply, Equiv.symm_apply_apply] at hj
  exact (Fin.ext hj).symm

/-- **The left inversion vector determines the permutation.**

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 20) (not read; unverified)][curry2021trees2]. -/
theorem leftInversionVector_injective :
    Function.Injective (leftInversionVector (n := n)) := by
  intro σ τ hστ
  have hl : ∀ i, leftInversion σ i = leftInversion τ i := fun i => by
    rw [← leftInversionVector_val, ← leftInversionVector_val, hστ]
  -- The relative orders of `σ` and `τ` agree on the positions below `m`, for every `m ≤ n`.
  have key : ∀ m ≤ n, ∀ j k : Fin n, (j : ℕ) < m → (k : ℕ) < m → (σ j < σ k ↔ τ j < τ k) := by
    intro m
    induction m with
    | zero => intro _ j _ hj; omega
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      set p : Fin n := ⟨m, by omega⟩ with hp
      -- The positions before `p` above `p` are the same for `σ` and `τ`.
      have hsub : above σ p ⊆ above τ p ∨ above τ p ⊆ above σ p := by
        by_contra hc
        simp only [not_or, not_subset] at hc
        obtain ⟨⟨x, hxσ, hxτ⟩, ⟨y, hyτ, hyσ⟩⟩ := hc
        simp only [above, mem_filter, mem_univ, true_and, not_and] at hxσ hxτ hyτ hyσ
        have hxm : (x : ℕ) < m := hxσ.1
        have hym : (y : ℕ) < m := hyτ.1
        rcases lt_or_gt_of_ne (fun h : σ x = σ y => (hyσ hyτ.1) (h ▸ hxσ.2)) with hxy | hxy
        · exact hyσ hyτ.1 (hxσ.2.trans hxy)
        · exact hxτ hxσ.1 (hyτ.2.trans ((ih' y x hym hxm).mp hxy))
      have hcard : #(above σ p) = #(above τ p) := by
        have h₁ : leftInversion σ p = #(above σ p) + 1 := leftInversion_eq_card_add_one σ p
        have h₂ : leftInversion τ p = #(above τ p) + 1 := leftInversion_eq_card_add_one τ p
        have := hl p
        omega
      have heq : above σ p = above τ p := by
        rcases hsub with h | h
        · exact eq_of_subset_of_card_le h hcard.ge
        · exact (eq_of_subset_of_card_le h hcard.le).symm
      have hnew : ∀ j : Fin n, (j : ℕ) < m → (σ p < σ j ↔ τ p < τ j) := by
        intro j hj
        have hjp : j < p := hj
        have := congrArg (j ∈ ·) heq
        simpa [above, hjp] using this
      have hnew' : ∀ j : Fin n, (j : ℕ) < m → (σ j < σ p ↔ τ j < τ p) := by
        intro j hj
        have hne : j ≠ p := fun h => by rw [h] at hj; simp [hp] at hj
        have hσ : σ j ≠ σ p := fun h => hne (σ.injective h)
        have hτ : τ j ≠ τ p := fun h => hne (τ.injective h)
        rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, hnew j hj]
        exact ⟨fun ⟨h, _⟩ => ⟨h, hτ⟩, fun ⟨h, _⟩ => ⟨h, hσ⟩⟩
      intro j k hj hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · exact ih' j k hj hk
      · have hkp : k = p := Fin.ext hk
        rw [hkp]
        exact hnew' j hj
      · have hjp : j = p := Fin.ext hj
        rw [hjp]
        exact hnew k hk
      · have : j = k := Fin.ext (hj.trans hk.symm)
        subst this
        simp
  exact eq_of_lt_iff fun j k => key n le_rfl j k j.isLt k.isLt

/-- **The left inversion vector is a bijection** from the permutations of $\{0, \dots, n - 1\}$
onto $[1] \times [2] \times \dots \times [n]$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 20) (not read; unverified)][curry2021trees2]. -/
theorem leftInversionVector_bijective :
    Function.Bijective (leftInversionVector (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨leftInversionVector_injective, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, prod_range_add_one_eq_factorial]

/-- **The left inversion vector as an equivalence** between the permutations of
$\{0, \dots, n - 1\}$ and $[1] \times [2] \times \dots \times [n]$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 20) (not read; unverified)][curry2021trees2]. -/
noncomputable def leftInversionEquiv : Equiv.Perm (Fin n) ≃ ∀ i : Fin n, Fin (i + 1) :=
  Equiv.ofBijective _ leftInversionVector_bijective

-- Unfolds `leftInversionEquiv`.
theorem leftInversionEquiv_apply (σ : Equiv.Perm (Fin n)) :
    leftInversionEquiv σ = leftInversionVector σ := by
  unfold leftInversionEquiv; rfl

/-! ### The product of the left inversion counts -/

/-- **Product of the left inversion counts of a permutation.** $R(\sigma) = \prod_i l_i(\sigma)$,
which the source calls the tree realization number of $\sigma$ (not read; unverified).

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, after Lemma 3.4, p. 20) (not read; unverified)][curry2021trees2]. -/
def leftInversionProd (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ i, leftInversion σ i

/-- **The product of the left inversion counts, unfolded**: $R(\sigma) = \prod_i l_i(\sigma)$.

Source: derived here. -/
theorem leftInversionProd_def (σ : Equiv.Perm (Fin n)) :
    leftInversionProd σ = ∏ i, leftInversion σ i := by
  unfold leftInversionProd; rfl

/-- **The product of the left inversion counts in terms of the left inversion vector.**

Source: derived here. -/
theorem leftInversionProd_eq (σ : Equiv.Perm (Fin n)) :
    leftInversionProd σ = ∏ i, ((leftInversionEquiv σ i : ℕ) + 1) := by
  simp only [leftInversionProd, leftInversionEquiv, Equiv.ofBijective_apply,
    leftInversionVector_val]

/-- **The product of the left inversion counts is positive.**

Source: derived here. -/
theorem leftInversionProd_pos (σ : Equiv.Perm (Fin n)) : 0 < leftInversionProd σ :=
  prod_pos fun i _ => one_le_leftInversion σ i

private theorem sum_range_succ_mul_two (N : ℕ) : (∑ k ∈ range N, (k + 1)) * 2 = N * (N + 1) := by
  have h := sum_range_id_mul_two (N + 1)
  rw [sum_range_succ'] at h
  simpa [mul_comm] using h

private theorem prod_range_add_two (N : ℕ) : ∏ i ∈ range N, (i + 2) = (N + 1)! := by
  induction N with
  | zero => rfl
  | succ N ih => rw [prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring

/-- **The sum of the products of the left inversion counts.** Over all permutations of $n$
letters, $\left(\sum_{\sigma \in S_n} R(\sigma)\right) 2^n = (n + 1)!\,n!$; equivalently, the
products add up to $(n + 1)!\,n!/2^n$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 3.19, p. 27) (not read; unverified)][curry2021trees2]. -/
theorem sum_leftInversionProd_mul_two_pow :
    (∑ σ : Equiv.Perm (Fin n), leftInversionProd σ) * 2 ^ n = (n + 1)! * n ! := by
  have hsum : ∑ σ : Equiv.Perm (Fin n), leftInversionProd σ =
      ∏ i : Fin n, ∑ k : Fin (i + 1), ((k : ℕ) + 1) := by
    rw [Fintype.prod_sum]
    simp only [leftInversionProd_eq]
    exact Fintype.sum_equiv leftInversionEquiv _ _ fun _ => rfl
  have hterm (i : Fin n) : (∑ k : Fin (i + 1), ((k : ℕ) + 1)) * 2 = ((i : ℕ) + 1) * (i + 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1), sum_range_succ_mul_two]
  calc (∑ σ : Equiv.Perm (Fin n), leftInversionProd σ) * 2 ^ n
      = ∏ i : Fin n, ((∑ k : Fin (i + 1), ((k : ℕ) + 1)) * 2) := by
        rw [hsum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = (∏ i : Fin n, ((i : ℕ) + 1)) * ∏ i : Fin n, ((i : ℕ) + 2) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => hterm i
    _ = (n + 1)! * n ! := by
        rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n,
          Fin.prod_univ_eq_prod_range (fun i => i + 2) n, prod_range_add_one_eq_factorial,
          prod_range_add_two, mul_comm]

/-- **Uniform permutations and products of uniform variables.** For every $c$, as many
permutations $\sigma$ of $\{0, \dots, n - 1\}$ have $R(\sigma) = c$ as tuples
$(v_1, \dots, v_n)$ with $v_i \in \{1, \dots, i\}$ have $v_1 \cdots v_n = c$: under the uniform
law on permutations, $R(\sigma)$ has the law $U_n * U_{n-1} * \dots * U_1$ of the product of
independent uniform variables on $\{1\}$, $\{1, 2\}$, …, $\{1, \dots, n\}$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 4.1, p. 32) (not read; unverified)][curry2021trees2]. -/
theorem card_leftInversionProd_eq (c : ℕ) :
    #{σ : Equiv.Perm (Fin n) | leftInversionProd σ = c} =
      #{v : ∀ i : Fin n, Fin (i + 1) | ∏ i, ((v i : ℕ) + 1) = c} :=
  card_equiv leftInversionEquiv fun σ => by simp [leftInversionProd_eq]

/-! ### The law of the product of the left inversion counts of a uniform permutation -/

/-- The point mass of weight `w` at a positive integer `a`, as an arithmetic function. -/
private def mass (w : ℚ) (a : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun c => if c = a ∧ 0 < c then w else 0, by simp⟩

private theorem mass_apply (w : ℚ) (a c : ℕ) : mass w a c = if c = a ∧ 0 < c then w else 0 := rfl

private theorem mass_mul_mass (w w' : ℚ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    mass w a * mass w' b = mass (w * w') (a * b) := by
  ext c
  rw [ArithmeticFunction.mul_apply, mass_apply]
  by_cases hc : c = a * b
  · subst hc
    have hab : 0 < a * b := Nat.mul_pos ha hb
    rw [ite_eq_left ⟨rfl, hab⟩, sum_eq_single (a, b)]
    · simp [mass_apply, ha, hb]
    · rintro ⟨x, y⟩ _ hxy
      simp only [mass_apply]
      split_ifs with h₁ h₂ <;> simp_all
    · intro h
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hab.ne'⟩) h
  · rw [ite_eq_right (fun h => hc h.1)]
    refine sum_eq_zero fun ⟨x, y⟩ hxy => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hxy
    simp only at hxy
    simp only [mass_apply]
    by_cases h₁ : x = a ∧ 0 < x
    · by_cases h₂ : y = b ∧ 0 < y
      · exact absurd (by rw [← hxy.1, h₁.1, h₂.1]) hc
      · rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

/-- **Law of the product of the left inversion counts of a uniform permutation.** For a uniform
random permutation $\sigma$ of $\{0, \dots, n - 1\}$, $\pi_n(c)$ is the probability that
$R(\sigma) = c$, the number of permutations with $R(\sigma) = c$ divided by $n!$, as an arithmetic
function of $c$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 4.1, p. 32) (not read; unverified)][curry2021trees2]. -/
noncomputable def leftInversionProdLaw (n : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun c => (#{σ : Equiv.Perm (Fin n) | leftInversionProd σ = c} : ℚ) / n !, by
    simp [(leftInversionProd_pos _).ne']⟩

-- Unfolds `leftInversionProdLaw`.
theorem leftInversionProdLaw_apply (n c : ℕ) :
    leftInversionProdLaw n c = (#{σ : Equiv.Perm (Fin n) | leftInversionProd σ = c} : ℚ) / n ! := by
  simp only [leftInversionProdLaw, ArithmeticFunction.coe_mk]

/-- **Uniform law on $\{1, \dots, k\}$**, as an arithmetic function: for $k \ge 1$,
$U_k(a) = 1/k$ for $1 \le a \le k$ and $0$ otherwise; $U_0$ is the zero function.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 4.1, p. 32) (not read; unverified)][curry2021trees2]. -/
noncomputable def uniformLaw (k : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun a => if 0 < a ∧ a ≤ k then (k : ℚ)⁻¹ else 0, by simp⟩

-- Unfolds `uniformLaw`.
theorem uniformLaw_apply (k a : ℕ) :
    uniformLaw k a = if 0 < a ∧ a ≤ k then (k : ℚ)⁻¹ else 0 := by
  simp only [uniformLaw, ArithmeticFunction.coe_mk]

private theorem uniformLaw_eq_sum (k : ℕ) :
    uniformLaw k = ∑ a : Fin k, mass (k : ℚ)⁻¹ ((a : ℕ) + 1) := by
  ext c
  rw [_root_.sum_apply]
  simp only [uniformLaw, ArithmeticFunction.coe_mk, mass_apply]
  by_cases hc : 0 < c ∧ c ≤ k
  · rw [ite_eq_left hc, sum_eq_single ⟨c - 1, by omega⟩]
    · rw [ite_eq_left ⟨by simp only; omega, hc.1⟩]
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨h, -⟩
      exact hb (Fin.ext (by simp only; omega))
    · simp
  · rw [ite_eq_right hc]
    refine (sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hc ⟨by omega, by omega⟩

private theorem uniformLaw_one : uniformLaw 1 = mass 1 1 := by
  rw [uniformLaw_eq_sum]
  simp

private theorem leftInversionProdLaw_eq_sum (n : ℕ) :
    leftInversionProdLaw n =
      ∑ v : ∀ i : Fin n, Fin (i + 1), mass (n ! : ℚ)⁻¹ (∏ i, ((v i : ℕ) + 1)) := by
  ext c
  rw [_root_.sum_apply]
  simp only [leftInversionProdLaw, ArithmeticFunction.coe_mk, mass_apply]
  by_cases hc : 0 < c
  · simp only [hc, and_true]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv,
      card_leftInversionProd_eq, filter_congr fun v _ => eq_comm]
  · have : c = 0 := by omega
    subst this
    simp [(leftInversionProd_pos _).ne']

/-- **The law of the product of the left inversion counts is a Dirichlet convolution.** With
$\pi_n$ the law of $R(\sigma)$ for a uniform random permutation $\sigma$ of $n$ letters and $U_k$
the uniform law on $\{1, \dots, k\}$, $\pi_{n+1} = U_{n+1} * \pi_n$, where $*$ is Dirichlet
convolution: $\pi_{n+1}(c) = \sum_{ab = c} U_{n+1}(a)\,\pi_n(b)$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 4.1, p. 32) (not read; unverified)][curry2021trees2], stated there for $n \ge 1$
(not read; unverified); the case $n = 0$, with $\pi_0$ the point mass at $1$, is derived here. -/
theorem leftInversionProdLaw_succ (n : ℕ) :
    leftInversionProdLaw (n + 1) = uniformLaw (n + 1) * leftInversionProdLaw n := by
  rw [leftInversionProdLaw_eq_sum, leftInversionProdLaw_eq_sum, uniformLaw_eq_sum, sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type', ← (Fin.snocEquiv fun i : Fin (n + 1) => Fin (i + 1)).sum_comp]
  refine Fintype.sum_congr _ _ fun ⟨a, w⟩ => ?_
  rw [mass_mul_mass _ _ (Nat.succ_pos _) (prod_pos fun i _ => Nat.succ_pos _)]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  congr 1
  rw [mul_comm]

/-- **The law of the product of the left inversion counts on no letters** is the point mass at
$1$.

Source: derived here. -/
theorem leftInversionProdLaw_zero : leftInversionProdLaw 0 = uniformLaw 1 := by
  rw [leftInversionProdLaw_eq_sum, uniformLaw_one]
  simp

/-- **The law of the product of the left inversion counts on one letter** is $U_1$, the point
mass at $1$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Theorem 4.1, p. 32) (not read; unverified)][curry2021trees2]. -/
theorem leftInversionProdLaw_one : leftInversionProdLaw 1 = uniformLaw 1 := by
  rw [leftInversionProdLaw_succ, leftInversionProdLaw_zero, uniformLaw_one,
    mass_mul_mass _ _ Nat.one_pos Nat.one_pos]
  simp

end MetaMathlibExt.LeftInversionVector
