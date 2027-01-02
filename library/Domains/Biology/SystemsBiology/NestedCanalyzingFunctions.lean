/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Nested canalyzing functions and the coefficients of their polynomials

A Boolean function `h : 𝔽₂ⁿ → 𝔽₂` is the function of a unique square-free polynomial
`∑_S c_S ∏_{i ∈ S} x_i`; its coefficients are `c_S = ∑_{T ⊆ S} h(𝟙_T)`. A nested canalyzing
function with respect to an order `σ` of the variables, canalyzing inputs `a` and canalyzed
outputs `b` takes the value `b_k` at the first position `k` whose variable takes its canalyzing
value, and the negation of the last output if there is none. This module proves that `h` is
nested canalyzing with respect to `σ` for some inputs and outputs exactly when the top
coefficient is `1` and every coefficient factors through the coefficient of the completion of
its index set and the coefficients of the sets with one variable removed. The description of
the nested canalyzing models that fit a data set is not treated here.

## Conventions

- Boolean values are elements of `ZMod 2`; there are `n + 1` variables, indexed by `Fin (n + 1)`,
  and their positions in an order are indexed by `Fin (n + 1)` too, from `0` to `n`.
- An order is a permutation `σ`, with `σ k` the variable in position `k`.

## References

* [F. Hinkelmann and A. S. Jarrah, *Inferring Biologically Relevant Models: Nested Canalyzing
  Functions*][hinkelmann2012inferring] (not read; unverified).
-/

public section

open Finset

namespace Domains.Biology.SystemsBiology.NestedCanalyzing

section Coefficients

variable {ι : Type*} [DecidableEq ι]

/-- **Coefficients of the square-free polynomial of a Boolean function.** For a set of variables
and a Boolean function $h$ of them, with values in $\mathbb F_2$, the coefficient

$$c_S = \sum_{T \subseteq S} h(\mathbf 1_T)$$

of the monomial $\prod_{i \in S} x_i$ for a finite set $S$ of variables, where $\mathbf 1_T$ is
the point with coordinate $1$ at the variables of $T$ and $0$ elsewhere. Defining the
coefficients of the square-free polynomial of $h$ by this sum is introduced here.

Source: as defined on the repository page
[Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/canalizing-boolean-networks/algebraic-variety-of-nested-canalyzing-functions-and-models-fitting-data.md),
which credits [F. Hinkelmann and A. S. Jarrah, *Inferring Biologically Relevant Models: Nested
Canalyzing Functions* (Section 2 (definition, coefficient theorem and
variety))][hinkelmann2012inferring] (not read; unverified). -/
def coeff (h : (ι → ZMod 2) → ZMod 2) (S : Finset ι) : ZMod 2 :=
  ∑ T ∈ S.powerset, h fun i ↦ if i ∈ T then 1 else 0

-- The coefficients of a sum of two functions.
theorem coeff_add (f g : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    coeff (fun x ↦ f x + g x) S = coeff f S + coeff g S := by
  simp only [coeff, sum_add_distrib]

-- The coefficients of a function times a constant.
theorem coeff_const_mul (c : ZMod 2) (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    coeff (fun x ↦ c * f x) S = c * coeff f S := by
  simp only [coeff, mul_sum]

-- The coefficients of a finite sum of functions.
theorem coeff_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    coeff (fun x ↦ ∑ k ∈ s, f k x) S = ∑ k ∈ s, coeff (f k) S :=
  sum_comm

-- The coefficients of a monomial.
theorem coeff_monomial (A S : Finset ι) :
    coeff (fun x ↦ ∏ i ∈ A, x i) S = if A = S then 1 else 0 := by
  have h1 : ∀ T : Finset ι, (∏ i ∈ A, (fun j ↦ if j ∈ T then (1 : ZMod 2) else 0) i) =
      if A ⊆ T then 1 else 0 := by
    intro T
    rw [prod_boole]
    rfl
  simp only [coeff, h1]
  rw [sum_boole]
  by_cases hAS : A ⊆ S
  · have hfilter : S.powerset.filter (fun T ↦ A ⊆ T) = Icc A S := by
      ext T
      simp [and_comm]
    rw [hfilter, card_Icc_finset hAS]
    by_cases hEq : A = S
    · subst hEq
      simp
    · have hlt : A.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hAS, hEq⟩)
      obtain ⟨k, hk⟩ : ∃ k, S.card - A.card = k + 1 := ⟨S.card - A.card - 1, by omega⟩
      rw [ite_eq_right hEq, hk, pow_succ, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, mul_zero]
  · have hfilter : S.powerset.filter (fun T ↦ A ⊆ T) = ∅ := by
      ext T
      simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
      intro hT hAT
      exact hAS (hAT.trans hT)
    rw [hfilter, ite_eq_right fun h ↦ hAS (le_of_eq h)]
    simp

-- The coefficients of a product of affine factors.
theorem coeff_prod_add (V : Finset ι) (e : ι → ZMod 2) (S : Finset ι) :
    coeff (fun x ↦ ∏ v ∈ V, (x v + e v)) S = if S ⊆ V then ∏ v ∈ V \ S, e v else 0 := by
  have h1 : (fun x : ι → ZMod 2 ↦ ∏ v ∈ V, (x v + e v)) =
      fun x ↦ ∑ U ∈ V.powerset, (∏ v ∈ V \ U, e v) * ∏ i ∈ U, x i := by
    funext x
    rw [prod_add]
    exact sum_congr rfl fun U _ ↦ mul_comm _ _
  rw [h1, coeff_sum]
  simp only [coeff_const_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp only [mem_powerset]

-- A Boolean function is determined by its coefficients.
theorem eq_of_coeff_eq [Finite ι] {f g : (ι → ZMod 2) → ZMod 2} (h : ∀ S, coeff f S = coeff g S) :
    f = g := by
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, f (fun i ↦ if i ∈ S then 1 else 0) =
      g (fun i ↦ if i ∈ S then 1 else 0) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      have hS := h S
      simp only [coeff] at hS
      rw [← sum_erase_add _ _ (mem_powerset_self S), ← sum_erase_add _ _ (mem_powerset_self S),
        sum_congr rfl fun T hT ↦ ih T (Finset.ssubset_iff_subset_ne.2
          ⟨mem_powerset.1 (mem_of_mem_erase hT), ne_of_mem_erase hT⟩)] at hS
      exact add_left_cancel hS
  funext x
  have hx : x = fun i ↦ if i ∈ univ.filter (fun i ↦ x i = 1) then 1 else 0 := by
    funext i
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with hi
    · exact hi
    · revert hi
      generalize x i = u
      decide +revert
  rw [hx]
  exact key _

-- A Boolean function is the function of the polynomial with its coefficients.
theorem eq_sum_coeff_mul_prod [Fintype ι] (h : (ι → ZMod 2) → ZMod 2) (x : ι → ZMod 2) :
    h x = ∑ S : Finset ι, coeff h S * ∏ i ∈ S, x i := by
  have hfg := eq_of_coeff_eq (f := h) (g := fun x ↦ ∑ S : Finset ι, coeff h S * ∏ i ∈ S, x i)
    fun T ↦ by
      rw [coeff_sum]
      simp only [coeff_const_mul, coeff_monomial, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, ite_true]
  exact congrFun hfg x

end Coefficients

section NestedCanalyzing

variable {n : ℕ}

/-- **Completion of a set of variables.** For $n + 1$ Boolean variables, an order $\sigma$ of
them (with $\sigma(k)$ the variable in position $k$) and a set $S$ of variables, the completion
$[r_S^\sigma]$ of $S$: the variables whose position is at most the position of some variable of
$S$, that is, the variables $\sigma(0), \dots, r_S^\sigma$ up to the $\sigma$-largest variable
$r_S^\sigma$ of $S$ when $S$ is nonempty, and no variable when $S$ is empty, which is introduced
here.

Source: as defined on the repository page
[Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/canalizing-boolean-networks/algebraic-variety-of-nested-canalyzing-functions-and-models-fitting-data.md),
which credits [F. Hinkelmann and A. S. Jarrah, *Inferring Biologically Relevant Models: Nested
Canalyzing Functions* (Section 2 (definition, coefficient theorem and
variety))][hinkelmann2012inferring] (not read; unverified). -/
def completion (σ : Equiv.Perm (Fin (n + 1))) (S : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  univ.filter fun v ↦ ∃ w ∈ S, σ.symm v ≤ σ.symm w

/-- **Nested canalyzing function.** For $n + 1$ Boolean variables $x$, an order $\sigma$ of them
(with $\sigma(k)$ the variable in position $k$), canalyzing inputs $a_0, \dots, a_n$ and
canalyzed outputs $b_0, \dots, b_n$, the Boolean function whose value is $b_k$ for the first
position $k$ whose variable takes its canalyzing value, $x_{\sigma(k)} = a_k$, and
$\bar b_n = 1 + b_n$ if no variable takes its canalyzing value. Numbering the positions from
$0$ is introduced here.

Source: as defined on the repository page
[Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/canalizing-boolean-networks/algebraic-variety-of-nested-canalyzing-functions-and-models-fitting-data.md),
which credits [F. Hinkelmann and A. S. Jarrah, *Inferring Biologically Relevant Models: Nested
Canalyzing Functions* (Section 2 (definition, coefficient theorem and
variety))][hinkelmann2012inferring] (not read; unverified). -/
def ncf (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2) :
    ZMod 2 :=
  if h : ∃ k, x (σ k) = a k then b (Fin.find (fun k ↦ x (σ k) = a k) h) else 1 + b (Fin.last n)

-- The first `m` variables in the order `σ`.
private def firstVars (σ : Equiv.Perm (Fin (n + 1))) (m : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun v ↦ (σ.symm v : ℕ) < m

-- The coefficient at `S` of the product of the affine factors `x_v + a_{σ⁻¹ v}` of the first
-- `m` variables.
private def prefixCoeff (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → ZMod 2) (m : ℕ)
    (S : Finset (Fin (n + 1))) : ZMod 2 :=
  if S ⊆ firstVars σ m then ∏ v ∈ firstVars σ m \ S, a (σ.symm v) else 0

-- Membership in the first `m` variables.
private theorem mem_firstVars {σ : Equiv.Perm (Fin (n + 1))} {m : ℕ} {v : Fin (n + 1)} :
    v ∈ firstVars σ m ↔ (σ.symm v : ℕ) < m := by
  simp [firstVars]

-- The first `r` variables lie among the first `m` exactly when `r ≤ m`, for `r ≤ n + 1`.
private theorem firstVars_subset_iff (σ : Equiv.Perm (Fin (n + 1))) {r : ℕ} (hr : r ≤ n + 1)
    (m : ℕ) : firstVars σ r ⊆ firstVars σ m ↔ r ≤ m := by
  constructor
  · intro h
    by_contra hrm
    have hlt : r - 1 < n + 1 := by omega
    have hv : σ ⟨r - 1, hlt⟩ ∈ firstVars σ r := by
      rw [mem_firstVars, Equiv.symm_apply_apply]
      simp only
      omega
    have := mem_firstVars.1 (h hv)
    rw [Equiv.symm_apply_apply] at this
    simp only at this
    omega
  · intro h v hv
    rw [mem_firstVars] at hv ⊢
    omega

-- All variables come among the first `n + 1`.
private theorem firstVars_univ (σ : Equiv.Perm (Fin (n + 1))) : firstVars σ (n + 1) = univ := by
  ext v
  simp [mem_firstVars, (σ.symm v).isLt]

-- The nested canalyzing function as a combination of products of affine factors.
private theorem ncf_eq (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2)
    (x : Fin (n + 1) → ZMod 2) :
    ncf σ a b x =
      ∑ k : Fin (n + 1), b k * (∏ v ∈ firstVars σ k, (x v + a (σ.symm v)) +
          ∏ v ∈ firstVars σ ((k : ℕ) + 1), (x v + a (σ.symm v))) +
        (1 + b (Fin.last n)) * ∏ v ∈ firstVars σ (n + 1), (x v + a (σ.symm v)) := by
  have h01 : ∀ u w : ZMod 2, u ≠ w → u + w = 1 := by decide
  have h00 : ∀ u : ZMod 2, u + u = 0 := by decide
  by_cases hx : ∃ k, x (σ k) = a k
  · set k0 := Fin.find (fun k ↦ x (σ k) = a k) hx with hk0
    have hQ : ∀ m : ℕ, ∏ v ∈ firstVars σ m, (x v + a (σ.symm v)) =
        if m ≤ (k0 : ℕ) then 1 else 0 := by
      intro m
      split_ifs with hm
      · refine prod_eq_one fun v hv ↦ h01 _ _ ?_
        have hlt : σ.symm v < k0 := by
          rw [Fin.lt_def]
          exact lt_of_lt_of_le (mem_firstVars.1 hv) hm
        have := Fin.find_min hx hlt
        rwa [Equiv.apply_symm_apply] at this
      · refine prod_eq_zero (i := σ k0) ?_ ?_
        · rw [mem_firstVars, Equiv.symm_apply_apply]
          omega
        · rw [Equiv.symm_apply_apply, Fin.find_spec hx]
          exact h00 _
    rw [ncf, dite_eq_left hx, ← hk0]
    simp only [hQ]
    rw [ite_eq_right (by omega : ¬ (n + 1 ≤ (k0 : ℕ))), mul_zero, add_zero,
      sum_eq_single k0]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [Fin.lt_def] at h
        rw [ite_eq_left (by omega), ite_eq_left (by omega), h00, mul_zero]
      · rw [Fin.lt_def] at h
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
    · simp
  · have hQ : ∀ m : ℕ, ∏ v ∈ firstVars σ m, (x v + a (σ.symm v)) = 1 := by
      intro m
      refine prod_eq_one fun v _ ↦ h01 _ _ ?_
      push Not at hx
      have := hx (σ.symm v)
      rwa [Equiv.apply_symm_apply] at this
    rw [ncf, dite_eq_right hx]
    simp only [hQ, h00, mul_zero, sum_const_zero, zero_add, mul_one]

-- The coefficients of a nested canalyzing function through the prefix coefficients.
private theorem coeff_ncf (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2)
    (S : Finset (Fin (n + 1))) :
    coeff (ncf σ a b) S =
      ∑ k : Fin (n + 1), b k * (prefixCoeff σ a k S + prefixCoeff σ a ((k : ℕ) + 1) S) +
        (1 + b (Fin.last n)) * prefixCoeff σ a (n + 1) S := by
  have hc : ∀ m : ℕ, ∑ T ∈ S.powerset, ∏ v ∈ firstVars σ m,
      ((if v ∈ T then (1 : ZMod 2) else 0) + a (σ.symm v)) = prefixCoeff σ a m S :=
    fun m ↦ coeff_prod_add (firstVars σ m) (fun v ↦ a (σ.symm v)) S
  simp only [coeff, ncf_eq, sum_add_distrib]
  rw [sum_comm]
  simp only [← mul_sum, sum_add_distrib, hc]

-- Every prefix coefficient at `S` factors through the completion of `S`.
private theorem prefixCoeff_eq_mul (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → ZMod 2)
    (S : Finset (Fin (n + 1))) (m : ℕ) :
    prefixCoeff σ a m S =
      (∏ v ∈ completion σ S \ S, a (σ.symm v)) * prefixCoeff σ a m (completion σ S) := by
  have hSD : S ⊆ completion σ S := fun w hw ↦ by
    simp only [completion, mem_filter, mem_univ, true_and]
    exact ⟨w, hw, le_rfl⟩
  have hiff : S ⊆ firstVars σ m ↔ completion σ S ⊆ firstVars σ m := by
    refine ⟨fun h v hv ↦ ?_, fun h ↦ hSD.trans h⟩
    simp only [completion, mem_filter, mem_univ, true_and] at hv
    obtain ⟨w, hw, hle⟩ := hv
    exact mem_firstVars.2 (lt_of_le_of_lt (Fin.le_def.1 hle) (mem_firstVars.1 (h hw)))
  unfold prefixCoeff
  by_cases hm : S ⊆ firstVars σ m
  · rw [ite_eq_left hm, ite_eq_left (hiff.1 hm), ← prod_union]
    · congr 1
      ext v
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro ⟨hv, hvS⟩
        by_cases hvD : v ∈ completion σ S
        · exact Or.inl ⟨hvD, hvS⟩
        · exact Or.inr ⟨hv, hvD⟩
      · rintro (⟨hvD, hvS⟩ | ⟨hv, hvD⟩)
        · exact ⟨hiff.1 hm hvD, hvS⟩
        · exact ⟨hv, fun hvS ↦ hvD (hSD hvS)⟩
    · exact disjoint_left.2 fun v h1 h2 ↦ (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.2 hm), mul_zero]

-- Every coefficient of a nested canalyzing function factors through the completion of its set.
private theorem coeff_ncf_eq_mul (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2)
    (S : Finset (Fin (n + 1))) :
    coeff (ncf σ a b) S =
      (∏ v ∈ completion σ S \ S, a (σ.symm v)) * coeff (ncf σ a b) (completion σ S) := by
  rw [coeff_ncf, coeff_ncf]
  simp only [prefixCoeff_eq_mul σ a S]
  rw [mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun k _ ↦ by rw [← mul_add, mul_left_comm]
  · exact mul_left_comm _ _ _

-- The top coefficient of a nested canalyzing function is `1`.
private theorem coeff_ncf_univ (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2) :
    coeff (ncf σ a b) univ = 1 := by
  have hpc : ∀ m : ℕ, prefixCoeff σ a m univ = if n + 1 ≤ m then 1 else 0 := by
    intro m
    unfold prefixCoeff
    have hsub := firstVars_subset_iff σ (le_refl (n + 1)) m
    rw [firstVars_univ σ] at hsub
    by_cases hm : n + 1 ≤ m
    · rw [ite_eq_left (hsub.2 hm), ite_eq_left hm]
      exact prod_eq_one fun v hv ↦ absurd (mem_univ v) (mem_sdiff.1 hv).2
    · rw [ite_eq_right (mt hsub.1 hm), ite_eq_right hm]
  rw [coeff_ncf]
  simp only [hpc]
  rw [ite_eq_left (le_refl _), sum_eq_single (Fin.last n)]
  · have h1 : ∀ u : ZMod 2, u + (1 + u) = 1 := by decide
    simp only [Fin.val_last, le_refl, ite_true, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
      one_ne_zero, ite_false, zero_add, mul_one]
    exact h1 _
  · intro k _ hk
    have hkn : (k : ℕ) < n := by
      have := k.isLt
      have : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext (by simp [h]))
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
  · simp

-- A variable in the completion of a set but not in the set is not the last one.
private theorem symm_ne_last_of_mem (σ : Equiv.Perm (Fin (n + 1))) {S : Finset (Fin (n + 1))}
    {v : Fin (n + 1)} (hv : v ∈ completion σ S \ S) : σ.symm v ≠ Fin.last n := by
  rw [mem_sdiff] at hv
  obtain ⟨hvD, hvS⟩ := hv
  simp only [completion, mem_filter, mem_univ, true_and] at hvD
  obtain ⟨w, hw, hle⟩ := hvD
  intro hlast
  have hw' : σ.symm w = σ.symm v := by
    rw [hlast] at hle ⊢
    exact le_antisymm (Fin.le_last _) hle
  rw [σ.symm.injective hw'] at hw
  exact hvS hw

-- The coefficient of the set of all variables but one, not the last, is its canalyzing input.
private theorem coeff_ncf_erase (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2)
    (v : Fin (n + 1)) (hv : σ.symm v ≠ Fin.last n) :
    coeff (ncf σ a b) (univ.erase v) = a (σ.symm v) := by
  have hD : completion σ (univ.erase v) = univ := by
    refine eq_univ_of_forall fun u ↦ ?_
    simp only [completion, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
    refine ⟨σ (Fin.last n), fun h ↦ hv (by rw [← h, Equiv.symm_apply_apply]), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Fin.le_last _
  rw [coeff_ncf_eq_mul, hD, sdiff_erase_self (mem_univ v), prod_singleton, coeff_ncf_univ, mul_one]

-- The completion of a nonempty set is a set of first variables.
private theorem completion_eq_firstVars (σ : Equiv.Perm (Fin (n + 1))) {S : Finset (Fin (n + 1))}
    (hS : S.Nonempty) : ∃ r ≤ n + 1, completion σ S = firstVars σ r := by
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image (fun w ↦ σ.symm w) hS
  refine ⟨(σ.symm w : ℕ) + 1, by have := (σ.symm w).isLt; omega, ?_⟩
  ext v
  simp only [completion, mem_filter, mem_univ, true_and, mem_firstVars]
  constructor
  · rintro ⟨w', hw', hle⟩
    have := hmax w' hw'
    rw [Fin.le_def] at hle this
    omega
  · intro h
    exact ⟨w, hw, Fin.le_def.2 (by omega)⟩

-- The prefix coefficients at a set of first variables, one step at a time.
private theorem prefixCoeff_firstVars (σ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → ZMod 2)
    (k : Fin (n + 1)) (m : ℕ) :
    prefixCoeff σ a m (firstVars σ k) =
      (if m = k then 1 else 0) + a k * prefixCoeff σ a m (firstVars σ ((k : ℕ) + 1)) := by
  have hk0 : (k : ℕ) ≤ n + 1 := by have := k.isLt; omega
  have hk1 : (k : ℕ) + 1 ≤ n + 1 := k.isLt
  unfold prefixCoeff
  rcases lt_trichotomy m k with hm | hm | hm
  · rw [ite_eq_right (mt (firstVars_subset_iff σ hk0 m).1 (by omega)), ite_eq_right (by omega),
      ite_eq_right (mt (firstVars_subset_iff σ hk1 m).1 (by omega)), mul_zero, add_zero]
  · rw [ite_eq_left ((firstVars_subset_iff σ hk0 m).2 (by omega)), ite_eq_left hm,
      ite_eq_right (mt (firstVars_subset_iff σ hk1 m).1 (by omega)), mul_zero, add_zero, hm]
    exact prod_eq_one fun v hv ↦ absurd (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
  · rw [ite_eq_left ((firstVars_subset_iff σ hk0 m).2 (by omega)), ite_eq_right (by omega),
      ite_eq_left ((firstVars_subset_iff σ hk1 m).2 (by omega)), zero_add]
    have hins : firstVars σ m \ firstVars σ k =
        insert (σ k) (firstVars σ m \ firstVars σ ((k : ℕ) + 1)) := by
      ext v
      simp only [mem_sdiff, mem_insert, mem_firstVars]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hvk : σ.symm v = k
        · left
          rw [← hvk, Equiv.apply_symm_apply]
        · right
          have : (σ.symm v : ℕ) ≠ k := fun h ↦ hvk (Fin.ext h)
          exact ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · rw [Equiv.symm_apply_apply]
          exact ⟨hm, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [hins, prod_insert (by simp [mem_firstVars]), Equiv.symm_apply_apply]

-- The coefficient of a nested canalyzing function at a set of first variables, one step at a
-- time.
private theorem coeff_ncf_firstVars (σ : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1) → ZMod 2)
    (k : Fin (n + 1)) :
    coeff (ncf σ a b) (firstVars σ k) =
      (b k + ∑ j : Fin (n + 1), if (j : ℕ) + 1 = k then b j else 0) +
        a k * coeff (ncf σ a b) (firstVars σ ((k : ℕ) + 1)) := by
  rw [coeff_ncf, coeff_ncf]
  simp only [prefixCoeff_firstVars σ a k]
  rw [ite_eq_right (by have := k.isLt; omega : ¬ (n + 1 = (k : ℕ))), zero_add]
  have hb : b k = ∑ j : Fin (n + 1), if (j : ℕ) = k then b j else 0 := by
    rw [sum_eq_single k]
    · simp
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (Fin.ext h)
    · simp
  have hsplit : ∀ j : Fin (n + 1),
      b j * ((if (j : ℕ) = k then 1 else 0) + a k * prefixCoeff σ a j (firstVars σ ((k : ℕ) + 1)) +
        ((if (j : ℕ) + 1 = k then 1 else 0) +
          a k * prefixCoeff σ a ((j : ℕ) + 1) (firstVars σ ((k : ℕ) + 1)))) =
      ((if (j : ℕ) = k then b j else 0) + if (j : ℕ) + 1 = k then b j else 0) +
        a k * (b j * (prefixCoeff σ a j (firstVars σ ((k : ℕ) + 1)) +
          prefixCoeff σ a ((j : ℕ) + 1) (firstVars σ ((k : ℕ) + 1)))) := by
    intro j
    split_ifs <;> ring
  rw [sum_congr rfl fun j _ ↦ hsplit j, sum_add_distrib, sum_add_distrib, ← hb, ← mul_sum,
    mul_add (a k)]
  ring

/-- **Coefficient characterisation of nested canalyzing functions.** For $n + 1$ Boolean
variables $x$, an order $\sigma$ of them (with $\sigma(k)$ the variable in position $k$) and a
Boolean function $h$ with values in $\mathbb F_2$, write $c_S = \sum_{T \subseteq S} h(\mathbf 1_T)$
for the coefficient of a set $S$ of variables, where $\mathbf 1_T$ is the point with coordinate $1$
at the variables of $T$ and $0$ elsewhere. Then there are canalyzing inputs $a_0, \dots, a_n$ and
canalyzed outputs $b_0, \dots, b_n$ such that $h(x)$ is $b_k$ for the first position $k$ with
$x_{\sigma(k)} = a_k$, and $1 + b_n$ if there is no such position, if and only if $c_V = 1$ for
the set $V$ of all variables and, for every nonempty proper subset $S$ of $V$,

$$c_S = c_{[r_S^\sigma]} \prod_{v \in [r_S^\sigma] \setminus S} c_{V \setminus \{v\}},$$

where $[r_S^\sigma]$ is the set of the variables up to the $\sigma$-largest variable
$r_S^\sigma$ of $S$.

Source: as stated on the repository page
[Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/gene-regulatory-network-dynamics/canalizing-boolean-networks/algebraic-variety-of-nested-canalyzing-functions-and-models-fitting-data.md),
which credits [F. Hinkelmann and A. S. Jarrah, *Inferring Biologically Relevant Models: Nested
Canalyzing Functions* (Section 2 (definition, coefficient theorem and variety) and Section 3
(ideal of nested canalyzing models fitting data))][hinkelmann2012inferring] (not read;
unverified). -/
theorem exists_eq_ncf_iff (σ : Equiv.Perm (Fin (n + 1))) (h : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    (∃ a b, h = ncf σ a b) ↔ coeff h univ = 1 ∧
      ∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ univ →
        coeff h S =
          coeff h (completion σ S) * ∏ v ∈ completion σ S \ S, coeff h (univ.erase v) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨coeff_ncf_univ σ a b, fun S _ _ ↦ ?_⟩
    rw [coeff_ncf_eq_mul σ a b S, mul_comm]
    congr 1
    exact prod_congr rfl fun v hv ↦ (coeff_ncf_erase σ a b v (symm_ne_last_of_mem σ hv)).symm
  · rintro ⟨hu, hrel⟩
    set a : Fin (n + 1) → ZMod 2 := fun j ↦ coeff h (univ.erase (σ j)) with ha
    set d : Fin (n + 1) → ZMod 2 := fun k ↦
      coeff h (firstVars σ k) + a k * coeff h (firstVars σ ((k : ℕ) + 1)) with hd
    set b : Fin (n + 1) → ZMod 2 := fun k ↦ ∑ i ∈ univ.filter (· ≤ k), d i with hb
    have hbrec : ∀ k : Fin (n + 1),
        b k + (∑ j : Fin (n + 1), if (j : ℕ) + 1 = k then b j else 0) = d k := by
      intro k
      by_cases hk : (k : ℕ) = 0
      · have h1 : univ.filter (· ≤ k) = {k} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hi
            rw [Fin.le_def] at hi
            exact Fin.ext (by omega)
          · rintro rfl
            exact le_rfl
        have h2 : (∑ j : Fin (n + 1), if (j : ℕ) + 1 = k then b j else 0) = 0 :=
          sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
        rw [h2, add_zero]
        simp only [hb, h1, sum_singleton]
      · set k' : Fin (n + 1) := ⟨k - 1, by have := k.isLt; omega⟩ with hk'
        have h1 : univ.filter (· ≤ k) = insert k (univ.filter (· ≤ k')) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, hk', Fin.ext_iff]
          omega
        have hknot : k ∉ univ.filter (· ≤ k') := by
          simp only [mem_filter, mem_univ, true_and, Fin.le_def, hk']
          omega
        have h2 : (∑ j : Fin (n + 1), if (j : ℕ) + 1 = k then b j else 0) = b k' := by
          rw [sum_eq_single k']
          · exact ite_eq_left (by simp only [hk']; omega)
          · intro j _ hj
            refine ite_eq_right fun h ↦ hj (Fin.ext ?_)
            simp only [hk']
            omega
          · simp
        rw [h2]
        change (∑ i ∈ univ.filter (· ≤ k), d i) + ∑ i ∈ univ.filter (· ≤ k'), d i = d k
        rw [h1, sum_insert hknot, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hpref : ∀ t r : ℕ, r + t = n + 1 →
        coeff (ncf σ a b) (firstVars σ r) = coeff h (firstVars σ r) := by
      intro t
      induction t with
      | zero =>
        intro r hr
        rw [add_zero] at hr
        subst hr
        rw [firstVars_univ, coeff_ncf_univ, hu]
      | succ t ih =>
        intro r hr
        have hrn : r < n + 1 := by omega
        have e := coeff_ncf_firstVars σ a b ⟨r, hrn⟩
        simp only at e
        rw [e, ih (r + 1) (by omega), hbrec ⟨r, hrn⟩]
        simp only [hd]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine ⟨a, b, eq_of_coeff_eq fun S ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have h0 : firstVars σ 0 = ∅ := by
        ext v
        simp [mem_firstVars]
      rw [← h0, hpref (n + 1) 0 (by omega)]
    · by_cases hSu : S = univ
      · subst hSu
        rw [hu, coeff_ncf_univ]
      · obtain ⟨r, hr, hD⟩ := completion_eq_firstVars σ hS
        rw [hrel S hS hSu, coeff_ncf_eq_mul σ a b S, hD, hpref (n + 1 - r) r (by omega), mul_comm]
        congr 1
        refine prod_congr rfl fun v _ ↦ ?_
        simp only [ha, Equiv.apply_symm_apply]

end NestedCanalyzing

end Domains.Biology.SystemsBiology.NestedCanalyzing
