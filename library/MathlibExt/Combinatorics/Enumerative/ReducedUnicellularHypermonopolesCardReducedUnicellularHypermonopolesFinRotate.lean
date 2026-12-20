/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesGenusBounds
public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesVanishing
public import MathlibExt.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.UnicellularHypermonopolesFinRotate
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Group

/-!
# Counting reduced unicellular hypermonopoles with a cyclic vertex permutation

We prove `MetaMathlibExt.card_reduced_unicellular_hypermonopoles_finRotate`: the number of
fixed-point-free permutations `α` of `Fin n` such that `α⁻¹ * finRotate n` has one cycle and
`α` has `k` cycles is `∑ i < k, (-1) ^ i * n.choose i * cyclicProductNumber (n - i) (k - i)`.

The proof is an inclusion–exclusion over the set `S` of points that `α` is required to fix.
For any permutation `σ` with one cycle, the number of `α` fixing `S` pointwise with
`α⁻¹ * σ` having one cycle and `α` having `k` cycles is `cyclicProductNumber (n - #S) (k - #S)`
when `#S ≤ k` and `#S < n`. Conjugation moves a fixed point to `0`. Removing the point `0`
with `Equiv.Perm.decomposeFin` removes one cycle of `α` and keeps the face cycle. The empty
case is the unreduced count `MetaMathlibExt.card_unicellular_hypermonopoles_finRotate`. When
`k ≤ #S` the count vanishes, because `α` would then be the identity.

## References

* Robert Cori and Gábor Hetyei, *On Reduced Unicellular Hypermonopoles*, Journal of Integer
  Sequences 28 (2025), Article 25.3.3, Proposition 12.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

section Helpers

open Equiv.Perm

private theorem cycleCount_eq_cycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleQuotientCount σ = Multiset.card σ.cycleType + (n - σ.cycleType.sum) := by
  rw [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Fintype.card_fin]

private theorem cycleCount_conj {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    cycleQuotientCount (g * σ * g⁻¹) = cycleQuotientCount σ := by
  rw [cycleCount_eq_cycleType, cycleCount_eq_cycleType, Equiv.Perm.cycleType_conj]

private theorem cycleCount_fin_zero (σ : Equiv.Perm (Fin 0)) : cycleQuotientCount σ = 0 := by
  rw [cycleQuotientCount]
  exact Nat.card_of_isEmpty

/-- A permutation with exactly one cycle has the cycle type of `finRotate n`. -/
private theorem cycleType_eq_of_cycleCount_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : cycleQuotientCount σ = 1) : σ.cycleType = (finRotate n).cycleType := by
  match n, σ, hσ with
  | 0, σ, hσ =>
    rw [cycleCount_fin_zero] at hσ
    exact absurd hσ zero_ne_one
  | 1, σ, _ =>
    congr 1
    exact Subsingleton.elim _ _
  | m + 2, σ, hσ =>
    rw [cycleCount_eq_cycleType] at hσ
    have hsum : σ.cycleType.sum ≤ m + 2 := by
      simpa only [Fintype.card_fin] using σ.sum_cycleType_le
    have hcard : Multiset.card σ.cycleType = 1 := by
      have hne : Multiset.card σ.cycleType ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hσ
        omega
      omega
    obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hcard
    rw [hr, Multiset.sum_singleton] at hsum hσ
    rw [Multiset.card_singleton] at hσ
    rw [hr, cycleType_finRotate, show r = m + 2 by omega]

/-- The number of permutations `α` fixing `S` pointwise such that `α⁻¹ * σ` has one cycle and
`α` has `k` cycles. -/
private noncomputable def fixCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) : ℕ :=
  Fintype.card {α : Equiv.Perm (Fin n) //
    cycleQuotientCount (α⁻¹ * σ) = 1 ∧ cycleQuotientCount α = k ∧ ∀ i ∈ S, α i = i}

private theorem fixCount_conj {n : ℕ} (g σ : Equiv.Perm (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) :
    fixCount (g * σ * g⁻¹) k (S.map g.toEmbedding) = fixCount σ k S := by
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv fun α ↦ ?_)
  have hmul : (g * α * g⁻¹)⁻¹ * (g * σ * g⁻¹) = g * (α⁻¹ * σ) * g⁻¹ := by group
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  rw [hmul, cycleCount_conj, cycleCount_conj]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h i hi
    rw [Finset.mem_map_equiv] at hi
    have := h _ hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, this,
      Equiv.apply_symm_apply]
  · intro h i hi
    have := h (g i) (by rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact hi)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] at this
    exact g.injective this

private theorem fixCount_empty {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : cycleQuotientCount σ = 1) (k : ℕ) :
    fixCount σ k ∅ = cyclicProductNumber n k := by
  obtain ⟨g, hg⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (cycleType_eq_of_cycleCount_eq_one σ hσ).symm)
  rw [← hg, ← Finset.map_empty g.toEmbedding, fixCount_conj, fixCount,
    ← card_unicellular_hypermonopoles_finRotate n k]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun α ↦ by simp)

private theorem decomposeFin_symm_zero_mul {m : ℕ} (β τ : Equiv.Perm (Fin m)) (q : Fin m) :
    decomposeFin.symm (0, β) * decomposeFin.symm ((β⁻¹ q).succ, β⁻¹ * τ) =
      decomposeFin.symm (q.succ, τ) := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp [decomposeFin_symm_apply_zero, decomposeFin_symm_apply_succ]
  · by_cases h : τ j = q
    · simp [decomposeFin_symm_apply_succ, h]
    · simp [decomposeFin_symm_apply_succ, Equiv.swap_apply_def, h, Fin.succ_ne_zero]

/-- A permutation with one cycle on at least two points has no fixed point. -/
private theorem apply_zero_ne_zero {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : cycleQuotientCount σ = 1) : σ 0 ≠ 0 := by
  intro h
  rw [cycleQuotientCount] at hσ
  have hsub := (Nat.card_eq_one_iff_unique.mp hσ).1
  have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) 0 =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (⟨0, hm⟩ : Fin m).succ :=
    Subsingleton.elim _ _
  have hsame : σ.SameCycle 0 (⟨0, hm⟩ : Fin m).succ := Quotient.exact hq
  exact Fin.succ_ne_zero _ (hsame.eq_of_left h).symm

private theorem card_filter_succ_mem {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : 0 ∈ S) :
    (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S).card + 1 = S.card := by
  conv_rhs => rw [← Finset.filter_univ_mem S]
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [h0, add_comm]

/-- Removing the fixed point `0`: the count for `σ` on `m + 1` points with `k + 1` cycles equals
the count for the second component of `decomposeFin σ` with `k` cycles. -/
private theorem fixCount_succ {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : cycleQuotientCount σ = 1) (k : ℕ) (S : Finset (Fin (m + 1))) (h0 : 0 ∈ S) :
    cycleQuotientCount (decomposeFin σ).2 = 1 ∧
      fixCount σ (k + 1) S =
        fixCount (decomposeFin σ).2 k (Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S) := by
  have hσe : σ = decomposeFin.symm ((decomposeFin σ).1, (decomposeFin σ).2) := by
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  have hfst : (decomposeFin σ).1 = σ 0 := by
    conv_rhs => rw [hσe]
    exact (decomposeFin_symm_apply_zero _ _).symm
  obtain ⟨q, hq⟩ := Fin.eq_succ_of_ne_zero (hfst ▸ apply_zero_ne_zero hm σ hσ)
  rw [hq] at hσe
  set τ := (decomposeFin σ).2
  have hτ : cycleQuotientCount τ = 1 := by
    rw [← hσ, hσe, cycleQuotientCount_decomposeFin_succ]
  refine ⟨hτ, ?_⟩
  have hiff : ∀ β : Equiv.Perm (Fin m),
      (cycleQuotientCount ((decomposeFin.symm (0, β))⁻¹ * σ) = 1 ∧
        cycleQuotientCount (decomposeFin.symm (0, β)) = k + 1 ∧
        ∀ i ∈ S, decomposeFin.symm (0, β) i = i) ↔
      (cycleQuotientCount (β⁻¹ * τ) = 1 ∧ cycleQuotientCount β = k ∧
        ∀ i ∈ Finset.univ.filter fun i : Fin m ↦ i.succ ∈ S, β i = i) := by
    intro β
    have hmul : (decomposeFin.symm (0, β))⁻¹ * σ =
        decomposeFin.symm ((β⁻¹ q).succ, β⁻¹ * τ) := by
      rw [inv_mul_eq_iff_eq_mul, decomposeFin_symm_zero_mul]
      exact hσe
    rw [hmul, cycleQuotientCount_decomposeFin_succ, cycleQuotientCount_decomposeFin_zero]
    refine and_congr Iff.rfl (and_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi
      have := h i.succ hi
      rw [decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply] at this
      exact Fin.succ_injective _ this
    · intro h i hi
      cases i using Fin.cases with
      | zero => exact decomposeFin_symm_apply_zero _ _
      | succ j =>
        rw [decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, h j hi]
  have hfix : ∀ α : Equiv.Perm (Fin (m + 1)), α 0 = 0 →
      decomposeFin.symm (0, (decomposeFin α).2) = α := by
    intro α hα
    have h1 := decomposeFin_symm_apply_zero (decomposeFin α).1 (decomposeFin α).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply, hα] at h1
    rw [h1, Prod.mk.eta, Equiv.symm_apply_apply]
  refine Fintype.card_congr
    { toFun := fun α ↦ ⟨(decomposeFin α.1).2,
        (hiff _).mp (by rw [hfix α.1 (α.2.2.2 0 h0)]; exact α.2)⟩
      invFun := fun β ↦ ⟨decomposeFin.symm (0, β.1), (hiff β.1).mpr β.2⟩
      left_inv := fun α ↦ Subtype.ext (hfix α.1 (α.2.2.2 0 h0))
      right_inv := fun β ↦ Subtype.ext (by simp) }

private theorem fixCount_eq (j : ℕ) :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (S : Finset (Fin n)),
      cycleQuotientCount σ = 1 → S.card = j → j < n → j ≤ k →
        fixCount σ k S = cyclicProductNumber (n - j) (k - j) := by
  induction j with
  | zero =>
    intro n σ k S hσ hS _ _
    rw [Finset.card_eq_zero.mp hS, fixCount_empty σ hσ, Nat.sub_zero, Nat.sub_zero]
  | succ j ih =>
    intro n σ k S hσ hS hjn hjk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : (0 : Fin (m + 1)) ∈ S.map (Equiv.swap x 0).toEmbedding := by
      rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
      exact hx
    have hσ' : cycleQuotientCount (Equiv.swap x 0 * σ * (Equiv.swap x 0)⁻¹) = 1 := by
      rw [cycleCount_conj, hσ]
    obtain ⟨hτ, heq⟩ := fixCount_succ (by omega) _ hσ' k _ h0
    have hcard := card_filter_succ_mem _ h0
    rw [Finset.card_map] at hcard
    rw [← fixCount_conj (Equiv.swap x 0) σ, heq, ih _ _ _ hτ (by omega) (by omega) (by omega)]
    simp only [Nat.add_sub_add_right]

private theorem fixCount_eq_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : k ≤ S.card) : fixCount σ k S = 0 := by
  rw [fixCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨α, _, hα, hfix⟩ ↦ ?_⟩
  have hle : S.card ≤ Fintype.card (Function.fixedPoints α) := by
    rw [← Set.toFinset_card]
    exact Finset.card_le_card fun i hi ↦ Set.mem_toFinset.mpr (hfix i hi)
  have hα' := hα
  rw [cycleQuotientCount_eq] at hα
  have hct : α.cycleType = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [cycleCount_eq_cycleType, hct] at hα'
  simp only [Multiset.card_zero, Multiset.sum_zero, Nat.sub_zero, Nat.zero_add] at hα'
  omega

private theorem cycleCount_finRotate {n : ℕ} (hn : 2 ≤ n) :
    cycleQuotientCount (finRotate n) = 1 := by
  rw [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Fintype.card_fin,
    cycleType_finRotate_of_le hn]
  simp

end Helpers

/-- **Counting reduced unicellular hypermonopoles with a cyclic vertex permutation.** Let
$n \ge 2$ and $k \ge 1$ be natural numbers with $2k \le n$, let $\sigma$ be the cyclic
permutation $i \mapsto i + 1$ (modulo $n$) of $\{0, 1, \dots, n - 1\}$, and write $z(\pi)$ for
the number of cycles of a permutation $\pi$, fixed points included. Let $r(n, k)$ be the number
of permutations $\alpha$ of $\{0, 1, \dots, n - 1\}$ with no fixed point such that
$z(\alpha^{-1} \circ \sigma) = 1$ and $z(\alpha) = k$. Then, in terms of the cyclic product
numbers $H$,

$$r(n, k) = \sum_{i=0}^{k-1} (-1)^i \binom{n}{i} H(n - i, k - i).$$

In the terms of the source, $r(n, k)$ counts the reduced unicellular hypermonopoles
$(\sigma, \alpha)$ with $\sigma = (1, \dots, n)$ and $z(\alpha) = k$.

Source: Robert Cori and Gábor Hetyei, *On Reduced Unicellular Hypermonopoles*, Journal of
Integer Sequences 28 (2025), Article 25.3.3, Proposition 12 (`jis-2025-25.3.3-prop-12`). -/
public theorem card_reduced_unicellular_hypermonopoles_finRotate {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (Fintype.card {α : Equiv.Perm (Fin n) //
      cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ (∀ i, α i ≠ i) ∧
        cycleQuotientCount α = k} : ℤ) =
      ∑ i ∈ Finset.range k,
        (-1) ^ i * (n.choose i : ℤ) * cyclicProductNumber (n - i) (k - i) := by
  classical
  have hIE := Finset.inclusion_exclusion_sum_inf_compl (G := ℤ) Finset.univ
    (fun i : Fin n ↦ Finset.univ.filter fun α : Equiv.Perm (Fin n) ↦ α i = i)
    (fun α ↦ if cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ cycleQuotientCount α = k
      then 1 else 0)
  rw [Finset.sum_boole] at hIE
  have hL : Fintype.card {α : Equiv.Perm (Fin n) //
      cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ (∀ i, α i ≠ i) ∧
        cycleQuotientCount α = k} =
      ((Finset.univ.inf fun i : Fin n ↦
        (Finset.univ.filter fun α : Equiv.Perm (Fin n) ↦ α i = i)ᶜ).filter fun α ↦
          cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ cycleQuotientCount α = k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun α ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_inf, Finset.mem_univ, Finset.mem_compl, true_and,
      forall_const]
    tauto
  have hR : ∀ t : Finset (Fin n),
      (∑ a ∈ t.inf fun i : Fin n ↦ Finset.univ.filter fun α : Equiv.Perm (Fin n) ↦ α i = i,
        if cycleQuotientCount (a⁻¹ * finRotate n) = 1 ∧ cycleQuotientCount a = k
          then (1 : ℤ) else 0) = (fixCount (finRotate n) k t : ℤ) := by
    intro t
    rw [Finset.sum_boole, fixCount, ← Fintype.card_coe]
    congr 1
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun α ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_inf, Finset.mem_univ, true_and]
    tauto
  have hterm : ∀ t : Finset (Fin n), (-1 : ℤ) ^ t.card • (fixCount (finRotate n) k t : ℤ) =
      (-1) ^ t.card *
        (if t.card < k then (cyclicProductNumber (n - t.card) (k - t.card) : ℤ) else 0) := by
    intro t
    rw [smul_eq_mul]
    split_ifs with h
    · rw [fixCount_eq t.card (finRotate n) k t (cycleCount_finRotate hn) rfl (by omega) h.le]
    · rw [fixCount_eq_zero hk hkn _ _ (by omega)]
      simp
  rw [hL, hIE, Finset.sum_congr rfl fun t _ ↦ by rw [hR t, hterm t],
    Finset.sum_powerset_apply_card
      (fun i ↦ (-1 : ℤ) ^ i *
        if i < k then (cyclicProductNumber (n - i) (k - i) : ℤ) else 0),
    Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k ≤ n + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left (Finset.mem_range.mp hi), nsmul_eq_mul]
    ring
  · intro i _ hi
    rw [Finset.mem_range] at hi
    simp [hi]

end

end MetaMathlibExt
