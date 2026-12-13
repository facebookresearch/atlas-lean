/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Marking long cycles by a scalar

Point at the cycle containing the largest label. Its length must exceed the cutoff, and it
contributes one factor of `q`; the complement is an independently weighted permutation.
The logarithmic derivative at weight `q` is therefore `q` times the logarithmic derivative at
weight one. The constant coefficient fixes the solution of the differential equation.
-/

namespace MetaMathlibExt

open PowerSeries

private theorem long_iff_orbits (r n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm r n σ ↔ ∀ i, r < (orbitFinset σ i).card := by
  have moved (i : Fin n) (hi : σ i ≠ i) : orbitFinset σ i = (σ.cycleOf i).support := by
    ext j
    rw [mem_orbitFinset, Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨fun h => ⟨h, Equiv.Perm.mem_support.mpr hi⟩, And.left⟩
  have fixed (i : Fin n) (hi : σ i = i) : orbitFinset σ i = {i} := by
    ext j
    rw [mem_orbitFinset, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left hi).symm, fun h => h.symm.sameCycle σ⟩
  constructor
  · rintro ⟨hf, hc⟩ i
    by_cases hi : σ i = i
    · simpa [fixed i hi] using hf i hi
    · rw [moved i hi]
      apply hc
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hi)), rfl⟩
  · intro h
    refine ⟨fun i hi => by simpa [fixed i hi] using h i, ?_⟩
    intro k hk
    rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    have hc' := Finset.mem_val.mp hc
    obtain ⟨i, hi⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
    have hm := Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' hi)
    simpa only [Function.comp_apply, Equiv.Perm.cycle_is_cycleOf hi hc', ← moved i hm] using h i

-- `joinChoice` glues the circular permutation on the marked block to the remaining permutation.
private theorem long_join_iff {n j : ℕ} (r : ℕ)
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) (p : CircPerm (j + 1))
    (τ : Equiv.Perm (Fin (n - j))) :
    IsRAssociatedCyclePerm r (n + 1) (joinChoice t p.1 τ) ↔
      r < j + 1 ∧ IsRAssociatedCyclePerm r (n - j) τ := by
  let s := insert (Fin.last n) (t.val.map Fin.castSuccEmb)
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have ha : s.card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, (Finset.mem_powersetCard.mp t.2).2]
  have hb : sᶜ.card = n - j := by rw [Finset.card_compl, ha]; simp
  have hjoin : joinChoice t p.1 τ = spliceBlocks s ha hb p.1 τ := by
    rfl
  rw [hjoin]
  have left (i : Fin (j + 1)) :
      (orbitFinset (spliceBlocks s ha hb p.1 τ) (s.orderEmbOfFin ha i)).card = j + 1 := by
    have h := congrArg Finset.card (spliceBlocks_orbit_left s ha hb p.1 τ i)
    have hu : orbitFinset p.1 i = Finset.univ :=
      Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (p.2.2 i y)
    simpa only [Finset.card_map, hu, Finset.card_univ, Fintype.card_fin] using h.symm
  have right (i : Fin (n - j)) :
      (orbitFinset (spliceBlocks s ha hb p.1 τ) (sᶜ.orderEmbOfFin hb i)).card =
      (orbitFinset τ i).card := by
    simpa only [Finset.card_map] using
      (congrArg Finset.card (spliceBlocks_orbit_right s ha hb p.1 τ i)).symm
  rw [long_iff_orbits, long_iff_orbits]
  constructor
  · intro h
    exact ⟨left 0 ▸ h (s.orderEmbOfFin ha 0), fun i => right i ▸ h (sᶜ.orderEmbOfFin hb i)⟩
  · rintro ⟨hj, hτ⟩ y
    by_cases hy : y ∈ s
    · obtain ⟨i, rfl⟩ : y ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hy
      rwa [left]
    · obtain ⟨i, rfl⟩ : y ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hy
      rw [right]
      exact hτ i

private abbrev Pointed (n : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)), ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
    (CircPerm (j.val + 1) × Equiv.Perm (Fin (n - j.val)))

private noncomputable def assemble {n : ℕ} (c : Pointed n) : Equiv.Perm (Fin (n + 1)) :=
  joinChoice c.2.1 c.2.2.1.val c.2.2.2

private noncomputable def pointedEquiv (n : ℕ) : Pointed n ≃ Equiv.Perm (Fin (n + 1)) := by
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨j, t, p, τ⟩ ⟨j', t', p', τ'⟩ h
    change joinChoice t p.val τ = joinChoice t' p'.val τ' at h
    have ht := joinChoice_label_injective t t' p.val τ p'.val τ' p.2.2 p'.2.2 h
    have hj : j = j' := Subtype.ext ((Finset.mem_powersetCard.mp t.2).2.symm.trans
      ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.2).2))
    subst j'
    have he : t = t' := Subtype.ext ht
    subst t'
    have hp := joinChoice_injective t p.val p'.val τ τ' h
    have he₁ : p = p' := Subtype.ext (congrArg Prod.fst hp)
    have he₂ : τ = τ' := congrArg Prod.snd hp
    subst p' τ'
    rfl
  · intro σ
    have hpos : 0 < cycleQuotientCount σ := by
      unfold cycleQuotientCount
      let : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) := ⟨Quotient.mk _ 0⟩
      exact Nat.card_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨⟨j, t, p, τ⟩, he⟩ := (joinEquiv n k).surjective ⟨σ, hk⟩
    exact ⟨⟨j, t, p, τ.val⟩, congrArg Subtype.val he⟩

variable {R : Type*} [CommRing R]

private noncomputable def longWeight (r : ℕ) (x q : R) {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  if IsRAssociatedCyclePerm r n σ then x ^ excedanceCount n σ * q ^ cycleQuotientCount σ else 0

private noncomputable def singleWeight (r : ℕ) (x : R) {j : ℕ} (p : CircPerm (j + 1)) : R :=
  if r < j + 1 then x ^ excedanceCount (j + 1) p.val else 0

private theorem longWeight_join {n j : ℕ} (r : ℕ) (x q : R)
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) (p : CircPerm (j + 1))
    (τ : Equiv.Perm (Fin (n - j))) :
    longWeight r x q (joinChoice t p.val τ) = (q * singleWeight r x p) * longWeight r x q τ := by
  simp only [longWeight, long_join_iff r t p τ, joinChoice_excedances,
    joinChoice_cycles t p.val τ p.2.2 (rfl : cycleQuotientCount τ = _), pow_add, pow_succ]
  by_cases hj : r < j + 1 <;> by_cases hτ : IsRAssociatedCyclePerm r (n - j) τ <;>
    simp [singleWeight, hj, hτ, mul_comm, mul_assoc, mul_left_comm]

private theorem longWeight_pointing (r : ℕ) (x q : R) (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), longWeight r x q σ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        ((q * ∑ p : CircPerm (j + 1), singleWeight r x p) *
          ∑ τ : Equiv.Perm (Fin (n - j)), longWeight r x q τ) := by
  classical
  have factor (j : ℕ) :
      (∑ p : CircPerm (j + 1), ∑ τ : Equiv.Perm (Fin (n - j)),
        (q * singleWeight r x p) * longWeight r x q τ) =
      (q * ∑ p : CircPerm (j + 1), singleWeight r x p) *
        ∑ τ : Equiv.Perm (Fin (n - j)), longWeight r x q τ := by
    calc
      _ = (∑ p : CircPerm (j + 1), q * singleWeight r x p) *
          ∑ τ : Equiv.Perm (Fin (n - j)), longWeight r x q τ := (Fintype.sum_mul_sum _ _).symm
      _ = _ := by congr 1; rw [Finset.mul_sum]
  calc
    _ = ∑ c : Pointed n, longWeight r x q (assemble c) :=
      ((pointedEquiv n).sum_comp (longWeight r x q)).symm
    _ = ∑ j : ↥(Finset.range (n + 1)),
        ∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
          ∑ p : CircPerm (j.val + 1), ∑ τ : Equiv.Perm (Fin (n - j.val)),
            (q * singleWeight r x p) * longWeight r x q τ := by
      simp only [Pointed, Fintype.sum_sigma, Fintype.sum_prod_type, assemble, longWeight_join]
    _ = _ := by
      simp only [factor, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Fintype.card_fin, nsmul_eq_mul]
      exact Finset.sum_coe_sort (Finset.range (n + 1)) (fun j => (n.choose j : R) *
        ((q * ∑ p : CircPerm (j + 1), singleWeight r x p) *
          ∑ τ : Equiv.Perm (Fin (n - j)), longWeight r x q τ))

variable [Algebra ℚ R]

private noncomputable abbrev longEGF (r : ℕ) (x q : R) :=
  permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x q

private theorem coeff_longEGF (r : ℕ) (x q : R) (n : ℕ) :
    coeff n (longEGF r x q) = ((n.factorial : ℚ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), longWeight r x q σ := by
  simp only [longEGF, coeff_permExcedanceCycleEGF, Finset.sum_filter, longWeight]

private theorem constant_longEGF (r : ℕ) (x q : R) : constantCoeff (longEGF r x q) = 1 := by
  have h : IsRAssociatedCyclePerm r 0 (1 : Equiv.Perm (Fin 0)) := by simp [IsRAssociatedCyclePerm]
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by rw [cycleQuotientCount_eq]; simp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_longEGF]
  simp [Finset.univ_unique, longWeight, h, hc, excedanceCount]

-- This is the derivative of the long single-cycle series, without the scalar cycle marker.
private noncomputable def pointedSeries (r : ℕ) (x : R) : PowerSeries R :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ∑ p : CircPerm (j + 1), singleWeight r x p

private theorem derivative_longEGF (r : ℕ) (x q : R) :
    derivative (longEGF r x q) = (C q * pointedSeries r x) * longEGF r x q := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_longEGF, inv_factorial_succ_smul_mul_succ,
    longWeight_pointing, Finset.smul_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (C q * pointedSeries r x) * coeff b (longEGF r x q)) n]
  apply Finset.sum_congr rfl
  intro j hj
  have h := inv_factorial_smul_mul_inv_factorial_sub_smul (R := R) n j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (q * ∑ p : CircPerm (j + 1), singleWeight r x p)
    (∑ τ : Equiv.Perm (Fin (n - j)), longWeight r x q τ)
  simp only [coeff_C_mul, pointedSeries, coeff_mk, coeff_longEGF, Algebra.smul_def] at h ⊢
  linear_combination -h

/-- **The $q$-analogue for cycles longer than $r$ is a $q$-th power.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $r$ a natural number. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$ and $\operatorname{cyc}(\sigma)$ its number of cycles (fixed points counted as
cycles of length one). Let
$$A^r(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!}
\sum_{\sigma} x^{\operatorname{exc}(\sigma)} q^{\operatorname{cyc}(\sigma)},$$
the inner sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles have
length greater than $r$, and let $A^r(x,u) = A^r(1,x,u)$. If $L$ is a formal power series in
$u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then $A^r(q,x,u) = \exp(qL)$.

This is the paper's $A^r(q,x,u) = (A^r(x,u))^q$, with the power read through the logarithm $L$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 35 (`jis-2025-25.5.7-thm-35`). -/
public theorem rAssociatedPermEGF_q_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  have hu : IsUnit (longEGF r x 1) := isUnit_iff_constantCoeff.mpr (by rw [constant_longEGF]; simp)
  have hd : derivative L = pointedSeries r x := by
    apply hu.mul_right_cancel
    have h := congrArg derivative hL
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL0), derivative_exp, hL] at h
    have h1 := derivative_longEGF r x (1 : R)
    simpa only [map_one, one_mul, mul_comm (derivative L)] using h.trans h1
  apply eq_subst_exp_of_derivative_eq_derivative_mul
  · simp [hL0]
  · exact constant_longEGF r x q
  · simpa [Derivation.leibniz, smul_eq_mul, hd] using derivative_longEGF r x q

end MetaMathlibExt
