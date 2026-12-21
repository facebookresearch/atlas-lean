/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Powerset

/-!
# Separated points in permutations with uniform cycle length

Remove the cycle of the last marked point. Its other labels are chosen from the unmarked
points, so increasing relabelling of the complement preserves the earlier marks. The binomial
factor for the label choice cancels against the factorials in the differentiated series.
-/

namespace MetaMathlibExt

open Equiv Equiv.Perm Finset PowerSeries

-- The order embedding of the remaining labels preserves the cut just before `z`.
private theorem orderEmbOfFin_lt_mark {N b : ℕ} {B : Finset (Fin N)} (hb : Bᶜ.card = b)
    (z : Fin N) (hB : ∀ y ∈ B, z ≤ y) (i : Fin b) :
    Bᶜ.orderEmbOfFin hb i < z ↔ i.val < z.val := by
  let e := Bᶜ.orderEmbOfFin hb
  have hmap : (Iio i).map e.toEmbedding ⊆ Iio (e i) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact mem_Iio.mpr (e.strictMono (mem_Iio.mp hj))
  constructor
  · intro hi
    have h := card_le_card hmap
    rw [card_map, Fin.card_Iio, Fin.card_Iio] at h
    exact lt_of_le_of_lt h hi
  · intro hi
    by_contra! hz
    have hsub : Iio z ⊆ (Iio i).map e.toEmbedding := by
      intro y hy
      have hyz := mem_Iio.mp hy
      have hyB : y ∉ B := fun h => hyz.not_ge (hB y h)
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := by simpa [e] using hyB
      exact mem_map.mpr ⟨j, mem_Iio.mpr (e.lt_iff_lt.mp (hyz.trans_le hz)), rfl⟩
    have h := card_le_card hsub
    rw [card_map, Fin.card_Iio, Fin.card_Iio] at h
    exact hi.not_ge h

-- On the marked cycle every orbit has size `r`; outside it both conditions descend.
private theorem erase_mark_iff {N b r : ℕ} {B : Finset (Fin N)} (ha : B.card = r)
    (hb : Bᶜ.card = b) (z : Fin N) (hB : ∀ y ∈ B, z ≤ y)
    (σ : Perm (Fin N)) (q : Perm (Fin b)) (hz : univ.filter (σ.SameCycle z) = B)
    (he : ∀ i, (univ.filter (q.SameCycle i)).map (Bᶜ.orderEmbOfFin hb).toEmbedding =
      univ.filter (σ.SameCycle (Bᶜ.orderEmbOfFin hb i))) :
    (IsRCyclePerm r N σ ∧ FirstPointsInDistinctCycles (z.val + 1) N σ) ↔
      (IsRCyclePerm r b q ∧ FirstPointsInDistinctCycles z.val b q) := by
  let e := Bᶜ.orderEmbOfFin hb
  have hsize (i : Fin b) : (univ.filter (σ.SameCycle (e i))).card =
      (univ.filter (q.SameCycle i)).card := by rw [← he i, card_map]
  have hrel (i j : Fin b) : σ.SameCycle (e i) (e j) ↔ q.SameCycle i j := by
    have h := mem_map' e.toEmbedding (a := j) (s := univ.filter (q.SameCycle i))
    rw [he i] at h
    simp only [mem_filter, mem_univ, true_and] at h
    exact h
  have hmarked (i : Fin N) (hi : i < z) : ∃ j, e j = i := by
    have h : i ∉ B := fun h => hi.not_ge (hB i h)
    change i ∈ Set.range e
    simpa [e] using h
  have hmin (i : Fin N) (hi : σ.SameCycle z i) : z ≤ i :=
    hB i (hz ▸ mem_filter.mpr ⟨mem_univ _, hi⟩)
  constructor
  · rintro ⟨hσ, hs⟩
    refine ⟨fun i => (hsize i).symm.trans (hσ _), ?_⟩
    intro i j hi hj hij
    exact e.injective (hs _ _ (Nat.lt_succ_of_lt ((orderEmbOfFin_lt_mark hb z hB i).mpr hi))
      (Nat.lt_succ_of_lt ((orderEmbOfFin_lt_mark hb z hB j).mpr hj)) ((hrel i j).mpr hij))
  · rintro ⟨hq, hs⟩
    constructor
    · intro i
      by_cases hi : i ∈ B
      · have hzi : σ.SameCycle z i := (mem_filter.mp (hz.symm ▸ hi)).2
        have horb : univ.filter (σ.SameCycle i) = univ.filter (σ.SameCycle z) :=
          filter_congr fun _ _ => ⟨hzi.trans, hzi.symm.trans⟩
        rw [horb, hz, ha]
      · obtain ⟨j, rfl⟩ : i ∈ Set.range e := by simpa [e] using hi
        exact (hsize j).trans (hq j)
    · intro i j hi hj hij
      have hi' : i ≤ z := Nat.le_of_lt_succ hi
      have hj' : j ≤ z := Nat.le_of_lt_succ hj
      rcases hi'.eq_or_lt with rfl | hi''
      · exact le_antisymm (hmin _ hij) hj'
      rcases hj'.eq_or_lt with rfl | hj''
      · exact le_antisymm hi' (hmin _ hij.symm)
      obtain ⟨u, rfl⟩ := hmarked i hi''
      obtain ⟨v, rfl⟩ := hmarked j hj''
      exact congrArg e (hs u v ((orderEmbOfFin_lt_mark hb z hB u).mp hi'')
        ((orderEmbOfFin_lt_mark hb z hB v).mp hj'') ((hrel u v).mp hij))

section

variable {R : Type*} [Semiring R] (x : R)

private noncomputable def separatedWeight (r s n : ℕ) : R :=
  ∑ σ ∈ univ.filter (fun σ : Perm (Fin (n + s)) =>
    IsRCyclePerm r (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
    x ^ excedanceCount (n + s) σ

-- The fibre over any choice of the other `r - 1` labels has the same weight.
private theorem separatedWeight_succ (r s n : ℕ) (hr : 1 ≤ r) :
    separatedWeight x r (s + 1) n = n.choose (r - 1) •
      ((∑ p ∈ univ.filter (fun p : Perm (Fin r) => ∀ i j, p.SameCycle i j),
          x ^ excedanceCount r p) * separatedWeight x r s (n - (r - 1))) := by
  let z : Fin (n + (s + 1)) := ⟨s, by omega⟩
  let labels (σ : Perm (Fin (n + (s + 1)))) := (univ.filter (σ.SameCycle z)).erase z
  have hcard : (Ioi z).card = n := by rw [Fin.card_Ioi]; simp [z]
  have hz (σ : Perm (Fin (n + (s + 1)))) : z ∈ univ.filter (σ.SameCycle z) :=
    mem_filter.mpr ⟨mem_univ _, SameCycle.refl _ _⟩
  have hlabels (σ : Perm (Fin (n + (s + 1))))
      (hσ : σ ∈ univ.filter (fun σ =>
        IsRCyclePerm r _ σ ∧ FirstPointsInDistinctCycles (s + 1) _ σ)) :
      labels σ ∈ (Ioi z).powersetCard (r - 1) := by
    obtain ⟨hrσ, hs⟩ := (mem_filter.mp hσ).2
    refine mem_powersetCard.mpr ⟨?_, (card_erase_of_mem (hz σ)).trans (by rw [hrσ z])⟩
    intro i hi
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    rw [mem_Ioi]
    by_contra! h
    exact hne (hs z i (Nat.lt_succ_self s) (Nat.lt_succ_of_le h) (mem_filter.mp hi).2).symm
  unfold separatedWeight
  have hchoose : n.choose (r - 1) = ((Ioi z).powersetCard (r - 1)).card := by
    rw [card_powersetCard, hcard]
  rw [← sum_fiberwise_of_maps_to hlabels, hchoose, ← sum_const]
  apply sum_congr rfl
  intro t ht
  obtain ⟨htz, htr⟩ := mem_powersetCard.mp ht
  have hnot : z ∉ t := fun h => (lt_irrefl z) (mem_Ioi.mp (htz h))
  have ha : (insert z t).card = r := by
    rw [card_insert_of_notMem hnot, htr, Nat.sub_add_cancel hr]
  have hb : (insert z t)ᶜ.card = n - (r - 1) + s := by
    have hle := card_le_card htz
    rw [hcard, htr] at hle
    rw [card_compl, Fintype.card_fin, ha]
    omega
  have hmin (i : Fin (n + (s + 1))) (hi : i ∈ insert z t) : z ≤ i := by
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact (mem_Ioi.mp (htz hi)).le
  simp_rw [labels, erase_eq_iff_eq_insert (hz _) hnot]
  exact sum_excedanceCount_fixedOrbit x (insert z t) ha hb (mem_insert_self _ _) _ _
    (erase_mark_iff ha hb z hmin)

end

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)

private theorem circular_weight (r : ℕ) (hr : 2 ≤ r) :
    (∑ p ∈ univ.filter (fun p : Perm (Fin r) => ∀ i j, p.SameCycle i j),
      x ^ excedanceCount r p) =
      x * ∑ p : Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) p := by
  have h := congrArg (coeff r) (circularRCyclePermEGF_eq x r hr)
  rw [coeff_permExcedanceCycleEGF, coeff_C_mul_X_pow] at h
  have hn : (r.factorial : ℚ) ≠ 0 := by positivity
  simpa [show 0 < r by omega, smul_inv_smul₀ hn] using
    congrArg (fun a : R => (r.factorial : ℚ) • a) h

private noncomputable def markedSeries (r s : ℕ) : PowerSeries R :=
  (derivative (R := R))^[s] (permExcedanceCycleEGF
    (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1)

private theorem coeff_markedSeries (r s n : ℕ) :
    coeff n (markedSeries x r s) = ((n.factorial : ℚ)⁻¹) • separatedWeight x r s n := by
  rw [markedSeries, coeff_iterate_derivative, coeff_permExcedanceCycleEGF,
    ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have h : ((n + 1).ascFactorial s : ℚ) ≠ 0 := by positivity
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ h, one_mul]
  simp only [separatedWeight, one_pow, mul_one]

private theorem markedSeries_succ (r s : ℕ) (hr : 2 ≤ r) :
    markedSeries x r (s + 1) = C x *
      (C ((((r - 1).factorial : ℚ)⁻¹) •
        ∑ σ : Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) * X ^ (r - 1)) *
      markedSeries x r s := by
  ext n
  rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_markedSeries,
    separatedWeight_succ x r s n (by omega), circular_weight x r hr]
  by_cases h : r - 1 ≤ n
  · have hc : (n.choose (r - 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    rw [ite_eq_left h, coeff_markedSeries, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      ← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul, Nat.cast_mul,
      mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel₀ hc, mul_one, mul_smul]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (not_le.mp h), zero_smul, smul_zero,
      mul_zero, mul_zero]

/-- **Derivative formula for $r$-cycle permutations with separated first points.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s$ be natural numbers with $r \ge 2$.
For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances
(indices $i$ with $\sigma(i) > i$), and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call
$\sigma$ an $r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly
$r$ elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$
lie in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(u)$ be the same series
with the inner sum restricted to those $\sigma$ whose first $s$ points are separated. Then the
$s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s A^{(r)}(x,u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 27 (`jis-2025-25.5.7-thm-27`). -/
public theorem rCyclePermEGF_firstPoints_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r s : ℕ) (hr : 2 ≤ r) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1) =
      PowerSeries.C (x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        permExcedanceCycleEGF (IsRCyclePerm r) x 1 := by
  change markedSeries x r s = _
  induction s with
  | zero =>
    have h (n : ℕ) (σ : Perm (Fin n)) : FirstPointsInDistinctCycles 0 n σ := by
      simp [FirstPointsInDistinctCycles]
    simp [markedSeries, permExcedanceCycleEGF, h]
  | succ s ih =>
    rw [markedSeries_succ x r s hr, ih, pow_succ, map_mul, pow_succ]
    ac_rfl

end MetaMathlibExt
