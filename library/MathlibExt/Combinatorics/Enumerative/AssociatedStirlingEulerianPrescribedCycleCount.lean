/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
import Mathlib.Order.Interval.Finset.Fin

/-!
# Prescribed cycle lengths and a fixed cycle count

After differentiation the coefficient index counts unmarked points. Group the permutations
by the unmarked points in the last marked cycle. Splicing that cycle back preserves the
indices of all earlier marks, so each fibre contributes the same product of weights.
-/

namespace MetaMathlibExt

open Equiv Finset PowerSeries

private abbrev prescribed (s k : ℕ) (r : ℕ → ℕ) (n : ℕ) (σ : Perm (Fin n)) : Prop :=
  (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
    (univ.filter (σ.SameCycle i)).card = r i) ∧ cycleQuotientCount σ = k

private lemma cycleSet_eq {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    univ.filter (σ.SameCycle i) = orbitFinset σ i := by
  ext
  simp [mem_orbitFinset]

-- Increasing enumeration fixes an initial segment contained in the set.
private lemma enum_initial {N b s : ℕ} (u : Finset (Fin N)) (hb : u.card = b)
    (hs : s ≤ N) (hu : ∀ i : Fin N, i.val < s → i ∈ u) (i : Fin b) (hi : i.val < s) :
    (u.orderEmbOfFin hb i).val = i.val := by
  let e := u.orderEmbOfFin hb
  change (e i).val = i.val
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨j, hj⟩ : (⟨i.val, hi.trans_le hs⟩ : Fin N) ∈ Set.range e := by
      simpa [e] using hu ⟨i.val, hi.trans_le hs⟩ hi
    have hj' : (e j).val = i.val := congrArg Fin.val hj
    rcases lt_trichotomy j i with h | rfl | h
    · have := ih j h (lt_trans h hi)
      omega
    · exact hj'
    · have hlt : (e i).val < i.val := (show (e i).val < (e j).val from e.strictMono h).trans_eq hj'
      let a : Fin b := ⟨(e i).val, hlt.trans i.isLt⟩
      have he : e a = e i := Fin.ext (ih a hlt (hlt.trans hi))
      exact (ne_of_lt (show a < i from hlt) (e.injective he)).elim

private lemma prescribed_succ_iff {N s k : ℕ} {r : ℕ → ℕ} (σ : Perm (Fin N)) (m : Fin N)
    (hm : m.val = s) (hsize : (orbitFinset σ m).card = r s)
    (hsep : ∀ i : Fin N, i.val < s → i ∉ orbitFinset σ m) :
    prescribed (s + 1) k r N σ ↔ prescribed s k r N σ := by
  constructor
  · rintro ⟨⟨hd, hl⟩, hc⟩
    exact ⟨⟨fun i j hi hj => hd i j (by omega) (by omega),
      fun i hi => hl i (by omega)⟩, hc⟩
  · rintro ⟨⟨hd, hl⟩, hc⟩
    refine ⟨⟨?_, ?_⟩, hc⟩
    · intro i j hi hj hij
      by_cases h : i.val < s
      · by_cases h' : j.val < s
        · exact hd i j h h' hij
        · have : j = m := Fin.ext (by omega)
          subst j
          exact (hsep i h (mem_orbitFinset.mpr hij.symm)).elim
      · have : i = m := Fin.ext (by omega)
        subst i
        by_cases h' : j.val < s
        · exact (hsep j h' (mem_orbitFinset.mpr hij)).elim
        · exact Fin.ext (by omega)
    · intro i hi
      by_cases h : i.val < s
      · exact hl i h
      · have : i = m := Fin.ext (by omega)
        subst i
        rw [cycleSet_eq, hm, hsize]

private lemma prescribed_splice_iff {N a b s k : ℕ} (r : ℕ → ℕ) (B : Finset (Fin N))
    (ha : B.card = a) (hb : Bᶜ.card = b) (hs : s ≤ N) (hsb : s ≤ b)
    (hB : ∀ i : Fin N, i.val < s → i ∉ B) (p : Perm (Fin a)) (q : Perm (Fin b))
    (hp : cycleQuotientCount p = 1) :
    prescribed s (k + 1) r N (spliceBlocks B ha hb p q) ↔ prescribed s k r b q := by
  let e := Bᶜ.orderEmbOfFin hb
  let σ := spliceBlocks B ha hb p q
  have fix (i : Fin b) (hi : i.val < s) : (e i).val = i.val :=
    enum_initial Bᶜ hb hs (fun j hj => mem_compl.mpr (hB j hj)) i hi
  have pre (i : Fin N) (hi : i.val < s) : ∃ j : Fin b, j.val < s ∧ e j = i :=
    ⟨⟨i.val, hi.trans_le hsb⟩, hi, Fin.ext (fix _ hi)⟩
  have same (i j : Fin b) : σ.SameCycle (e i) (e j) ↔ q.SameCycle i j :=
    splice_sameCycle_right B ha hb p q i j
  have size (i : Fin b) : (univ.filter (σ.SameCycle (e i))).card =
      (univ.filter (q.SameCycle i)).card := by
    rw [cycleSet_eq, cycleSet_eq, ← spliceBlocks_orbit_right B ha hb p q, card_map]
  unfold prescribed
  rw [cycleQuotientCount_splice, hp, add_comm 1, Nat.add_right_cancel_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨hd, hl⟩
    refine ⟨fun i j hi hj h => e.injective (hd _ _ ((fix i hi).trans_lt hi)
      ((fix j hj).trans_lt hj) ((same i j).mpr h)), ?_⟩
    intro i hi
    rw [← size, hl _ ((fix i hi).trans_lt hi), fix i hi]
  · rintro ⟨hd, hl⟩
    constructor
    · intro i j hi hj h
      obtain ⟨u, hu, rfl⟩ := pre i hi
      obtain ⟨v, hv, rfl⟩ := pre j hj
      exact congrArg e (hd u v hu hv ((same u v).mp h))
    · intro i hi
      obtain ⟨u, hu, rfl⟩ := pre i hi
      rw [size, hl u hu, fix u hu]

private lemma sum_fixed_cycle {R : Type*} [Semiring R] (x : R) {N b s k : ℕ}
    (r : ℕ → ℕ) (m : Fin N)
    (hm : m.val = s) (t : Finset (Fin N)) (ht : t ⊆ Ioi m)
    (ha : (insert m t).card = r s) (hb : (insert m t)ᶜ.card = b) (hsb : s ≤ b) :
    ∑ σ ∈ (univ.filter (prescribed (s + 1) (k + 1) r N)).filter
        (fun σ => (orbitFinset σ m).erase m = t), x ^ excedanceCount N σ =
      (∑ p ∈ univ.filter (fun p : Perm (Fin (r s)) => 0 < r s ∧ ∀ i j, p.SameCycle i j),
        x ^ excedanceCount (r s) p) *
      ∑ q ∈ univ.filter (prescribed s k r b), x ^ excedanceCount b q := by
  let B := insert m t
  have hmt : m ∉ t := fun h => (lt_irrefl m) (mem_Ioi.mp (ht h))
  have hB (i : Fin N) (hi : i.val < s) : i ∉ B := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · omega
    · have := mem_Ioi.mp (ht h)
      omega
  have horb (σ : Perm (Fin N)) : (orbitFinset σ m).erase m = t ↔ orbitFinset σ m = B := by
    constructor
    · intro h
      exact (insert_erase (mem_orbitFinset.mpr (Perm.SameCycle.refl σ m))).symm.trans
        (congrArg (insert m) h)
    · intro h
      rw [h, erase_insert hmt]
  have hpos : 0 < r s := ha ▸ card_pos.mpr ⟨m, mem_insert_self _ _⟩
  have equiv (p : Perm (Fin (r s))) (q : Perm (Fin b)) (hp : ∀ i j, p.SameCycle i j) :
      prescribed (s + 1) (k + 1) r N (spliceBlocks B ha hb p q) ↔ prescribed s k r b q := by
    have ho := (spliceBlocks_orbit_eq_iff B ha hb p q (mem_insert_self m t)).mpr hp
    rw [prescribed_succ_iff _ m hm ((congrArg card ho).trans ha) (by rw [ho]; exact hB)]
    exact prescribed_splice_iff r B ha hb (by omega) hsb hB p q
      (cycleQuotientCount_circular p hpos hp)
  symm
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun pq _ => spliceBlocks B ha hb pq.1 pq.2) ?_
    (fun _ _ _ _ h => spliceBlocks_injective B ha hb h) ?_ ?_
  · rintro ⟨p, q⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨(equiv p q h.1.2).mpr h.2, (horb _).mpr
      ((spliceBlocks_orbit_eq_iff B ha hb p q (mem_insert_self m t)).mpr h.1.2)⟩
  · intro σ h
    simp only [mem_filter, mem_univ, true_and, horb] at h
    have hinv (i : Fin N) : σ i ∈ B ↔ i ∈ B := by
      rw [← h.2, mem_orbitFinset, mem_orbitFinset, Perm.sameCycle_apply_right]
    let p := restrictBlock B ha σ hinv
    let q := restrictBlock Bᶜ hb σ (fun i => by simpa only [mem_compl] using not_congr (hinv i))
    have he : spliceBlocks B ha hb p q = σ := spliceBlocks_restrictBlock B ha hb σ hinv
    have hp : ∀ i j, p.SameCycle i j :=
      (spliceBlocks_orbit_eq_iff B ha hb p q (mem_insert_self m t)).mp (by rw [he, h.2])
    refine ⟨(p, q), ?_, he⟩
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact ⟨⟨hpos, hp⟩, (equiv p q hp).mp (he.symm ▸ h.1)⟩
  · intro pq _
    rw [spliceBlocks_excedances, pow_add]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma circular_weight (x : R) (a : ℕ) (ha : 2 ≤ a) :
    ∑ p ∈ univ.filter (fun p : Perm (Fin a) => 0 < a ∧ ∀ i j, p.SameCycle i j),
        x ^ excedanceCount a p =
      x * ∑ σ : Perm (Fin (a - 1)), x ^ excedanceCount (a - 1) σ := by
  have h := congrArg (coeff a) (circularRCyclePermEGF_eq x a ha)
  simp only [coeff_permExcedanceCycleEGF, one_pow, mul_one, and_true, coeff_C_mul_X_pow,
    ite_true] at h
  exact (smul_right_inj (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a) :
    (a.factorial : ℚ) ≠ 0))).mp h

private lemma sum_prescribed_succ (x : R) (n s k : ℕ) (r : ℕ → ℕ) (hr : 2 ≤ r s) :
    ∑ σ ∈ univ.filter (prescribed (s + 1) (k + 1) r (n + (s + 1))),
        x ^ excedanceCount (n + (s + 1)) σ =
      (n.choose (r s - 1) : R) * ((x * ∑ p : Perm (Fin (r s - 1)),
        x ^ excedanceCount (r s - 1) p) *
        ∑ q ∈ univ.filter (prescribed s k r (n - (r s - 1) + s)),
          x ^ excedanceCount (n - (r s - 1) + s) q) := by
  let m : Fin (n + (s + 1)) := ⟨s, by omega⟩
  have hm : m.val = s := rfl
  have hcard : (Ioi m).card = n := by rw [Fin.card_Ioi, hm]; omega
  let T := powersetCard (r s - 1) (Ioi m)
  have hT : T.card = n.choose (r s - 1) := by rw [card_powersetCard, hcard]
  have hmap : ∀ σ ∈ univ.filter (prescribed (s + 1) (k + 1) r (n + (s + 1))),
      (orbitFinset σ m).erase m ∈ T := by
    intro σ h
    obtain ⟨⟨hd, hl⟩, _⟩ := (mem_filter.mp h).2
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      obtain ⟨hne, hsame⟩ := mem_erase.mp hi
      apply mem_Ioi.mpr
      by_contra! hle
      exact hne (hd i m (by omega) (by omega) (mem_orbitFinset.mp hsame).symm)
    · rw [card_erase_of_mem (mem_orbitFinset.mpr (Perm.SameCycle.refl σ m)),
        ← cycleSet_eq, hl _ (by omega), hm]
  rw [← sum_fiberwise_of_maps_to hmap, ← hT, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hsub, ht⟩ := mem_powersetCard.mp ht
  have ha : (insert m t).card = r s := by
    rw [card_insert_of_notMem (fun h => (lt_irrefl m) (mem_Ioi.mp (hsub h))), ht]
    omega
  have hb : (insert m t)ᶜ.card = n - (r s - 1) + s := by
    have := card_le_card hsub
    rw [card_compl, Fintype.card_fin, ha]
    omega
  rw [sum_fixed_cycle x r m hm t hsub ha hb (by omega), circular_weight x _ hr]

private lemma coeff_prescribed_derivative (x : R) (n s k : ℕ) (r : ℕ → ℕ) :
    coeff n ((derivative (R := R))^[s] (permExcedanceCycleEGF (prescribed s k r) x 1)) =
      ((n.factorial : ℚ)⁻¹) • ∑ σ ∈ univ.filter (prescribed s k r (n + s)),
        x ^ excedanceCount (n + s) σ := by
  rw [coeff_iterate_derivative, coeff_permExcedanceCycleEGF, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, ← Nat.factorial_mul_ascFactorial,
    Nat.cast_mul, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos n s).ne'), one_mul]
  simp only [one_pow, mul_one]

private lemma prescribed_step (x : R) (s k : ℕ) (r : ℕ → ℕ) (hr : 2 ≤ r s) :
    (derivative (R := R))^[s + 1]
        (permExcedanceCycleEGF (prescribed (s + 1) (k + 1) r) x 1) =
      C x * (C ((((r s - 1).factorial : ℚ)⁻¹) •
        ∑ p : Perm (Fin (r s - 1)), x ^ excedanceCount (r s - 1) p) * X ^ (r s - 1)) *
        (derivative (R := R))^[s] (permExcedanceCycleEGF (prescribed s k r) x 1) := by
  ext n
  rw [coeff_prescribed_derivative, sum_prescribed_succ x n s k r hr, mul_assoc (C x),
    coeff_C_mul, mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul']
  by_cases h : r s - 1 ≤ n
  · have hc : (n.factorial : ℚ)⁻¹ * n.choose (r s - 1) =
        (((r s - 1).factorial : ℚ)⁻¹) * (((n - (r s - 1)).factorial : ℚ)⁻¹) := by
      have he : (n.choose (r s - 1) : ℚ) * (r s - 1).factorial *
          (n - (r s - 1)).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      field_simp
      linear_combination he
    rw [ite_eq_left h, coeff_prescribed_derivative, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
      ← mul_smul, hc]
    simp only [Algebra.smul_def, map_mul]
    ring
  · simp [h, Nat.choose_eq_zero_of_lt (not_le.mp h)]

/-- **Derivative formula for prescribed cycle lengths through the first $s$ points, with $k$
cycles.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, $s \le k$ natural numbers
and $r : \mathbb{N} \to \mathbb{N}$ with $r(i) \ge 2$ for all $i < s$. For a permutation $\sigma$
of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$
the number of cycles of $\sigma$, fixed points included, and for $m \ge 0$ let
$A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of $\{0, \dots, m-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F_k(x,u)$ be the same series with
the inner sum restricted to the $\sigma$ with $c(\sigma) = k$ in which no two distinct points
less than $s$ lie in the same cycle and each point $i < s$ lies in a cycle of length $r(i)$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(G) = \sum_{m \ge 0} G^m/m!$, then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} F_k(x,u) = x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 63 (`jis-2025-25.5.7-thm-63`). -/
public theorem prescribedCyclePermEGF_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (s k : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i)
    (hk : s ≤ k) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧ cycleQuotientCount σ = k)
          x 1) =
      PowerSeries.C (x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  induction s generalizing k with
  | zero =>
    rw [Nat.sub_zero, ← permEGF_cycleCount_eq x k L hL0 hL]
    simp only [Function.iterate_zero_apply, pow_zero, map_one, range_zero, prod_empty, one_mul]
    ext n
    rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
    simp [FirstPointsInDistinctCycles]
  | succ s ih =>
    obtain _ | k := k
    · omega
    rw [prescribed_step x s k r (hr s (by omega)),
      ih k (fun i hi => hr i (by omega)) (by omega), prod_range_succ, pow_succ, map_mul,
      Nat.succ_sub_succ_eq_sub]
    ring

end MetaMathlibExt
