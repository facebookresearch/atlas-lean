/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ErdosProblem884.BlockSelection
public import MathlibExt.NumberTheory.ErdosProblem884.GapBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal divisor-gap sums after adjoining a block

A divisor splits into an old cofactor and a subset product. Bound its maximum predecessor
weight by the subset size, and inject the pairs in the prime block into the full divisor list.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps.PrimeBlock
open Finset
open scoped NNReal
variable {M : ℕ} (P : PrimeBlock M)

/-- Integer after adjoining the block. -/
@[expose] public def whole := M * ∏ p ∈ P.primes, p

/-- Divisor represented by a cofactor and a subset. -/
private def value (u : ℕ) (s : Finset ℕ) := u * ∏ q ∈ s, q

/-- Adjoining a block to a positive integer preserves positivity. -/
public theorem whole_pos (hM : 0 < M) : 0 < P.whole :=
  Nat.mul_pos hM (Finset.prod_pos (fun p hp ↦ (P.prime p hp).pos))

private theorem old_subset (hM : 0 < M) : M.divisors ⊆ P.whole.divisors := fun _ hd ↦
  Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right ..), (P.whole_pos hM).ne'⟩

private theorem prime_subset (hM : 0 < M) : P.primes ⊆ P.whole.divisors := fun _ hp ↦
  Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem (fun q : ℕ ↦ q) hp).trans (dvd_mul_left ..),
    (P.whole_pos hM).ne'⟩

private theorem split_divisor {x : ℕ} (hx : x ∈ P.whole.divisors) :
    ∃ u ∈ M.divisors, ∃ s ⊆ P.primes, x = value u s := by
  obtain ⟨hx, hn⟩ := Nat.mem_divisors.mp hx
  change _ ∣ M * ∏ p ∈ P.primes, p at hx
  obtain ⟨u, v, hu, hv, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  have hfac := Nat.primeFactors_prod P.prime
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P.primes, p)
  rw [hfac] at hsq
  have hsub := Nat.primeFactors_mono hv hsq.ne_zero
  rw [hfac] at hsub
  have hM : M ≠ 0 := by intro h; exact hn (by simp [whole, h])
  refine ⟨u, Nat.mem_divisors.mpr ⟨hu, hM⟩, v.primeFactors, hsub, ?_⟩
  rw [value, Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hv)]
  exact heq

private theorem small_is_old {x : ℕ} (hx : x ∈ P.whole.divisors) (hsmall : x ≤ M) :
    x ∈ M.divisors := by
  obtain ⟨u, hu, s, hs, heq⟩ := P.split_divisor hx
  rcases s.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [heq, he]
    simpa [value] using hu
  · have hpd : p ∣ x := heq ▸ (dvd_prod_of_mem (fun q : ℕ ↦ q) hp).trans (dvd_mul_left ..)
    have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hx) hpd
    have hlt := (P.large p (hs hp)).1
    omega


private def lifted (s : Finset ℕ) : Finset ℤ := s.image (Nat.cast : ℕ → ℤ)

private theorem lifted_prod (s : Finset ℕ) : (∏ q ∈ lifted s, q) = ((∏ q ∈ s, q : ℕ) : ℤ) := by
  rw [lifted, prod_image (Nat.cast_injective (R := ℤ)).injOn, Nat.cast_prod]

private theorem lifted_card (s : Finset ℕ) : (lifted s).card = s.card :=
  card_image_of_injective _ (Nat.cast_injective (R := ℤ))

private theorem lifted_gap {s t : Finset ℕ} (hs : s ⊆ P.primes) (ht : t ⊆ P.primes)
    {u v : ℕ} (hu : u ∈ M.divisors) (hv : v ∈ M.divisors) (hlt : value v t < value u s) :
    P.D ^ s.card ≤ value u s - value v t := by
  have big (p : ℤ) (hp : p ∈ lifted P.primes) :
      2 * (M : ℤ) ≤ p ∧ 2 * (P.D : ℤ) ≤ p ∧ 2 * (M * (P.L : ℤ) ^ (lifted P.primes).card) ≤ p := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨h1, h2, h3⟩ := P.large q hq
    rw [lifted_card]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have mesh (p : ℤ) (hp : p ∈ lifted P.primes) (q : ℤ) (hq : q ∈ lifted P.primes) (hne : q ≠ p) :
      (P.D : ℤ) ≤ |q - p| ∧ |q - p| ≤ P.L := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    rcases lt_trichotomy x y with H | rfl | H
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast H.le)), ← Nat.cast_sub H.le]
      exact_mod_cast P.mesh x hx y hy H
    · exact (hne rfl).elim
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast H.le)),
          ← Nat.cast_sub H.le]
      exact_mod_cast P.mesh y hy x hx H
  have hne : (u : ℤ) ≠ v ∨ lifted s ≠ lifted t := by
    by_contra! hn
    have huv := (Nat.cast_inj (R := ℤ)).mp hn.1
    have he := congrArg (fun z : Finset ℤ ↦ ∏ q ∈ z, q) hn.2
    simp only [lifted_prod, Nat.cast_inj] at he
    exact (ne_of_lt hlt) (by simp [value, huv, he])
  have hgap := block_gap (image_mono (f := (Nat.cast : ℕ → ℤ)) hs)
    (image_mono (f := (Nat.cast : ℕ → ℤ)) ht)
    (u := (u : ℤ)) (v := (v : ℤ)) (M := (M : ℤ)) (D := (P.D : ℤ)) (L := (P.L : ℤ))
    (by exact_mod_cast Nat.pos_of_mem_divisors hu)
    (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
      (Nat.dvd_of_mem_divisors hu)))
    (by exact_mod_cast Nat.pos_of_mem_divisors hv)
    (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2)
      (Nat.dvd_of_mem_divisors hv)))
    (by exact_mod_cast P.hD) (by exact_mod_cast P.hL) big mesh hne
  change (P.D : ℤ) ^ (lifted s).card ≤
    |(u : ℤ) * (∏ q ∈ lifted s, q) - v * (∏ q ∈ lifted t, q)| at hgap
  rw [lifted_card, lifted_prod, lifted_prod, ← Nat.cast_mul, ← Nat.cast_mul] at hgap
  change (P.D : ℤ) ^ s.card ≤ |(value u s : ℤ) - (value v t : ℤ)| at hgap
  rw [← Nat.cast_sub hlt.le, abs_of_nonneg (Nat.cast_nonneg _)] at hgap
  exact_mod_cast hgap

private theorem divisor_charge {s : Finset ℕ} (hs : s ⊆ P.primes) {u : ℕ} (hu : u ∈ M.divisors) :
    (charge P.whole.divisors (value u s) : ℝ) ≤ ((P.D : ℝ) ^ s.card)⁻¹ := by
  change charge P.whole.divisors (value u s) ≤ ((P.D : ℝ≥0) ^ s.card)⁻¹
  refine Finset.sup_le fun x hx ↦ ?_
  by_cases hlt : x < value u s
  · obtain ⟨v, hv, t, ht, rfl⟩ := P.split_divisor hx
    apply inv_anti₀ (pow_pos (Nat.cast_pos.mpr P.hD) _)
    exact_mod_cast P.lifted_gap hs ht hu hv hlt
  · simp [weight, Nat.sub_eq_zero_of_le (le_of_not_gt hlt)]


/-- For a positive old integer `M`, the new predecessor charges add at most the number of
old divisors times the sum of the nonempty-subset allowances. -/
public theorem budget_step (hM : 0 < M) : budget P.whole.divisors ≤ budget M.divisors +
    M.divisors.card * ((1 + (P.D : ℝ)⁻¹) ^ P.primes.card - 1) := by
  let A := M.divisors
  let S := P.whole.divisors
  let T := P.primes.powerset.erase ∅
  let F := fun i : ℕ × Finset ℕ ↦ value i.1 i.2
  have hc : S \ A ⊆ (A ×ˢ T).image F := by
    intro y hy
    obtain ⟨hy, hya⟩ := mem_sdiff.mp hy
    obtain ⟨u, hu, t, ht, heq⟩ := P.split_divisor hy
    have hne : t ≠ ∅ := by rintro rfl; exact hya (by simpa [heq, value, A] using hu)
    exact mem_image.mpr ⟨(u, t),
      mem_product.mpr ⟨hu, mem_erase.mpr ⟨hne, mem_powerset.mpr ht⟩⟩, heq.symm⟩
  have newBound : (∑ y ∈ S \ A, (charge S y : ℝ)) ≤
      A.card * ((1 + (P.D : ℝ)⁻¹) ^ P.primes.card - 1) := by
    calc
      _ ≤ ∑ y ∈ (A ×ˢ T).image F, (charge S y : ℝ) := sum_le_sum_of_subset_of_nonneg hc
        (fun y _ _ ↦ (charge S y).coe_nonneg)
      _ ≤ ∑ i ∈ A ×ˢ T, (charge S (F i) : ℝ) :=
        sum_image_le_of_nonneg fun y _ ↦ (charge S y).coe_nonneg
      _ ≤ ∑ i ∈ A ×ˢ T, ((P.D : ℝ) ^ i.2.card)⁻¹ := sum_le_sum fun i hi ↦
        P.divisor_charge (mem_powerset.mp (mem_of_mem_erase (mem_product.mp hi).2))
          (mem_product.mp hi).1
      _ = _ := by simp only [sum_product, T, block_allowance, sum_const, nsmul_eq_mul]
  have oldBound : (∑ y ∈ A, (charge S y : ℝ)) ≤ budget A := by
    refine sum_le_sum fun y hy ↦ ?_
    have hyM := Nat.le_of_dvd hM (Nat.dvd_of_mem_divisors hy)
    exact charge_old (fun x hx hxy ↦ P.small_is_old hx (hxy.le.trans hyM))
  change (∑ y ∈ S, (charge S y : ℝ)) ≤ _
  rw [← sum_sdiff (P.old_subset hM : A ⊆ S)]
  linarith


private noncomputable def seq (n : ℕ) : ℕ := if h : n < 2 * P.k then
  P.primes.orderEmbOfFin P.card ⟨n, h⟩ else P.primes.sup id + n + 1

private theorem seq_mem {i : ℕ} (hi : i < 2 * P.k) : P.seq i ∈ P.primes := by
  rw [seq, dite_eq_left hi]
  exact orderEmbOfFin_mem ..

private theorem seq_strict : StrictMono P.seq := by
  intro i j hij
  by_cases hj : j < 2 * P.k
  · simp only [seq, dite_eq_left (hij.trans hj), dite_eq_left hj]
    exact (P.primes.orderEmbOfFin P.card).strictMono
      (show (⟨i, hij.trans hj⟩ : Fin (2 * P.k)) < ⟨j, hj⟩ from hij)
  · have heq : P.seq j = P.primes.sup id + j + 1 := by simp [seq, hj]
    rw [heq]
    by_cases hi : i < 2 * P.k
    · have hx : P.seq i ≤ P.primes.sup id := Finset.le_sup (f := id) (P.seq_mem hi)
      omega
    · simp only [seq, dite_eq_right hi]; omega

private theorem range_pairs :
    (∑ j ∈ range P.k, ∑ i ∈ range P.k, 1 / ((P.seq (i + (j + 1)) : ℝ) - P.seq i)) ≤
      energy P.primes := by
  let f (a : ℕ × ℕ) := (P.seq a.2, P.seq (a.2 + (a.1 + 1)))
  have hi : Function.Injective f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ he
    have h1 := P.seq_strict.injective (congrArg Prod.fst he)
    have h2 := P.seq_strict.injective (congrArg Prod.snd he)
    change i = i' at h1
    change i + (j + 1) = i'+(j'+1) at h2
    exact Prod.ext (by omega) h1
  rw [← sum_product']
  refine sum_le_sum_of_injOn f hi.injOn ?_ ?_ (fun v _ _ ↦ (weight v.1 v.2).coe_nonneg)
  · intro v hv
    obtain ⟨⟨j, i⟩, hji, rfl⟩ := mem_image.mp hv
    obtain ⟨hj, hi⟩ := mem_product.mp hji
    have hj' := mem_range.mp hj
    have hi' := mem_range.mp hi
    exact mem_product.mpr ⟨P.seq_mem (by dsimp [f]; omega), P.seq_mem (by dsimp [f]; omega)⟩
  · rintro ⟨j, i⟩ _
    dsimp [f]
    have hle := (P.seq_strict (show i < i + (j + 1) by omega)).le
    simp only [weight_coe, Nat.cast_sub hle, one_div, le_refl]

private theorem block_energy : (P.k : ℝ) ^ 2 * Real.log P.k / P.L ≤ energy P.primes := by
  have hk := P.hk
  have ha : StrictMono (fun i ↦ (P.seq i : ℝ)) := fun _ _ hij ↦ Nat.cast_lt.mpr (P.seq_strict hij)
  let i := 2 * P.k - 1
  have hi : i < 2 * P.k := by dsimp [i]; omega
  have h0 : 0 < 2 * P.k := by omega
  have hlo : P.seq i - P.seq 0 ≤ P.L := by
    by_cases H : P.seq 0 < P.seq i
    · exact (P.mesh _ (P.seq_mem h0) _ (P.seq_mem hi) H).2
    · omega
  have hmono : P.seq 0 ≤ P.seq i := P.seq_strict.monotone (Nat.zero_le i)
  have hL : (P.seq i : ℝ) - P.seq 0 ≤ P.L := by
    exact_mod_cast hlo
  have HH := harmonic_cluster_lower (fun i ↦ (P.seq i : ℝ)) hk ha (L := P.L) hL
  have hlog := log_le_harmonic_floor (P.k : ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast, harmonic] at hlog
  push_cast at hlog
  have hL' : (0 : ℝ) < P.L := Nat.cast_pos.mpr P.hL
  apply le_trans _ (HH.trans P.range_pairs)
  calc
    _ ≤ ((P.k : ℝ) ^ 2 / P.L) * ∑ j ∈ range P.k, (((j : ℝ) + 1)⁻¹) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-- For `M > 0`, the divisors of the enlarged integer retain the old energy and gain at
least `k² log(k)/L` from pairs of primes in the block. -/
public theorem energy_step (hM : 0 < M) : energy M.divisors + (P.k : ℝ) ^ 2 * Real.log P.k / P.L ≤
    energy P.whole.divisors := by
  have hd : Disjoint M.divisors P.primes := by
    refine disjoint_left.mpr fun p hp hpp ↦ ?_
    have hgt := (P.large p hpp).1
    have hle := Nat.le_of_dvd hM (Nat.dvd_of_mem_divisors hp)
    omega
  exact (add_le_add le_rfl P.block_energy).trans
    (energy_add_le (P.old_subset hM) (P.prime_subset hM) hd)

end MathlibExt.NumberTheory.ReciprocalDivisorGaps.PrimeBlock
