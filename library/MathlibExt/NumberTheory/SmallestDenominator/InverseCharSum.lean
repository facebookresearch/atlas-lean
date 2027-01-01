/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorSummatoryBound

/-!
# Fourth moments of additive characters on the modular hyperbola

For prime `p`, `a ≠ 0` in `ZMod p`, and any `b : ZMod p`, the complete sum `K = inverseCharSum a b`
satisfies `‖K‖⁴ ≤ 3 p³` and `‖K‖ ≤ 2 p^(3/4)`. For any positive modulus `q`, natural frequency
`h`, and `b : ZMod q`, the general bound is `‖inverseCharSum h b‖⁴ ≤ 2 gcd(q,h) q³ τ(q)³`,
where `τ(q)` counts the positive divisors of `q`.
-/

open Finset
open scoped ComplexConjugate

namespace Farey

/-- The two-frequency additive character sum on the graph of inversion on the units. -/
@[expose] public noncomputable def inverseCharSum {q : ℕ} [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

private abbrev unitPairs (q : ℕ) := (ZMod q)ˣ × (ZMod q)ˣ

private def sums {q : ℕ} (x : unitPairs q) : ZMod q × ZMod q :=
  ((x.1 : ZMod q) + x.2, (↑x.1⁻¹ : ZMod q) + ↑x.2⁻¹)

private def pairing {q : ℕ} (z w : ZMod q × ZMod q) : ZMod q := z.1 * w.1 + z.2 * w.2

private lemma orthogonality {q : ℕ} [NeZero q] (u v : ZMod q × ZMod q) :
    ∑ z : ZMod q × ZMod q, ZMod.stdAddChar (pairing z u - pairing z v) =
      if u = v then (q : ℂ) ^ 2 else 0 := by
  have hd (a b : ZMod q) : pairing (a, b) u - pairing (a, b) v =
      a * (u.1 - v.1) + b * (u.2 - v.2) := by unfold pairing; ring
  rw [Fintype.sum_prod_type]
  simp_rw [hd, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  by_cases h : u.1 = v.1 <;> by_cases k : u.2 = v.2 <;>
    simp [sub_eq_zero, Prod.ext_iff, h, k, ZMod.card, pow_two]

private lemma square_as_pairs {q : ℕ} [NeZero q] (z : ZMod q × ZMod q) :
    inverseCharSum z.1 z.2 ^ 2 = ∑ x : unitPairs q, ZMod.stdAddChar (pairing z (sums x)) := by
  rw [sq, inverseCharSum, sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  unfold pairing sums
  ring

private lemma fourth_as_pairs {q : ℕ} [NeZero q] (z : ZMod q × ZMod q) :
    (↑(‖inverseCharSum z.1 z.2‖ ^ 4) : ℂ) =
      ∑ x : unitPairs q, ∑ y : unitPairs q,
        ZMod.stdAddChar (pairing z (sums x) - pairing z (sums y)) := by
  have ht (w : ℂ) : (↑(‖w‖ ^ 4) : ℂ) = w ^ 2 * conj (w ^ 2) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow]
    norm_cast
    ring
  rw [ht, square_as_pairs, map_sum, sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

private lemma moment_count {q : ℕ} [NeZero q] :
    ∑ z : ZMod q × ZMod q, ‖inverseCharSum z.1 z.2‖ ^ 4 = (q : ℝ) ^ 2 *
      ∑ x : unitPairs q, ((univ.filter (fun y : unitPairs q => sums x = sums y)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow (q : ℝ),
    Complex.ofReal_natCast]
  simp_rw [fourth_as_pairs]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod q × ZMod q))) (t := (univ : Finset (unitPairs q)))]
  simp_rw [orthogonality]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  simp [mul_comm]

private lemma collision {p : ℕ} [Fact p.Prime] {x y : unitPairs p} (h : sums x = sums y)
    (hn : (sums x).1 ≠ 0) : y = x ∨ y = (x.2, x.1) := by
  obtain ⟨u, v⟩ := x
  obtain ⟨a, b⟩ := y
  have hs := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  change (u : ZMod p) + v = a + (b : ZMod p) at hs
  change (u : ZMod p) + v ≠ 0 at hn
  change (↑u⁻¹ : ZMod p) + ↑v⁻¹ = (↑a⁻¹ : ZMod p) + ↑b⁻¹ at hi
  simp only [Units.val_inv_eq_inv_val] at hi
  have H : ((u : ZMod p) + v) * (a * (b : ZMod p)) = (a + (b : ZMod p)) * (u * (v : ZMod p)) := by
    field_simp [u.ne_zero, v.ne_zero, a.ne_zero, b.ne_zero] at hi
    linear_combination hi
  rw [← hs] at H
  have hprod := (mul_left_cancel₀ hn H).symm
  have he : ((a : ZMod p) - u) * (a - (v : ZMod p)) = 0 := by
    linear_combination -(a : ZMod p) * hs + hprod
  rcases mul_eq_zero.mp he with H | H
  · have ha := sub_eq_zero.mp H
    exact Or.inl (Prod.ext (Units.ext ha) (Units.ext (by linear_combination -hs - ha)))
  · have ha := sub_eq_zero.mp H
    exact Or.inr (Prod.ext (Units.ext ha) (Units.ext (by linear_combination -hs - ha)))

private lemma zero_fiber_card {p : ℕ} [Fact p.Prime] :
    (univ.filter (fun x : unitPairs p => (sums x).1 = 0)).card ≤ Fintype.card (ZMod p)ˣ := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  intro x hx y hy h
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change (x.1 : ZMod p) + x.2 = 0 at hx'
  change (y.1 : ZMod p) + y.2 = 0 at hy'
  apply Prod.ext h (Units.ext ?_)
  rw [h] at hx'
  exact add_left_cancel (hx'.trans hy'.symm)

private lemma collision_count_le {p : ℕ} [Fact p.Prime] :
    ∑ x : unitPairs p, (univ.filter (fun y : unitPairs p => sums x = sums y)).card ≤
      3 * (Fintype.card (ZMod p)ˣ) ^ 2 := by
  classical
  let k := Fintype.card (ZMod p)ˣ
  let Z := univ.filter (fun x : unitPairs p => (sums x).1 = 0)
  have hz : Z.card ≤ k := zero_fiber_card
  have hf (x : unitPairs p) : (univ.filter (fun y : unitPairs p => sums x = sums y)).card ≤
      2 + (if (sums x).1 = 0 then k else 0) := by
    by_cases h : (sums x).1 = 0
    · rw [ite_eq_left h]
      have hs : univ.filter (fun y : unitPairs p => sums x = sums y) ⊆ Z := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, (congrArg Prod.fst (mem_filter.mp hy).2).symm.trans h⟩
      exact (card_le_card hs).trans (by omega)
    · rw [ite_eq_right h, add_zero]
      have hs : univ.filter (fun y : unitPairs p => sums x = sums y) ⊆ {x, (x.2, x.1)} := by
        intro y hy
        simpa only [mem_insert, mem_singleton] using collision (mem_filter.mp hy).2 h
      exact (card_le_card hs).trans (card_insert_le .. |>.trans (by simp))
  apply (sum_le_sum fun x _ => hf x).trans
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
  change (k * k) * 2 + Z.card * k ≤ 3 * k ^ 2
  nlinarith only [Nat.mul_le_mul_right k hz]

private lemma scale_inverseCharSum {q : ℕ} [NeZero q] (a b : ZMod q) (t : (ZMod q)ˣ) :
    inverseCharSum (a * (t : ZMod q)) (b * (↑t⁻¹ : ZMod q)) = inverseCharSum a b := by
  unfold inverseCharSum
  rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun x : (ZMod q)ˣ =>
    ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q)))]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  congr 1
  ring

/-- Over a prime field, a nonzero first frequency gives a fourth power bounded by `3 p³`.
The second frequency is unrestricted. -/
public theorem inverseCharSum_prime_fourth_le {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (b : ZMod p) : ‖inverseCharSum a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  classical
  let orb : (ZMod p)ˣ ↪ (ZMod p × ZMod p) := ⟨fun t => (a * (t : ZMod p), b * (↑t⁻¹ : ZMod p)),
    fun u v he => Units.ext (mul_left_cancel₀ ha (congrArg Prod.fst he))⟩
  let k : ℕ := Fintype.card (ZMod p)ˣ
  have hk : 0 < (k : ℝ) := by exact_mod_cast Fintype.card_pos (α := (ZMod p)ˣ)
  have hkp : k ≤ p := by simp [k, Fintype.card_units, ZMod.card]
  have h₁ : (k : ℝ) * ‖inverseCharSum a b‖ ^ 4 ≤
      ∑ z : ZMod p × ZMod p, ‖inverseCharSum z.1 z.2‖ ^ 4 := by
    calc
      _ = ∑ z ∈ univ.map orb, ‖inverseCharSum z.1 z.2‖ ^ 4 := by
        rw [sum_map]
        change _ = ∑ t : (ZMod p)ˣ, ‖inverseCharSum (a * (t : ZMod p)) (b * (↑t⁻¹ : ZMod p))‖ ^ 4
        simp only [scale_inverseCharSum a b, sum_const, card_univ, nsmul_eq_mul, k]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have h₂ : (∑ x : unitPairs p, ((univ.filter (fun y : unitPairs p => sums x = sums y)).card : ℝ))
      ≤ 3 * (k : ℝ) ^ 2 := by exact_mod_cast collision_count_le (p := p)
  rw [moment_count] at h₁
  apply le_of_mul_le_mul_left _ hk
  calc
    _ ≤ (p : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2) := h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
    _ = (k : ℝ) * (3 * (p : ℝ) ^ 2) * k := by ring
    _ ≤ (k : ℝ) * (3 * (p : ℝ) ^ 2) * p := by gcongr
    _ = _ := by ring

/-- A prime-modulus bound with exponent `3/4`, obtained by taking the fourth root. -/
public theorem norm_inverseCharSum_prime_le {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (b : ZMod p) : ‖inverseCharSum a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp : 0 ≤ (p : ℝ) := by positivity
  have H : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (p : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow, H]
  have h := inverseCharSum_prime_fourth_le ha b
  nlinarith [pow_nonneg hp 3]

private def divisibleResidues (q d : ℕ) [NeZero q] :=
  univ.filter (fun x : ZMod q => d ∣ x.val)

private lemma divisibleResidues_card {q d : ℕ} [NeZero q] (hd : d ∣ q) :
    (divisibleResidues q d).card ≤ q / d := by
  have hpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  conv_rhs => rw [← card_range (q / d)]
  apply card_le_card_of_injOn (fun x : ZMod q => x.val / d)
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hpos).mpr (by
      rw [Nat.div_mul_cancel hd]; exact x.val_lt))
  · intro x hx y hy he
    apply ZMod.val_injective q
    have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2
    have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2
    exact hx'.symm.trans ((congrArg (· * d) he).trans hy')

private def zeroTriples (q : ℕ) [NeZero q] :=
  univ.filter (fun z : ZMod q × ZMod q × ZMod q => z.1 * z.2.1 * z.2.2 = 0)

private lemma zeroTriples_card (q : ℕ) [NeZero q] :
    (zeroTriples q).card ≤ q.divisors.card ^ 2 * q ^ 2 := by
  classical
  let D := (q.divisors ×ˢ q.divisors).filter (fun z => z.1 * z.2 ∣ q)
  let block (z : ℕ × ℕ) := divisibleResidues q z.1 ×ˢ
    (divisibleResidues q z.2 ×ˢ divisibleResidues q (q / (z.1 * z.2)))
  have H : zeroTriples q ⊆ D.biUnion block := by
    intro z hz
    have hd : q ∣ z.1.val * (z.2.1.val * z.2.2.val) := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc] using (mem_filter.mp hz).2)
    obtain ⟨i, l, hi, hl, hql⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j, k, hj, hk, hlj⟩ := exists_dvd_and_dvd_of_dvd_mul hl
    have heq : q = i * j * k := by rw [hql, hlj, mul_assoc]
    have hiq : i ∣ q := ⟨l, hql⟩
    have hds : i * j ∣ q := ⟨k, heq⟩
    have hp := Nat.pos_of_dvd_of_pos hds (NeZero.pos q)
    have hdiv : q / (i * j) = k := by rw [heq, Nat.mul_div_cancel_left _ hp]
    refine mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hiq, NeZero.ne q⟩, Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left j i) hds, NeZero.ne q⟩⟩,
      hds⟩, ?_⟩
    simpa [block, divisibleResidues, hdiv] using And.intro hi (And.intro hj hk)
  have hsize (z : ℕ × ℕ) (hz : z ∈ D) : (block z).card ≤ q ^ 2 := by
    obtain ⟨hmem, hd⟩ := mem_filter.mp hz
    obtain ⟨hi, hj⟩ := mem_product.mp hmem
    have h₁ := Nat.dvd_of_mem_divisors hi
    have h₂ := Nat.dvd_of_mem_divisors hj
    have h₃ := Nat.div_dvd_of_dvd hd
    have hprod := Nat.div_mul_cancel hd
    have hpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
    have hk : 0 < q / (z.1 * z.2) := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hpos
    dsimp only [block]
    rw [card_product, card_product]
    refine (Nat.mul_le_mul (divisibleResidues_card h₁)
      (Nat.mul_le_mul (divisibleResidues_card h₂) (divisibleResidues_card h₃))).trans ?_
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hk hpos)
    calc
      _ = (q / z.1 * z.1) * (q / z.2 * z.2) *
          (q / (q / (z.1 * z.2)) * (q / (z.1 * z.2))) := by ring
      _ ≤ q ^ 2 * (q / (z.1 * z.2) * (z.1 * z.2)) := by
        rw [Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂, Nat.div_mul_cancel h₃, hprod, sq]
  have hc : D.card ≤ q.divisors.card ^ 2 := by
    simpa only [card_product, sq] using (card_filter_le (s := q.divisors ×ˢ q.divisors)
      (p := fun z => z.1 * z.2 ∣ q))
  calc
    _ ≤ _ := (card_le_card H).trans card_biUnion_le
    _ ≤ ∑ _z ∈ D, q ^ 2 := sum_le_sum hsize
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (q ^ 2) hc

private def collisionSet (q : ℕ) [NeZero q] :=
  univ.filter (fun w : unitPairs q × unitPairs q => sums w.1 = sums w.2)

private def tripleCode {q : ℕ} (w : unitPairs q × unitPairs q) :
    ℕ × (ZMod q × ZMod q × ZMod q) :=
  let a : ZMod q := w.2.1
  let u : ZMod q := w.1.1
  let v : ZMod q := w.1.2
  (2 * a.val / q, u + v, a - u, a - v)

private lemma sum_mul_inverses {q : ℕ} (u v : (ZMod q)ˣ) :
    ((↑u⁻¹ : ZMod q) + ↑v⁻¹) * ((u : ZMod q) * v) = (u : ZMod q) + v := by
  calc
    _ = (↑u⁻¹ : ZMod q) * u * v + (↑v⁻¹ : ZMod q) * v * u := by ring
    _ = _ := by simp [add_comm]

private lemma collision_product_zero {q : ℕ} {u v a b : (ZMod q)ˣ}
    (h : sums (u, v) = sums (a, b)) :
    ((u : ZMod q) + v) * ((a : ZMod q) - u) * ((a : ZMod q) - v) = 0 := by
  have H := congrArg Prod.fst h
  have T := congrArg Prod.snd h
  change (u : ZMod q) + v = (a : ZMod q) + b at H
  change (↑u⁻¹ : ZMod q) + ↑v⁻¹ = (↑a⁻¹ : ZMod q) + ↑b⁻¹ at T
  have hP : ((u : ZMod q) + v) * (a * (b : ZMod q)) = ((u : ZMod q) + v) * (u * (v : ZMod q)) := by
    calc
      _ = (((↑u⁻¹ : ZMod q) + ↑v⁻¹) * ((u : ZMod q) * v)) * (a * (b : ZMod q)) := by
        rw [sum_mul_inverses]
      _ = (((↑a⁻¹ : ZMod q) + ↑b⁻¹) * ((a : ZMod q) * b)) * (u * (v : ZMod q)) := by rw [T]; ring
      _ = _ := by rw [sum_mul_inverses, H]
  linear_combination - (((u : ZMod q) + v) * a) * H - hP

private lemma val_eq_of_double {q : ℕ} [NeZero q] {a b : ZMod q} (h : 2 * a = 2 * b)
    (hk : 2 * a.val / q = 2 * b.val / q) : a = b := by
  have hm := congrArg ZMod.val h
  have hn : ((2 * a.val : ℕ) : ZMod q) = 2 * a := by simp
  have hn' : ((2 * b.val : ℕ) : ZMod q) = 2 * b := by simp
  rw [← hn, ← hn', ZMod.val_natCast, ZMod.val_natCast] at hm
  apply ZMod.val_injective q
  have hd := Nat.mod_add_div (2 * a.val) q
  rw [hm, hk, Nat.mod_add_div] at hd
  omega

private lemma general_collision_count (q : ℕ) [NeZero q] :
    ∑ x : unitPairs q, (univ.filter (fun y : unitPairs q => sums x = sums y)).card ≤
      2 * (q.divisors.card ^ 2 * q ^ 2) := by
  classical
  have hz : (collisionSet q).card = ∑ x : unitPairs q,
      (univ.filter (fun y : unitPairs q => sums x = sums y)).card := by
    simp only [collisionSet, card_filter, Fintype.sum_prod_type]
  rw [← hz]
  calc
    _ ≤ ((range 2) ×ˢ (zeroTriples q)).card := by
      apply card_le_card_of_injOn tripleCode
      · rintro ⟨⟨u,v⟩,a,b⟩ hw
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
          (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (a : ZMod q)) zero_lt_two)),
          mem_filter.mpr ⟨mem_univ _, collision_product_zero (mem_filter.mp hw).2⟩⟩
      · rintro ⟨⟨u,v⟩,a,b⟩ hw ⟨⟨u',v'⟩,a',b'⟩ hw' he
        obtain ⟨hk, ht⟩ := Prod.mk.inj he
        obtain ⟨hs, ht⟩ := Prod.mk.inj ht
        obtain ⟨hy, hz'⟩ := Prod.mk.inj ht
        have h₁ : (a : ZMod q) = a' := val_eq_of_double (by
          change (u : ZMod q) + v = (u' : ZMod q) + v' at hs
          change (a : ZMod q) - u = (a' : ZMod q) - u' at hy
          change (a : ZMod q) - v = (a' : ZMod q) - v' at hz'
          linear_combination hs + hy + hz') hk
        have h₂ : u = u' := Units.ext (by linear_combination h₁ - hy)
        have h₃ : v = v' := Units.ext (by linear_combination h₁ - hz')
        have h₄ := congrArg Prod.fst (mem_filter.mp hw).2
        have h₅ := congrArg Prod.fst (mem_filter.mp hw').2
        change (u : ZMod q) + v = (a : ZMod q) + b at h₄
        change (u' : ZMod q) + v' = (a' : ZMod q) + b' at h₅
        exact Prod.ext (Prod.ext h₂ h₃) (Prod.ext (Units.ext h₁) (Units.ext (by
          rw [h₂, h₃, h₁] at h₄; exact add_left_cancel (h₄.symm.trans h₅))))
    _ ≤ _ := by
      simpa only [card_product, card_range] using Nat.mul_le_mul_left 2 (zeroTriples_card q)

private lemma totient_mul_divisor_count_ge (q : ℕ) [NeZero q] :
    q ≤ q.totient * q.divisors.card := by
  calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum (fun d hd => Nat.le_of_dvd
      (Nat.totient_pos.mpr (NeZero.pos q)) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = _ := by simp [mul_comm]

/-- A fourth-moment bound at every positive modulus, with the common frequency factor retained.
The divisor factors account for the products that vanish modulo a composite modulus. -/
public theorem inverseCharSum_fourth_le_gcd (q h : ℕ) [NeZero q] (b : ZMod q) :
    ‖inverseCharSum (h : ZMod q) b‖ ^ 4 ≤
      2 * (q.gcd h : ℝ) * (q : ℝ) ^ 3 * q.divisors.card ^ 3 := by
  classical
  let F (z : ℕ × ZMod q × ZMod q) := ‖inverseCharSum z.2.1 z.2.2‖ ^ 4
  let g := q.gcd h
  let k := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left h (NeZero.pos q)
  have hkg : k * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q h)
  have hk₀ : 0 < k := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_left q h)) hg
  let orb : (ZMod q)ˣ ↪ (ℕ × ZMod q × ZMod q) :=
    ⟨fun u => ((u : ZMod q).val / k, (h : ZMod q) * (u : ZMod q), b * (↑u⁻¹ : ZMod q)), by
      intro u v H
      obtain ⟨hk, H⟩ := Prod.mk.inj H
      have hm : h * (u : ZMod q).val ≡ h * (v : ZMod q).val [MOD q] := by
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using congrArg Prod.fst H
      have hv : (u : ZMod q).val % k = (v : ZMod q).val % k := hm.cancel_left_div_gcd (NeZero.pos q)
      have ht := Nat.mod_add_div (u : ZMod q).val k
      rw [hv, hk, Nat.mod_add_div] at ht
      exact Units.ext (ZMod.val_injective q ht.symm)⟩
  have hsub : univ.map orb ⊆ range g ×ˢ (univ : Finset (ZMod q × ZMod q)) := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := mem_map.mp hz
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hk₀).mpr (by
      rw [mul_comm g k, hkg]; exact ZMod.val_lt _)), mem_univ _⟩
  have hk : (q.totient : ℝ) * ‖inverseCharSum (h : ZMod q) b‖ ^ 4 ≤
      (g : ℝ) * ∑ z : ZMod q × ZMod q, ‖inverseCharSum z.1 z.2‖ ^ 4 := by
    calc
      _ = ∑ z ∈ univ.map orb, F z := by
        rw [sum_map]
        change _ = ∑ u : (ZMod q)ˣ,
          ‖inverseCharSum ((h : ZMod q) * (u : ZMod q)) (b * (↑u⁻¹ : ZMod q))‖ ^ 4
        simp only [scale_inverseCharSum (h : ZMod q) b, sum_const, card_univ, nsmul_eq_mul,
          ZMod.card_units_eq_totient]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [F]; positivity)
      _ = _ := by simp only [sum_product, F, sum_const, card_range, nsmul_eq_mul]
  have hm : ∑ x : unitPairs q, ((univ.filter (fun y : unitPairs q => sums x = sums y)).card : ℝ) ≤
      2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ 2) := by exact_mod_cast general_collision_count q
  have ht : (q : ℝ) ≤ q.totient * (q.divisors.card : ℝ) := by
    exact_mod_cast totient_mul_divisor_count_ge q
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [moment_count] at hk
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ g * ((q : ℝ) ^ 2 * (2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ 2))) :=
      hk.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (by positivity))
    _ = (2 * (g : ℝ) * (q : ℝ) ^ 3 * (q.divisors.card : ℝ) ^ 2) * q := by ring
    _ ≤ (2 * (g : ℝ) * (q : ℝ) ^ 3 * (q.divisors.card : ℝ) ^ 2) *
        (q.totient * (q.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- For a fixed positive integer first frequency the common factor is bounded independently
of the modulus. -/
public theorem inverseCharSum_fourth_le (q h : ℕ) [NeZero q] (hh : 0 < h) (b : ZMod q) :
    ‖inverseCharSum (h : ZMod q) b‖ ^ 4 ≤ 2 * h * (q : ℝ) ^ 3 * q.divisors.card ^ 3 := by
  apply (inverseCharSum_fourth_le_gcd q h b).trans
  gcongr
  exact Nat.gcd_le_right q hh

/-- A divisor-weighted power saving at arbitrary positive modulus. -/
public theorem norm_inverseCharSum_le_gcd (q h : ℕ) [NeZero q] (b : ZMod q) :
    ‖inverseCharSum (h : ZMod q) b‖ ≤
      (2 * (q.gcd h : ℝ)) * q.divisors.card * (q : ℝ) ^ (3 / 4 : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left h (NeZero.pos q)
  have h₀ : (1 : ℝ) ≤ 2 * q.gcd h := by exact_mod_cast (show 1 ≤ 2 * q.gcd h by omega)
  have ht : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩
  have hpow : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, hpow]
  apply (inverseCharSum_fourth_le_gcd q h b).trans
  calc
    _ = (2 * (q.gcd h : ℝ)) ^ 1 * (q.divisors.card : ℝ) ^ 3 * (q : ℝ) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ h₀ (by decide : 1 ≤ 4))
      (pow_le_pow_right₀ ht (by decide : 3 ≤ 4)) (by positivity) (by positivity)) (by positivity)

/-- A bound with constants depending only on the fixed nonzero first frequency. -/
public theorem norm_inverseCharSum_le (q h : ℕ) [NeZero q] (hh : 0 < h) (b : ZMod q) :
    ‖inverseCharSum (h : ZMod q) b‖ ≤ (2 * h) * q.divisors.card * (q : ℝ) ^ (3 / 4 : ℝ) := by
  apply (norm_inverseCharSum_le_gcd q h b).trans
  gcongr
  exact Nat.gcd_le_right q hh

/-- Summing the complete-sum bound over the moduli uses only the mean of the divisor count.
The second frequency may vary arbitrarily with the modulus. -/
public theorem sum_norm_inverseCharSum_le (N h : ℕ) (hh : 0 < h) (m : (j : ℕ) → ZMod (j + 1)) :
    ∑ j ∈ range N, ‖inverseCharSum (h : ZMod (j + 1)) (m j)‖ ≤
      (2 * h) * (N : ℝ) ^ (3 / 4 : ℝ) * (N * (1 + Real.log N)) := by
  have H := MetaMathlibExt.sum_card_divisors_le N
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at H
  simp only [Nat.add_sub_cancel, Nat.add_comm 1] at H
  calc
    _ ≤ ∑ j ∈ range N, ((2 * h) * (N : ℝ) ^ (3 / 4 : ℝ)) * (j + 1).divisors.card := by
      apply sum_le_sum
      intro j hj
      apply (norm_inverseCharSum_le (j + 1) h hh _).trans
      rw [mul_right_comm]
      gcongr
      exact_mod_cast (show j + 1 ≤ N from mem_range.mp hj)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

end Farey
