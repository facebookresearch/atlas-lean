/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO
import MathlibExt.NumberTheory.FunctionField.MonicCount
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Set.Card

/-!
# Divisor sums over B-free polynomials for one or two factors

For two factors we sieve ordered pairs of monic polynomials, imposing the prime-power
restrictions one at a time. The finite sieve gives a recurrence with two degree shifts.
Bounding the effect of both shifts on the error gives a convergent majorant independent
of the set of primes. For one factor we use the sharper counting theorem.

The degree decomposition in `count_empty` adapts that of `monic_count_natDegree_le` in
`MathlibExt.NumberTheory.FunctionField.MonicCount`. The conversion of norms to prime
weights in `one_factor` follows the calculation in `eulerProduct_eq_tsum` in
`MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO`.

## References

* [H. Jaber and M. Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
  Polynomials over Function Fields* (Theorem 2, cases $h = 1, 2$)][JaberLalin2026].
-/

open Polynomial Filter Asymptotics

namespace MetaMathlibExt
namespace BFreePairs

variable {F : Type*} [Field F]

private abbrev Pr (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

variable (κ : F[X] → ℕ) (s : Finset (Pr F))

-- The shift u reserves part of the degree budget for factors already removed.
private def pairs (N u : ℕ) (R : F[X] → Prop) : Set (F[X] × F[X]) :=
  {p | p.1.Monic ∧ p.2.Monic ∧ u + p.1.natDegree + p.2.natDegree ≤ N ∧
    (∀ P ∈ s, ¬ P.val ^ κ P ∣ p.1 * p.2) ∧ R (p.1 * p.2)}

private theorem pairs_finite [Finite F] (N u : ℕ) (R : F[X] → Prop) :
    (pairs κ s N u R).Finite := by
  apply ((finite_monics (F := F) N).prod (finite_monics N)).subset
  rintro ⟨a, b⟩ ⟨ha, hb, hd, _⟩
  exact ⟨⟨ha, by dsimp at hd ⊢; omega⟩, ⟨hb, by dsimp at hd ⊢; omega⟩⟩

private noncomputable def count (N u : ℕ) : ℝ :=
  (pairs κ s N u (fun _ => True)).ncard

variable {s} {P : Pr F}

-- A new prime does not affect the old restrictions. Strip its prescribed powers
-- from the two entries; the extra condition R is evaluated on the original product.
private theorem strip (hp : P ∉ s) (N u i j : ℕ) (R : F[X] → Prop) :
    {p ∈ pairs κ s N u R | P.val ^ i ∣ p.1 ∧ P.val ^ j ∣ p.2}.ncard =
      (pairs κ s N (u + (i + j) * P.val.natDegree) (fun f => R (P.val ^ (i + j) * f))).ncard := by
  have hi := P.property.1.pow i
  have hj := P.property.1.pow j
  have iff_mem (a b : F[X]) :
      (P.val ^ i * a, P.val ^ j * b) ∈ pairs κ s N u R ↔
        (a, b) ∈ pairs κ s N (u + (i + j) * P.val.natDegree)
          (fun f => R (P.val ^ (i + j) * f)) := by
    have he : P.val ^ i * a * (P.val ^ j * b) = P.val ^ (i + j) * (a * b) := by
      rw [pow_add]; ring
    have hs (Q : Pr F) (hQ : Q ∈ s) :
        Q.val ^ κ Q ∣ P.val ^ (i + j) * (a * b) ↔ Q.val ^ κ Q ∣ a * b := by
      have h : IsRelPrime Q.val P.val := Q.property.2.isRelPrime_iff_not_dvd.mpr fun hdiv =>
        hp ((Subtype.ext (eq_of_monic_of_associated Q.property.1 P.property.1
          (Q.property.2.associated_of_dvd P.property.2 hdiv)) : Q = P) ▸ hQ)
      exact ⟨h.pow.dvd_of_dvd_mul_left, fun h' => dvd_mul_of_dvd_right h' _⟩
    simp only [pairs, Set.mem_ofPred_eq, he,
      show (P.val ^ i * a).Monic ↔ a.Monic from ⟨hi.of_mul_monic_left, hi.mul⟩,
      show (P.val ^ j * b).Monic ↔ b.Monic from ⟨hj.of_mul_monic_left, hj.mul⟩]
    refine and_congr_right fun ha => and_congr_right fun hb => and_congr ?_ ?_
    · rw [natDegree_mul hi.ne_zero ha.ne_zero, natDegree_mul hj.ne_zero hb.ne_zero,
        natDegree_pow, natDegree_pow, add_mul]
      omega
    · exact and_congr_left' (forall_congr' fun Q => forall_congr' fun hQ => not_congr (hs Q hQ))
  symm
  apply Set.ncard_congr (fun p _ => (P.val ^ i * p.1, P.val ^ j * p.2))
  · exact fun p h => ⟨(iff_mem _ _).mpr h, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro a b _ _ h
    exact Prod.ext (mul_left_cancel₀ hi.ne_zero (congrArg Prod.fst h))
      (mul_left_cancel₀ hj.ne_zero (congrArg Prod.snd h))
  · rintro ⟨a, b⟩ ⟨hab, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨(x, y), (iff_mem _ _).mp hab, rfl⟩

section Finite

variable [Finite F]

-- Split the bad pairs at exponent k+1 into those with P dividing the first entry
-- and those with P^(k+1) dividing the second, subtracting their intersection.
private theorem bad_count (hp : P ∉ s) (N u k : ℕ) :
    ((pairs κ s N u (P.val ^ k ∣ ·)).ncard : ℝ) =
      (k + 1 : ℝ) * count κ s N (u + k * P.val.natDegree) -
        k * count κ s N (u + (k + 1) * P.val.natDegree) := by
  induction k generalizing u with
  | zero => simp [count]
  | succ k ih =>
    let A := {p ∈ pairs κ s N u (P.val ^ (k + 1) ∣ ·) | P.val ^ 1 ∣ p.1 ∧ P.val ^ 0 ∣ p.2}
    let B := {p ∈ pairs κ s N u (fun _ => True) | P.val ^ 0 ∣ p.1 ∧ P.val ^ (k + 1) ∣ p.2}
    have hun : A ∪ B = pairs κ s N u (P.val ^ (k + 1) ∣ ·) := by
      ext p
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, pow_one, pow_zero, one_dvd, true_and,
        and_true]
      constructor
      · rintro (h | ⟨⟨a, b, d, hs, _⟩, h⟩)
        · exact h.1
        · exact ⟨a, b, d, hs, dvd_mul_of_dvd_right h _⟩
      · intro h
        by_cases ha : P.val ∣ p.1
        · exact .inl ⟨h, ha⟩
        · exact .inr ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩,
            P.property.2.prime.pow_dvd_of_dvd_mul_left _ ha h.2.2.2.2⟩
    have hint : A ∩ B = {p ∈ pairs κ s N u (fun _ => True) |
        P.val ^ 1 ∣ p.1 ∧ P.val ^ (k + 1) ∣ p.2} := by
      ext p
      simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, pow_zero, one_dvd, true_and, and_true]
      refine ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, ?_⟩
      rintro ⟨⟨a, b, d, hs, ht⟩, ha, hb⟩
      exact ⟨⟨⟨a, b, d, hs, dvd_mul_of_dvd_right hb _⟩, ha⟩, ⟨a, b, d, hs, ht⟩, hb⟩
    have hA : (A.ncard : ℝ) = ((pairs κ s N (u + P.val.natDegree) (P.val ^ k ∣ ·)).ncard : ℝ) := by
      dsimp only [A]
      rw [strip κ hp]
      simp only [add_zero, one_mul, pow_one, pow_succ' P.val k,
        mul_dvd_mul_iff_left P.property.1.ne_zero]
    have eq := Set.ncard_union_add_ncard_inter A B
      ((pairs_finite κ s N u _).subset (Set.sep_subset _ _))
      ((pairs_finite κ s N u _).subset (Set.sep_subset _ _))
    rw [hun, hint, strip κ hp, show B.ncard = _ from strip κ hp N u 0 (k + 1) (fun _ => True),
      zero_add, add_comm 1 (k + 1)] at eq
    have eq' := congrArg (Nat.cast : ℕ → ℝ) eq
    rw [Nat.cast_add, Nat.cast_add, hA, ih] at eq'
    simp only [Nat.cast_succ, count, add_mul, one_mul, add_assoc, add_comm, add_left_comm] at eq' ⊢
    linarith

open Classical in
private theorem count_insert (hp : P ∉ s) (N u : ℕ) :
    count κ (insert P s) N u = count κ s N u -
      (κ P + 1 : ℝ) * count κ s N (u + κ P * P.val.natDegree) +
      κ P * count κ s N (u + (κ P + 1) * P.val.natDegree) := by
  have h : pairs κ s N u (P.val ^ κ P ∣ ·) ⊆ pairs κ s N u (fun _ => True) :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩
  have he : pairs κ s N u (fun _ => True) \ pairs κ s N u (P.val ^ κ P ∣ ·) =
      pairs κ (insert P s) N u (fun _ => True) := by
    ext p
    simp only [pairs, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert, and_true]
    tauto
  have eq := Set.ncard_sdiff_add_ncard_of_subset h (pairs_finite κ s N u _)
  rw [he] at eq
  have eq' := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_add, bad_count κ hp] at eq'
  unfold count at *
  linarith

-- At each fixed N, the sieve stabilizes as soon as it contains the primes of degree ≤ N.
private theorem eventually_count (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    (N : ℕ) : ∀ᶠ t : Finset (Pr F) in atTop, count κ t N 0 = (bFreeDivisorSum κ 2 N : ℝ) := by
  classical
  have hf : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f}.Finite :=
    (finite_monics N).subset fun _ h => ⟨h.1, h.2.1⟩
  have hfin := (finite_monics (F := F) N).preimage
    (f := (Subtype.val : Pr F → F[X])) Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop hfin.toFinset] with t ht
  let U := (pairs_finite κ t N 0 (fun _ => True)).toFinset
  have hU (a b : F[X]) : (a, b) ∈ U ↔
      a.Monic ∧ b.Monic ∧ a * b ∈ hf.toFinset := by
    simp only [U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, pairs, and_true, zero_add]
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    simp only [ha.mul hb, true_and, natDegree_mul ha.ne_zero hb.ne_zero]
    refine and_congr_right fun hd => ⟨fun h p hm hi hp => ?_, fun h P _ => h P P.2.1 P.2.2⟩
    have hdiv := (dvd_pow_self p (show κ p ≠ 0 by have := hκ p hm hi; omega)).trans hp
    apply h ⟨p, hm, hi⟩ (ht (hfin.mem_toFinset.mpr ⟨hm, ?_⟩)) hp
    rw [← natDegree_mul ha.ne_zero hb.ne_zero] at hd
    exact (natDegree_le_of_dvd hdiv (ha.mul hb).ne_zero).trans hd
  have hmap : Set.MapsTo (fun p : F[X] × F[X] => p.1 * p.2) ↑U ↑hf.toFinset :=
    fun p hp => ((hU p.1 p.2).mp hp).2.2
  rw [count, Set.ncard_eq_toFinset_card _ (pairs_finite κ t N 0 _), bFreeDivisorSum,
    finsum_mem_eq_finite_toFinset_sum _ hf, Finset.card_eq_sum_card_fiberwise hmap]
  congr 1
  apply Finset.sum_congr rfl
  intro f h
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, monicDivisorCount]
  apply Nat.card_congr
  refine (finTwoArrowEquiv F[X]).symm.subtypeEquiv ?_
  rintro ⟨a, b⟩
  simp only [Finset.mem_filter, hU, Fin.prod_univ_two, Fin.forall_fin_two]
  change (a.Monic ∧ b.Monic ∧ a * b ∈ hf.toFinset) ∧ a * b = f ↔
    (a.Monic ∧ b.Monic) ∧ a * b = f
  exact and_congr_left fun he => by simp [he, h]

end Finite

variable [Fintype F]

local notation "q" => (Fintype.card F : ℝ)

-- Sum over the degree i of the first entry. The second has degree at most N - i.
private theorem count_empty (N : ℕ) :
    count κ ∅ N 0 = (N + 1 : ℝ) * (q ^ (N + 1) / (q - 1)) -
      (q ^ (N + 1) - 1) / (q - 1) / (q - 1) := by
  let A (i : ℕ) := {f : F[X] // f.Monic ∧ f.natDegree = i}
  let B (i : ℕ) := {f : F[X] // f.Monic ∧ f.natDegree ≤ i}
  let e (i : ℕ) : A i ≃ (Fin i → F) := (monicEquivDegreeLT i).trans (degreeLTEquiv F i).toEquiv
  let (i : ℕ) : Finite (A i) := Finite.of_equiv _ (e i).symm
  let (i : ℕ) : Finite (B i) := (finite_monics i).to_subtype
  let split : (pairs κ ∅ N 0 (fun _ => True)) ≃ Σ i : Fin (N + 1), A i × B (N - i.val) :=
    { toFun := fun ⟨⟨a, b⟩, ha, hb, hd, _⟩ =>
        ⟨⟨a.natDegree, by dsimp at hd; omega⟩, ⟨a, ha, rfl⟩, ⟨b, hb, by dsimp at hd ⊢; omega⟩⟩
      invFun := fun ⟨i, ⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩ =>
        ⟨(a, b), ha, hb, by dsimp; omega, by simp, trivial⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i, hi⟩, ⟨a, ha, hi'⟩, ⟨b, hb, hd⟩⟩
        change a.natDegree = i at hi'
        subst i
        rfl }
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hterm (i : Fin (N + 1)) : (Nat.card (A i × B (N - i.val)) : ℝ) =
      q ^ (N + 1) / (q - 1) - q ^ i.val / (q - 1) := by
    have hb : (Nat.card (B (N - i.val)) : ℝ) = (q ^ (N - i.val + 1) - 1) / (q - 1) := by
      exact_mod_cast monic_count_natDegree_le (F := F) (N - i.val)
    rw [Nat.card_prod, Nat.cast_mul, hb, Nat.card_congr (e i), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_div_assoc, mul_sub, ← pow_add,
      show i.val + (N - i.val + 1) = N + 1 by omega, mul_one, sub_div]
  rw [count, ← Nat.card_coe_set_eq, Nat.card_congr split, Nat.card_sigma, Nat.cast_sum]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => q ^ i),
    geom_sum_eq hq.ne']

private noncomputable def cost (x : ℝ) (u : ℕ) : ℝ := (u + 1 : ℝ) / x ^ u

private theorem cost_add {x : ℝ} (hx : 0 < x) (u v : ℕ) :
    cost x (u + v) ≤ cost x u * cost x v := by
  rw [cost, cost, cost, pow_add, div_mul_div_comm, Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (Nat.cast_nonneg (α := ℝ) v)]

private theorem empty_bound (N u : ℕ) :
    |count κ ∅ N u - q ^ (N + 1) / (q - 1) * N / q ^ u| ≤
      q ^ (N + 1) / (q - 1) * cost q u := by
  have hq : 2 ≤ q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq' : 0 < q - 1 := by linarith
  by_cases hu : u ≤ N
  · have he : count κ ∅ N u = count κ ∅ (N - u) 0 := by
      unfold count
      congr 2
      ext p
      simp only [pairs, Set.mem_ofPred_eq, zero_add]
      have hdeg : u + p.1.natDegree + p.2.natDegree ≤ N ↔
          p.1.natDegree + p.2.natDegree ≤ N - u := by omega
      rw [hdeg]
    let A := q ^ (N - u + 1) / (q - 1)
    let B := (q ^ (N - u + 1) - 1) / (q - 1) / (q - 1)
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by
      have := one_le_pow₀ (show 1 ≤ q by linarith) (n := N - u + 1)
      exact div_nonneg (div_nonneg (sub_nonneg.mpr this) hq'.le) hq'.le
    have hBA : B ≤ A := by
      apply (div_le_iff₀ hq').mpr
      have h : (q ^ (N - u + 1) - 1) / (q - 1) ≤ A :=
        div_le_div_of_nonneg_right (by linarith) hq'.le
      exact h.trans (le_mul_of_one_le_right hA (by linarith))
    have hshift : q ^ (N + 1) / (q - 1) / q ^ u = A := by
      rw [div_right_comm, div_eq_mul_inv (q ^ (N + 1)),
        ← pow_sub₀ q (by positivity) (by omega : u ≤ N + 1),
        show N + 1 - u = N - u + 1 by omega]
    rw [he, count_empty, Nat.cast_sub hu, mul_div_right_comm, hshift, cost,
      ← mul_div_assoc _ (u + 1 : ℝ), mul_div_right_comm _ (u + 1 : ℝ), hshift]
    change |((N : ℝ) - u + 1) * A - B - A * N| ≤ A * (u + 1 : ℝ)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hA (Nat.cast_nonneg (α := ℝ) u)]
  · have hzero : pairs κ ∅ N u (fun _ => True) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨_, _, h, _⟩
      omega
    have h : (N : ℝ) ≤ u := by exact_mod_cast (not_le.mp hu).le
    rw [count, hzero, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity), cost, ← mul_div_assoc]
    gcongr
    linarith

-- Local change to the main term and its absolute majorant for the error.
private noncomputable def changeAt (P : Pr F) : ℝ :=
  -(κ P + 1 : ℝ) / q ^ (κ P * P.val.natDegree) +
    κ P / q ^ ((κ P + 1) * P.val.natDegree)

private noncomputable def expense (P : Pr F) : ℝ :=
  (κ P + 1 : ℝ) * cost q (κ P * P.val.natDegree) +
    κ P * cost q ((κ P + 1) * P.val.natDegree)

private theorem expense_nonneg (P : Pr F) : 0 ≤ expense κ P := by
  unfold expense cost
  positivity

-- A shift of u incurs a factor (u+1)/q^u. Submultiplicativity lets us keep this
-- same bound at every stage of the sieve, up to a product of local constants.
private theorem finite_bound (s : Finset (Pr F)) (N u : ℕ) :
    |count κ s N u - q ^ (N + 1) / (q - 1) * N * (∏ P ∈ s, (1 + changeAt κ P)) / q ^ u| ≤
      q ^ (N + 1) / (q - 1) * (∏ P ∈ s, (1 + expense κ P)) * cost q u := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simpa using empty_bound κ N u
  | @insert P s hp ih =>
    let k := κ P
    let a := k * P.val.natDegree
    let b := (k + 1) * P.val.natDegree
    let M := q ^ (N + 1) / (q - 1) * N * ∏ Q ∈ s, (1 + changeAt κ Q)
    let E := q ^ (N + 1) / (q - 1) * ∏ Q ∈ s, (1 + expense κ Q)
    let r (v : ℕ) := count κ s N v - M / q ^ v
    have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hE : 0 ≤ E := mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hq.le))
      (Finset.prod_nonneg fun Q _ => add_nonneg zero_le_one (expense_nonneg κ Q))
    have hr (v : ℕ) : |r (u + v)| ≤ E * (cost q u * cost q v) :=
      (ih _).trans (mul_le_mul_of_nonneg_left (cost_add (by positivity) u v) hE)
    rw [count_insert κ hp, Finset.prod_insert hp, Finset.prod_insert hp,
      mul_comm (1 + changeAt κ P), ← mul_assoc _ _ (1 + changeAt κ P)]
    have he : count κ s N u - (k + 1 : ℝ) * count κ s N (u + a) +
        k * count κ s N (u + b) - M * (1 + changeAt κ P) / q ^ u =
        r u - (k + 1 : ℝ) * r (u + a) + k * r (u + b) := by
      unfold r changeAt
      simp only [pow_add q u, div_eq_mul_inv, mul_inv_rev]
      dsimp only [k, a, b]
      ring
    calc
      _ = |r u - (k + 1 : ℝ) * r (u + a) + k * r (u + b)| := congrArg abs he
      _ ≤ |r u| + |(k + 1 : ℝ) * r (u + a)| + |(k : ℝ) * r (u + b)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ E * cost q u + (k + 1 : ℝ) * (E * (cost q u * cost q a)) +
          k * (E * (cost q u * cost q b)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ k + 1 by positivity),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        exact add_le_add (add_le_add (ih u) (mul_le_mul_of_nonneg_left (hr a) (by positivity)))
          (mul_le_mul_of_nonneg_left (hr b) (by positivity))
      _ = _ := by dsimp only [expense, E, a, b, k]; ring

-- A quarter of the exponent absorbs the polynomial losses from the two shifts.
private theorem absorb_square {x : ℝ} (hx : 1 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ 2 * x ^ ((3 / 4 : ℝ) * n) ≤ C * x ^ n := by
  have hx0 : 0 < x := by linarith
  let r := x ^ (-(1 / 4) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r) (by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num))
  let S := ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n
  refine ⟨S / r, div_nonneg (tsum_nonneg fun _ => by positivity) hr.le, fun n => ?_⟩
  have h : (n + 1 : ℝ) ^ 2 * r ^ n ≤ S / r := by
    apply (le_div_iff₀ hr).mpr
    simpa only [Nat.cast_add, Nat.cast_one, pow_succ r n, mul_assoc] using
      hs.le_tsum (n + 1) (fun _ _ => by positivity)
  have he : x ^ ((3 / 4 : ℝ) * n) = r ^ n * x ^ n := by
    rw [show (3 / 4 : ℝ) * n = -(1 / 4) * n + n by ring, Real.rpow_add hx0,
      Real.rpow_mul_natCast hx0.le, Real.rpow_natCast]
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

variable (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)

include hκ in
private theorem expense_summable : Summable (expense κ) := by
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hmin : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hs := summable_primeWeight κ (s := 3 / 4) (by norm_num) (by linarith)
  obtain ⟨C, hC, h⟩ := absorb_square hq
  apply (hs.mul_left (C + C)).of_nonneg_of_le (expense_nonneg κ)
  intro P
  have hd := P.2.2.natDegree_pos
  have hk : κ P ≤ κ P * P.val.natDegree := Nat.le_mul_of_pos_right _ hd
  have bound (n : ℕ) (hn : κ P * P.val.natDegree ≤ n) (a : ℝ) (ha : a ≤ κ P + 1) :
      a * cost q n ≤ C * primeWeight κ (3 / 4) P := by
    have hk' : (κ P : ℝ) ≤ n := by exact_mod_cast hk.trans hn
    calc
      _ ≤ (n + 1 : ℝ) ^ 2 / q ^ n := by
        rw [cost, ← mul_div_assoc, sq]
        gcongr
        linarith
      _ ≤ C * q ^ (-(3 / 4 : ℝ) * n) := by
        rw [neg_mul, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (h n)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast hn) (by norm_num)
  rw [add_mul, expense]
  exact add_le_add (bound _ le_rfl _ le_rfl)
    (bound _ (Nat.mul_le_mul_right _ (Nat.le_succ _)) _ (by linarith))

include hκ in
private theorem change_summable : Summable (changeAt κ) := by
  apply (expense_summable κ hκ).of_norm_bounded
  intro P
  rw [changeAt, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h (a : ℝ) (ha : 0 ≤ a) (d : ℕ) : a / q ^ d ≤ a * cost q d := by
    rw [cost, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right ha (by simp)) (by positivity)
  exact add_le_add (h _ (by positivity) _) (h _ (by positivity) _)

include hκ in
private theorem euler_ne_zero : (∏' P : Pr F, (1 + changeAt κ P)) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun P => ?_) (change_summable κ hκ).norm
  have hk := hκ P P.2.1 P.2.2
  have hpow : (κ P + 1 : ℝ) ≤ q ^ (κ P * P.val.natDegree) := by
    have hq : 2 ≤ q := by exact_mod_cast Fintype.one_lt_card (α := F)
    have h : (κ P + 1 : ℝ) ≤ 2 ^ κ P := by exact_mod_cast (κ P).lt_two_pow_self
    exact h.trans ((pow_le_pow_left₀ (by norm_num) hq _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ P.2.2.natDegree_pos)))
  have hle := (div_le_one (by positivity)).mpr hpow
  have hk' : (0 : ℝ) < κ P := by exact_mod_cast (by omega : 0 < κ P)
  rw [changeAt, neg_div, ← add_assoc, ← sub_eq_add_neg]
  exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hle) (by positivity)).ne'

include hκ in
private theorem pair_bound (N : ℕ) :
    |(bFreeDivisorSum κ 2 N : ℝ) - q ^ (N + 1) / (q - 1) * N * ∏' P, (1 + changeAt κ P)| ≤
      q ^ (N + 1) / (q - 1) * ∏' P, (1 + expense κ P) := by
  have lim (f : Pr F → ℝ) (hf : Summable f) :
      Tendsto (fun s : Finset (Pr F) => ∏ P ∈ s, (1 + f P)) atTop
        (nhds (∏' P, (1 + f P))) := (Real.multipliable_one_add_of_summable hf).hasProd
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (lim _ (change_summable κ hκ)))).abs
    (tendsto_const_nhds.mul (lim _ (expense_summable κ hκ)))
  filter_upwards [eventually_count κ hκ N] with s hs
  simpa only [hs, cost, Nat.cast_zero, zero_add, pow_zero, div_one, mul_one] using
    finite_bound κ s N 0

include hκ in
private theorem one_factor :
    (fun N : ℕ => (bFreeDivisorSum κ 1 N : ℝ) - q ^ N / (1 - 1 / q) *
        ∏' P : Pr F, (1 - 1 / fqNorm P.val ^ κ P)) =O[atTop]
      fun N : ℕ => q ^ N / (1 - 1 / q) * (∏' P : Pr F, (1 - 1 / fqNorm P.val ^ κ P)) / N := by
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have he : (∏' P : Pr F, (1 - 1 / fqNorm P.val ^ κ P)) ≠ 0 := by
    have hw (P : Pr F) : 1 / fqNorm P.val ^ κ P = primeWeight κ 1 P := by
      simp only [fqNorm, ite_eq_right P.2.1.ne_zero, primeWeight, neg_mul, one_mul,
        Real.rpow_neg (by positivity : 0 ≤ q), Real.rpow_natCast, one_div, ← pow_mul,
        mul_comm P.val.natDegree]
    simp_rw [hw, sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun P => ?_)
      (summable_primeWeight κ (s := 1) zero_lt_one (by linarith)).neg.norm
    have hdeg : 0 < κ P * P.val.natDegree :=
      Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) (hκ _ P.2.1 P.2.2)) P.2.2.natDegree_pos
    have hlt : primeWeight κ 1 P < 1 := by
      apply Real.rpow_lt_one_of_one_lt_of_neg hq
      exact mul_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hdeg)
    exact (by linarith : 0 < 1 + -primeWeight κ 1 P).ne'
  have hden : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one (by positivity)).mpr hq)
  have hN : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by positivity
  apply (isBigO_mul_iff_isBigO_div hN).mp
  have hε : 0 < 3 / 4 - 1 / (kappaMin κ : ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < kappaMin κ)).mpr
    linarith
  have h := bFreeDivisorSum_one_isBigO κ hκ hε
  rw [add_sub_cancel] at h
  have hg : (fun N : ℕ => (N : ℝ) * q ^ ((3 / 4 : ℝ) * N)) =O[atTop] fun N : ℕ => q ^ N := by
    obtain ⟨C, _, hC⟩ := absorb_square hq
    apply IsBigO.of_bound C
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ) ≤ (n + 1 : ℝ) ^ 2)
      (by positivity)).trans (hC n)
  have hb := ((isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul h).trans hg
  refine (hb.const_mul_right (div_ne_zero he hden.ne')).congr_right ?_
  intro N
  ring

include hκ in
private theorem two_factors :
    (fun N : ℕ => (bFreeDivisorSum κ 2 N : ℝ) - q ^ N * N / (1 - 1 / q) *
        ∏' P, (1 + changeAt κ P)) =O[atTop]
      fun N : ℕ => q ^ N * N / (1 - 1 / q) * (∏' P, (1 + changeAt κ P)) / N := by
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hd : 0 < q - 1 := by linarith
  let E := ∏' P, (1 + changeAt κ P)
  let D := ∏' P, (1 + expense κ P)
  have hE : E ≠ 0 := euler_ne_zero κ hκ
  apply IsBigO.of_bound (D / |E|)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hm : q ^ N * N / (1 - 1 / q) = q ^ (N + 1) / (q - 1) * N := by
    rw [show 1 - 1 / q = (q - 1) / q by field_simp, pow_succ]
    field_simp
  let A := q ^ (N + 1) / (q - 1)
  have hA : 0 ≤ A := by unfold A; positivity
  rw [hm, Real.norm_eq_abs]
  refine (pair_bound κ hκ N).trans_eq ?_
  change A * D = D / |E| * ‖A * N * E / N‖
  rw [mul_right_comm A, mul_div_cancel_right₀ _ hN', Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hA, mul_left_comm, div_mul_cancel₀ _ (abs_ne_zero.mpr hE)]

private theorem local_factor (P : Pr F) :
    1 - 1 / fqNorm P.val ^ κ P * ((κ P + 1 : ℝ) + 1 / fqNorm P.val * (1 - (κ P + 1 : ℝ))) =
      1 + changeAt κ P := by
  simp only [fqNorm, ite_eq_right P.2.1.ne_zero, changeAt, add_mul, one_mul,
    pow_add, ← pow_mul, mul_comm P.val.natDegree]
  field_simp
  ring

end BFreePairs

open BFreePairs in
/-- **Asymptotic for B-free divisor sums when h is at most 2.** Let $F$ be a finite field with $q$
elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\kappa$ assign a natural
number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every monic irreducible $P$. Let
$h \in \{1, 2\}$ and let $\tilde D_{\kappa,h}(N)$ be the sum of $d_h(f)$ over the monic
$B_\kappa$-free $f$ of degree at most $N$, where $d_h(f)$ is the number of $h$-tuples of monic
polynomials with product $f$, and $f$ is $B_\kappa$-free when no $P^{\kappa(P)}$ with $P$ monic
irreducible divides it. Put $C_P = \binom{h + \kappa(P) - 1}{\kappa(P)}$ and
$$
M(N) = \frac{q^N N^{h-1}}{1 - 1/q}
\prod_P \Bigl(1 - |P|^{-\kappa(P)} \bigl(C_P + |P|^{-1} (1 - C_P)\bigr)\Bigr),
$$
the product running over the monic irreducible $P$. Then
$\tilde D_{\kappa,h}(N) - M(N) = O(M(N)/N)$ as $N \to \infty$.

The paper states this for every $h \ge 1$, but its main term is not correct for $h \ge 3$.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 2, cases `h = 1, 2`
(`integers-2026-A80-thm-2`). -/
public theorem bFreeDivisorSum_isBigO_of_le_two {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {h : ℕ} (hh1 : 1 ≤ h)
    (hh2 : h ≤ 2) :
    (fun N : ℕ => (bFreeDivisorSum κ h N : ℝ) -
        (Fintype.card F : ℝ) ^ N * (N : ℝ) ^ (h - 1) / (1 - 1 / (Fintype.card F : ℝ)) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P *
              ((Nat.choose (h + κ P - 1) (κ P) : ℝ) +
                1 / fqNorm (P : F[X]) * (1 - (Nat.choose (h + κ P - 1) (κ P) : ℝ)))))
      =O[atTop] fun N : ℕ =>
        (Fintype.card F : ℝ) ^ N * (N : ℝ) ^ (h - 1) / (1 - 1 / (Fintype.card F : ℝ)) *
          (∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P *
              ((Nat.choose (h + κ P - 1) (κ P) : ℝ) +
                1 / fqNorm (P : F[X]) * (1 - (Nat.choose (h + κ P - 1) (κ P) : ℝ))))) / N := by
  rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
  · simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, sub_self, mul_zero,
      add_zero, mul_one, Nat.sub_self, pow_zero]
    exact one_factor κ hκ
  · have hbin (k : ℕ) : Nat.choose (2 + k - 1) k = k + 1 := by
      rw [show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
    simp only [hbin, Nat.cast_add, Nat.cast_one, show 2 - 1 = (1 : ℕ) by decide, pow_one,
      local_factor κ]
    exact two_factors κ hκ

end MetaMathlibExt
