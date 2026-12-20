/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Gapped subsequence counts under independent substitutions

The finite, unnormalized identity of Joudaki et al., *Aligning distant sequences to graphs
using long seed sketches* (2023), Supplemental Material C, equations (3)–(15),
<https://doi.org/10.1101/gr.277659.123>. For any word length `n`, order `t ≥ 1`, alphabet
size `s ≥ 2` and `r ∈ [0,1]`, the site pairs are iid: the first symbol is uniform and is
kept with probability `1-r`, otherwise replaced uniformly by a different symbol. We count
occurrences of each gapped subsequence, not just distinct subsequences. The expectation is
of their raw count vectors' squared Euclidean distance. At unequal last positions only the
larger position must be fresh. A common position at *different* ranks is not a matched rank.

When `n.choose (2*t-1)` is nonzero, the main text divides the squared distance by this binomial
coefficient; the supplement divides by twice that coefficient. We use neither normalization and
make no asymptotic claim.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Sketching.TensorEmbedding

open Finset

/-- The choices of `t` distinct positions in a word of length `n`, including noncontiguous
choices. There are no choices for `n < t`. -/
abbrev Positions (n t : ℕ) := ↥((univ : Finset (Fin n)).powersetCard t)

/-- The selected positions of a `t`-element subset of `Fin n`, in increasing rank order. -/
def positions {n t : ℕ} (I : Positions n t) : Fin t ↪o Fin n :=
  I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2

/-- The entry indexed by `u` of the order-`t` tensor of `a`: the number of increasing
`t`-position choices in the length-`n` word spelling `u` over `Fin s`. -/
def count {n t s : ℕ} (a : Fin n → Fin s) (u : Fin t → Fin s) : ℕ :=
  (univ.filter fun I : Positions n t => (fun j => a (positions I j)) = u).card

/-- The unnormalized squared Euclidean distance between the order-`t` count vectors of two
length-`n` words over `Fin s`; differences are taken in `ℝ`, not by truncated subtraction. -/
noncomputable def squaredDistance {n s : ℕ} (t : ℕ) (a b : Fin n → Fin s) : ℝ :=
  ∑ u : Fin t → Fin s, ((count a u : ℝ) - count b u) ^ 2

/-- Joint mass of one ordered pair of symbols. For `2 ≤ s` and `0 ≤ r ≤ 1` this first
chooses a uniform symbol, keeps it with probability `1-r`, and otherwise chooses uniformly
among the other `s-1` symbols. Outside those hypotheses this is only a real weight. -/
noncomputable def siteMass {s : ℕ} (r : ℝ) (z : Fin s × Fin s) : ℝ :=
  (s : ℝ)⁻¹ * (if z.1 = z.2 then 1 - r else r / (s - 1 : ℕ))

/-- Under `2 ≤ s` and `0 ≤ r ≤ 1`, the joint law on word pairs of length `n` is the product
of the symmetric substitution masses across sites. The two symbols at a site need not be
independent. Outside those hypotheses this is a product of real weights. -/
noncomputable def wordMass {n s : ℕ} (r : ℝ) (x : Fin n → Fin s × Fin s) : ℝ :=
  ∏ i, siteMass r (x i)

/-- For `2 ≤ s` and `0 ≤ r ≤ 1`, the finite expectation of the squared distance of the actual
order-`t` count vectors of the two length-`n` words, under the independent site-pair law.
For other parameters this is just the indicated weighted sum. -/
noncomputable def expectedSquaredDistance (n t s : ℕ) (r : ℝ) : ℝ :=
  ∑ x : Fin n → Fin s × Fin s, wordMass r x * squaredDistance t (fun i => (x i).1)
    (fun i => (x i).2)

/-- Number of ranks at which two index tuples select the same position. This counts equality
at corresponding ranks, not the size of the intersection of the tuples' ranges. -/
def sameRank {n t : ℕ} (I J : Fin t → Fin n) : ℕ := ∑ j, if I j = J j then 1 else 0

/-- For `s ≥ 2`, each first symbol has total mass `1/s` for any real `r`. These are
probabilities when `0 ≤ r ≤ 1`. -/
theorem siteMass_row {s : ℕ} (hs : 2 ≤ s) (r : ℝ) (a : Fin s) :
    ∑ b, siteMass r (a, b) = (s : ℝ)⁻¹ := by
  have h : (↑(s - 1) : ℝ) ≠ 0 := by exact_mod_cast (show s - 1 ≠ 0 by omega)
  simp only [siteMass, ← mul_sum]
  rw [← sum_erase_add _ _ (mem_univ a)]
  have ho : (∑ b ∈ univ.erase a, if a = b then 1 - r else r / (s - 1 : ℕ)) = r := by
    calc
      _ = ∑ _b ∈ (univ : Finset (Fin s)).erase a, r / (s - 1 : ℕ) :=
        sum_congr rfl fun b hb => by simp [(ne_of_mem_erase hb).symm]
      _ = r := by simp [card_erase_of_mem, h, div_eq_mul_inv, mul_left_comm]
  rw [ho]; simp

/-- For `s ≥ 2`, each second symbol has total mass `1/s` for any real `r`. These are
probabilities when `0 ≤ r ≤ 1`. -/
theorem siteMass_col {s : ℕ} (hs : 2 ≤ s) (r : ℝ) (b : Fin s) :
    ∑ a, siteMass r (a, b) = (s : ℝ)⁻¹ := by
  simpa only [siteMass, eq_comm] using siteMass_row hs r b

private theorem site_total {s : ℕ} (hs : 2 ≤ s) (r : ℝ) :
    ∑ z : Fin s × Fin s, siteMass r z = 1 := by
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  simp [Fintype.sum_prod_type, siteMass_row hs, h]

/-- Every length-`n` word-pair product weight is nonnegative for `r ∈ [0,1]`.
Together with normalization for `s ≥ 2`, this gives a finite probability law. -/
theorem wordMass_nonneg {n s : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (x : Fin n → Fin s × Fin s) : 0 ≤ wordMass r x := by
  apply prod_nonneg
  intro i _
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  split <;> first | exact sub_nonneg.mpr hr' | exact div_nonneg hr (Nat.cast_nonneg _)

/-- For `s ≥ 2`, the product weights over all pairs of length-`n` words sum to one,
including `n = 0`. For `r ∈ [0,1]` they are probability masses. -/
theorem sum_wordMass (n : ℕ) {s : ℕ} (hs : 2 ≤ s) (r : ℝ) :
    ∑ x : Fin n → Fin s × Fin s, wordMass r x = 1 := by
  simp only [wordMass, ← Fintype.prod_sum, site_total hs, prod_const_one]

private def exchange {ι α : Type*} [DecidableEq ι] (i : ι) :
    ((ι → α) × α) ≃ ((ι → α) × α) :=
  let swap (w : (ι → α) × α) := (Function.update w.1 i w.2, w.1 i)
  have h (w : (ι → α) × α) : swap (swap w) = w := by
    apply Prod.ext
    · funext j
      by_cases hj : j = i <;> simp [swap, Function.update, hj]
    · simp [swap]
  ⟨swap, swap, h, h⟩

private theorem exchange_mass {n s : ℕ} (r : ℝ) (i : Fin n) (x : Fin n → Fin s × Fin s)
    (z : Fin s × Fin s) :
    wordMass r (Function.update x i z) * siteMass r (x i) = wordMass r x * siteMass r z := by
  unfold wordMass
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => siteMass r (x j))
    (mem_univ i), Function.update_self]
  have h := prod_congr (s₁ := univ.erase i) rfl (fun j hj =>
    congrArg (siteMass r) (Function.update_of_ne (ne_of_mem_erase hj) z x))
  rw [h]; ring

private theorem resample {n s : ℕ} (hs : 2 ≤ s) (r : ℝ) (i : Fin n)
    (f : (Fin n → Fin s × Fin s) → ℝ) :
    (∑ x, wordMass r x * f x) =
      ∑ x, wordMass r x * ∑ z, siteMass r z * f (Function.update x i z) := by
  let g (w : (Fin n → Fin s × Fin s) × (Fin s × Fin s)) :=
    wordMass r w.1 * siteMass r w.2 * f w.1
  have h := (exchange (α := Fin s × Fin s) i).sum_comp g
  simp only [Fintype.sum_prod_type, g, exchange, Equiv.coe_fn_mk] at h
  simp only [exchange_mass] at h
  calc
    _ = ∑ x, ∑ z : Fin s × Fin s, wordMass r x * siteMass r z * f x := by
      simp only [← sum_mul, ← mul_sum, site_total hs, mul_one]
    _ = _ := by simpa only [mul_sum, ← mul_assoc, Fintype.sum_prod_type] using h.symm

private def matchWeight {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 1 else 0

private def hit {n t s : ℕ} (p q : Fin s × Fin s → Fin s) (I J : Fin t → Fin n)
    (x : Fin n → Fin s × Fin s) : ℝ :=
  ∏ j, matchWeight (p (x (I j))) (q (x (J j)))

private theorem hit_eq {n t s : ℕ} (p q : Fin s × Fin s → Fin s) (I J : Fin t → Fin n)
    (x : Fin n → Fin s × Fin s) :
    hit p q I J x = matchWeight (fun j => p (x (I j))) (fun j => q (x (J j))) := by
  classical
  by_cases h : (fun j => p (x (I j))) = (fun j => q (x (J j)))
  · simp [hit, matchWeight, congrFun h]
  · obtain ⟨j, hj⟩ : ∃ j, p (x (I j)) ≠ q (x (J j)) := by simpa [funext_iff] using h
    simp only [hit, matchWeight, h, ite_false]
    exact prod_eq_zero (mem_univ j) (by simp [hj])

private theorem integrate_last {n s : ℕ} (hs : 2 ≤ s) (r : ℝ) (i : Fin n)
    (F L : (Fin n → Fin s × Fin s) → ℝ) (c : ℝ)
    (hF : ∀ x z, F (Function.update x i z) = F x)
    (hL : ∀ x, ∑ z, siteMass r z * L (Function.update x i z) = c) :
    (∑ x, wordMass r x * (F x * L x)) = (∑ x, wordMass r x * F x) * c := by
  rw [resample hs r i (fun x => F x * L x)]
  simp only [hF, mul_left_comm (siteMass r _) (F _), ← mul_sum, hL, sum_mul, mul_assoc]

private theorem hit_update {n t s : ℕ} (p q : Fin s × Fin s → Fin s) (I J : Fin t → Fin n)
    (i : Fin n) (hI : ∀ j, I j < i) (hJ : ∀ j, J j < i) (x : Fin n → Fin s × Fin s)
    (z : Fin s × Fin s) : hit p q I J (Function.update x i z) = hit p q I J x := by
  simp only [hit, Function.update_of_ne (hI _).ne, Function.update_of_ne (hJ _).ne]

-- Integrate the last equality after conditioning on every site except the larger last index.
-- The value at the smaller index is allowed to occur anywhere in the two prefixes.
private theorem hit_product {n s : ℕ} (hs : 2 ≤ s) (r : ℝ) (p q : Fin s × Fin s → Fin s)
    (d : ℝ) (hp : ∀ a, ∑ z, siteMass r z * matchWeight (p z) a = (s : ℝ)⁻¹)
    (hq : ∀ a, ∑ z, siteMass r z * matchWeight a (q z) = (s : ℝ)⁻¹)
    (hd : ∑ z, siteMass r z * matchWeight (p z) (q z) = d)
    {t : ℕ} (I J : Fin t → Fin n) (hI : StrictMono I) (hJ : StrictMono J) :
    (∑ x, wordMass r x * hit p q I J x) = ∏ j, if I j = J j then d else (s : ℝ)⁻¹ := by
  induction t with
  | zero => simpa [hit] using sum_wordMass n hs r
  | succ t ih =>
    let A := fun j : Fin t => I j.castSucc
    let B := fun j : Fin t => J j.castSucc
    let a := I (Fin.last t)
    let b := J (Fin.last t)
    have ha (j : Fin t) : A j < a := hI (Fin.castSucc_lt_last j)
    have hb (j : Fin t) : B j < b := hJ (Fin.castSucc_lt_last j)
    have hpre := ih A B (hI.comp Fin.strictMono_castSucc) (hJ.comp Fin.strictMono_castSucc)
    rw [Fin.prod_univ_castSucc, ← hpre]
    have splitHit (x) : hit p q I J x = hit p q A B x * matchWeight (p (x a)) (q (x b)) :=
      Fin.prod_univ_castSucc _
    simp only [splitHit]
    change _ = _ * (if a = b then d else _)
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_right h.ne]
      apply integrate_last hs r b
      · exact hit_update p q A B b (fun j => (ha j).trans h) hb
      · intro x
        simpa only [Function.update_self, Function.update_of_ne h.ne] using hq (p (x a))
    · rw [ite_eq_left h]
      apply integrate_last hs r b
      · exact hit_update p q A B b (fun j => h ▸ ha j) hb
      · intro x
        simpa only [h, Function.update_self] using hd
    · rw [ite_eq_right h.ne']
      apply integrate_last hs r a
      · exact hit_update p q A B a ha (fun j => (hb j).trans h)
      · intro x
        simpa only [Function.update_self, Function.update_of_ne h.ne] using hp (q (x b))

private def side {s : ℕ} (b : Bool) (z : Fin s × Fin s) : Fin s :=
  if b then z.2 else z.1

private theorem marginal {s : ℕ} (hs : 2 ≤ s) (r : ℝ) (b : Bool) (a : Fin s) :
    ∑ z, siteMass r z * matchWeight (side b z) a = (s : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type]
  cases b
  · simpa [side, matchWeight, mul_ite, sum_ite_irrel] using siteMass_row hs r a
  · rw [sum_comm]
    simpa [side, matchWeight, mul_ite, sum_ite_irrel] using siteMass_col hs r a

private theorem paired {s : ℕ} (hs : 2 ≤ s) (r : ℝ) (b c : Bool) :
    ∑ z : Fin s × Fin s, siteMass r z * matchWeight (side b z) (side c z) =
      if b = c then 1 else 1-r := by
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have diag : (∑ z : Fin s × Fin s, siteMass r z * matchWeight z.1 z.2) = 1-r := by
    simp [Fintype.sum_prod_type, matchWeight, mul_ite, siteMass, h]
  cases b <;> cases c <;> first
    | simpa [side, matchWeight] using site_total hs r
    | simpa [side] using diag
    | simpa [side, matchWeight, eq_comm] using diag

private theorem overlap_prod {n t : ℕ} (I J : Fin t → Fin n) (u d : ℝ) :
    (∏ j, if I j = J j then d else u) = u ^ (t - sameRank I J) * d ^ sameRank I J := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin t))) (fun j => I j = J j)
  simp only [card_univ, Fintype.card_fin] at h
  simp only [sameRank, sum_boole, Nat.cast_id, prod_ite, prod_const]
  rw [show t - (univ.filter fun j => I j = J j).card = (univ.filter fun j => ¬ I j = J j).card
      by omega, mul_comm]

private theorem collision_value {n t s : ℕ} (hs : 2 ≤ s) (r : ℝ) (b c : Bool)
    (I J : Fin t → Fin n) (hI : StrictMono I) (hJ : StrictMono J) :
    (∑ x : Fin n → Fin s × Fin s, wordMass r x *
      matchWeight (fun j => side b (x (I j))) (fun j => side c (x (J j)))) =
      (s : ℝ)⁻¹ ^ (t - sameRank I J) * (if b = c then 1 else 1-r) ^ sameRank I J := by
  simp_rw [← hit_eq]
  rw [hit_product hs r (side b) (side c) _ (marginal hs r b) _ (paired hs r b c) I J hI hJ,
    overlap_prod]
  intro a
  simpa only [matchWeight, eq_comm] using marginal hs r c a

/-- For `s ≥ 2` and `r ∈ [0,1]`, increasing tuples `I,J` in length `n` have pure collision
probability `(1/s)^(t-k)` under the iid symmetric site-pair law. The event compares the two
subsequences of the *first* word; `k` counts equal positions at corresponding ranks. -/
theorem pure_collision {n t s : ℕ} (hs : 2 ≤ s) (r : Set.Icc (0 : ℝ) 1)
    (I J : Fin t ↪o Fin n) :
    (∑ x : Fin n → Fin s × Fin s, wordMass r x *
      (if (fun j => (x (I j)).1) = (fun j => (x (J j)).1) then 1 else 0)) =
        (s : ℝ)⁻¹ ^ (t - sameRank I J) := by
  simpa [matchWeight, side] using collision_value hs r false false I J I.strictMono J.strictMono

/-- For `s ≥ 2` and `r ∈ [0,1]`, the probability that the first word at increasing tuple `I`
spells the second word at increasing tuple `J`, under the iid symmetric site-pair law on
length-`n` word pairs. Each of the `k` equal ranks contributes `1-r`, each other rank `1/s`. -/
theorem cross_collision {n t s : ℕ} (hs : 2 ≤ s) (r : Set.Icc (0 : ℝ) 1)
    (I J : Fin t ↪o Fin n) :
    (∑ x : Fin n → Fin s × Fin s, wordMass r x *
      (if (fun j => (x (I j)).1) = (fun j => (x (J j)).2) then 1 else 0)) =
        (s : ℝ)⁻¹ ^ (t - sameRank I J) * (1 - r) ^ sameRank I J := by
  simpa [matchWeight, side] using collision_value hs r false true I J I.strictMono J.strictMono

private theorem sum_match {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    ∑ u, matchWeight a u * matchWeight b u = matchWeight a b := by
  simp [matchWeight]

private theorem count_as_sum {n t s : ℕ} (a : Fin n → Fin s) (u : Fin t → Fin s) :
    (count a u : ℝ) = ∑ I : Positions n t, matchWeight (fun j => a (positions I j)) u := by
  simp [count, matchWeight, sum_boole]

private theorem count_dot {n t s : ℕ} (a b : Fin n → Fin s) :
    (∑ u : Fin t → Fin s, (count a u : ℝ) * count b u) =
      ∑ I : Positions n t, ∑ J : Positions n t,
        matchWeight (fun j => a (positions I j)) (fun j => b (positions J j)) := by
  simp_rw [count_as_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_comm]
  simp only [sum_match]

private theorem expectation_dot {n t s : ℕ} (hs : 2 ≤ s) (r : ℝ) (b c : Bool) :
    (∑ x : Fin n → Fin s × Fin s, wordMass r x * ∑ u : Fin t → Fin s,
      (count (fun i => side b (x i)) u : ℝ) * count (fun i => side c (x i)) u) =
      ∑ I : Positions n t, ∑ J : Positions n t,
        (s : ℝ)⁻¹ ^ (t - sameRank (positions I) (positions J)) *
        (if b = c then 1 else 1-r) ^ sameRank (positions I) (positions J) := by
  simp_rw [count_dot, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_comm]
  exact sum_congr rfl fun J _ => collision_value hs r b c _ _ (positions I).strictMono
    (positions J).strictMono

/-- Exact finite expected squared Euclidean distance of the **unnormalized occurrence-count
vectors** of order `t`, for two length-`n` words on `s ≥ 2` symbols. Sites are iid pairs:
the first symbol is uniform and, with probability `r ∈ [0,1]`, it is replaced uniformly by a
different symbol. The sum ranges over all ordered pairs of increasing `t`-tuples; only their
same-rank coincidences count. The identity also holds at `t = 0` and when `n < t`. -/
theorem expectedSquaredDistance_eq (n t : ℕ) {s : ℕ} (hs : 2 ≤ s) (r : Set.Icc (0 : ℝ) 1) :
    expectedSquaredDistance n t s r = 2 * ∑ I : Positions n t, ∑ J : Positions n t,
      (s : ℝ)⁻¹ ^ (t - sameRank (positions I) (positions J)) *
        (1 - (1 - r) ^ sameRank (positions I) (positions J)) := by
  let D (b c : Bool) (x : Fin n → Fin s × Fin s) := ∑ u : Fin t → Fin s,
    (count (fun i => side b (x i)) u : ℝ) * count (fun i => side c (x i)) u
  have expand (x : Fin n → Fin s × Fin s) :
      squaredDistance t (fun i => (x i).1) (fun i => (x i).2) =
        D false false x + D true true x - (D false true x + D false true x) := by
    simp only [squaredDistance, D, side, Bool.false_eq_true, ite_false, ite_true,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold expectedSquaredDistance
  simp_rw [expand, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  simp only [D, expectation_dot hs, Bool.false_eq_true, ite_false, ite_true, one_pow, mul_one]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

/-- Summing all entries of an unnormalized order-`t` tensor on a length-`n` word gives
`n.choose t`: every position choice contributes one occurrence, even when words repeat. -/
theorem sum_count {n s : ℕ} (t : ℕ) (a : Fin n → Fin s) :
    (∑ u : Fin t → Fin s, count a u) = n.choose t := by
  have h (u : Fin t → Fin s) : count a u =
      ∑ I : Positions n t, if (fun j => a (positions I j)) = u then 1 else 0 := by
    simp [count, sum_boole]
  simp_rw [h]
  rw [sum_comm]
  simp [Positions, card_powersetCard]

private theorem singleton_rank {n : ℕ} (I J : Positions n 1) :
    sameRank (positions I) (positions J) = if I = J then 1 else 0 := by
  have h : positions I 0 = positions J 0 ↔ I = J := by
    constructor
    · intro e
      have f : positions I = positions J := by
        apply DFunLike.ext
        intro j
        rwa [Subsingleton.elim j 0]
      apply Subtype.ext
      simpa only [positions, image_orderEmbOfFin_univ] using
        congrArg (fun g : Fin 1 ↪o Fin n => univ.image g) f
    · rintro rfl; rfl
  simp only [sameRank, Fin.sum_univ_one, h]

/-- At order one the actual unnormalized count-vector distance has expectation `2nr` for
length `n`, `s ≥ 2`, and `r ∈ [0,1]` under iid symmetric, forced-different substitutions. -/
theorem expectedSquaredDistance_one (n : ℕ) {s : ℕ} (hs : 2 ≤ s) (r : Set.Icc (0 : ℝ) 1) :
    expectedSquaredDistance n 1 s r = 2 * n * r := by
  rw [expectedSquaredDistance_eq n 1 hs r]
  simp_rw [singleton_rank]
  have h (I J : Positions n 1) : (s : ℝ)⁻¹ ^ (1 - (if I = J then 1 else 0 : ℕ)) *
      (1 - (1 - (r : ℝ)) ^ (if I = J then 1 else 0 : ℕ)) = if I = J then (r : ℝ) else 0 := by
    by_cases e : I = J <;> simp [e]
  simp_rw [h]
  simp [Positions, card_powersetCard, mul_assoc]

/-- When the order exceeds the word length there are no position choices: for `s ≥ 2` and
`r ∈ [0,1]` the expected unnormalized squared distance under iid symmetric site pairs is zero. -/
theorem expectedSquaredDistance_of_lt {n t s : ℕ} (hnt : n < t) (hs : 2 ≤ s)
    (r : Set.Icc (0 : ℝ) 1) : expectedSquaredDistance n t s r = 0 := by
  have : IsEmpty (Positions n t) := ⟨fun I => by
    have h := card_le_card (mem_powersetCard.mp I.property).1
    rw [(mem_powersetCard.mp I.property).2, card_univ, Fintype.card_fin] at h
    omega⟩
  simp [expectedSquaredDistance_eq n t hs r]

/-- With no substitutions (`r = 0`), the unnormalized squared count-vector distance has
expectation zero for iid symmetric site pairs on `s ≥ 2` symbols, at every length and order. -/
theorem expectedSquaredDistance_zero_rate (n t : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    expectedSquaredDistance n t s 0 = 0 := by
  simpa using expectedSquaredDistance_eq n t hs (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)

end Cslib.Bioinformatics.Sketching.TensorEmbedding
