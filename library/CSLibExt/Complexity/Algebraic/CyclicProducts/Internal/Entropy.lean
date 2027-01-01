/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Bounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting arrangements with multiplicities

A deal gives just the category at each position, forgetting the identity of repeated
cards. A decorated deal additionally picks a symbol from each indicated alphabet.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset

noncomputable section

variable {A : Type} [Fintype A]

/-- Category `i` has `w i * n` indexed positions. -/
abbrev Positions (w : A → ℕ) (n : ℕ) := Σ i, Fin (w i * n)

/-- These maps record only the category at each position after a permutation. -/
def deals (w : A → ℕ) (n : ℕ) : Finset (Positions w n → A) := by
  classical
  exact univ.image fun π : Equiv.Perm (Positions w n) => fun j => (π j).1

/-- A deal is a category assignment obtained by permuting positions. -/
abbrev Deal (w : A → ℕ) (n : ℕ) := ↥(deals w n)

variable {w : A → ℕ} {n : ℕ}

/-- Every deal is realised by a permutation of the positions. -/
theorem Deal.indexing (d : Deal w n) :
    ∃ π : Equiv.Perm (Positions w n), ∀ j, (π j).1 = d.val j := by
  classical
  obtain ⟨π, _, hπ⟩ := mem_image.mp d.property
  exact ⟨π, congrFun hπ⟩

/-- Choose a permutation realising the deal. -/
def Deal.order (d : Deal w n) := d.indexing.choose

/-- The first component of the chosen permutation gives the dealt category. -/
theorem Deal.fst (d : Deal w n) (j : Positions w n) : (d.order j).1 = d.val j :=
  d.indexing.choose_spec j

/-- The identity permutation deals each position its original category. -/
def idDeal (w : A → ℕ) (n : ℕ) : Deal w n := by
  classical
  exact ⟨Sigma.fst, mem_image.mpr ⟨Equiv.refl _, mem_univ _, rfl⟩⟩

/-- Summing a function into an additive commutative monoid over a deal counts each value with its
prescribed multiplicity. -/
theorem Deal.sum {R : Type} [AddCommMonoid R] (d : Deal w n) (f : A → R) :
    ∑ j, f (d.val j) = ∑ i, (w i * n) • f i := by
  simp_rw [← d.fst]
  refine (Equiv.sum_comp d.order (fun j => f j.1)).trans ?_
  rw [Fintype.sum_sigma]
  simp

private theorem Deal.prod {R : Type} [CommMonoid R] (d : Deal w n) (f : A → R) :
    ∏ j, f (d.val j) = ∏ i, f i ^ (w i * n) := by
  simp_rw [← d.fst]
  refine (Equiv.prod_comp d.order (fun j => f j.1)).trans ?_
  rw [Fintype.prod_sigma]
  simp

private theorem complete_index (w : A → ℕ) (n : ℕ) :
    (∑ i, w i * n).factorial ≤ (deals w n).card * ∏ i, (w i * n).factorial := by
  classical
  let back (s : Deal w n × (∀ i, Equiv.Perm (Fin (w i * n)))) : Equiv.Perm (Positions w n) :=
    s.1.order.trans (Equiv.sigmaCongrRight s.2)
  have hs : Function.Surjective back := by
    intro π
    let d : Deal w n := ⟨fun j => (π j).1, mem_image.mpr ⟨π, mem_univ _, rfl⟩⟩
    let g := d.order.symm.trans π
    have eq (j : Positions w n) : (g j).1 = j.1 := by
      change d.val (d.order.symm j) = _
      rw [← d.fst, Equiv.apply_symm_apply]
    let f (i : A) (a : Fin (w i * n)) : Fin (w i * n) :=
      Fin.cast (congrArg (fun i => w i * n) (eq ⟨i, a⟩)) (g ⟨i, a⟩).2
    have hf (i : A) (a : Fin (w i * n)) : (⟨i, f i a⟩ : Positions w n) = g ⟨i, a⟩ := by
      apply Sigma.ext
      · exact (eq ⟨i, a⟩).symm
      have move {a b : ℕ} (e : a = b) (z : Fin a) : HEq (Fin.cast e z) z := by
        subst b
        rfl
      exact move (congrArg (fun i => w i * n) (eq ⟨i, a⟩)) _
    have inj (i : A) : Function.Injective (f i) := by
      intro a b h
      have e : g ⟨i, a⟩ = g ⟨i, b⟩ := by rw [← hf, ← hf, h]
      exact eq_of_heq (Sigma.mk.inj (g.injective e)).2
    let q := fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i))
    have e : Equiv.sigmaCongrRight q = g := by
      ext1 j
      exact hf j.1 j.2
    refine ⟨(d, q), ?_⟩
    change d.order.trans (Equiv.sigmaCongrRight q) = π
    rw [e]
    ext1 j
    simp [g]
  simpa [Positions, Fintype.card_perm, Fintype.card_pi, Fintype.card_sigma] using
    Fintype.card_le_of_surjective back hs

/-- A marked deal chooses a symbol from the dealt category's alphabet at each position. -/
abbrev Marked (w : A → ℕ) (n : ℕ) (B : A → Type) :=
  Σ d : Deal w n, (∀ j, B (d.val j))

variable [DecidableEq A] (w n) (B : A → Type) [∀ i, Fintype (B i)]

/-- For finite alphabets and finite decidable categories, the marked count is the deal count
times the product of alphabet sizes raised to their multiplicities. -/
theorem marked_count : Fintype.card (Marked w n B) =
    (deals w n).card * ∏ i, (Fintype.card (B i)) ^ (w i * n) := by
  classical
  rw [Fintype.card_sigma, ← Fintype.card_coe (deals w n), ← card_univ]
  refine sum_const_nat fun d _ => ?_
  rw [Fintype.card_pi]
  exact d.prod fun i => Fintype.card (B i)

private theorem rate_single {w t v e : ℕ} (hw : 0 < w) (ht : 0 < t) (hv : 0 < v)
    (hc : digits * w ≤ t * v * below e rounds) :
    (e : ℝ) / unitCost ≤ Real.log t + Real.log v - Real.log w := by
  have rate : (w : ℝ) ≤ (t * (v : ℝ)) * Real.exp (-(e : ℝ) / unitCost) := by
    have h := (discount_bounds e).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (w : ℝ)]
    exact_mod_cast hc
  have hlog := Real.log_le_log (by positivity) rate
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_exp, neg_div] at hlog
  linarith

private theorem rate_factor {w t v e k : ℕ} (hw : 0 < w) (ht : 0 < t) (hv : 0 < v)
    (hk : 0 < k) (hc : digits * w ≤ t * v * below e rounds) :
    let n := k ^ 2
    (n : ℝ) * (w * (e : ℝ)) / unitCost + Real.log (w * n).factorial ≤
      (w * (n : ℝ)) * (Real.log (t * n : ℕ) - 1) + Real.log (v ^ (w * n) : ℕ) +
      (w + 4 : ℝ) * k := by
  dsimp only
  have hlog := Real.sum_log_le (show 1 ≤ (↑(w * k ^ 2 : ℕ) : ℝ) by
    exact_mod_cast (show 1 ≤ w * k ^ 2 from Nat.mul_pos hw (pow_pos hk 2)))
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow] at hlog
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have err : Real.log w + 2 * Real.log k + 1 ≤ (w + 4 : ℝ) * k := by
    nlinarith [Real.log_le_self (show 0 ≤ (k : ℝ) by positivity),
      Real.log_le_self (show 0 ≤ (w : ℝ) by positivity)]
  have lower := mul_le_mul_of_nonneg_left (rate_single hw ht hv hc)
    (show 0 ≤ (w : ℝ) * (k : ℝ) ^ 2 by positivity)
  rw [← mul_div_assoc, show (w : ℝ) * (k : ℝ) ^ 2 * e = (k : ℝ) ^ 2 * (w * (e : ℝ)) by ring]
    at lower
  push_cast at hlog ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- The logarithmic error coefficient sums each weight plus four. -/
def errorBudget (w : A → ℕ) := ∑ i, (w i + 4 : ℝ)

omit [DecidableEq A] in
/-- For finitely many positive weights summing to `t > 0`, nonempty finite alphabets and `k > 0`,
if `digits * w i ≤ t * |B i| * below (e i) rounds` for each category, the marked count at `k²` is
positive and its logarithm is at least `k² * (∑ i, w i * e i) / unitCost - errorBudget w * k`. -/
theorem inventory_rate {t k : ℕ} (e : A → ℕ) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hs : ∑ i, w i = t) (hv : ∀ i, 0 < Fintype.card (B i)) (hk : 0 < k)
    (hc : ∀ i, digits * w i ≤ t * Fintype.card (B i) * below (e i) rounds) :
    0 < (deals w (k ^ 2)).card * (∏ i, Fintype.card (B i) ^ (w i * k ^ 2)) ∧
    ((k : ℝ) ^ 2 * ((∑ i, w i * e i : ℕ) : ℝ)) / unitCost ≤
      Real.log ((deals w (k ^ 2)).card *
        (∏ i, Fintype.card (B i) ^ (w i * k ^ 2)) : ℕ) + errorBudget w * k := by
  let n := k ^ 2
  have hn : 0 < n := pow_pos hk _
  have ha : 0 < (deals w n).card := card_pos.mpr ⟨_, (idDeal w n).property⟩
  have hb : 0 < ∏ i, Fintype.card (B i) ^ (w i * n) := prod_pos fun i _ => pow_pos (hv i) _
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  have cs := complete_index w n
  rw [← sum_mul, hs] at cs
  have l := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr cs)
  have pf : 0 < ∏ i, (w i * n).factorial := prod_pos fun i _ => Nat.factorial_pos _
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast pf.ne'),
    Nat.cast_prod, Real.log_prod (by
      intro i _; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
    at l
  have hfact := Real.le_sum_log_nat (t * n)
  rw [Real.sum_log_eq_log_factorial] at hfact
  have v := sum_le_sum (s := univ) fun i _ => rate_factor (hw i) ht (hv i) hk (hc i)
  change (∑ i, ((n : ℝ) * (w i * (e i : ℝ)) / unitCost + Real.log (w i * n).factorial)) ≤
    ∑ i, ((w i * (n : ℝ)) * (Real.log (t * n : ℕ) - 1) +
      Real.log (Fintype.card (B i) ^ (w i * n) : ℕ) + (w i + 4 : ℝ) * k) at v
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum,
    ← sum_mul, ← sum_mul, ← Nat.cast_sum, hs, ← sum_mul] at v
  rw [← Nat.cast_pow, Nat.cast_mul (deals w (k ^ 2)).card, Real.log_mul
    (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne'), Nat.cast_prod,
    Real.log_prod (by intro i _; exact Nat.cast_ne_zero.mpr (pow_pos (hv i) _).ne')]
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul (w _) (e _)]
  change (n : ℝ) * _ / unitCost ≤ _
  dsimp only [errorBudget]
  rw [Nat.cast_mul t n] at hfact v
  linarith only [v, l, hfact]

-- A conditional probability on each position bounds the number of words, even
-- if the same word meets several tests. Costs may include signed corrections.
/-- A finite set injecting into allowed words over finitely many finite alphabets has size at
most `exp u` if the scaled cost of every image is at most `u` and the allowed discounts sum to at
most one at each position. -/
theorem cost_bound {I : Type} [Fintype I]
    {D : I → Type} [∀ i, Fintype (D i)] {J : Type} (L : Finset J)
    (f : J → ∀ i, D i) (hf : Set.InjOn f (L : Set J)) (allow : ∀ i, D i → Bool)
    (price : ∀ i, D i → ℤ) (u : ℝ)
    (hn : ∀ i, (∑ d, if allow i d then Real.exp (-(price i d : ℝ) / unitCost) else 0) ≤ 1)
    (ha : ∀ j ∈ L, ∀ i, allow i (f j i))
    (hb : ∀ j ∈ L, ((∑ i, price i (f j i) : ℤ) : ℝ) / unitCost ≤ u) :
    (L.card : ℝ) ≤ Real.exp u := by
  classical
  let W (i : I) (d : D i) : ℝ := if allow i d then Real.exp (-(price i d : ℝ) / unitCost) else 0
  have nn (i : I) (d : D i) : 0 ≤ W i d := by unfold W; split <;> positivity
  have total : (∑ x : ∀ i, D i, ∏ i, W i (x i)) ≤ 1 := by
    rw [← Fintype.prod_sum]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun d _ => nn i d) fun i _ => hn i
  have lo : ∑ _ ∈ L, Real.exp (-u) ≤ 1 := by
    apply le_trans _ total
    apply sum_le_sum_of_injOn f hf (subset_univ _)
    · intro j hj
      simp only [W, ha j hj, ↓reduceIte]
      rw [← Real.exp_sum, Real.exp_le_exp, ← sum_div, sum_neg_distrib, neg_div, neg_le_neg_iff]
      simpa only [Int.cast_sum] using hb j hj
    · exact fun x _ _ => prod_nonneg fun i _ => nn i _
  rw [sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    one_mul] at lo
  exact lo

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
