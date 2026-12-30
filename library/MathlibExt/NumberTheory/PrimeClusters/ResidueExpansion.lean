/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.PrimeClusters.ShiftCoordinates
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# From residue counts to products of local tables

At a new prime the common background retains the current modulus. Each exceptional
value adds one congruence, hence one prime to the modulus. The same expansion of the
model counts gives the local mean.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q p : ℕ}

/-- Sum of `ν` on the representatives below `N` of a single residue class. -/
@[expose] public noncomputable def classSum (N : ℕ) (a : ZMod q) (ν : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range N, if a = (x : ZMod q) then ν x else 0

/-- For coprime moduli `q` and `p`, the class modulo `q * p` that agrees with `a` modulo
`q` and with `-h` modulo `p`. -/
@[expose] public noncomputable def adjoinShift (hc : q.Coprime p) (a : ZMod q)
    (h : ℕ) : ZMod (q * p) := (ZMod.chineseRemainder hc).symm (a, -(h : ZMod p))

/-- For coprime `q` and `p`, a natural number `x` represents the adjoined class modulo
`q * p` exactly when it represents `a` modulo `q` and `-h` modulo `p`. -/
public lemma adjoinShift_eq (hc : q.Coprime p) (a : ZMod q) (h x : ℕ) :
    adjoinShift hc a h = (x : ZMod (q * p)) ↔ a = (x : ZMod q) ∧ -(h : ZMod p) = x := by
  rw [adjoinShift, RingEquiv.symm_apply_eq, map_natCast, Prod.ext_iff]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The forbidden class hit at `x`, if any. In the applications the forbidden classes
are pairwise distinct modulo `p`. -/
@[expose] public noncomputable def hitSlot (h : ι → ℕ) (p x : ℕ) : Option ι := by
  classical
  exact if e : ∃ i, -(h i : ZMod p) = x then some e.choose else none

omit [DecidableEq ι] in
private lemma table_expand (h : ι → ℕ) (hi : Function.Injective (fun i ↦ (h i : ZMod p)))
    (f : Option ι → ℝ) (x : ℕ) :
    f (hitSlot h p x) = f none + ∑ i, if -(h i : ZMod p) = x then f (some i) - f none else 0 := by
  unfold hitSlot
  split
  next e =>
    rw [sum_eq_single_of_mem e.choose (mem_univ _), ite_eq_left e.choose_spec]
    · ring
    intro i _ hne
    exact ite_eq_right fun he ↦ hne (hi (neg_injective (he.trans e.choose_spec.symm)))
  next e =>
    rw [sum_eq_zero (fun i _ ↦ ite_eq_right (fun he ↦ e ⟨i,he⟩)), add_zero]

omit [DecidableEq ι] in
private lemma sum_expand (h : ι → ℕ) (hi : Function.Injective (fun i ↦ (h i : ZMod p)))
    (f : Option ι → ℝ) (hc : q.Coprime p) (N : ℕ) (a : ZMod q) (ν : ℕ → ℝ) :
    classSum N a (fun x ↦ ν x * f (hitSlot h p x)) =
      f none * classSum N a ν + ∑ i, (f (some i) - f none) *
        classSum N (adjoinShift hc a (h i)) ν := by
  simp only [classSum, mul_sum]
  rw [sum_comm (s := univ), ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [table_expand h hi f x, mul_add, mul_sum]
  by_cases ha : a = (x : ZMod q)
  · simp only [ha, ↓reduceIte, adjoinShift_eq, true_and, mul_ite_zero]
    simp only [mul_comm (ν x)]
  simp [adjoinShift_eq,ha]

/-- For each `p ∈ P`, positive `q` coprime to `p`, class `a` modulo `q` and slot `i`,
adjoining the shift `h i` gives model count zero if `i ∈ S`, and otherwise gives
`M q a / (p - S.card)`. -/
@[expose] public def RespectsSlots (P : Finset ℕ) (S : Finset ι) (h : ι → ℕ)
    (M : (q : ℕ) → ZMod q → ℝ) : Prop :=
  ∀ p ∈ P, ∀ q : ℕ, 0 < q → ∀ (hc : q.Coprime p) (a : ZMod q) (i : ι),
    M (q * p) (adjoinShift hc a (h i)) =
      if i ∈ S then 0 else M q a / ((p : ℝ) - S.card)

private lemma model_expand {P S} {h : ι → ℕ} {M : (q : ℕ) → ZMod q → ℝ}
    (hm : RespectsSlots P S h M) (hp : p ∈ P) (hq : 0 < q) (hc : q.Coprime p)
    (a : ZMod q) (f : Option ι → ℝ) (L : ℝ) :
    M q a * (localMean p S f * L) =
      f none * (M q a * L) + ∑ i, (f (some i) - f none) *
        (M (q * p) (adjoinShift hc a (h i)) * L) := by
  simp_rw [hm p hp q hq hc]
  rw [localMean, ← filter_notMem_eq_sdiff]
  simp_rw [sum_filter, sum_div, add_mul, sum_mul, mul_add, mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]; ring

/-- Sum over subsets `d` of `P` of `δ (q * ∏ p ∈ d, p)`, weighted by a factor `C` for
each `p ∈ d` and `C/p` for each `p ∈ P` outside `d`. -/
@[expose] public noncomputable def expansionBound (P : Finset ℕ) (q : ℕ) (C : ℝ)
    (δ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.powerset, (∏ p ∈ P, if p ∈ d then C else C / p) * δ (q * ∏ p ∈ d, p)

private lemma expansion_insert {P : Finset ℕ} (hp : p ∉ P) (C : ℝ) (δ : ℕ → ℝ) :
    expansionBound (insert p P) q C δ =
      C / p * expansionBound P q C δ + C * expansionBound P (q * p) C δ := by
  rw [expansionBound, sum_powerset_insert hp, expansionBound, expansionBound, mul_sum, mul_sum]
  apply congrArg₂ (· + ·) <;> refine sum_congr rfl fun d hd ↦ ?_
  · have hn : p ∉ d := fun h ↦ hp (mem_powerset.mp hd h)
    rw [prod_insert hp, ite_eq_right hn, mul_assoc]
  · have hn : p ∉ d := fun h ↦ hp (mem_powerset.mp hd h)
    rw [prod_insert hp, ite_eq_left (mem_insert_self ..), prod_insert hn, mul_assoc,
      ← mul_assoc q]
    have he (u : ℕ) (hu : u ∈ P) : u ∈ insert p d ↔ u ∈ d := by
      simp [show u ≠ p from fun he ↦ hp (he ▸ hu)]
    congr 2
    exact prod_congr rfl fun u hu ↦ by simp only [he u hu]

omit [DecidableEq ι] in
private lemma combine_errors {f : Option ι → ℝ} {C A B x y : ℝ} {u v : ι → ℝ}
    (hf : |f none| ≤ C / p) (hc : (∑ i, |f (some i) - f none|) ≤ C)
    (hx : |x - y| ≤ A) (hu : ∀ i, |u i - v i| ≤ B) (hb : 0 ≤ B) :
    |(f none * x + ∑ i, (f (some i) - f none) * u i) -
      (f none * y + ∑ i, (f (some i) - f none) * v i)| ≤ C / p * A + C * B := by
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hf hx (abs_nonneg _) (le_trans (abs_nonneg _) hf)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)

private lemma expansion_nonneg {P : Finset ℕ} {C : ℝ} {δ : ℕ → ℝ}
    (hc : 0 ≤ C) (hd : ∀ d ⊆ P, 0 ≤ δ (q * ∏ p ∈ d, p)) : 0 ≤ expansionBound P q C δ :=
  sum_nonneg fun _ h ↦ mul_nonneg (prod_nonneg (fun _ _ ↦ by split <;> positivity))
    (hd _ (mem_powerset.mp h))

/-- Let `q > 0` and let `P` consist of primes coprime to `q`, with distinct shifts modulo
each prime. Transfer the product of tables to the product of local means. At each `p ∈ P`,
the background has absolute value at most `C / p` and the sum of the absolute deviations
from it is at most `C`, where `C ≥ 0`. The model must satisfy `RespectsSlots` globally.
Discrepancy estimates are required only for moduli `q * ∏ p ∈ d, p` with `d ⊆ P`. -/
public theorem residue_expansion {P : Finset ℕ} {S : Finset ι} (h : ι → ℕ)
    (N : ℕ) (ν : ℕ → ℝ) (M : (q : ℕ) → ZMod q → ℝ) (δ : ℕ → ℝ) (C : ℝ)
    (f : ℕ → Option ι → ℝ) (hq : 0 < q) (a : ZMod q) (hc : 0 ≤ C)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ q.Coprime p ∧ Function.Injective (fun i ↦ (h i : ZMod p)))
    (hf : ∀ p ∈ P, |f p none| ≤ C / p ∧ ∑ i, |f p (some i) - f p none| ≤ C)
    (hm : RespectsSlots P S h M)
    (he : ∀ d ⊆ P, ∀ b : ZMod (q * ∏ p ∈ d, p),
      |classSum N b ν - M _ b| ≤ δ (q * ∏ p ∈ d, p)) :
    |classSum N a (fun x ↦ ν x * ∏ p ∈ P, f p (hitSlot h p x)) -
      M q a * ∏ p ∈ P, localMean p S (f p)| ≤ expansionBound P q C δ := by
  induction P using Finset.induction_on generalizing q with
  | empty =>
    have he' := he ∅ (empty_subset _)
    rw [prod_empty, Nat.mul_one] at he'
    simpa [expansionBound] using he' a
  | @insert p P hnot ih =>
    obtain ⟨hpr,hcop,hinj⟩ := hp p (mem_insert_self ..)
    have hP (u : ℕ) (hu : u ∈ P) := hp u (mem_insert_of_mem hu)
    have hf' (u : ℕ) (hu : u ∈ P) := hf u (mem_insert_of_mem hu)
    have hm' : RespectsSlots P S h M := fun u hu ↦ hm u (mem_insert_of_mem hu)
    have he' (d : Finset ℕ) (hd : d ⊆ P) :
        ∀ b : ZMod (q * p * ∏ u ∈ d, u), |classSum N b ν - M _ b| ≤ δ (q * p * ∏ u ∈ d, u) := by
      rw [mul_assoc,
        ← prod_insert (f := fun u : ℕ ↦ u) (show p ∉ d from fun h ↦ hnot (hd h))]
      exact he _ (insert_subset_insert p hd)
    have hP' (u : ℕ) (hu : u ∈ P) : u.Prime ∧ (q * p).Coprime u ∧
        Function.Injective (fun i ↦ (h i : ZMod u)) := by
      obtain ⟨hpu,hcu,hui⟩ := hP u hu
      exact ⟨hpu,hcu.mul_left ((Nat.coprime_primes hpr hpu).mpr
        (show p ≠ u from fun he ↦ hnot (he ▸ hu))),hui⟩
    have h0 := ih hq a hP hf' hm' (fun d hd ↦ he d (hd.trans (subset_insert ..)))
    have h1 (i : ι) := ih (mul_pos hq hpr.pos) (adjoinShift hcop a (h i)) hP' hf' hm' he'
    have ht (x : ℕ) : ν x * ∏ u ∈ insert p P, f u (hitSlot h u x) =
        (ν x * ∏ u ∈ P, f u (hitSlot h u x)) * f p (hitSlot h p x) := by
      rw [prod_insert hnot]; ring
    simp_rw [ht]
    rw [sum_expand h hinj (f p) hcop, prod_insert hnot, model_expand hm (mem_insert_self ..) hq
      hcop, expansion_insert hnot]
    obtain ⟨ha,hb⟩ := hf p (mem_insert_self ..)
    exact combine_errors ha hb h0 h1 (expansion_nonneg hc (fun d hd ↦
      (abs_nonneg _).trans (he' d hd 0)))

omit [Fintype ι] in
/-- The uniform model respects the unconditioned local means. -/
public lemma respectsSlots_uniform (P : Finset ℕ) (h : ι → ℕ) (X : ℝ) :
    RespectsSlots P ∅ h (fun q _ ↦ X / q) := by
  intro p _ q _ _ _ i
  simp [div_mul_eq_div_div]

open Classical in
/-- The main term for a shift required to be a unit, with total mass `X`. -/
@[expose] public noncomputable def unitMain (X : ℝ) (u q : ℕ) (a : ZMod q) : ℝ :=
  if IsUnit (a + u) then X / q.totient else 0

omit [Fintype ι] in
/-- If `P` consists of primes and the shifts are distinct modulo each of them, unit classes
split according to the local mean omitting exactly the selected slot. -/
public lemma respectsSlots_unit (P : Finset ℕ) (h : ι → ℕ) (X : ℝ) (j : ι)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Function.Injective (fun i ↦ (h i : ZMod p))) :
    RespectsSlots P {j} h (unitMain X (h j)) := by
  intro p hP q _ hc a i
  obtain ⟨hpr,hi⟩ := hp p hP
  have : Fact p.Prime := ⟨hpr⟩
  have he : IsUnit (adjoinShift hc a (h i) + h j) ↔
      IsUnit (a + h j) ∧ i ≠ j := by
    rw [← isUnit_map_iff (ZMod.chineseRemainder hc), map_add, map_natCast,
      adjoinShift, RingEquiv.apply_symm_apply, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_natCast, Prod.snd_natCast]
    change IsUnit (a + h j) ∧ IsUnit (-(h i : ZMod p) + h j) ↔ _
    rw [isUnit_iff_ne_zero, Ne, neg_add_eq_zero, hi.eq_iff]
  rw [unitMain, unitMain, Nat.totient_mul hc, Nat.totient_prime hpr, Nat.cast_mul,
    Nat.cast_sub hpr.one_lt.le, Nat.cast_one, div_mul_eq_div_div, card_singleton, Nat.cast_one]
  by_cases hij : i = j
  · subst i
    simp [he]
  · by_cases hu : IsUnit (a + h j) <;> simp [he,hij,hu]

end MathlibExt.NumberTheory.PrimeClusters
