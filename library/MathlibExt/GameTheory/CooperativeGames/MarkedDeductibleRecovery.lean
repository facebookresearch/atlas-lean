/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-! # Recovering pool liabilities from the price charged to one new member -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarkedDeductibleRecovery

/-- **Expected additional assessment caused by one enrollee.** The marked member
brings $a$ units; the list contains outsiders' whole-unit liabilities. Each outsider
accepts independently with probability one half. The pool pays its total liability
above deductible $k$. The new member pays the difference with and without its own
liability on the same draw. Accepting an outsider uses the deductible first, possibly
exhausting it. With no outsiders the entrant pays just its own uncovered part.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (12.2), p. 208, uses a before-and-after
marginal contribution. The invitations here are independent, not random priority. -/
def charge (a : ℕ) : List ℕ → ℕ → ℝ
  | [], k => (a - k : ℕ)
  | x::xs, k => (charge a xs k + charge a xs (k - x)) / 2

/-- **One positive enrollee's price curve identifies the anonymous liabilities.**
Assume positive integral outsider liabilities and fair independent invitations.
The report at deductible one identifies how many outsiders there are. At a fixed
count, the report first falls below the all-nonempty-panels-saturate upper bound
one deductible beyond the smallest liability. Its contribution can then be removed
uniquely to continue recovery, even if amounts repeat or different panels have
the same total. For sorted lists equality of all prices is equivalent to equality
of the lists. Two outsider pairs of the same count and aggregate can therefore
induce opposite entry decisions at one fixed participation benefit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (12.2), p. 208, gives the marginal
comparison. The deductible observations and liability recovery are derived here. -/
theorem identify (a : ℕ) (mark : 0 < a) :
    let E := fun (L : List ℕ) (k : ℕ) => (a : ℝ) - (1 / 2 : ℝ) ^ L.length * (min a k : ℕ)
    (∀ L k, charge a L k≤E L k ∧ (charge a L k=E L k ↔ ∀ x ∈ L, k≤x)) ∧
      (∀ L : List ℕ, (∀ x ∈ L, 0<x) → charge a L 1=(a : ℝ) - (1 / 2 : ℝ) ^ L.length) ∧
      (∀ L M : List ℕ, L.Pairwise (· ≤ ·) → M.Pairwise (· ≤ ·) →
        (∀ x ∈ L, 0<x) → (∀ x ∈ M, 0<x) → ((∀ k, charge a L k=charge a M k) ↔ L=M)) ∧
      (charge 2 [1, 3] 0=charge 2 [2, 2] 0 ∧ charge 2 [1, 3] 1=charge 2 [2, 2] 1 ∧
        charge 2 [1, 3] 2<11 / 8 ∧ 11 / 8<charge 2 [2, 2] 2) := by
  intro E
  have zero (L : List ℕ) : charge a L 0=a := by
    induction L with
    | nil => simp [charge]
    | cons x xs ih => simp [charge, ih]
  have cap (L : List ℕ) (k : ℕ) : E L k≤a := by
    dsimp [E]; exact sub_le_self _ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have strict (L : List ℕ) (k : ℕ) (kp : 0<k) : E L k<a := by
    have pos : 0<min a k := lt_min mark kp
    dsimp [E]; exact sub_lt_self _ (mul_pos (by positivity) (by exact_mod_cast pos))
  have facts (L : List ℕ) : ∀ k, charge a L k≤E L k ∧ (charge a L k=E L k ↔ ∀ x ∈ L, k≤x) := by
    induction L with
    | nil =>
      intro k; have eq : (a - k : ℕ) + min a k=a := by omega
      have cast : ((a - k : ℕ) : ℝ) + (min a k : ℕ)=a := by exact_mod_cast eq
      have e : charge a [] k=E [] k := by
        simpa only [charge, E, List.length_nil, pow_zero, one_mul] using eq_sub_iff_add_eq.mpr cast
      rw [e]; simp
    | cons x xs ih =>
      intro k; have half : 2 * E (x::xs) k=E xs k + a := by dsimp [E]; rw [pow_succ]; ring
      have l := (ih k).1; have r := (ih (k - x)).1.trans (cap xs (k - x)); rw [charge]
      refine ⟨by linarith only [half, l, r], ?_, ?_⟩
      · intro eq; have eqL : charge a xs k=E xs k := by linarith only [eq, half, l, r]
        have eqR : charge a xs (k - x)=a := by linarith only [eq, half, l, r]
        have kx : k≤x := by
          by_contra! small; have u := (ih (k - x)).1.trans_lt (strict xs _ (by omega))
          exact u.ne eqR
        intro v hv; rcases List.mem_cons.mp hv with e|e
        · simpa [e] using kx
        · exact (ih k).2.mp eqL v e
      · intro all; have kx := all x (by simp)
        have tail := (ih k).2.mpr (fun v hv => all v (List.mem_cons_of_mem _ hv))
        rw [Nat.sub_eq_zero_of_le kx, zero, tail]; linarith only [half]
  have first (L : List ℕ) (pos : ∀ x ∈ L, 0<x) : charge a L 1=(a : ℝ) - (1 / 2 : ℝ) ^ L.length := by
    rw [(facts L 1).2.mpr (by intro x hx; have := pos x hx; omega)]
    dsimp [E]; rw [min_eq_right (by omega : 1≤a)]; simp
  have sizes {L M : List ℕ} (l : ∀ x ∈ L, 0<x) (r : ∀ x ∈ M, 0<x)
      (eq : ∀ k, charge a L k=charge a M k) : L.length=M.length := by
    have anti : StrictAnti (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
      apply strictAnti_nat_of_succ_lt; intro n; rw [pow_succ]
      linarith only [show 0<(1 / 2 : ℝ) ^ n by positivity]
    have one := eq 1; rw [first L l, first M r] at one; exact anti.injective (by linarith)
  refine ⟨facts, first, ?_, by norm_num [charge]⟩
  intro L M l r pl pr; constructor
  · intro same; induction L generalizing M with
    | nil => have sz := sizes pl pr same; simpa using sz.symm
    | cons x xs ih =>
      cases M with
      | nil => have sz := sizes pl pr same; simp at sz
      | cons y ys =>
        have sz := sizes pl pr same
        have bound k : E (x::xs) k=E (y::ys) k := by dsimp only [E]; rw [sz]
        have sameMin k : (∀ t ∈ x::xs, k≤t) ↔ (∀ t ∈ y::ys, k≤t) := by
          rw [← (facts _ k).2,← (facts _ k).2, same, bound]
        have lmin : ∀ t ∈ x::xs, x≤t := by simpa using (List.pairwise_cons.mp l).1
        have rmin : ∀ t ∈ y::ys, y≤t := by simpa using (List.pairwise_cons.mp r).1
        have xy := le_antisymm ((sameMin x).1 lmin y (by simp)) ((sameMin y).2 rmin x (by simp))
        subst y; have xp := pl x (by simp)
        have stripped (k : ℕ) : charge a xs k=charge a ys k := by
          induction k using Nat.strong_induction_on with
          | ind k prev =>
            by_cases e : k=0
            · rw [e, zero, zero]
            · have back := prev (k - x) (by omega)
              have h := same k; simp only [charge] at h; linarith only [h, back]
        exact congrArg (List.cons x) (ih ys (List.pairwise_cons.mp l).2 (List.pairwise_cons.mp r).2
          (fun t ht => pl t (by simp [ht])) (fun t ht => pr t (by simp [ht])) stripped)
  · rintro rfl k; rfl

end MathlibExt.GameTheory.MarkedDeductibleRecovery
