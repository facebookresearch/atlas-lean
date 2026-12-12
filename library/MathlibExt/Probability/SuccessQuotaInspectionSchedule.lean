/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A universal order for success-quota inspections

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided decisions and independent repetitions, pp. 19–23. Vadhan analyzes
one-sided decisions and repeated trials. The heterogeneous cost schedule and its all-quota
optimality are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SuccessQuotaInspectionSchedule
variable {I : Type*}

/-- **Expected cost to a success quota or exhaustion.** Each occurrence is an
independent Bernoulli trial with success probability $p_i$, including repeated entries. Pay for
each inspected trial, stopping once the requested number have succeeded. A failure leaves the quota
unchanged. Once the inventory is empty there are no more costs, even for unmet quotas.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided decisions and independent repetitions, pp. 19–23. Vadhan analyzes
repeated trials for one-sided decisions. The finite inspection inventory and its prices are
specified here. -/
noncomputable def bill (p c : I → ℝ) : List I → ℕ → ℝ
  | [],_ => 0
  | _::_,0 => 0
  | i::is,k+1 => c i+p i*bill p c is k+(1-p i)*bill p c is (k+1)

/-- **One optimal order for every success quota.** Give each trial a positive
success probability at most one, with outcomes independent even for repeated entries.
Any inventory sorted by increasing price divided by success probability minimizes
expected inspection cost over every permutation and every quota. There is no stop for
mathematical impossibility before exhaustion. Any tie breaking within the sorted order gives
the same minimum;
the elementary swap is an equality whenever at least two successes are still needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided decisions and independent repetitions, pp. 19–23. Vadhan discusses
independent repetitions of decision trials. The heterogeneous inspection costs and simultaneous
optimality are proved here. -/
theorem optimal (p c : I → ℝ) (pos : ∀ i, 0 < p i) (unit : ∀ i, p i ≤ 1) :
    let key := fun i ↦ c i/p i
    (∀ i j tail k,bill p c (i::j::tail) (k+2)=bill p c (j::i::tail) (k+2)) ∧
      ∀ L : List I,L.Pairwise (fun i j ↦ key i≤key j) → ∀ T : List I,L.Perm T →
        ∀ k,bill p c L k≤bill p c T k := by
  intro key
  have zero (l : List I) : bill p c l 0=0 := by cases l <;> rfl
  have swap2 i j tail k : bill p c (i::j::tail) (k+2)=bill p c (j::i::tail) (k+2) := by
    simp only [bill]; ring
  have swap i j (order : key i≤key j) l k : bill p c (i::j::l) k≤bill p c (j::i::l) k := by
    cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => have cmp := (div_le_div_iff₀ (pos i) (pos j)).mp order
                simp only [bill,zero]; nlinarith only [cmp]
      | succ k => exact (swap2 i j l k).le
  have mono i {l t : List I} (h : ∀ k,bill p c l k≤bill p c t k) k :
      bill p c (i::l) k≤bill p c (i::t) k := by
    cases k with
    | zero => rfl
    | succ k => simp only [bill]; linarith [mul_le_mul_of_nonneg_left (h k) (pos i).le,
          mul_le_mul_of_nonneg_left (h (k+1)) (sub_nonneg.mpr (unit i))]
  have front a (l r : List I) (small : ∀ j ∈ l,key a≤key j) k :
      bill p c (a::(l++r)) k≤bill p c (l++a::r) k := by
    induction l generalizing k with
    | nil => rfl
    | cons j l ih =>
      change bill p c (a::j::(l++r)) k≤bill p c (j::(l++a::r)) k
      exact (swap a j (small _ (by simp)) _ k).trans
        (mono j (ih (fun z hz ↦ small z (by simp [hz]))) k)
  refine ⟨swap2,?_⟩; intro L sorted; induction L with
  | nil => intro T h; obtain rfl := h.nil_eq; intro k; rfl
  | cons a l ih =>
    intro T perm; obtain ⟨ltail,r,eq⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    subst T; have rest : l.Perm (ltail++r) := (perm.trans List.perm_middle).cons_inv
    have ordered := List.pairwise_cons.mp sorted
    have usable j (hj : j ∈ ltail) : key a≤key j := ordered.1 j (rest.mem_iff.mpr (by simp [hj]))
    intro k; exact (mono a (ih ordered.2 _ rest) k).trans (front a ltail r usable k)

end MathlibExt.Probability.SuccessQuotaInspectionSchedule
