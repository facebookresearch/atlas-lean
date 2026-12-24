/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Identifying weights from a random bucket split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary hashing, pp. 66–67. Vadhan treats hash
functions and dictionary collisions. The fair secondary split of a weighted bucket and the inverse
theorem are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FairBucketSplitWeightInversion

/-- **Split-load weights of a list of key weights.** For the empty list, `atom [] s` is $1$ at
$s=0$ and $0$ elsewhere. For a list $a::L$, `atom (a::L) s` is the average of `atom L s` and,
when $a\le s$, `atom L (s-a)` (otherwise $0$). Key weights need not be distinct.

Read as the law of the total weight kept when each key is kept or dropped independently with
equal probabilities; the module proves the recursion-defined statements below, not that `atom`
is a probability distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary hashing, pp. 66–67. Vadhan studies hashing
for dictionaries. The independent fair secondary addresses and integer load observations are
specified here. -/
noncomputable def atom : List ℕ → ℕ → ℝ
  | [],s => if s=0 then 1 else 0
  | a::L,s => (atom L s+(if a≤s then atom L (s-a) else 0))/2

private theorem nonneg (L : List ℕ) (s : ℕ) : 0≤atom L s := by
  induction L generalizing s with
  | nil => simp [atom]; split_ifs <;> norm_num
  | cons a L ih => dsimp [atom]; split_ifs <;> linarith [ih s,ih (s-a)]

private theorem atZero (L : List ℕ) : 0<atom L 0 := by
  induction L with
  | nil => simp [atom]
  | cons a L ih => dsimp [atom]; split_ifs <;> linarith [nonneg L (0-a)]

private theorem gap (L : List ℕ) (k : ℕ) (pos : 0 < k) (small : ∀ a ∈ L, k < a) : atom L k = 0 := by
  induction L with
  | nil => simp [atom,pos.ne']
  | cons a L ih => have h := small a (by simp)
                   simp [atom,not_le.mpr h,ih (fun x hx ↦ small x (by simp [hx]))]

private theorem headPositive (a : ℕ) (L : List ℕ) : 0<atom (a::L) a := by
  simp [atom]; linarith [nonneg L a,atZero L]

/-- **Unique positive weight inventory from the values of `atom`.** On a finite
list of nonnegative integer key weights, prepending a zero leaves the values of `atom` unchanged.
Prepending the same positive weight to two lists is cancellable at the level of all values of
`atom`. Consequently two nondecreasing lists of positive weights have the same values of `atom`
at every total if and only if the lists coincide, multiplicities included.
The statement uses all exact values, not finitely many noisy observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary hashing, pp. 66–67. Vadhan discusses hash
address families. The inverse identification of positive integer key weights from a random
secondary split is proved here. -/
theorem recover : (∀ L s,atom (0::L) s=atom L s) ∧
    (∀ a : ℕ,0<a → ∀ L R,(∀ s,atom (a::L) s=atom (a::R) s) → ∀ s,atom L s=atom R s) ∧
    ∀ L R : List ℕ,L.Pairwise (· ≤ ·) → R.Pairwise (· ≤ ·) →
      (∀ a ∈ L,0<a) → (∀ a ∈ R,0<a) → ((∀ s,atom L s=atom R s) ↔ L=R) := by
  have cancel a (pos : 0<a) L R (eq : ∀ s,atom (a::L) s=atom (a::R) s) s : atom L s=atom R s := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      have h := eq s; simp only [atom] at h; by_cases le : a≤s
      · rw [ite_eq_left le,ite_eq_left le,ih (s-a) (by omega)] at h; linarith
      · rw [ite_eq_right le,ite_eq_right le] at h; linarith
  refine ⟨fun L s ↦ by simp [atom],cancel,?_⟩
  intro L R sortedL sortedR posL posR; refine ⟨?_,fun e ↦ e ▸ fun _ ↦ rfl⟩; intro eq
  induction L generalizing R with
  | nil => cases R with
           | nil => rfl
           | cons b R => have h := eq b; have p := headPositive b R
                         have bpos := posR b (by simp)
                         have z : atom [] b=0 := ite_eq_right bpos.ne'; rw [z] at h; linarith
  | cons a L ih =>
    cases R with
    | nil => have h := eq a; have p := headPositive a L
             have apos := posL a (by simp)
             have z : atom [] a=0 := ite_eq_right apos.ne'; rw [z] at h; linarith
    | cons b R =>
      have ap := posL a (by simp); have bp := posR b (by simp)
      have la := List.pairwise_cons.mp sortedL; have rb := List.pairwise_cons.mp sortedR
      have same : a=b := by
        rcases lt_trichotomy a b with lt|same|lt
        · have below : ∀ v ∈ b::R,a<v := by
            intro v hv; rcases List.mem_cons.mp hv with rfl|h
            · exact lt
            · exact lt.trans_le (rb.1 _ h)
          have z := gap (b::R) a ap below
          have pos := headPositive a L; rw [eq,z] at pos; linarith
        · exact same
        · have below : ∀ v ∈ a::L,b<v := by
            intro v hv; rcases List.mem_cons.mp hv with rfl|h
            · exact lt
            · exact lt.trans_le (la.1 _ h)
          have z := gap (a::L) b bp below
          have pos := headPositive b R; rw [← eq,z] at pos; linarith
      subst b; congr 1; exact ih R la.2 rb.2 (fun v hv ↦ posL _ (by simp [hv]))
        (fun v hv ↦ posR _ (by simp [hv])) (cancel a ap L R eq)

end MathlibExt.Combinatorics.FairBucketSplitWeightInversion
