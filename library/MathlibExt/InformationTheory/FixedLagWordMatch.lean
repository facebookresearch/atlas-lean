/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.PeriodicityLemma

open Finset
open scoped BigOperators

namespace InformationTheory

private def residue {d : ℕ} (hd : 0 < d) (k : ℕ) : Fin d :=
  ⟨k % d, Nat.mod_lt _ hd⟩

private lemma residueAdd {d : ℕ} (hd : 0 < d) (k : ℕ) :
    residue hd (d + k) = residue hd k := by
  apply Fin.ext
  change (d + k) % d = k % d
  rw [Nat.add_mod]
  simp

private def lagMatch {A : Type*} (d n : ℕ) (w : Fin (d + n) → A) : Prop :=
  ∀ j : Fin n,
    w ⟨d + j.val, by have := j.isLt; omega⟩ = w ⟨j.val, by have := j.isLt; omega⟩

private lemma lagMatch_iff_hasPeriod {A : Type*} {d n : ℕ} (w : Fin (d + n) → A) :
    lagMatch d n w ↔ (List.ofFn w).HasPeriod d := by
  rw [List.hasPeriod_iff_getElem?, List.length_ofFn]
  constructor
  · intro h i hi
    simp only [List.getElem?_ofFn, show i < d + n by omega, show i + d < d + n by omega,
      dite_true, Option.some.injEq]
    exact (Eq.trans (congrArg w (Fin.ext (by simp; omega))) (h ⟨i, by omega⟩)).symm
  · intro h j
    have := h j.val (by have := j.isLt; omega)
    simp only [List.getElem?_ofFn, show j.val < d + n by omega, show j.val + d < d + n by omega,
      dite_true, Option.some.injEq] at this
    exact (Eq.trans (congrArg w (Fin.ext (by simp; omega))) this.symm)

private lemma lagMatch_iff {A : Type*} {d n : ℕ} (hd : 0 < d)
    (w : Fin (d + n) → A) :
    lagMatch d n w ↔ ∀ i : Fin (d + n), w i = w ((residue hd i.val).castAdd n) := by
  rw [lagMatch_iff_hasPeriod, List.hasPeriod_iff_forall_getElem?_mod, List.length_ofFn]
  constructor
  · intro h i
    have := h i.val i.isLt
    simp only [List.getElem?_ofFn, i.isLt,
      show i.val % d < d + n by have := Nat.mod_lt i.val hd; omega, dite_true,
      Option.some.injEq] at this
    exact this
  · intro h i hi
    simp only [List.getElem?_ofFn, hi, show i % d < d + n by have := Nat.mod_lt i hd; omega,
      dite_true, Option.some.injEq]
    exact h ⟨i, hi⟩

-- Restriction to the seed is a bijection, not just an upper bound on word count.
private def seedEquiv (A : Type*) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (Fin d → A) ≃ {w : Fin (d + n) → A // lagMatch d n w} where
  toFun s := ⟨fun i => s (residue hd i.val), by
    intro j
    exact congrArg s (residueAdd hd j.val)⟩
  invFun w := fun r => w.val (r.castAdd n)
  left_inv s := by
    funext r
    change s (residue hd r.val) = s r
    exact congrArg s (Fin.ext (Nat.mod_eq_of_lt r.isLt))
  right_inv w := by
    apply Subtype.ext
    funext i
    exact (((lagMatch_iff hd w.val).mp w.property) i).symm

open Classical in
private lemma matchMass {A R : Type*} [Fintype A] [CommSemiring R]
    {d : ℕ} (hd : 0 < d) (n : ℕ) (p : A → R) :
    (∑ w ∈ univ.filter (lagMatch (A := A) d n), ∏ i, p (w i)) =
      ∏ r : Fin d, ∑ a : A,
        p a ^ (univ.filter (fun i : Fin (d + n) => residue hd i.val = r)).card := by
  classical
  let tag (i : Fin (d + n)) := residue hd i.val
  let size (r : Fin d) := (univ.filter (fun i : Fin (d + n) => tag i = r)).card
  let e := seedEquiv A hd n
  have groupWeight (s : Fin d → A) :
      (∏ i : Fin (d + n), p (s (tag i))) = ∏ r : Fin d, p (s r) ^ size r := by
    simpa only [size, Finset.prod_const, Function.comp_apply] using
      (Finset.prod_fiberwise' (univ : Finset (Fin (d + n))) tag
        (fun r => p (s r))).symm
  calc
    _ = ∑ w : {w : Fin (d + n) → A // lagMatch d n w}, ∏ i, p (w.val i) :=
      Finset.sum_subtype (p := lagMatch (A := A) d n) _ (fun w => by simp)
        (fun w : Fin (d + n) → A => ∏ i, p (w i))
    _ = ∑ s : Fin d → A, ∏ i : Fin (d + n), p (s (tag i)) :=
      (e.sum_comp (fun w => ∏ i, p (w.val i))).symm
    _ = ∑ s : Fin d → A, ∏ r : Fin d, p (s r) ^ size r :=
      Finset.sum_congr rfl fun s _ => groupWeight s
    _ = _ := (Fintype.prod_sum (fun r : Fin d => fun a : A => p a ^ size r)).symm

open Classical in
/-- **Fixed-lag back-references, including overlaps.**
Fix a finite alphabet $A$, let $d>0$ and $n\ge0$ (including $n=0$), and let $w$ be a word
over $A$ of length exactly $d+n$. Its two length-$n$ windows, starting at positions $0$ and $d$,
agree exactly when every
letter of $w$ equals the letter at its position reduced modulo $d$, that is, when $w$ is
obtained by repeating its first $d$ letters. For letter weights $p$ in any commutative
semiring, the sum, over the words of length $d+n$ whose windows agree, of the product of the
weights of their letters is the product over the residue classes modulo $d$ of
$\sum_a p(a)^m$, where $m$ is the number of positions $0\le i<d+n$ in that class. When the
weights are nonnegative reals summing to one, this sum is the probability that a word of
length $d+n$ with independent letters of law $p$ has agreeing windows.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.8, proof of Theorem 13.5, p. 263, notes that a recurrence pointer
decodes the block from the known past even when the two occurrences overlap. The residue
characterization and exact iid mass at a prescribed lag are proved here. The lag is not
required to be the first return time.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_lag_word_match {A R : Type*} [Fintype A] [CommSemiring R]
    (d n : ℕ) (hd : 0 < d) (p : A → R) :
    let r := fun i : Fin (d + n) => (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d)
    let good := fun w : Fin (d + n) → A => ∀ j : Fin n,
      w ⟨d + j.val, by have := j.isLt; omega⟩ = w ⟨j.val, by have := j.isLt; omega⟩
    (∀ w, good w ↔ ∀ i, w i = w ((r i).castAdd n)) ∧
    (∑ w ∈ univ.filter good, ∏ i, p (w i)) =
      ∏ j : Fin d, ∑ a : A, p a ^ (univ.filter (fun i => r i = j)).card := by
  classical
  intro r good
  refine ⟨fun w => lagMatch_iff hd w, ?_⟩
  convert matchMass hd n p using 1 <;> congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rfl

end InformationTheory
