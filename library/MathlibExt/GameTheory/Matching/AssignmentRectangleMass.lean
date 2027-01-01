/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Mass forced into a rectangular block of an assignment -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssignmentRectangleMass

open Finset

private theorem four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ∈ Set.Icc (max 0 ((a + b) + (a + c) - (a + b + c + d))) (min (a + b) (a + c)) :=
  ⟨max_le ha (by linarith), le_min (by linarith) (by linarith)⟩

/-- **Mass of a rectangle in a doubly stochastic assignment.** Given a nonnegative real
matrix on a finite square index set with every row and column sum one, select row set $S$
and column set $T$. The total on $S×T$ lies between $\max(0,|S|+|T|-n)$ and
$\min(|S|,|T|)$, where $n$ is the matrix dimension. In particular an oversized rectangle
must carry a quantitative amount of mass even if the assignment is fractional.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 3.3, p. 71, asks for an oversized empty
rectangle when no perfect matching exists. The fractional mass bounds are proved here. -/
theorem bounds {I : Type*} [Fintype I] (A : I → I → ℝ)
    (nonneg : ∀ i j, 0 ≤ A i j) (rs : ∀ i, (∑ j, A i j) = 1) (cs : ∀ j, (∑ i, A i j) = 1)
    (S T : Finset I) :
    (∑ i ∈ S,∑ j ∈ T, A i j) ∈ Set.Icc (max 0 ((S.card : ℝ) + T.card - Fintype.card I))
      (min (S.card : ℝ) (T.card : ℝ)) := by
  classical
  let z := fun (s t : Finset I) => ∑ i ∈ s,∑ j ∈ t, A i j
  have nn (s t : Finset I) : 0 ≤ z s t := sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg i j
  have row (s : Finset I) : z s T + z s (univ \ T)=s.card := by
    dsimp [z]; rw [← sum_add_distrib]
    have one (i : I) : (∑ j ∈ T, A i j) + (∑ j ∈ univ \ T, A i j) = 1 := by
      rw [add_comm, sum_sdiff (subset_univ T), rs]
    simp only [one, sum_const, nsmul_eq_mul, mul_one]
  have col : z S T + z (univ \ S) T=T.card := by
    dsimp [z]; rw [sum_comm (s := S), sum_comm (s := univ \ S),← sum_add_distrib]
    have one (j : I) : (∑ i ∈ S, A i j) + (∑ i ∈ univ \ S, A i j) = 1 := by
      rw [add_comm, sum_sdiff (subset_univ S), cs]
    simp only [one, sum_const, nsmul_eq_mul, mul_one]
  have allmass : z S T + z S (univ \ T) + z (univ \ S) T + z (univ \ S) (univ \ T) =
      Fintype.card I := by
    rw [add_assoc (z S T + _), row, row]
    have c := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at c; exact_mod_cast (by omega : S.card + (univ \ S).card=Fintype.card I)
  have h := four (nn S T) (nn S (univ \ T)) (nn (univ \ S) T) (nn (univ \ S) (univ \ T))
  rw [allmass, row, col] at h; exact h

/-- **Constructing every admissible rectangle mass.** Let total transport mass be $N$, of
which $r$ belongs to the selected row group and $c$ to the selected column group, with both
in $[0,N]$. The two row groups and the two column groups may have any finite sizes, not
necessarily equal. In each of them specify arbitrary nonnegative internal weights summing to
one. Every $z$ from $\max(0,r+c-N)$ through $\min(r,c)$ is realized by a
nonnegative table with row and column masses distributed according to these weights and with
selected-block mass $z$. Thus the interval is sharp even with the individual marginals fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 3.3, p. 71, concerns a binary matching
obstruction. The normalized four-block construction realizing the full interval is proved here. -/
theorem realize {I J : Bool → Type*} [∀ a, Fintype (I a)] [∀ b, Fintype (J b)] (N r c z : ℝ)
    (hz : z ∈ Set.Icc (max 0 (r + c - N)) (min r c))
    (p : (a : Bool) → I a → ℝ) (q : (b : Bool) → J b → ℝ) (hp : ∀ a i, 0 ≤ p a i)
    (hq : ∀ b j, 0 ≤ q b j) (P : ∀ a, (∑ i, p a i) = 1) (Q : ∀ b, (∑ j, q b j) = 1) :
    ∃ A : (a : Bool) → I a → (b : Bool) → J b → ℝ, (∀ a i b j, 0 ≤ A a i b j) ∧
      (∀ a i, (∑ j, A a i true j) + (∑ j, A a i false j)=(if a then r else N - r) * p a i) ∧
      (∀ b j, (∑ i, A true i b j) + (∑ i, A false i b j)=(if b then c else N - c) * q b j) ∧
      (∑ i,∑ j, A true i true j)=z := by
  let W : Bool → Bool → ℝ := fun a b => if a then (if b then z else r - z)
    else (if b then c - z else N - r - c + z)
  let A := fun a i b j => (W a b * p a i) * q b j
  obtain ⟨lo, hi⟩ := hz; obtain ⟨nn, floor⟩ := max_le_iff.mp lo; obtain ⟨lr, lc⟩ := le_min_iff.mp hi
  have rn (a i b) : (∑ j, A a i b j)=W a b * p a i := by dsimp [A]; rw [← mul_sum, Q, mul_one]
  have cn (a b j) : (∑ i, A a i b j)=W a b * q b j := by
    dsimp [A]; rw [← sum_mul,← mul_sum, P, mul_one]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a i b j; apply mul_nonneg _ (hq b j); apply mul_nonneg _ (hp a i)
    cases a <;> cases b <;> dsimp [W] <;> linarith
  · intro a i; rw [rn, rn]; cases a <;> dsimp [W] <;> ring
  · intro b j; rw [cn, cn]; cases b <;> dsimp [W] <;> ring
  · simp_rw [rn]; rw [← mul_sum, P, mul_one]; rfl

end MathlibExt.GameTheory.AssignmentRectangleMass
