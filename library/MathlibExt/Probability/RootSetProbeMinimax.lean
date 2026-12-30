/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimax identity probes without replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Vadhan bounds error for a uniform point.
The finite subset minimax game and its equality case are derived here; for univariate polynomials
the allowed root sets are attained by products of linear factors.

Interpretation: a tester using $r$ distinct points of a finite field grid is represented by a
ticket count for each $r$-subset of the grid, and it misses when every probed value is a root.
For a one-sided adaptive tester with fixed random tape, take the probe set met on the all-zero
answer path; the count charges that transcript. On the grid, a univariate polynomial of degree
at most $d$ can have any $d$-subset as its root set there (multiply the linear factors), so
`game` says that some admissible root set catches at least the uniform tester's miss fraction,
and that a design attains that worst fraction only when its miss weight is constant over all
$d$-subsets. The integer form needs no normalisation and covers zero total weight.
-/

@[expose] public section
namespace MathlibExt.Probability.RootSetProbeMinimax
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Miss weight on a root set.** For a finite set $G$, a natural number $r$, natural-number
weights $w$ on finite sets and a finite set $Z$, `miss G r w Z` is the sum of the weights
$w(T)$ of the $r$-element subsets $T$ of $G$ that are contained in $Z$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Lemma 2.4 uses a uniform evaluation
point. This subset test gives the exact without-replacement combinatorics. -/
def miss (G : Finset A) (r : ℕ) (w : Finset A → ℕ) (Z : Finset A) :=
  ∑ T ∈ G.powersetCard r, if T ⊆ Z then w T else 0

/-- **Minimax identity probing by uniform subsets.** Let $G$ be a finite set with $N$
elements and let $r \le d \le N$. With all weights equal to $1$, the miss weight of every
$d$-element subset of $G$ is $\binom d r$. For any natural-number weights $w$ on finite sets,
let $W$ be the sum of $w$ over the $r$-element subsets of $G$. Then some $d$-element subset
$Z$ of $G$ satisfies $\binom N r \cdot \mathrm{miss}(Z) \ge W \binom d r$, and for this $Z$
equality holds if and only if every $d$-element subset of $G$ has the same miss weight as $Z$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and its univariate specialization, p. 14. Vadhan bounds error via degree for
independent sampling. The exact finite-grid minimax comparison and balance condition for
correlated distinct probes are derived here. -/
theorem game (G : Finset A) (r d : ℕ) (rd : r ≤ d) (dg : d ≤ G.card) (w : Finset A → ℕ) :
    let R := G.powersetCard d; let Q := G.powersetCard r
    (∀ Z ∈ R,miss G r (fun _ ↦ 1) Z=d.choose r) ∧
      ∃ Z ∈ R, (∑ T ∈ Q,w T)*d.choose r ≤ Q.card*miss G r w Z ∧
        ((∑ T ∈ Q,w T)*d.choose r = Q.card*miss G r w Z ↔ ∀ Y ∈ R,miss G r w Y=miss G r w Z) := by
  classical
  intro R Q
  have uniform (Z : Finset A) (hz : Z ∈ R) : miss G r (fun _ ↦ 1) Z=d.choose r := by
    have s := mem_powersetCard.mp hz; unfold miss; rw [← card_filter]
    have eq : (G.powersetCard r).filter (· ⊆ Z) = Z.powersetCard r := by
      ext T; simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨h.1.trans s.1,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,s.2]
  have sum (v : Finset A → ℕ) : (∑ Z ∈ R,miss G r v Z) = (G.card-r).choose (d-r)*(∑ T ∈ Q,v T) := by
    unfold miss; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro T ht
    obtain ⟨tg,tc⟩ := mem_powersetCard.mp ht; rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [Finset.card_filter_powersetCard_subset T G d tg (tc ▸ rd), tc]; simp
  have double := sum (fun _ ↦ 1); rw [sum_eq_card_nsmul uniform] at double
  simp only [sum_const,nsmul_eq_mul,mul_one] at double
  have rp : 0 < R.card := by dsimp [R]; rw [card_powersetCard]; exact Nat.choose_pos dg
  obtain ⟨Z,hz,mx⟩ := R.exists_max_image (miss G r w) (card_pos.mp rp)
  have le := sum_le_sum (s := R) fun Y hy ↦ mx Y hy
  rw [sum,sum_const,nsmul_eq_mul] at le
  have cond : (∑ Y ∈ R,miss G r w Y)=R.card*miss G r w Z ↔ ∀ Y ∈ R,miss G r w Y=miss G r w Z := by
    simpa using sum_eq_sum_iff_of_le (s := R) (fun Y h ↦ mx Y h)
  have qp : 0 < Q.card := by dsimp [Q]; rw [card_powersetCard]; exact Nat.choose_pos (rd.trans dg)
  have cross : (∑ Y ∈ R,miss G r w Y)*Q.card = R.card*((∑ T ∈ Q,w T)*d.choose r) := by
    rw [sum]; nlinarith only [congrArg (fun x : ℕ ↦ x*(∑ T ∈ Q,w T)) double]
  refine ⟨uniform,Z,hz,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ rp
    rw [← cross,sum]; have q := Nat.mul_le_mul_right Q.card le
    simpa [mul_assoc,mul_left_comm,mul_comm] using q
  · rw [← cond]; constructor <;> intro e
    · rw [e] at cross; exact Nat.eq_of_mul_eq_mul_right qp (by nlinarith only [cross])
    · rw [e] at cross; exact Nat.eq_of_mul_eq_mul_left rp (by nlinarith only [cross])

end MathlibExt.Probability.RootSetProbeMinimax
