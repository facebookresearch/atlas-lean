/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Shared-line batch identity testing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan tests polynomial identities by random
evaluation and states the root bound. The coupled-line batch experiment and separate error counts
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SharedLineIdentityAudits
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Undetected batches on one graph restriction.** Substitute the polynomial
$L(X)$ for the second variable in a bivariate polynomial, then test distinct first
coordinates from a finite grid. Count the size-$k$ subsets where all tested values vanish.
For affine $L$ this uses one shared line throughout the batch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan tests a polynomial at a random point. This
count uses several distinct sites on a single graph. -/
noncomputable def undetected (P : Polynomial F[X]) (L : F[X]) (S : Finset F) (k : ℕ) :=
  #((S.powersetCard k).filter (fun T ↦ ∀ x ∈ T,(P.eval L).eval x=0))

/-- **Two separate failure mechanisms for graph-restricted identity tests.** Fix a
nonzero bivariate polynomial over a field and distinct polynomial graphs drawn from a
finite family. Whole graphs on which the restriction is the zero polynomial number at
most the outer degree. Suppose all other restrictions have degree at most $d$. On a grid
of $N$ sites their undetected batches of $k$ distinct sites are bounded by $\binom d k$
per graph, while each zero restriction contributes all $\binom N k$ batches. For $k>d$
the resulting count is exact and only whole zero restrictions remain. The formula counts
graph/subset pairs; when $G$ is nonempty and $k\le N$, dividing by $|G|\binom N k$ gives the error
probability for a uniform pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan gives the polynomial identity test and its
root bound. The shared-graph batch count and separation of persistent from isolated roots are
proved here. -/
theorem batches (P : Polynomial F[X]) (notZero : P ≠ 0) (G : Finset F[X]) (S : Finset F) (k d : ℕ)
    (bound : ∀ L ∈ G, P.eval L ≠ 0 → (P.eval L).natDegree ≤ d) :
    let bad := G.filter fun L ↦ P.eval L=0; let good := G \ bad
    let Z := fun L ↦ S.filter fun x ↦ (P.eval L).eval x=0
    bad.card≤P.natDegree ∧ (∀ L,undetected P L S k=(Z L).card.choose k) ∧
      (∑ L ∈ G,undetected P L S k)=bad.card*S.card.choose k+∑ L ∈ good,(Z L).card.choose k ∧
      (∑ L ∈ G,undetected P L S k) ≤ bad.card*S.card.choose k+good.card*d.choose k ∧
      (d<k → (∑ L ∈ G,undetected P L S k)=bad.card*S.card.choose k) := by
  classical
  intro bad good Z
  have cap : bad.card≤P.natDegree := Polynomial.card_le_degree_of_subset_roots
    (fun L h ↦ (Polynomial.mem_roots notZero).mpr (mem_filter.mp h).2)
  have cell L : undetected P L S k=(Z L).card.choose k := by
    dsimp [undetected]
    suffices h : ((S.powersetCard k).filter (fun T ↦ ∀ x ∈ T,(P.eval L).eval x=0))=
        (Z L).powersetCard k by rw [h,card_powersetCard]
    ext T; simp only [mem_filter,mem_powersetCard,Z]; constructor
    · rintro ⟨⟨sub,size⟩,all⟩; exact ⟨fun x hx ↦ mem_filter.mpr ⟨sub hx,all x hx⟩,size⟩
    · rintro ⟨sub,size⟩
      exact ⟨⟨fun x hx ↦ (mem_filter.mp (sub hx)).1,size⟩,
        fun x hx ↦ (mem_filter.mp (sub hx)).2⟩
  have big L (h : L ∈ bad) : Z L=S := by have zero := (mem_filter.mp h).2; simp [Z,zero]
  have small L (h : L ∈ good) : (Z L).card≤d := by
    obtain ⟨inG,notBad⟩ := mem_sdiff.mp h
    have nz : P.eval L≠0 := fun e ↦ notBad (mem_filter.mpr ⟨inG,e⟩)
    exact (Polynomial.card_le_degree_of_subset_roots (fun x hx ↦
      (Polynomial.mem_roots nz).mpr (mem_filter.mp hx).2)).trans (bound L inG nz)
  have eq : (∑ L ∈ G,undetected P L S k)=
      bad.card*S.card.choose k+∑ L ∈ good,(Z L).card.choose k := by
    have part := sum_sdiff (s₁ := bad) (s₂ := G)
      (f := fun L ↦ (Z L).card.choose k) (filter_subset ..)
    simp_rw [cell]; rw [← part,add_comm,
      sum_congr rfl (fun L h ↦ congrArg (fun s : Finset F ↦ s.card.choose k) (big L h))]
    simp [good]
  refine ⟨cap,cell,eq,?_,?_⟩
  · rw [eq]; apply Nat.add_le_add_left
    have h := sum_le_sum (fun L h ↦ Nat.choose_le_choose k (small L h))
    simpa using h
  · intro enough
    rw [eq,sum_eq_zero (fun L h ↦ Nat.choose_eq_zero_of_lt ((small L h).trans_lt enough)),add_zero]

end MathlibExt.Combinatorics.SharedLineIdentityAudits
