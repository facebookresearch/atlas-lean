/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
# Projective readouts of reduced polynomial pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §5.1, Proposition 5.5(1), p. 134.
Vadhan evaluates polynomial messages and bounds agreements by roots; Proposition 5.5(1) and its
proof give the corrupted-report criterion, that a received word cannot be close to two codewords
that are far apart. The projective columns and pole handling are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ProjectiveEvaluationReadoutDistance
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Cross agreement of projective column readouts.** Compare a polynomial pair
at a field point to a received pair of field elements. A zero determinant means the two
columns are proportional if both are nonzero. The first coordinate need not be finite
in an affine chart: in particular a zero denominator is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses coordinate evaluations
in Reed–Solomon codes. Projective pairs are the observation model here. -/
abbrev agrees (p q : F[X]) (r : F × F) (x : F) := p.eval x*r.2=q.eval x*r.1

/-- **Identification despite corrupted projective columns.** Over a field take two
coprime polynomial pairs, each with monic denominator, numerator degree at most $a$ and
denominator degree at most $b$. Distinct normalized pairs agree projectively at no more
than $a+b$ distinct field sites. If the same received table of nonzero projective columns
disagrees at at most $e$ sites with each message, more than $a+b+2e$ sites guarantee that
both messages are identical. No inverse of an evaluated denominator is used, so poles
are included. The received zero vector must be excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §5.1, Proposition 5.5(1), p. 134.
Vadhan derives evaluation-code distance from the root bound. The error certificate is the
argument of Proposition 5.5(1) and its proof. The reduced projective-pair distance is proved
here. -/
theorem separate (p q u v : F[X]) (S : Finset F) (a b : ℕ) (qc : q.Monic) (vc : v.Monic)
    (pq : IsCoprime q p) (vu : IsCoprime v u) (pa : p.natDegree ≤ a) (ua : u.natDegree ≤ a)
    (qb : q.natDegree ≤ b) (vb : v.natDegree ≤ b) :
    let G := S.filter (fun x ↦ agrees p q (u.eval x,v.eval x) x)
    ((p,q)≠(u,v) → G.card≤a+b) ∧ ∀ (r : F → F × F) (e : ℕ),
      (∀ x ∈ S,r x≠(0,0)) → (S.filter (fun x ↦ ¬agrees p q (r x) x)).card≤e →
      (S.filter (fun x ↦ ¬agrees u v (r x) x)).card≤e → a+b+2*e<S.card → (p,q)=(u,v) := by
  classical
  intro G
  have unique (eq : p*v=q*u) : (p,q)=(u,v) := by
    have qv : q ∣ v := pq.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right q u)
    have vq : v ∣ q := vu.dvd_of_dvd_mul_right (eq ▸ dvd_mul_left v p)
    have same := eq_of_monic_of_associated qc vc (associated_of_dvd_dvd qv vq)
    subst v; rw [mul_comm q u] at eq; exact Prod.ext (mul_right_cancel₀ qc.ne_zero eq) rfl
  have bound (ne : (p,q)≠(u,v)) : G.card≤a+b := by
    let H := p*v-q*u; have nz : H≠0 := fun z ↦ ne (unique (sub_eq_zero.mp z))
    have root : G.val ⊆ H.roots := by
      intro x hx; apply (mem_roots nz).mpr; change x ∈ G at hx; have z := (mem_filter.mp hx).2
      dsimp [Polynomial.IsRoot,H]; simp only [eval_sub,eval_mul]; exact sub_eq_zero.mpr z
    exact (card_le_degree_of_subset_roots root).trans ((natDegree_sub_le ..).trans (max_le
      ((natDegree_mul_le ..).trans (Nat.add_le_add pa vb))
      ((natDegree_mul_le ..).trans (by omega))))
  refine ⟨bound,?_⟩; intro r e good ep eu room; by_contra ne
  let P := S.filter (fun x ↦ ¬agrees p q (r x) x); let U := S.filter (fun x ↦ ¬agrees u v (r x) x)
  have cover : S ⊆ G ∪ (P ∪ U) := by
    intro x hx; by_cases l : agrees p q (r x) x <;> by_cases h : agrees u v (r x) x
    · apply mem_union_left; apply mem_filter.mpr; refine ⟨hx,?_⟩
      have non := good x hx; rcases rE : r x with ⟨c,d⟩; rw [rE] at l h non
      dsimp [agrees] at l h ⊢; by_cases z : c=0
      · subst c; have d0 : d≠0 := fun n ↦ non (Prod.ext rfl n)
        simp_all
      · apply mul_right_cancel₀ z; linear_combination (u.eval x)*l-(p.eval x)*h
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,l⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,l⟩))
  have count := (card_le_card cover).trans (card_union_le ..); have counts := card_union_le P U
  change P.card≤e at ep; change U.card≤e at eu; have small := bound ne; omega

end MathlibExt.InformationTheory.ProjectiveEvaluationReadoutDistance
