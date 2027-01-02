/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Row overlaps and equality in squared norm

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. Vadhan defines
spectral contraction toward uniform for a regular graph. The rectangular weighted identity and the
equality partition on destination observables are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RowOverlapEnergyEquality
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Common-row relation.** Two destinations overlap if some positively weighted source
sends positive probability to both. Row weights equal to zero impose no equality constraints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. The source defines
the spectral contraction of a regular walk. This support relation allows rectangular stochastic
tables. -/
def Overlap (p : I → ℝ) (P : I → J → ℝ) (j k : J) :=
  ∃ i, 0 < p i ∧ 0 < P i j ∧ 0 < P i k

/-- **Loss in squared observable norm.** Use the induced destination marginal for the
initial energy and the source marginal for the energy of the row averages. No choice of
a stationary law is necessary for this definition on a rectangular table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. The book measures
contraction in the regular graph setting. The marginal-weighted observable loss is local. -/
noncomputable def loss (p : I → ℝ) (P : I → J → ℝ) (f : J → ℝ) :=
  (∑ j, (∑ i, p i*P i j)*(f j)^2) - ∑ i, p i*(∑ j, P i j*f j)^2

/-- **Energy lost is the starting-mass-weighted within-row variance.**
For a finite row-stochastic table, loss is the sum of squared differences of scores of
two possible destinations, weighted by half the product of their row probabilities and the
starting mass. This identity uses only unit row sums; nonnegative entries are needed for the
variance interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. Definition 2.50
concerns a contraction factor. The exact quadratic loss for each observable is derived here. -/
theorem identity (p : I → ℝ) (P : I → J → ℝ) (hs : ∀ i, ∑ j, P i j = 1) (f : J → ℝ) :
    2 * loss p P f = ∑ i, ∑ j, ∑ k, p i * P i j * P i k * (f j-f k)^2 := by
  unfold loss; simp_rw [sum_mul]; rw [sum_comm,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  have e j k : p i*P i j*P i k*(f j-f k)^2 =
      (p i*P i j*(f j)^2)*P i k + (p i*P i j)*(P i k*(f k)^2) -
        (2*p i*(P i j*f j))*(P i k*f k) := by ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,hs,mul_one]
  simp_rw [← sum_mul,← mul_sum,hs,mul_one]
  have fac : (∑ j, p i*P i j*(f j)^2) = p i*∑ j, P i j*(f j)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  rw [fac]; ring

/-- **Lossless observables are constant on overlap components.** For finite stochastic rows
with nonnegative source masses, squared norm is preserved precisely when scores agree along
every chain of row overlaps. This includes destinations of zero induced mass: they impose no
constraint on other destinations. Normalization of the source mass is not required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. The regular-graph
spectral inequality is the context; the support-level characterization of all equality directions
is derived here. -/
theorem equality (p : I → ℝ) (P : I → J → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (f : J → ℝ) :
    loss p P f = 0 ↔ ∀ j k, Relation.EqvGen (Overlap p P) j k → f j = f k := by
  let g := fun i j k ↦ p i * P i j * P i k * (f j-f k)^2
  have nn i j k : 0 ≤ g i j k :=
    mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hP i j)) (hP i k)) (sq_nonneg _)
  have e := identity p P hs f
  change 2 * loss p P f = ∑ i, ∑ j, ∑ k, g i j k at e
  constructor
  · intro zero j k close; rw [zero,mul_zero] at e
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦
      sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ nn i j k)).mp e.symm
    induction close with
    | rel j k link =>
      obtain ⟨i,pi,pj,pk⟩ := link
      have r := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg fun k _ ↦ nn i j k)).mp
        (row i (mem_univ i))
      have v := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ nn i j k)).mp
        (r j (mem_univ j)) k (mem_univ k)
      have nz := (mul_pos (mul_pos pi pj) pk).ne'; dsimp [g] at v; rcases mul_eq_zero.mp v with h|h
      · contradiction
      · exact sub_eq_zero.mp ((sq_eq_zero_iff).mp h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h
    have z i j k : g i j k = 0 := by
      dsimp [g]; by_cases pi : p i=0; · simp [pi]
      by_cases pj : P i j=0; · simp [pj]
      by_cases pk : P i k=0; · simp [pk]
      have eq := h j k (.rel _ _ ⟨i,(hp i).lt_of_ne (Ne.symm pi),(hP i j).lt_of_ne (Ne.symm pj),
        (hP i k).lt_of_ne (Ne.symm pk)⟩)
      simp [eq]
    simp only [z,sum_const_zero] at e; linarith

/-- **Strict contraction versus disconnected support.** With finite nonnegative normalized
rows and nonnegative starting weights, every nonconstant real score loses squared norm exactly
when every two destinations are joined by a chain of overlaps (vacuously if there are none).
A component indicator witnesses failure of strictness when the support splits. The claim
is pointwise strictness, not a numerical
estimate on a spectral gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. The source studies
the size of a regular graph's gap. This support test proves strictness without assigning a rate.
-/
theorem strict (p : I → ℝ) (P : I → J → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) :
    (∀ f : J → ℝ, (∃ j k, f j ≠ f k) → 0 < loss p P f) ↔
      ∀ j k, Relation.EqvGen (Overlap p P) j k := by
  classical
  constructor
  · intro h j k; by_contra bad
    let f := fun z ↦ if Relation.EqvGen (Overlap p P) j z then (1:ℝ) else 0
    have z := (equality p P hp hP hs f).mpr (fun a b link ↦ by
      have e : Relation.EqvGen (Overlap p P) j a ↔ Relation.EqvGen (Overlap p P) j b :=
        ⟨fun x ↦ .trans _ _ _ x link,fun x ↦ .trans _ _ _ x (.symm _ _ link)⟩
      simp only [f,e])
    have lt := h f ⟨j,k,by simp [f,bad,Relation.EqvGen.refl]⟩; linarith
  · rintro all f ⟨j,k,ne⟩
    have non : loss p P f ≠ 0 := fun z ↦ ne ((equality p P hp hP hs f).mp z j k (all ..))
    have e := identity p P hs f
    have pos : 0 ≤ 2*loss p P f := by
      rw [e]
      exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
        sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hP i j)) (hP i k)) (sq_nonneg _)
    exact lt_of_le_of_ne (by linarith) (Ne.symm non)

end MathlibExt.Probability.RowOverlapEnergyEquality
