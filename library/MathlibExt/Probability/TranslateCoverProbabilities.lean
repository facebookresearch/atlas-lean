/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# The distribution of the time to cover by random translates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its proof, pp. 56–58. Vadhan uses a first-moment bound to show that
sufficiently dense accepting sets of binary strings can be covered by XOR shifts. The joint miss
probabilities, exact inclusion–exclusion law and cover-time sum for general offset laws are
established here.

The cover law depends on the whole overlap pattern of the footprint: the test module gives two
footprints of equal density with different cover probabilities.
-/

@[expose] public section
namespace MathlibExt.Probability.TranslateCoverProbabilities
open Finset

variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

/-- **Targets still uncovered.** In a finite additive group take a footprint and a target set.
Each offset in the finite word places the footprint translated on the right by that offset.
Return the targets that appear in none of the translates. The word may repeat offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 56–58, uses XOR translations of accepting tapes. The
right-translate model with designated targets is defined here. -/
def missed (A T : Finset G) {n : ℕ} (s : Fin n → G) : Finset G :=
  T.filter fun x ↦ ∀ j, x - s j ∉ A

/-- **Single-step avoidance mass.** Sum the offset masses for which the translate meets
none of the specified points. For a nonnegative table summing to one, this is precisely the
one-step probability of leaving the entire test set untouched.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, estimates a single tape's chance of being missed by
uniform shifts. The joint test and arbitrary offset law are local. -/
noncomputable def avoid (p : G → ℝ) (A S : Finset G) : ℝ :=
  ∑ g, if ∀ x ∈ S, x - g ∉ A then p g else 0

/-- **Covered-by-time weight.** For real weights $p$ on a finite additive group, a footprint
$A$, a target set $T$ and a length $n$, sum the products $\prod_j p(s_j)$ over the words $s$ of
$n$ offsets whose right translates $A + s_j$ together contain every point of $T$. When $p$ is
nonnegative with total mass one, this is the probability that $n$ independent draws from $p$
cover $T$. For $n = 0$ the empty word has product $1$ but covers $T$ only when $T$ is empty, so
the value is $1$ for empty $T$ and $0$ otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, Theorem 3.14 and its proof, pp. 56–58, give an existence argument using uniform independent
binary shifts. This finite-time distribution is defined here. -/
noncomputable def covered (p : G → ℝ) (A T : Finset G) (n : ℕ) : ℝ :=
  ∑ s : Fin n → G, if missed A T s = ∅ then ∏ j, p (s j) else 0

/-- **Joint miss probability over repeated independent shifts.** For subsets $S⊆T$ of a
finite additive group, the mass of words leaving all of $S$ uncovered after $n$ placements is
the $n$th power of the single-step avoidance mass. Target misses within one placement need
not be independent. This is a polynomial identity even without normalizing the real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, p. 58, multiplies singleton miss probabilities across independent
uniform XOR offsets. The joint finite-group calculation is proved here. -/
theorem joint (p : G → ℝ) (A T S : Finset G) (hS : S ⊆ T) (n : ℕ) :
    (∑ s : Fin n → G, if S ⊆ missed A T s then ∏ j, p (s j) else 0) = (avoid p A S)^n := by
  classical
  calc
    _ = ∑ s : Fin n → G, ∏ j, (if ∀ x ∈ S, x-s j ∉ A then p (s j) else 0) := by
      apply sum_congr rfl; intro s _; rw [Fintype.prod_ite_zero]
      have e : S ⊆ missed A T s ↔ ∀ j, ∀ x ∈ S, x-s j ∉ A := by
        constructor
        · intro sub j x hx; exact (mem_filter.mp (sub hx)).2 j
        · intro all x hx; exact mem_filter.mpr ⟨hS hx,fun j ↦ all j x hx⟩
      by_cases h : S ⊆ missed A T s
      · rw [ite_eq_left h, ite_eq_left (e.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt e.mpr h)]
    _ = _ := by rw [← Fintype.prod_sum (fun (_ : Fin n) g ↦ if ∀ x ∈ S, x - g ∉ A then p g else 0)]
                simp [avoid]

omit [Fintype G] [AddGroup G] in
private theorem indicator (T U : Finset G) (sub : U ⊆ T) :
    (if U = ∅ then (1:ℝ) else 0) = ∑ S ∈ T.powerset, if S ⊆ U then (-1:ℝ)^S.card else 0 := by
  have eq : T.powerset.filter (· ⊆ U) = U.powerset := by
    ext S; simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]; exact fun h ↦ h.trans sub
  rw [← sum_filter,eq]; have h := Finset.sum_powerset_neg_one_pow_card (x := U)
  split_ifs at h ⊢ with e <;> exact_mod_cast h.symm

/-- **Exact translate-cover distribution.** For any real weights $p$ on a finite additive group,
a footprint $A$, a target set $T$ and $n$ draws, `covered p A T n` equals the sum over all
subsets $S ⊆ T$ of $(-1)^{|S|}$ times the $n$th power of the one-step avoidance weight
`avoid p A S`. When $p$ is nonnegative with total mass one, this is an inclusion–exclusion
formula for the probability that $n$ independent draws from $p$ cover $T$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, uses a union bound to certify a covering tuple of binary
shifts. This equality for arbitrary common offset weights is proved here, not the source's
complexity-class conclusion. -/
theorem distribution (p : G → ℝ) (A T : Finset G) (n : ℕ) :
    covered p A T n = ∑ S ∈ T.powerset, (-1:ℝ)^S.card * (avoid p A S)^n := by
  unfold covered
  calc
    _ = ∑ s : Fin n → G, (∑ S ∈ T.powerset,
        if S ⊆ missed A T s then (-1:ℝ)^S.card else 0) * ∏ j, p (s j) := by
      apply sum_congr rfl; intro s _
      rw [← indicator T (missed A T s) (filter_subset ..)]; split_ifs <;> simp
    _ = _ := by
      simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro S hS
      rw [← joint p A T S (mem_powerset.mp hS) n,mul_sum]; apply sum_congr rfl; intro s _
      split_ifs <;> simp


private lemma tail (p : G → ℝ) (h₁ : ∑ g, p g = 1) (A T : Finset G) (n : ℕ) :
    1 - covered p A T n =
      ∑ S ∈ T.powerset.erase ∅, -((-1:ℝ)^S.card) * (avoid p A S)^n := by
  have emp : avoid p A ∅ = 1 := by simp [avoid,h₁]
  have add := sum_erase_add T.powerset (fun S ↦ (-1:ℝ)^S.card * (avoid p A S)^n)
    (a := ∅) (by simp)
  rw [← distribution] at add; simp only [card_empty,pow_zero,emp,one_pow,one_mul] at add
  simp_rw [neg_mul]; rw [sum_neg_distrib]; linarith

/-- **Expected cover time, with a precise reachability hypothesis.** On a finite additive
group give offsets nonnegative masses summing to one. Assume that every target can be hit by
some offset of positive mass. The probability of not finishing after $n$ independent draws
is then summable. Its sum, the mean number of placements, is the alternating sum of reciprocal
one-step hit probabilities over nonempty target subsets. An empty target has mean zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, bounds the probability of a failed fixed-length cover for
a dense set of binary strings. The mean-time identity and the reachability condition for
nonuniform shifts are proved here. -/
theorem mean (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (h₁ : ∑ g, p g = 1) (A T : Finset G)
    (hit : ∀ x ∈ T, ∃ g, 0 < p g ∧ x - g ∈ A) :
    HasSum (fun n : ℕ ↦ 1-covered p A T n)
      (∑ S ∈ T.powerset.erase ∅, -((-1:ℝ)^S.card) * (1-avoid p A S)⁻¹) := by
  classical
  apply HasSum.congr_fun (hasSum_sum (s := T.powerset.erase ∅)
    (f := fun S (n : ℕ) ↦ -((-1:ℝ)^S.card) * (avoid p A S)^n) _)
  · intro n; exact tail p h₁ A T n
  · intro S hS; obtain ⟨ne,sub⟩ := mem_erase.mp hS
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨g,pg,hg⟩ := hit x ((mem_powerset.mp sub) hx)
    have pos : 0 ≤ avoid p A S := by apply sum_nonneg; intro z _; split_ifs <;> simp [hp]
    have lt : avoid p A S < 1 := by
      rw [← h₁]; apply sum_lt_sum
      · intro z _; split_ifs <;> simp [hp]
      · exact ⟨g,mem_univ _,by rw [ite_eq_right (fun h ↦ h x hx hg)]; exact pg⟩
    exact (hasSum_geometric_of_lt_one pos lt).mul_left _

/-- **Unreachable targets prevent completion.** In a finite additive group, if a target is
not in any placement having positive offset mass, a word of independent nonnegatively
weighted offsets has zero covering mass at every length. No normalization is needed for
this zero-mass statement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, uses uniform binary offsets. This support obstruction for
possibly zero offset weights is local. -/
theorem blocked (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (A T : Finset G)
    {x : G} (hx : x ∈ T) (miss : ∀ g, 0 < p g → x - g ∉ A) (n : ℕ) : covered p A T n = 0 := by
  classical
  apply sum_eq_zero; intro s _; split_ifs with h
  · have neg : ¬∀ j, x-s j ∉ A := by
      intro all; have mem : x ∈ missed A T s := mem_filter.mpr ⟨hx,all⟩
      rw [h] at mem; exact notMem_empty _ mem
    push Not at neg; obtain ⟨j,hj⟩ := neg
    exact prod_eq_zero (mem_univ j) (le_antisymm (le_of_not_gt fun h ↦ miss (s j) h hj) (hp _))
  · rfl

/-- **Characterize almost-sure coverage.** Start with any footprint and target set in a finite
additive group. For iid draws from a nonnegative normalized offset table, the probability of
covering by time $n$ tends to one exactly when each target belongs to some positive-mass
placement. There is no requirement that a single placement hit all targets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, proves existence of binary covering shifts under its
density bound. The infinite-horizon equivalence for arbitrary finite offset laws is proved here.
-/
theorem eventual (p : G → ℝ) (hp : ∀ g, 0 ≤ p g) (h₁ : ∑ g, p g = 1) (A T : Finset G) :
    Filter.Tendsto (covered p A T) Filter.atTop (nhds 1) ↔ ∀ x ∈ T, ∃ g, 0 < p g ∧ x - g ∈ A := by
  classical
  constructor
  · intro lim x hx; by_contra! no
    have eq : covered p A T = fun _ ↦ 0 := funext (blocked p hp A T hx no)
    rw [eq] at lim; have h : (0:ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds lim; norm_num at h
  · intro yes; have h := (mean p hp h₁ A T yes).summable.tendsto_atTop_zero
    simpa only [sub_zero,sub_sub_cancel] using h.const_sub 1

/-- **Uniform words give a finite enumerator.** When the offsets are uniform over the finite
additive group, the cover probability is the number of successful ordered words divided by
the full number of words of that length. The footprint and target may be empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, proof of Theorem 3.14, pp. 57–58, samples uniform XOR shifts. The exact enumerator is used
here to compare different footprint shapes. -/
theorem uniform (A T : Finset G) (n : ℕ) :
    covered (fun _ ↦ (Fintype.card G : ℝ)⁻¹) A T n =
      (#{s : Fin n → G | missed A T s = ∅} : ℝ) / (Fintype.card G : ℝ)^n := by
  simp only [covered,prod_const,card_univ,Fintype.card_fin,inv_pow]
  rw [← sum_filter,sum_const]; simp [div_eq_mul_inv]

end MathlibExt.Probability.TranslateCoverProbabilities
