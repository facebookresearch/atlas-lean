/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ProfileMoment
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Polynomial

/-- **Expectation for an unordered coloring profile.** For a nonnegative integer $n$ and a
multiset $m$ of block sizes, this is the uniform mean over labeled graphs on $n$ vertices of the
number of unordered families of pairwise disjoint, nonempty independent blocks with sizes $m$.
Unused vertices are allowed. When $\sum_{u\in m}u=n$, the families cover all vertices.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public noncomputable def profileMean (n : ℕ) (m : Multiset ℕ) : ℝ :=
  profileMeanOn (univ : Finset (Fin n)) m

/-- **Expected number of bounded unordered colorings.** For nonnegative integers $n,k,t$, this
is the expected number of partitions of the $n$ labeled vertices of a uniformly random simple
graph into exactly $k$ nonempty independent blocks of size at most $t$. The sum is taken over
multisets of $k$ admissible block sizes whose total is exactly $n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public noncomputable def expected (n k t : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 t).sym k, if p.val.sum = n then profileMean n p.val else 0

private noncomputable abbrev weight (u : ℕ) : ℝ := ((u.factorial : ℝ) * 2 ^ u.choose 2)⁻¹

/-- **Polynomial of allowed color classes.** For a nonnegative integer $t$, this is
$F_t(X)=\sum_{u=1}^t X^u/(u!2^{\binom u2})$ over the real numbers.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public noncomputable def blockPolynomial (t : ℕ) : ℝ[X] :=
  ∑ u ∈ Icc 1 t, monomial u (((u.factorial : ℝ) * 2 ^ u.choose 2)⁻¹)

private theorem profileMean_eq {m : Multiset ℕ} (hm : 0 ∉ m) : profileMean m.sum m =
    m.sum.factorial /
      (((m.map Nat.factorial).prod * ∏ u ∈ m.toFinset, (m.count u).factorial : ℕ) *
        (2 : ℝ) ^ (m.map (fun u => u.choose 2)).sum) := by
  let s : Finset (Fin m.sum) := univ
  have hs : s.card = m.sum := by simp [s]
  have h := mean_profile_count s m hm hs.ge
  change profileMean m.sum m = _ at h
  simpa only [hs, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] using h

private theorem orderings (m : Multiset ℕ) :
    (∏ u ∈ m.toFinset, (m.count u).factorial) * m.countPerms = m.card.factorial := by
  rw [Multiset.countPerms, Finsupp.multinomial_eq, Multiset.toFinsupp_support]
  change (∏ i ∈ m.toFinset, (m.count i).factorial) * Nat.multinomial m.toFinset
    (fun i => m.count i) = _
  rw [Nat.multinomial_spec, Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr)]

private theorem prod_weight (m : Multiset ℕ) : (m.map weight).prod =
    (((m.map Nat.factorial).prod : ℝ) * 2 ^ (m.map (fun u => u.choose 2)).sum)⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        Nat.cast_mul, pow_add, ih, weight]; ring_nf

private theorem prod_monomial (m : Multiset ℕ) : (m.map (fun u => monomial u (weight u))).prod =
    monomial m.sum (m.map weight).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, monomial_mul_monomial]

private theorem profileMean_orderings {m : Multiset ℕ} (hm : 0 ∉ m) :
    (m.card.factorial : ℝ) * profileMean m.sum m =
      m.sum.factorial * (m.countPerms * (m.map weight).prod) := by
  rw [profileMean_eq hm, prod_weight, ← orderings m]
  push_cast
  have hC : (∏ u ∈ m.toFinset, ((m.count u).factorial : ℝ)) ≠ 0 := by positivity
  field_simp

/-- **Coefficient formula for bounded colorings.** For all nonnegative integers $n,k,t$, let
$E_{n,k,t}$ be the uniform mean number of partitions of the $n$ labeled graph vertices into $k$
nonempty independent blocks, each of size at most $t$. If
$F_t(X)=\sum_{u=1}^t X^u/(u!2^{\binom u2})$, then $k! E_{n,k,t}=n![X^n]F_t(X)^k$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
Here the count is expressed through unordered multiplicities. -/
public theorem expected_mul_factorial (n k t : ℕ) :
    (k.factorial : ℝ) * expected n k t = n.factorial * ((blockPolynomial t) ^ k).coeff n := by
  rw [expected, blockPolynomial, Finset.sum_pow, finsetSum_coeff, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpos : 0 ∉ p.val := fun hz => by
    have h := mem_sym_iff.mp hp 0 hz
    simp at h
  change _ = _ * ((p.val.countPerms : ℝ[X]) *
    (p.val.map (fun u => monomial u (weight u))).prod).coeff n
  rw [prod_monomial, ← Polynomial.C_eq_natCast, coeff_C_mul]
  by_cases h : p.val.sum = n
  · subst n
    simpa [Sym.card_coe] using profileMean_orderings (m := p.val) hpos
  · simp only [ite_eq_right h, coeff_monomial_of_ne _ (Ne.symm h), mul_zero]

/-- **Nonnegativity of the bounded first moment.** For all nonnegative integers $n,k,t$, the
expected count $E_{n,k,t}$ of proper unordered partitions of a uniform labeled graph into $k$
nonempty classes of size at most $t$ is nonnegative.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
Here the count is expressed through unordered multiplicities. -/
public theorem expected_nonnegative (n k t : ℕ) : 0 ≤ expected n k t := by
  unfold expected
  apply sum_nonneg
  intro p _
  split
  · unfold profileMean profileMeanOn; positivity
  · exact le_rfl

end SimpleGraph.BoundedColoring
