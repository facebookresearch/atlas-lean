/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.TalmudRule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Claims division under changes of estate and population

For a fixed list of claims, each rule traces a coordinatewise increasing path of awards. A
subpopulation inherits exactly the sum of its original awards, not a new share of the old estate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–200. Exercise 11.a on p. 200 asks for
consistency and estate monotonicity of three rules. The closed feasible domain, quantitative
bound and classification of population-dependent choices below are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.ClaimsDivision

open Finset

/-- **Three rules for dividing an estate among claimants.**
The alternatives are proportional division, constrained equal awards (equal allocations up to
claims), and constrained equal losses (equal deductions up to claims). All divide the same
available estate subject to the same individual claims.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–199, defines the three rules studied in
Exercise 11.a, p. 200. These labels distinguish those rules. -/
inductive Rule | proportional | awards | losses deriving DecidableEq

/-- **Individual payment at a common level.**
For a nonnegative claim $c$ and real level $t$, proportional division pays $c$ times $t$
clipped to $[0,1]$. Equal awards cap $c$ at the nonnegative part of $t$. Equal losses deduct
the smaller of $c$ and the nonnegative part of $-t$. Thus all three payments increase weakly
with the same orientation of the level. The budget will determine the payments, not necessarily
a unique level.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–199, gives the proportional, capped-award
and capped-loss formulas. This common increasing parameter for Exercise 11.a is defined here. -/
def pay : Rule → ℝ → ℝ → ℝ
  | .proportional, c, t => c * min 1 (max 0 t)
  | .awards, c, t => min c (max 0 t)
  | .losses, c, t => max 0 (c + min 0 t)

variable {ι : Type*}

/-- **Awards on a specified population at a specified estate.**
For a finite population $S$, real claims $c_i$ and estate $E$, a vector of awards $x_i$
realizes the indicated rule when its sum on $S$ equals $E$ and one common level produces all
entries on $S$. Values off $S$ play no role. The feasible domain used below has $c_i\ge0$
and $0\le E\le\sum_{i\in S} c_i$, so reductions can include zero claims or full payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, Definition 11.2.1, p. 198, requires claims in
total to exceed assets. This formulation of the three rules includes the full-payment boundary. -/
def Allocates (r : Rule) (S : Finset ι) (c : ι → ℝ) (E : ℝ) (x : ι → ℝ) : Prop :=
  (∑ i ∈ S, x i) = E ∧ ∃ t, ∀ i ∈ S, x i = pay r (c i) t

private lemma bounded (r : Rule) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ pay r c t ∧ pay r c t ≤ c := by
  cases r with
  | proportional => exact ⟨mul_nonneg hc (le_min (by norm_num) (le_max_left ..)),
      (mul_le_mul_of_nonneg_left (min_le_left ..) hc).trans_eq (mul_one c)⟩
  | awards => exact ⟨le_min hc (le_max_left ..), min_le_left ..⟩
  | losses => exact ⟨le_max_left .., max_le hc (by have := min_le_left (0 : ℝ) t; linarith)⟩

private lemma mono_pay (r : Rule) {c : ℝ} (hc : 0 ≤ c) : Monotone (pay r c) := by
  intro a b h
  cases r with
  | proportional => exact mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _ h)) hc
  | awards => exact min_le_min_left _ (max_le_max_left _ h)
  | losses => exact max_le_max_left _ (add_le_add_right (min_le_min_left _ h) _)

/-- **An allocation exists at every feasible estate.**
For a finite set of creditors with nonnegative real claims, every estate from zero to their
total claim, inclusive, has an allocation for each of the three rules. No positivity of total
claims or nonemptiness of the population is needed. All awards lie between zero and the
individual claim; only entries on the specified population matter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–200, gives the three budget prescriptions.
Existence with bounds on this closed domain, including both endpoints, is proved here. -/
theorem exists_allocation (r : Rule) (S : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i)
    {E : ℝ} (hE : 0 ≤ E) (hC : E ≤ ∑ i ∈ S, c i) :
    ∃ x, Allocates r S c E x ∧ ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ c i := by
  let C := ∑ i ∈ S, c i
  have h0 : 0 ≤ C := sum_nonneg hc
  let f := fun t => ∑ i ∈ S, pay r (c i) t
  have cont : Continuous f := by
    apply continuous_finsetSum; intro i _
    cases r <;> unfold pay <;> fun_prop
  have ends (i : ι) (hi : i ∈ S) : pay r (c i) (-(C + 1)) = 0 ∧ pay r (c i) (C + 1) = c i := by
    have ci := hc i hi
    have le : c i ≤ C := single_le_sum hc hi
    cases r <;> simp only [pay, max_eq_left (by linarith : -(C + 1) ≤ 0),
      max_eq_right (by linarith : 0 ≤ C + 1), min_eq_left (by linarith : (1 : ℝ) ≤ C + 1),
      min_eq_right (by linarith : -(C + 1) ≤ 0), min_eq_left (by linarith : c i ≤ C + 1),
      min_eq_right ci, min_eq_left (by linarith : (0 : ℝ) ≤ C + 1),
      max_eq_left (by linarith : c i + -(C + 1) ≤ 0), max_eq_right ci, add_zero, mul_zero, mul_one,
      min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] <;> simp
  have lo : f (-(C + 1)) = 0 := by unfold f; exact sum_eq_zero fun i hi => (ends i hi).1
  have up : f (C + 1) = C := sum_congr rfl fun i hi => (ends i hi).2
  have between : E ∈ Set.Icc (f (-(C + 1))) (f (C + 1)) := by rw [lo, up]; exact ⟨hE, hC⟩
  obtain ⟨t, _, eq⟩ := intermediate_value_Icc (by linarith : -(C + 1) ≤ C + 1)
    cont.continuousOn between
  exact ⟨fun i => pay r (c i) t, ⟨eq, t, fun _ _ => rfl⟩, fun i hi => bounded r (hc i hi) t⟩

/-- **The proportional allocation in normalized form.**
Let $S$ be a finite set with nonnegative claims $c_i$ and total claim $C=\sum_{j\in S}c_j$.
If $x$ realizes proportional division of $E$ on $S$, then $x_i=c_iE/C$ for every $i\in S$,
with the convention $a/0=0$: when $C=0$ every claim on $S$ is zero and the formula gives $0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, p. 198, gives the claim-share formula. Its
identification with the common-level representation and the zero-total case are proved here. -/
theorem proportional_formula {S : Finset ι} {c x : ι → ℝ} {E : ℝ} (hc : ∀ i ∈ S, 0 ≤ c i)
    (hx : Allocates .proportional S c E x) (i : ι) (hi : i ∈ S) :
    x i = c i * E / (∑ j ∈ S, c j) := by
  obtain ⟨budget, t, spec⟩ := hx
  let k := min 1 (max 0 t)
  have eq (j) (hj : j ∈ S) : x j = c j * k := spec j hj
  have total : (∑ j ∈ S, c j) * k = E := by
    rw [sum_mul]; exact (sum_congr rfl (fun j hj => (eq j hj).symm)).trans budget
  by_cases zero : (∑ j ∈ S, c j) = 0
  · have ci := (sum_eq_zero_iff_of_nonneg hc).mp zero i hi; rw [eq i hi, ci]; simp
  · apply (eq_div_iff zero).mpr; rw [eq i hi, ← total]; ring

/-- **Estate-increment bound.**
Fix any of the three rules and nonnegative claims on a finite population $S$. If $x$ realizes
the rule at estate $E$, $y$ realizes it at estate $D\ge E$, and $i\in S$, then
$0\le y_i-x_i\le D-E$. Taking $D=E$, two allocations of the same estate agree on $S$, even
when their levels differ.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 11.a, p. 200, asks for monotonicity at fixed
claims. The quantitative increment bound and uniqueness are proved here. -/
theorem estate_increment {r : Rule} {S : Finset ι} {c x y : ι → ℝ} {E D : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hx : Allocates r S c E x) (hy : Allocates r S c D y) (hED : E ≤ D)
    {i : ι} (hi : i ∈ S) : 0 ≤ y i - x i ∧ y i - x i ≤ D - E := by
  obtain ⟨bx, a, ax⟩ := hx; obtain ⟨by', b, ay⟩ := hy
  have lower (j) (hj : j ∈ S) : x j ≤ y j := by
    rcases le_total a b with h | h
    · rw [ax j hj, ay j hj]; exact mono_pay r (hc j hj) h
    · have le (k) (hk : k ∈ S) : y k ≤ x k := by
        rw [ax k hk, ay k hk]; exact mono_pay r (hc k hk) h
      have totals : (∑ k ∈ S, y k) = ∑ k ∈ S, x k := le_antisymm (sum_le_sum le) (bx ▸ by' ▸ hED)
      exact ((sum_eq_sum_iff_of_le le).mp totals j hj).symm.le
  refine ⟨sub_nonneg.mpr (lower i hi), ?_⟩
  rw [← bx, ← by', ← sum_sub_distrib]
  exact single_le_sum (fun k hk => sub_nonneg.mpr (lower k hk)) hi

/-- **Consistency under every population reduction.**
Suppose $x$ realizes proportional division, constrained equal awards or constrained equal losses
on $S$ with claims $c$ and estate $E$. For any subset $T$ retain those same claims and give it
the sum of the old awards to its members. Reapplying the same rule reproduces every retained
award; the estate is not kept at $E$. The rule includes full-payment and empty reductions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, Definition 11.2.2 and Exercise 11.a, p. 200,
asks for consistency on all subsets, not just pairs. The common-level restriction proof is ours. -/
theorem restrict_allocation {r : Rule} {S T : Finset ι} {c x : ι → ℝ} {E : ℝ}
    (hx : Allocates r S c E x) (sub : T ⊆ S) : Allocates r T c (∑ i ∈ T, x i) x := by
  obtain ⟨_, t, h⟩ := hx; exact ⟨rfl, t, fun i hi => h i (sub hi)⟩

/-- **Recomputing awards after creditors leave.**
For any of the three rules, take a finite population with nonnegative claims and its allocation.
If a subset keeps its old total award as its new estate, then every allocation recomputed by
that rule on the subset agrees there with the old allocation. The new cutoff may differ; the
awards cannot. No strict inequality between the reduced estate and reduced claims is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 11.a, p. 200, asks for consistency in the sense
of Definition 11.2.2. Equality of the recomputed awards, including at endpoints, is proved here. -/
theorem eq_on_reduction {r : Rule} {S T : Finset ι} {c x y : ι → ℝ} {E : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hx : Allocates r S c E x) (sub : T ⊆ S)
    (hy : Allocates r T c (∑ i ∈ T, x i) y) {i : ι} (hi : i ∈ T) : y i = x i := by
  have gap := estate_increment (fun j hj => hc j (sub hj)) (restrict_allocation hx sub) hy le_rfl hi
  linarith [gap.1, gap.2]

private lemma small_switch {r : Rule} (s : Rule) {S : Finset ι} {c x : ι → ℝ} {E : ℝ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hS : S.card ≤ 1) (hx : Allocates r S c E x) :
    Allocates s S c E x := by
  obtain ⟨budget, t, eq⟩ := hx
  have bnd (i) (hi : i ∈ S) : 0 ≤ x i ∧ x i ≤ c i := eq i hi ▸ bounded r (hc i hi) t
  have exists' := exists_allocation s S c hc
    (show 0 ≤ E by rw [← budget]; exact sum_nonneg (fun i hi => (bnd i hi).1))
    (show E ≤ ∑ i ∈ S, c i by rw [← budget]; exact sum_le_sum (fun i hi => (bnd i hi).2))
  obtain ⟨y, ⟨by', u, yu⟩, _⟩ := exists'
  refine ⟨budget, u, fun i hi => ?_⟩
  have single (z : ι → ℝ) : ∑ j ∈ S, z j = z i :=
    sum_eq_single_of_mem i hi fun j hj ne => (ne (card_le_one.mp hS j hj i hi)).elim
  exact (single x).symm.trans (budget.trans (by'.symm.trans ((single y).trans (yu i hi))))

/-- **Consistency of a size-dependent choice that agrees from size two.**
Suppose a policy selects one of the three claims rules using only the number of creditors,
and makes the same selection at all sizes at least two. Then for every finite population
with nonnegative claims, restricting an allocation to any group gives the policy's allocation
at that group's own sum of awards. The choices at zero and one are immaterial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 11.a, p. 200, asks about three fixed rules.
This sufficient condition for a population-size policy is proved here. -/
theorem consistent_size_choice (pick : ℕ → Rule) (same : ∀ n, 2 ≤ n → pick n = pick 2)
    {S T : Finset ι} {c x : ι → ℝ} {E : ℝ} (sub : T ⊆ S) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hx : Allocates (pick S.card) S c E x) : Allocates (pick T.card) T c (∑ i ∈ T, x i) x := by
  have ht := restrict_allocation hx sub
  by_cases small : T.card ≤ 1
  · exact small_switch _ (fun i hi => hc i (sub hi)) small ht
  · have tt : 2 ≤ T.card := by omega
    rwa [same _ tt, ← same _ (tt.trans (card_le_card sub))]

private def demo (i : ℕ) : ℝ := if i = 0 then 2 else if i = 1 then 6 else 4
private noncomputable def level : Rule → ℝ | .proportional => 1 / 2 | .awards => 2 | .losses => -2
private noncomputable def sample (r : Rule) (i : ℕ) := pay r (demo i) (level r)

private lemma pair_sum (r : Rule) : ∑ i ∈ range 2, sample r i = 4 := by
  cases r <;> norm_num [sum_range_succ, sample, pay, level, demo]

private lemma pair_detects (r s : Rule) (hx : Allocates s (range 2) demo 4 (sample r)) : r = s := by
  have hy : Allocates s (range 2) demo 4 (sample s) :=
    ⟨pair_sum s, level s, fun _ _ => rfl⟩
  have gap := estate_increment (fun i _ => (show 0 ≤ demo i by unfold demo; split_ifs <;> norm_num))
    hx hy le_rfl (i := 0) (by decide)
  have eq : sample r 0 = sample s 0 := by linarith [gap.1, gap.2]
  cases r <;> cases s <;> first | rfl | norm_num [sample, demo, pay, level] at eq

/-- **Two-creditor reductions detect every change of rule.**
Let a policy pick one of proportional division, constrained equal awards or constrained
equal losses from the population size alone, for finite sets of natural-number creditors. The
following are equivalent: (a) for every population $S$ with strictly positive claims and an
estate strictly between $0$ and the total claim, and every two-member subset $T\subseteq S$,
the policy's allocation on $S$ restricted to $T$ is the policy's allocation on $T$ at the sum of
those awards; (b) the choice is the same at every size at least two. Sufficiency on the closed
domain (nonnegative claims, any estate) is `consistent_size_choice`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 11.2.2 and Exercise 11.a, p. 200, distinguish
pairwise from general consistency and ask for the latter for each fixed rule. The sharp
pairwise test for size-dependent choices is proved here. -/
theorem pairwise_choice_iff (pick : ℕ → Rule) :
    (∀ (S T : Finset ℕ) (c x : ℕ → ℝ) (E : ℝ), T ⊆ S → T.card = 2 → (∀ i ∈ S, 0 < c i) →
      0 < E → E < ∑ i ∈ S, c i → Allocates (pick S.card) S c E x →
        Allocates (pick T.card) T c (∑ i ∈ T, x i) x) ↔ ∀ n, 2 ≤ n → pick n = pick 2 := by
  constructor
  · intro consist n hn
    let r := pick n
    let S := range n
    let E := ∑ i ∈ S, sample r i
    have claims (i : ℕ) : 0 < demo i := by unfold demo; split_ifs <;> norm_num
    have h1 : 1 ∈ S := mem_range.mpr (by omega)
    have interior : 0 < sample r 1 ∧ sample r 1 < demo 1 := by
      cases r <;> norm_num [sample, pay, demo, level]
    have lower : 0 < E := interior.1.trans_le
      (single_le_sum (fun i _ => (bounded r (claims i).le (level r)).1) h1)
    have upper : E < ∑ i ∈ S, demo i := sum_lt_sum
      (fun i _ => (bounded r (claims i).le (level r)).2) ⟨1, h1, interior.2⟩
    have allocation : Allocates (pick S.card) S demo E (sample r) := by
      change Allocates (pick (range n).card) _ _ _ _; rw [card_range]
      exact ⟨rfl, level r, fun _ _ => rfl⟩
    have reduced := consist S (range 2) demo (sample r) E (range_mono hn) (card_range 2)
      (fun i _ => claims i) lower upper allocation
    rw [card_range, pair_sum] at reduced
    exact pair_detects r (pick 2) reduced
  · intro same S T c x E sub _ hc _ _ hx
    exact consistent_size_choice pick same sub (fun i hi => (hc i hi).le) hx

/-- **Sharp classification of consistent population-size policies.**
Choose one of proportional division, constrained equal awards and constrained equal losses
for each population size, for finite sets of natural-number creditors. The following are
equivalent: (a) for every population $S$ with strictly positive claims and an estate strictly
between $0$ and the total claim, and every subset $T\subseteq S$, the policy's allocation on
$S$ restricted to $T$ is the policy's allocation on $T$ at the sum of those awards; (b) the
choice is the same at every size at least two. This equivalence quantifies over interior
original problems only; sufficiency of (b) on the closed domain (nonnegative claims, any
estate) is `consistent_size_choice`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 11.a, p. 200, asks about each fixed rule. The
classification and its positive-claim separation using claims $2,6,4,\ldots,4$ are proved here. -/
theorem population_choice_iff (pick : ℕ → Rule) :
    (∀ (S T : Finset ℕ) (c x : ℕ → ℝ) (E : ℝ), T ⊆ S → (∀ i ∈ S, 0 < c i) →
      0 < E → E < ∑ i ∈ S, c i → Allocates (pick S.card) S c E x →
        Allocates (pick T.card) T c (∑ i ∈ T, x i) x) ↔ ∀ n, 2 ≤ n → pick n = pick 2 := by
  constructor
  · intro h; apply (pairwise_choice_iff pick).mp
    exact fun S T c x E sub _ => h S T c x E sub
  · intro same S T c x E sub hc _ _ hx
    exact consistent_size_choice pick same sub (fun i hi => (hc i hi).le) hx

-- Two allocations by the same rule of the same estate on all creditors coincide.
private lemma allocation_unique {r : Rule} {n : ℕ} {c x y : Fin n → ℝ} {E : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hx : Allocates r univ c E x) (hy : Allocates r univ c E y) : x = y := funext fun i => by
  have g := estate_increment (fun j _ => hc j) hx hy le_rfl (mem_univ i); linarith [g.1, g.2]

/-- **Each of the three rules as a bankruptcy rule.**
For a bankruptcy problem `Bankruptcy.Problem n` (nonnegative claims $c_i$ and an estate $E$ with
$0\le E\le\sum_i c_i$), this rule returns an allocation of $E$ on all $n$ creditors by the given
rule in the sense of `Allocates`, together with its feasibility (`Bankruptcy.Feasible`): every
award lies between zero and its claim and the awards sum to $E$. By `toBankruptcy_allocates` and
`estate_increment`, it is the only allocation of $E$ by that rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–199, defines the three rules. Their
packaging as feasible rules on `Bankruptcy.Problem` is done here. -/
noncomputable def toBankruptcy (r : Rule) : Bankruptcy.Rule := fun P =>
  let h := exists_allocation r univ P.claim (fun i _ => P.claim_nonneg i) P.estate_nonneg
    P.estate_le
  ⟨h.choose, fun i => h.choose_spec.2 i (mem_univ i), h.choose_spec.1.1⟩

/-- **The bankruptcy rule allocates by its claims rule.**
For every bankruptcy problem with $n$ creditors, claims $c$ and estate $E$, the awards of
`toBankruptcy r` realize the rule `r` on all creditors at estate $E$ (`Allocates`).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.2, pp. 198–199, defines the three rules. This
unfolding of the construction is stated here. -/
theorem toBankruptcy_allocates (r : Rule) {n : ℕ} (P : Bankruptcy.Problem n) :
    Allocates r univ P.claim P.estate (toBankruptcy r P).val :=
  (exists_allocation r univ P.claim (fun i _ => P.claim_nonneg i) P.estate_nonneg
    P.estate_le).choose_spec.1

/-- **Each of the three rules is consistent.**
Proportional division, constrained equal awards and constrained equal losses, as bankruptcy
rules (`toBankruptcy`), are consistent in the sense of `Bankruptcy.Consistent`: for every problem
with $n$ creditors and every injection $e$ of $m$ creditors into them, the rule applied to the
restricted problem (`Bankruptcy.Problem.restrict`: the retained claims, and as estate the sum of
the retained creditors' awards) returns those creditors' original awards.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 11.2.2 and Exercise 11.a, p. 200, ask for
consistency of each rule. The proof through the common level is ours. -/
theorem consistent_toBankruptcy (r : Rule) : Bankruptcy.Consistent (toBankruptcy r) := by
  intro n m P e
  obtain ⟨_, t, ht⟩ := toBankruptcy_allocates r P
  exact allocation_unique (P.restrict _ e).claim_nonneg (toBankruptcy_allocates r _)
    ⟨rfl, t, fun i _ => ht (e i) (mem_univ _)⟩

/-- **A rule chosen by the number of creditors.**
Given a choice `pick n` of one of the three rules for each number $n$ of creditors, the bankruptcy
rule applies `toBankruptcy (pick n)` to every problem with $n$ creditors.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 11.a, p. 200, asks about the three fixed
rules. Rules chosen by the population size are defined here. -/
noncomputable def sizeRule (pick : ℕ → Rule) : Bankruptcy.Rule := fun {n} P =>
  toBankruptcy (pick n) P

/-- **Consistent size-dependent choices, through the bankruptcy API.**
For a choice `pick` of one of the three rules for each number of creditors, `sizeRule pick` is
consistent in the sense of `Bankruptcy.Consistent` if and only if `pick n = pick 2` for every
$n\ge2$. The choices at zero and one creditors are free.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 11.2.2 and Exercise 11.a, p. 200, define
consistency and ask about each fixed rule. This classification of rules chosen by the
population size is proved here. -/
theorem consistent_sizeRule_iff (pick : ℕ → Rule) :
    Bankruptcy.Consistent (sizeRule pick) ↔ ∀ n, 2 ≤ n → pick n = pick 2 := by
  constructor
  · intro consist n hn
    let r := pick n
    have claims (i : ℕ) : 0 ≤ demo i := by unfold demo; split_ifs <;> norm_num
    let P : Bankruptcy.Problem n :=
      { claim := fun i => demo i
        estate := ∑ i : Fin n, sample r i
        claim_nonneg := fun i => claims i
        estate_nonneg := sum_nonneg fun i _ => (bounded r (claims i) (level r)).1
        estate_le := sum_le_sum fun i _ => (bounded r (claims i) (level r)).2 }
    have hP : (sizeRule pick P).val = fun i : Fin n => sample r i :=
      allocation_unique P.claim_nonneg (toBankruptcy_allocates r P) ⟨rfl, level r, fun _ _ => rfl⟩
    let e : Fin 2 ↪ Fin n := Fin.castLEEmb hn
    have hQ := consist P e
    obtain ⟨_, t, ht⟩ := toBankruptcy_allocates (pick 2) (P.restrict (sizeRule pick P) e)
    change (sizeRule pick (P.restrict (sizeRule pick P) e)).val = _ at hQ
    have val (i : Fin 2) : (sizeRule pick P).val (e i) = sample r i := by rw [hP]; rfl
    apply pair_detects r (pick 2)
    refine ⟨pair_sum r, t, fun i hi => ?_⟩
    have hi' : i < 2 := mem_range.mp hi
    have h2 : (sizeRule pick (P.restrict (sizeRule pick P) e)).val ⟨i, hi'⟩ = sample r i := by
      rw [congrFun hQ ⟨i, hi'⟩]; exact val ⟨i, hi'⟩
    exact h2.symm.trans (ht ⟨i, hi'⟩ (mem_univ _))
  · intro same n m P e
    obtain ⟨_, t, ht⟩ := toBankruptcy_allocates (pick n) P
    have hA : Allocates (pick n) univ (P.restrict (sizeRule pick P) e).claim
        (P.restrict (sizeRule pick P) e).estate ((sizeRule pick P).val ∘ e) :=
      ⟨rfl, t, fun i _ => ht (e i) (mem_univ _)⟩
    have hA' : Allocates (pick m) univ (P.restrict (sizeRule pick P) e).claim
        (P.restrict (sizeRule pick P) e).estate ((sizeRule pick P).val ∘ e) := by
      by_cases small : m ≤ 1
      · exact small_switch _ (fun i _ => (P.restrict _ e).claim_nonneg i) (by simpa using small) hA
      · have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding e
        rwa [same m (by omega), ← same n (by omega)]
    exact allocation_unique (P.restrict _ e).claim_nonneg (toBankruptcy_allocates (pick m) _) hA'

end MathlibExt.GameTheory.FairDivision.ClaimsDivision
