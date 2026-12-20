/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
import MathlibExt.GameTheory.PriceOfAnarchy
import Mathlib.Tactic

/-!
# Linear optimization tests for correlated equilibria

The input is a finite normal form with explicitly listed rational utilities. The solution
variables are real probabilities on joint profiles. In the exact LP-oracle model one call reports
infeasibility or the maximum objective value. Uniqueness uses two calls per profile. The support
query adds one scalar, two bounds on it, one row per listed event and one zero equation per
forbidden profile. These are counts for an explicit table, not a bit-complexity analysis of an
LP solver. All the support restrictions apply to the same equilibrium.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, Theorem 4.6.1, p. 114. The explicit coordinate and
common-margin reductions are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CorrelatedEquilibrium.LPTests

open Finset Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

variable (u : ι → (∀ i, S i) → ℚ)
local notation "cost" => (fun i s => -(u i s : ℝ))

/-- **Rational obedience constraints.** For a finite player set, finite action sets and rational
payoff table $u$, this is a region of real vectors indexed by joint profiles. The entries are
nonnegative and sum to one. Each player and ordered pair of their actions gives one inequality:
the gain from switching the recommended action to the other one, weighted by the corresponding
profile probabilities, is nonpositive.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, equations (4.52)–(4.54), pp. 113–114. -/
def region : Set (((i : ι) → S i) → ℝ) := {p | (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
  ∀ i (a b : S i), (∑ s, p s * ((if s i = a then u i (Function.update s i b) - u i s
    else 0 : ℚ) : ℝ)) ≤ 0}

private theorem mem_region (p : ((i : ι) → S i) → ℝ) : p ∈ region u ↔ IsCorrelatedEq cost p 0 := by
  have h i (a b : S i) (s : ((i : ι) → S i)) :
      ((if s i = a then u i (Function.update s i b) - u i s else 0 : ℚ) : ℝ) =
        switchGain cost i a b s := by
    by_cases hs : s i = a <;> simp [switchGain, hs]
    ring
  simp only [region, mem_ofPred_eq, h, IsCorrelatedEq, NoRegretDynamics.IsDistribution, and_assoc]

private theorem region_eq : region u = {p | IsCorrelatedEq cost p 0} :=
  Set.ext fun p => mem_region u p

private theorem region_compact : IsCompact (region u) := by
  rw [region_eq]; exact isCompact_setOf_isCorrelatedEq _ _

private theorem region_nonempty [∀ i, Nonempty (S i)] : (region u).Nonempty := by
  rw [region_eq]
  exact (PriceOfAnarchy.mixedNashEquilibria_nonempty cost).mono
    (PriceOfAnarchy.mixedNashEquilibria_subset_correlatedEquilibria cost)

/-- **Signed coordinate LP value.** For an explicitly listed finite game with rational payoffs
and a query $(d,s)$ consisting of a Boolean and a joint profile, take the supremum over the
nonnegative normalized vectors satisfying the obedience inequalities. The objective is $p(s)$
for `true` and $-p(s)$ for `false`. For nonempty action sets these suprema are attained; on an
empty region the value is zero by the real supremum convention.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, Theorem 4.6.1, p. 114. The reduction using these signed
objectives is proved here. -/
noncomputable def coordinateValue (q : Bool × ((i : ι) → S i)) : ℝ :=
  sSup ((fun p => if q.1 then p q.2 else -p q.2) '' region u)

private theorem attained [∀ i, Nonempty (S i)] (q : Bool × ((i : ι) → S i)) :
    IsGreatest ((fun p => if q.1 then p q.2 else -p q.2) '' region u) (coordinateValue u q) := by
  apply IsCompact.isGreatest_sSup _ ((region_nonempty u).image _)
  apply (region_compact u).image
  obtain ⟨d, s⟩ := q
  cases d
  · exact (continuous_apply s).neg
  · exact continuous_apply s

/-- **Uniqueness from coordinate extrema.** In a finite game with nonempty finite action sets
and rational utilities $u$, there is exactly one correlated distribution if and only if each
profile has the same minimum and maximum probability under the obedience constraints. Here
`coordinateValue` returns the maximum; the negative query maximizes the negated coordinate.
With $N$ joint profiles there are $2N$ signed queries. The equilibrium predicate minimizes
costs, so its cost table is $-u$.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, Theorem 4.6.1, p. 114. The coordinate test and
its oracle query count are proved here. -/
theorem uniqueness_coordinate_test [∀ i, Nonempty (S i)] :
    ((∃! p, IsCorrelatedEq cost p 0) ↔
      ∀ s, coordinateValue u (true, s) = -coordinateValue u (false, s)) ∧
      Fintype.card (Bool × ((i : ι) → S i)) = 2 * Fintype.card ((i : ι) → S i) := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rintro ⟨p, hp, hu⟩ s
    obtain ⟨v, hv, hvmax⟩ := (attained u (true, s)).1
    obtain ⟨w, hw, hwmax⟩ := (attained u (false, s)).1
    rw [hu v ((mem_region u v).1 hv)] at hvmax
    rw [hu w ((mem_region u w).1 hw)] at hwmax
    change p s = coordinateValue u (true, s) at hvmax
    change -p s = coordinateValue u (false, s) at hwmax
    rw [← hvmax, ← hwmax, neg_neg]
  · intro he
    obtain ⟨p, hp⟩ := region_nonempty u
    refine ⟨p, (mem_region u p).1 hp, fun r hr => funext fun s => ?_⟩
    have fixed (z : ((i : ι) → S i) → ℝ) (hz : z ∈ region u) :
        z s = coordinateValue u (true, s) := by
      have hi := (attained u (true, s)).2 ⟨z, hz, rfl⟩
      have lo := (attained u (false, s)).2 ⟨z, hz, rfl⟩
      change z s ≤ _ at hi
      change -z s ≤ _ at lo
      linarith [he s]
    exact (fixed r ((mem_region u r).2 hr)).trans (fixed p hp).symm

/-- **Feasible margins for joint-profile events.** For a finite rational-payoff game, let $U$
be an allowed set of joint profiles and $F$ a finite list without repetitions of events, each
an explicit finite set of joint profiles. A margin is a real number in $[0,1]$. The LP chooses
one distribution satisfying the obedience constraints, sets its probabilities off $U$ to zero,
and requires the mass of every event in $F$ to be at least that margin. Its objective is to
maximize the margin; the cap of one applies also when $F$ is empty.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §§4.2.4 and 4.6, Theorem 4.6.1, p. 114. The common-margin
program for simultaneous restrictions on profile events is proved here. -/
def margins (U : Finset ((i : ι) → S i)) (F : Finset (Finset ((i : ι) → S i))) : Set ℝ :=
  {t | ∃ p ∈ region u, (∀ s ∉ U, p s = 0) ∧ t ∈ Set.Icc 0 1 ∧ ∀ e ∈ F, t ≤ ∑ s ∈ e, p s}

private theorem compact_margins (U : Finset ((i : ι) → S i))
    (F : Finset (Finset ((i : ι) → S i))) : IsCompact (margins u U F) := by
  let D : Set ((((i : ι) → S i) → ℝ) × ℝ) :=
    {z | (∀ s ∉ U, z.1 s = 0) ∧ ∀ e ∈ F, z.2 ≤ ∑ s ∈ e, z.1 s}
  have hd : IsClosed D := by
    simp only [D, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_eq
      ((continuous_apply s).comp continuous_fst) continuous_const).inter
      (isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le continuous_snd
        (continuous_finsetSum e fun s _ => (continuous_apply s).comp continuous_fst))
  have eqn : margins u U F = Prod.snd '' (((region u) ×ˢ Set.Icc (0 : ℝ) 1) ∩ D) := by
    ext t
    constructor
    · rintro ⟨p, hp, hz, ht, he⟩
      exact ⟨(p,t), ⟨⟨hp, ht⟩, hz, he⟩, rfl⟩
    · rintro ⟨⟨p,t⟩, ⟨⟨hp, ht⟩, hz, he⟩, rfl⟩
      exact ⟨p, hp, hz, ht, he⟩
  rw [eqn]
  exact (((region_compact u).prod isCompact_Icc).inter_right hd).image continuous_snd

/-- **One LP tests simultaneous support requirements.** For finite players and finite action
sets with an explicit rational utility table, fix allowed joint profiles $U$ and a finite family
$F$ of joint-profile events. Some correlated equilibrium of the cost table $-u$ assigns zero
to profiles outside $U$ and positive mass to every event in $F$ exactly when the following LP
has a positive optimum. Keep the same obedience and zero-coordinate constraints, and maximize
$t$ subject to $0≤t≤1$ and $t≤\sum_{s\in e}p(s)$ for each $e∈F$. Singleton events test
individual profiles; all profiles recommending a given action form the event for that action.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §§4.2.4 and 4.6, Theorem 4.6.1, p. 114. This one-query
reduction for simultaneous event inclusion and support containment is proved here. -/
theorem support_margin_test (U : Finset ((i : ι) → S i)) (F : Finset (Finset ((i : ι) → S i))) :
    (∃ p, IsCorrelatedEq cost p 0 ∧ (∀ s ∉ U, p s = 0) ∧ ∀ e ∈ F, 0 < ∑ s ∈ e, p s) ↔
      ∃ t, IsGreatest (margins u U F) t ∧ 0 < t := by
  classical
  constructor
  · rintro ⟨p, hp, hz, hpos⟩
    let B := insert 1 (F.image (fun e => ∑ s ∈ e, p s))
    have h1 : (1 : ℝ) ∈ B := mem_insert_self ..
    let z := B.min' ⟨1, h1⟩
    have h0 : 0 < z := by
      apply (lt_min'_iff ..).2
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · norm_num
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact hpos e he
    have hm : z ∈ margins u U F := ⟨p, (mem_region u p).2 hp, hz, ⟨h0.le, min'_le _ _ h1⟩,
      fun e he => min'_le B _ (mem_insert_of_mem (mem_image_of_mem _ he))⟩
    have hg := (compact_margins u U F).isGreatest_sSup ⟨z, hm⟩
    exact ⟨_, hg, h0.trans_le (hg.2 hm)⟩
  · rintro ⟨t, ht, hpos⟩
    obtain ⟨p, hp, hz, -, he⟩ := ht.1
    exact ⟨p, (mem_region u p).1 hp, hz, fun e h => hpos.trans_le (he e h)⟩

/-- **Support between two prescribed profile sets.** In a finite game given by rational utilities
$u$, let $L$ and $U$ be finite sets of joint profiles. There exists an exact correlated
equilibrium for costs $-u$ with support containing $L$ and contained in $U$ exactly when one LP
has a positive maximum: maximize $t∈[0,1]$ over correlated distributions $p$ that vanish off $U$,
with $t≤p(s)$ for every $s∈L$. Support means the profiles given nonzero probability. Neither
$L⊆U$ nor nonemptiness of the sets is assumed.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, Theorem 4.6.1, p. 114. This combined test on
joint-profile support is proved here. -/
theorem profile_support_test (L U : Finset ((i : ι) → S i)) :
    (∃ p, IsCorrelatedEq cost p 0 ∧ (L : Set _) ⊆ Function.support p ∧
      Function.support p ⊆ (U : Set _)) ↔
      ∃ t, IsGreatest (margins u U (L.image fun s => {s})) t ∧ 0 < t := by
  rw [← support_margin_test]
  constructor
  · rintro ⟨p, hp, hlo, hup⟩
    refine ⟨p, hp, fun s hs => not_not.mp (fun hn => hs (hup hn)), ?_⟩
    rintro _ he
    obtain ⟨s, hs, rfl⟩ := mem_image.mp he
    simpa using (hp.1.1 s).lt_of_ne' (hlo hs)
  · rintro ⟨p, hp, hz, he⟩
    refine ⟨p, hp, fun s hs => ?_, fun s h => ?_⟩
    · have hpos := he {s} (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      exact (show 0 < p s by simpa using hpos).ne'
    · by_contra hn
      exact h (hz s hn)

omit [DecidableEq ι] [∀ i, DecidableEq (S i)] in
/-- **Number of obedience rows.** With finitely many players and nonempty finite action sets,
write $N$ for the number of joint profiles. The row indices $(i,a,b)$ in the coordinate and
margin LPs range over each player $i$ and ordered pairs of their actions, including equal
actions. Their count is the sum of the squared action counts, at most the player count times
$N^2$. This counts obedience rows, not normalization, sign, or support constraints.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.6, equation (4.52) and Theorem 4.6.1, p. 114.
The bound in terms of explicit profile count is proved here. -/
theorem obedience_row_count [∀ i, Nonempty (S i)] [DecidableEq ι] :
    Fintype.card (Σ i, S i × S i) = ∑ i, (Fintype.card (S i))^2 ∧
    Fintype.card (Σ i, S i × S i) ≤ Fintype.card ι * (Fintype.card ((i : ι) → S i))^2 := by
  classical
  have hrow : Fintype.card (Σ i, S i × S i) = ∑ i, (Fintype.card (S i))^2 := by
    simp [Fintype.card_sigma, Fintype.card_prod, pow_two]
  refine ⟨hrow, ?_⟩
  rw [hrow]
  let s : (i : ι) → S i := fun _ => Classical.choice inferInstance
  have h (i : ι) : Fintype.card (S i) ≤ Fintype.card ((i : ι) → S i) :=
    Fintype.card_le_of_injective (Function.update s i) (fun a b hab => by
      simpa using congrFun hab i)
  calc ∑ i, (Fintype.card (S i))^2 ≤ ∑ _ : ι, (Fintype.card ((i : ι) → S i))^2 :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) 2
    _ = _ := by simp

end MathlibExt.GameTheory.CorrelatedEquilibrium.LPTests
