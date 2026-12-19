/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.GameTheory.SocialChoice.InstantRunoff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# When the Condorcet winner misses a two-round runoff

The first round counts first places. An outright majority wins immediately; otherwise two
plurality leaders contest a majority final. In the three-name case, excluding a strict
pairwise winner from this final can be studied exactly in the six ballot multiplicities.

The last section turns the six counts into a profile of strict ballots (`profile`) and proves
that they give the shared first-place counts, strict pairwise majorities and possible
instant-runoff winners on the full three-candidate slate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 13.1.2, p. 217, and Exercise 13.1, p. 231.
The exercise asks for an example, not a characterization. Section 13.6, p. 221, notes the
three-candidate agreement with instant runoff and shows a related example in Figure 13.9.
The count criteria and sharp electorate-size bounds below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.TwoRoundRunoff

/-- **Three-candidate rank patterns.**
Index strict ballots by $ABC,ACB,BAC,BCA,CAB,CBA$ in that order, best name first. Entries
for the three labeled candidates are their positions, zero for the top of each ballot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks about a runoff example.
This six-pattern representation is defined here. -/
def position : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]]

/-- **Coverage of all strict ballots.**
Every one of the six rows is a permutation of three positions, and every strict ranking on
the three labels, represented by a bijection to positions, is represented by exactly one row.
Consequently an arbitrary finite anonymous electorate is described by six nonnegative counts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for one example. Coverage
of all strict profiles by this particular indexing is verified here. -/
theorem patterns_complete : (∀ i, Function.Bijective (position i)) ∧
    ∀ r : Equiv.Perm (Fin 3), ∃! i, ∀ a, position i a = r a := by
  have inj : ∀ i a b, position i a = position i b → a = b := by decide
  have bij (i) := Finite.injective_iff_bijective.mp (inj i)
  let e := fun i => Equiv.ofBijective (position i) (bij i)
  have rows : ∀ i j, (∀ a, position i a = position j a) → i = j := by decide
  have ie : Function.Injective e := fun i j h => rows i j (fun c => Equiv.congr_fun h c)
  have sur := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨ie, by rw [Fintype.card_perm]; decide⟩
  refine ⟨bij, fun r => ?_⟩; obtain ⟨i, rfl⟩ := sur.2 r
  exact ⟨i, fun _ => rfl, fun j h => rows j i h⟩

/-- **The two counts used in a runoff.**
For a finite anonymous strict profile on $A,B,C$, represented by the six natural multiplicities
in the order $ABC,ACB,BAC,BCA,CAB,CBA$, count first places of $a$ when no opponent is specified.
With opponent $b$, count the ballots ranking $a$ higher than $b$. These are counts of voters,
not counts of distinct ballot types.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 13.1.2, p. 217, describes the two-round rule.
These count formulas for Exercise 13.1, p. 231, are defined here. -/
def votes (p : Fin 6 → ℕ) (a : Fin 3) (opponent : Option (Fin 3)) : ℕ :=
  match opponent with
  | none => ∑ i, if position i a = 0 then p i else 0
  | some b => ∑ i, if position i a < position i b then p i else 0

/-- **Possible winners of ordinary two-round plurality runoff.**
For six natural strict-ballot counts on three candidates, an outright majority of all first
places elects a candidate at once. If there is no such majority, retain two distinct candidates
each with at least as many first places as the excluded candidate. Either finalist may win
with at least as many head-to-head votes as the other. Thus ties at the qualification cutoff
or in the final may be resolved either way; a strict majority means more than half.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 13.1.2, p. 217, specifies the majority shortcut
and top-two runoff. Exercise 13.1, p. 231, asks for a loser example. The explicit tie
correspondence is defined here. -/
def Wins (p : Fin 6 → ℕ) (a : Fin 3) : Prop :=
  (∑ i, p i) < 2 * votes p a none ∨ ((∀ i, 2 * votes p i none ≤ ∑ j, p j) ∧
    ∃ b, b ≠ a ∧ (∀ d, d ≠ a → d ≠ b → votes p d none ≤ votes p a none ∧
      votes p d none ≤ votes p b none) ∧ votes p b (some a) ≤ votes p a (some b))

/-- **Strict pairwise winner.**
For a finite anonymous strict profile on three candidates, a candidate is a Condorcet winner
when it has strictly more support than each rival in their one-on-one contest. A tied pair
does not count as a win.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5, p. 220, gives the winner criterion. This count
predicate is used for the stronger example proved here for Exercise 13.1, p. 231. -/
def Champion (p : Fin 6 → ℕ) (a : Fin 3) : Prop :=
  ∀ b, b ≠ a → votes p b (some a) < votes p a (some b)

private lemma firsts (p : Fin 6 → ℕ) : (fun a => votes p a none) =
    ![p 0 + p 1, p 2 + p 3, p 4 + p 5] := by
  funext a; fin_cases a <;> simp [votes, position, Fin.sum_univ_succ]

private lemma pairs (p : Fin 6 → ℕ) : (fun a b => votes p a (some b)) =
    ![![0, p 0 + p 1 + p 4, p 0 + p 1 + p 2],
      ![p 2 + p 3 + p 5, 0, p 0 + p 2 + p 3],
      ![p 3 + p 4 + p 5, p 1 + p 4 + p 5, 0]] := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [votes, position, Fin.sum_univ_succ] <;> omega

private lemma first_apply (p : Fin 6 → ℕ) (a : Fin 3) : votes p a none =
    ![p 0 + p 1, p 2 + p 3, p 4 + p 5] a := congrFun (firsts p) a
private lemma pair_apply (p : Fin 6 → ℕ) (a b : Fin 3) : votes p a (some b) =
    ![![0, p 0 + p 1 + p 4, p 0 + p 1 + p 2], ![p 2 + p 3 + p 5, 0, p 0 + p 2 + p 3],
      ![p 3 + p 4 + p 5, p 1 + p 4 + p 5, 0]] a b := congrFun (congrFun (pairs p) a) b

/-- **Exact cutoff for excluding a strict Condorcet winner.**
In any three-candidate strict profile with $C$ beating $A$ and $B$ head to head, $C$ is
excluded under every tie resolution exactly when its first-place count is strictly below
both rivals' counts. Some permitted outcome excludes $C$ exactly when its count is weakly
below both. A tie for the lowest count permits exclusion but cannot force it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for a runoff example. The
necessary and sufficient cutoff conditions with arbitrary ties are proved here. -/
theorem champion_cutoff (p : Fin 6 → ℕ) (h : Champion p 2) :
    (¬ Wins p 2 ↔ votes p 2 none < votes p 0 none ∧ votes p 2 none < votes p 1 none) ∧
    ((∃ w, w ≠ 2 ∧ Wins p w) ↔
      votes p 2 none ≤ votes p 0 none ∧ votes p 2 none ≤ votes p 1 none) := by
  simp [Champion, Fin.forall_fin_succ, pair_apply] at h
  simp [Wins, Fin.exists_fin_succ, Fin.forall_fin_succ, first_apply, pair_apply, Fin.sum_univ_succ]
  omega

/-- **Finalists and winners after forced exclusion.**
On three strict-ranked candidates, suppose $C$ beats both rivals in pairwise voting but has
fewer first-place votes than either. No majority shortcut or first-round tie resolution can
select $C$. The possible winners are precisely the winners of the $A,B$ final: $A$ alone if
it has more pairwise votes, $B$ alone if it has more, and both are possible on a tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for an example of a pairwise
loss by the elected candidate. The entire correspondence under these hypotheses is proved here. -/
theorem winners_after_cutoff (p : Fin 6 → ℕ) (hc : Champion p 2)
    (ha : votes p 2 none < votes p 0 none) (hb : votes p 2 none < votes p 1 none) :
    (Wins p 0 ↔ votes p 1 (some 0) ≤ votes p 0 (some 1)) ∧
    (Wins p 1 ↔ votes p 0 (some 1) ≤ votes p 1 (some 0)) ∧ ¬ Wins p 2 := by
  have out := (champion_cutoff p hc).1.mpr ⟨ha, hb⟩
  refine ⟨?_, ?_, out⟩ <;>
    simp [Champion, Fin.forall_fin_succ, first_apply, pair_apply] at ha hb hc <;>
    simp [Wins, Fin.exists_fin_succ, Fin.forall_fin_succ, first_apply, pair_apply,
      Fin.sum_univ_succ] <;> omega

/-- **Six-pattern criterion for a strict final and forced exclusion.**
Let $(u,v,w,s,t,h)$ count the ballots $ABC,ACB,BAC,BCA,CAB,CBA$, respectively. Put
$x=u+v$, $y=w+s$, $z=t+h$. Candidate $C$ is a strict pairwise winner who cannot advance,
and $A$ strictly beats $B$ in the final, exactly when $z<x$, $z<y$, $x+w<s+z$, $u+y<v+z$
and $y+h<x+t$. In that case the only possible election winner is $A$. This distinguishes
the head-to-head tests from the three plurality counts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for one example, and Figure
13.9, p. 221, illustrates exclusion in the three-candidate case. This classification of all
six ballot multiplicities with the given labels is proved here. -/
theorem pattern_iff (p : Fin 6 → ℕ) :
    let x := p 0 + p 1; let y := p 2 + p 3; let z := p 4 + p 5
    (Champion p 2 ∧ ¬ Wins p 2 ∧ votes p 1 (some 0) < votes p 0 (some 1)) ↔
      z < x ∧ z < y ∧ x + p 2 < p 3 + z ∧ p 0 + y < p 1 + z ∧ y + p 5 < x + p 4 := by
  dsimp only
  by_cases hc : Champion p 2
  · rw [and_iff_right hc, (champion_cutoff p hc).1]
    simp [Champion, Fin.forall_fin_succ, pair_apply] at hc
    simp [first_apply, pair_apply]; omega
  · simp [Champion, Fin.forall_fin_succ, pair_apply] at *; omega

/-- **Which first-place totals admit the failure?**
Fix natural first-place counts $x\ge y\ge z$ for $A,B,C$. There exists a strict-ballot profile
with these totals in which $C$ beats both rivals and $A$ wins a permitted runoff by strictly
beating $B$ exactly when $x<y+z$. At $y=z$ an admission tie can be resolved to leave $C$ out;
at $y>z$ its exclusion is forced. No electorate size is fixed in advance: the number of voters
is $x+y+z$, so not every size admits the failure (with four voters, $x \ge 2$ forces
$x \ge y+z$).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for an example; the
realizability criterion for prescribed first-place totals and its construction are proved here. -/
theorem totals_realizable_iff (x y z : ℕ) (hxy : y ≤ x) (hyz : z ≤ y) :
    (∃ p : Fin 6 → ℕ, votes p 0 none = x ∧ votes p 1 none = y ∧ votes p 2 none = z ∧
      Champion p 2 ∧ Wins p 0 ∧ votes p 1 (some 0) < votes p 0 (some 1)) ↔ x < y + z := by
  constructor
  · rintro ⟨p, ha, hb, hc, ch, _, _⟩
    have beats := ch 0 (by decide)
    simp [first_apply] at ha hb hc; simp [pair_apply] at beats; omega
  · intro h
    let p : Fin 6 → ℕ := ![0, x, 0, y, z, 0]
    refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [p, first_apply]
    · simp [p, first_apply]
    · simp [p, first_apply]
    · simp [p, Champion, Fin.forall_fin_succ, pair_apply]; omega
    · right; refine ⟨?_, 1, by decide, ?_, ?_⟩
      · simp [p, first_apply, Fin.forall_fin_succ, Fin.sum_univ_succ]; omega
      · simp [p, first_apply, Fin.forall_fin_succ]; omega
      · simp [p, pair_apply]; omega
    · simp [p, pair_apply]; omega

/-- **Electorate lower bounds in the three cutoff regimes.**
Suppose three candidates have natural first-place counts $x\ge y\ge z$ and the third is a
strict Condorcet winner. Then there are at least three voters. If $y>z$, at least five are needed;
if also $x>y$, at least nine are needed. This theorem states only these lower bounds; profiles
attaining them, with first-place totals $(1,1,1)$, $(2,2,1)$ and $(4,3,2)$, are separate
witnesses (`nine_voters` for the last).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, does not ask for minimality.
These lower bounds under the stated tie assumptions are proved here. -/
theorem electorate_bounds (p : Fin 6 → ℕ) (hxy : votes p 1 none ≤ votes p 0 none)
    (hyz : votes p 2 none ≤ votes p 1 none) (ch : Champion p 2) :
    let x := votes p 0 none; let y := votes p 1 none; let z := votes p 2 none
    3 ≤ ∑ i, p i ∧ (z < y → 5 ≤ ∑ i, p i) ∧ (z < y → y < x → 9 ≤ ∑ i, p i) := by
  dsimp only
  have req := ch 0 (by decide)
  simp [pair_apply] at req; simp [first_apply] at hxy hyz
  simp [first_apply, Fin.sum_univ_succ]; omega

/-- **All nine-voter profiles at the strictly ordered minimum.**
Label candidates so that $A,B,C$ have strictly decreasing first-place totals, on exactly
nine strict ballots. Then $C$ beats both rivals and $A$ wins a strict final over $B$ exactly
when the totals are $(4,3,2)$, no ballot is $BAC$, at most one is $ABC$, and at least one is
$CAB$. These conditions leave four anonymous profiles in the six-pattern representation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, requests an example. This
classification at the minimum electorate size for distinct totals is derived here. -/
theorem at_minimum (p : Fin 6 → ℕ) (hn : ∑ i, p i = 9)
    (hxy : votes p 1 none < votes p 0 none) (hyz : votes p 2 none < votes p 1 none) :
    (Champion p 2 ∧ ¬ Wins p 2 ∧ votes p 1 (some 0) < votes p 0 (some 1)) ↔
      votes p 0 none = 4 ∧ votes p 1 none = 3 ∧ votes p 2 none = 2 ∧
      p 2 = 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 4 := by
  have h := pattern_iff p; dsimp only at h
  rw [h]; simp [first_apply] at hxy hyz ⊢
  simp [Fin.sum_univ_succ] at hn; omega

/-- **Nine voters with all three first-place totals different.**
Use four ballots $ACB$, three $BCA$ and two $CAB$, with best name first. First-place counts
are $(4,3,2)$, so no one has an outright majority and $C$ misses the runoff. Candidate $C$
beats $A$ by $5$ to $4$ and $B$ by $6$ to $3$; $A$ beats $B$ by $6$ to $3$ and is the only
possible winner. The example uses neither a qualification tie nor a tied pairwise vote.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks for a losing candidate who
beats the winner. This profile with distinct plurality totals and its exact counts are ours. -/
theorem nine_voters :
    let p : Fin 6 → ℕ := ![0, 4, 0, 3, 2, 0]
    (∀ a, votes p a none = ![4, 3, 2] a) ∧
    (∀ a b, votes p a (some b) = ![![0, 6, 4], ![3, 0, 3], ![5, 6, 0]] a b) ∧
    Champion p 2 ∧ ∀ a, Wins p a ↔ a = 0 := by
  unfold Champion Wins; decide

/-! ## Bridge to the shared voting definitions -/

open ArrowWanted CondorcetCycle

/-- **The voters behind six ballot counts.**
For six natural counts $p$, the voters are the pairs $(i,k)$ with $k<p_i$, so ballot pattern
$i$ has exactly $p_i$ voters. Voter $(i,k)$ prefers $a$ to $b$ exactly when $a$ has the smaller
entry in row $i$ of `position`; by `patterns_complete` this is a strict total order.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.1, p. 231, asks about a runoff example.
This profile is defined here. -/
def profile (p : Fin 6 → ℕ) : Profile (Fin 3) (Σ i : Fin 6, Fin (p i)) := fun v =>
  { lt := fun a b => position v.1 a < position v.1 b
    irrefl := fun _ => lt_irrefl _
    trans := fun h₁ h₂ => lt_trans h₁ h₂
    total := fun hne => lt_or_gt_of_ne fun h => hne ((patterns_complete.1 v.1).1 h) }

private lemma card_filter_fst (p : Fin 6 → ℕ) (Q : Fin 6 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun v : (Σ i : Fin 6, Fin (p i)) => Q v.1).card =
      ∑ i, if Q i then p i else 0 := by
  rw [Finset.card_filter, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Q i <;> simp [h]

/-- **First places in the six-count profile.**
For six natural counts $p$ and a candidate $a$, the instant-runoff first-place count of $a$ on
the full slate of `profile p` equals `votes p a none`.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, notes the three-candidate agreement with
instant runoff. This identity is proved here. -/
theorem firstVotes_profile (p : Fin 6 → ℕ) (a : Fin 3) :
    InstantRunoff.firstVotes (profile p) Finset.univ a = votes p a none := by
  have key : ∀ i : Fin 6, (a ∈ (Finset.univ : Finset (Fin 3)) ∧
      ∀ b ∈ (Finset.univ : Finset (Fin 3)), b ≠ a → position i a < position i b) ↔
      position i a = 0 := by
    revert a; decide
  classical
  unfold InstantRunoff.firstVotes votes
  rw [← card_filter_fst p (fun i => position i a = 0)]
  congr 1; ext v; simpa [profile] using key v.1

/-- **Pairwise supporters in the six-count profile.**
For six natural counts $p$ and candidates $a,b$, the number of voters of `profile p` who
strictly prefer $a$ to $b$ equals `votes p a (some b)`.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 13.1.2, p. 217, describes the two-round rule.
This identity is proved here. -/
theorem supporters_card_profile (p : Fin 6 → ℕ) (a b : Fin 3) :
    (supporters (profile p) a b).card = votes p a (some b) := by
  classical
  unfold supporters
  rw [votes, ← card_filter_fst p (fun i => position i a < position i b)]
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- **Pairwise majority in the six-count profile.**
For six natural counts $p$ and candidates $a,b$, $a$ beats $b$ by strict pairwise majority in
`profile p` exactly when twice `votes p a (some b)` exceeds the number of voters $\sum_i p_i$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5, p. 220, gives the winner criterion. This
identity is proved here. -/
theorem majorityPrefers_profile_iff (p : Fin 6 → ℕ) (a b : Fin 3) :
    MajorityPrefers (profile p) a b ↔ ∑ i, p i < 2 * votes p a (some b) := by
  rw [MajorityPrefers, supporters_card_profile, Fintype.card_sigma]
  simp

/-- **Strict pairwise winners are majority winners.**
For six natural counts $p$ and a candidate $a$, `Champion p a` holds exactly when $a$ beats each
other candidate by strict pairwise majority (`MajorityPrefers`) in `profile p`.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5, p. 220, gives the winner criterion. This
equivalence is proved here. -/
theorem champion_iff_majorityPrefers (p : Fin 6 → ℕ) (a : Fin 3) :
    Champion p a ↔ ∀ b, b ≠ a → MajorityPrefers (profile p) a b := by
  simp only [majorityPrefers_profile_iff, Champion]
  fin_cases a <;> simp [Fin.forall_fin_succ, pair_apply, Fin.sum_univ_succ] <;> omega

private lemma irv_univ_iff {I : Type*} [Fintype I] (P : Profile (Fin 3) I) (a : Fin 3) :
    InstantRunoff.Wins P Finset.univ a ↔ ∃ d b, d ≠ a ∧ d ≠ b ∧ a ≠ b ∧
      (∀ c, InstantRunoff.firstVotes P Finset.univ d ≤
        InstantRunoff.firstVotes P Finset.univ c) ∧
      ¬ MajorityPrefers P b a := by
  constructor
  · intro h
    generalize hS : (Finset.univ : Finset (Fin 3)) = S at h
    cases h with
    | sole => have := congrArg Finset.card hS; simp at this
    | final a' b hne _ =>
      have := congrArg Finset.card hS; rw [Finset.card_pair hne] at this; simp at this
    | drop hsize hb hle h =>
      subst hS
      rename_i d
      generalize hT : (Finset.univ : Finset (Fin 3)).erase d = T at h
      cases h with
      | sole => have := congrArg Finset.card hT; simp at this
      | final _ b hne hn =>
        have ha : a ∈ (Finset.univ : Finset (Fin 3)).erase d := by rw [hT]; simp
        have hb' : b ∈ (Finset.univ : Finset (Fin 3)).erase d := by rw [hT]; simp
        exact ⟨d, b, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb').symm, hne,
          fun c => hle c (Finset.mem_univ c), hn⟩
      | drop hsize' _ _ _ =>
        rw [← hT, Finset.card_erase_of_mem (Finset.mem_univ _)] at hsize'; simp at hsize'
  · rintro ⟨d, b, hda, hdb, hab, hle, hn⟩
    have key : ∀ d a b : Fin 3, d ≠ a → d ≠ b → a ≠ b →
        (Finset.univ : Finset (Fin 3)).erase d = {a, b} := by decide
    refine InstantRunoff.Wins.drop (by simp) (Finset.mem_univ d) (fun c _ => hle c) ?_
    rw [key d a b hda hdb hab]
    exact InstantRunoff.Wins.final a b hab hn

/-- **Two-round winners are instant-runoff winners.**
For six natural counts $p$ and a candidate $a$, `Wins p a` holds exactly when $a$ is a possible
instant-runoff winner (`InstantRunoff.Wins`) of `profile p` on the full three-candidate slate.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, notes the three-candidate agreement with
instant runoff. This equivalence, for every resolution of ties, is proved here. -/
theorem wins_iff_instantRunoff (p : Fin 6 → ℕ) (a : Fin 3) :
    Wins p a ↔ InstantRunoff.Wins (profile p) Finset.univ a := by
  rw [irv_univ_iff]
  simp only [firstVotes_profile, majorityPrefers_profile_iff, not_lt]
  fin_cases a <;>
    simp [Wins, Fin.exists_fin_succ, Fin.forall_fin_succ, first_apply, pair_apply,
      Fin.sum_univ_succ] <;> omega

end MathlibExt.GameTheory.SocialChoice.TwoRoundRunoff
