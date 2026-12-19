/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Preference strengths and cyclic ballot blocks under instant runoff

The two questions here concern a change of rankings with fixed signed gaps and deletion of
complete rotation blocks. An elimination order lists the first loser first and the winner last;
it is not used as the full social ranking. Actual restricted counts and strict eliminations
certify the winners without choosing a particular tie priority.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, and Appendix D, p. 356. The sketch
supplies the preference-strength example; §13.6, p. 221, states both failures. The printed
cycle percentages in the sketch do not reverse the
winner. The tally check, corrected example and separate single-block witness are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.RunoffStrengthCycles

open Finset

/-- **First surviving choice count.**
On $n$ labeled candidates, a ballot bijectively assigns distinct positions, zero being best.
For a finite list of ballots and a surviving slate, count the ballots putting candidate $a$
ahead of all other survivors. A name outside the slate receives zero. Repeated ballots count
with their full multiplicity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, describes instant runoff. Exercise 13.4,
p. 231, asks about the rule; this restricted count is defined here. -/
def tally {n : ℕ} (P : List (Equiv.Perm (Fin n))) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  P.countP fun r => decide (a ∈ S ∧ ∀ b ∈ S, r a ≤ r b)

/-- **Legal and strictly forced runoff orders.**
For finite strict ballots on $n$ candidates and a surviving slate, a complete elimination list
removes one current plurality minimum at each step and terminates at the empty slate. Its last
entry records the winner. In strict mode each removed candidate must have fewer votes than
every other survivor; in weak mode equal minima may be removed in any order allowed by the
recounts. The singleton step records the sole survivor in either mode.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, gives the rule used in Exercise 13.4,
p. 231. The certificate format and handling of elimination ties are defined here. -/
def valid {n : ℕ} (strict : Bool) (P : List (Equiv.Perm (Fin n))) (S : Finset (Fin n)) :
    List (Fin n) → Bool
  | [] => decide (S = ∅)
  | a :: t => decide (a ∈ S ∧ ∀ b ∈ S, b ≠ a →
      if strict then tally P S a < tally P S b else tally P S a ≤ tally P S b) &&
      valid strict P (S.erase a) t

/-- **Strict eliminations determine the result for every tie convention.**
If an elimination list on a finite slate with strict ranked ballots removes a unique minimum
at every step, it is the only complete legal elimination list for this election. Thus a
winner certified this way is independent of any tie priority, including in the final contest.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, asks about instant runoff. This
uniqueness fact for the restricted-ballot certificates is proved here. -/
theorem forced_iff {n : ℕ} {P : List (Equiv.Perm (Fin n))} {S : Finset (Fin n)}
    {l : List (Fin n)} (h : valid true P S l) (t : List (Fin n)) : valid false P S t ↔ t = l := by
  induction l generalizing S t with
  | nil => cases t <;> simp_all [valid]
  | cons a l ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, ite_true] at h
    obtain ⟨⟨ha, low⟩, tail⟩ := h
    cases t with
    | nil => simp [valid, Finset.ne_empty_of_mem ha]
    | cons b t =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false,
        List.cons.injEq]
      constructor
      · rintro ⟨⟨hb, weak⟩, rest⟩
        have e : b = a := by by_contra ne; exact (low b hb ne).not_ge (weak a ha (Ne.symm ne))
        subst b; exact ⟨rfl, (ih tail t).mp rest⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨ha, fun x hx hne => (low x hx hne).le⟩, (ih tail _).mpr rfl⟩

/-- **The signed rank gap.**
In a strict ballot on a finite labeled slate, the strength for $a$ over $b$ is the position
of $b$ minus the position of $a$, as an integer. It is positive when $a$ is higher, negative
when $b$ is higher, and zero for a candidate compared with itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5(4), p. 220, defines the signed distance for the
comparison asked about in Exercise 13.4, p. 231. This uses zero-based rank positions. -/
def gap {n : ℕ} (a b : Fin n) (r : Equiv.Perm (Fin n)) : ℤ := (r b).val - ((r a).val : ℤ)

/-- **Identical signed gaps can reverse the two winning names.**
Consider five ballots on $A,B,C$: two $ABC$, two $CBA$ and one $BAC$, listed best first.
Change just the middle two to $BAC$. Each voter's signed gap for $A$ over $B$ is unchanged:
in ballot order the gaps are $1,1,-1,-1,-1$. On the original profile $B$ is eliminated and
$A$ beats $C$ by three votes to two. On the new profile $C$ is eliminated and $B$ beats $A$
by three votes to two. Both winners are strict, hence their social comparison flips for any
complete social rankings placing each winner first.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, asks for the failure; Appendix D,
p. 356, supplies the 40/40/20 profile and the move of $C$ on the second group of ballots.
The five-ballot representation, gap vector, strict eliminations and margins are checked here. -/
theorem unchanged_gaps :
    let abc := Equiv.refl (Fin 3)
    let cba := Equiv.swap (0 : Fin 3) 2
    let bac := Equiv.swap (0 : Fin 3) 1
    let P := [abc, abc, cba, cba, bac]
    let Q := [abc, abc, bac, bac, bac]
    P.map (gap 0 1) = [1, 1, -1, -1, -1] ∧ Q.map (gap 0 1) = P.map (gap 0 1) ∧
    valid true P univ [1, 2, 0] ∧ valid true Q univ [2, 0, 1] ∧
    (tally P {0, 2} 0, tally P {0, 2} 2) = (3, 2) ∧
    (tally Q {0, 1} 1, tally Q {0, 1} 0) = (3, 2) := by decide

/-- **No ranking respecting strict runoff winners can preserve all signed pair strengths.**
On three candidates, let a deterministic social ranking assign strict positions to all names
on each finite profile. Suppose it places the winner first whenever all runoff eliminations
are strict. It cannot always preserve the relative social order of $A$ and $B$ between two
profiles whose voter-by-voter integer gaps for $A$ over $B$ agree. No condition on how it ranks
the other names or handles elimination ties is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, states the failure and Appendix D, p. 356,
supplies the profile change requested by Exercise 13.4, p. 231. The implication for every
strict ranking extending the forced winners is proved here. -/
theorem ranking_fails_gap (R : List (Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3))
    (top : ∀ P t a, valid true P univ (t ++ [a]) → R P a = 0) :
    ¬ ∀ P Q, P.map (gap 0 1) = Q.map (gap 0 1) → (R P 0 < R P 1 ↔ R Q 0 < R Q 1) := by
  let abc := Equiv.refl (Fin 3); let cba := Equiv.swap (0 : Fin 3) 2
  let bac := Equiv.swap (0 : Fin 3) 1
  let P := [abc, abc, cba, cba, bac]; let Q := [abc, abc, bac, bac, bac]
  obtain ⟨_, eq, old, new, _, _⟩ := unchanged_gaps
  have za : R P 0 = 0 := top P [1, 2] 0 old
  have zb : R Q 1 = 0 := top Q [2, 0] 1 new
  have nz : R P 1 ≠ 0 := fun he =>
    (by decide : (1 : Fin 3) ≠ 0) ((R P).injective (he.trans za.symm))
  intro h
  have lt := (h P Q eq.symm).mp (by rw [za]; exact Fin.pos_iff_ne_zero.mpr nz)
  rw [zb] at lt; exact (not_lt_of_ge (Fin.zero_le _)) lt

/-- **One complete block of cyclic rankings.**
For a positive natural $n$, number the candidates and positions from zero through $n-1$.
For each residue $j$ use one ballot assigning candidate $a$ position $a+j$ modulo $n$. The
resulting list has one ballot of each cyclic shift, not $n$ copies of the same ballot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5(5), pp. 220–221, describes cancellation of cyclic
rankings. This indexing of a full-slate block for Exercise 13.4, p. 231, is defined here. -/
def cycle (n : ℕ) [NeZero n] : List (Equiv.Perm (Fin n)) := List.ofFn fun j => Equiv.addRight j

/-- **Adding complete rotation blocks to a profile.**
Given a finite strict-ballot profile on $n>0$ candidates and a natural $t$, append $t$ copies
of the full $n$-ballot rotation block. The original ballots are unmodified, so removing just
the appended blocks gives back exactly the original electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, asks about cancellation; Appendix D,
p. 356, discusses deleting a balanced cyclic part. The iterated block operation is defined here. -/
def addBlocks {n : ℕ} [NeZero n] (P : List (Equiv.Perm (Fin n))) : ℕ → List (Equiv.Perm (Fin n))
  | 0 => P
  | t + 1 => addBlocks P t ++ cycle n

private lemma tally_add {n : ℕ} (P Q : List (Equiv.Perm (Fin n))) (S : Finset (Fin n))
    (a : Fin n) : tally (P ++ Q) S a = tally P S a + tally Q S a := List.countP_append

/-- **A three-ballot cycle preserves first-round gaps but shifts a runoff margin.**
For three labels $A,B,C$ append $t$ complete $ABC,BCA,CAB$ blocks to any finite profile of
strict ballots. Each full-slate first-place total goes up by $t$. On the restricted pair $A,B$,
$A$ gains $2t$ votes and $B$ gains $t$. Thus the signed final margin for $A$ against $B$ gains
$t$ even though the set of lowest first-place scorers does not change. In particular an initially
strict $B$ lead of less than $t$ votes in that pair becomes a strict $A$ lead.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, and Appendix D, p. 356, discuss
cancellation failure. The general three-candidate count identities are proved here. -/
theorem cycle_increments (P : List (Equiv.Perm (Fin 3))) (t : ℕ) :
    (∀ a, tally (addBlocks P t) univ a = tally P univ a + t) ∧
    tally (addBlocks P t) {0, 1} 0 = tally P {0, 1} 0 + 2 * t ∧
    tally (addBlocks P t) {0, 1} 1 = tally P {0, 1} 1 + t := by
  have first : ∀ a, tally (cycle 3) univ a = 1 := by decide
  have a : tally (cycle 3) {0, 1} 0 = 2 := by decide
  have b : tally (cycle 3) {0, 1} 1 = 1 := by decide
  induction t with
  | zero => simp [addBlocks]
  | succ t ih =>
    simp only [addBlocks, tally_add, first, a, b, ih.1, ih.2.1, ih.2.2]
    constructor <;> first | intro j; omega | constructor <;> omega

/-- **The strict winner-switch interval for three-candidate cycles.**
For any finite list of strict ballots on $A,B,C$, suppose $C$ has fewer first places than
either rival. Let $a,b$ be the original votes for $A,B$ after $C$ is removed and let $t$ be
a natural number. Adding $t$ blocks of all three rotations of $ABC$ changes a strict $B$ win
to a strict $A$ win exactly when $a<b<a+t$. If $b=a+t$, the new final is tied, not a strict
reversal. The elimination of $C$ is strict both before and after the addition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, asks for failure of cancellation;
Appendix D, p. 356, proposes removing a cyclic subprofile. The sharp interval is derived here. -/
theorem switch_iff (P : List (Equiv.Perm (Fin 3))) (t : ℕ)
    (hA : tally P univ 2 < tally P univ 0) (hB : tally P univ 2 < tally P univ 1) :
    (valid true P univ [2, 0, 1] ∧ valid true (addBlocks P t) univ [2, 1, 0]) ↔
      tally P {0, 1} 0 < tally P {0, 1} 1 ∧ tally P {0, 1} 1 < tally P {0, 1} 0 + t := by
  obtain ⟨fst, a, b⟩ := cycle_increments P t
  have e : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have clean : (({0, 1} : Finset (Fin 3)).erase 1).erase 0 = ∅ := by decide
  simp [valid, Fin.forall_fin_succ, e, clean, fst, a, b, hA, hB]; omega

/-- **A corrected twenty-ballot cycle counterexample.**
Start with two $ABC$ and three $BCA$ ballots. Add five full rotation blocks, producing counts
$7,8,5$ for $ABC,BCA,CAB$. In both elections $C$ is strictly last in the first round. Without
the blocks $B$ defeats $A$ by three to two, whereas with them $A$ defeats $B$ by twelve to
eight. Removing just the blocks therefore changes the winner without a tied decision at either
endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231. Appendix D, p. 356, prints 40/35/25;
those shares give $A$ both before and after deletion. The corrected 35/40/25 shares and both
endpoint tallies are verified here. -/
theorem corrected_cancellation :
    let P := List.replicate 2 (Equiv.refl (Fin 3)) ++ List.replicate 3 (Equiv.addRight (2 : Fin 3))
    let Q := addBlocks P 5
    valid true P univ [2, 0, 1] ∧ valid true Q univ [2, 1, 0] ∧
      (tally P {0, 1} 0, tally P {0, 1} 1) = (2, 3) ∧
      (tally Q {0, 1} 0, tally Q {0, 1} 1) = (12, 8) := by decide

/-- **One rotation block suffices to change a tie-free instant-runoff winner.**
Take seven strict ballots on $A,B,C,D$: three $CDAB$, three $DABC$, and one $ADCB$. Compare
this profile with the same ballots plus all four rotations of $ABCD$, one of each. In both
profiles $B$ and then $A$ are the unique minima eliminated first. The original final elects
$D$ by four votes to three; with the single block $C$ wins by six to five. No tie-breaking
rule can restore cancellation for these two profiles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.4, p. 231, asks for a cancellation failure;
Appendix D, p. 356, suggests three-candidate rotations. The four-candidate profiles, single
block, margins and tie-independent winners are constructed and proved here. -/
theorem single_block_failure :
    let P := List.replicate 3 (Equiv.addRight (2 : Fin 4)) ++
      List.replicate 3 (Equiv.addRight (1 : Fin 4)) ++ [Equiv.swap (1 : Fin 4) 3]
    let Q := addBlocks P 1
    valid true P univ [1, 0, 2, 3] ∧ valid true Q univ [1, 0, 3, 2] ∧
      (tally P {2, 3} 2, tally P {2, 3} 3) = (3, 4) ∧
      (tally Q {2, 3} 2, tally Q {2, 3} 3) = (6, 5) := by decide

/-- **Instant runoff does not cancel a single full rotation block.**
For four labeled candidates, no deterministic winner function agreeing with every strictly
forced instant-runoff outcome can be invariant on all finite strict-ballot profiles under
adding one copy of each rotation of $ABCD$. This holds for every way of resolving ties, as
no decision determining either winner in the counterexample is tied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, states the failure asked about in
Exercise 13.4, p. 231. This four-candidate, single-block consequence is proved here. -/
theorem not_single_block_invariant (F : List (Equiv.Perm (Fin 4)) → Fin 4)
    (forced : ∀ P t a, valid true P univ (t ++ [a]) → F P = a) :
    ¬ ∀ P, F (addBlocks P 1) = F P := by
  let P := List.replicate 3 (Equiv.addRight (2 : Fin 4)) ++
    List.replicate 3 (Equiv.addRight (1 : Fin 4)) ++ [Equiv.swap (1 : Fin 4) 3]
  obtain ⟨old, new, _, _⟩ := single_block_failure
  have h₁ := forced P [1, 0, 2] 3 old
  have h₂ := forced (addBlocks P 1) [1, 0, 3] 2 new
  intro cancel; exact (by decide : (2 : Fin 4) ≠ 3) (h₂.symm.trans ((cancel P).trans h₁))

end MathlibExt.GameTheory.SocialChoice.RunoffStrengthCycles
