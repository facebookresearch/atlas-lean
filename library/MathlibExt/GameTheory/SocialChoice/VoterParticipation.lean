/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# One additional ballot: scoring rules and instant runoff

A profile is a multiset, so rearranging the voters does not change a tally. Smaller candidate
labels have higher priority in ties. A ranking assigns a position to each candidate, with
position zero best. Approval ballots are sets, not assertions of a complete ranking.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 229 and Exercise 13.6 on p. 231. The exercise
asks for three participation proofs and an instant-runoff failure. The proofs, tie convention
and explicit five-ballot example below are supplied here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.VoterParticipation

open Finset

/-- **Fixed-priority score winner.**
On any finite nonempty linearly ordered candidate set, select a candidate of greatest natural
score. Select the least candidate in the fixed order when several attain that score. In
particular an empty electorate with zero totals has a well-defined winner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.6, p. 231, asks about participation. The
same fixed tie priority before and after entry is a convention specified here. -/
def winner {C : Type*} [Fintype C] [LinearOrder C] [Nonempty C] (s : C → ℕ) : C :=
  (univ.filter fun a => ∀ c, s c ≤ s a).min' (by
    obtain ⟨a, _, ha⟩ := univ.exists_max_image s univ_nonempty
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, fun c => ha c (mem_univ _)⟩⟩)

private lemma win_spec {C : Type*} [Fintype C] [LinearOrder C] [Nonempty C] (s : C → ℕ) :
    (∀ a, s a ≤ s (winner s)) ∧ (∀ a, s a = s (winner s) → winner s ≤ a) := by
  have mem : winner s ∈ univ.filter (fun a => ∀ c, s c ≤ s a) := min'_mem ..
  have max := (mem_filter.mp mem).2
  exact ⟨max, fun a ha => min'_le _ _ (mem_filter.mpr ⟨mem_univ _, fun c => ha ▸ max c⟩)⟩

-- If an added ballot gives the old winner at least the new winner's bonus, the two
-- score inequalities must be equalities. The unchanged tie order then forces equality of names.
private lemma improves {C : Type*} [Fintype C] [LinearOrder C] [Nonempty C] (s b : C → ℕ)
    (r : C → ℕ) (honest : ∀ a c, r a < r c → b c ≤ b a) :
    r (winner (fun c => b c + s c)) ≤ r (winner s) := by
  let a := winner s
  let d := winner (fun c => b c + s c)
  change r d ≤ r a
  by_contra! h
  have old := win_spec s
  have new := win_spec (fun c => b c + s c)
  have ho : s d ≤ s a := old.1 d
  have hn : b a + s a ≤ b d + s d := new.1 a
  have hb := honest a d h
  have had : a ≤ d := old.2 d (by change s d = s a; omega)
  have hda : d ≤ a := new.2 a (by change b a + s a = b d + s d; omega)
  exact h.ne (congrArg r (le_antisymm had hda))

/-- **Positional winner from an anonymous profile.**
With $m+1$ labeled candidates, $m$ natural, a strict ranking bijectively assigns positions
$0,\ldots,m$ from best to worst. Give a candidate at position $i$ a natural weight $w(i)$;
sum over the finite multiset of rankings and take the least label among the score maximizers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 222, describes positional scoring, and
Exercise 13.6, p. 231, asks about participation. This anonymous score encoding is defined here. -/
def positional {m : ℕ} (w : Fin (m + 1) → ℕ) (P : Multiset (Equiv.Perm (Fin (m + 1)))) :
    Fin (m + 1) := winner fun c => (P.map (fun v => w (v c))).sum

/-- **Participation for positional scoring.**
On $m+1$ candidates with $m$ natural, fix any nonincreasing natural position weights and
any finite multiset of strict ballots. If a voter joins with their true ranking, the new
winner is weakly preferred by that voter to the old one, using the same least-label priority
for tied totals. Equal weights at different ranks are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.6, p. 231, asks about particular rules;
the participation statement for all nonincreasing natural score vectors is proved here. -/
theorem positional_participation {m : ℕ} (w : Fin (m + 1) → ℕ) (hw : Antitone w)
    (P : Multiset (Equiv.Perm (Fin (m + 1)))) (v : Equiv.Perm (Fin (m + 1))) :
    v (positional w (v ::ₘ P)) ≤ v (positional w P) := by
  simp only [positional, Multiset.map_cons, Multiset.sum_cons]
  exact improves _ (fun c => w (v c)) (fun c => (v c).val) (fun _ _ h => hw (le_of_lt h))

/-- **One voter cannot lose by joining under plurality or Borda.**
In a finite multiset of strict ballots on $m+1$ candidates, $m$ natural, plurality gives one
point only to the first choice. Borda gives $m+1$ to the first and one fewer at each lower
position, ending at one: at zero-based rank $i$ the weight is $\max(m+1-i,0)$. For either
rule, with fixed least-label tie priority, adding one truthful ballot cannot elect a candidate
its voter ranks below the previous winner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, pp. 216 and 222, describe the rules. Exercise 13.6,
p. 231, asks for the participation conclusions; the fixed-priority proof is given here. -/
theorem plurality_borda_participation {m : ℕ} (P : Multiset (Equiv.Perm (Fin (m + 1))))
    (v : Equiv.Perm (Fin (m + 1))) :
    let plurality := fun i : Fin (m + 1) => if i = 0 then 1 else 0
    let borda := fun i : Fin (m + 1) => m + 1 - i.val
    v (positional plurality (v ::ₘ P)) ≤ v (positional plurality P) ∧
      v (positional borda (v ::ₘ P)) ≤ v (positional borda P) := by
  dsimp only
  constructor
  · apply positional_participation; intro a b hab
    by_cases hb : b = 0
    · have ha : a = 0 := Fin.ext (by have h := Fin.le_def.mp hab; subst b; simpa using h)
      simp [ha, hb]
    · simp [hb]
  · exact positional_participation _ (fun _ _ h => Nat.sub_le_sub_left h _) P v

/-- **Winner from approval ballots.**
Each ballot is an arbitrary subset of $m+1$ labeled candidates, for a natural $m$. Each
approval contributes one point, and the least label wins among those with maximal total
points in the finite multiset of ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 223, describes approval totals. Exercise 13.6,
p. 231, asks about participation; this fixed-priority function is defined here. -/
def approval {m : ℕ} (P : Multiset (Finset (Fin (m + 1)))) : Fin (m + 1) :=
  winner fun c => P.countP (fun b => c ∈ b)

/-- **Participation when the entrant approves a prefix of their ranking.**
For $m+1$ candidates, a finite multiset of approval ballots and a new voter's strict ranking,
let the voter approve exactly those candidates above a cutoff in that ranking (possibly none
or all). Then the new approval winner is at least as preferred as the old one, breaking ties
by the same fixed candidate priority. No sincerity condition is needed on existing ballots;
no guarantee for arbitrary approval sets relative to the entrant's ranking is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, p. 224, describes approval of a top segment. Exercise
13.6, p. 231, asks for participation; this conditional statement is proved here. -/
theorem approval_participation {m : ℕ} (P : Multiset (Finset (Fin (m + 1))))
    (v : Equiv.Perm (Fin (m + 1))) (k : ℕ) :
    v (approval ((univ.filter fun c => (v c).val < k) ::ₘ P)) ≤ v (approval P) := by
  let inc := fun c => if (v c).val < k then 1 else 0
  have ok (a b : Fin (m + 1)) (h : (v a).val < (v b).val) : inc b ≤ inc a := by
    dsimp [inc]; split_ifs <;> omega
  have H := improves (fun c => P.countP (fun b => c ∈ b)) inc (fun c => (v c).val) ok
  simpa only [approval, Multiset.countP_cons, mem_filter, mem_univ, true_and, inc,
    Nat.add_comm, Fin.le_def] using H

/-- **Three-candidate instant runoff with fixed tie priority.**
From a finite multiset of strict rankings on labels $0,1,2$, eliminate a candidate of smallest
first-place count, choosing the largest label if tied. Each ballot then favors the higher of
the two remaining candidates. The larger head-to-head count wins, with the smaller label
winning a tied final. These priorities stay fixed when the electorate changes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, gives the elimination and majority rule.
Exercise 13.6, p. 231, asks for a participation failure; the tie choices are defined here. -/
def runoff (P : Multiset (Equiv.Perm (Fin 3))) : Fin 3 :=
  let first := fun c => P.countP (fun r => r c = 0)
  let final := fun (a b : Fin 3) => if P.countP (fun r => r b < r a) ≤
    P.countP (fun r => r a < r b) then a else b
  if first 0 < first 1 ∧ first 0 < first 2 then final 1 2
  else if first 1 < first 2 then final 0 2 else final 0 1

/-- **A single additional ballot makes its voter worse off under instant runoff.**
Use labels $0,1,2$ and least-label priority (eliminate the largest label tied for last). Start
with two ballots $0>1>2$, one $1>2>0$, and two $2>0>1$, with higher preference on the left.
Candidate 2 wins. Adding one more $1>2>0$ ballot makes candidate 0 win, whom that entrant
strictly ranks below 2. Both final votes are strict; the elimination after entry, but not the
elimination before entry, requires the tie rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.6, p. 231, asks for failure of participation
for instant runoff. The anonymous profiles, tallies and tie convention here are our example. -/
theorem runoff_nonparticipation :
    let abc := Equiv.refl (Fin 3)
    let bca := (finRotate 3).symm
    let cab := finRotate 3
    let P : Multiset (Equiv.Perm (Fin 3)) := [abc, abc, bca, cab, cab]
    runoff P = 2 ∧ runoff (bca ::ₘ P) = 0 ∧ bca (runoff P) < bca (runoff (bca ::ₘ P)) := by
  decide

end MathlibExt.GameTheory.SocialChoice.VoterParticipation
