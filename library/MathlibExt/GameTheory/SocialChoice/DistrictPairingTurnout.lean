/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Equal-turnout wards under two offset pairing maps -/

@[expose] public section
namespace MathlibExt.GameTheory.DistrictPairingTurnout

/-- **Ward half-margins fitting two maps of the same electorate.** Each ward has $2M$
ballots. Its half-margin $z$ means party votes $M+z$ and $M-z$. Map one pairs $x_i$
with $y_i$ and must give the first party a strict victory everywhere. Map two pairs
$y_i$ with $x_{p(i)}$; it must give a strict loss at exactly the designated indices,
and a strict victory elsewhere. The permutation uses every ward once on each map.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, frames rules as
maps on voter profiles. The same-ballot pairing maps and turnout restriction are defined here. -/
def fits {I : Type*} (p : Equiv.Perm I) (loss : I → Bool) (M : ℕ) (x y : I → ℤ) :=
  ∀ i, x i ∈ Set.Icc (-(M:ℤ)) M ∧ y i ∈ Set.Icc (-(M:ℤ)) M ∧ 0<x i + y i ∧
    (if loss i then y i + x (p i)<0 else 0<y i + x (p i))

/-- **A fixed half-turnout $M$ works for the redraw exactly when it exceeds every remaining run of
losses.** Follow the permutation forward. At each position the remaining consecutive loss count
$r_i$ is zero at a designated victory and otherwise one plus the next count. An all-loss cycle
admits no such finite count. For a pattern with these counts, the half-turnout $M$ allows the two
maps to have the prescribed outcomes if and only if every $r_i$ is strictly smaller than $M$. At
all such turnouts the first party can win each original seat by just two ballots and lose each
designated redrawn seat by exactly two ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregating
preferences. The two-plan victory pattern and its sharp turnout threshold are proved here. -/
theorem redraw {I : Type*} (p : Equiv.Perm I) (loss : I → Bool) (r : I → ℕ)
    (run : ∀ i, r i = if loss i then r (p i) + 1 else 0) (M : ℕ) :
    ((∃ x y, fits p loss M x y) ↔ ∀ i, r i<M) ∧ ((∀ i, r i<M) →
      ∃ x y, fits p loss M x y ∧ ∀ i, x i + y i=1 ∧ (loss i=true → y i + x (p i)= -1)) := by
  have build (bound : ∀ i, r i<M) :
      ∃ x y, fits p loss M x y ∧ ∀ i, x i + y i=1 ∧ (loss i=true → y i + x (p i)= -1) := by
    let x := fun i => 2 * (r i:ℤ) + 1 - M
    let y := fun i => (M:ℤ) - 2 * r i
    have facts i : x i ∈ Set.Icc (-(M:ℤ)) M ∧ y i ∈ Set.Icc (-(M:ℤ)) M ∧ x i + y i=1 := by
      have b := bound i; dsimp [x, y]; exact ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩, by ring⟩
    have jump i (yes : loss i=true) : y i + x (p i)= -1 := by
      have h := run i; simp only [yes,↓reduceIte] at h; dsimp [y, x]; omega
    refine ⟨x, y, ?_, fun i => ⟨(facts i).2.2, jump i⟩⟩; intro i
    refine ⟨(facts i).1, (facts i).2.1, by linarith only [(facts i).2.2], ?_⟩
    cases z : loss i with
    | true => simpa only [↓reduceIte] using (show y i + x (p i)<0 by linarith only [jump i z])
    | false =>
      have h := run i; simp only [z, Bool.false_eq_true,↓reduceIte] at h; dsimp [x, y]; omega
  refine ⟨⟨?_, fun b => ?_⟩, build⟩
  · rintro ⟨x, y, fit⟩
    have chain m : ∀ i, r i=m → 2 * (m:ℤ) + 1≤x i + M := by
      induction m with
      | zero => intro i _; have z := fit i; have a := z.2.1.2; have b := z.2.2.1; omega
      | succ m ih =>
        intro i h; have z := fit i; have reci := run i; cases f : loss i with
        | false => simp only [f, Bool.false_eq_true,↓reduceIte] at reci; omega
        | true =>
          simp only [f,↓reduceIte] at reci; have tail := ih (p i) (by omega)
          have down := z.2.2.2; simp only [f,↓reduceIte] at down
          have up := z.2.2.1; omega
    intro i; have z := chain _ i rfl; have hi := (fit i).1.2; omega
  · obtain ⟨x, y, f, _⟩ := build b; exact ⟨x, y, f⟩


end MathlibExt.GameTheory.DistrictPairingTurnout
