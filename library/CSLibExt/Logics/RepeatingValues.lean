/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.OmegaWord

/-!
# Logic of repeating values

A finite or infinite word assigns Boolean values and data values at every position.
Besides propositional temporal operators, LRV has signed-offset equality tests and
strictly future or past data obligations with a formula at the witnessing position.
For games the environment moves first in each round, and the system sees that move.
The data domain `D` is a parameter here. The source fixes an infinite domain, so its
satisfiability and game problems are the cases with `D` infinite (for example, `ℕ`).

The grammar, satisfaction clauses, and games are from Figueira, Majumdar, and Praveen,
[*Playing with Repetitions in Data Words Using Energy Games*](https://doi.org/10.23638/LMCS-16(3:1)2020),
LMCS 16(3):1 (2020). With the [arXiv numbering](https://arxiv.org/abs/1802.07435v7), see
§§2–3 and Table 1; the single-sided restriction is from §5. Positions are zero-based.
The decidability and undecidability theorems are outside the scope of these definitions.
-/

@[expose] public section

namespace Cslib.Logic.LRV

universe u v w

/-- A position carries a Boolean value for each Boolean variable and a datum for each data
variable. The intended data domains in LRV are infinite. -/
structure Valuation (B : Type u) (X : Type v) (D : Type w) where
  /-- Boolean values at this position. -/
  bool : B → Bool
  /-- Data values at this position. -/
  data : X → D

/-- An LRV model is a finite sequence or an infinite word of valuations. -/
inductive Word (V : Type*) where
  /-- A finite model, possibly empty. -/
  | finite : List V → Word V
  /-- A model with a valuation at every natural position. -/
  | infinite : ωSequence V → Word V

/-- The letter at a zero-based position, or `none` when the position is outside the model. -/
def Word.lookup {V : Type*} : Word V → ℕ → Option V
  | .finite l, i => l[i]?
  | .infinite s, i => some (s i)

/-- A finite model has the list's optional lookup. -/
@[simp] theorem Word.lookup_finite {V : Type*} (l : List V) (i : ℕ) :
    (Word.finite l).lookup i = l[i]? := by
  simp only [Word.lookup]

/-- An infinite model gives a letter at every position. -/
@[simp] theorem Word.lookup_infinite {V : Type*} (s : ωSequence V) (i : ℕ) :
    (Word.infinite s).lookup i = some (s i) := by
  simp only [Word.lookup]

/-- A valid position has a valuation. -/
def Word.Valid {V : Type*} (s : Word V) (i : ℕ) : Prop := ∃ a, s.lookup i = some a

/-- Every position of an infinite word is valid. -/
@[simp] theorem Word.valid_infinite {V : Type*} (s : ωSequence V) (i : ℕ) :
    (Word.infinite s).Valid i := ⟨s i, lookup_infinite s i⟩

/-- Time direction of a remote obligation. -/
inductive Direction where
  /-- Require a strictly later witness. -/
  | future
  /-- Require a strictly earlier witness. -/
  | past
  deriving DecidableEq

/-- `Relates d i j` means that `j` lies strictly in direction `d` from `i`. -/
def Direction.Relates : Direction → ℕ → ℕ → Prop
  | .future, i, j => i < j
  | .past, i, j => j < i

/-- A future witness lies strictly after the current position. -/
@[simp] theorem Direction.future_relates {i j : ℕ} : Direction.future.Relates i j ↔ i < j := by
  simp only [Relates]

/-- A past witness lies strictly before the current position. -/
@[simp] theorem Direction.past_relates {i j : ℕ} : Direction.past.Relates i j ↔ j < i := by
  simp only [Relates]

/-- Remote obligations may ask for equality or for disequality at the witness. -/
inductive Comparison where
  /-- The datum must be equal at the witness. -/
  | equal
  /-- The datum must be different at the witness. -/
  | different
  deriving DecidableEq

/-- Test the chosen relation on two data values. -/
def Comparison.Relates {D : Type*} : Comparison → D → D → Prop
  | .equal, x, y => x = y
  | .different, x, y => x ≠ y

/-- The equality mode tests equality at the witness. -/
@[simp] theorem Comparison.equal_relates {D : Type*} {x y : D} :
    Comparison.equal.Relates x y ↔ x = y := by
  simp only [Relates]

/-- The disequality mode tests disequality at the witness, not absence of an equal witness. -/
@[simp] theorem Comparison.different_relates {D : Type*} {x y : D} :
    Comparison.different.Relates x y ↔ x ≠ y := by
  simp only [Relates]

/-- Formulas of the logic of repeating values over Boolean variables `B` and data variables `X`. -/
inductive Formula (B : Type u) (X : Type v) where
  /-- A Boolean variable. -/
  | atom : B → Formula B X
  /-- Truth, also used as an unrestricted obligation guard. -/
  | top : Formula B X
  /-- Test equality of the current `x` and `y` at a signed offset from the current position. -/
  | offsetEq : X → ℤ → X → Formula B X
  /-- Find a strictly earlier or later witness satisfying the guard; compare the current `x`
  with `y` at that witness. -/
  | obligation : Direction → Comparison → X → Formula B X → X → Formula B X
  /-- Negation. -/
  | neg : Formula B X → Formula B X
  /-- Conjunction. -/
  | conj : Formula B X → Formula B X → Formula B X
  /-- Next. -/
  | next : Formula B X → Formula B X
  /-- Previous. -/
  | prev : Formula B X → Formula B X
  /-- Inclusive until. -/
  | until : Formula B X → Formula B X → Formula B X
  /-- Inclusive since. -/
  | since : Formula B X → Formula B X → Formula B X

variable {B : Type u} {X : Type v} {D : Type w}

/-- Truth in a finite or infinite LRV word, at a zero-based position (Figueira, Majumdar,
and Praveen, Table 1). Every formula is false outside the word, including negations.

* An atom reads its current Boolean value, and `top` holds at every valid position.
* `offsetEq x d y` tests equality of the current `x` and `y` at the signed offset `d`, with
  no wraparound and with both positions in range.
* `obligation` requires a strictly earlier or later position satisfying the guard there.
  The specified equality or disequality compares `x` here to `y` at that witness; either
  comparison requires an actual witness.
* Negation reverses truth at a valid position; conjunction requires both operands there.
* Next and previous require the adjacent position, failing at the finite end or at zero,
  respectively.
* Until finds a witness of the right operand at or after the current position; its left
  operand must hold from the current position through the point just before the witness.
  Since finds a witness at or before the current position and tests the left operand
  strictly after the witness through the current position. -/
def Formula.Satisfies (s : Word (Valuation B X D)) : Formula B X → ℕ → Prop
  | .atom q, i => ∃ a, s.lookup i = some a ∧ a.bool q = true
  | .top, i => s.Valid i
  | .offsetEq x d y, i =>
      ∃ (j : ℕ) (a b : Valuation B X D),
        (j : ℤ) = (i : ℤ) + d ∧ s.lookup i = some a ∧ s.lookup j = some b ∧
        a.data x = b.data y
  | .obligation d c x p y, i =>
      ∃ j a b, d.Relates i j ∧ s.lookup i = some a ∧ s.lookup j = some b ∧
        c.Relates (a.data x) (b.data y) ∧ p.Satisfies s j
  | .neg p, i => s.Valid i ∧ ¬p.Satisfies s i
  | .conj p q, i => p.Satisfies s i ∧ q.Satisfies s i
  | .next p, i => s.Valid i ∧ p.Satisfies s (i + 1)
  | .prev p, i => s.Valid i ∧ ∃ j, j + 1 = i ∧ p.Satisfies s j
  | .until p q, i =>
      s.Valid i ∧ ∃ j ≥ i, q.Satisfies s j ∧ ∀ k, i ≤ k → k < j → p.Satisfies s k
  | .since p q, i =>
      s.Valid i ∧ ∃ j ≤ i, q.Satisfies s j ∧ ∀ k, j < k → k ≤ i → p.Satisfies s k

/-- Translate LTL atoms, truth, negation, conjunction, next and until to their LRV counterparts.
The output tree keeps the same nesting and introduces no data tests. -/
def Formula.ofLTL : Cslib.LTL.Formula B → Formula B X
  | .atom a => .atom a
  | .top => .top
  | .not p => .neg (ofLTL p)
  | .and p q => .conj (ofLTL p) (ofLTL q)
  | .next p => .next (ofLTL p)
  | .until p q => .until (ofLTL p) (ofLTL q)

/-- On infinite words, the translation of future LTL preserves satisfaction at every position. -/
theorem Formula.satisfies_ofLTL (s : ωSequence (Valuation B X D)) (p : Cslib.LTL.Formula B)
    (i : ℕ) : (ofLTL p).Satisfies (.infinite s) i ↔
      Cslib.LTL.Word.SatisfiesAt (fun a q => a.bool q = true) s i p := by
  induction p generalizing i with
  | atom q =>
    simp only [ofLTL, Satisfies, Word.lookup_infinite, Option.some.injEq,
      Cslib.LTL.Word.SatisfiesAt, Cslib.LTL.Word.Satisfies.atom_iff,
      ωSequence.get_drop, Nat.add_zero]
    exact ⟨fun ⟨a, h, ha⟩ => h.symm ▸ ha, fun h => ⟨s i, rfl, h⟩⟩
  | top =>
    simp only [ofLTL, Satisfies, Word.valid_infinite, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.top_iff]
  | not p hp =>
    simp only [ofLTL, Satisfies, Word.valid_infinite, true_and, hp,
      Cslib.LTL.Word.SatisfiesAt, Cslib.LTL.Word.Satisfies.not_iff]
  | and p q hp hq =>
    simp only [ofLTL, Satisfies, hp, hq, Cslib.LTL.Word.SatisfiesAt,
      Cslib.LTL.Word.Satisfies.and_iff]
  | next p hp =>
    simp only [ofLTL, Satisfies, Word.valid_infinite, true_and, hp]
    change _ ↔ Cslib.LTL.Word.Satisfies _ (s.drop i) (.next p)
    rw [Cslib.LTL.Word.Satisfies.next_iff, Cslib.LTL.Word.satisfiesAt_drop]
  | «until» p q hp hq =>
    simp only [ofLTL, Satisfies, Word.valid_infinite, true_and, hp, hq]
    change _ ↔ Cslib.LTL.Word.Satisfies _ (s.drop i) (.until p q)
    rw [Cslib.LTL.Word.Satisfies.until_iff]
    simp only [Cslib.LTL.Word.satisfiesAt_drop]
    constructor
    · rintro ⟨j, hij, hqj, hpk⟩
      refine ⟨j - i, ?_, fun k hk => hpk (i + k) (by omega) (by omega)⟩
      have hj : i + (j - i) = j := by omega
      simpa only [hj] using hqj
    · rintro ⟨j, hqj, hpk⟩
      refine ⟨i + j, by omega, hqj, fun k hik hkj => ?_⟩
      have hk : i + (k - i) = k := by omega
      simpa only [hk] using hpk (k - i) (by omega)

/-- An offset test compares the selected data values at two in-range positions. -/
theorem Formula.satisfies_offsetEq {s : Word (Valuation B X D)} {i : ℕ} {x y : X} {d : ℤ} :
    (offsetEq x d y).Satisfies s i ↔
      ∃ (j : ℕ) (a b : Valuation B X D),
        (j : ℤ) = (i : ℤ) + d ∧ s.lookup i = some a ∧ s.lookup j = some b ∧
        a.data x = b.data y := by
  simp only [Satisfies]

/-- A remote obligation requires a strictly directed witness, a matching comparison, and
satisfaction of the guard at that same witness. -/
theorem Formula.satisfies_obligation {s : Word (Valuation B X D)} {i : ℕ} {x y : X}
    {d : Direction} {c : Comparison} {p : Formula B X} :
    (obligation d c x p y).Satisfies s i ↔
      ∃ j a b, d.Relates i j ∧ s.lookup i = some a ∧ s.lookup j = some b ∧
        c.Relates (a.data x) (b.data y) ∧ p.Satisfies s j := by
  simp only [Satisfies]

/-- Truth holds exactly at in-range positions. -/
theorem Formula.satisfies_top {s : Word (Valuation B X D)} {i : ℕ} :
    (top : Formula B X).Satisfies s i ↔ s.Valid i := by
  simp only [Satisfies]

/-- A Boolean atom reads its current valuation. -/
theorem Formula.satisfies_atom {s : Word (Valuation B X D)} {i : ℕ} {q : B} :
    (atom q).Satisfies s i ↔ ∃ a, s.lookup i = some a ∧ a.bool q = true := by
  simp only [Satisfies]

/-- Negation at an in-range position is the failure of its subformula there. -/
theorem Formula.satisfies_neg {s : Word (Valuation B X D)} {i : ℕ} {p : Formula B X} :
    (neg p).Satisfies s i ↔ s.Valid i ∧ ¬p.Satisfies s i := by
  simp only [Satisfies]

/-- Since permits the witness to be current, and tests the first argument strictly after it. -/
theorem Formula.satisfies_since {s : Word (Valuation B X D)} {i : ℕ} {p q : Formula B X} :
    (since p q).Satisfies s i ↔
      s.Valid i ∧ ∃ j ≤ i, q.Satisfies s j ∧ ∀ k, j < k → k ≤ i → p.Satisfies s k := by
  simp only [Satisfies]

/-- A position with a successful lookup is valid. -/
theorem Word.valid_of_lookup {V : Type*} {s : Word V} {i : ℕ} {a : V}
    (h : s.lookup i = some a) : s.Valid i := ⟨a, h⟩

/-- Flags `⊤` and `≈` restrict the obligation guard and its comparison, and `futureOnly` or
`pastOnly` restrict the direction of obligations (not the ordinary temporal operators). -/
structure Fragment where
  /-- Allow only the truth constant as an obligation guard. -/
  unnested : Bool
  /-- Allow only equality obligations. -/
  equalityOnly : Bool
  /-- Disallow past obligations. -/
  futureOnly : Bool
  /-- Disallow future obligations. -/
  pastOnly : Bool

/-- A formula belongs to a fragment if every obligation, including inside any guard, obeys
all its flags. Signed offsets and the propositional temporal connectives are unrestricted. -/
def Formula.InFragment (f : Fragment) : Formula B X → Prop
  | .atom _ | .top | .offsetEq _ _ _ => True
  | .obligation d c _ p _ =>
      (f.unnested = true → p = .top) ∧ (f.equalityOnly = true → c = .equal) ∧
      (f.futureOnly = true → d = .future) ∧ (f.pastOnly = true → d = .past) ∧
      p.InFragment f
  | .neg p | .next p | .prev p => p.InFragment f
  | .conj p q | .until p q | .since p q => p.InFragment f ∧ q.InFragment f

/-- Every data variable occurring in the formula, including in remote guards, obeys `P`. -/
def Formula.AllData (P : X → Prop) : Formula B X → Prop
  | .atom _ | .top => True
  | .offsetEq x _ y => P x ∧ P y
  | .obligation _ _ x p y => P x ∧ P y ∧ p.AllData P
  | .neg p | .next p | .prev p => p.AllData P
  | .conj p q | .until p q | .since p q => p.AllData P ∧ q.AllData P

/-- The single-sided restriction of Figueira, Majumdar, and Praveen (§5) allows only the system's
 data variables. Environment Boolean variables are still allowed. -/
def Formula.SingleSided {E S : Type*} (p : Formula B (Sum E S)) : Prop :=
  p.AllData fun x => match x with
    | .inl _ => False
    | .inr _ => True

namespace Game

variable {BE BS XE XS : Type*}

/-- Join the players' valuations along the two disjoint sets of variables. -/
def combine (e : Valuation BE XE D) (s : Valuation BS XS D) :
    Valuation (Sum BE BS) (Sum XE XS) D where
  bool := Sum.elim e.bool s.bool
  data := Sum.elim e.data s.data

/-- The environment's next move depends on the history of completed rounds. -/
abbrev EnvStrategy (BE BS XE XS D : Type*) :=
  List (Valuation (Sum BE BS) (Sum XE XS) D) → Valuation BE XE D

/-- The system's next move can also depend on the environment's move in the current round. -/
abbrev SysStrategy (BE BS XE XS D : Type*) :=
  List (Valuation (Sum BE BS) (Sum XE XS) D) → Valuation BE XE D → Valuation BS XS D

/-- The next complete round, following the strategies on the given completed history. -/
def round (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D)
    (history : List (Valuation (Sum BE BS) (Sum XE XS) D)) :
    Valuation (Sum BE BS) (Sum XE XS) D :=
  combine (e history) (s history (e history))

/-- Play the first `n` rounds, storing completed rounds in chronological order. -/
def history (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D) :
    ℕ → List (Valuation (Sum BE BS) (Sum XE XS) D)
  | 0 => []
  | n + 1 =>
      let h := history e s n
      h ++ [round e s h]

/-- The valuation at position `n` is the round after the first `n` completed rounds. -/
def play (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D) :
    ωSequence (Valuation (Sum BE BS) (Sum XE XS) D) :=
  ⟨fun n => round e s (history e s n)⟩

/-- At the start of round `n`, exactly `n` rounds are complete. -/
@[simp] theorem history_length (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D)
    (n : ℕ) : (history e s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

/-- The environment's data in round `n` are obtained from the completed history. -/
theorem play_env_data (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D)
    (n : ℕ) (x : XE) : (play e s n).data (.inl x) = (e (history e s n)).data x := by
  rfl

/-- The system's data in round `n` may also depend on that round's environment valuation. -/
theorem play_sys_data (e : EnvStrategy BE BS XE XS D) (s : SysStrategy BE BS XE XS D)
    (n : ℕ) (x : XS) : (play e s n).data (.inr x) =
      (s (history e s n) (e (history e s n))).data x := by
  rfl

/-- A system strategy wins if its induced infinite play satisfies the formula at the initial
position for every environment strategy. The source considers this condition over infinite
`D`; the definition also admits finite data domains. -/
def Wins (p : Formula (Sum BE BS) (Sum XE XS)) (s : SysStrategy BE BS XE XS D) : Prop :=
  ∀ e : EnvStrategy BE BS XE XS D, p.Satisfies (.infinite (play e s)) 0

/-- A winning strategy must satisfy the objective at round zero against every environment. -/
theorem wins_iff {p : Formula (Sum BE BS) (Sum XE XS)} {s : SysStrategy BE BS XE XS D} :
    Wins p s ↔ ∀ e : EnvStrategy BE BS XE XS D, p.Satisfies (.infinite (play e s)) 0 := by
  simp only [Wins]

/-- Some system strategy wins over `D`. The winning-strategy existence problem of Figueira,
Majumdar, and Praveen (§3) is the case where `D` is infinite, such as `ℕ`. -/
def HasWinningStrategy (D : Type w) (p : Formula (Sum BE BS) (Sum XE XS)) : Prop :=
  ∃ s : SysStrategy BE BS XE XS D, Wins p s

end Game

end Cslib.Logic.LRV
