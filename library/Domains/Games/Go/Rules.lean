/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Board

@[expose] public section

/-!
# Explicit rule parameters

Named `Style` presets describe precisely the implemented conventions, rather
than claiming to encode every clause of a national rulebook. In particular,
Japanese life-and-death adjudication and the MIGOS cycle/pass conventions are
not identified with ordinary basic ko or with plain territory counting.
-/

namespace Go

inductive KoRule where
  | none | simple | positionalSuperko | situationalSuperko | naturalSituationalSuperko
  deriving DecidableEq, Repr, Inhabited

inductive SuicideRule where
  | forbidden | allowed | multiStoneOnly
  deriving DecidableEq, Repr, Inhabited

inductive ScoringRule where
  | area | territory
  deriving DecidableEq, Repr, Inhabited

inductive PassRepetitionRule where
  | exempt | checked
  deriving DecidableEq, Repr, Inhabited

inductive CycleRule where
  | continuePlay | drawOnSituationRepeat | noResultOnSituationRepeat
  deriving DecidableEq, Repr, Inhabited

inductive SettlementRule where
  | scoreFinalBoard | agreement
  deriving DecidableEq, Repr, Inhabited

structure Rules where
  ko : KoRule := .positionalSuperko
  suicide : SuicideRule := .forbidden
  scoring : ScoringRule := .area
  passRepetition : PassRepetitionRule := .exempt
  cycle : CycleRule := .continuePlay
  settlement : SettlementRule := .scoreFinalBoard
  passesToEnd : Nat := 2
  passesToEnd_pos : 0 < passesToEnd := by decide
  lastPassMustBeWhite : Bool := false
  passStones : Bool := false
  /-- Twice the compensation added to White's score; signed, exact and game-specific. -/
  komi2 : Int := 0
  deriving DecidableEq, Repr

namespace Rules

/-- Exactly the play-out conventions used in arXiv:2610.29414. -/
def sanko (komi2 : Int := 0) : Rules := { komi2 := komi2 }

/-- Tromp–Taylor: PSK, self-capture allowed, pass exempt, direct area scoring. -/
def trompTaylor (komi2 : Int := 0) : Rules :=
  { suicide := .allowed, komi2 := komi2 }

/-- NZ-style situational superko, self-capture and area play-out scoring. -/
def newZealandStyle (komi2 : Int := 0) : Rules :=
  { ko := .situationalSuperko, suicide := .allowed, komi2 := komi2 }

/-- Chinese-style PSK with explicit agreement on dead stones before area scoring. -/
def chineseAgreement (komi2 : Int := 0) : Rules :=
  { settlement := .agreement, komi2 := komi2 }

/-- AGA-style area count: SSK, no suicide, pass stones, White passes last. -/
def agaAreaStyle (komi2 : Int := 0) : Rules :=
  { ko := .situationalSuperko, settlement := .agreement,
    passStones := true, lastPassMustBeWhite := true, komi2 := komi2 }

/-- AGA-style territory count with the same move and pass conventions. -/
def agaTerritoryStyle (komi2 : Int := 0) : Rules :=
  { agaAreaStyle komi2 with scoring := .territory }

/-- Japanese-style ordinary play and agreed territory/dead-stone/seki marking.
This does not encode the Japanese 1989 hypothetical-play life/death procedure. -/
def japaneseAgreementStyle (komi2 : Int := 0) : Rules :=
  { ko := .simple, scoring := .territory, settlement := .agreement,
    cycle := .noResultOnSituationRepeat, komi2 := komi2 }

/-- Basic ko with area play-out. Cycles may continue: no global termination claim.
This is intentionally distinct from the special basic-ko rules of MIGOS. -/
def basicKoArea (komi2 : Int := 0) : Rules :=
  { ko := .simple, komi2 := komi2 }

/-- A history-free theoretical variant; cycles remain possible. -/
def noKoArea (komi2 : Int := 0) : Rules :=
  { ko := .none, komi2 := komi2 }

/-- Theoretical natural SSK: only earlier stone moves by the same mover exclude a move. -/
def naturalSituationalArea (komi2 : Int := 0) : Rules :=
  { ko := .naturalSituationalSuperko, komi2 := komi2 }

end Rules
end Go
