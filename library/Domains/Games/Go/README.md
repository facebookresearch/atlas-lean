# The Game of Go: semantics and flexible rules

The public namespace is `Go`. Import `Domains.Games.Go.Protocol` for the
configurable agreement model, `Domains.Games.Go.GoSemantics` for standalone
board/rule/playout semantics, or `Domains.Games.Go.PureEyeLeaf` for the sufficient
pure-eye checker and its strategy theorem.

## Board and rules

`Point rows cols` is `Fin rows × Fin cols`; the board records an optional stone
at every point. This includes linear boards and mathematical zero-size boards.
Finite flood fill is proved equivalent to `SimpleGraph.Reachable`, and territory
requires a nonempty monochromatic stone boundary. An edge is not a stone.

The rule parameters specify:

- no ko, simple ko, positional superko, situational superko, or natural SSK;
- forbidden, allowed, or multi-stone-only self-capture;
- area or territory/prisoner scoring, with exact signed half-point compensation;
- checked or exempt passes, pass stones, a positive stopping pass count, and an
  optional requirement that White make the last pass;
- continued play, draw, or no-result on repeated situations;
- direct final-board scoring or an explicit proposal/accept/resume protocol.

Placement first captures adjacent enemy chains, then resolves self-capture,
then checks repetition against the exact recorded boards. There is no hash-based
legality oracle. Setup stones and the next player are explicit. Resignation is
an outcome, and proposals alternate a negotiation player separately from the
next stone player.

Named style profiles describe these implemented choices. They do not claim
equivalence with every national rulebook. In particular, the Japanese-style
agreement profile does not implement the 1989 hypothetical-play adjudication
procedure, and `basicKoArea` does not implement MIGOS's special pass/cycle rules.
Agreed dead/neutral marks are a validated agreement payload, not a proved
automatic life/death classification. Direct scoring counts the board as it
stands.

`GameSpec` also allows arbitrary state/action/result types, nondeterministic
transitions, environmental choices, nonalternating ownership, and explicit
infinite-play outcomes. `Rules.toGameSpec` is the concrete Go agreement adapter;
`Rules.playoutSpec` is the direct playing-state adapter used by the strategy
theorems. The finite `Certificate` datatype covers every possible successor of
a selected action and every enabled opponent/environment action. Its soundness
and nonempty realization are proved in `Certificate`.

## Standalone semantics and exact komi

`GoSemantics` brings together the rectangular board/state model, configurable
rules, legal transitions, capture, repetition, passes, scoring and the direct
playout game specification. It has no dependency on a concrete board solution.

`Rules.areaPskNoSuicide (komi := 6.5)` is a reader-facing profile for area
scoring, positional superko, forbidden suicide, exempt passes, two passes to
stop, and direct final-board scoring. Komi is measured in points and stored
as an integer number of half points. The rational argument must satisfy
`(2 * komi).den = 1`, so unsupported fractions cannot be rounded silently.
Chinese 3.75 zi corresponds to 7.5 points.

The empty 5×5 board is the first ongoing application of this reusable
foundation. Its complete proof remains in progress. This contribution
contains no 5×5 value/draw theorem, generated game tree, audit controller,
solver, or large certificate data.

## What the life-related theorem proves

`Board.chain_survives_opponent_capture` and `TwoEyes.seed_survives_capture`
are single-placement preservation facts. Their hypotheses explicitly require
two distinct liberties or two surrounded empty points, an occupied chain seed,
and an empty placement point. These statements alone are not perpetual survival
or winning-strategy theorems.

The stronger `PureEyeFamily.certificate` and `PureEyeLeaf.check_sound` construct
a complete finite Sanko winning strategy for either color. The checker accepts
a sufficient protected-room configuration, with all of these conditions:

1. Supplied rooms are pairwise disjoint. Their external board-point boundary
   lies in the supplied core stones. Each room point touches a core, and every
   core has two distinct rooms that are vital at every point to that core.
2. Every core seed has the owner's color, all its supplied core stones belong
   to that seed's actual connected component, and each room retains a vacant
   point. Every occupied board chain has a liberty.
3. The actual phase is playing, the consecutive-pass count is at most one,
   and it is not one while the opponent is next to move. This last condition
   prevents the opponent from immediately ending play before the owner's reply.
4. Every owner stone previously recorded in the protected territory is still
   present now. This exact-history condition proves the owner's mop-up moves
   satisfy positional superko.
5. The secured point count gives the strict worst-case area bound. For Black,
   `2 * (rows * cols) + komi2 < 4 * securePoints.card`; for White,
   `2 * (rows * cols) < 4 * securePoints.card + komi2` (integer arithmetic).

For a raw witness `w`, actual state `s`, color `owner`, and integer `komi2`, the
public theorem is:

```lean
Go.PureEyeLeaf.check w owner komi2 s = true →
  Nonempty ((Go.Rules.sanko.playoutSpec rfl rows cols).Certificate owner
    (Go.Outcome.ThresholdWin owner komi2) s s.terminationRank)
```

This theorem uses the zero-komi Sanko transition model: positional superko,
forbidden self-capture, exempt passes, two passes to stop, and direct area
scoring. Compensation is represented in `ThresholdWin`: a scored doubled
margin must be greater than `komi2` for Black or less than it for White. Opponent
resignation also satisfies the objective; score ties do not. The proof handles
actual capture, all legal opponent placements, exact history, passes, and
resignation, using a decreasing termination rank and a symbolic mop-up strategy.

This is a sufficient checker, not a complete decision procedure for arbitrary
Go life/death. Rejection proves no general death claim. The strategy theorem
does not automatically transfer to the other configurable rule profiles.
No generated game tree, native solver result, large certificate data, or empty
5×5 value is part of this development.

## Sources and focused tests

This is original formalization work contributed by jcguu95. The source record in
`provenance/go-semantics/source-port.json` identifies the 30 source modules and
their byte hashes. The formalization follows the explicit play-out conventions
and sufficient static conditions of [arXiv:2610.29414](https://arxiv.org/abs/2610.29414).
Its two-eye argument was compared with
[Sapientropic/H0mework](https://github.com/Sapientropic/H0mework/tree/5190af978f01c121d50244e34ce538c3b5054f44),
but the proof here is against this rectangular engine; no H0mework code or axiom
is imported.

`library/tests/DomainsTest/Games/Go/RulesTests.lean` exercises capture order, superko variants,
suicide, signed compensation, neutral points, stopping passes, pass stones,
agreement, and degenerate board sizes. `ExtensibilityTests.lean` tests
nondeterministic actions, arbitrary results, infinite outcomes, and negotiation
ownership. `PureEyeLeafTests.lean` checks a complete 1×3 strategy and rejects a
missing-eye witness and an unsafe stopping-pass state. `KomiTests.lean` checks
exact zero, 6.5 and 7.5 point compensation. `ProofAudit.lean` prints the axioms of the public proof chain for compiled validation.

The original development used Lean 4.37.0-rc1. The original port was checked on ATLAS's
pinned Lean/Mathlib 4.36.0: all 30 production modules and five test/diagnostic
modules compile, and the compiled policy audit checks all 35 modules.
The library-layout relocation preserves the byte hashes of all 35 Lean sources.
`ProofAudit.lean` checks the axioms of the public proof chain.

Run `scripts/check.sh` for the repository checks and
`lake env lean library/tests/DomainsTest/Games/Go/ProofAudit.lean` for the focused axiom output.
