/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Complexity.NPComplete.FreeCellMemNP
import CSLibExt.Complexity.NPComplete.FreeCellHardness

/-!
# GENERALIZED FREECELL is NP-complete

`freeCell_npComplete` combines membership in NP (`freeCell_mem_NP`) with a polynomial-time reduction
from MONOTONE 3-SAT (`monotoneThreeSat_polyManyOneRed_freeCell`), which is NP-complete
(`MonotoneThreeSat.monotoneThreeSat_npComplete`).

Source: [M. Helmert, *Complexity results for standard benchmark domains in planning*
(Theorem 46)][helmert2003complexity]. Plan existence for FREECELL is NP-complete, a result due to
Helmert; formalized here, for plan existence with the cell count part of the input. Helmert's proof
reduces from 3SAT and invokes a polynomial bound on ordinary plan length (as read in the author's
preprint of 24 June 2002, §4.3, proof of Theorem 46); here the reduction is from MONOTONE 3-SAT and
membership uses macro plans with certified transfers. This formalisation makes no claim of
independence or priority.

## Map of the proof

All helper modules below live in the namespace `MetaMathlibExt.Complexity.NPComplete.FreeCell` and
its `Internal` part.

**Hardness.**
* `FreeCellMoves`: the two directions use named piles and conservation of cards. For completeness,
  `sorted_reach_goal` clears nonempty piles of weakly decreasing values by foundation moves when no
  cell holds a card.
* `FreeCellGadget`, `FreeCellGadgetFacts`: if every clause of `φ` contains three literals on
  variables below `k` (`FormulaOK`), `Gadget.task k φ` is well formed and has no free cells
  (`task_wellFormed`).
* `FreeCellSound`: under `FormulaOK`, `sat_of_feasible` gives satisfiability from feasibility. With
  at least one clause, every reachable state satisfies the clause-phase invariant or the formula is
  already known to be satisfiable. The invariant describes each pile as a nonempty initial prefix
  followed by a chain of designed matches. If a blocker is off the clock pile, a literal pile for
  its clause lacks its original top, which is on the corresponding sink. The goal cannot satisfy the
  invariant.
* `FreeCellComplete`: under `FormulaOK`, `feasible_of_sat` turns a satisfying assignment into a
  plan; it digs the true literal piles, clears the clauses one by one and ends with sorted piles
  (`sorted_reach_goal`).
* `FreeCellHardness`: `monotoneThreeSat_polyManyOneRed_freeCell`, the reduction, computed in
  polynomial time.

**Membership.** For a well-formed task with suit length `n`, a macro plan lists states with either
an ordinary move or a certified transfer of a matching run between consecutive states.
* `FreeCellShortPlans`: `pot` counts the cards in play plus the unmatched adjacencies. It never
  increases (`pot_move`) and starts at most `8n` (`pot_init_le`). Moves preserving it (`Rev`) can be
  reversed from states respecting both capacities (`rev_symm`). A path uses only such moves or
  splits at its first lowering move (`split_lowering`).
* `FreeCellVerify`: the list of successors (`succs`, `mem_succs`) and bounds on state encodings
  along a plan.
* `FreeCellTransfer`: `Transfer i C W q c` moves a nonempty matching run `C` between two bases, each
  empty or accepting its bottom card. Both positions, the untouched piles and `q` scratch positions
  must fit the width. The scratch state `W` must fit `q` positions and `c` cells, with `c` at most
  the task's cell count. Reversible moves restore `W` up to order. The rules are `transfer_cells`,
  `transfer_scratch`, `transfer_aside` and `transfer_split`.
* `FreeCellMacroVerify`: macro plans `MCert` and their check `macroPlanB`, which tests each record
  of a transfer against those four rules; a valid macro plan gives a plan (`macroPlanB_sound`).
* `FreeCellMemNP`: `freeCell_mem_NP`, from `mem_NP_of_polyRaw`, the polynomial-time check and
  `exists_short_macro_plan`.
* `FreeCellCompleteness`: `exists_short_macro_plan`: a feasible well-formed task has a macro plan of
  polynomial encoding length. The plan is split at its at most `8n` moves that lower the potential,
  and each stretch between them is replaced by a short macro path (`exists_macro_segment`).
* `FreeCellTwins`, `FreeCellMacroRel`: `MacroRel i B` is a `Rev` move or a certified transfer whose
  record, with twin names forgotten, has encoding length at most `B`. On states that fit the task,
  macro steps can be undone and keep fitting; they commute with exchanging the names of twin cards
  of the same colour and value (`flipState`) and with reordering piles and cells. From a fitting
  start, if every reachable state is reached within `D` steps up to such an exchange and order, it
  is reached within `D + 2n(2D + 1)` steps up to order (`twin_lift_gen`). Two states with the same
  repetition-free cards of the deck whose images after forgetting twin names agree up to order
  differ, up to order, by such an exchange (`geom_fibre`). So `exists_macro_segment` follows from
  `geom_main` (`FreeCellGeomMain`): if `s` is reached from the deal up to order and `y` from `s` by
  `Rev` moves, both reach, within polynomially many macro steps with polynomially bounded records,
  states whose images after forgetting twin names agree up to order.

**Profiles and their normal form**, which give `geom_main`. The simulations below concern
well-formed tasks and start from every state reached from the deal up to order whose profile is the
given one.
* `FreeCellAnchors`, `FreeCellProfile`: the fixed part of a pile (`fixedPart`) ends with the upper
  card of its last mismatch and is empty if there is none; `Rev` moves keep the nonempty fixed parts
  and the other cards up to order (`fixedParts_rev`, `mobileCards_rev`). Above its fixed part, a
  pile holds a run of consecutive values in one lane (`lane`: colour and parity of the value). A
  profile (`profile`) keeps for each pile its fixed part, lane, ceiling and tip, and the free cell
  cards as stock; `PhysStep` is a `GMove`, in either direction, between profiles that fit the task.
* `FreeCellProfileBridge`: a `Rev` move gives physical steps between the profiles (`rev_phys`);
  after empty reservations are omitted (`Profile.live`), a physical step lifts to zero or one `Rev`
  move (`phys_lift`); states with nonempty piles, suits below four and equal profiles have, up to
  order, the same image after forgetting twin names (`geom_of_profile`).
* `FreeCellSimulation`: `Sim` and `PolySim` bound separately the number of macro steps and the size
  of their records.
* `FreeCellStock`, `FreeCellTrim`, `FreeCellBank`: activating a reserved column draws consecutive
  values from the stock (`activate`). With `e` spare columns, a stock is valid (`Valid`) when
  removing at most `e - 1` intervals leaves at most the cell capacity. Every good profile admits a
  bank of at most `e - 1` whole draws leaving a stock that fits in the cells (`good_bank`); two such
  banks of its stock are joined by polynomially many physical steps (`bank_moves`), which gives
  `bank_sim`.
* `FreeCellExchange`, `FreeCellChunk`, `FreeCellTransferProof`, `FreeCellStepSize`,
  `FreeCellGapCertificate`, `FreeCellCertifiedExchange`: in a good profile, when a slot accepts a
  higher tip of the same lane and the recursive gap predicate `Gap` holds between them, the two tips
  are exchanged by one certified transfer with a record of polynomial size (`len_forget_step_poly`),
  framed by changes of bank (`exchange_sim`). `Link` is the equivalence generated by such gaps
  between present tips; a sequence of exchanges joins two good profiles that agree up to linked
  reassignment (`Same`, `same_sim`).
* `FreeCellAdmit`, `FreeCellAdmission`: `Admit` says which activations of a reserved column are
  allowed; for a valid stock of positive ranks with at most two copies per lane and rank, and at
  least two spare columns, two distinct reservations admissible after each other are both admissible
  at the start when, if their draws start at the same point, their joint gap holds
  (`admit_diamond`); admissible activations and their reverses are simulated (`admit_sim`).
* `FreeCellSettle`, `FreeCellDiamond`, `FreeCellNormal`: all complete greedy settlements of the same
  physical profile agree up to `Same` (`settle_same`); across one physical step, the settled
  profiles agree up to `Same` or differ by one erasure of a reservation, in either direction
  (`settle_step`). Erasing admissible reservations has the local diamond property
  (`reduce_diamond`), so normal forms are unique up to `Same` (`compact_unique`) and agree up to
  `Same` along physical paths (`normal_reach`), and a realization of a normal form is reached within
  polynomially many macro steps (`normal_sim`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell

/-- **GENERALIZED FREECELL is NP-complete.** Source: Helmert (2003), Theorem 46. -/
public theorem freeCell_npComplete :
    freeCellDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L freeCellDec :=
  ⟨freeCell_mem_NP, fun L hL => Cslib.Complexity.PolyManyOneRed.trans
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL)
    monotoneThreeSat_polyManyOneRed_freeCell⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell
