/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Timed.TimedAutomaton
public import CSLibExt.Probability.PCTLChecker
public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Logic.Equiv.List

/-!
# Timed opacity of parametric timed automata

Only elapsed time is observed. Keep the original time scale: substituting rational parameters
can produce nonintegral thresholds, unlike the integer constants of `ClockConstraint`.
We use `ClockValuation` and `TimedAutomaton.Config` with an LTS whose labels pair a delay
with the edge immediately following it. A finite execution thus ends at arrival, not after
an extra delay at its destination.

## References

* [É. André, D. Lime, D. Marinho and J. Sun, *Guaranteeing Timed Opacity using Parametric
  Timed Model Checking* (ACM TOSEM 31(4), 2022; numbering of arXiv:2206.05438v1)][andre2022opacity].
-/

@[expose] public section

namespace Cslib.Timed

namespace ParametricTimedAutomaton

/-- One comparison of a clock with an integer affine expression in the parameters.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§3.1)][andre2022opacity]. -/
structure Atom (clocks params : ℕ) where
  clock : Fin clocks
  cmp : Probability.Cmp
  coeff : Fin params → ℤ
  constant : ℤ

/-- A guard is a finite conjunction, true for the empty list. Substitute the nonnegative
rational parameters and compare in the reals, without truncating negative bounds.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§3.1)][andre2022opacity]. -/
def Satisfies {h m : ℕ} (v : Fin m → NNRat) (μ : ClockValuation (Fin h))
    (g : List (Atom h m)) : Prop :=
  ∀ a ∈ g,
    let x := μ.val a.clock
    let b := (∑ i, (a.coeff i : ℝ) * (v i : ℝ)) + a.constant
    match a.cmp with
    | .lt => x < b
    | .le => x ≤ b
    | .eq => x = b
    | .ge => x ≥ b
    | .gt => x > b

/-- The sign test for a parameter partition (`true` marks upper bounds). For `<` and `≤`,
upper coefficients must be nonnegative and lower coefficients nonpositive; for `>` and `≥`
the signs reverse. Read equality as the conjunction of the two weak inequalities, so that
both sign tests apply. Definition 2 lists the inequality cases; §7.2 splits equality this way.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 2, §7.2, p. 25)][andre2022opacity]. -/
def Atom.Respects {h m : ℕ} (a : Atom h m) (upper : Fin m → Bool) : Prop :=
  ∀ i,
    let c := if upper i then a.coeff i else -a.coeff i
    match a.cmp with
    | .le | .lt => 0 ≤ c
    | .ge | .gt => c ≤ 0
    | .eq => c = 0

/-- A discrete edge with its enabling guard, action and simultaneous reset set. The list
of reset clocks is interpreted by membership.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 1)][andre2022opacity]. -/
structure Edge (locations actions clocks params : ℕ) where
  src : Fin locations
  guard : List (Atom clocks params)
  action : Fin actions
  resets : List (Fin clocks)
  dst : Fin locations

end ParametricTimedAutomaton

/-- A parametric timed automaton with finite numbered alphabets of locations, actions,
clocks and parameters, one start and one final location, one invariant per location and a
finite edge table. Repeated entries in the table have no effect on the transition relation.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 1)][andre2022opacity]. -/
structure ParametricTimedAutomaton where
  locations : ℕ
  actions : ℕ
  clocks : ℕ
  params : ℕ
  start : Fin locations
  final : Fin locations
  invariant : Fin locations → List (ParametricTimedAutomaton.Atom clocks params)
  edges : List (ParametricTimedAutomaton.Edge locations actions clocks params)

namespace ParametricTimedAutomaton

variable (A : ParametricTimedAutomaton)

/-- An L/U-PTA admits one partition into lower and upper parameters satisfying the sign
rules simultaneously for all invariant and edge atoms, expanding equality into both bounds.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 2, §7.2)][andre2022opacity]. -/
def IsLU : Prop :=
  ∃ upper : Fin A.params → Bool,
    (∀ l, ∀ a ∈ A.invariant l, a.Respects upper) ∧
    ∀ e ∈ A.edges, ∀ a ∈ e.guard, a.Respects upper

variable (v : Fin A.params → NNRat)

/-- The instantiated automaton's delay-edge transitions. The old invariant holds throughout
the delay, including both endpoints; the guard is checked before resets and the destination
invariant after resets. Each label records the whole edge, including its action.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 4)][andre2022opacity]. -/
def toLTS : LTS (TimedAutomaton.Config (Fin A.locations) (Fin A.clocks))
    (NNReal × Edge A.locations A.actions A.clocks A.params) where
  Tr s label t :=
    let d := label.1
    let e := label.2
    let μ := s.2.shift d
    e ∈ A.edges ∧ s.1 = e.src ∧ t.1 = e.dst ∧
      (∀ u : NNReal, u ≤ d → Satisfies v (s.2.shift u) (A.invariant s.1)) ∧
      Satisfies v μ e.guard ∧ t.2 = μ.reset {x | x ∈ e.resets} ∧
      Satisfies v t.2 (A.invariant t.1)

/-- A finite run reaching `target` with location list `route` (both endpoints included) and
elapsed time `d`, the sum of the delays. Even the zero-edge run must start in a valid state
with every clock zero.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§3.2.2, pp. 8–9)][andre2022opacity]. -/
def RunTo (target : Fin A.locations) (route : List (Fin A.locations)) (d : NNReal) : Prop :=
  let zero := ClockValuation.zero (Fin A.clocks)
  Satisfies v zero (A.invariant A.start) ∧
    ∃ labels μ states, (A.toLTS v).Execution (A.start, zero) labels (target, μ) states ∧
      route = states.map Prod.fst ∧ d = (labels.map Prod.fst).sum

variable (secret : Fin A.locations)

/-- Durations of runs ending at `target` that visit `secret` with no `target` strictly
before that visit. There is no restriction on the suffix, and the visit may be at either end.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§3.2.2 and §4.1)][andre2022opacity]. -/
def durationsVia (target : Fin A.locations) : Set NNReal :=
  {d | ∃ pre post, target ∉ pre ∧ A.RunTo v target (pre ++ secret :: post) d}

/-- Durations of runs ending at `target` that avoid `secret` throughout, endpoints included.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§3.2.2 and §4.1)][andre2022opacity]. -/
def durationsAvoiding (target : Fin A.locations) : Set NNReal :=
  {d | ∃ route, secret ∉ route ∧ A.RunTo v target route d}

/-- Every time in `D` admits both a run through the private location and a run avoiding it,
ending at the designated final location. The empty set of times is allowed.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 9)][andre2022opacity]. -/
def OpaqueFor (D : Set NNReal) : Prop :=
  D ⊆ A.durationsVia v secret A.final ∩ A.durationsAvoiding v secret A.final

/-- Full timed opacity is equality of the two duration sets for the final location.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 10)][andre2022opacity]. -/
def FullyOpaque : Prop :=
  A.durationsVia v secret A.final = A.durationsAvoiding v secret A.final

/-- If no finite run reaches the final location, full opacity holds: both sets are empty.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 10)][andre2022opacity]; derived here. -/
theorem fullyOpaque_of_unreachable (h : ∀ route d, ¬ A.RunTo v A.final route d) :
    A.FullyOpaque v secret := by
  unfold FullyOpaque
  ext d
  constructor
  · rintro ⟨pre, post, -, hr⟩
    exact (h _ _ hr).elim
  · rintro ⟨route, -, hr⟩
    exact (h _ _ hr).elim

/-- Opacity for a nonempty time set is possible exactly when the two sets share a duration.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 9)][andre2022opacity]; derived here. -/
theorem exists_opaqueFor_iff :
    (∃ D : Set NNReal, D.Nonempty ∧ A.OpaqueFor v secret D) ↔
      (A.durationsVia v secret A.final ∩ A.durationsAvoiding v secret A.final).Nonempty :=
  ⟨fun ⟨_, h, hs⟩ => h.mono hs, fun h => ⟨_, h, Set.Subset.rfl⟩⟩

/-- Timed opacity emptiness: no nonnegative rational valuation permits opacity for even
one nonempty set of execution times.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§6, p. 18)][andre2022opacity]. -/
def OpacityEmpty : Prop :=
  ¬ ∃ (w : Fin A.params → NNRat) (D : Set NNReal), D.Nonempty ∧ A.OpaqueFor w secret D

/-- Full timed opacity emptiness: no nonnegative rational valuation gives full opacity.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§7, p. 21)][andre2022opacity]. -/
def FullOpacityEmpty : Prop :=
  ¬ ∃ w : Fin A.params → NNRat, A.FullyOpaque w secret

/-- Finite input for the opacity problems. Encode the four sizes, endpoints, private location,
invariants in location order and edge list. Each atom records its clock, comparison tag
(`<`, `≤`, `=`, `≥`, `>` in order), coefficient list in parameter order and constant.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Def. 1, §§4.2, 6, 7)][andre2022opacity].
The tuple and list coding is defined here. -/
def inputCode : ℕ :=
  let tag : Probability.Cmp → ℕ
    | .lt => 0 | .le => 1 | .eq => 2 | .ge => 3 | .gt => 4
  let guardCode := fun g : List (Atom A.clocks A.params) =>
    g.map fun a => (a.clock.val, tag a.cmp, List.ofFn a.coeff, a.constant)
  let tab := A.edges.map fun e =>
    (e.src.val, guardCode e.guard, e.action.val, e.resets.map Fin.val, e.dst.val)
  Encodable.encode (A.locations, A.actions, A.clocks, A.params, A.start.val, A.final.val,
    secret.val, List.ofFn (fun l => guardCode (A.invariant l)), tab)

/-- A finite description of a nonparametric duration set. Each triple `(point, m, c)`
contributes, for every natural `n`, the point `m + c*n` if `point` is true and the open
unit interval starting there otherwise. Step zero gives a single point or interval.
The list denotes the union of these sets.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§5.1.2, p. 16)][andre2022opacity].
The list encoding of the disjunction is defined here. -/
def durationSet (code : List (Bool × ℕ × ℕ)) : Set NNReal :=
  {d | ∃ (point : Bool) (m c : ℕ), (point, m, c) ∈ code ∧ ∃ n : ℕ,
    let t : NNReal := ↑(m + c * n)
    if point then d = t else t < d ∧ d < t + 1}

end ParametricTimedAutomaton

end Cslib.Timed
