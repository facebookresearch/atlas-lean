/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import MathlibExt.Combinatorics.Tree.WeightedLeafDistance
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Two-state TKF91 insertion–deletion on a tree

Edge lengths are elapsed time, with no conversion to expected substitutions per site.
The immortal link is implicit; gap `0` is immediately after it. Persistent site identifiers
follow Legried–Roch, Section 2.2: a repeated digit is inserted at the beginning of its
run, and deletion removes the first identity of the selected equal-digit run. Substitution
preserves identity. These identifiers define the source's homology convention within runs;
they do not recover the unobservable literal genealogy. The sequence-state chain observes
only the digits.
The jump–hold construction realizes the exponential race of independent local events;
resampling to the current digit remains an event, but is not a sequence-state departure.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.TKF91TreeWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Process
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution
open scoped ENNReal

/-- All finite binary words, including `[]`, each preceded by an implicit immortal link. -/
abbrev Word := List Bool

instance : MeasurableSpace Word := ⊤
instance : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩

/-- A site's founding edge address and serial number. Root sites have address `[]`. -/
abbrev SiteId := List Bool × ℕ

/-- A fresh serial counter and the ordered ordinary sites with persistent identifiers. -/
abbrev State := ℕ × List (SiteId × Bool)

instance : MeasurableSpace State := ⊤
instance : MeasurableSingletonClass State := ⟨fun _ => trivial⟩

/-- The observed word, forgetting the counter and ancestry. -/
def word (s : State) : Word := s.2.map Prod.snd

/-- Label root sites by their initial positions, reserving subsequent serial numbers. -/
def initial (σ : Word) : State :=
  (σ.length, σ.mapIdx (fun i b => (([], i), b)))

/-- Positive substitution, insertion and deletion rates in Legried–Roch's time units. -/
structure Rates where
  η : ℝ
  lambda : ℝ
  μ : ℝ
  η_pos : 0 < η
  lambda_pos : 0 < lambda
  μ_pos : 0 < μ

/-- State-dependent finite event type: resampling with its new digit, deletion, or birth
with its new digit. Birth gap `i + 1` is immediately after ordinary site `i`. -/
abbrev Event (s : State) :=
  (Fin s.2.length × Bool) ⊕ (Fin s.2.length ⊕ (Fin (s.2.length + 1) × Bool))

/-- The marked local rates: resampling a site to digit `b` at rate `η π(b)`, deleting a site at
rate `μ`, and a birth with digit `b` at a gap at rate `λ π(b)`; a `PMF Bool` supplies normalized
nonnegative letter probabilities. -/
noncomputable def eventRate (r : Rates) (π : PMF Bool) (s : State) : Event s → ℝ
  | .inl (_, b) => r.η * (π b).toReal
  | .inr (.inl _) => r.μ
  | .inr (.inr (_, b)) => r.lambda * (π b).toReal

/-- All marked local rates are nonnegative. -/
theorem eventRate_nonneg (r : Rates) (π : PMF Bool) (s : State) (e : Event s) :
    0 ≤ eventRate r π s e := by
  rcases e with ⟨i, b⟩ | (i | ⟨i, b⟩)
  · exact mul_nonneg r.η_pos.le ENNReal.toReal_nonneg
  · exact r.μ_pos.le
  · exact mul_nonneg r.lambda_pos.le ENNReal.toReal_nonneg

/-- For a digit `b`, the index where the maximal run of `b`'s ending just left of gap `k`
begins (`k` itself if site `k - 1` is not `b`). Deleting site `k` uses its digit; inserting
digit `b` at gap `k` uses `b`. This is Legried–Roch's Section 2.2 convention. -/
def runStart (s : State) (k : ℕ) (b : Bool) : ℕ :=
  k - ((s.2.take k).reverse.takeWhile (fun a => a.2 == b)).length

/-- Resampling preserves identity. Deletion removes the first identity of the selected run;
insertion places its fresh edge identity at the beginning of the resulting equal-digit run.
Only insertion advances the counter. -/
def successor (edge : List Bool) (s : State) : Event s → State
  | .inl (i, b) => (s.1, s.2.modify i.val (fun a => (a.1, b)))
  | .inr (.inl i) => (s.1, s.2.eraseIdx (runStart s i.val (s.2.get i).2))
  | .inr (.inr (i, b)) => (s.1 + 1, s.2.insertIdx (runStart s i.val b) ((edge, s.1), b))

/-- The finite-event jump law `EventJumpHold.jumpPMF`, applied to the local event type at each
state with rates `eventRate` and successors `successor`. Its pushforward sums event
probabilities with the same successor. -/
noncomputable def jumpLaw (edge : List Bool) (r : Rates) (π : PMF Bool) (s : State) : PMF State :=
  EventJumpHold.jumpPMF (fun e _ => eventRate r π s e)
    (fun e _ => successor edge s e) (fun e _ => eventRate_nonneg r π s e) s

/-- Rate of the next event, including same-digit resampling (`EventJumpHold.holdRate`). -/
noncomputable def holdingRate (r : Rates) (π : PMF Bool) (s : State) : ℝ :=
  EventJumpHold.holdRate (fun e (_ : State) => eventRate r π s e) s

/-- The jump–hold driving space: a transition choice and a clock value for each step. -/
abbrev Input := ℕ → (State → State) × ℝ

/-- Sequence-state generator, aggregating local events and excluding self events from its
diagonal exit rate. -/
noncomputable def generator (r : Rates) (π : PMF Bool) (σ τ : Word) : ℝ :=
  let s := initial σ
  if σ = τ then
    -(∑ e : Event s, if word (successor [] s e) = σ then 0 else eventRate r π s e)
  else
    ∑ e : Event s, if word (successor [] s e) = τ then eventRate r π s e else 0

/-- The sequence transition law obtained from the countable-state jump–hold path construction. -/
noncomputable def transition (r : Rates) (π : PMF Bool) (t : ℝ) (σ : Word) : Measure Word :=
  (JumpHold.inputMeasure (jumpLaw [] r π)).map
    (fun ω => word (JumpHold.path (holdingRate r π) (initial σ) ω t))

/-- Independent letters conditional on a given length, including the empty product at `0`. -/
noncomputable def iidWordLaw (π : PMF Bool) (m : ℕ) : Measure Word :=
  (Measure.pi (fun _ : Fin m => π.toMeasure)).map List.ofFn

/-- The value `1 - λ/μ` (for `λ < μ`), the success probability of the stationary length law
`(1 - λ/μ)(λ/μ)^M` of Legried–Roch, eq. (1). -/
noncomputable def lengthParameter (r : Rates) (h : r.lambda < r.μ) : unitInterval :=
  ⟨1 - r.lambda / r.μ, by
    constructor
    · exact sub_nonneg.mpr ((div_lt_one r.μ_pos).mpr h).le
    · exact sub_le_self _ (div_nonneg r.lambda_pos.le r.μ_pos.le)⟩

/-- Geometric length mixed with the independent-letter law, using Mathlib's geometric measure. -/
noncomputable def stationaryLaw (r : Rates) (π : PMF Bool) (h : r.lambda < r.μ) : Measure Word :=
  Measure.sum (fun m : ℕ =>
    geometricMeasure (lengthParameter r h) {m} • iidWordLaw π m)

/-- Nonnegative elapsed edge times. `RTree` represents finite rooted binary trees. -/
def lengthsNonneg : RTree Unit → Prop
  | .leaf _ => True
  | .node a l b q => 0 ≤ a ∧ lengthsNonneg l ∧ 0 ≤ b ∧ lengthsNonneg q

/-- All root-to-leaf elapsed times agree. Zero-length edges are allowed. -/
def Ultrametric (T : RTree Unit) : Prop :=
  lengthsNonneg T ∧ ∃ h : ℝ, ∀ x ∈ T.leaves, x.2.1 = h

/-- An address names an edge by its child, and `t` is time from its parent. The empty
address at time `0` names the root. Both endpoints and every interior edge point are included. -/
def ValidPoint : RTree Unit → List Bool → ℝ → Prop
  | _, [], t => t = 0
  | .leaf _, _ :: _, _ => False
  | .node a l b q, side :: rest, t =>
      if rest = [] then 0 ≤ t ∧ t ≤ (if side then b else a)
      else ValidPoint (if side then q else l) rest t

/-- Independent jump–hold inputs on all edge addresses. Unused addresses are harmless. -/
noncomputable def edgeLaw (r : Rates) (π : PMF Bool) : Measure (List Bool → Input) :=
  Measure.infinitePi (fun edge => JumpHold.inputMeasure (jumpLaw edge r π))

/-- Root word and edge inputs are independent; the root has the stationary sequence law. -/
noncomputable def treeLaw (r : Rates) (π : PMF Bool) (h : r.lambda < r.μ) :
    Measure (Word × (List Bool → Input)) :=
  (stationaryLaw r π h).prod (edgeLaw r π)

/-- Run each edge for its elapsed length from its parent's decorated sequence; at an interior
point run the final edge only for `t`. The values at invalid points are unused. -/
noncomputable def evolve (r : Rates) (π : PMF Bool) :
    RTree Unit → List Bool → State → (List Bool → Input) → List Bool → ℝ → State
  | _, _, s, _, [], _ => s
  | .leaf _, _, s, _, _ :: _, _ => s
  | .node a l b q, addr, s, ω, side :: rest, t =>
      let edge := addr ++ [side]
      if rest = [] then JumpHold.path (holdingRate r π) s (ω edge) t
      else evolve r π (if side then q else l) edge
        (JumpHold.path (holdingRate r π) s (ω edge) (if side then b else a)) ω rest t

/-- The decorated sequence at a point, with the stationary root word labelled canonically. -/
noncomputable def observation (r : Rates) (π : PMF Bool) (T : RTree Unit)
    (z : Word × (List Bool → Input)) (p : List Bool) (t : ℝ) : State :=
  evolve r π T [] (initial z.1) z.2 p t

/-- Ancestor order on valid tree points, including chronological order within an edge. -/
def Ancestor (p : List Bool) (t : ℝ) (q : List Bool) (u : ℝ) : Prop :=
  p.IsPrefix q ∧ (p = q → t ≤ u)

/-- Two occurrences have the same ordinary-site identity under the Section 2.2 run convention.
Substitution preserves it. -/
def SameSite (s : State) (i : Fin s.2.length)
    (q : State) (j : Fin q.2.length) : Prop :=
  (s.2.get i).1 = (q.2.get j).1

/-- Homology under the Section 2.2 run convention requires a common ordinary-site identity at
a common ancestral point, surviving along both branches. The immortal link cannot witness it.
Within repeated runs these are convention-based identities, not literal genealogy. -/
def Homologous (r : Rates) (π : PMF Bool) (T : RTree Unit)
    (z : Word × (List Bool → Input)) (p : List Bool) (t : ℝ)
    (i : Fin (observation r π T z p t).2.length) (q : List Bool) (u : ℝ)
    (j : Fin (observation r π T z q u).2.length) : Prop :=
  ∃ a v, ValidPoint T a v ∧ Ancestor a v p t ∧ Ancestor a v q u ∧
    ∃ k : Fin (observation r π T z a v).2.length,
      SameSite (observation r π T z a v) k (observation r π T z p t) i ∧
      SameSite (observation r π T z a v) k (observation r π T z q u) j

/-- A multiple alignment is an order-preserving placement of each sequence's sites into
common columns. Unoccupied entries are gaps; every column has at least one site. -/
structure Alignment {n : ℕ} (sequences : Fin n → State) where
  width : ℕ
  column : (v : Fin n) → Fin (sequences v).2.length → Fin width
  ordered : ∀ v, StrictMono (column v)
  covered : ∀ c, ∃ v i, column v i = c

/-- A true alignment puts exactly the pairs sharing a Section 2.2 convention-based identity
in common columns. For observations of this process, `tkf91_tree` states, as a wanted result,
that this agrees with homology. -/
def TrueAlignment {n : ℕ} {sequences : Fin n → State} (A : Alignment sequences) : Prop :=
  ∀ v w, v ≠ w → ∀ i j,
    A.column v i = A.column w j ↔ SameSite (sequences v) i (sequences w) j

/-- **Two-state TKF91 on a tree.** Positive rates and a binary probability law define the
nonexplosive continuous-time chain of independent local substitutions, deletions and births,
including births from the immortal link. Its sequence generator aggregates events sharing a
destination. Its exit rate from `σ`, excluding same-digit resampling, is
`λ(|σ|+1) + μ|σ| + η π(1) |σ|₀ + η π(0) |σ|₁`, where `|σ|₀` and `|σ|₁` count the digits `0`
(`false`) and `1` (`true`) (Legried–Roch, eq. (2) and appendix Lemma 6). When `λ < μ`, its
stationary length
is geometric, conditional letters are independent with law `π`, and the length tail above `L`
is `(λ / μ)^(L+1)`. The stationary sequence law is invariant under `transition` at every
nonnegative time. Starting a finite rooted binary ultrametric tree at stationarity and using
independent edge inputs gives this stationary law at every point. Site identities follow
Legried–Roch's Section 2.2 convention: repeated insertions place the fresh identity at the
beginning of the equal-digit run, and deletions remove its first identity, regardless of the
selected gap or site. Substitution preserves identity; `Homologous` and `TrueAlignment` use
these convention-based identities rather than unobservable literal genealogy within repeated
runs. Almost surely, at every valid point the site identifiers are distinct; two sites are
`Homologous` exactly when they share an identifier (`SameSite`); and an alignment of
observations at valid points is a `TrueAlignment` exactly when its columns hold the
homologous pairs (Section 2.2).

The rooted binary tree condition follows the source's Section 2.1; finiteness is represented
by `RTree`. Edge lengths are time units, including zero, without substitution-rate rescaling.
The empty word is included, as required by the geometric law at length zero.

Sources: B. Legried and S. Roch, "Pairwise sequence alignment at arbitrarily large evolutionary
distance", Annals of Applied Probability 34 (2024), 2714–2732,
https://doi.org/10.1214/23-aap2009; arXiv:2207.12543, Section 2.1, Definition 1 and equation (1),
Section 2.2 (homology and true alignment), and appendix Lemma 6 (total rate).
J. L. Thorne, H. Kishino and J. Felsenstein, "An evolutionary model for maximum likelihood
alignment of DNA sequences", Journal of Molecular Evolution 33 (1991), 114–124,
https://doi.org/10.1007/BF02193625. -/
public theorem_wanted tkf91_tree (r : Rates) (π : PMF Bool) :
    (∀ edge s, ∀ᵐ ω ∂JumpHold.inputMeasure (jumpLaw edge r π),
      Tendsto (JumpHold.jumpTime (holdingRate r π) s ω) atTop atTop) ∧
    (∀ t ≥ 0, ∀ σ, IsProbabilityMeasure (transition r π t σ)) ∧
    (∀ a ≥ 0, ∀ b ≥ 0, ∀ σ,
      transition r π (a + b) σ = (transition r π a σ).bind (transition r π b)) ∧
    (∀ σ τ, HasDerivWithinAt (fun t => (transition r π t σ).real {τ})
      (generator r π σ τ) (Set.Ici 0) 0) ∧
    (∀ σ, Summable (fun τ => if τ = σ then 0 else generator r π σ τ) ∧
      (∑' τ, if τ = σ then 0 else generator r π σ τ) =
        r.lambda * (σ.length + 1) + r.μ * σ.length +
          r.η * (π true).toReal * σ.count false +
          r.η * (π false).toReal * σ.count true) ∧
    (∀ h : r.lambda < r.μ,
      IsProbabilityMeasure (stationaryLaw r π h) ∧
      (∀ t ≥ 0, (stationaryLaw r π h).bind (transition r π t) = stationaryLaw r π h) ∧
      (∀ m : ℕ, (stationaryLaw r π h).real {σ | σ.length = m} =
        (1 - r.lambda / r.μ) * (r.lambda / r.μ) ^ m) ∧
      (∀ m : ℕ, (stationaryLaw r π h)[|{σ | σ.length = m}] = iidWordLaw π m) ∧
      (∀ L : ℕ, (stationaryLaw r π h).real {σ | L < σ.length} =
        (r.lambda / r.μ) ^ (L + 1)) ∧
      (∀ T : RTree Unit, Ultrametric T →
        IsProbabilityMeasure (treeLaw r π h) ∧
        iIndepFun (fun edge z => z.2 edge) (treeLaw r π h) ∧
        IndepFun Prod.fst Prod.snd (treeLaw r π h) ∧
        (∀ p t, ValidPoint T p t →
          Measurable (fun z => observation r π T z p t) ∧
          (treeLaw r π h).map (fun z => word (observation r π T z p t)) =
            stationaryLaw r π h) ∧
        (∀ᵐ z ∂treeLaw r π h,
          (∀ p t, ValidPoint T p t →
            ((observation r π T z p t).2.map Prod.fst).Nodup ∧
            ∀ q u, ValidPoint T q u → ∀ i j,
              Homologous r π T z p t i q u j ↔
                SameSite (observation r π T z p t) i
                  (observation r π T z q u) j) ∧
          ∀ n : ℕ, 0 < n → ∀ (p : Fin n → List Bool) (t : Fin n → ℝ),
            (∀ v, ValidPoint T (p v) (t v)) →
            ∀ A : Alignment (fun v => observation r π T z (p v) (t v)),
              TrueAlignment A ↔ ∀ v w, v ≠ w → ∀ i j,
                A.column v i = A.column w j ↔
                  Homologous r π T z (p v) (t v) i (p w) (t w) j)))

end WantedExt.Biology.TKF91TreeWanted
