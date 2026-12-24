/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Modal.Kripke
public import CSLibExt.Logics.Modal.ProbabilisticMuCalculus
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.FixedPoints

/-!
# The threshold μp-calculus

Qualitative and quantitative formulas share a unit-interval semantics on a finitely branching
labelled Markov chain. A qualitative formula can be used quantitatively, and a threshold test
turns a quantitative formula back into a qualitative one. Negation is allowed only on atoms,
so every occurrence of a fixed-point variable is positive. Truth degrees and the expectation
behind probabilistic next are those of `Cslib.Modal.ProbabilisticMuCalculus`.

Source: P. Castro, C. Kilmurray and N. Piterman, *Tractable Probabilistic μ-Calculus that
Expresses Probabilistic Temporal Logics*, STACS 2015, pp. 211–223, §2 and §3,
<https://doi.org/10.4230/LIPIcs.STACS.2015.211>.
-/

@[expose] public section

namespace Cslib.Modal.ThresholdMuP

open scoped ENNReal
open ProbabilisticMuCalculus (Degree expectation)

/-- A probability bound is a strict or non-strict comparison with a degree in `[0,1]`.
Source: Castro, Kilmurray and Piterman, §3, grammar (1). -/
inductive Bound where
  | strict (a : Degree)
  | nonstrict (a : Degree)

/-- `d` meets a bound if it is greater than, respectively at least, the cutoff. -/
def Bound.Holds (b : Bound) (d : Degree) : Prop :=
  match b with
  | .strict a => a < d
  | .nonstrict a => a ≤ d

/-- Increasing the degree cannot make a satisfied probability bound fail. -/
theorem Bound.holds_mono (b : Bound) {d e : Degree} (hde : d ≤ e) (h : b.Holds d) :
    b.Holds e := by
  cases b with
  | strict a => exact lt_of_lt_of_le h hde
  | nonstrict a => exact le_trans h hde

/-- The qualitative and quantitative formula sorts. -/
inductive Kind where
  | qualitative
  | quantitative

open Kind

/-- **The threshold μp-calculus.** `Formula Atom k n` is a formula of sort `k` over `Atom`,
with `n` available variable slots. Qualitative formulas have atoms, their negations, binary
Boolean connectives, probability bounds on quantitative formulas, and least and greatest
fixed-point binders. Quantitative formulas have an explicit inclusion of qualitative formulas,
variables, binary connectives, existential, universal and probabilistic next, and the two
fixed-point binders. A binder uses de Bruijn index zero for its new variable and shifts older
indices; a closed qualitative formula has zero available slots.

Source: Castro, Kilmurray and Piterman, §3, grammar (1), pp. 213–214. -/
inductive Formula (Atom : Type*) : Kind → ℕ → Type _ where
  | atom {n : ℕ} (p : Atom) : Formula Atom qualitative n
  | negAtom {n : ℕ} (p : Atom) : Formula Atom qualitative n
  | conj {k : Kind} {n : ℕ} (left right : Formula Atom k n) : Formula Atom k n
  | disj {k : Kind} {n : ℕ} (left right : Formula Atom k n) : Formula Atom k n
  | threshold {n : ℕ} (f : Formula Atom quantitative n) (b : Bound) : Formula Atom qualitative n
  | ofQualitative {n : ℕ} (f : Formula Atom qualitative n) : Formula Atom quantitative n
  | var {n : ℕ} (i : Fin n) : Formula Atom quantitative n
  | diamond {n : ℕ} (f : Formula Atom quantitative n) : Formula Atom quantitative n
  | box {n : ℕ} (f : Formula Atom quantitative n) : Formula Atom quantitative n
  | next {n : ℕ} (f : Formula Atom quantitative n) : Formula Atom quantitative n
  | mu {k : Kind} {n : ℕ} (f : Formula Atom k (n + 1)) : Formula Atom k n
  | nu {k : Kind} {n : ℕ} (f : Formula Atom k (n + 1)) : Formula Atom k n

/-- A formula of the logic, in the source's terminology, is a closed qualitative formula. -/
abbrev Sentence (Atom : Type*) := Formula Atom qualitative 0

/-- A labelled countable-state Markov chain in which each transition PMF has finite support.
Source: Castro, Kilmurray and Piterman, §2, p. 212. -/
structure Model (State Atom : Type*) [Countable State] extends
    Cslib.Probabilistic.DTMC State Atom where
  /-- The set of states reachable with positive probability in one step is finite. -/
  finiteSupport : ∀ s, (transition s).support.Finite

variable {State Atom : Type*} [Countable State]

/-- The underlying Kripke model has positive-probability accessibility and the DTMC's valuation. -/
def Model.kripke (M : Model State Atom) : KripkeModel State Atom where
  nonempty_world := ⟨M.initial⟩
  rel s t := 0 < M.transition s t
  valuation s p := p ∈ M.label s

/-- The finite set of positive-probability successors of `s`. -/
noncomputable def Model.successors (M : Model State Atom) (s : State) : Finset State :=
  (M.finiteSupport s).toFinset

/-- Membership in the finite successor set is the underlying Kripke accessibility relation. -/
@[simp] theorem Model.mem_successors (M : Model State Atom) (s t : State) :
    t ∈ M.successors s ↔ M.kripke.rel s t := by
  simp only [successors, Set.Finite.mem_toFinset, PMF.mem_support_iff, kripke, pos_iff_ne_zero]

/-- A transition PMF always has a positive-probability successor. -/
theorem Model.successors_nonempty (M : Model State Atom) (s : State) :
    (M.successors s).Nonempty := by
  obtain ⟨t, ht⟩ := (M.transition s).support_nonempty
  exact ⟨t, (M.finiteSupport s).mem_toFinset.mpr ht⟩

/-- The transition mass on the finite successor set sums to one. -/
theorem Model.sum_transition (M : Model State Atom) (s : State) :
    ∑ t ∈ M.successors s, M.transition s t = 1 := by
  have hz (t : State) (ht : t ∉ M.successors s) : M.transition s t = 0 := by
    simpa [successors, PMF.mem_support_iff] using ht
  exact (tsum_eq_sum hz).symm.trans (M.transition s).tsum_coe

/-- The probabilistic-next operator at `s` is the expectation of a state valuation under the
one-step distribution `M.transition s`. Source: Castro, Kilmurray and Piterman, §3, p. 214. -/
noncomputable def Model.nextDegree (M : Model State Atom) (s : State) :
    (State → Degree) →o Degree :=
  expectation (M.transition s)

/-- **Probabilistic next as a finite sum.** The probabilistic-next value at `s` is the sum, over
the finite set of positive-probability successors, of their values weighted by one-step
probabilities. Source: Castro, Kilmurray and Piterman, §3, p. 214, which defines probabilistic
next by this sum; here it is derived from the expectation. -/
theorem Model.nextDegree_apply (M : Model State Atom) (s : State) (f : State → Degree) :
    (M.nextDegree s f : ℝ≥0∞) = ∑ t ∈ M.successors s, M.transition s t * (f t : ℝ≥0∞) := by
  have hz (t : State) (ht : t ∉ M.successors s) : M.transition s t * (f t : ℝ≥0∞) = 0 := by
    have h0 : M.transition s t = 0 := by simpa [successors, PMF.mem_support_iff] using ht
    rw [h0, zero_mul]
  exact tsum_eq_sum hz

open Classical in
/-- The truth degree `1` when a proposition holds, and `0` otherwise. -/
noncomputable def indicator (p : Prop) : Degree := if p then ⊤ else ⊥

/-- Implication between propositions gives the corresponding inequality of indicators. -/
theorem indicator_mono {p q : Prop} (h : p → q) : indicator p ≤ indicator q := by
  by_cases hp : p
  · simp [indicator, hp, h hp]
  · simp [indicator, hp]

/-- Vary the innermost variable of an indexed formula body, keeping the outer slots fixed. -/
def binderBody {A : Type*} [Preorder A] {n : ℕ} (body : (Fin (n + 1) → A) →o A)
    (ρ : Fin n → A) : A →o A :=
  ⟨fun x => body (Fin.cons x ρ), fun _ _ h => body.monotone (Fin.cons_le_cons.mpr ⟨h, le_rfl⟩)⟩

/-- Interpret a formula as a monotone map from environments to state truth degrees. Atoms and
negated atoms use the underlying Kripke valuation and its complement. Variables read their slot;
conjunction and disjunction are pointwise minimum and maximum. Diamond and box take the maximum
and minimum over the nonempty finite set of successors. Probabilistic next takes the weighted
successor sum. A threshold has degree `1` exactly when its comparison holds, and the qualitative
inclusion does not change the value. Both fixed-point binders vary their bound value over the
full pointwise lattice `State → Degree` and apply `OrderHom.lfp` or `OrderHom.gfp`.

Source: Castro, Kilmurray and Piterman, §3, p. 214. -/
noncomputable def denote (M : Model State Atom) {k : Kind} {n : ℕ} (f : Formula Atom k n) :
    (Fin n → State → Degree) →o (State → Degree) := by
  induction f with
  | atom p => exact ⟨fun _ s => indicator (M.kripke.valuation s p), fun _ _ _ => le_rfl⟩
  | negAtom p => exact ⟨fun _ s => indicator (¬ M.kripke.valuation s p), fun _ _ _ => le_rfl⟩
  | conj _ _ left right => exact left ⊓ right
  | disj _ _ left right => exact left ⊔ right
  | threshold _ b body =>
    refine ⟨fun ρ s => indicator (b.Holds (body ρ s)), ?_⟩
    intro ρ σ h s
    exact indicator_mono (b.holds_mono (body.monotone h s))
  | ofQualitative _ body => exact body
  | var i => exact ⟨fun ρ => ρ i, fun _ _ h => h i⟩
  | diamond _ body =>
    exact ⟨fun ρ s => (M.successors s).sup' (M.successors_nonempty s) (body ρ),
      fun _ _ h _ => Finset.sup'_mono_fun fun t _ => body.monotone h t⟩
  | box _ body =>
    exact ⟨fun ρ s => (M.successors s).inf' (M.successors_nonempty s) (body ρ),
      fun _ _ h _ => Finset.inf'_mono_fun fun t _ => body.monotone h t⟩
  | next _ body =>
    exact ⟨fun ρ s => M.nextDegree s (body ρ),
      fun _ _ h s => (M.nextDegree s).monotone (body.monotone h)⟩
  | mu _ body =>
    exact ⟨fun ρ => (binderBody body ρ).lfp,
      fun _ _ h => OrderHom.lfp.mono fun _ => body.monotone (Fin.cons_le_cons.mpr ⟨le_rfl, h⟩)⟩
  | nu _ body =>
    exact ⟨fun ρ => (binderBody body ρ).gfp,
      fun _ _ h => OrderHom.gfp.mono fun _ => body.monotone (Fin.cons_le_cons.mpr ⟨le_rfl, h⟩)⟩

end Cslib.Modal.ThresholdMuP
