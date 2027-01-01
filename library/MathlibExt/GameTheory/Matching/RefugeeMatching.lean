/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Cast.WithTop
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Refugee matching with multidimensional knapsack constraints

The model of refugee matching with multidimensional knapsack constraints
(`refugeeMatchingPredicates`, moved here from `WantedExt` with its name, statement and docstring
unchanged, together with the declarations its statement uses), and Delacrétaz, Kominers and
Teytelboym's impossibility theorem: some markets, with one dimension and family sizes at most `2`,
admit no strategy-proof, individually rational and chain-efficient mechanism, and no strategy-proof,
individually rational and Pareto-efficient one.

## Main results

* `refugeeMatchingPredicates`: the model.
* `exists_not_strategyProof_individuallyRational_chainEfficient`: the theorem.

## Implementation notes

The predicates of `refugeeMatchingPredicates` are the defining conditions that `Predicates`
records. A matching is Pareto-efficient (`Predicates.IsParetoEfficient`) when no matching Pareto
dominates it; carrying out a Pareto-improving chain gives a matching that Pareto dominates, so a
Pareto-efficient matching is chain-efficient (`Predicates.isChainEfficient_of_isParetoEfficient`).

The market of the theorem is the source's counterexample (`dktPredicates`): families `0, …, 3`
and localities `1, …, 4` stand for the source's `f₁, …, f₄` and `ℓ₁, …, ℓ₄`, and locality `0` is
the null locality. Each family's preferences are a list of the localities, best first
(`prefOfList`), completing the source's partial lists with the remaining localities in increasing
order and the null locality last. Under the true preferences and under each of the two
misreports, individual rationality leaves a few matchings, decided by `decide`, and each of them
other than the source's is not chain-efficient, by an explicit Pareto-improving chain.

Public helpers: `assigned`, `IsStrictOrder`, `IsWeakPref` and `Predicates` (moved with the
model), `Predicates.IsParetoEfficient`, `Predicates.IsMechanismParetoEfficient`, the lemmas about
them, and the data of the market (`dktSize`, `dktCap`, `dktPrio`, `dktEndow`, `dktPredicates`,
`prefOfList`, `dktTrueList`, `dktTrue`, `dktLie₁`, `dktLie₂`).

## References

* D. Delacrétaz, S. D. Kominers and A. Teytelboym, *Matching mechanisms for refugee resettlement*,
  American Economic Review 113 (2023), 2689–2717, and its online appendix.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RefugeeMatchingWanted

open scoped BigOperators

/-- The families sent to `ℓ` by an assignment `μ : F → L`, that is, `{f | μ f = ℓ}` as a
`Finset` (`Finset.univ.filter (μ · = ℓ)`). The set `{f ∈ F | μ f = ℓ}` of families that an
assignment `μ : F → L` sends to locality `ℓ`, written `μ(ℓ)` on the page: the finite set of
all families `f` satisfying `μ f = ℓ`, for any assignment `μ : F → L` which need not be a
matching. -/
def assigned {F L : Type*} [Fintype F] [DecidableEq L]
    (μ : F → L) (ℓ : L) : Finset F :=
  Finset.univ.filter (fun f => μ f = ℓ)

/-- A strict order: irreflexive, transitive, and total on distinct elements. -/
def IsStrictOrder (α : Type*) (r : α → α → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, x ≠ y → r x y ∨ r y x)

/-- Weak preference: strict or equal. -/
def IsWeakPref {L : Type*} (pref : L → L → Prop) (ℓ ℓ' : L) : Prop :=
  pref ℓ ℓ' ∨ ℓ = ℓ'

/-- The refugee-matching predicates for finite families `F`, localities `L` with null locality
`nullLoc`, and dimensions `D`, where family `f` has size $\mathrm{size}\,f\,d$ and locality `ℓ` has
capacity $\mathrm{cap}\,\ell\,d$ in dimension `d`, and $\mathrm{endow} : F \to L$ is the endowment;
the locality priorities `prio` enter no predicate. Their defining conditions:
- `CanAccommodate ℓ G` iff `∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d`:
  summed sizes are at most the capacities in every dimension.
- `CanAccommodateAlongside ℓ f G` iff `CanAccommodate ℓ (insert f G)`.
- `IsMatching μ` iff every locality accommodates its assigned set:
  `∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)`.
- `IsPreferenceProfile pref` iff every `pref f` is a strict order ranking `nullLoc` last:
  `∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)`.
- `ParetoDominates pref μ μ'` iff `μ` is weakly preferred everywhere and strictly
  somewhere: `(∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))`.
- `ParetoWeak pref μ μ'` iff `ParetoDominates pref μ μ' ∨ μ = μ'`.
- `IsMechanism φ` iff `φ` maps valid profiles to matchings:
  `∀ pref, IsPreferenceProfile pref → IsMatching (φ pref)`.
- `IsStrategyProof φ` iff `IsMechanism φ` and no single-family valid misreport helps:
  for every valid `pref`, every family `f`, and every misreport `mis` with
  `IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)`,
  `¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)`.
- `IsIndividuallyRational pref μ` iff `IsMatching μ ∧ ParetoWeak pref μ endow`.
- `IsParetoImprovingChain pref μ n fams locs` iff `0 < n`, `Function.Injective fams`,
  `Function.Injective locs`, and the three chain conditions: (1)
  `pref (fams i₀) (locs i₀) (μ (fams i₀))` whenever `i₀.val = 0`; (2) whenever
  `j.val = i.val + 1`, `CanAccommodateAlongside (locs i) (fams i)
  ((assigned μ (locs i)).erase (fams j)) ∧ pref (fams j) (locs j) (locs i) ∧
  μ (fams j) = locs i`; (3) whenever `ilast.val + 1 = n` and `ifirst.val = 0`,
  `CanAccommodateAlongside (locs ilast) (fams ilast)
  ((assigned μ (locs ilast)).erase (fams ifirst))`.
- `IsChainEfficient pref μ` iff `IsMatching μ` and there is no Pareto-improving chain:
  `IsMatching μ ∧ ¬ ∃ n fams locs, IsParetoImprovingChain pref μ n fams locs`.
- `IsMechanismIR φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsIndividuallyRational pref (φ pref)`.
- `IsMechanismChainEfficient φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsChainEfficient pref (φ pref)`. -/
structure Predicates (F L D : Type*) [Fintype F] [DecidableEq F]
    [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
    (nullLoc : L) (size : F → D → ℕ) (cap : L → D → WithTop ℕ)
    (prio : L → F → F → Prop) (endow : F → L) where
  /-- `CanAccommodate ℓ G`: locality `ℓ` can accommodate the set `G` of families. -/
  CanAccommodate : L → Finset F → Prop
  canAccommodate_iff : ∀ ℓ G,
    CanAccommodate ℓ G ↔ ∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d
  /-- `CanAccommodateAlongside ℓ f G`: locality `ℓ` can accommodate family `f` alongside the set `G`
  of families. -/
  CanAccommodateAlongside : L → F → Finset F → Prop
  alongside_iff : ∀ ℓ f G,
    CanAccommodateAlongside ℓ f G ↔ CanAccommodate ℓ (insert f G)
  /-- `IsMatching μ`: the assignment `μ` of families to localities is a matching. -/
  IsMatching : (F → L) → Prop
  matching_iff : ∀ μ, IsMatching μ ↔ ∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)
  /-- `IsPreferenceProfile pref`: `pref` is a preference profile of the families. -/
  IsPreferenceProfile : (F → L → L → Prop) → Prop
  pref_iff : ∀ pref, IsPreferenceProfile pref ↔
    ∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)
  /-- `ParetoDominates pref μ μ'`: `μ` Pareto dominates `μ'` under `pref`. -/
  ParetoDominates : (F → L → L → Prop) → (F → L) → (F → L) → Prop
  pareto_iff : ∀ pref μ μ', ParetoDominates pref μ μ' ↔
    (∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))
  /-- `ParetoWeak pref μ μ'`: `μ` Pareto dominates `μ'` under `pref` or equals it. -/
  ParetoWeak : (F → L → L → Prop) → (F → L) → (F → L) → Prop
  paretoWeak_iff : ∀ pref μ μ',
    ParetoWeak pref μ μ' ↔ ParetoDominates pref μ μ' ∨ μ = μ'
  /-- `IsMechanism φ`: the map `φ` from preference profiles to assignments is a mechanism. -/
  IsMechanism : ((F → L → L → Prop) → (F → L)) → Prop
  mechanism_iff : ∀ φ, IsMechanism φ ↔
    ∀ pref, IsPreferenceProfile pref → IsMatching (φ pref)
  /-- `IsStrategyProof φ`: `φ` is a strategy-proof mechanism. -/
  IsStrategyProof : ((F → L → L → Prop) → (F → L)) → Prop
  strategyproof_iff : ∀ φ, IsStrategyProof φ ↔ IsMechanism φ ∧
    ∀ (pref : F → L → L → Prop) (_ : IsPreferenceProfile pref) (f : F)
      (mis : L → L → Prop),
      (IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)) →
      ¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)
  /-- `IsIndividuallyRational pref μ`: `μ` is an individually rational matching under `pref`. -/
  IsIndividuallyRational : (F → L → L → Prop) → (F → L) → Prop
  ir_iff : ∀ pref μ,
    IsIndividuallyRational pref μ ↔ IsMatching μ ∧ ParetoWeak pref μ endow
  /-- `IsParetoImprovingChain pref μ n fams locs`: the families `fams` and localities `locs` form a
  Pareto-improving chain of length `n` for `μ` under `pref`. -/
  IsParetoImprovingChain : (F → L → L → Prop) → (F → L) →
    (n : ℕ) → (Fin n → F) → (Fin n → L) → Prop
  chain_iff : ∀ pref μ n fams locs,
    IsParetoImprovingChain pref μ n fams locs ↔ 0 < n ∧
      Function.Injective fams ∧ Function.Injective locs ∧
      (∀ i0 : Fin n, i0.val = 0 → pref (fams i0) (locs i0) (μ (fams i0))) ∧
      (∀ i j : Fin n, j.val = i.val + 1 →
        CanAccommodateAlongside (locs i) (fams i)
          ((assigned μ (locs i)).erase (fams j)) ∧
        pref (fams j) (locs j) (locs i) ∧ μ (fams j) = locs i) ∧
      (∀ ilast ifirst : Fin n, ilast.val + 1 = n → ifirst.val = 0 →
        CanAccommodateAlongside (locs ilast) (fams ilast)
          ((assigned μ (locs ilast)).erase (fams ifirst)))
  /-- `IsChainEfficient pref μ`: `μ` is a chain-efficient matching under `pref`. -/
  IsChainEfficient : (F → L → L → Prop) → (F → L) → Prop
  chainEff_iff : ∀ pref μ, IsChainEfficient pref μ ↔
    IsMatching μ ∧ ¬ ∃ n fams locs, IsParetoImprovingChain pref μ n fams locs
  /-- `IsMechanismIR φ`: `φ` is an individually rational mechanism. -/
  IsMechanismIR : ((F → L → L → Prop) → (F → L)) → Prop
  mechIR_iff : ∀ φ, IsMechanismIR φ ↔ IsMechanism φ ∧
    ∀ pref, IsPreferenceProfile pref → IsIndividuallyRational pref (φ pref)
  /-- `IsMechanismChainEfficient φ`: `φ` is a chain-efficient mechanism. -/
  IsMechanismChainEfficient : ((F → L → L → Prop) → (F → L)) → Prop
  mechChainEff_iff : ∀ φ, IsMechanismChainEfficient φ ↔ IsMechanism φ ∧
    ∀ pref, IsPreferenceProfile pref → IsChainEfficient pref (φ pref)

-- The hypotheses are the model's conditions on a market; the predicates do not use them.
set_option linter.unusedVariables false in
/-- **Refugee matching with multidimensional knapsack constraints.** Returns the `Predicates`
bundle for finite families `F`, localities `L` with null locality `nullLoc` for the
unmatched, and dimensions `D`. Each family has a nonzero size vector `size f : D → ℕ`
(`hsize`); each locality has capacities `cap ℓ : D → WithTop ℕ` with `cap nullLoc = ⊤`
(`hnull`). Every family fits alone in some non-null locality (`hsome`). Fixed priorities
`prio ℓ` are strict orders (`IsStrictOrder`: irreflexive, transitive, total on distinct
elements) ranking first the families accommodated alone (`hprio`). The endowment `endow`
is a matching (`hendow`): every locality accommodates its `assigned` set.

The returned predicates are defined by: `CanAccommodate ℓ G` iff
`∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d`; `CanAccommodateAlongside ℓ f G`
iff `CanAccommodate ℓ (insert f G)`; `IsMatching μ` iff
`∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)`; `IsPreferenceProfile pref` iff every `pref f`
is a strict order ranking `nullLoc` last; `ParetoDominates pref μ μ'` iff
`(∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))`;
`ParetoWeak pref μ μ'` iff `ParetoDominates pref μ μ' ∨ μ = μ'`; `IsMechanism φ` iff
`φ` maps every valid profile to a matching; `IsStrategyProof φ` iff `IsMechanism φ`
and for every valid `pref`, family `f`, and valid misreport `mis` (a strict order
ranking `nullLoc` last),
`¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)`;
`IsIndividuallyRational pref μ` iff `IsMatching μ ∧ ParetoWeak pref μ endow`;
`IsParetoImprovingChain pref μ n fams locs` iff `0 < n`, `Function.Injective fams`,
`Function.Injective locs`, and (1) `ℓ₁ ≻_{f₁} μ(f₁)` at index `0`, (2) for successive
indices, `locs i` accommodates `fams i` alongside `assigned μ (locs i)` minus `fams j`
while `locs j ≻_{fams j} locs i` with `μ (fams j) = locs i`, and (3) `locs ilast`
accommodates `fams ilast` alongside `assigned μ (locs ilast)` minus `fams ifirst`;
`IsChainEfficient pref μ` iff `IsMatching μ` with no Pareto-improving chain;
`IsMechanismIR φ` iff `IsMechanism φ` and every selected matching is individually
rational; `IsMechanismChainEfficient φ` iff `IsMechanism φ` and every selected matching
is chain-efficient.

Sources: David Delacrétaz, Scott Duke Kominers and Alexander Teytelboym, "Matching
mechanisms for refugee resettlement", American Economic Review 113 (2023), 2689–2717,
Section II (the model) and Section III.B (endowments, individual rationality,
Definitions 1–2); read in the published article.
The source takes every capacity of a locality other than the null locality to be a nonnegative
integer; allowing `⊤` for such localities generalises it.
https://doi.org/10.1257/aer.20210096 -/
def refugeeMatchingPredicates (F L D : Type*) [Fintype F] [DecidableEq F]
    [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
    (nullLoc : L) (size : F → D → ℕ) (cap : L → D → WithTop ℕ)
    (prio : L → F → F → Prop) (endow : F → L)
    (hnull : ∀ d, cap nullLoc d = ⊤)
    (hsize : ∀ f, ∃ d, size f d ≠ 0)
    (hsome : ∀ f, ∃ ℓ, ℓ ≠ nullLoc ∧
      ∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d)
    (hprio : ∀ ℓ, IsStrictOrder F (prio ℓ) ∧
      ∀ f g, (∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d) →
        ¬ (∀ d, ((size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d) → prio ℓ f g)
    (hendow : ∀ ℓ, ∀ d,
      (((assigned endow ℓ).sum (fun f => size f d) : ℕ) : WithTop ℕ) ≤ cap ℓ d) :
    Predicates F L D nullLoc size cap prio endow :=
  let canAcc : L → Finset F → Prop := fun ℓ G =>
    ∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d
  let isMatching : (F → L) → Prop := fun μ => ∀ ℓ, canAcc ℓ (assigned μ ℓ)
  let isPref : (F → L → L → Prop) → Prop := fun pref =>
    ∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)
  let dom : (F → L → L → Prop) → (F → L) → (F → L) → Prop := fun pref μ μ' =>
    (∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))
  let mech : ((F → L → L → Prop) → (F → L)) → Prop := fun φ =>
    ∀ pref, isPref pref → isMatching (φ pref)
  let ir : (F → L → L → Prop) → (F → L) → Prop := fun pref μ =>
    isMatching μ ∧ (dom pref μ endow ∨ μ = endow)
  let chain : (F → L → L → Prop) → (F → L) → (n : ℕ) → (Fin n → F) → (Fin n → L) → Prop :=
    fun pref μ n fams locs => 0 < n ∧
      Function.Injective fams ∧ Function.Injective locs ∧
      (∀ i0 : Fin n, i0.val = 0 → pref (fams i0) (locs i0) (μ (fams i0))) ∧
      (∀ i j : Fin n, j.val = i.val + 1 →
        canAcc (locs i) (insert (fams i) ((assigned μ (locs i)).erase (fams j))) ∧
        pref (fams j) (locs j) (locs i) ∧ μ (fams j) = locs i) ∧
      (∀ ilast ifirst : Fin n, ilast.val + 1 = n → ifirst.val = 0 →
        canAcc (locs ilast) (insert (fams ilast) ((assigned μ (locs ilast)).erase (fams ifirst))))
  let ce : (F → L → L → Prop) → (F → L) → Prop := fun pref μ =>
    isMatching μ ∧ ¬ ∃ n fams locs, chain pref μ n fams locs
  { CanAccommodate := canAcc
    canAccommodate_iff := fun _ _ => Iff.rfl
    CanAccommodateAlongside := fun ℓ f G => canAcc ℓ (insert f G)
    alongside_iff := fun _ _ _ => Iff.rfl
    IsMatching := isMatching
    matching_iff := fun _ => Iff.rfl
    IsPreferenceProfile := isPref
    pref_iff := fun _ => Iff.rfl
    ParetoDominates := dom
    pareto_iff := fun _ _ _ => Iff.rfl
    ParetoWeak := fun pref μ μ' => dom pref μ μ' ∨ μ = μ'
    paretoWeak_iff := fun _ _ _ => Iff.rfl
    IsMechanism := mech
    mechanism_iff := fun _ => Iff.rfl
    IsStrategyProof := fun φ => mech φ ∧
      ∀ (pref : F → L → L → Prop) (_ : isPref pref) (f : F) (mis : L → L → Prop),
        (IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)) →
        ¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)
    strategyproof_iff := fun _ => Iff.rfl
    IsIndividuallyRational := ir
    ir_iff := fun _ _ => Iff.rfl
    IsParetoImprovingChain := chain
    chain_iff := fun _ _ _ _ _ => Iff.rfl
    IsChainEfficient := ce
    chainEff_iff := fun _ _ => Iff.rfl
    IsMechanismIR := fun φ => mech φ ∧ ∀ pref, isPref pref → ir pref (φ pref)
    mechIR_iff := fun _ => Iff.rfl
    IsMechanismChainEfficient := fun φ => mech φ ∧ ∀ pref, isPref pref → ce pref (φ pref)
    mechChainEff_iff := fun _ => Iff.rfl }

/-! ### Pareto efficiency and chain efficiency -/

namespace Predicates

variable {F L D : Type*} [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] [Fintype D]
  [DecidableEq D] {nullLoc : L} {size : F → D → ℕ} {cap : L → D → WithTop ℕ}
  {prio : L → F → F → Prop} {endow : F → L} (P : Predicates F L D nullLoc size cap prio endow)

-- A matching is Pareto-efficient for the preferences `pref` when no matching Pareto dominates it.
def IsParetoEfficient (pref : F → L → L → Prop) (μ : F → L) : Prop :=
  P.IsMatching μ ∧ ¬ ∃ μ', P.IsMatching μ' ∧ P.ParetoDominates pref μ' μ

-- A mechanism is Pareto-efficient when every matching it selects is Pareto-efficient.
def IsMechanismParetoEfficient (φ : (F → L → L → Prop) → (F → L)) : Prop :=
  P.IsMechanism φ ∧ ∀ pref, P.IsPreferenceProfile pref → P.IsParetoEfficient pref (φ pref)

-- A locality that can accommodate a set of families can accommodate each subset of it.
theorem canAccommodate_mono {ℓ : L} {G G' : Finset F} (h : P.CanAccommodate ℓ G) (hG : G' ⊆ G) :
    P.CanAccommodate ℓ G' := by
  rw [P.canAccommodate_iff] at h ⊢
  intro d
  refine le_trans ?_ (h d)
  rw [Nat.cast_withTop, Nat.cast_withTop]
  exact WithTop.coe_le_coe.mpr (Finset.sum_le_sum_of_subset hG)

-- Carrying out a Pareto-improving chain of a matching gives a matching that Pareto dominates it.
theorem exists_paretoDominates_of_chain {pref : F → L → L → Prop} {μ : F → L}
    (hμ : P.IsMatching μ) {n : ℕ} {fams : Fin n → F} {locs : Fin n → L}
    (hch : P.IsParetoImprovingChain pref μ n fams locs) :
    ∃ μ', P.IsMatching μ' ∧ P.ParetoDominates pref μ' μ := by
  classical
  obtain ⟨hn, hfi, hli, h1, h2, h3⟩ := (P.chain_iff _ _ _ _ _).1 hch
  let μ' : F → L := fun f => if hf : ∃ i, fams i = f then locs hf.choose else μ f
  have hfams : ∀ i, μ' (fams i) = locs i := by
    intro i
    simp only [μ']
    split_ifs with hex
    · exact congrArg locs (hfi hex.choose_spec)
    · exact absurd ⟨i, rfl⟩ hex
  have hother : ∀ f, (∀ i, fams i ≠ f) → μ' f = μ f := by
    intro f hf
    simp only [μ']
    split_ifs with hex
    · exact absurd hex.choose_spec (hf _)
    · rfl
  -- each locality of the chain can take its new family in place of the one that leaves it
  have hnext : ∀ i : Fin n, ∃ j : Fin n,
      P.CanAccommodate (locs i) (insert (fams i) ((assigned μ (locs i)).erase (fams j))) := by
    intro i
    by_cases hi : i.val + 1 < n
    · exact ⟨⟨i.val + 1, hi⟩, (P.alongside_iff _ _ _).1 (h2 i ⟨i.val + 1, hi⟩ rfl).1⟩
    · exact ⟨⟨0, hn⟩, (P.alongside_iff _ _ _).1 (h3 i ⟨0, hn⟩ (by omega) rfl)⟩
  have hstrict : ∀ i, pref (fams i) (locs i) (μ (fams i)) := by
    intro i
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · exact h1 i h0
    · obtain ⟨-, hp, hμi⟩ := h2 ⟨i.val - 1, by omega⟩ i (by simp; omega)
      rw [hμi]
      exact hp
  refine ⟨μ', (P.matching_iff _).2 fun ℓ => ?_, (P.pareto_iff _ _ _).2 ⟨fun f => ?_, ?_⟩⟩
  · by_cases hℓ : ∃ i, locs i = ℓ
    · obtain ⟨i, rfl⟩ := hℓ
      obtain ⟨j, hj⟩ := hnext i
      refine P.canAccommodate_mono hj fun g hg => ?_
      simp only [assigned, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      by_cases hgf : ∃ k, fams k = g
      · obtain ⟨k, rfl⟩ := hgf
        rw [hfams] at hg
        rw [hli hg]
        exact Finset.mem_insert_self _ _
      · have hgf' : ∀ k, fams k ≠ g := fun k hk => hgf ⟨k, hk⟩
        rw [hother g hgf'] at hg
        refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨(hgf' j).symm, ?_⟩)
        simp [assigned, hg]
    · have hℓ' : ∀ i, locs i ≠ ℓ := fun i hi => hℓ ⟨i, hi⟩
      refine P.canAccommodate_mono ((P.matching_iff _).1 hμ ℓ) fun g hg => ?_
      simp only [assigned, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      by_cases hgf : ∃ k, fams k = g
      · obtain ⟨k, rfl⟩ := hgf
        rw [hfams] at hg
        exact absurd hg (hℓ' k)
      · rwa [hother g fun k hk => hgf ⟨k, hk⟩] at hg
  · by_cases hgf : ∃ k, fams k = f
    · obtain ⟨k, rfl⟩ := hgf
      rw [hfams]
      exact Or.inl (hstrict k)
    · rw [hother f fun k hk => hgf ⟨k, hk⟩]
      exact Or.inr rfl
  · refine ⟨fams ⟨0, hn⟩, ?_⟩
    rw [hfams]
    exact hstrict _

-- An individually rational matching gives each family a locality it weakly prefers to its
-- endowment.
theorem isWeakPref_of_isIndividuallyRational {pref : F → L → L → Prop} {μ : F → L}
    (h : P.IsIndividuallyRational pref μ) : ∀ f, IsWeakPref (pref f) (μ f) (endow f) := by
  obtain ⟨-, hw⟩ := (P.ir_iff _ _).1 h
  rcases (P.paretoWeak_iff _ _ _).1 hw with hd | rfl
  · exact ((P.pareto_iff _ _ _).1 hd).1
  · exact fun f => Or.inr rfl

-- A matching with a Pareto-improving chain is not chain-efficient.
theorem not_isChainEfficient_of_chain {pref : F → L → L → Prop} {μ : F → L} {n : ℕ}
    {fams : Fin n → F} {locs : Fin n → L} (hch : P.IsParetoImprovingChain pref μ n fams locs) :
    ¬ P.IsChainEfficient pref μ :=
  fun h => ((P.chainEff_iff _ _).1 h).2 ⟨n, fams, locs, hch⟩

-- A Pareto-efficient matching is chain-efficient.
theorem isChainEfficient_of_isParetoEfficient {pref : F → L → L → Prop} {μ : F → L}
    (h : P.IsParetoEfficient pref μ) : P.IsChainEfficient pref μ :=
  (P.chainEff_iff _ _).2
    ⟨h.1, fun ⟨_, _, _, hch⟩ => h.2 (P.exists_paretoDominates_of_chain h.1 hch)⟩

end Predicates

/-! ### The counterexample -/

-- The sizes in the one dimension: `1, 1, 2, 2` for the families `0, 1, 2, 3`.
def dktSize : Fin 4 → Fin 1 → ℕ := fun f _ => ![1, 1, 2, 2] f

-- The capacities: the null locality `0` is unbounded, and the localities `1, 2, 3, 4` have
-- capacities `1, 2, 2, 2`.
def dktCap : Fin 5 → Fin 1 → WithTop ℕ := fun ℓ _ => ![⊤, 1, 2, 2, 2] ℓ

-- Every locality ranks the families in the order `0, 1, 2, 3`.
def dktPrio : Fin 5 → Fin 4 → Fin 4 → Prop := fun _ f g => f < g

-- The endowment: the families `0` and `1` at locality `2`, family `2` at `3` and family `3` at `4`.
def dktEndow : Fin 4 → Fin 5 := ![2, 2, 3, 4]

-- The null locality is unbounded.
theorem dktCap_null : ∀ d, dktCap 0 d = ⊤ := fun _ => rfl

-- No family has size zero.
theorem dktSize_ne_zero : ∀ f, ∃ d, dktSize f d ≠ 0 := by decide

-- Each family fits on its own into locality `2`.
theorem dkt_exists_fits : ∀ f, ∃ ℓ, ℓ ≠ 0 ∧ ∀ d, ((dktSize f d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d :=
  fun f => ⟨2, by decide, by revert f; decide⟩

-- The priorities are strict orders that rank first the families a locality can accommodate on
-- their own.
theorem dktPrio_spec : ∀ ℓ, IsStrictOrder (Fin 4) (dktPrio ℓ) ∧
    ∀ f g, (∀ d, ((dktSize f d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ¬ (∀ d, ((dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) → dktPrio ℓ f g := by
  unfold IsStrictOrder dktPrio
  decide

-- The endowment is a matching.
theorem dktEndow_fits : ∀ ℓ, ∀ d,
    (((assigned dktEndow ℓ).sum (fun f => dktSize f d) : ℕ) : WithTop ℕ) ≤ dktCap ℓ d := by
  decide

-- The source's market, with the predicates of the model.
def dktPredicates : Predicates (Fin 4) (Fin 5) (Fin 1) 0 dktSize dktCap dktPrio dktEndow :=
  refugeeMatchingPredicates (Fin 4) (Fin 5) (Fin 1) 0 dktSize dktCap dktPrio dktEndow dktCap_null
    dktSize_ne_zero dkt_exists_fits dktPrio_spec dktEndow_fits

-- The strict preference that a list of the localities gives, best first.
def prefOfList (l : List (Fin 5)) : Fin 5 → Fin 5 → Prop := fun a b => l.idxOf a < l.idxOf b

instance (l : List (Fin 5)) : DecidableRel (prefOfList l) := fun a b =>
  inferInstanceAs (Decidable (l.idxOf a < l.idxOf b))

-- The true preferences, best first: `3, 1, 2, 4, 0` for family `0`, `4, 1, 2, 3, 0` for family `1`,
-- `2, 3, 1, 4, 0` for family `2` and `2, 4, 1, 3, 0` for family `3`.
def dktTrueList : Fin 4 → List (Fin 5) :=
  ![[3, 1, 2, 4, 0], [4, 1, 2, 3, 0], [2, 3, 1, 4, 0], [2, 4, 1, 3, 0]]

-- The true preference profile.
abbrev dktTrue : Fin 4 → Fin 5 → Fin 5 → Prop := fun f => prefOfList (dktTrueList f)

-- Family `0`'s misreport `3, 2, 1, 4, 0`, which ranks locality `1` below its endowment `2`.
abbrev dktLie₁ : Fin 5 → Fin 5 → Prop := prefOfList [3, 2, 1, 4, 0]

-- Family `1`'s misreport `4, 2, 1, 3, 0`, which ranks locality `1` below its endowment `2`.
abbrev dktLie₂ : Fin 5 → Fin 5 → Prop := prefOfList [4, 2, 1, 3, 0]

-- The profile in which family `0` reports `dktLie₁` and the others report truthfully.
private def dev₁List : Fin 4 → List (Fin 5) :=
  ![[3, 2, 1, 4, 0], [4, 1, 2, 3, 0], [2, 3, 1, 4, 0], [2, 4, 1, 3, 0]]

-- The profile in which family `1` reports `dktLie₂` and the others report truthfully.
private def dev₂List : Fin 4 → List (Fin 5) :=
  ![[3, 1, 2, 4, 0], [4, 2, 1, 3, 0], [2, 3, 1, 4, 0], [2, 4, 1, 3, 0]]

private theorem dev₁_eq :
    (fun g => if g = 0 then dktLie₁ else dktTrue g) = fun g => prefOfList (dev₁List g) := by
  funext g
  fin_cases g <;> rfl

private theorem dev₂_eq :
    (fun g => if g = 1 then dktLie₂ else dktTrue g) = fun g => prefOfList (dev₂List g) := by
  funext g
  fin_cases g <;> rfl

private theorem dktTrue_valid : dktPredicates.IsPreferenceProfile dktTrue := by
  rw [Predicates.pref_iff]
  unfold IsStrictOrder dktTrue
  decide

private theorem dev₁_valid :
    dktPredicates.IsPreferenceProfile fun g => prefOfList (dev₁List g) := by
  rw [Predicates.pref_iff]
  unfold IsStrictOrder
  decide

private theorem dev₂_valid :
    dktPredicates.IsPreferenceProfile fun g => prefOfList (dev₂List g) := by
  rw [Predicates.pref_iff]
  unfold IsStrictOrder
  decide

private theorem dktLie₁_valid : IsStrictOrder (Fin 5) dktLie₁ ∧ ∀ ℓ, ℓ ≠ 0 → dktLie₁ ℓ 0 := by
  unfold IsStrictOrder dktLie₁
  decide

private theorem dktLie₂_valid : IsStrictOrder (Fin 5) dktLie₂ ∧ ∀ ℓ, ℓ ≠ 0 → dktLie₂ ℓ 0 := by
  unfold IsStrictOrder dktLie₂
  decide

-- An assignment of the four families is given by its four values.
private theorem eq_vec (μ : Fin 4 → Fin 5) : μ = ![μ 0, μ 1, μ 2, μ 3] := by
  funext i
  fin_cases i <;> rfl

-- The matching condition of the market, read on the four values.
private theorem matching_vec {μ : Fin 4 → Fin 5} (h : dktPredicates.IsMatching μ) :
    ∀ ℓ d,
      ((∑ g ∈ assigned ![μ 0, μ 1, μ 2, μ 3] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d := by
  rw [← eq_vec μ]
  intro ℓ
  exact (dktPredicates.canAccommodate_iff _ _).1 ((dktPredicates.matching_iff _).1 h ℓ)

-- The chains that rule out the other individually rational matchings.
private theorem not_ce_1234 (pref : Fin 4 → Fin 5 → Fin 5 → Prop)
    (h1 : pref 1 4 2) (h3 : pref 3 2 4) :
    ¬ dktPredicates.IsChainEfficient pref ![1, 2, 3, 4] := by
  refine dktPredicates.not_isChainEfficient_of_chain (n := 2) (fams := ![1, 3]) (locs := ![4, 2]) ?_
  rw [Predicates.chain_iff]
  simp only [Predicates.alongside_iff, Predicates.canAccommodate_iff]
  refine ⟨by decide, by decide, by decide, fun i0 hi0 => ?_, fun i j hij => ?_,
    fun il if_ hil hif => ?_⟩
  · obtain rfl : i0 = 0 := Fin.ext hi0
    exact h1
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := Fin.ext (by simpa using hij)
    exact ⟨by decide, h3, rfl⟩
  · obtain rfl : il = 1 := Fin.ext (by omega)
    obtain rfl : if_ = 0 := Fin.ext hif
    decide

private theorem not_ce_2134 (pref : Fin 4 → Fin 5 → Fin 5 → Prop)
    (h0 : pref 0 3 2) (h2 : pref 2 2 3) :
    ¬ dktPredicates.IsChainEfficient pref ![2, 1, 3, 4] := by
  refine dktPredicates.not_isChainEfficient_of_chain (n := 2) (fams := ![0, 2]) (locs := ![3, 2]) ?_
  rw [Predicates.chain_iff]
  simp only [Predicates.alongside_iff, Predicates.canAccommodate_iff]
  refine ⟨by decide, by decide, by decide, fun i0 hi0 => ?_, fun i j hij => ?_,
    fun il if_ hil hif => ?_⟩
  · obtain rfl : i0 = 0 := Fin.ext hi0
    exact h0
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := Fin.ext (by simpa using hij)
    exact ⟨by decide, h2, rfl⟩
  · obtain rfl : il = 1 := Fin.ext (by omega)
    obtain rfl : if_ = 0 := Fin.ext hif
    decide

private theorem not_ce_2234 (pref : Fin 4 → Fin 5 → Fin 5 → Prop) (f : Fin 4) (hf : f = 0 ∨ f = 1)
    (h : pref f 1 2) :
    ¬ dktPredicates.IsChainEfficient pref ![2, 2, 3, 4] := by
  refine dktPredicates.not_isChainEfficient_of_chain (n := 1) (fams := ![f]) (locs := ![1]) ?_
  rw [Predicates.chain_iff]
  simp only [Predicates.alongside_iff, Predicates.canAccommodate_iff]
  refine ⟨by decide, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun i0 _ => ?_, fun i j hij => ?_, fun il if_ _ _ => ?_⟩
  · obtain rfl : i0 = 0 := Subsingleton.elim _ _
    rcases hf with rfl | rfl <;> exact h
  · exact absurd hij (by omega)
  · obtain rfl : il = 0 := Subsingleton.elim _ _
    obtain rfl : if_ = 0 := Subsingleton.elim _ _
    rcases hf with rfl | rfl <;> decide

-- Under the true preferences, the individually rational and chain-efficient matchings are among
-- the source's `μ = (1, 4, 3, 2)` and `μ' = (3, 1, 2, 4)`.
private theorem true_cases {μ : Fin 4 → Fin 5}
    (hir : dktPredicates.IsIndividuallyRational dktTrue μ)
    (hce : dktPredicates.IsChainEfficient dktTrue μ) :
    μ = ![1, 4, 3, 2] ∨ μ = ![3, 1, 2, 4] := by
  have hw := dktPredicates.isWeakPref_of_isIndividuallyRational hir
  have hm := matching_vec ((dktPredicates.ir_iff _ _).1 hir).1
  have key : ∀ a b c e : Fin 5, IsWeakPref (dktTrue 0) a 2 → IsWeakPref (dktTrue 1) b 2 →
      IsWeakPref (dktTrue 2) c 3 → IsWeakPref (dktTrue 3) e 4 →
      (∀ ℓ d, ((∑ g ∈ assigned ![a, b, c, e] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ![a, b, c, e] = ![1, 4, 3, 2] ∨ ![a, b, c, e] = ![3, 1, 2, 4] ∨
        ![a, b, c, e] = ![1, 2, 3, 4] ∨ ![a, b, c, e] = ![2, 1, 3, 4] ∨
          ![a, b, c, e] = ![2, 2, 3, 4] := by
    unfold IsWeakPref
    decide
  rw [eq_vec μ] at hce ⊢
  rcases key _ _ _ _ (hw 0) (hw 1) (hw 2) (hw 3) hm with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hce
    exact absurd hce (not_ce_1234 _ (by decide) (by decide))
  · rw [h] at hce
    exact absurd hce (not_ce_2134 _ (by decide) (by decide))
  · rw [h] at hce
    exact absurd hce (not_ce_2234 _ 0 (Or.inl rfl) (by decide))

-- When family `0` reports `dktLie₁`, the only individually rational and chain-efficient matching is
-- the source's `μ' = (3, 1, 2, 4)`.
private theorem dev₁_cases {μ : Fin 4 → Fin 5}
    (hir : dktPredicates.IsIndividuallyRational (fun g => prefOfList (dev₁List g)) μ)
    (hce : dktPredicates.IsChainEfficient (fun g => prefOfList (dev₁List g)) μ) :
    μ = ![3, 1, 2, 4] := by
  have hw := dktPredicates.isWeakPref_of_isIndividuallyRational hir
  have hm := matching_vec ((dktPredicates.ir_iff _ _).1 hir).1
  have key : ∀ a b c e : Fin 5, IsWeakPref (prefOfList (dev₁List 0)) a 2 →
      IsWeakPref (prefOfList (dev₁List 1)) b 2 → IsWeakPref (prefOfList (dev₁List 2)) c 3 →
      IsWeakPref (prefOfList (dev₁List 3)) e 4 →
      (∀ ℓ d, ((∑ g ∈ assigned ![a, b, c, e] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ![a, b, c, e] = ![3, 1, 2, 4] ∨ ![a, b, c, e] = ![2, 1, 3, 4] ∨
        ![a, b, c, e] = ![2, 2, 3, 4] := by
    unfold IsWeakPref
    decide
  rw [eq_vec μ] at hce ⊢
  rcases key _ _ _ _ (hw 0) (hw 1) (hw 2) (hw 3) hm with h | h | h
  · exact h
  · rw [h] at hce
    exact absurd hce (not_ce_2134 _ (by decide) (by decide))
  · rw [h] at hce
    exact absurd hce (not_ce_2234 _ 1 (Or.inr rfl) (by decide))

-- When family `1` reports `dktLie₂`, the only individually rational and chain-efficient matching is
-- the source's `μ = (1, 4, 3, 2)`.
private theorem dev₂_cases {μ : Fin 4 → Fin 5}
    (hir : dktPredicates.IsIndividuallyRational (fun g => prefOfList (dev₂List g)) μ)
    (hce : dktPredicates.IsChainEfficient (fun g => prefOfList (dev₂List g)) μ) :
    μ = ![1, 4, 3, 2] := by
  have hw := dktPredicates.isWeakPref_of_isIndividuallyRational hir
  have hm := matching_vec ((dktPredicates.ir_iff _ _).1 hir).1
  have key : ∀ a b c e : Fin 5, IsWeakPref (prefOfList (dev₂List 0)) a 2 →
      IsWeakPref (prefOfList (dev₂List 1)) b 2 → IsWeakPref (prefOfList (dev₂List 2)) c 3 →
      IsWeakPref (prefOfList (dev₂List 3)) e 4 →
      (∀ ℓ d, ((∑ g ∈ assigned ![a, b, c, e] ℓ, dktSize g d : ℕ) : WithTop ℕ) ≤ dktCap ℓ d) →
      ![a, b, c, e] = ![1, 4, 3, 2] ∨ ![a, b, c, e] = ![1, 2, 3, 4] ∨
        ![a, b, c, e] = ![2, 2, 3, 4] := by
    unfold IsWeakPref
    decide
  rw [eq_vec μ] at hce ⊢
  rcases key _ _ _ _ (hw 0) (hw 1) (hw 2) (hw 3) hm with h | h | h
  · exact h
  · rw [h] at hce
    exact absurd hce (not_ce_1234 _ (by decide) (by decide))
  · rw [h] at hce
    exact absurd hce (not_ce_2234 _ 0 (Or.inl rfl) (by decide))

-- In the source's market, no strategy-proof and individually rational mechanism selects only
-- chain-efficient matchings.
private theorem dkt_not_strategyProof {φ : (Fin 4 → Fin 5 → Fin 5 → Prop) → (Fin 4 → Fin 5)}
    (hsp : dktPredicates.IsStrategyProof φ) (hir : dktPredicates.IsMechanismIR φ)
    (hce : ∀ pref, dktPredicates.IsPreferenceProfile pref →
      dktPredicates.IsChainEfficient pref (φ pref)) : False := by
  obtain ⟨-, hir'⟩ := (dktPredicates.mechIR_iff φ).1 hir
  obtain ⟨-, hsp'⟩ := (dktPredicates.strategyproof_iff φ).1 hsp
  have h₁ := dev₁_cases (hir' _ dev₁_valid) (hce _ dev₁_valid)
  have h₂ := dev₂_cases (hir' _ dev₂_valid) (hce _ dev₂_valid)
  rcases true_cases (hir' _ dktTrue_valid) (hce _ dktTrue_valid) with h | h
  · apply hsp' dktTrue dktTrue_valid 0 dktLie₁ dktLie₁_valid
    rw [dev₁_eq, h₁, h]
    decide
  · apply hsp' dktTrue dktTrue_valid 1 dktLie₂ dktLie₂_valid
    rw [dev₂_eq, h₂, h]
    decide

/-! ### The theorem -/

/-- **No mechanism is strategy-proof, individually rational and chain-efficient.** There is a
market of refugee matching with multidimensional knapsack constraints
(`refugeeMatchingPredicates`) with four families $0, 1, 2, 3$ (the type `Fin 4`), five
localities $0, 1, 2, 3, 4$ (the type `Fin 5`), of which $0$ is the null locality, and one
dimension (the type `Fin 1`), given by family sizes $\mathrm{size}\,f\,d \le 2$ for every
family $f$ and dimension $d$, capacities $\mathrm{cap}\,\ell\,d$, priorities $\mathrm{prio}$
and an endowment $\mathrm{endow}$ that meet the model's conditions, in which no mechanism is
strategy-proof, individually rational and chain-efficient (`Predicates.IsStrategyProof`,
`Predicates.IsMechanismIR`, `Predicates.IsMechanismChainEfficient`), and none is
strategy-proof, individually rational and Pareto-efficient
(`Predicates.IsMechanismParetoEfficient`: every matching the mechanism selects is one that no
matching Pareto dominates).

Source: Theorem 1 of D. Delacrétaz, S. D. Kominers and A. Teytelboym, "Matching mechanisms for
refugee resettlement", *American Economic Review* 113 (2023), 2689–2717 (the published version;
the version read: the authors' version of September 21, 2020, on A. Teytelboym's homepage,
Section 4.2, Theorem 1, the remark after it and Corollary 1, which states the Pareto-efficient
form). The proof uses the counterexample of the published online appendix (Appendix A, proof of
Theorem 1, Figure A.1), with each family's preferences completed by the remaining localities in
increasing order and the null locality last. -/
theorem exists_not_strategyProof_individuallyRational_chainEfficient :
    ∃ (size : Fin 4 → Fin 1 → ℕ) (cap : Fin 5 → Fin 1 → WithTop ℕ)
      (prio : Fin 5 → Fin 4 → Fin 4 → Prop) (endow : Fin 4 → Fin 5)
      (hnull : ∀ d, cap 0 d = ⊤) (hsize : ∀ f, ∃ d, size f d ≠ 0)
      (hsome : ∀ f, ∃ ℓ, ℓ ≠ 0 ∧ ∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d)
      (hprio : ∀ ℓ, IsStrictOrder (Fin 4) (prio ℓ) ∧
        ∀ f g, (∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d) →
          ¬ (∀ d, ((size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d) → prio ℓ f g)
      (hendow : ∀ ℓ, ∀ d,
        (((assigned endow ℓ).sum (fun f => size f d) : ℕ) : WithTop ℕ) ≤ cap ℓ d),
      (∀ f d, size f d ≤ 2) ∧
        let P := refugeeMatchingPredicates (Fin 4) (Fin 5) (Fin 1) 0 size cap prio endow hnull hsize
          hsome hprio hendow
        (¬ ∃ φ, P.IsStrategyProof φ ∧ P.IsMechanismIR φ ∧ P.IsMechanismChainEfficient φ) ∧
          ¬ ∃ φ, P.IsStrategyProof φ ∧ P.IsMechanismIR φ ∧ P.IsMechanismParetoEfficient φ := by
  refine ⟨dktSize, dktCap, dktPrio, dktEndow, dktCap_null, dktSize_ne_zero, dkt_exists_fits,
    dktPrio_spec, dktEndow_fits, by decide, ?_, ?_⟩
  · rintro ⟨φ, hsp, hir, hce⟩
    exact dkt_not_strategyProof (φ := φ) hsp hir ((dktPredicates.mechChainEff_iff φ).1 hce).2
  · rintro ⟨φ, hsp, hir, hpe⟩
    exact dkt_not_strategyProof (φ := φ) hsp hir fun pref hpref =>
      dktPredicates.isChainEfficient_of_isParetoEfficient (hpe.2 pref hpref)

end MathlibExt.GameTheory.RefugeeMatchingWanted
