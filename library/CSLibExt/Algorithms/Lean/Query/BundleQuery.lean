/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.FreeM
public import MathlibExt.GameTheory.MechanismDesign.SingleMinded
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Value and demand queries on bundle valuations

Access models for a valuation `v : Bundle m → V` over `m` goods (Blumrosen and Nisan,
“Combinatorial Auctions”, in *Algorithmic Game Theory*, 2007, §11.5.1).
A deterministic adaptive algorithm with *value-query* access is a
program `A : Cslib.FreeM (ValueQuery m V) α`: each node asks `ValueQuery.value S` and the
continuation receives the answer `v S` (`valueOracle v`), so later questions may depend on
earlier answers. `Cslib.FreeM.eval (valueOracle v) A` is the output and
`Cslib.FreeM.countQueries (valueOracle v) A` the number of queries on that run.

A *demand query* at a price vector `p` returns a bundle maximizing the quasilinear utility
`utility v p S = v S - ∑ i ∈ S, p i` (`IsDemand`). Ties are allowed: a demand oracle is any
selection from the argmax (`IsDemandOracle`), and the argmax is `demandSet`; nothing here
depends on a tie policy.

A succinct description is a different input from an oracle. `SingleMinded.value T v` gives the
value of an award. For a nonempty request `T` at nonnegative item prices, `singleMindedDemand`
returns a utility maximizer (`isDemand_singleMindedDemand`); it need not do so at signed prices.

## Main results

* `queries`: the list of bundles asked along the run of `A` against `v`, with
  `length_queries` relating it to `countQueries`.
* `eval_eq_of_agree`: if two valuations agree on every bundle queried along the actual run
  against the first, the two runs ask the same questions and return the same output.
* `exhaustive`: query all `2 ^ m` bundles and return a maximizer; it answers every demand
  query correctly (`isDemand_exhaustive`) with `2 ^ m` queries (`countQueries_exhaustive`).
-/

namespace Cslib.Query.BundleQuery

open Cslib MathlibExt.GameTheory.MechanismDesign

/-- A bundle of the goods `Fin m`. -/
abbrev Bundle (m : ℕ) := Finset (Fin m)

variable {m : ℕ} {V α : Type}

/-- Value queries: `value S` asks for the value of bundle `S`. -/
inductive ValueQuery (m : ℕ) (V : Type) : Type → Type
  /-- Ask for the value of a bundle. -/
  | value (S : Bundle m) : ValueQuery m V V

/-- The one-step program asking for the value of `S`. -/
def ask (S : Bundle m) : FreeM (ValueQuery m V) V := FreeM.lift (.value S)

/-- The value oracle of an explicit valuation table. -/
def valueOracle (v : Bundle m → V) : {ι : Type} → ValueQuery m V ι → ι
  | _, .value S => v S

@[simp] theorem valueOracle_value (v : Bundle m → V) (S : Bundle m) :
    valueOracle v (.value S) = v S := rfl

@[simp] theorem eval_ask (v : Bundle m → V) (S : Bundle m) :
    (ask S).eval (valueOracle v) = v S := rfl

/-- The bundles queried, in order, along the run of `A` against `v`. -/
def queries (v : Bundle m → V) : FreeM (ValueQuery m V) α → List (Bundle m)
  | .pure _ => []
  | .liftBind (.value S) cont => S :: queries v (cont (v S))

@[simp] theorem queries_pure (v : Bundle m → V) (a : α) :
    queries v (pure a : FreeM (ValueQuery m V) α) = [] := rfl

@[simp] theorem queries_ask_bind (v : Bundle m → V) (S : Bundle m)
    (cont : V → FreeM (ValueQuery m V) α) :
    queries v (ask S >>= cont) = S :: queries v (cont (v S)) := rfl

/-- The transcript has one entry per query charged by `countQueries`. -/
theorem length_queries (v : Bundle m → V) (A : FreeM (ValueQuery m V) α) :
    (queries v A).length = A.countQueries (valueOracle v) := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | value S =>
      change (S :: queries v (cont (v S))).length = 1 + (cont (v S)).countQueries (valueOracle v)
      rw [List.length_cons, ih]
      omega

/-- Distinct queried bundles are at most the queries charged. -/
theorem card_toFinset_queries_le (v : Bundle m → V) (A : FreeM (ValueQuery m V) α) :
    (queries v A).toFinset.card ≤ A.countQueries (valueOracle v) :=
  (List.toFinset_card_le _).trans (length_queries v A).le

/-- Indistinguishability along the actual transcript: if `w` agrees with `v` on every bundle
queried by the run of `A` against `v`, then the run against `w` asks the same bundles and
returns the same output. -/
theorem eval_eq_of_agree (A : FreeM (ValueQuery m V) α) {v w : Bundle m → V}
    (h : ∀ S ∈ queries v A, v S = w S) :
    A.eval (valueOracle w) = A.eval (valueOracle v) ∧ queries w A = queries v A := by
  induction A with
  | pure a => exact ⟨rfl, rfl⟩
  | lift_bind op cont ih =>
    cases op with
    | value S =>
      change ∀ T ∈ S :: queries v (cont (v S)), v T = w T at h
      have hS : v S = w S := h S List.mem_cons_self
      have hrest : ∀ T ∈ queries v (cont (v S)), v T = w T :=
        fun T hT => h T (List.mem_cons_of_mem _ hT)
      obtain ⟨he, hq⟩ := ih (v S) hrest
      change (cont (w S)).eval (valueOracle w) = (cont (v S)).eval (valueOracle v) ∧
        S :: queries w (cont (w S)) = S :: queries v (cont (v S))
      rw [← hS]
      exact ⟨he, by rw [hq]⟩

section Demand

variable [CommRing V] [LinearOrder V]

/-- Quasilinear utility of bundle `S` at item prices `p`. -/
def utility (v : Bundle m → V) (p : Fin m → V) (S : Bundle m) : V := v S - ∑ i ∈ S, p i

/-- `S` is a utility-maximizing bundle (a correct demand answer) at prices `p`. -/
def IsDemand (v : Bundle m → V) (p : Fin m → V) (S : Bundle m) : Prop :=
  ∀ T, utility v p T ≤ utility v p S

instance (v : Bundle m → V) (p : Fin m → V) (S : Bundle m) : Decidable (IsDemand v p S) := by
  unfold IsDemand
  infer_instance

/-- All correct demand answers at prices `p`. -/
def demandSet (v : Bundle m → V) (p : Fin m → V) : Finset (Bundle m) :=
  Finset.univ.filter (IsDemand v p)

@[simp] theorem mem_demandSet {v : Bundle m → V} {p : Fin m → V} {S : Bundle m} :
    S ∈ demandSet v p ↔ IsDemand v p S := by simp [demandSet]

/-- Demand queries: `demand p` asks for a utility-maximizing bundle at prices `p`. -/
inductive DemandQuery (m : ℕ) (V : Type) : Type → Type
  /-- Ask for a demanded bundle at the price vector. -/
  | demand (p : Fin m → V) : DemandQuery m V (Bundle m)

/-- A demand oracle for `v` answers each price vector with some utility-maximizing bundle;
any tie policy is allowed. -/
def IsDemandOracle (v : Bundle m → V) (o : {ι : Type} → DemandQuery m V ι → ι) : Prop :=
  ∀ p, IsDemand v p (o (.demand p))

/-- Some bundle is demanded at every price vector. -/
theorem exists_isDemand (v : Bundle m → V) (p : Fin m → V) : ∃ S, IsDemand v p S := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (utility v p) Finset.univ_nonempty
  exact ⟨S, fun T => hS T (Finset.mem_univ T)⟩

/-- A demand oracle choosing an arbitrary maximizer. -/
noncomputable def demandOracle (v : Bundle m → V) : {ι : Type} → DemandQuery m V ι → ι
  | _, .demand p => (exists_isDemand v p).choose

theorem isDemandOracle_demandOracle (v : Bundle m → V) : IsDemandOracle v (demandOracle v) :=
  fun p => (exists_isDemand v p).choose_spec

/-- A correct demand answer certified by the argmax set, without a tie policy. -/
theorem IsDemandOracle.mem_demandSet {v : Bundle m → V} {o : {ι : Type} → DemandQuery m V ι → ι}
    (ho : IsDemandOracle v o) (p : Fin m → V) : o (.demand p) ∈ demandSet v p :=
  Cslib.Query.BundleQuery.mem_demandSet.mpr (ho p)

/-! ### Exhaustive value-query algorithm -/

/-- Every bundle of `Fin m`, listed through the sublists of `List.finRange m`. -/
def allBundles (m : ℕ) : List (Bundle m) := (List.finRange m).sublists.map List.toFinset

theorem mem_allBundles (S : Bundle m) : S ∈ allBundles m := by
  simp only [allBundles, List.mem_map, List.mem_sublists]
  exact ⟨(List.finRange m).filter (· ∈ S), List.filter_sublist, by ext i; simp⟩

@[simp] theorem length_allBundles (m : ℕ) : (allBundles m).length = 2 ^ m := by
  simp [allBundles]

/-- Pick an answer of largest utility from a list of `(bundle, value)` answers (`∅` if empty). -/
def bestOf (p : Fin m → V) (answers : List (Bundle m × V)) : Bundle m :=
  ((answers.argmax fun a => a.2 - ∑ i ∈ a.1, p i).map Prod.fst).getD ∅

/-- Query every bundle and return a utility maximizer at prices `p`. -/
def exhaustive (p : Fin m → V) : FreeM (ValueQuery m V) (Bundle m) := do
  let answers ← (allBundles m).mapM fun S => (S, ·) <$> ask S
  pure (bestOf p answers)

omit [CommRing V] [LinearOrder V] in
theorem eval_mapM {β γ : Type} (o : {ι : Type} → ValueQuery m V ι → ι)
    (f : β → FreeM (ValueQuery m V) γ) (L : List β) :
    (L.mapM f).eval o = L.map fun b => (f b).eval o := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.mapM_cons, ih]

omit [CommRing V] [LinearOrder V] in
theorem countQueries_mapM {β γ : Type} (o : {ι : Type} → ValueQuery m V ι → ι)
    (f : β → FreeM (ValueQuery m V) γ) (L : List β) :
    (L.mapM f).countQueries o = (L.map fun b => (f b).countQueries o).sum := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.mapM_cons, ih]

theorem eval_exhaustive (v : Bundle m → V) (p : Fin m → V) :
    (exhaustive p).eval (valueOracle v) = bestOf p ((allBundles m).map fun S => (S, v S)) := by
  simp [exhaustive, eval_mapM]

/-- The exhaustive algorithm answers the demand query correctly for every valuation. -/
theorem isDemand_exhaustive (v : Bundle m → V) (p : Fin m → V) :
    IsDemand v p ((exhaustive p).eval (valueOracle v)) := by
  rw [eval_exhaustive]
  set L := (allBundles m).map fun S => (S, v S)
  set f : Bundle m × V → V := fun a => a.2 - ∑ i ∈ a.1, p i
  have hL : L ≠ [] := by simp [L, ← List.length_pos_iff, length_allBundles]
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((List.argmax_eq_none (f := f)).not.mpr hL)
  have hbL : b ∈ L := List.argmax_mem hb
  obtain ⟨S, -, rfl⟩ := List.mem_map.mp hbL
  have hbest : bestOf p L = S := by simp [bestOf, f, hb]
  rw [hbest]
  intro T
  have hT : (T, v T) ∈ L := List.mem_map.mpr ⟨T, mem_allBundles T, rfl⟩
  exact List.le_of_mem_argmax (f := f) hT hb

/-- The exhaustive algorithm asks `2 ^ m` value queries. -/
theorem countQueries_exhaustive (v : Bundle m → V) (p : Fin m → V) :
    (exhaustive p).countQueries (valueOracle v) = 2 ^ m := by
  simp [exhaustive, countQueries_mapM, ask, List.map_const', List.sum_replicate]

/-! ### Succinct single-minded descriptions -/

/-- Choose the request `T` if the sum of its item prices is at most `v`, and `∅` otherwise.
The rule is defined even at signed prices; it does not always maximize utility there. -/
noncomputable def singleMindedDemand (T : Bundle m) (v : ℝ) (p : Fin m → ℝ) : Bundle m := by
  classical exact if ∑ i ∈ T, p i ≤ v then T else ∅

/-- For a nonempty single-minded request `T` and nonnegative item prices, `singleMindedDemand`
returns a utility maximizer for `SingleMinded.value T v`. Other bundles may tie. -/
theorem isDemand_singleMindedDemand {T : Bundle m} (hT : T.Nonempty) (v : ℝ) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) : IsDemand (SingleMinded.value T v) p (singleMindedDemand T v p) := by
  have hle : ∀ A, utility (SingleMinded.value T v) p A ≤ max 0 (v - ∑ i ∈ T, p i) := by
    intro A
    unfold utility
    have hA0 : 0 ≤ ∑ i ∈ A, p i := Finset.sum_nonneg fun i _ => hp i
    by_cases hsub : T ⊆ A
    · rw [SingleMinded.value_of_subset hsub]
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp i
      exact le_max_of_le_right (by linarith)
    · rw [SingleMinded.value_of_not_subset hsub]
      exact le_max_of_le_left (by linarith)
  intro A
  refine (hle A).trans ?_
  unfold singleMindedDemand utility
  split_ifs with h
  · rw [SingleMinded.value_of_subset le_rfl]
    exact max_le (by linarith) le_rfl
  · rw [SingleMinded.value_of_not_subset fun h' => hT.ne_empty (Finset.subset_empty.mp h')]
    simp only [Finset.sum_empty, sub_zero]
    exact max_le le_rfl (by linarith)

end Demand

end Cslib.Query.BundleQuery
