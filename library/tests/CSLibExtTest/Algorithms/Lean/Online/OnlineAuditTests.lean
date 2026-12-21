/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.OnlineAudit

/-!
# Tests for the index of classic competitive results

Each `example` that ends in a provider's name restates a declaration listed in
`CSLibExt/Algorithms/Lean/Online/OnlineAudit.lean` with its hypotheses, so the examples check
that the displayed theorem applications still typecheck and that the listed concrete inputs
have the stated results. Each algorithm is also checked on one concrete input: break-even ski
rental on a season of five days, move-to-front on three requests, greedy matching on the tight
example and Next Fit on three items. The LRU instance is checked in
`CSLibExtTest/Algorithms/Lean/Online/PagingCompetitive.lean`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.OnlineAuditTests

universe u

/-! ### Ski rental -/

section SkiRental

open Cslib.Algorithms.Lean.Online.SkiRental

example {B : ℕ} (hB : 1 ≤ B) (d : ℕ) :
    B * cost B (breakEven B) d ≤ (2 * B - 1) * opt B d :=
  cost_breakEven_le hB d

example {B : ℕ} (hB : 1 ≤ B) (s : Strategy) :
    ∃ d, 0 < d ∧ (2 * B - 1) * opt B d ≤ B * cost B s d :=
  exists_pos_cost_ge hB s

-- `B = 3`, a season of `5` days: break-even pays `5` against `3`, and `3 * 5 = (2 * 3 - 1) * 3`,
-- so the ratio `2 - 1/B` is attained
example : cost 3 (breakEven 3) 5 = 5 ∧ opt 3 5 = 3 ∧
    3 * cost 3 (breakEven 3) 5 = (2 * 3 - 1) * opt 3 5 := by
  decide

end SkiRental

section SkiRentalFramework

open Cslib.Algorithms.Lean.Online.CompetitiveFramework

example {B : ℕ} (hB : 1 ≤ B) :
    Competitive (skiProblem B) (skiStrategy (Online.SkiRental.breakEven B))
      ((2 * B - 1 : ℝ) / B) 0 :=
  breakEven_competitive hB

example {B : ℕ} (hB : 1 ≤ B) : StrictLowerBound (skiProblem B) ((2 * B - 1 : ℝ) / B) :=
  ski_strictLowerBound hB

example {B : ℕ} (hB : 1 ≤ B) (cstar : ℝ) (hc : 0 < cstar) :
    ¬ AdditiveLowerBound (skiProblem B) cstar :=
  not_additiveLowerBound_ski hB cstar hc

example {B : ℕ} (hB : 1 ≤ B) :
    Competitive (skiProblem B) (skiStrategy (Online.SkiRental.breakEven B)) 0 (2 * B - 1 : ℝ) :=
  breakEven_additive_zero hB

-- `1 ≤ B` is needed: at `B = 0` the ratio `(2 * 0 - 1) / 0` is `0` in Lean, and break-even
-- (buying on day `0`, treated as renting forever) pays `1` on a season of one day
example : ¬ Competitive (skiProblem 0) (skiStrategy (Online.SkiRental.breakEven 0))
    ((2 * 0 - 1 : ℝ) / 0) 0 := by
  rintro ⟨-, -, -, h⟩
  have h1 := h [()] trivial
  rw [algCost_skiStrategy] at h1
  norm_num [Online.SkiRental.cost, Online.SkiRental.breakEven] at h1

-- no ratio below `2 - 1/B`: at `B = 2` break-even is not strictly `1`-competitive
example : ¬ StrictCompetitive (skiProblem 2) (skiStrategy (Online.SkiRental.breakEven 2)) 1 :=
  not_strictCompetitive_of_strictLowerBound _ _ (ski_strictLowerBound (by decide)) (by norm_num)

end SkiRentalFramework

/-! ### List update -/

section ListUpdate

open Cslib.Algorithms.Lean.Online.ListUpdate

example {α : Type u} [DecidableEq α] (σ : List α) {M : List α} (hnd : M.Nodup)
    (L : ℕ → List α) (J : ℕ → ℕ) (hL : ∀ t, (L t).Perm M) (h0 : L 0 = M)
    (hσ : ∀ x ∈ σ, x ∈ M) :
    mtfCost M σ + σ.length ≤ 2 * offlineCostFree L J σ :=
  mtfCost_le_free σ hnd L J hL h0 hσ

example {α : Type u} [DecidableEq α] (σ M : List α) (L : ℕ → List α) (J : ℕ → ℕ)
    (hnd : M.Nodup) (hL : ∀ t, (L t).Perm M) (hσ : ∀ x ∈ σ, x ∈ M) :
    mtfCost M σ + inv (mtfFinal M σ) (L σ.length) + σ.length ≤
      2 * offlineCostFree L J σ + inv M (L 0) :=
  mtfCost_add_inv_le_free σ M L J hnd hL hσ

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) (hM : M ≠ [])
    (A : OnlineListUpdate α M) {c d b : ℕ} (h : c * (M.length + 1) < 2 * M.length * d) :
    ∃ σ : List α, (∀ x ∈ σ, x ∈ M) ∧ ∃ L : ℕ → List α, L 0 = M ∧ (∀ t, (L t).Perm M) ∧
      c * offlineCost L σ + d * b < d * A.cost A.init σ :=
  not_competitive hnd hM A h

-- from `0 1 2`, the requests `2 2 1` cost `3 + 1 + 3`
example : mtfCost [0, 1, 2] [2, 2, 1] = 7 := by
  decide

-- `L 0 = M` is needed: an offline list that starts as `1 0` and never moves serves `1 1 1` for
-- `3`, while move-to-front from `0 1` pays `4`, and `4 + 3 > 2 * 3`
example : ¬ mtfCost [0, 1] [1, 1, 1] + 3 ≤ 2 * offlineCostFree (fun _ => [1, 0]) (fun _ => 0)
    [1, 1, 1] := by
  decide

end ListUpdate

section ListUpdateFramework

open Cslib.Algorithms.Lean.Online.CompetitiveFramework

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) :
    StrictCompetitive (listUpdateProblem M) (mtfStrategy M) 2 :=
  mtf_strictCompetitive hnd

example {α : Type u} [DecidableEq α] {M : List α} (hnd : M.Nodup) (hM : M ≠ []) :
    AdditiveLowerBound (listUpdateProblem M) ((2 * M.length : ℝ) / (M.length + 1)) :=
  listUpdate_additiveLowerBound hnd hM

end ListUpdateFramework

/-! ### Paging: the endpoint -/

section PagingEndpoint

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.Paging
  Cslib.Algorithms.Lean.Online.FifoPaging Cslib.Algorithms.Lean.Online.PagingSourceEndpoint

example {α : Type u} [DecidableEq α] (k : ℕ) {c₀ : List α} (hnd : c₀.Nodup)
    (hck : c₀.length ≤ k) (σ : List α) :
    (cacheLTS k).MTr c₀ (furthestInFuture k σ c₀).1 (furthestInFuture k σ c₀).2 ∧
      (furthestInFuture k σ c₀).1.map CacheEvent.request = σ ∧
      ∀ (events : List (CacheEvent α)) (cf : List α), (cacheLTS k).MTr c₀ events cf →
        events.map CacheEvent.request = σ →
          misses (furthestInFuture k σ c₀).1 ≤ misses events :=
  offline_optimum k hnd hck σ

example {α : Type u} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    (cacheLTS k).MTr c (lruTrace k c σ) (lruCache k c σ) ∧
      (lruTrace k c σ).map CacheEvent.request = σ ∧
      misses (lruTrace k c σ) ≤ k * misses (furthestInFuture k σ c₀).1 + k :=
  lru_competitive hk hc hck hnd hck₀ σ

example {α : Type u} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) {c c₀ : List α}
    (hc : c.Nodup) (hck : c.length ≤ k) (hnd : c₀.Nodup) (hck₀ : c₀.length ≤ k)
    (σ : List α) :
    ∃ events : List (CacheEvent α),
      (cacheLTS k).MTr c events (σ.foldl (fifoStep k) c) ∧
      events.map CacheEvent.request = σ ∧
      misses events = policyMisses (fifoStep k) c σ ∧
      misses events ≤ k * misses (furthestInFuture k σ c₀).1 + k :=
  fifo_competitive hk hc hck hnd hck₀ σ

example {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k) (q : A.State) {c d : ℕ}
    (hc : c < k * d) (b : ℕ) :
    ∃ σ : List (Fin (k + 1)),
      c * misses (furthestInFuture k σ []).1 + b < d * A.misses q σ :=
  deterministic_lower_bound hk A q hc b

example {k : ℕ} (hk : 1 ≤ k) (A : OnlinePager (Fin (k + 1)) k)
    (hstep : ∀ (q : A.State) (p : Fin (k + 1)), ∃ e : CacheEvent (Fin (k + 1)),
      e.request = p ∧ (cacheLTS k).Tr (A.cache q) e (A.cache (A.step q p)))
    (q : A.State) {c d : ℕ} (hc : c < k * d) (b : ℕ) :
    ∃ (σ : List (Fin (k + 1))) (events : List (CacheEvent (Fin (k + 1)))),
      (cacheLTS k).MTr (A.cache q) events (A.cache (σ.foldl A.step q)) ∧
      events.map CacheEvent.request = σ ∧
      c * misses (furthestInFuture k σ []).1 + b < d * misses events :=
  legal_lower_bound hk A hstep q hc b

example {α : Type u} [DecidableEq α] {c : List α} (hck : c.length ≤ 1) (σ : List α) :
    misses (lruTrace 1 c σ) = misses (furthestInFuture 1 σ c).1 ∧
      policyMisses (fifoStep 1) c σ = misses (furthestInFuture 1 σ c).1 :=
  capacity_one hck σ

end PagingEndpoint

/-! ### Online bipartite matching -/

section Matching

open Cslib.Algorithms.Lean.BipartiteMatching Cslib.Algorithms.Lean.Online.BipartiteMatching

example {a b : ℕ} (adj : Fin a → List (Fin b)) : IsMatching adj (pairs (greedyAll adj)) :=
  isMatching_greedyAll adj

example {a b : ℕ} (adj : Fin a → List (Fin b)) {M : Finset (Fin a × Fin b)}
    (hM : IsMatching adj M) : M.card ≤ 2 * (pairs (greedyAll adj)).card :=
  card_le_two_mul_greedyAll adj hM

example {a b : ℕ} (adj : Fin a → List (Fin b)) :
    (pairs (maxMatching adj)).card ≤ 2 * (pairs (greedyAll adj)).card :=
  card_maxMatching_le adj

/-- The tight example: left `0` adjacent to right `0, 1`, left `1` adjacent to right `0`. -/
private def tight : Fin 2 → List (Fin 2) := fun i => if i = 0 then [0, 1] else [0]

-- greedy matches one pair and the maximum matching two, so the factor `2` is attained, and
-- greedy is not a maximum matching
example : (pairs (greedyAll tight)).card = 1 ∧ (pairs (maxMatching tight)).card = 2 := by
  decide

example : (pairs (maxMatching tight)).card ≤ 2 * (pairs (greedyAll tight)).card :=
  card_maxMatching_le tight

end Matching

section MatchingArrivals

open Cslib.Algorithms.Lean.Online.MatchingLowerBound

example {a : ℕ} {σ : List (List (Fin a))} {M : Finset (Fin a × Fin σ.length)}
    (hM : BipartiteMatching.IsMatching (toAdj σ) M) :
    M.card ≤ 2 * matched greedyMatcher [] [] σ :=
  card_le_two_mul_matched_greedyMatcher hM

example (n : ℕ) : ∃ σ m, IsPerfect σ m ∧ m.length = 2 * n ∧
    2 * matched (greedyMatcher (a := 2 * n)) [] [] σ = m.length :=
  greedy_tight n

example (n : ℕ) {c d : ℕ} (hcd : d < 2 * c) {b : ℕ} (hb : b < n)
    (A : OnlineMatcher (2 * n)) :
    ∃ σ m, IsPerfect σ m ∧ d * matched A [] [] σ + b < c * m.length :=
  not_competitive_of_lt n hcd hb A

end MatchingArrivals

/-! ### Next Fit bin packing -/

section NextFit

open Cslib.Algorithms.Lean.Online.BinPacking

example {sizes : List ℝ} {B : ℕ} {a : ℕ → ℕ} (hfeas : FeasibleAssignment sizes B a) :
    nextFitBins sizes ≤ 2 * B :=
  nextFit_le_two_mul_of_feasible hfeas

-- `1/2, 3/5, 1/2`: the first item opens a bin; `3/5` and the last `1/2` each overflow the
-- open bin (both sums are `11/10`), so Next Fit opens three bins
example : nextFitBins [1 / 2, 3 / 5, 1 / 2] = 3 := by
  have h1 : ¬ (2 : ℝ)⁻¹ + 3 / 5 ≤ 1 := by norm_num
  have h2 : ¬ (3 / 5 : ℝ) + (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  simp [nextFitBins, nextFitAux, h1, h2]

/-- Two bins suffice for `1/2, 3/5, 1/2`: the two halves in bin `0`, `3/5` in bin `1`. -/
private theorem feasible_two :
    FeasibleAssignment [1 / 2, 3 / 5, 1 / 2] 2 (fun i => if i = 1 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · intro i hi
    by_cases h : i = 1 <;> simp [h]
  · intro b hb
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · have hset : (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 0)
          = {0, 2} := by decide
      change (∑ i ∈ (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 0),
          ([1 / 2, 3 / 5, 1 / 2] : List ℝ).getD i 0) ≤ 1
      rw [hset, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
      norm_num
    · have hset : (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 1)
          = {1} := by decide
      change (∑ i ∈ (Finset.range 3).filter (fun i => (if i = 1 then (1 : ℕ) else 0) = 1),
          ([1 / 2, 3 / 5, 1 / 2] : List ℝ).getD i 0) ≤ 1
      rw [hset, Finset.sum_singleton]
      norm_num

-- the bound on this instance: `3 ≤ 2 * 2`; Next Fit is not optimal here (`3 > 2`)
example : nextFitBins [1 / 2, 3 / 5, 1 / 2] ≤ 2 * 2 :=
  nextFit_le_two_mul_of_feasible feasible_two

end NextFit

end Cslib.Algorithms.Lean.OnlineAuditTests
