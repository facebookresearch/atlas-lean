/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
# Hellman and rainbow tables

Time-memory trade-off inversion of a function `f : X → X` on a finite type `X`
(with `N = Fintype.card X`): precompute `m` chains of length `t` and store only
their endpoints, then invert `y` by rebuilding suffix chains from each column and
regenerating matching chains (M. E. Hellman, "A Cryptanalytic Time-Memory
Trade-Off", IEEE Transactions on Information Theory 26(4), 1980; P. Oechslin,
"Making a Faster Cryptanalytic Time-Memory Trade-Off", Advances in Cryptology
(CRYPTO 2003), LNCS 2729, 2003; D. Boneh and V. Shoup, "A Graduate Course in
Applied Cryptography", version 0.6, 2023, Section 18.7).

* `rainbowChain`: the chain `x 0, …, x t` with `x (i + 1) = R (i + 1) (f (x i))`.
* `rainbowChainCounted`: the chain together with its number of `f`-evaluations.
* `rainbowEndpoint`, `rainbowTableList`: the `m` stored endpoints, one per starting point.
* `rainbowSuffix`: the online suffix chain rebuilt from column `j`.
* `rainbowSuffixCounted`: the online suffix chain rebuilt from column `j`, with its
  number of `f`-evaluations.
* `rainbowRegenCounted`: sequential regeneration of one stored chain with its `f`-count.
* `rainbowCovered`: `y` appears as an `f`-value in a stored chain.
* `rainbowSearch`: the online phase over a precomputed table, with its `f`-evaluation
  and regeneration counts.
* `rainbowPrecomputeEvals`: the number of `f`-evaluations used building the `m` chains.
* `rainbowTableInversion`: correctness and deterministic costs of the table.

A Hellman table is the case of a single reduction function per table (`R` constant).
During precomputation a chain whose endpoint duplicates a stored one is discarded, which
is the `Function.Injective` hypothesis on the stored endpoints.
-/

@[expose] public section

namespace Cslib.Crypto.RainbowTable

/-- The rainbow chain from `x₀`: `x 0 = x₀` and `x (i + 1) = R (i + 1) (f (x i))`. -/
def rainbowChain {X : Type*} (f : X → X) (R : ℕ → X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | i + 1 => R (i + 1) (f (rainbowChain f R x₀ i))

/-- The rainbow chain together with its number of `f`-evaluations: one per step. -/
def rainbowChainCounted {X : Type*} (f : X → X) (R : ℕ → X → X) (x₀ : X) : ℕ → X × ℕ
  | 0 => (x₀, 0)
  | i + 1 => let (x, c) := rainbowChainCounted f R x₀ i; (R (i + 1) (f x), c + 1)

/-- The stored endpoint of one table chain: the chain point at column `t`. -/
def rainbowEndpoint {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) (j : Fin m) : X :=
  rainbowChain f R (starts j) t

/-- The stored table: the `m` pairs of starting point and endpoint. -/
def rainbowTableList {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) : List (X × X) :=
  List.ofFn fun j : Fin m => (starts j, rainbowEndpoint f R starts t j)

/-- The online suffix chain rebuilt from column `j`: `R j y` followed by the remaining
steps. -/
def rainbowSuffix {X : Type*} (f : X → X) (R : ℕ → X → X) (y : X) (j : ℕ) : ℕ → X
  | 0 => R j y
  | k + 1 => R (j + k + 1) (f (rainbowSuffix f R y j k))

/-- The online suffix chain together with its number of `f`-evaluations: one per step,
none for the initial `R j y`. -/
def rainbowSuffixCounted {X : Type*} (f : X → X) (R : ℕ → X → X) (y : X) (j : ℕ) :
    ℕ → X × ℕ
  | 0 => (R j y, 0)
  | k + 1 =>
    let (x, c) := rainbowSuffixCounted f R y j k; (R (j + k + 1) (f x), c + 1)

/-- Sequential regeneration of the chain from `x₀`: examine its first `t` points in
order, computing `f` once per point for both the preimage check and the next step.
Returns the preimage found, if any, with the number of `f`-evaluations spent. -/
def rainbowRegenCounted {X : Type*} [DecidableEq X] (f : X → X) (R : ℕ → X → X)
    (x₀ : X) (t : ℕ) (y : X) : Option X × ℕ :=
  go t 0 x₀ 0
where
  go : ℕ → ℕ → X → ℕ → Option X × ℕ
    | 0, _, _, c => (none, c)
    | fuel + 1, i, x, c =>
      let v := f x
      if v = y then (some x, c + 1)
      else go fuel (i + 1) (R (i + 1) v) (c + 1)

/-- `y` is covered by the table when it appears as a value `f x` at some chain point
before column `t` of some stored chain. -/
def rainbowCovered {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) (y : X) : Prop :=
  ∃ (j : Fin m) (i : ℕ), i < t ∧ f (rainbowChain f R (starts j) i) = y

/-- The outcome of the online phase: the preimage found, if any, with the number of
`f`-evaluations spent rebuilding suffix chains, the number of chain regenerations,
and the total `f`-evaluations spent inside regenerations. -/
structure RainbowSearchResult (X : Type*) where
  /-- The preimage returned, if the search found one. -/
  preimage : Option X
  /-- `f`-evaluations spent rebuilding online suffix chains. -/
  lookupEvals : ℕ
  /-- Stored chains regenerated after an endpoint match. -/
  regenCount : ℕ
  /-- `f`-evaluations spent inside regenerations, including preimage checks. -/
  regenEvals : ℕ

/-- The online phase over a precomputed `table`: for `j = t, …, 1`, rebuild the suffix
chain from column `j` starting with `R j y` and look its endpoint up in the table; on
a match, regenerate that stored chain sequentially and check it for a preimage of `y`,
moving on after a false alarm. The table is passed in so the search never rebuilds
stored endpoints; only suffix steps and regeneration steps count `f`-evaluations. -/
def rainbowSearch {X : Type*} [DecidableEq X] (f : X → X) (R : ℕ → X → X)
    (table : List (X × X)) (t : ℕ) (y : X) : RainbowSearchResult X :=
  go t
where
  go : ℕ → RainbowSearchResult X
    | 0 => ⟨none, 0, 0, 0⟩
    | fuel + 1 =>
      let j := fuel + 1
      let (cand, c0) := rainbowSuffixCounted f R y j (t - j)
      match table.find? (fun p => decide (p.2 = cand)) with
      | none =>
        let rest := go fuel
        ⟨rest.preimage, c0 + rest.lookupEvals, rest.regenCount, rest.regenEvals⟩
      | some p =>
        let (found, c1) := rainbowRegenCounted f R p.1 t y
        match found with
        | some x => ⟨some x, c0, 1, c1⟩
        | none =>
          let rest := go fuel
          ⟨rest.preimage, c0 + rest.lookupEvals, 1 + rest.regenCount,
            c1 + rest.regenEvals⟩

/-- The number of `f`-evaluations used building the `m` stored chains. -/
def rainbowPrecomputeEvals {X : Type*} (f : X → X) (R : ℕ → X → X) {m : ℕ}
    (starts : Fin m → X) (t : ℕ) : ℕ :=
  ((List.finRange m).map fun j => (rainbowChainCounted f R (starts j) t).2).sum

end Cslib.Crypto.RainbowTable

end

namespace Cslib.Crypto.RainbowTable

/-- The counted chain at column `i` is the chain point with exactly `i` evaluations. -/
private theorem chainCounted_eq {X : Type*} (f : X → X) (R : ℕ → X → X)
    (x₀ : X) (i : ℕ) :
    rainbowChainCounted f R x₀ i = (rainbowChain f R x₀ i, i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [rainbowChainCounted.eq_2, rainbowChain.eq_2, ih]

/-- The online suffix chain of length `k` uses exactly `k` evaluations. -/
private theorem suffixCounted_snd {X : Type*} (f : X → X) (R : ℕ → X → X)
    (y : X) (j k : ℕ) : (rainbowSuffixCounted f R y j k).2 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rainbowSuffixCounted.eq_2]
    rw [show rainbowSuffixCounted f R y j k =
      ((rainbowSuffixCounted f R y j k).1, (rainbowSuffixCounted f R y j k).2)
      from Prod.mk.eta.symm, ih]

/-- When the suffix starts on a stored chain, it stays on it: the suffix point after
`k` steps is the chain point at column `j + k`. -/
private theorem suffixCounted_fst_of {X : Type*} (f : X → X) (R : ℕ → X → X)
    (y : X) (j : ℕ) (x₀ : X) (h : R j y = rainbowChain f R x₀ j) (k : ℕ) :
    (rainbowSuffixCounted f R y j k).1 = rainbowChain f R x₀ (j + k) := by
  induction k with
  | zero => simp [rainbowSuffixCounted.eq_1, h]
  | succ k ih =>
    simp only [rainbowSuffixCounted.eq_2]
    rw [show rainbowSuffixCounted f R y j k =
      ((rainbowSuffixCounted f R y j k).1, (rainbowSuffixCounted f R y j k).2)
      from Prod.mk.eta.symm, ih,
      show j + (k + 1) = Nat.succ (j + k) from by omega, rainbowChain.eq_2]

/-- Regeneration examines at most one chain point per unit of fuel, so its counter
grows by at most the remaining fuel. -/
private theorem regen_go_snd_le {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (y : X) (fuel i : ℕ) (x : X) (c : ℕ) :
    (rainbowRegenCounted.go f R y fuel i x c).2 ≤ c + fuel := by
  induction fuel generalizing i x c with
  | zero => simp [rainbowRegenCounted.go.eq_1]
  | succ fuel ih =>
    rw [rainbowRegenCounted.go.eq_2]
    by_cases hxy : f x = y
    · rw [ite_eq_left hxy]
      change c + 1 ≤ c + (fuel + 1)
      omega
    · rw [ite_eq_right hxy]
      have hle := ih (i + 1) (R (i + 1) (f x)) (c + 1)
      omega

/-- Any preimage returned by a regeneration run really maps to `y`. -/
private theorem regen_go_sound {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (y : X) (fuel i : ℕ) (x : X) (c : ℕ) (z : X) :
    (rainbowRegenCounted.go f R y fuel i x c).1 = some z → f z = y := by
  induction fuel generalizing i x c z with
  | zero =>
    intro h
    rw [rainbowRegenCounted.go.eq_1] at h
    simp at h
  | succ fuel ih =>
    intro h
    rw [rainbowRegenCounted.go.eq_2] at h
    by_cases hxy : f x = y
    · rw [ite_eq_left hxy] at h
      have hxz : x = z := by simpa using h
      subst hxz
      exact hxy
    · rw [ite_eq_right hxy] at h
      exact ih _ _ _ _ h

/-- Regeneration from chain point `i`, with fuel for the rest of the chain, finds a
preimage when some later chain point before column `t` maps to `y`. -/
private theorem regen_go_complete {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (x₀ : X) (t : ℕ) (y : X)
    (fuel i : ℕ) (x : X) (c : ℕ) (hx : x = rainbowChain f R x₀ i)
    (hsum : i + fuel = t) (i' : ℕ) (hle : i ≤ i') (hlt : i' < t)
    (hcov : f (rainbowChain f R x₀ i') = y) :
    ∃ z, (rainbowRegenCounted.go f R y fuel i x c).1 = some z ∧ f z = y := by
  induction fuel generalizing i x c hx i' hle with
  | zero =>
    exfalso
    omega
  | succ fuel ih =>
    rw [rainbowRegenCounted.go.eq_2]
    by_cases hxy : f x = y
    · exact ⟨x, by rw [ite_eq_left hxy], hxy⟩
    · rw [ite_eq_right hxy]
      have hne : i ≠ i' := by
        rintro rfl
        rw [hx] at hxy
        exact hxy hcov
      have hle' : i + 1 ≤ i' := by omega
      have h2 := rainbowChain.eq_2 (f := f) (R := R) (x₀ := x₀) (i := i)
      have hx' : R (i + 1) (f x) = rainbowChain f R x₀ (i + 1) := by
        rw [hx]
        exact h2.symm
      have hsum' : i + 1 + fuel = t := by omega
      exact ih _ _ _ hx' hsum' _ hle' hlt hcov

/-- Each sequential regeneration uses at most `t` evaluations of `f`. -/
private theorem regen_count_bound {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (x₀ : X) (t : ℕ) (y : X) :
    (rainbowRegenCounted f R x₀ t y).2 ≤ t := by
  unfold rainbowRegenCounted
  have h := regen_go_snd_le f R y t 0 x₀ 0
  simpa using h

/-- Any preimage returned by regeneration really maps to `y`. -/
private theorem regen_sound {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (x₀ : X) (t : ℕ) (y : X) (z : X) :
    (rainbowRegenCounted f R x₀ t y).1 = some z → f z = y := by
  unfold rainbowRegenCounted
  exact regen_go_sound f R y t 0 x₀ 0 z

/-- Regeneration from a starting point finds a preimage when some chain point
before column `t` maps to `y`. -/
private theorem regen_complete {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) (x₀ : X) (t : ℕ) (y : X) (i' : ℕ)
    (hlt : i' < t) (hcov : f (rainbowChain f R x₀ i') = y) :
    ∃ z, (rainbowRegenCounted f R x₀ t y).1 = some z ∧ f z = y := by
  unfold rainbowRegenCounted
  exact regen_go_complete f R x₀ t y t 0 x₀ 0 rfl (by omega) i' (by omega) hlt hcov

/-- Table lookup finds a matching entry when the table contains one. -/
private theorem find?_some_of_exists {X : Type*} [DecidableEq X]
    (table : List (X × X)) (cand : X)
    (h : ∃ p ∈ table, p.2 = cand) :
    ∃ q, table.find? (fun p => decide (p.2 = cand)) = some q ∧
      q ∈ table ∧ q.2 = cand := by
  obtain ⟨p, hmem, hp2⟩ := h
  have hsome : (table.find? (fun p => decide (p.2 = cand))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨p, hmem, by simp [hp2]⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨q, hq, List.mem_of_find?_eq_some hq, ?_⟩
  simpa using List.find?_some hq

/-- The suffix costs over all columns sum to the triangular number. -/
private theorem triangular (t : ℕ) :
    (∑ j ∈ Finset.range (t + 1), (t - j)) = t * (t + 1) / 2 := by
  have h1 : (∑ j ∈ Finset.range (t + 1), (t - j))
      = ∑ j ∈ Finset.range (t + 1), j := by
    have hcongr : ∀ j ∈ Finset.range (t + 1), t - j = (t + 1) - 1 - j :=
      fun j _ => by omega
    have hsum : (∑ j ∈ Finset.range (t + 1), (t - j))
        = ∑ j ∈ Finset.range (t + 1), ((t + 1) - 1 - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hcongr j hj
    rw [hsum]
    exact Finset.sum_range_reflect (fun j => j) (t + 1)
  rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm (t + 1) t]

/-- The suffix step count at the current column is `t` minus the column. -/
private theorem suffix_c0 {X : Type*} (f : X → X) (R : ℕ → X → X)
    (y : X) (t fuel : ℕ) (cand : X) (c0 : ℕ)
    (hsc : rainbowSuffixCounted f R y (fuel + 1) (t - (fuel + 1)) = (cand, c0)) :
    c0 = t - (fuel + 1) := by
  have h := suffixCounted_snd f R y (fuel + 1) (t - (fuel + 1))
  rw [hsc] at h
  simpa using h

/-- At a covered column, the rebuilt suffix reaches the stored endpoint. -/
private theorem suffix_hits_endpoint {X : Type*} (f : X → X) (R : ℕ → X → X)
    {m : ℕ} (starts : Fin m → X) (t : ℕ) (y : X) (fuel : ℕ)
    (jstar : Fin m) (i : ℕ) (hi : i < t)
    (hcov : f (rainbowChain f R (starts jstar) i) = y) (hjeq : fuel + 1 = i + 1)
    (cand : X) (c0 : ℕ)
    (hsc : rainbowSuffixCounted f R y (fuel + 1) (t - (fuel + 1)) = (cand, c0)) :
    cand = rainbowEndpoint f R starts t jstar := by
  have hR : R (fuel + 1) y = rainbowChain f R (starts jstar) (fuel + 1) := by
    rw [hjeq]
    have h2 := rainbowChain.eq_2 (f := f) (R := R) (x₀ := starts jstar) (i := i)
    rw [← hcov]
    exact h2.symm
  have h1 := suffixCounted_fst_of f R y (fuel + 1) (starts jstar) hR (t - (fuel + 1))
  rw [hsc] at h1
  dsimp only at h1
  have hcol : (fuel + 1) + (t - (fuel + 1)) = t := by omega
  rw [hcol] at h1
  exact h1

/-- If the suffix candidate equals a stored endpoint, lookup returns an entry whose
starting point begins that stored chain; stored endpoints are pairwise distinct. -/
private theorem find_returns_starts {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) {m : ℕ} (starts : Fin m → X) (t : ℕ)
    (hend : Function.Injective (rainbowEndpoint f R starts t))
    (jstar : Fin m) (cand : X)
    (hcand : cand = rainbowEndpoint f R starts t jstar) :
    ∃ q, (rainbowTableList f R starts t).find? (fun p => decide (p.2 = cand))
      = some q ∧ q.1 = starts jstar := by
  have hmem : (starts jstar, rainbowEndpoint f R starts t jstar) ∈
      rainbowTableList f R starts t :=
    List.mem_ofFn.mpr ⟨jstar, rfl⟩
  obtain ⟨q, hq, hqmem, hq2⟩ :=
    find?_some_of_exists _ _ ⟨_, hmem, hcand.symm⟩
  refine ⟨q, hq, ?_⟩
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hqmem
  have hfst : starts j = q.1 := congrArg Prod.fst hj
  have hsnd : rainbowEndpoint f R starts t j = q.2 := congrArg Prod.snd hj
  have heq : rainbowEndpoint f R starts t j
      = rainbowEndpoint f R starts t jstar := by
    rw [hsnd, hq2]
    exact hcand
  have hjj : j = jstar := hend heq
  rw [← hfst, hjj]

/-- The online search over a table with pairwise distinct stored endpoints is sound,
cheap and complete: every preimage it returns maps to `y`; rebuilding suffixes
costs at most the triangular sum; at most one regeneration happens per column;
regeneration evaluations are bounded by the number of regenerations times `t`; and
a covered value is inverted once its column is reached. -/
private theorem search_go_all {X : Type*} [DecidableEq X]
    (f : X → X) (R : ℕ → X → X) {m : ℕ} (starts : Fin m → X) (t : ℕ) (y : X)
    (hend : Function.Injective (rainbowEndpoint f R starts t))
    (fuel : ℕ) :
    (∀ z, (rainbowSearch.go f R (rainbowTableList f R starts t) t y fuel).preimage =
        some z → f z = y)
    ∧ (rainbowSearch.go f R (rainbowTableList f R starts t) t y fuel).lookupEvals
        ≤ ∑ j ∈ Finset.range (fuel + 1), (t - j)
    ∧ (rainbowSearch.go f R (rainbowTableList f R starts t) t y fuel).regenCount ≤ fuel
    ∧ (rainbowSearch.go f R (rainbowTableList f R starts t) t y fuel).regenEvals
        ≤ (rainbowSearch.go f R (rainbowTableList f R starts t) t y fuel).regenCount * t
    ∧ (∀ (jstar : Fin m) (i : ℕ), i < t →
        f (rainbowChain f R (starts jstar) i) = y → i + 1 ≤ fuel →
        ∃ z, (rainbowSearch.go f R (rainbowTableList f R starts t) t y
          fuel).preimage = some z ∧ f z = y) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [rainbowSearch.go.eq_1] at hz
      simp at hz
    · simp [rainbowSearch.go.eq_1]
    · simp [rainbowSearch.go.eq_1]
    · simp [rainbowSearch.go.eq_1]
    · intro jstar i hi hcov hle
      omega
  | succ fuel ih =>
    obtain ⟨ihSound, ihLook, ihCount, ihEvals, ihComp⟩ := ih
    rw [rainbowSearch.go.eq_2]
    dsimp only
    generalize hsc : rainbowSuffixCounted f R y (fuel + 1) (t - (fuel + 1)) = p
    obtain ⟨cand, c0⟩ := p
    dsimp only
    generalize hfind : List.find? (fun p => decide (p.2 = cand))
      (rainbowTableList f R starts t) = o
    cases o with
    | none =>
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ihSound
      · have hc0 := suffix_c0 f R y t fuel cand c0 hsc
        rw [Finset.sum_range_succ]
        omega
      · omega
      · exact ihEvals
      · intro jstar i hi hcov hle
        by_cases hjeq : fuel + 1 = i + 1
        · have hcand := suffix_hits_endpoint f R starts t y fuel jstar i hi hcov
            hjeq cand c0 hsc
          obtain ⟨q, hq, -⟩ :=
            find_returns_starts f R starts t hend jstar cand hcand
          rw [hfind] at hq
          simp at hq
        · have hle' : i + 1 ≤ fuel := by omega
          exact ihComp jstar i hi hcov hle'
    | some p =>
      dsimp only
      generalize hrg : rainbowRegenCounted f R p.1 t y = r
      obtain ⟨found, c1⟩ := r
      dsimp only
      cases found with
      | some x =>
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          have hxz : x = z := by simpa using hz
          rw [← hxz]
          exact regen_sound f R p.1 t y x (by rw [hrg])
        · have hc0 := suffix_c0 f R y t fuel cand c0 hsc
          rw [Finset.sum_range_succ]
          omega
        · omega
        · have hc1 := regen_count_bound f R p.1 t y
          rw [hrg] at hc1
          simpa using hc1
        · intro jstar i hi hcov hle
          refine ⟨x, rfl, ?_⟩
          exact regen_sound f R p.1 t y x (by rw [hrg])
      | none =>
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact ihSound
        · have hc0 := suffix_c0 f R y t fuel cand c0 hsc
          rw [Finset.sum_range_succ]
          omega
        · omega
        · have hc1 := regen_count_bound f R p.1 t y
          rw [hrg] at hc1
          have hc1' : c1 ≤ t := by simpa using hc1
          rw [add_mul, one_mul]
          exact add_le_add hc1' ihEvals
        · intro jstar i hi hcov hle
          by_cases hjeq : fuel + 1 = i + 1
          · have hcand := suffix_hits_endpoint f R starts t y fuel jstar i hi hcov
              hjeq cand c0 hsc
            obtain ⟨q, hq, hq1⟩ :=
              find_returns_starts f R starts t hend jstar cand hcand
            have hpq : p = q := by simpa [hfind] using hq
            have hp1 : p.1 = starts jstar := by rw [hpq]; exact hq1
            obtain ⟨z, hz1, -⟩ := regen_complete f R (starts jstar) t y i hi hcov
            rw [← hp1, hrg] at hz1
            simp at hz1
          · have hle' : i + 1 ≤ fuel := by omega
            exact ihComp jstar i hi hcov hle'

set_option linter.unusedFintypeInType false in
/-- **Correctness and deterministic costs of rainbow-table inversion.** Let `f : X → X`
with `X` finite (so `N = Fintype.card X`), let `R j` be the reduction function at
column `j`, and let `starts` be `m` starting points whose stored endpoints are pairwise
distinct. Then a value appearing as `f x` in some stored chain is inverted to a
preimage by the online search over the precomputed table; building the `m` chains
evaluates `f` exactly `m * t` times; the table stores exactly `m` entries; the online
search uses at most `t * (t + 1) / 2` suffix evaluations of `f` and at most `t` chain
regenerations, with total regeneration evaluations at most `regenCount * t`; and each
sequential regeneration uses at most `t` evaluations of `f`. A Hellman table is the
case of a single reduction function per table.

Sources: M. E. Hellman, "A Cryptanalytic Time-Memory Trade-Off", IEEE Transactions on
Information Theory 26(4), 1980; P. Oechslin, "Making a Faster Cryptanalytic
Time-Memory Trade-Off", Advances in Cryptology (CRYPTO 2003), LNCS 2729, 2003;
D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023,
Section 18.7. -/
public theorem rainbowTableInversion {X : Type*} [DecidableEq X] [Fintype X] {m t : ℕ}
    (f : X → X) (R : ℕ → X → X) (starts : Fin m → X)
    (hend : Function.Injective (rainbowEndpoint f R starts t)) :
    (∀ y, rainbowCovered f R starts t y →
      ∃ x, (rainbowSearch f R (rainbowTableList f R starts t) t y).preimage = some x ∧
        f x = y)
      ∧ rainbowPrecomputeEvals f R starts t = m * t
      ∧ (rainbowTableList f R starts t).length = m
      ∧ (∀ y, (rainbowSearch f R (rainbowTableList f R starts t) t y).lookupEvals ≤
          t * (t + 1) / 2 ∧
        (rainbowSearch f R (rainbowTableList f R starts t) t y).regenCount ≤ t ∧
        (rainbowSearch f R (rainbowTableList f R starts t) t y).regenEvals ≤
          (rainbowSearch f R (rainbowTableList f R starts t) t y).regenCount * t)
      ∧ (∀ x₀ y, (rainbowRegenCounted f R x₀ t y).2 ≤ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hcov
    obtain ⟨jstar, i, hi, hcov⟩ := hcov
    have hle : i + 1 ≤ t := by omega
    obtain ⟨-, -, -, -, hComp⟩ := search_go_all f R starts t y hend t
    unfold rainbowSearch
    exact hComp jstar i hi hcov hle
  · have hpoint : ∀ j : Fin m, (rainbowChainCounted f R (starts j) t).2 = t :=
      fun j => congrArg Prod.snd (chainCounted_eq f R (starts j) t)
    unfold rainbowPrecomputeEvals
    rw [show (fun j => (rainbowChainCounted f R (starts j) t).2)
        = Function.const (Fin m) t from funext hpoint]
    rw [List.map_const, List.length_finRange, List.sum_replicate, nsmul_eq_mul,
      Nat.cast_id]
  · unfold rainbowTableList
    exact List.length_ofFn
  · intro y
    unfold rainbowSearch
    obtain ⟨-, hLook, hCount, hEvals, -⟩ := search_go_all f R starts t y hend t
    refine ⟨?_, hCount, hEvals⟩
    have htri := triangular t
    rw [← htri]
    exact hLook
  · intro x₀ y
    exact regen_count_bound f R x₀ t y

end Cslib.Crypto.RainbowTable
