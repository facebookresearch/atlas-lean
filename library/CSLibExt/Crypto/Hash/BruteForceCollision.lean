/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Data.FinEnum

/-!
# Brute-force collision search

Let `M` and `T` be types with decidable equality and let `ms = [m₁, …, mₛ]` be a list of
messages in `M`. The brute-force collision search `search ms` is an oracle algorithm
(`Framework.OracleComp M T`) with oracle access to a function `f : M → T`: it queries `f` at
`m₁, …, mₛ`, in this order, and then returns the pair `(mᵢ, mⱼ)` with `i < j`, `f mᵢ = f mⱼ` and
`mᵢ ≠ mⱼ` of least `i` and then least `j`, or fails (`none`) when there is none. For distinct
messages the condition `mᵢ ≠ mⱼ` always holds, so the search returns the first pair of messages
with equal digests, if there is one. `finder f ms m₀` is the search as a collision finder in the
collision game `Framework.collGame` of `f`, taken as a hash family with a single key, which is
Boneh and Shoup's Attack Game 8.1 for a keyless hash function: it runs the search against `f` and
outputs the pair found, or the non-collision `(m₀, m₀)` when the search fails.

`search_spec` (Boneh and Shoup, Section 8.3): if the messages `m₁, …, mₛ` are distinct, then

* for every `f : M → T`, the search queries `f` exactly at `m₁, …, mₛ`, so it makes `s`
  evaluations of `f`;
* for every `f : M → T`, every pair the search returns is a collision of `f`
  (`Framework.IsCollision`);
* if `f : M → T` takes values in a finite set `D` with `|D| < s`, the search finds a collision with
  probability `1`: it does not fail, and for every `m₀`, `finder f ms m₀` has collision advantage
  `1`;
* for `ℓ`-bit digests, `f : M → BitVec ℓ`, `2 ^ ℓ + 1` distinct messages suffice.

The third clause is the pigeonhole principle (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`)
applied to the `s` digests, which lie in `D`. As in the Framework's cost model for oracle
algorithms, only the evaluations of `f` are counted; the comparisons of the search are free.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Sections 8.1 (Attack Game 8.1) and 8.3.
-/

@[expose] public section

namespace Cslib.Crypto.BruteForceCollision

open Cslib.Crypto.Framework

/-! ### The query phase -/

section Query

variable {M T : Type*}

-- The query phase: query the messages in order, then continue with the message–digest pairs.
def queryAll {α : Type*} : List M → (List (M × T) → OracleComp M T α) → OracleComp M T α
  | [], k => k []
  | m :: ms, k => OracleComp.query m fun t => queryAll ms fun ps => k ((m, t) :: ps)

theorem run_queryAll {α : Type*} (f : M → T) :
    ∀ (ms : List M) (k : List (M × T) → OracleComp M T α),
      (queryAll ms k).run f = (k (ms.map fun m => (m, f m))).run f
  | [], _ => rfl
  | m :: ms, k => run_queryAll f ms fun ps => k ((m, f m) :: ps)

theorem queries_queryAll {α : Type*} (f : M → T) :
    ∀ (ms : List M) (k : List (M × T) → OracleComp M T α),
      (queryAll ms k).queries f = ms ++ (k (ms.map fun m => (m, f m))).queries f
  | [], _ => rfl
  | m :: ms, k => by
    change m :: (queryAll ms fun ps => k ((m, f m) :: ps)).queries f = _
    rw [queries_queryAll f ms]
    rfl

end Query

/-! ### The search phase -/

section Search

variable {M T : Type*} [DecidableEq M] [DecidableEq T]

-- The search phase on a list of message–digest pairs: the first entry `(m, t)` that is followed
-- by an entry `(m', t)` with `m' ≠ m`, paired with the first such `m'`; `none` if there is none.
def firstCollision : List (M × T) → Option (M × M)
  | [] => none
  | (m, t) :: rest =>
    match rest.find? fun q => decide (q.2 = t ∧ q.1 ≠ m) with
    | some q => some (m, q.1)
    | none => firstCollision rest

-- A pair that `firstCollision` returns consists of two distinct messages with one digest.
theorem firstCollision_spec {a b : M} :
    ∀ {ps : List (M × T)}, firstCollision ps = some (a, b) →
      a ≠ b ∧ ∃ t, (a, t) ∈ ps ∧ (b, t) ∈ ps
  | [], h => by simp [firstCollision] at h
  | (m, t) :: rest, h => by
    simp only [firstCollision] at h
    split at h
    · next q hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hq₁ := List.find?_some hq
      have hp : q.2 = t ∧ q.1 ≠ m := of_decide_eq_true hq₁
      refine ⟨hp.2.symm, t, List.mem_cons_self, List.mem_cons_of_mem _ ?_⟩
      rw [← hp.1]
      exact List.mem_of_find?_eq_some hq
    · obtain ⟨hab, t', ha, hb⟩ := firstCollision_spec h
      exact ⟨hab, t', List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

-- `firstCollision` fails exactly when entries with one digest always carry one message.
theorem firstCollision_eq_none_iff {ps : List (M × T)} :
    firstCollision ps = none ↔ ∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p.1 = q.1 := by
  induction ps with
  | nil => simp [firstCollision]
  | cons e rest ih =>
    obtain ⟨m, t⟩ := e
    simp only [firstCollision]
    split
    · next q hq =>
      have hq₁ := List.find?_some hq
      have hp : q.2 = t ∧ q.1 ≠ m := of_decide_eq_true hq₁
      refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => absurd ?_ hp.2⟩
      exact h q (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hq)) (m, t)
        List.mem_cons_self hp.1
    · next hq =>
      have hrest : ∀ q ∈ rest, q.2 = t → q.1 = m := fun q hq' hqt => by
        by_contra hqm
        exact List.find?_eq_none.1 hq q hq' (decide_eq_true ⟨hqt, hqm⟩)
      rw [ih]
      refine ⟨fun h p hp q hq' hpq => ?_, fun h p hp q hq' hpq =>
        h p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq') hpq⟩
      rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq' with rfl | hq'
      · rfl
      · exact (hrest q hq' hpq.symm).symm
      · exact hrest p hp hpq
      · exact h p hp q hq' hpq

/-! ### The search and its collision finder -/

-- The brute-force collision search: query the oracle at every message, in order, then search the
-- message–digest pairs with `firstCollision`.
def search (ms : List M) : OracleComp M T (Option (M × M)) :=
  queryAll ms fun ps => .pure (firstCollision ps)

theorem queries_search (ms : List M) (f : M → T) : (search ms).queries f = ms := by
  rw [search, queries_queryAll]
  exact List.append_nil ms

theorem run_search (ms : List M) (f : M → T) :
    (search ms).run f = firstCollision (ms.map fun m => (m, f m)) :=
  run_queryAll f ms _

theorem isCollision_of_run_search {ms : List M} {f : M → T} {p : M × M}
    (h : (search ms).run f = some p) : IsCollision f p := by
  obtain ⟨a, b⟩ := p
  rw [run_search] at h
  obtain ⟨hab, t, ha, hb⟩ := firstCollision_spec h
  obtain ⟨a', -, ha'⟩ := List.mem_map.1 ha
  obtain ⟨b', -, hb'⟩ := List.mem_map.1 hb
  obtain ⟨rfl, hfa⟩ := Prod.mk.inj ha'
  obtain ⟨rfl, hfb⟩ := Prod.mk.inj hb'
  exact ⟨hab, hfa.trans hfb.symm⟩

-- The pigeonhole principle: more distinct messages than possible digests force a collision.
theorem isSome_run_search {ms : List M} (hms : ms.Nodup) {D : Finset T} {f : M → T}
    (hD : ∀ m, f m ∈ D) (hs : D.card < ms.length) : ((search ms).run f).isSome := by
  have hcard : D.card < ms.toFinset.card := by rwa [List.toFinset_card_of_nodup hms]
  obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) fun a _ => hD a
  rw [run_search, Option.isSome_iff_ne_none, Ne, firstCollision_eq_none_iff]
  intro h
  exact hxy (h (x, f x) (List.mem_map_of_mem (List.mem_toFinset.1 hx)) (y, f y)
    (List.mem_map_of_mem (List.mem_toFinset.1 hy)) hf)

-- The search as a collision finder for `f`, a hash function with a single key: it runs the
-- search against `f` and outputs the pair found, or `(m₀, m₀)`, which is no collision, when the
-- search fails.
noncomputable def finder (f : M → T) (ms : List M) (m₀ : M) : CollisionFinder Unit M Unit where
  coins := PMF.pure ()
  find _ _ := ((search ms).run f).getD (m₀, m₀)

theorem collAdvantage_finder {ms : List M} (hms : ms.Nodup) {D : Finset T} {f : M → T}
    (hD : ∀ m, f m ∈ D) (hs : D.card < ms.length) (m₀ : M) :
    collAdvantage ⟨PMF.pure (), fun _ => f⟩ (finder f ms m₀) = 1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (isSome_run_search hms hD hs)
  refine collAdvantage_eq_one_of_forall _ _ fun _ _ => ?_
  change IsCollision f (((search ms).run f).getD (m₀, m₀))
  rw [hp, Option.getD_some]
  exact isCollision_of_run_search hp

/-- **Brute-force collision search.** Let `ms = [m₁, …, mₛ]` be a list of distinct messages in
`M`. With oracle access to a function `f : M → T`, the search `search ms` queries `f` at
`m₁, …, mₛ`, in this order, and then returns the pair `(mᵢ, mⱼ)` with `i < j`, `f mᵢ = f mⱼ` and
`mᵢ ≠ mⱼ` (automatic for distinct messages) of least `i` and then least `j`, or fails when there is
none. Then:

* for every `f : M → T`, the search queries `f` exactly at `m₁, …, mₛ`, in this order: it makes
  `s` evaluations of `f`;
* for every `f : M → T`, every pair the search returns is a collision of `f`, two distinct
  messages with equal digests (`IsCollision`);
* if `f : M → T` takes values in a finite set `D` with `|D| < s`, the search finds a collision
  with probability `1`: it does not fail, and for every `m₀ : M` the collision finder
  `finder f ms m₀`, which runs the search against `f` and outputs the pair found, or the
  non-collision `(m₀, m₀)` if the search fails, wins the collision game `collGame` of `f`, as a
  hash family with a single key, with probability `1`;
* for `ℓ`-bit digests, `2 ^ ℓ + 1` distinct messages suffice: if `s = 2 ^ ℓ + 1`, the same holds
  for every `f : M → BitVec ℓ`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.3. -/
theorem search_spec (ms : List M) (hms : ms.Nodup) :
    (∀ f : M → T, (search ms).queries f = ms) ∧
    (∀ (f : M → T) (p : M × M), (search ms).run f = some p → IsCollision f p) ∧
    (∀ (D : Finset T) (f : M → T), (∀ m, f m ∈ D) → D.card < ms.length →
      ((search ms).run f).isSome ∧
        ∀ m₀ : M, collAdvantage ⟨PMF.pure (), fun _ => f⟩ (finder f ms m₀) = 1) ∧
    (∀ (ℓ : ℕ) (f : M → BitVec ℓ), ms.length = 2 ^ ℓ + 1 →
      ((search ms).run f).isSome ∧
        ∀ m₀ : M, collAdvantage ⟨PMF.pure (), fun _ => f⟩ (finder f ms m₀) = 1) := by
  refine ⟨queries_search ms, fun _ _ => isCollision_of_run_search,
    fun _ _ hD hs => ⟨isSome_run_search hms hD hs, collAdvantage_finder hms hD hs⟩,
    fun ℓ f hs => ?_⟩
  have hcard : (Finset.univ : Finset (BitVec ℓ)).card < ms.length := by
    rw [Finset.card_univ, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, hs]
    exact Nat.lt_succ_self _
  exact ⟨isSome_run_search hms (fun _ => Finset.mem_univ _) hcard,
    collAdvantage_finder hms (fun _ => Finset.mem_univ _) hcard⟩

end Search

end Cslib.Crypto.BruteForceCollision
