/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Streaming.MisraGriesFrequentItems
public import MathlibExt.Probability.Streaming.AMSSketch

/-!
# The Misra–Gries frequency estimates

The first pass has a finite state from which the entire ordered list of counters can be
recovered. The state need not store the number of decrement rounds.
-/

public section

namespace Cslib.Algorithms.Lean.MisraGries

open MathlibExt.Probability.Streaming.AMS (freq)

private theorem exists_table_codec (n m k : ℕ) :
    let State := Fin (2 ^ ((k - 1) * (Nat.clog 2 (n + 1) + Nat.clog 2 (m + 1))))
    ∃ (encode : List (Fin n × ℕ) → State) (decode : State → List (Fin n × ℕ)),
      ∀ c, c.length ≤ k - 1 → mass c ≤ m → decode (encode c) = c := by
  let Slot := Option (Fin n) × Fin (m + 1)
  let pack : Option (Fin n × ℕ) → Slot
    | none => (none, 0)
    | some (x, a) => (some x, ⟨a % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  let unpack (e : Slot) := e.1.map (fun x => (x, e.2.val))
  have htable (r : ℕ) (c : List (Fin n × ℕ)) (hl : c.length ≤ r) (hm : mass c ≤ m) :
      (List.ofFn fun i : Fin r => pack c[i.val]?).filterMap unpack = c := by
    induction r generalizing c with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]
    | succ r ih =>
      rw [List.ofFn_succ, List.filterMap_cons]
      cases c with
      | nil => exact ih [] (by simp) hm
      | cons e c =>
        change e.2 + mass c ≤ m at hm
        have he : unpack (pack (some e)) = some e := by
          simp [unpack, pack, Nat.mod_eq_of_lt (show e.2 < m + 1 by omega)]
        simp only [Fin.val_zero, List.getElem?_cons_zero, he, Fin.val_succ,
          List.getElem?_cons_succ, ih c (Nat.le_of_succ_le_succ hl) (by omega)]
  intro State
  obtain ⟨f⟩ : Nonempty ((Fin (k - 1) → Slot) ↪ State) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact paddedTable_fits n m k)
  refine ⟨fun c => f (fun i => pack c[i.val]?),
    fun b => (List.ofFn (Function.invFun f b)).filterMap unpack, fun c hl hm => ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun f.injective]
  exact htable _ c hl hm

/-- **The Misra–Gries frequency estimates.** For $k ≥ 1$ and an alphabet of size $n$, a
single left-to-right pass recovers the Misra–Gries table for every stream of length $m ≤ M$
using $(k-1)(\lceil\log_2(n+1)\rceil + \lceil\log_2(M+1)\rceil)$ bits of state. For every
token $a$ of frequency $f_a$, its counter (zero if absent) lies in $[f_a-m/k,f_a]$. The
at most $k-1$ retained keys include every token of frequency strictly above $m/k$, and a
second pass counting just these keys returns exactly the tokens above that threshold.
The explicit bit budget is this library's version of the $O(k(\log m + \log n))$ space bound.

Source: [A. Chakrabarti, *Data Stream Algorithms* (Unit 1, Algorithm 1, Theorem 1.3.1
and §1.4)][chakrabarti2025data] (not read; unverified). -/
theorem frequency_estimates (n M k : ℕ) (hk : 0 < k) :
    let State := Fin (2 ^ ((k - 1) * (Nat.clog 2 (n + 1) + Nat.clog 2 (M + 1))))
    ∃ (init : State) (update : State → Fin n → State) (decode : State → List (Fin n × ℕ)),
      ∀ s : List (Fin n), s.length ≤ M →
        decode (s.foldl update init) = (run k s).1 ∧
        (candidates k s).card ≤ k - 1 ∧
        ∀ a, freq s a - s.length / (k : ℝ) ≤ counter (run k s).1 a ∧
          (counter (run k s).1 a : ℝ) ≤ freq s a ∧
          (s.length / (k : ℝ) < freq s a → a ∈ candidates k s) ∧
          (a ∈ frequentItems k s ↔ s.length / (k : ℝ) < freq s a) := by
  intro State
  obtain ⟨encode, decode, hdecode⟩ := exists_table_codec n M k
  let update (b : State) (x : Fin n) := encode (step k (decode b, 0) x).1
  refine ⟨encode [], update, decode, fun s hs => ⟨?_, card_candidates_le k s, ?_⟩⟩
  · have recover (t : List (Fin n)) (ht : t.length ≤ M) :
        decode (encode (run k t).1) = (run k t).1 := by
      apply hdecode _ (run_length_le k t)
      exact (Nat.le_add_left _ _).trans ((rounds_mul_add_mass k hk t).le.trans ht)
    suffices h : s.foldl update (encode []) = encode (run k s).1 by rw [h, recover s hs]
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton t x ih =>
      have ht : t.length ≤ M := by simp at hs; omega
      rw [List.foldl_append, ih ht, List.foldl_cons, List.foldl_nil]
      dsimp only [update]
      rw [recover t ht]
      simp [run, List.foldl_append, step, apply_ite Prod.fst]
  · intro a
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have heavy : s.length / (k : ℝ) < freq s a ↔ s.length < s.count a * k := by
      rw [div_lt_iff₀ hk', freq]
      norm_cast
    refine ⟨?_, Nat.cast_le.mpr (counter_le_freq k s a),
      fun h => mem_candidates_of_heavy (heavy.mp h), (mem_frequentItems_iff k s a).trans heavy.symm⟩
    rw [sub_le_comm, le_div_iff₀ hk', freq, ← Nat.cast_sub (counter_le_freq k s a)]
    exact_mod_cast (error_bound k s a).trans (Nat.sub_le _ _)

end Cslib.Algorithms.Lean.MisraGries
