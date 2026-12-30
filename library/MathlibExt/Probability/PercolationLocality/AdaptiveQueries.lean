/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
public import MathlibExt.Probability.Percolation.Exploration
public import MathlibExt.Probability.Percolation.SurfaceReassembly

/-! # Finite histories of a procedure querying previously unseen Bernoulli coordinates -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech

/-- **Adaptive bond procedure.** At each state $s$ there is a finite set of inspected coordinates
and either a fresh query or a halt. A queried bit selects one of two next states; the query and
all previously inspected coordinates are then known.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
structure BondProcedure (E S : Type*) where
  /-- **Inspected coordinates.** The finite set of bits known at a state $s$.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  seen : S → Finset E
  /-- **Next query.** A coordinate $e$ to inspect, or no coordinate when exploration has stopped.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  query : S → Option E
  /-- **Update.** The state following a query with the specified answer $b\in\{0,1\}$.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  step : S → Bool → S
  /-- **Freshness.** A query for a coordinate $e$ is never made to an already inspected
  coordinate.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  fresh : ∀ s e, query s = some e → e ∉ seen s
  /-- **Retention.** An update with answer $b$ retains previously inspected coordinates.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  retain : ∀ s e, query s = some e → ∀ b, seen s ⊆ seen (step s b)
  /-- **Recording the query.** The coordinate just observed is known in the updated state $s'$.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  record : ∀ s e, query s = some e → ∀ b, e ∈ seen (step s b)

namespace BondProcedure

variable {E S : Type*} (P : BondProcedure E S)

/-- **State after a finite number of queries.** Start at $a$, use the bit at each chosen
coordinate to update the state, and remain in a halted state at all subsequent times.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def run (a : S) (ω : E → Bool) : ℕ → S
  | 0 => a
  | n + 1 => let s := run a ω n
             match P.query s with
             | none => s
             | some e => P.step s (ω e)

/-- **Finite envelope of possible states.** Start from the singleton $\{a\}$. At each step take
the union of the previous envelope and both images under the update, whether or not a query
actually occurs.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def envelope (a : S) : ℕ → Finset S := by
  classical
  exact fun n => Nat.rec {a} (fun _ U => U ∪ U.image (fun s => P.step s false) ∪
    U.image (fun s => P.step s true)) n

/-- **The state lies in the finite envelope.** This holds for every input field $\omega$ and time
$n$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem run_mem (a : S) (ω : E → Bool) (n : ℕ) : P.run a ω n ∈ P.envelope a n := by
  classical
  induction n with
  | zero => exact Finset.mem_singleton_self a
  | succ n ih =>
    let s := P.run a ω n
    simp only [run]
    change (match P.query s with | none => s | some e => P.step s (ω e)) ∈ _
    cases h : P.query s with
    | none => exact Finset.mem_union_left _ (Finset.mem_union_left _ ih)
    | some e =>
      change P.step s (ω e) ∈ _
      cases ω e with
      | false =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih))
      | true => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)

private theorem stable (a : S) (ω η : E → Bool) (n : ℕ)
    (ha : ∀ e ∈ P.seen (P.run a ω n), ω e = η e) : P.run a η n = P.run a ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := P.run a ω n
    by_cases hn : P.query s = none
    · have hc : P.run a ω (n+1) = s := by
        change (match P.query s with | none => s | some i => P.step s (ω i)) = _
        rw [hn]
      rw [hc] at ha ⊢
      have hpre := ih ha
      rw [run, hpre]
      change (match P.query s with | none => s | some e => P.step s (η e)) = _
      rw [hn]
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hn
      have hc : P.run a ω (n+1) = P.step s (ω e) := by
        change (match P.query s with | none => s | some i => P.step s (ω i)) = _
        rw [he]
      have keep := P.retain s e he (ω e)
      have hpre := ih (fun i hi => ha i (hc ▸ keep hi))
      have heq := ha e (hc ▸ P.record s e he (ω e))
      rw [hc, run, hpre]
      change (match P.query s with | none => s | some i => P.step s (η i)) = _
      rw [he]; exact congrArg (P.step s) heq.symm

/-- **State event depends on its inspected coordinates.** Knowing their values suffices to decide
whether a run is in a specified state $s$. The inspected set need not be deterministic for the
unconditioned run.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem fiber_dep (a : S) (n : ℕ) (s : S) : StatMech.DependsOn
    {ω : E → Bool | P.run a ω n = s} (P.seen s : Set E) := by
  intro ω η hag
  exact ⟨fun h => (stable P a ω η n (fun i hi => (hag i (h ▸ hi)).symm)).trans h,
    fun h => (stable P a η ω n (fun i hi => hag i (h ▸ hi))).trans h⟩

end BondProcedure

attribute [inherit_doc BondProcedure.run] BondProcedure.run.eq_1 BondProcedure.run.eq_2

end MathlibExt.Probability.PercolationLocality
