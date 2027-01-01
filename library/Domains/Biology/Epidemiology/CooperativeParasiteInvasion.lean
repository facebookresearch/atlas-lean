/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic
import Domains.Biology.PopulationGenetics.Haldane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invasion threshold for cooperative parasites on a configuration-model host graph

One of `N = n + 1` hosts on a `d n`-regular configuration multigraph is infected at first. An
infection kills the host and releases `v n` parasites. In every generation each living parasite
moves along a uniformly chosen half-edge. A living host hit by at least two parasites is infected,
and a living host hit by exactly one parasite is infected with probability `ρ n`.

## Main definitions

All names below lie in the namespace `WantedExt.Biology.CooperativeParasiteInvasionWanted`.

* `Matching`: the perfect matchings of the labelled half-edges, that is, the host graphs.
* `Particle`, `State`, `initialState`, `step`, `run`: the parasites, the states of the process and
  its dynamics for given half-edge choices and trials.
* `cumulativeInfections`: the number of hosts infected so far.
* `finiteInvasionProb`, `invasionProb`: the probability that at least `u * N` hosts are infected by
  generation `t`, and at some time, averaged over the matchings.

## Main results

* `WantedExt.Biology.CooperativeParasiteInvasionWanted.tendsto_invasionProb`: let `d n > 0`, let
  `N * d n` be even, `d n = Θ(N ^ β)` with `0 < β < 1`, `v n → ∞` and `ρ n * v n → x ≤ 1`. For
  every `0 < u ≤ 1` the invasion probability tends to `0` if `v n = o(√(d n))`. If
  `v n ~ c * √(d n)` with `c > 0`, it tends to the survival probability of the Galton–Watson process
  with Poisson offspring of mean `c ^ 2 / 2 + x`, which is `0` when this mean is at most `1`. If
  `√(d n) = o(v n)`, the probability that every host is infected tends to `1`.

## Proof

The matching is fixed first. Union bounds over sets of half-edges show that, with probability
tending to one, a matching has these properties: small sets of hosts have few internal half-edges,
few hosts are badly connected to a set of hosts of positive density, the multiplicity of every pair
of hosts is bounded, and few pairs of half-edges over a bounded set of hosts share their target.
Given such a matching the process is a Markov chain, and the invasion probability is the limit of
the iterates of its one-generation expectation operator.

* Early phase: as long as boundedly many hosts are dead, one generation composes the generating
  function of the number of hosts that still carry all their offspring with the generating function
  of the Poisson law, up to a small error. This gives the upper bound in the first two regimes, and
  many such hosts with almost the survival probability.
* Growth: a second-moment bound, from the negative association of two exclusive occupancy counts,
  shows that the number of these hosts grows geometrically until a positive density of the hosts is
  dead.
* Finish: a Chernoff bound shows that all but few hosts then carry many parasites, and that the
  set of the other hosts shrinks geometrically until every host is infected.

When `√(d n) = o(v n)`, the growth estimate is applied with `⌊A * √(d n)⌋₊` offspring for a large
constant `A`: the infection probability of a host is monotone in the number of parasites that reach
it, so counting only a part of them gives a lower bound.

Source: V. Brouard and C. Pokalyuk, *Invasion of cooperative parasites in moderately structured
host populations*, Stochastic Processes and their Applications 153 (2022), 221–263
(not read; unverified); arXiv:2201.02249, Definition 2.1, Theorem 2.2 and Propositions 3.3, 4.1
and 5.1 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.CooperativeParasiteInvasionWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

/-- A configuration multigraph is a perfect matching of labelled half-edges;
loops and parallel edges are retained. -/
abbrev Matching (N d : ℕ) : Type :=
  {σ : Equiv.Perm (Fin N × Fin d) // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

/-- A parasite's label is its birth host and its index among that host's offspring.
Each host gives birth at most once. -/
abbrev Particle (N v : ℕ) := Fin N × Fin v

/-- Dead hosts and positions of the parasites already born and still alive. -/
abbrev State (N v : ℕ) := (Fin N → Bool) × (Particle N v → Option (Fin N))

/-- One initially infected host has died and released its offspring. -/
def initialState {N v : ℕ} (i : Fin N) : State N v :=
  (fun j => decide (j = i), fun p => if p.1 = i then some i else none)

/-- One simultaneous generation, with one half-edge choice per parasite and one
Bernoulli trial per host. A single unsuccessful attacker dies; parasites at previously
empty vertices survive. Newly infected hosts release their labelled offspring. -/
def step {N d v : ℕ} (σ : Matching N d) (s : State N v)
    (edge : Particle N v → Fin d) (coin : Fin N → Bool) : State N v :=
  let arrival : Particle N v → Option (Fin N) := fun p =>
    (s.2 p).map fun i => (σ.1 (i, edge p)).1
  let attacks : Fin N → ℕ := fun i => (univ.filter fun p => arrival p = some i).card
  let fresh : Fin N → Bool := fun i => !s.1 i &&
    (decide (2 ≤ attacks i) || (decide (attacks i = 1) && coin i))
  (fun i => s.1 i || fresh i, fun p =>
    if fresh p.1 then some p.1 else
      match arrival p with
      | none => none
      | some i => if s.1 i then some i else none)

/-- The state after `t` generations using the first `t` independent movement and trial arrays. -/
def run {N d v : ℕ} (σ : Matching N d) (i : Fin N) :
    (t : ℕ) → (Fin t × Particle N v → Fin d) → (Fin t × Fin N → Bool) → State N v
  | 0, _, _ => initialState i
  | t + 1, edge, coin =>
      step σ (run σ i t (fun p => edge (p.1.castSucc, p.2))
        (fun p => coin (p.1.castSucc, p.2)))
        (fun p => edge (Fin.last t, p)) (fun j => coin (Fin.last t, j))

/-- Cumulative infections, including the initially infected host. -/
def cumulativeInfections {N v : ℕ} (s : State N v) : ℕ :=
  (univ.filter fun i => s.1 i = true).card

open Classical in
/-- Probability of reaching `u * N` cumulative infections by generation `t`, averaged
uniformly over all half-edge matchings. Conditional on the matching, every parasite chooses
an incident half-edge independently and uniformly each generation, and singleton attacks
use independent Bernoulli trials with success probability `ρ`. For an inadmissible graph
with no matching or no available half-edge, the finite-horizon formula is still defined. -/
noncomputable def finiteInvasionProb {N : ℕ} (d v : ℕ) (ρ : unitInterval)
    (i : Fin N) (u : ℝ) (t : ℕ) : ℝ :=
  let movement : Measure (Fin t × Particle N v → Fin d) :=
    Measure.pi fun _ => uniformOn (Set.univ : Set (Fin d))
  let trials : Measure (Fin t × Fin N → Bool) :=
    Measure.pi fun _ => bernoulliMeasure true false ρ
  (∑ σ : Matching N d, (movement.prod trials).real
    {ω | u * N ≤ (cumulativeInfections (run σ i t ω.1 ω.2) : ℝ)}) /
      (Fintype.card (Matching N d) : ℝ)

/-- Probability of `∃ t, cumulativeInfections t ≥ u * N`. Cumulative infections never
decrease, so this is the supremum of the consistent finite-horizon event probabilities. -/
noncomputable def invasionProb {N : ℕ} (d v : ℕ) (ρ : unitInterval)
    (i : Fin N) (u : ℝ) : ℝ :=
  ⨆ t, finiteInvasionProb d v ρ i u t

section Matchings

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- The permutations that restrict to a fixed-point-free involution of `H` and fix the
complement of `H`. -/
private def pairings (H : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun σ => (∀ h ∈ H, σ h ≠ h ∧ σ (σ h) = h) ∧ ∀ h ∉ H, σ h = h

private theorem mem_pairings {H : Finset α} {σ : Equiv.Perm α} :
    σ ∈ pairings H ↔ (∀ h ∈ H, σ h ≠ h ∧ σ (σ h) = h) ∧ ∀ h ∉ H, σ h = h := by
  simp [pairings]

private theorem pairings_apply_mem {H : Finset α} {σ : Equiv.Perm α} (hσ : σ ∈ pairings H)
    {h : α} (hh : h ∈ H) : σ h ∈ H := by
  rw [mem_pairings] at hσ
  by_contra hc
  have h1 := hσ.2 _ hc
  have h2 := hσ.1 h hh
  exact h2.1 (h1.symm.trans h2.2)

private theorem swap_mul_mem_pairings {H : Finset α} {h k : α} (hh : h ∈ H) (hk : k ∈ H)
    (hhk : k ≠ h) {τ : Equiv.Perm α} (hτ : τ ∈ pairings (H \ {h, k})) :
    Equiv.swap h k * τ ∈ pairings H := by
  have hm := hτ
  rw [mem_pairings] at hτ ⊢
  have h1 : τ h = h := hτ.2 h (by simp)
  have h2 : τ k = k := hτ.2 k (by simp)
  have key : ∀ x, x ≠ h → x ≠ k → τ x ≠ h ∧ τ x ≠ k := fun x hx hy =>
    ⟨fun hc => hx (τ.injective (hc.trans h1.symm)), fun hc => hy (τ.injective (hc.trans h2.symm))⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxh : x = h
    · subst hxh; simp [h1, h2, hhk]
    by_cases hxk : x = k
    · subst hxk; simp [h1, h2, hhk.symm]
    obtain ⟨k1, k2⟩ := key x hxh hxk
    have h3 := hτ.1 x (by simp [hx, hxh, hxk])
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne k1 k2]
    rw [h3.2]
    exact ⟨h3.1, Equiv.swap_apply_of_ne_of_ne hxh hxk⟩
  · have hxh : x ≠ h := fun hc => hx (hc ▸ hh)
    have hxk : x ≠ k := fun hc => hx (hc ▸ hk)
    have h3 := hτ.2 x (by simp [hx])
    simp [h3, Equiv.swap_apply_of_ne_of_ne hxh hxk]

private theorem swap_mul_mem_pairings_sdiff {H : Finset α} {h k : α} (hh : h ∈ H)
    {σ : Equiv.Perm α} (hσ : σ ∈ pairings H) (hk : σ h = k) :
    Equiv.swap h k * σ ∈ pairings (H \ {h, k}) := by
  have hkH : k ∈ H := hk ▸ pairings_apply_mem hσ hh
  rw [mem_pairings] at hσ ⊢
  have h1 := hσ.1 h hh
  have h2 : σ k = h := by rw [← hk]; exact h1.2
  have hne : k ≠ h := hk ▸ h1.1
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hx
    obtain ⟨hxH, hxh, hxk⟩ := hx
    have k1 : σ x ≠ h := fun hc => hxk (σ.injective (hc.trans h2.symm))
    have k2 : σ x ≠ k := fun hc => hxh (σ.injective (hc.trans hk.symm))
    have h3 := hσ.1 x hxH
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne k1 k2]
    rw [h3.2]
    exact ⟨h3.1, Equiv.swap_apply_of_ne_of_ne hxh hxk⟩
  · by_cases hxh : x = h
    · subst hxh; simp [hk]
    by_cases hxk : x = k
    · subst hxk; simp [h2]
    have h3 := hσ.2 x (fun hc => hx (by simp [hc, hxh, hxk]))
    simp [h3, Equiv.swap_apply_of_ne_of_ne hxh hxk]

/-- Revealing the partner of one half-edge `h`. -/
private theorem card_pairings_reveal {H : Finset α} {h : α} (hh : h ∈ H)
    (P : Equiv.Perm α → Prop) [DecidablePred P] :
    ((pairings H).filter P).card = ∑ k ∈ H.erase h,
      ((pairings (H \ {h, k})).filter fun τ => P (Equiv.swap h k * τ)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => σ h) (t := H.erase h)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_erase] at hk
    refine Finset.card_bij' (fun σ _ => Equiv.swap h k * σ) (fun τ _ => Equiv.swap h k * τ)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter] at hσ ⊢
      refine ⟨swap_mul_mem_pairings_sdiff hh hσ.1.1 hσ.2, ?_⟩
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      exact hσ.1.2
    · intro τ hτ
      simp only [mem_filter] at hτ ⊢
      refine ⟨⟨swap_mul_mem_pairings hh hk.2 hk.1 hτ.1, hτ.2⟩, ?_⟩
      have h1 : τ h = h := (mem_pairings.1 hτ.1).2 h (by simp)
      simp [h1]
    · intro σ _
      simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro τ _
      simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq] at hσ
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff]
    exact ⟨pairings_apply_mem hσ.1 hh, ((mem_pairings.1 hσ.1).1 h hh).1⟩

/-- The number of perfect matchings of a set of `n` points. -/
private def pairCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * pairCount n

omit [Fintype α] in
private theorem card_sdiff_pair {H : Finset α} {h k : α} (hh : h ∈ H) (hk : k ∈ H)
    (hhk : k ≠ h) : (H \ {h, k}).card + 2 = H.card := by
  have h1 : ({h, k} : Finset α) ⊆ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 := Finset.card_sdiff_add_card_eq_card h1
  rwa [Finset.card_pair hhk.symm] at h2

private theorem card_pairings (H : Finset α) : (pairings H).card = pairCount H.card := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
    · simp only [card_empty] at hn
      subst hn
      have : pairings (∅ : Finset α) = {1} := by
        ext σ
        simp [mem_pairings, Equiv.ext_iff]
      simp [this, pairCount]
    · have h1 := card_pairings_reveal hh (fun _ => True)
      simp only [filter_true] at h1
      rw [h1]
      match n, hn, ih with
      | 0, hn, _ => simp [Finset.card_eq_zero.1 hn] at hh
      | 1, hn, _ =>
        have : H.erase h = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hh, hn]
        simp [this, pairCount]
      | n + 2, hn, ih =>
        rw [Finset.sum_congr rfl (g := fun _ => pairCount n)]
        · simp [Finset.card_erase_of_mem hh, hn, pairCount]
        · intro k hk
          rw [mem_erase] at hk
          have := card_sdiff_pair hh hk.2 hk.1
          exact ih n (by omega) _ (by omega)

private theorem card_pairings_eq_sum {H : Finset α} {h : α} (hh : h ∈ H) :
    ((pairings H).card : ℝ) = ∑ k ∈ H.erase h, ((pairings (H \ {h, k})).card : ℝ) := by
  classical
  have h1 := card_pairings_reveal hh (fun _ => True)
  simp only [filter_true] at h1
  exact_mod_cast h1

end Matchings

section Matchings

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

open scoped Classical in
/-- The probability that all partners of `R` lie in `Z` is at most `y ^ |R|`. -/
private theorem card_pairings_mapsTo_le {y : ℝ} (hy0 : 0 < y) (H R Z : Finset α)
    (hR : R ⊆ H)
    (hyp : ((Z \ R).card : ℝ) * y + ((Z ∩ R).card : ℝ) ≤ y ^ 2 * (H.card - 2 * R.card)) :
    (((pairings H).filter fun σ => ∀ h ∈ R, σ h ∈ Z).card : ℝ) ≤
      y ^ R.card * (pairings H).card := by
  induction hn : R.card using Nat.strong_induction_on generalizing H R Z with
  | _ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨h, hhR⟩
    · simp only [card_empty] at hn
      subst hn
      simp
    · have hh := hR hhR
      have hterm : ∀ k ∈ H.erase h,
          y ^ 2 * (((pairings (H \ {h, k})).filter fun τ =>
            ∀ x ∈ R, (Equiv.swap h k * τ) x ∈ Z).card : ℝ) ≤
          (if k ∈ Z then (if k ∈ R then y ^ n else y ^ n * y) else 0) *
            pairCount (H.card - 2) := by
        intro k hk
        rw [mem_erase] at hk
        have hcH := card_sdiff_pair hh hk.2 hk.1
        have hc : (pairings (H \ {h, k})).card = pairCount (H.card - 2) := by
          rw [card_pairings]; congr 1; omega
        by_cases hkZ : k ∈ Z
        · rw [ite_eq_left hkZ]
          have hsub : ((pairings (H \ {h, k})).filter fun τ =>
              ∀ x ∈ R, (Equiv.swap h k * τ) x ∈ Z) ⊆
              ((pairings (H \ {h, k})).filter fun τ =>
                ∀ x ∈ R \ {h, k}, τ x ∈ Z \ {h, k}) := by
            intro τ hτ
            simp only [mem_filter] at hτ ⊢
            refine ⟨hτ.1, fun x hx => ?_⟩
            have hxH : x ∈ H \ {h, k} := by
              simp only [Finset.mem_sdiff] at hx ⊢
              exact ⟨hR hx.1, hx.2⟩
            have h1 := pairings_apply_mem hτ.1 hxH
            simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at h1 hx ⊢
            refine ⟨?_, h1.2⟩
            have h2 := hτ.2 x hx.1
            rwa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1.2.1 h1.2.2] at h2
          have hR'lt : (R \ {h, k}).card < n := by
            rw [← hn]
            apply Finset.card_lt_card
            refine ⟨Finset.sdiff_subset, fun hc => ?_⟩
            have := hc hhR
            simp at this
          have hR'le : ((R \ {h, k}).card : ℝ) + 1 ≤ R.card := by
            rw [hn]; exact_mod_cast hR'lt
          have hZ1 : (((Z \ {h, k}) \ (R \ {h, k})).card : ℝ) ≤ (Z \ R).card := by
            have : (Z \ {h, k}) \ (R \ {h, k}) ⊆ Z \ R := by
              intro x hx
              simp only [Finset.mem_sdiff, not_and, not_not] at hx ⊢
              exact ⟨hx.1.1, fun hxR => hx.1.2 (hx.2 hxR)⟩
            exact_mod_cast Finset.card_le_card this
          have hZ2 : (((Z \ {h, k}) ∩ (R \ {h, k})).card : ℝ) ≤ (Z ∩ R).card := by
            exact_mod_cast Finset.card_le_card
              (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
          have hcH' : ((H \ {h, k}).card : ℝ) + 2 = H.card := by exact_mod_cast hcH
          have h3 := ih _ hR'lt (H \ {h, k}) (R \ {h, k}) (Z \ {h, k})
            (Finset.sdiff_subset_sdiff hR subset_rfl) (by
              calc _ ≤ ((Z \ R).card : ℝ) * y + ((Z ∩ R).card : ℝ) := by gcongr
                _ ≤ _ := hyp
                _ ≤ _ := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  linarith) rfl
          have h4 : (((pairings (H \ {h, k})).filter fun τ =>
              ∀ x ∈ R, (Equiv.swap h k * τ) x ∈ Z).card : ℝ) ≤
              y ^ (R \ {h, k}).card * pairCount (H.card - 2) := by
            rw [← hc]
            exact le_trans (by exact_mod_cast Finset.card_le_card hsub) h3
          have h5 : y ^ 2 * y ^ (R \ {h, k}).card = if k ∈ R then y ^ n else y ^ n * y := by
            split_ifs with hkR
            · have := card_sdiff_pair hhR hkR hk.1
              rw [← pow_add]; congr 1; omega
            · have : R \ {h, k} = R.erase h := by
                ext x
                simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or, mem_erase]
                constructor
                · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
                · rintro ⟨a, b⟩; exact ⟨b, a, fun hc => hkR (hc ▸ b)⟩
              rw [this, Finset.card_erase_of_mem hhR, ← pow_add, ← pow_succ]
              congr 1
              have := Finset.card_pos.2 ⟨h, hhR⟩
              omega
          calc _ ≤ y ^ 2 * (y ^ (R \ {h, k}).card * pairCount (H.card - 2)) := by gcongr
            _ = _ := by rw [← mul_assoc, h5]
        · rw [ite_eq_right hkZ]
          have : ((pairings (H \ {h, k})).filter fun τ =>
              ∀ x ∈ R, (Equiv.swap h k * τ) x ∈ Z) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro τ hτ hc
            have h1 : τ h = h := (mem_pairings.1 hτ).2 h (by simp)
            have := hc h hhR
            simp [h1, hkZ] at this
          rw [this]
          simp
      have hsum : y ^ 2 * (((pairings H).filter fun σ => ∀ h ∈ R, σ h ∈ Z).card : ℝ) ≤
          y ^ n * (((Z \ R).card : ℝ) * y + ((Z ∩ R).card : ℝ)) * pairCount (H.card - 2) := by
        rw [card_pairings_reveal hh, Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        gcongr
        calc _ ≤ ∑ k ∈ Z, (if k ∈ R then y ^ n else y ^ n * y) := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro x hx
                exact (mem_filter.1 hx).2
              · intros
                split_ifs <;> positivity
          _ = _ := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
                Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
              ring
      have hHc : 1 ≤ H.card := Finset.card_pos.2 ⟨h, hh⟩
      have htot : ((pairings H).card : ℝ) = (H.card - 1) * pairCount (H.card - 2) := by
        rw [card_pairings_eq_sum hh, Finset.sum_congr rfl (g := fun _ =>
          (pairCount (H.card - 2) : ℝ))]
        · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hh, Nat.cast_sub hHc,
            Nat.cast_one]
        · intro k hk
          rw [mem_erase] at hk
          have hcH := card_sdiff_pair hh hk.2 hk.1
          rw [card_pairings]; congr 2; omega
      have hy2 : 0 < y ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hy2
      refine hsum.trans ?_
      rw [htot]
      have hRc : (1 : ℝ) ≤ R.card := by exact_mod_cast Finset.card_pos.2 ⟨h, hhR⟩
      calc _ ≤ y ^ n * (y ^ 2 * (H.card - 1)) * pairCount (H.card - 2) := by
            gcongr
            refine hyp.trans ?_
            apply mul_le_mul_of_nonneg_left _ hy2.le
            linarith
        _ = _ := by ring

end Matchings

section Matchings

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

open scoped Classical in
/-- The probability that all partners of `R` are over a point outside `D` that lies in `V` or
under a partner of `A` is at most `y ^ |R|`. -/
private theorem card_pairings_repeat_le (π : α → β) (d : ℕ)
    (hπ : ∀ b, (univ.filter fun a => π a = b).card ≤ d) (D : Finset β) {y : ℝ} (hy0 : 0 < y)
    (R : Finset α) (hRD : ∀ h ∈ R, π h ∈ D) (H A : Finset α) (V : Finset β)
    (hR : R ⊆ H) (hA : A ⊆ H) (hAD : ∀ h ∈ A, π h ∈ D) (hRA : Disjoint R A)
    (hyp : (d : ℝ) * (V.card + A.card) ≤ y * (H.card - 2 * A.card - 2 * R.card)) :
    (((pairings H).filter fun σ => ∀ h ∈ R, π (σ h) ∉ D ∧
      (π (σ h) ∈ V ∨ ∃ a ∈ A, π (σ a) = π (σ h))).card : ℝ) ≤
      y ^ R.card * (pairings H).card := by
  induction hn : A.card using Nat.strong_induction_on generalizing H A V with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨h, hhA⟩
    · set Z : Finset α := univ.filter fun x => π x ∈ V ∧ π x ∉ D with hZ
      have hZR : Z ∩ R = ∅ := by
        ext x
        simp only [hZ, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
          not_and]
        exact fun h1 h2 => h1.2 (hRD x h2)
      have hZc : (Z.card : ℝ) ≤ d * V.card := by
        have h1 : Z ⊆ V.biUnion fun b => univ.filter fun a => π a = b := by
          intro x hx
          simp only [hZ, mem_filter, mem_univ, true_and] at hx
          simp [hx.1]
        have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
        have h3 : ∑ b ∈ V, (univ.filter fun a => π a = b).card ≤ ∑ _b ∈ V, d :=
          Finset.sum_le_sum fun b _ => hπ b
        have h4 := h2.trans h3
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at h4
        exact_mod_cast h4
      have h1 := card_pairings_mapsTo_le hy0 H R Z hR (by
        rw [hZR]
        simp only [card_empty, Nat.cast_zero, add_zero, mul_zero, sub_zero] at hyp ⊢
        calc ((Z \ R).card : ℝ) * y ≤ Z.card * y := by gcongr; exact Finset.sdiff_subset
          _ ≤ d * V.card * y := by gcongr
          _ ≤ y * (H.card - 2 * R.card) * y := by gcongr
          _ = _ := by ring)
      refine le_trans ?_ h1
      norm_cast
      apply Finset.card_le_card
      intro σ hσ
      simp only [mem_filter, notMem_empty, false_and, exists_false, or_false, hZ, mem_univ,
        true_and] at hσ ⊢
      exact ⟨hσ.1, fun x hx => ⟨(hσ.2 x hx).2, (hσ.2 x hx).1⟩⟩
    · have hh := hA hhA
      rw [card_pairings_reveal hh, card_pairings_eq_sum hh, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mem_erase] at hk
      have hcH := card_sdiff_pair hh hk.2 hk.1
      by_cases hkR : k ∈ R
      · have : ((pairings (H \ {h, k})).filter fun τ => ∀ x ∈ R,
            π ((Equiv.swap h k * τ) x) ∉ D ∧ (π ((Equiv.swap h k * τ) x) ∈ V ∨
              ∃ a ∈ A, π ((Equiv.swap h k * τ) a) = π ((Equiv.swap h k * τ) x))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro τ hτ hc
          have h1 : τ k = k := (mem_pairings.1 hτ).2 k (by simp)
          have := (hc k hkR).1
          simp only [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right] at this
          exact this (hAD h hhA)
        rw [this]
        simp only [card_empty, Nat.cast_zero]
        positivity
      have hA'lt : (A \ {h, k}).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset, fun hc => ?_⟩
        have := hc hhA
        simp at this
      have hA'le : ((A \ {h, k}).card : ℝ) + 1 ≤ A.card := by
        rw [hn]; exact_mod_cast hA'lt
      have hV' : ((insert (π k) V).card : ℝ) ≤ V.card + 1 := by
        exact_mod_cast Finset.card_insert_le _ _
      have hcH' : ((H \ {h, k}).card : ℝ) + 2 = H.card := by exact_mod_cast hcH
      have hhR : h ∉ R := fun hc => Finset.disjoint_left.1 hRA hc hhA
      have h3 := ih _ hA'lt (H \ {h, k}) (A \ {h, k}) (insert (π k) V)
        (fun x hx => by
          simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or]
          exact ⟨hR hx, fun hc => hhR (hc ▸ hx), fun hc => hkR (hc ▸ hx)⟩)
        (Finset.sdiff_subset_sdiff hA subset_rfl)
        (fun x hx => hAD x (Finset.sdiff_subset hx))
        (hRA.mono_right Finset.sdiff_subset) (by
          calc _ ≤ (d : ℝ) * (V.card + A.card) := by gcongr ?_ * ?_; linarith
            _ ≤ _ := hyp
            _ ≤ _ := by gcongr ?_ * ?_; linarith) rfl
      refine le_trans ?_ h3
      norm_cast
      apply Finset.card_le_card
      intro τ hτ
      simp only [mem_filter] at hτ ⊢
      refine ⟨hτ.1, fun x hx => ?_⟩
      have h1 : τ h = h := (mem_pairings.1 hτ.1).2 h (by simp)
      have h2 : τ k = k := (mem_pairings.1 hτ.1).2 k (by simp)
      have hne : ∀ z, z ≠ h → z ≠ k → (Equiv.swap h k * τ) z = τ z := fun z hz1 hz2 => by
        rw [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun hc => hz1 (τ.injective (hc.trans h1.symm)))
          (fun hc => hz2 (τ.injective (hc.trans h2.symm)))
      have hxe := hne x (fun hc => hhR (hc ▸ hx)) (fun hc => hkR (hc ▸ hx))
      have h4 := hτ.2 x hx
      rw [hxe] at h4
      refine ⟨h4.1, ?_⟩
      rcases h4.2 with h5 | ⟨a, ha, h5⟩
      · exact Or.inl (mem_insert_of_mem h5)
      · by_cases hah : a = h
        · subst hah
          simp only [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left] at h5
          exact Or.inl (h5 ▸ mem_insert_self _ _)
        by_cases hak : a = k
        · subst hak
          simp only [Equiv.Perm.mul_apply, h2, Equiv.swap_apply_right] at h5
          exact absurd (h5 ▸ hAD h hhA) h4.1
        · rw [hne a hah hak] at h5
          exact Or.inr ⟨a, by simp [ha, hah, hak], h5⟩

end Matchings

section Graph

variable {N d : ℕ}

/-- The number of half-edges over `U` whose partner lies over `V`. -/
private def ed (σ : Matching N d) (U V : Finset (Fin N)) : ℕ :=
  (univ.filter fun h : Fin N × Fin d => h.1 ∈ U ∧ (σ.1 h).1 ∈ V).card

private theorem ed_comm (σ : Matching N d) (U V : Finset (Fin N)) : ed σ U V = ed σ V U := by
  unfold ed
  refine Finset.card_bij' (fun h _ => σ.1 h) (fun h _ => σ.1 h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    rw [(σ.2 h).2]
    exact ⟨hh.2, hh.1⟩
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    rw [(σ.2 h).2]
    exact ⟨hh.2, hh.1⟩
  · intro h _
    exact (σ.2 h).2
  · intro h _
    exact (σ.2 h).2

private theorem ed_mono (σ : Matching N d) {U U' V V' : Finset (Fin N)} (hU : U ⊆ U')
    (hV : V ⊆ V') : ed σ U V ≤ ed σ U' V' :=
  Finset.card_le_card fun h hh => by
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    exact ⟨hU hh.1, hV hh.2⟩

private theorem ed_sum_right (σ : Matching N d) (U V : Finset (Fin N)) :
    ed σ U V = ∑ j ∈ V, ed σ U {j} := by
  unfold ed
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h : Fin N × Fin d => (σ.1 h).1) (t := V)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩
      exact ⟨a, c⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a, b ▸ hj⟩, b⟩
  · intro h hh
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh
    exact hh.2

private theorem ed_sum_left (σ : Matching N d) (U V : Finset (Fin N)) :
    ed σ U V = ∑ i ∈ U, ed σ {i} V := by
  rw [ed_comm, ed_sum_right]
  exact Finset.sum_congr rfl fun i _ => ed_comm _ _ _

private theorem ed_univ (σ : Matching N d) (U : Finset (Fin N)) : ed σ U univ = U.card * d := by
  have : (univ.filter fun h : Fin N × Fin d => h.1 ∈ U ∧ (σ.1 h).1 ∈ (univ : Finset (Fin N))) =
      U ×ˢ univ := by
    ext h; simp
  rw [ed, this, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private theorem ed_add_compl (σ : Matching N d) (U V : Finset (Fin N)) :
    ed σ U V + ed σ U Vᶜ = U.card * d := by
  rw [← ed_univ σ U, ed_sum_right σ U V, ed_sum_right σ U Vᶜ, ed_sum_right σ U univ,
    Finset.sum_add_sum_compl]

private theorem ed_single (σ : Matching N d) (i j : Fin N) :
    ed σ {i} {j} = (univ.filter fun x : Fin d => (σ.1 (i, x)).1 = j).card := by
  unfold ed
  symm
  refine Finset.card_bij (fun x _ => (i, x)) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x _ y _ h
    exact (Prod.ext_iff.1 h).2
  · rintro ⟨i', x⟩ hx
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hx
    obtain ⟨rfl, hx⟩ := hx
    exact ⟨x, by simpa using hx, rfl⟩

private theorem card_matching_filter (P : Equiv.Perm (Fin N × Fin d) → Prop) [DecidablePred P]
    [DecidablePred fun σ : Matching N d => P σ.1] :
    (univ.filter fun σ : Matching N d => P σ.1).card =
      ((pairings (univ : Finset (Fin N × Fin d))).filter P).card := by
  refine Finset.card_bij (fun σ _ => σ.1) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    simp only [mem_filter, mem_pairings, mem_univ, not_true, forall_true_left, false_imp_iff,
      implies_true, and_true]
    exact ⟨σ.2, hσ⟩
  · intro σ _ τ _ h
    exact Subtype.ext h
  · intro τ hτ
    simp only [mem_filter, mem_pairings, mem_univ, forall_true_left] at hτ
    exact ⟨⟨τ, hτ.1.1⟩, by simpa using hτ.2, rfl⟩

private theorem card_matching :
    Fintype.card (Matching N d) = (pairings (univ : Finset (Fin N × Fin d))).card := by
  classical
  have h := card_matching_filter (N := N) (d := d) fun _ => True
  simpa using h

private theorem card_matching_pos (h : Even (N * d)) : 0 < Fintype.card (Matching N d) := by
  rw [card_matching, card_pairings, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  obtain ⟨k, hk⟩ := h
  rw [hk]
  clear hk
  induction k with
  | zero => simp [pairCount]
  | succ k ih =>
    have : k + 1 + (k + 1) = (k + k) + 2 := by ring
    rw [this, pairCount]
    positivity

/-- Every small set of hosts has few internal half-edges. -/
private def Sparse (σ : Matching N d) (ε η : ℝ) : Prop :=
  ∀ D : Finset (Fin N), (D.card : ℝ) ≤ η * N → (ed σ D D : ℝ) ≤ ε * d * D.card

/-- Few hosts send many half-edges into a small set. -/
private theorem Sparse.card_le {σ : Matching N d} {ε η θ : ℝ} (hσ : Sparse σ ε η) (hd : 0 < d)
    (hε : 0 < ε) (hθ : 4 * ε ≤ θ) (U J : Finset (Fin N)) (hU : 2 * (U.card : ℝ) ≤ η * N)
    (hJ : ∀ j ∈ J, θ * d < ed σ {j} U) : (J.card : ℝ) ≤ 2 * ε / θ * U.card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ0 : 0 < θ := by linarith
  have key : ∀ J' ⊆ J, (J'.card : ℝ) ≤ U.card →
      θ * J'.card ≤ ε * (U.card + J'.card) := by
    intro J' hJ' hc
    have h1 : ((U ∪ J').card : ℝ) ≤ U.card + J'.card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 := hσ (U ∪ J') (by linarith)
    have h3 : (ed σ J' U : ℝ) ≤ ed σ (U ∪ J') (U ∪ J') := by
      exact_mod_cast ed_mono σ subset_union_right subset_union_left
    have h4 : θ * d * J'.card ≤ ed σ J' U := by
      rw [ed_sum_left]
      push_cast
      calc _ = ∑ _j ∈ J', θ * d := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun j hj => (hJ j (hJ' hj)).le
    have h5 : d * (θ * J'.card) ≤ d * (ε * (U.card + J'.card)) := by
      calc _ = θ * d * J'.card := by ring
        _ ≤ ε * d * (U ∪ J').card := h4.trans (h3.trans h2)
        _ ≤ ε * d * (U.card + J'.card) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hd'
  have hle : J.card ≤ U.card := by
    by_contra hc
    push Not at hc
    obtain ⟨J', hJ', hJc⟩ := Finset.exists_subset_card_eq hc.le
    have h1 := key J' hJ' (by rw [hJc])
    rw [hJc] at h1
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hc)
      have h2 := hJ j hj
      rw [Finset.card_eq_zero.1 h0] at h2
      have : ed σ {j} ∅ = 0 := by simp [ed]
      rw [this] at h2
      have : 0 < θ * d := by positivity
      simp only [Nat.cast_zero] at h2
      linarith
    · have h0' : (0 : ℝ) < U.card := by exact_mod_cast h0
      nlinarith
  have h1 := key J subset_rfl (by exact_mod_cast hle)
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ0]
  have : (0 : ℝ) ≤ J.card := by positivity
  nlinarith

end Graph

section WithHighProbability

variable {d : ℕ → ℕ}

/-- A population index `n` paired with one matching on `n + 1` hosts of degree `d n`. -/
private abbrev Graphs (d : ℕ → ℕ) : Type := Σ n : ℕ, Matching (n + 1) (d n)

open scoped Classical in
/-- The fraction of matchings on `n + 1` hosts (index `n`) outside `S`. -/
private noncomputable def badFrac (d : ℕ → ℕ) (S : Set (Graphs d)) (n : ℕ) : ℝ :=
  ((univ.filter fun σ : Matching (n + 1) (d n) => (⟨n, σ⟩ : Graphs d) ∉ S).card : ℝ) /
    Fintype.card (Matching (n + 1) (d n))

private theorem badFrac_nonneg (S : Set (Graphs d)) (n : ℕ) : 0 ≤ badFrac d S n := by
  unfold badFrac; positivity

/-- The filter of the sets of matchings whose probability tends to one. -/
private def whp (d : ℕ → ℕ) : Filter (Graphs d) where
  sets := {S | Tendsto (badFrac d S) atTop (𝓝 0)}
  univ_sets := by
    have : badFrac d Set.univ = fun _ => 0 := by funext n; simp [badFrac]
    simp only [Set.mem_ofPred_eq, this]
    exact tendsto_const_nhds
  sets_of_superset := by
    classical
    intro S T hS hST
    refine squeeze_zero (badFrac_nonneg T) (fun n => ?_) hS
    unfold badFrac
    gcongr
  inter_sets := by
    classical
    intro S T hS hT
    have h := Tendsto.add (Set.mem_ofPred_eq ▸ hS) (Set.mem_ofPred_eq ▸ hT)
    rw [add_zero] at h
    refine squeeze_zero (badFrac_nonneg _) (fun n => ?_) h
    unfold badFrac
    rw [← add_div]
    gcongr
    norm_cast
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, Set.mem_inter_iff, not_and_or, mem_union] at hσ ⊢
    exact hσ

private theorem whp_of_card_le {P : Graphs d → Prop} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ B : Finset (Matching (n + 1) (d n)), (∀ σ, ¬ P ⟨n, σ⟩ → σ ∈ B) ∧
      (B.card : ℝ) ≤ f n * Fintype.card (Matching (n + 1) (d n))) : ∀ᶠ p in whp d, P p := by
  classical
  change Tendsto (badFrac d {p | P p}) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall (badFrac_nonneg _)) ?_ (hf.abs.trans (by simp))
  filter_upwards [h] with n hn
  unfold badFrac
  simp only [Set.mem_ofPred_eq]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (Matching (n + 1) (d n)))).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact abs_nonneg _
  · rw [div_le_iff₀ h0]
    obtain ⟨B, hB, hn⟩ := hn
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun σ hσ =>
      hB σ (mem_filter.1 hσ).2)) (hn.trans ?_)
    gcongr
    exact le_abs_self _

private theorem whp_of_eventually {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) :
    ∀ᶠ p in whp d, Q p.1 := by
  classical
  refine whp_of_card_le (f := fun _ => 0) tendsto_const_nhds ?_
  filter_upwards [h] with n hn
  exact ⟨∅, fun σ hσ => absurd hn hσ, by simp⟩

/-- Averages of quantities that converge with high probability. -/
private theorem tendsto_average {f : (n : ℕ) → Matching (n + 1) (d n) → ℝ} {L : ℝ}
    (hf : ∀ n σ, 0 ≤ f n σ ∧ f n σ ≤ 1) (hL : 0 ≤ L ∧ L ≤ 1)
    (hpos : ∀ n, 0 < Fintype.card (Matching (n + 1) (d n)))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in whp d, |f p.1 p.2 - L| ≤ δ) :
    Tendsto (fun n => (∑ σ, f n σ) / (Fintype.card (Matching (n + 1) (d n)) : ℝ)) atTop
      (𝓝 L) := by
  classical
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : Tendsto (badFrac d {p | |f p.1 p.2 - L| ≤ δ / 2}) atTop (𝓝 0) := h (δ / 2) (by linarith)
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.1 h1) (δ / 2) (by linarith)
  refine ⟨n0, fun n hn => ?_⟩
  have h2 := hn0 n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (badFrac_nonneg _ _)] at h2
  have hc : (0 : ℝ) < Fintype.card (Matching (n + 1) (d n)) := by exact_mod_cast hpos n
  set C : ℝ := (Fintype.card (Matching (n + 1) (d n)) : ℝ) with hC
  unfold badFrac at h2
  rw [div_lt_iff₀ hc] at h2
  have h3 : (∑ σ, f n σ) / C - L = (∑ σ, (f n σ - L)) / C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hC]
    field_simp
  rw [Real.dist_eq, h3, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  have h4 : ∀ σ : Matching (n + 1) (d n), |f n σ - L| ≤ δ / 2 +
      if (⟨n, σ⟩ : Graphs d) ∉ {p : Graphs d | |f p.1 p.2 - L| ≤ δ / 2} then 1 else 0 := by
    intro σ
    split_ifs with hs
    · simp only [Set.mem_ofPred_eq] at hs
      linarith
    · have := hf n σ
      rw [abs_le]
      constructor <;> linarith
  calc _ ≤ ∑ σ, |f n σ - L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun σ _ => h4 σ
    _ = C * (δ / 2) + (univ.filter fun σ : Matching (n + 1) (d n) =>
        (⟨n, σ⟩ : Graphs d) ∉ {p : Graphs d | |f p.1 p.2 - L| ≤ δ / 2}).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hC,
        Finset.sum_boole]
    _ < _ := by linarith

/-- A union bound over a nonempty set of hosts and a set of half-edges over it. -/
private theorem whp_union (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ)))
    atTop (𝓝 0))
    (Bad : (n : ℕ) → Finset (Fin (n + 1)) → Finset (Fin (n + 1) × Fin (d n)) →
      Matching (n + 1) (d n) → Prop) [∀ n D R, DecidablePred (Bad n D R)]
    (h : ∀ᶠ n in atTop, ∀ D R, D.Nonempty → R ⊆ D ×ˢ univ →
      ((univ.filter (Bad n D R)).card : ℝ) ≤
        Real.exp (-(2 * d n * D.card)) * Fintype.card (Matching (n + 1) (d n))) :
    ∀ᶠ p in whp d, ∀ D R, D.Nonempty → R ⊆ D ×ˢ univ → ¬ Bad p.1 D R p.2 := by
  classical
  have hf : Tendsto (fun n => Real.exp (((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) - 1) atTop
      (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp hlim).sub_const 1
    simpa using this
  refine whp_of_card_le hf ?_
  filter_upwards [h] with n hn
  set C : ℝ := (Fintype.card (Matching (n + 1) (d n)) : ℝ) with hC
  refine ⟨(univ.erase (∅ : Finset (Fin (n + 1)))).biUnion fun D =>
    (D ×ˢ (univ : Finset (Fin (d n)))).powerset.biUnion fun R => univ.filter (Bad n D R),
    fun σ hσ => ?_, ?_⟩
  · simp only [not_forall, not_not] at hσ
    obtain ⟨D, R, hD, hR, hb⟩ := hσ
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_powerset, mem_filter, true_and]
    exact ⟨D, hD.ne_empty, R, hR, hb⟩
  have h1 : (((univ.erase (∅ : Finset (Fin (n + 1)))).biUnion fun D =>
      (D ×ˢ (univ : Finset (Fin (d n)))).powerset.biUnion fun R =>
        univ.filter (Bad n D R)).card : ℝ) ≤ ∑ D ∈ univ.erase (∅ : Finset (Fin (n + 1))),
        ∑ R ∈ (D ×ˢ (univ : Finset (Fin (d n)))).powerset,
          ((univ.filter (Bad n D R)).card : ℝ) := by
    refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
    push_cast
    exact Finset.sum_le_sum fun D _ => by exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  have h2 : ∀ D ∈ univ.erase (∅ : Finset (Fin (n + 1))),
      ∑ R ∈ (D ×ˢ (univ : Finset (Fin (d n)))).powerset, ((univ.filter (Bad n D R)).card : ℝ) ≤
        Real.exp (-(d n : ℝ)) ^ D.card * C := by
    intro D hD
    have hne : D.Nonempty := Finset.nonempty_iff_ne_empty.2 (ne_of_mem_erase hD)
    refine (Finset.sum_le_sum fun R hR => hn D R hne (mem_powerset.1 hR)).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    gcongr
    push_cast
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ (D.card * d n) * Real.exp (-(2 * d n * D.card)) ≤
          Real.exp 1 ^ (D.card * d n) * Real.exp (-(2 * d n * D.card)) := by gcongr
      _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  gcongr
  have h3 : ∑ D : Finset (Fin (n + 1)), Real.exp (-(d n : ℝ)) ^ D.card =
      (Real.exp (-(d n : ℝ)) + 1) ^ (n + 1) := by
    have := Finset.sum_pow_mul_eq_add_pow (Real.exp (-(d n : ℝ))) 1
      (univ : Finset (Fin (n + 1)))
    simpa using this
  have h4 : ∑ D ∈ univ.erase (∅ : Finset (Fin (n + 1))), Real.exp (-(d n : ℝ)) ^ D.card =
      (Real.exp (-(d n : ℝ)) + 1) ^ (n + 1) - 1 := by
    rw [← h3, ← Finset.add_sum_erase univ _ (mem_univ (∅ : Finset (Fin (n + 1))))]
    simp
  rw [h4]
  gcongr
  rw [Real.exp_nat_mul]
  gcongr
  exact Real.add_one_le_exp _

end WithHighProbability

section GraphFacts

variable {d : ℕ → ℕ}

/-- Small sets of hosts are sparse with high probability. -/
private theorem whp_sparse (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ)))
    atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in whp d, Sparse p.2 ε η := by
  classical
  set y : ℝ := Real.exp (-(2 / ε)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by rw [hy, Real.exp_le_one_iff, neg_nonpos]; positivity
  refine ⟨y ^ 2 / 3, by positivity, ?_⟩
  have h := whp_union hlim (fun n D R σ => (D.card : ℝ) ≤ y ^ 2 / 3 * (n + 1 : ℕ) ∧
    ε * d n * D.card ≤ R.card ∧ ∀ h ∈ R, σ.1 h ∈ D ×ˢ (univ : Finset (Fin (d n)))) (by
      refine Eventually.of_forall fun n D R hD hR => ?_
      by_cases hc : (D.card : ℝ) ≤ y ^ 2 / 3 * (n + 1 : ℕ) ∧ ε * d n * D.card ≤ R.card
      swap
      · refine le_trans (le_of_eq (b := 0) ?_) (by positivity)
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun σ _ hσ => hc ⟨hσ.1, hσ.2.1⟩
      set Z : Finset (Fin (n + 1) × Fin (d n)) := D ×ˢ univ with hZ
      have hZc : (Z.card : ℝ) = D.card * d n := by
        rw [hZ, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
      have hRc : (R.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hR
      have h1 := card_pairings_mapsTo_le hy0 univ R Z (subset_univ _) (by
        have e1 : ((Z \ R).card : ℝ) + (Z ∩ R).card = Z.card := by
          exact_mod_cast Finset.card_sdiff_add_card_inter Z R
        have e2 : ((Z \ R).card : ℝ) * y ≤ (Z \ R).card * 1 := by gcongr
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have e3 : (Z.card : ℝ) ≤ y ^ 2 * (((n + 1) * d n : ℕ) - 2 * Z.card) := by
          rw [hZc]
          have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
          have hN : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
          have hd0 : (0 : ℝ) ≤ d n := by positivity
          have e4 : (D.card : ℝ) ≤ y ^ 2 * ((n + 1 : ℕ) - 2 * D.card) := by
            have := hc.1
            have hD0 : (0 : ℝ) ≤ D.card := by positivity
            nlinarith [mul_nonneg (sq_nonneg y) hN]
          calc (D.card : ℝ) * d n ≤ y ^ 2 * ((n + 1 : ℕ) - 2 * D.card) * d n := by gcongr
            _ = _ := by push_cast; ring
        have e5 : y ^ 2 * (((n + 1) * d n : ℕ) - 2 * (Z.card : ℝ)) ≤
            y ^ 2 * (((n + 1) * d n : ℕ) - 2 * (R.card : ℝ)) := by gcongr
        linarith)
      have h2 := card_matching_filter (N := n + 1) (d := d n) fun σ => ∀ h ∈ R, σ h ∈ Z
      calc ((univ.filter fun σ : Matching (n + 1) (d n) =>
            (D.card : ℝ) ≤ y ^ 2 / 3 * (n + 1 : ℕ) ∧ ε * d n * D.card ≤ R.card ∧
            ∀ h ∈ R, σ.1 h ∈ Z).card : ℝ) ≤
            (univ.filter fun σ : Matching (n + 1) (d n) => ∀ h ∈ R, σ.1 h ∈ Z).card := by
            gcongr with σ
            exact fun h => h.2.2
        _ ≤ y ^ R.card * (Fintype.card (Matching (n + 1) (d n)) : ℝ) := by
            rw [card_matching]; exact le_trans (le_of_eq (congrArg Nat.cast h2)) h1
        _ ≤ _ := by
            gcongr
            rw [hy, ← Real.exp_nat_mul, Real.exp_le_exp]
            have := hc.2
            calc (R.card : ℝ) * -(2 / ε) = -(R.card * (2 / ε)) := by ring
              _ ≤ -(ε * d n * D.card * (2 / ε)) := by gcongr
              _ = _ := by field_simp)
  filter_upwards [h] with p hp D hD
  by_contra hc
  push Not at hc
  have hne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [ed] at hc
  refine hp D (univ.filter fun h => h.1 ∈ D ∧ (p.2.1 h).1 ∈ D) hne ?_ ⟨by exact_mod_cast hD,
    hc.le, ?_⟩
  · intro h hh
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hh ⊢
    exact hh.1
  · intro h hh
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hh ⊢
    exact hh.2

/-- The half-edges over `D` that share their outside target with a half-edge of a transversal. -/
private theorem whp_repeat (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ)))
    atTop (𝓝 0)) (hdN : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0))
    (K : ℕ) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in whp d, ∀ D : Finset (Fin (p.1 + 1)), D.Nonempty → D.card ≤ K →
      ∀ R ⊆ D ×ˢ (univ : Finset (Fin (d p.1))),
      (∀ h ∈ R, (p.2.1 h).1 ∉ D ∧ ∃ a ∈ (D ×ˢ univ) \ R, (p.2.1 a).1 = (p.2.1 h).1) →
      (R.card : ℝ) < ε * d p.1 := by
  classical
  set y : ℝ := Real.exp (-(2 * K / ε)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by rw [hy, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN : ∀ᶠ n in atTop, (d n : ℝ) * K ≤ y * ((n + 1 : ℕ) - 2 * K) := by
    have h1 : ∀ᶠ n in atTop, (d n : ℝ) / (n + 1 : ℕ) < y / (2 * K) :=
      hdN.eventually_lt_const (by positivity)
    have h2 : ∀ᶠ n : ℕ in atTop, (4 * K : ℝ) ≤ n :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, h2] with n hn1 hn2
    have hNp : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hNp] at hn1
    have h3 : (d n : ℝ) * K ≤ y / (2 * K) * (n + 1 : ℕ) * K := by gcongr
    have h4 : y / (2 * K) * (n + 1 : ℕ) * K = y * ((n + 1 : ℕ) / 2) := by field_simp
    rw [h4] at h3
    refine h3.trans ?_
    gcongr
    push_cast
    linarith
  have h := whp_union hlim (fun n D R σ => D.card ≤ K ∧ ε * d n ≤ R.card ∧
    ∀ h ∈ R, (σ.1 h).1 ∉ D ∧ ∃ a ∈ (D ×ˢ (univ : Finset (Fin (d n)))) \ R,
      (σ.1 a).1 = (σ.1 h).1) (by
      filter_upwards [hN] with n hn D R hD hR
      by_cases hc : D.card ≤ K ∧ ε * d n ≤ R.card
      swap
      · refine le_trans (le_of_eq (b := 0) ?_) (by positivity)
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun σ _ hσ => hc ⟨hσ.1, hσ.2.1⟩
      set A : Finset (Fin (n + 1) × Fin (d n)) := (D ×ˢ univ) \ R with hA
      have hDK : (D.card : ℝ) ≤ K := by exact_mod_cast hc.1
      have hAc : (A.card : ℝ) + R.card = D.card * d n := by
        have h1 := Finset.card_sdiff_add_card_eq_card hR
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      have h1 := card_pairings_repeat_le (Prod.fst : Fin (n + 1) × Fin (d n) → Fin (n + 1)) (d n)
        (fun b => by
          have : (univ.filter fun a : Fin (n + 1) × Fin (d n) => a.1 = b) = {b} ×ˢ univ := by
            ext ⟨a, b'⟩; simp [eq_comm]
          rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_singleton,
            one_mul]) D hy0 R (fun h hh => (mem_product.1 (hR hh)).1) univ A ∅
        (subset_univ _) (subset_univ _)
        (fun h hh => (mem_product.1 (Finset.sdiff_subset hh)).1) Finset.disjoint_sdiff (by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          have hd0 : (0 : ℝ) ≤ d n := by positivity
          have hR0 : (0 : ℝ) ≤ R.card := by positivity
          simp only [card_empty, Nat.cast_zero, zero_add]
          calc (d n : ℝ) * A.card ≤ d n * (K * d n) := by
                gcongr
                calc (A.card : ℝ) ≤ D.card * d n := by linarith
                  _ ≤ _ := by gcongr
            _ = d n * K * d n := by ring
            _ ≤ y * ((n + 1 : ℕ) - 2 * K) * d n := by gcongr
            _ ≤ y * ((n + 1 : ℕ) - 2 * D.card) * d n := by gcongr
            _ = y * ((n + 1 : ℕ) * d n - 2 * (D.card * d n)) := by ring
            _ = _ := by rw [← hAc]; push_cast; ring)
      have h2 := card_matching_filter (N := n + 1) (d := d n) fun σ => ∀ h ∈ R, (σ h).1 ∉ D ∧
        ((σ h).1 ∈ (∅ : Finset (Fin (n + 1))) ∨ ∃ a ∈ A, (σ a).1 = (σ h).1)
      calc ((univ.filter fun σ : Matching (n + 1) (d n) => D.card ≤ K ∧ ε * d n ≤ R.card ∧
            ∀ h ∈ R, (σ.1 h).1 ∉ D ∧ ∃ a ∈ A, (σ.1 a).1 = (σ.1 h).1).card : ℝ) ≤
            (univ.filter fun σ : Matching (n + 1) (d n) => ∀ h ∈ R, (σ.1 h).1 ∉ D ∧
              ((σ.1 h).1 ∈ (∅ : Finset (Fin (n + 1))) ∨
                ∃ a ∈ A, (σ.1 a).1 = (σ.1 h).1)).card := by
            gcongr with σ
            exact fun h x hx => ⟨(h.2.2 x hx).1, Or.inr (h.2.2 x hx).2⟩
        _ ≤ y ^ R.card * (Fintype.card (Matching (n + 1) (d n)) : ℝ) := by
            rw [card_matching]; exact le_trans (le_of_eq (congrArg Nat.cast h2)) h1
        _ ≤ _ := by
            gcongr
            rw [hy, ← Real.exp_nat_mul, Real.exp_le_exp]
            have := hc.2
            calc (R.card : ℝ) * -(2 * K / ε) = -(R.card * (2 * K / ε)) := by ring
              _ ≤ -(ε * d n * (2 * K / ε)) := by gcongr
              _ = -(2 * d n * K) := by field_simp
              _ ≤ _ := by gcongr)
  filter_upwards [h] with p hp D hD hDK R hR hRR
  by_contra hc
  push Not at hc
  exact hp D R hD hR ⟨hDK, hc, hRR⟩

end GraphFacts

section Mixing

variable {d : ℕ → ℕ}

/-- Avoiding a set of hosts of positive density is unlikely. -/
private theorem card_avoid_le {N d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (F : Finset (Fin N)) (hF : γ * N ≤ F.card) (R : Finset (Fin N × Fin d))
    (hR : (R.card : ℝ) ≤ γ / 24 * (N * d)) :
    ((univ.filter fun σ : Matching N d => ∀ h ∈ R, σ.1 h ∈
      Fᶜ ×ˢ (univ : Finset (Fin d))).card : ℝ) ≤
      (1 - γ / 2) ^ R.card * Fintype.card (Matching N d) := by
  classical
  set y : ℝ := 1 - γ / 2 with hy
  have hy0 : 1 / 2 ≤ y := by rw [hy]; linarith
  have hy1 : y < 1 := by rw [hy]; linarith
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hy1.le
  set Z := (Fᶜ ×ˢ (univ : Finset (Fin d))) with hZ
  have hW : (0 : ℝ) ≤ N * d := by positivity
  have hZc : (Z.card : ℝ) ≤ (1 - γ) * (N * d) := by
    have h3 : (Fᶜ.card : ℝ) + F.card = N := by
      have := Finset.card_compl_add_card F
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [hZ, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    calc (Fᶜ.card : ℝ) * d ≤ ((1 - γ) * N) * d := by gcongr; linarith
      _ = _ := by ring
  have hkey : (1 - γ) * y + γ / 24 ≤ y ^ 2 - 2 * (γ / 24) := by
    have : y ^ 2 - (1 - γ) * y = y * (γ / 2) := by rw [hy]; ring
    nlinarith
  have hcond : ((Z \ R).card : ℝ) * y + ((Z ∩ R).card : ℝ) ≤
      y ^ 2 * (((univ : Finset (Fin N × Fin d)).card : ℝ) - 2 * R.card) := by
    have e0 : ((univ : Finset (Fin N × Fin d)).card : ℝ) = N * d := by simp
    rw [e0]
    have e1 : ((Z \ R).card : ℝ) ≤ (1 - γ) * (N * d) :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)) hZc
    have e2 : ((Z ∩ R).card : ℝ) ≤ γ / 24 * (N * d) :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)) hR
    have e3 : ((Z \ R).card : ℝ) * y ≤ (1 - γ) * (N * d) * y := by gcongr
    have e4 : ((1 - γ) * y + γ / 24) * (N * d : ℝ) ≤ (y ^ 2 - 2 * (γ / 24)) * (N * d : ℝ) := by
      gcongr
    have e5 : y ^ 2 * (2 * (R.card : ℝ)) ≤ 1 * (2 * (γ / 24 * (N * d))) := by gcongr
    calc _ ≤ (1 - γ) * (N * d) * y + γ / 24 * (N * d) := add_le_add e3 e2
      _ = ((1 - γ) * y + γ / 24) * (N * d : ℝ) := by ring
      _ ≤ _ := e4
      _ = y ^ 2 * (N * d) - 1 * (2 * (γ / 24 * (N * d))) := by ring
      _ ≤ y ^ 2 * (N * d) - y ^ 2 * (2 * R.card) := by linarith
      _ = _ := by ring
  have h3 := card_pairings_mapsTo_le (by linarith : 0 < y) univ R Z (subset_univ _) hcond
  rw [card_matching]
  exact le_trans (le_of_eq (congrArg Nat.cast
    (card_matching_filter (N := N) (d := d) fun σ => ∀ h ∈ R, σ h ∈ Z))) h3

/-- The total weight of the small subsets. -/
private theorem sum_small_le {α : Type*} (T : Finset α) {y t l L : ℝ}
    (hy : 0 < y) (ht : 0 < t) (hz : t + y = Real.exp (-l)) (hL : L = -Real.log t + 1)
    (hL0 : 0 < L) :
    ∑ S ∈ T.powerset.filter (fun S => (S.card : ℝ) ≤ l / (2 * L) * T.card),
      y ^ (T.card - S.card) ≤ Real.exp (-(l * T.card / 2)) := by
  classical
  set M := T.card with hM
  have h4 : ∀ S ∈ T.powerset.filter (fun S => (S.card : ℝ) ≤ l / (2 * L) * M),
      y ^ (M - S.card) ≤ Real.exp (l * M / 2) * (t ^ S.card * y ^ (M - S.card)) := by
    intro S hS
    rw [mem_filter] at hS
    have h5 : 1 ≤ Real.exp (l * M / 2) * t ^ S.card := by
      have e1 : t ^ S.card = Real.exp (S.card * Real.log t) := by
        rw [Real.exp_nat_mul, Real.exp_log ht]
      rw [e1, ← Real.exp_add, Real.one_le_exp_iff]
      have h6 : S.card * L ≤ l / (2 * L) * M * L := by gcongr; exact hS.2
      have h6' : l / (2 * L) * M * L = l * M / 2 := by field_simp
      have h7 : (S.card : ℝ) * L = -(S.card * Real.log t) + S.card := by rw [hL]; ring
      have h8 : (0 : ℝ) ≤ S.card := by positivity
      linarith
    calc y ^ (M - S.card) = 1 * y ^ (M - S.card) := (one_mul _).symm
      _ ≤ Real.exp (l * M / 2) * t ^ S.card * y ^ (M - S.card) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ S ∈ T.powerset.filter (fun S => (S.card : ℝ) ≤ l / (2 * L) * M),
        Real.exp (l * M / 2) * (t ^ S.card * y ^ (M - S.card)) := Finset.sum_le_sum h4
    _ ≤ ∑ S ∈ T.powerset, Real.exp (l * M / 2) * (t ^ S.card * y ^ (M - S.card)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => by positivity
    _ = Real.exp (l * M / 2) * (t + y) ^ M := by
        rw [← Finset.mul_sum, hM, Finset.sum_pow_mul_eq_add_pow]
    _ = _ := by
        rw [hz, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring

open scoped Classical in
private theorem card_mixing_le {n d : ℕ} {γ η t l L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hz : t + (1 - γ / 2) = Real.exp (-l)) (hL : L = -Real.log t + 1) (hL0 : 0 < L)
    (k : ℕ) (hk : (k : ℝ) ≤ γ / 24 * (n + 1 : ℕ)) (hkη : (k : ℝ) ≤ η * (n + 1 : ℕ))
    (hbig : 3 * ((n + 1 : ℕ) : ℝ) ≤ l * (k * d) / 2) (ht : 0 < t := by positivity) :
    ((univ.filter fun σ : Matching (n + 1) d => ¬ ∀ F J : Finset (Fin (n + 1)),
      γ * (n + 1 : ℕ) ≤ F.card → (∀ j ∈ J, (ed σ {j} F : ℝ) < l / (2 * L) * d) →
        (J.card : ℝ) ≤ η * (n + 1 : ℕ)).card : ℝ) ≤
      Real.exp (-((n + 1 : ℕ) : ℝ)) * Fintype.card (Matching (n + 1) d) := by
  have hy : 0 < 1 - γ / 2 := by linarith
  let Pr : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
    univ.filter fun FB => γ * (n + 1 : ℕ) ≤ FB.1.card ∧ FB.2.card = k
  let T : Finset (Fin (n + 1)) → Finset (Fin (n + 1) × Fin d) := fun B => B ×ˢ univ
  let Sm : Finset (Fin (n + 1)) → Finset (Finset (Fin (n + 1) × Fin d)) := fun B =>
    (T B).powerset.filter fun S => (S.card : ℝ) ≤ l / (2 * L) * (T B).card
  let Ev : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → Finset (Fin (n + 1) × Fin d) →
      Finset (Matching (n + 1) d) := fun F B S =>
    univ.filter fun σ => ∀ h ∈ T B \ S, σ.1 h ∈ Fᶜ ×ˢ (univ : Finset (Fin d))
  have hTc : ∀ B, (T B).card = B.card * d := fun B => by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hsub : (univ.filter fun σ : Matching (n + 1) d => ¬ ∀ F J : Finset (Fin (n + 1)),
      γ * (n + 1 : ℕ) ≤ F.card → (∀ j ∈ J, (ed σ {j} F : ℝ) < l / (2 * L) * d) →
        (J.card : ℝ) ≤ η * (n + 1 : ℕ)) ⊆
      Pr.biUnion fun FB => (Sm FB.2).biUnion fun S => Ev FB.1 FB.2 S := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at hσ
    obtain ⟨F, J, hF, hJ, hJc⟩ := hσ
    have hkJ : k ≤ J.card := by
      have : (k : ℝ) ≤ J.card := hkη.trans hJc.le
      exact_mod_cast this
    obtain ⟨B, hBJ, hBc⟩ := Finset.exists_subset_card_eq hkJ
    refine mem_biUnion.2 ⟨(F, B), mem_filter.2 ⟨mem_univ _, hF, hBc⟩, mem_biUnion.2
      ⟨univ.filter fun h => h.1 ∈ B ∧ (σ.1 h).1 ∈ F, mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩,
        mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh
      simp only [T, mem_product, mem_univ, and_true]
      exact hh.1
    · change ((ed σ B F : ℕ) : ℝ) ≤ _
      rw [ed_sum_left, hTc]
      push_cast
      calc _ ≤ ∑ _j ∈ B, l / (2 * L) * d := Finset.sum_le_sum fun j hj => (hJ j (hBJ hj)).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · intro h hh
      simp only [T, Finset.mem_sdiff, mem_product, mem_univ, and_true, mem_filter, true_and,
        not_and] at hh
      simp only [mem_product, mem_compl, mem_univ, and_true]
      exact hh.2 hh.1
  have hin : ∀ FB ∈ Pr, ((((Sm FB.2).biUnion fun S => Ev FB.1 FB.2 S).card : ℕ) : ℝ) ≤
      Real.exp (-(3 * ((n + 1 : ℕ) : ℝ))) * Fintype.card (Matching (n + 1) d) := by
    intro FB hFB
    have hFB' := (mem_filter.1 hFB).2
    refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
    push_cast
    have hterm : ∀ S ∈ Sm FB.2, ((Ev FB.1 FB.2 S).card : ℝ) ≤
        (1 - γ / 2) ^ ((T FB.2).card - S.card) * Fintype.card (Matching (n + 1) d) := by
      intro S hS
      have hS' := mem_powerset.1 (mem_filter.1 hS).1
      have h3 := card_avoid_le hγ0 hγ1 FB.1 hFB'.1 (T FB.2 \ S) (by
        have : ((T FB.2 \ S).card : ℝ) ≤ (T FB.2).card :=
          Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)
        refine this.trans ?_
        rw [hTc, hFB'.2]
        push_cast at hk ⊢
        calc (k : ℝ) * d ≤ γ / 24 * (n + 1) * d := by gcongr
          _ = _ := by ring)
      rwa [Finset.card_sdiff_of_subset hS'] at h3
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    gcongr
    refine (sum_small_le (T FB.2) hy ht hz hL hL0).trans ?_
    rw [Real.exp_le_exp, neg_le_neg_iff, hTc, hFB'.2]
    push_cast at hbig ⊢
    exact hbig
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum hin).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  gcongr
  have hPc : (Pr.card : ℝ) ≤ 4 ^ (n + 1) := by
    have : Pr.card ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := by
      refine (Finset.card_le_univ _).trans ?_
      simp
    calc (Pr.card : ℝ) ≤ (2 ^ (n + 1) * 2 ^ (n + 1) : ℕ) := Nat.cast_le.2 this
      _ = _ := by push_cast; rw [← mul_pow]; norm_num
  have h5 : (4 : ℝ) ≤ Real.exp 2 := by
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h6]; nlinarith
  calc (Pr.card : ℝ) * Real.exp (-(3 * ((n + 1 : ℕ) : ℝ))) ≤
        Real.exp 2 ^ (n + 1) * Real.exp (-(3 * ((n + 1 : ℕ) : ℝ))) := by
        gcongr
        exact hPc.trans (by gcongr)
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Few hosts are badly connected to a set of positive density. -/
private theorem whp_mixing (hdlim : Tendsto d atTop atTop) {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hη0 : 0 < η) (hη : η ≤ γ / 24) :
    ∃ γ' : ℝ, 0 < γ' ∧ ∀ᶠ p in whp d, ∀ F J : Finset (Fin (p.1 + 1)),
      γ * (p.1 + 1 : ℕ) ≤ F.card → (∀ j ∈ J, (ed p.2 {j} F : ℝ) < γ' * d p.1) →
        (J.card : ℝ) ≤ η * (p.1 + 1 : ℕ) := by
  classical
  set y : ℝ := 1 - γ / 2 with hy
  have hy0 : 0 < y := by rw [hy]; linarith
  set t : ℝ := γ / 4 with ht
  have ht0 : 0 < t := by positivity
  set l : ℝ := -Real.log (t + y) with hl
  have hz : t + y = Real.exp (-l) := by rw [hl, neg_neg, Real.exp_log (by positivity)]
  have hl0 : 0 < l := by
    have := Real.log_neg (by positivity : 0 < t + y) (by rw [ht, hy]; linarith)
    rw [hl]; linarith
  set L : ℝ := -Real.log t + 1 with hL
  have hL0 : 0 < L := by
    have := Real.log_nonpos ht0.le (by rw [ht]; linarith)
    rw [hL]; linarith
  refine ⟨l / (2 * L), by positivity, ?_⟩
  have hlim : Tendsto (fun n => Real.exp (-(((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine whp_of_card_le hlim ?_
  have hc0 : 0 < l * η / 4 := by positivity
  have h1 : ∀ᶠ n in atTop, (3 : ℝ) / (l * η / 4) ≤ d n :=
    (tendsto_natCast_atTop_atTop.comp hdlim).eventually_ge_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / η ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2] with n hn1 hn2
  rw [div_le_iff₀ hη0] at hn2
  rw [div_le_iff₀ hc0] at hn1
  set k : ℕ := ⌊η * ((n + 1 : ℕ) : ℝ)⌋₊ with hk
  have hk1 : (k : ℝ) ≤ η * (n + 1 : ℕ) := Nat.floor_le (by positivity)
  have hk2 : η * (n + 1 : ℕ) / 2 ≤ k := by
    have h3 := Nat.lt_floor_add_one (η * ((n + 1 : ℕ) : ℝ))
    rw [← hk] at h3
    push_cast at h3 ⊢
    nlinarith
  refine ⟨_, fun σ hσ => mem_filter.2 ⟨mem_univ _, hσ⟩, card_mixing_le (η := η) (l := l) (L := L)
    hγ0 hγ1 hz hL hL0 k (hk1.trans (by gcongr)) hk1 (by
    calc 3 * ((n + 1 : ℕ) : ℝ) ≤ d n * (l * η / 4) * (n + 1 : ℕ) := by gcongr
      _ = l * (η * (n + 1 : ℕ) / 2 * d n) / 2 := by ring
      _ ≤ l * (k * d n) / 2 := by gcongr)⟩

end Mixing

section Multiplicity

variable {d : ℕ → ℕ}

/-- The multiplicity of every pair of hosts is bounded with high probability. -/
private theorem whp_mult (hd : ∀ n, 0 < d n)
    (hdN : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0)) {q : ℕ} (hq : 1 ≤ q)
    (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) ^ 2 *
      (2 * q * Real.sqrt ((d n : ℝ) / (n + 1 : ℕ))) ^ q) atTop (𝓝 0)) :
    ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q := by
  classical
  refine whp_of_card_le hlim ?_
  have h1 : ∀ᶠ n in atTop, (d n : ℝ) / (n + 1 : ℕ) < 1 / 4 :=
    hdN.eventually_lt_const (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, (4 * q ^ 2 : ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2] with n hn1 hn2
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNp : 0 < N := by positivity
  have hdp : (0 : ℝ) < d n := by exact_mod_cast hd n
  have hd1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd n
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNq : 4 * (q : ℝ) ^ 2 ≤ N := by rw [hN]; push_cast; linarith
  set C : ℝ := (Fintype.card (Matching (n + 1) (d n)) : ℝ) with hC
  set y : ℝ := 2 * q / Real.sqrt (N * d n) with hy
  have hsq : 0 < Real.sqrt (N * d n) := by positivity
  have hy0 : 0 < y := by positivity
  have hyy : y ^ 2 * (N * d n) = 4 * q ^ 2 := by
    rw [hy, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hsq]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hyd : d n * y = 2 * q * Real.sqrt ((d n : ℝ) / N) := by
    rw [hy, Real.sqrt_div hdp.le, Real.sqrt_mul hNp.le]
    have h3 : Real.sqrt (d n) ^ 2 = d n := Real.sq_sqrt hdp.le
    have h4 : 0 < Real.sqrt (d n) := by positivity
    have h5 : 0 < Real.sqrt N := by positivity
    field_simp
    rw [h3]
  have hyd1 : d n * y ≤ q := by
    rw [hyd]
    have : Real.sqrt ((d n : ℝ) / N) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    nlinarith
  refine ⟨(univ : Finset (Fin (n + 1) × Fin (n + 1))).biUnion fun ij =>
        (({ij.1} ×ˢ (univ : Finset (Fin (d n)))).powersetCard q).biUnion fun R =>
          univ.filter fun σ : Matching (n + 1) (d n) =>
            ∀ h ∈ R, σ.1 h ∈ ({ij.2} ×ˢ (univ : Finset (Fin (d n)))), fun σ hσ => ?_, ?_⟩
  · simp only [not_forall, not_le] at hσ
    obtain ⟨i, j, hij⟩ := hσ
    obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hij.le
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_powersetCard]
    refine ⟨(i, j), R, ⟨fun h hh => ?_, hRc⟩, fun h hh => ?_⟩
    · have := hR hh
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
      simpa only [mem_product, mem_singleton, mem_univ, and_true] using this.1
    · have := hR hh
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
      simpa only [mem_product, mem_singleton, mem_univ, and_true] using this.2
  have hterm : ∀ ij : Fin (n + 1) × Fin (n + 1),
      ∀ R ∈ ({ij.1} ×ˢ (univ : Finset (Fin (d n)))).powersetCard q,
      ((univ.filter fun σ : Matching (n + 1) (d n) =>
        ∀ h ∈ R, σ.1 h ∈ ({ij.2} ×ˢ (univ : Finset (Fin (d n))))).card : ℝ) ≤ y ^ q * C := by
    intro ij R hR
    rw [mem_powersetCard] at hR
    set Z : Finset (Fin (n + 1) × Fin (d n)) := {ij.2} ×ˢ univ with hZ
    have hZc : (Z.card : ℝ) = d n := by
      rw [hZ, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_singleton, one_mul]
    have h3 := card_pairings_mapsTo_le hy0 univ R Z (subset_univ _) (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hR.2]
      have e1 : ((Z \ R).card : ℝ) ≤ d n := by
        rw [← hZc]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have e2 : ((Z ∩ R).card : ℝ) ≤ q := by
        rw [← hR.2]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have e3 : y ^ 2 * (((n + 1) * d n : ℕ) - 2 * (q : ℝ)) = 4 * q ^ 2 - y ^ 2 * (2 * q) := by
        rw [← hyy, hN]; push_cast; ring
      have e4 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
      calc ((Z \ R).card : ℝ) * y + ((Z ∩ R).card : ℝ) ≤ d n * y + q := by gcongr
        _ ≤ q + q := by gcongr
        _ ≤ 4 * q ^ 2 - 1 * (2 * q) := by nlinarith
        _ ≤ 4 * q ^ 2 - y ^ 2 * (2 * q) := by gcongr
        _ = _ := e3.symm)
    rw [hR.2] at h3
    rw [hC, card_matching]
    exact le_trans (le_of_eq (congrArg Nat.cast
      (card_matching_filter (N := n + 1) (d := d n) fun σ => ∀ h ∈ R, σ h ∈ Z))) h3
  refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
  push_cast
  have hin : ∀ ij ∈ (univ : Finset (Fin (n + 1) × Fin (n + 1))),
      (((({ij.1} ×ˢ (univ : Finset (Fin (d n)))).powersetCard q).biUnion fun R =>
          univ.filter fun σ : Matching (n + 1) (d n) =>
            ∀ h ∈ R, σ.1 h ∈ ({ij.2} ×ˢ (univ : Finset (Fin (d n))))).card : ℝ) ≤
        (d n : ℝ) ^ q * (y ^ q * C) := by
    intro ij _
    refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
    push_cast
    refine (Finset.sum_le_sum (hterm ij)).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, card_singleton, one_mul, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.choose_le_pow (d n) q
  refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ← hyd, mul_pow]
  push_cast
  rw [hN]
  push_cast
  ring

end Multiplicity

section Twins

/-- The ordered pairs of distinct half-edges over `D` with the same target outside `D`. -/
private def twins {N d : ℕ} (σ : Matching N d) (D : Finset (Fin N)) :
    Finset ((Fin N × Fin d) × (Fin N × Fin d)) :=
  ((D ×ˢ univ) ×ˢ (D ×ˢ univ)).filter fun a =>
    a.1 ≠ a.2 ∧ (σ.1 a.1).1 = (σ.1 a.2).1 ∧ (σ.1 a.1).1 ∉ D

private theorem card_twins_le {N d : ℕ} (σ : Matching N d) (D : Finset (Fin N)) {K q : ℕ} {B : ℝ}
    (hDK : D.card ≤ K) (hq : ∀ i j, ed σ {i} {j} ≤ q)
    (hR : ∀ R ⊆ D ×ˢ (univ : Finset (Fin d)),
      (∀ h ∈ R, (σ.1 h).1 ∉ D ∧ ∃ a ∈ (D ×ˢ univ) \ R, (σ.1 a).1 = (σ.1 h).1) →
      (R.card : ℝ) ≤ B) :
    ((twins σ D).card : ℝ) ≤ 2 * (K * q) * B := by
  classical
  set H : Finset (Fin N × Fin d) := D ×ˢ univ with hH
  let k : Fin N × Fin d → Fin (N * d) := finProdFinEquiv
  have hk : Function.Injective k := finProdFinEquiv.injective
  let R : Finset (Fin N × Fin d) := H.filter fun h =>
    (σ.1 h).1 ∉ D ∧ ∃ a ∈ H, k a < k h ∧ (σ.1 a).1 = (σ.1 h).1
  have hRB : (R.card : ℝ) ≤ B := by
    refine hR R (filter_subset _ _) fun h hh => ?_
    obtain ⟨hhH, hhD, a, haH, hak, hat⟩ := mem_filter.1 hh
    refine ⟨hhD, ?_⟩
    obtain ⟨m, hm, hmin⟩ := (H.filter fun a => (σ.1 a).1 = (σ.1 h).1).exists_min_image k
      ⟨a, mem_filter.2 ⟨haH, hat⟩⟩
    rw [mem_filter] at hm
    refine ⟨m, mem_sdiff.2 ⟨hm.1, fun hmR => ?_⟩, hm.2⟩
    obtain ⟨_, _, a', ha', hlt, ht⟩ := mem_filter.1 hmR
    exact absurd (hmin a' (mem_filter.2 ⟨ha', ht.trans hm.2⟩)) (not_le.2 hlt)
  let cl : Fin N × Fin d → Finset (Fin N × Fin d) := fun h =>
    H.filter fun a => (σ.1 a).1 = (σ.1 h).1
  have hcl : ∀ h, (cl h).card ≤ K * q := by
    intro h
    have h1 : (cl h).card = ed σ D {(σ.1 h).1} := by
      unfold ed
      congr 1
      ext a
      simp [cl, hH]
    rw [h1, ed_sum_left]
    calc _ ≤ ∑ _i ∈ D, q := Finset.sum_le_sum fun i _ => hq i _
      _ = D.card * q := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hDK
  have hsub : twins σ D ⊆ R.biUnion (fun h => (cl h).image fun a => (h, a)) ∪
      R.biUnion (fun h => (cl h).image fun a => (a, h)) := by
    rintro ⟨h, a⟩ hha
    obtain ⟨hm, hne, ht, hD⟩ := mem_filter.1 hha
    obtain ⟨h1, h2⟩ := mem_product.1 hm
    have hne' : k h ≠ k a := fun h' => hne (hk h')
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · refine mem_union_right _ (mem_biUnion.2
        ⟨a, mem_filter.2 ⟨h2, fun hc => hD (ht ▸ hc), h, h1, hlt, ht⟩, ?_⟩)
      exact mem_image.2 ⟨h, mem_filter.2 ⟨h1, ht⟩, rfl⟩
    · refine mem_union_left _ (mem_biUnion.2
        ⟨h, mem_filter.2 ⟨h1, hD, a, h2, hlt, ht.symm⟩, ?_⟩)
      exact mem_image.2 ⟨a, mem_filter.2 ⟨h2, ht.symm⟩, rfl⟩
  have hcard : (twins σ D).card ≤ 2 * (K * q) * R.card := by
    have hb : ∀ g : (Fin N × Fin d) → (Fin N × Fin d) → (Fin N × Fin d) × (Fin N × Fin d),
        (R.biUnion fun h => (cl h).image (g h)).card ≤ R.card * (K * q) := fun g =>
      card_biUnion_le_card_mul _ _ _ fun h _ => card_image_le.trans (hcl h)
    calc _ ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ R.card * (K * q) + R.card * (K * q) :=
          add_le_add (hb fun h a => (h, a)) (hb fun h a => (a, h))
      _ = _ := by ring
  calc ((twins σ D).card : ℝ) ≤ ((2 * (K * q) * R.card : ℕ) : ℝ) := Nat.cast_le.2 hcard
    _ = 2 * (K * q) * R.card := by push_cast; ring
    _ ≤ _ := by gcongr

variable {d : ℕ → ℕ}

/-- Few pairs of half-edges over a bounded set of hosts share their target, with high
probability. -/
private theorem whp_twins (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ)))
    atTop (𝓝 0)) (hdN : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0))
    {q : ℕ} (hq : ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q) (K : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p in whp d, ∀ D : Finset (Fin (p.1 + 1)), D.Nonempty → D.card ≤ K →
      ((twins p.2 D).card : ℝ) ≤ κ * d p.1 := by
  have hC : (0 : ℝ) < 2 * ((K + 1 : ℕ) * q) + 1 := by positivity
  filter_upwards [hq, whp_repeat hlim hdN (K + 1) (by omega) (div_pos hκ hC)] with p h1 h2
  intro D hD hDK
  refine (card_twins_le p.2 D (K := K + 1) (by omega) h1 fun R hR hR' =>
    (h2 D hD (by omega) R hR hR').le).trans ?_
  have h3 : (2 * ((K + 1 : ℕ) * q) : ℝ) * (κ / (2 * ((K + 1 : ℕ) * q) + 1)) ≤ κ := by
    rw [mul_div_assoc', div_le_iff₀ hC]
    nlinarith
  calc _ = (2 * ((K + 1 : ℕ) * q) : ℝ) * (κ / (2 * ((K + 1 : ℕ) * q) + 1)) * d p.1 := by ring
    _ ≤ _ := by gcongr

end Twins

section Weights

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The expectation of `f` under the finitely supported weight `w`. -/
private noncomputable def ex (w f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω

/-- A probability weight on a finite type. -/
private structure IsPW (w : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

private theorem ex_mono {w f g : Ω → ℝ} (hw : IsPW w) (h : ∀ ω, f ω ≤ g ω) :
    ex w f ≤ ex w g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw.nonneg ω)

private theorem ex_const {w : Ω → ℝ} (hw : IsPW w) (c : ℝ) : ex w (fun _ => c) = c := by
  rw [ex, ← Finset.sum_mul, hw.sum_one, one_mul]

private theorem ex_add (w f g : Ω → ℝ) : ex w (fun ω => f ω + g ω) = ex w f + ex w g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]

private theorem ex_sub (w f g : Ω → ℝ) : ex w (fun ω => f ω - g ω) = ex w f - ex w g := by
  simp only [ex, mul_sub, Finset.sum_sub_distrib]

private theorem ex_const_mul (w f : Ω → ℝ) (c : ℝ) :
    ex w (fun ω => c * f ω) = c * ex w f := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem ex_mul_const (w f : Ω → ℝ) (c : ℝ) :
    ex w (fun ω => f ω * c) = ex w f * c := by
  simp only [ex, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem ex_sum {κ : Type*} (w : Ω → ℝ) (s : Finset κ) (f : κ → Ω → ℝ) :
    ex w (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, ex w (f k) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

private theorem ex_nonneg {w f : Ω → ℝ} (hw : IsPW w) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ ex w f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw.nonneg ω) (h ω)

private theorem ex_le_one {w f : Ω → ℝ} (hw : IsPW w) (h : ∀ ω, f ω ≤ 1) : ex w f ≤ 1 :=
  (ex_mono hw h).trans (ex_const hw 1).le

private theorem ex_comm {Ω' : Type*} [Fintype Ω'] (w : Ω → ℝ) (w' : Ω' → ℝ) (f : Ω → Ω' → ℝ) :
    ex w (fun ω => ex w' (f ω)) = ex w' (fun ω' => ex w fun ω => f ω ω') := by
  simp only [ex, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The product weight. -/
private noncomputable def pw (μ : ι → X → ℝ) (ω : ι → X) : ℝ := ∏ i, μ i (ω i)

private theorem ex_pw_prod (μ g : ι → X → ℝ) :
    ex (pw μ) (fun ω => ∏ i, g i (ω i)) = ∏ i, ex (μ i) (g i) := by
  simp only [ex, pw, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem isPW_pw {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) : IsPW (pw μ) := by
  refine ⟨fun ω => Finset.prod_nonneg fun i _ => (hμ i).nonneg _, ?_⟩
  have h := ex_pw_prod μ (fun _ _ => 1)
  simp only [ex, Finset.prod_const_one, mul_one] at h
  rw [h]
  exact Finset.prod_eq_one fun i _ => (hμ i).sum_one

/-- Resampling one coordinate does not change expectations. -/
private theorem ex_pw_resample {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (p : ι)
    (Φ : (ι → X) → ℝ) :
    ex (pw μ) Φ = ex (pw μ) fun ω => ex (μ p) fun x => Φ (Function.update ω p x) := by
  have key : ∀ (ω : ι → X) (x : X),
      pw μ ω * μ p x = pw μ (Function.update ω p x) * μ p (ω p) := by
    intro ω x
    unfold pw
    rw [← Finset.mul_prod_erase univ _ (mem_univ p),
      ← Finset.mul_prod_erase univ (fun i => μ i (Function.update ω p x i)) (mem_univ p)]
    have : ∏ i ∈ univ.erase p, μ i (Function.update ω p x i) =
        ∏ i ∈ univ.erase p, μ i (ω i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [this, Function.update_self]
    ring
  have h1 : ex (pw μ) (fun ω => ex (μ p) fun x => Φ (Function.update ω p x)) =
      ∑ y : (ι → X) × X, pw μ (Function.update y.1 p y.2) * μ p (y.1 p) *
        Φ (Function.update y.1 p y.2) := by
    rw [Fintype.sum_prod_type]
    simp only [ex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, key]
  have h2 : ex (pw μ) Φ = ∑ y : (ι → X) × X, pw μ y.1 * μ p y.2 * Φ y.1 := by
    rw [Fintype.sum_prod_type]
    simp only [ex]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hμ p).sum_one, mul_one]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun y => (Function.update y.1 p y.2, y.1 p))
    (fun y => (Function.update y.1 p y.2, y.1 p)) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro y _; simp
  · intro y _; simp
  · intro y _; simp

/-- The number of coordinates in `S` whose value lies in the prescribed set. -/
private def cnt (A : ι → X → Prop) [∀ i, DecidablePred (A i)] (S : Finset ι) (ω : ι → X) : ℕ :=
  (S.filter fun i => A i (ω i)).card

/-- The probability that coordinate `i` lies in the prescribed set. -/
private noncomputable def pr (μ : ι → X → ℝ) (A : ι → X → Prop) [∀ i, DecidablePred (A i)]
    (i : ι) : ℝ :=
  ex (μ i) fun x => if A i x then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem pr_nonneg {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (A : ι → X → Prop)
    [∀ i, DecidablePred (A i)] (i : ι) : 0 ≤ pr μ A i :=
  ex_nonneg (hμ i) fun x => by split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
private theorem pr_le_one {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (A : ι → X → Prop)
    [∀ i, DecidablePred (A i)] (i : ι) : pr μ A i ≤ 1 :=
  ex_le_one (hμ i) fun x => by split_ifs <;> norm_num

omit [Fintype ι] [Fintype X] in
private theorem cnt_update {A : ι → X → Prop} [∀ i, DecidablePred (A i)] {S : Finset ι} {p : ι}
    (hp : p ∉ S) (ω : ι → X) (x : X) :
    cnt A (insert p S) (Function.update ω p x) = cnt A S ω + if A p x then 1 else 0 := by
  unfold cnt
  rw [Finset.filter_insert]
  have h1 : (S.filter fun i => A i (Function.update ω p x i)) = S.filter fun i => A i (ω i) := by
    refine Finset.filter_congr fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hp)]
  rw [h1, Function.update_self]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hp]
  · simp

/-- Adding one coordinate to a pair of exclusive counts. -/
private theorem ex_cnt_insert₂ {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (A B : ι → X → Prop)
    [∀ i, DecidablePred (A i)] [∀ i, DecidablePred (B i)] (hAB : ∀ i x, A i x → ¬ B i x)
    {S : Finset ι} {p : ι} (hp : p ∉ S) (F : ℕ → ℕ → ℝ) :
    ex (pw μ) (fun ω => F (cnt A (insert p S) ω) (cnt B (insert p S) ω)) =
      pr μ A p * ex (pw μ) (fun ω => F (cnt A S ω + 1) (cnt B S ω)) +
      pr μ B p * ex (pw μ) (fun ω => F (cnt A S ω) (cnt B S ω + 1)) +
      (1 - pr μ A p - pr μ B p) * ex (pw μ) (fun ω => F (cnt A S ω) (cnt B S ω)) := by
  rw [ex_pw_resample hμ p, ← ex_const_mul, ← ex_const_mul, ← ex_const_mul, ← ex_add, ← ex_add]
  congr 1
  funext ω
  simp only [cnt_update hp]
  have h1 : ∀ x, F (cnt A S ω + if A p x then 1 else 0) (cnt B S ω + if B p x then 1 else 0) =
      (if A p x then (1 : ℝ) else 0) * F (cnt A S ω + 1) (cnt B S ω) +
      (if B p x then (1 : ℝ) else 0) * F (cnt A S ω) (cnt B S ω + 1) +
      (1 - (if A p x then (1 : ℝ) else 0) - (if B p x then (1 : ℝ) else 0)) *
        F (cnt A S ω) (cnt B S ω) := by
    intro x
    by_cases hA : A p x
    · have := hAB p x hA
      simp [hA, this]
    · by_cases hB : B p x <;> simp [hA, hB]
  simp only [h1]
  rw [ex_add, ex_add, ex_mul_const, ex_mul_const, ex_mul_const, ex_sub, ex_sub,
    ex_const (hμ p)]
  rfl

private theorem ex_cnt_insert {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (A : ι → X → Prop)
    [∀ i, DecidablePred (A i)] {S : Finset ι} {p : ι} (hp : p ∉ S) (F : ℕ → ℝ) :
    ex (pw μ) (fun ω => F (cnt A (insert p S) ω)) =
      pr μ A p * ex (pw μ) (fun ω => F (cnt A S ω + 1)) +
      (1 - pr μ A p) * ex (pw μ) (fun ω => F (cnt A S ω)) := by
  have h := ex_cnt_insert₂ hμ A (fun _ _ => False) (fun _ _ _ h => h) hp (fun a _ => F a)
  have h0 : pr μ (fun _ _ => False) p = 0 := by simp [pr, ex]
  rw [h0] at h
  simpa using h

/-- Two exclusive occupancy counts are negatively associated. -/
private theorem ex_cnt_mul_le {μ : ι → X → ℝ} (hμ : ∀ i, IsPW (μ i)) (A B : ι → X → Prop)
    [∀ i, DecidablePred (A i)] [∀ i, DecidablePred (B i)] (hAB : ∀ i x, A i x → ¬ B i x)
    (S : Finset ι) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    ex (pw μ) (fun ω => f (cnt A S ω) * g (cnt B S ω)) ≤
      ex (pw μ) (fun ω => f (cnt A S ω)) * ex (pw μ) (fun ω => g (cnt B S ω)) := by
  have hw := isPW_pw hμ
  induction S using Finset.induction_on generalizing f g with
  | empty => simp only [cnt, filter_empty, card_empty, ex_const hw, le_refl]
  | insert p S hp ih =>
    rw [ex_cnt_insert₂ hμ A B hAB hp (fun a b => f a * g b), ex_cnt_insert hμ A hp,
      ex_cnt_insert hμ B hp]
    have hf1 : Monotone fun n => f (n + 1) := fun a b h => hf (by omega)
    have hg1 : Monotone fun n => g (n + 1) := fun a b h => hg (by omega)
    have i1 := ih _ _ hf1 hg
    have i2 := ih _ _ hf hg1
    have i3 := ih _ _ hf hg
    have a0 := pr_nonneg hμ A p
    have b0 := pr_nonneg hμ B p
    have hab : pr μ A p + pr μ B p ≤ 1 := by
      unfold pr
      rw [← ex_add]
      refine ex_le_one (hμ p) fun x => ?_
      by_cases hA : A p x
      · simp [hA, hAB p x hA]
      · by_cases hB : B p x <;> simp [hA, hB]
    have m1 : ex (pw μ) (fun ω => f (cnt A S ω)) ≤ ex (pw μ) (fun ω => f (cnt A S ω + 1)) :=
      ex_mono hw fun ω => hf (by omega)
    have m2 : ex (pw μ) (fun ω => g (cnt B S ω)) ≤ ex (pw μ) (fun ω => g (cnt B S ω + 1)) :=
      ex_mono hw fun ω => hg (by omega)
    set F0 := ex (pw μ) (fun ω => f (cnt A S ω))
    set F1 := ex (pw μ) (fun ω => f (cnt A S ω + 1))
    set G0 := ex (pw μ) (fun ω => g (cnt B S ω))
    set G1 := ex (pw μ) (fun ω => g (cnt B S ω + 1))
    set a := pr μ A p
    set b := pr μ B p
    have j1 := mul_le_mul_of_nonneg_left i1 a0
    have j2 := mul_le_mul_of_nonneg_left i2 b0
    have j3 := mul_le_mul_of_nonneg_left i3 (by linarith : 0 ≤ 1 - a - b)
    have j4 : 0 ≤ a * b * ((F1 - F0) * (G1 - G0)) :=
      mul_nonneg (mul_nonneg a0 b0) (mul_nonneg (by linarith) (by linarith))
    calc _ ≤ a * (F1 * G0) + b * (F0 * G1) + (1 - a - b) * (F0 * G0) := by linarith
      _ ≤ _ := by linarith

end Weights

section Counts

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The infection probability of a host hit by `n` parasites. -/
private noncomputable def rt (ρ : ℝ) (n : ℕ) : ℝ := if 2 ≤ n then 1 else if n = 1 then ρ else 0

private theorem rt_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) : 0 ≤ rt ρ n := by
  unfold rt; split_ifs <;> linarith

private theorem rt_le_one {ρ : ℝ} (h1 : ρ ≤ 1) (n : ℕ) : rt ρ n ≤ 1 := by
  unfold rt; split_ifs <;> linarith

private theorem rt_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Monotone (rt ρ) := by
  intro a b hab
  unfold rt
  split_ifs <;> first | linarith | omega

private theorem rt_ge {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) :
    (n : ℝ) * (n - 1) / 2 - n * (n - 1) * (n - 2) / 3 + ρ * (n - n * (n - 1)) ≤ rt ρ n := by
  unfold rt
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
    linarith
  · rw [ite_eq_left (by omega)]
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h
    have h2 : (n : ℝ) * (n - 1) / 2 - n * (n - 1) * (n - 2) / 3 ≤ 0 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1))
        (by linarith : (0 : ℝ) ≤ n - 4)]
    have h3 : ρ * ((n : ℝ) - n * (n - 1)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos h0
      nlinarith
    linarith

variable {μ : ι → X → ℝ} (A : ι → X → Prop) [∀ i, DecidablePred (A i)]

private theorem ex_cnt_one (hμ : ∀ i, IsPW (μ i)) (S : Finset ι) :
    ex (pw μ) (fun ω => (cnt A S ω : ℝ)) = ∑ i ∈ S, pr μ A i := by
  have hw := isPW_pw hμ
  induction S using Finset.induction_on with
  | empty => simp [cnt, ex_const hw]
  | insert p S hp ih =>
    rw [ex_cnt_insert hμ A hp (fun n => (n : ℝ)), Finset.sum_insert hp]
    push_cast
    rw [ex_add, ex_const hw, ih]
    ring

private theorem ex_cnt_two (hμ : ∀ i, IsPW (μ i)) (S : Finset ι) :
    ex (pw μ) (fun ω => (cnt A S ω : ℝ) * (cnt A S ω - 1)) =
      (∑ i ∈ S, pr μ A i) ^ 2 - ∑ i ∈ S, pr μ A i ^ 2 := by
  have hw := isPW_pw hμ
  induction S using Finset.induction_on with
  | empty => simp [cnt, ex_const hw]
  | insert p S hp ih =>
    rw [ex_cnt_insert hμ A hp (fun n => (n : ℝ) * (n - 1)), Finset.sum_insert hp,
      Finset.sum_insert hp]
    have h1 : ∀ ω, ((cnt A S ω + 1 : ℕ) : ℝ) * (((cnt A S ω + 1 : ℕ) : ℝ) - 1) =
        (cnt A S ω : ℝ) * (cnt A S ω - 1) + 2 * cnt A S ω := by
      intro ω; push_cast; ring
    simp only [h1]
    rw [ex_add, ex_const_mul, ih, ex_cnt_one A hμ]
    ring

private theorem ex_cnt_three (hμ : ∀ i, IsPW (μ i)) (S : Finset ι) :
    ex (pw μ) (fun ω => (cnt A S ω : ℝ) * (cnt A S ω - 1) * (cnt A S ω - 2)) ≤
      (∑ i ∈ S, pr μ A i) ^ 3 := by
  have hw := isPW_pw hμ
  induction S using Finset.induction_on with
  | empty => simp [cnt, ex_const hw]
  | insert p S hp ih =>
    rw [ex_cnt_insert hμ A hp (fun n => (n : ℝ) * (n - 1) * (n - 2)), Finset.sum_insert hp]
    have h1 : ∀ ω, ((cnt A S ω + 1 : ℕ) : ℝ) * (((cnt A S ω + 1 : ℕ) : ℝ) - 1) *
        (((cnt A S ω + 1 : ℕ) : ℝ) - 2) =
        (cnt A S ω : ℝ) * (cnt A S ω - 1) * (cnt A S ω - 2) +
          3 * ((cnt A S ω : ℝ) * (cnt A S ω - 1)) := by
      intro ω; push_cast; ring
    simp only [h1]
    rw [ex_add, ex_const_mul, ex_cnt_two A hμ]
    have a0 := pr_nonneg hμ A p
    have l0 : 0 ≤ ∑ i ∈ S, pr μ A i := Finset.sum_nonneg fun i _ => pr_nonneg hμ A i
    have q0 : 0 ≤ ∑ i ∈ S, pr μ A i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set a := pr μ A p
    set l := ∑ i ∈ S, pr μ A i
    set q := ∑ i ∈ S, pr μ A i ^ 2
    set e3 := ex (pw μ) (fun ω => (cnt A S ω : ℝ) * (cnt A S ω - 1) * (cnt A S ω - 2))
    have : a * (e3 + 3 * (l ^ 2 - q)) + (1 - a) * e3 = e3 + 3 * a * l ^ 2 - 3 * (a * q) := by ring
    rw [this]
    have h2 : 0 ≤ a * q := mul_nonneg a0 q0
    have h3 : 0 ≤ a ^ 3 + 3 * a ^ 2 * l := by positivity
    calc _ ≤ l ^ 3 + 3 * a * l ^ 2 := by linarith
      _ ≤ _ := by nlinarith

/-- A lower bound for the infection probability from the first three factorial moments. -/
private theorem ex_rt_ge (hμ : ∀ i, IsPW (μ i)) {ρ : ℝ} (h0 : 0 ≤ ρ) (S : Finset ι) {l q : ℝ}
    (hl : ∑ i ∈ S, pr μ A i = l) (hq : ∑ i ∈ S, pr μ A i ^ 2 ≤ q) :
    (l ^ 2 - q) / 2 - l ^ 3 / 3 + ρ * (l - l ^ 2) ≤ ex (pw μ) (fun ω => rt ρ (cnt A S ω)) := by
  have hw := isPW_pw hμ
  refine le_trans ?_ (ex_mono hw fun ω => rt_ge h0 (cnt A S ω))
  have h1 : ∀ ω, (cnt A S ω : ℝ) * (cnt A S ω - 1) / 2 -
      cnt A S ω * (cnt A S ω - 1) * (cnt A S ω - 2) / 3 +
      ρ * (cnt A S ω - cnt A S ω * (cnt A S ω - 1)) =
      (1 / 2) * ((cnt A S ω : ℝ) * (cnt A S ω - 1)) -
        (1 / 3) * ((cnt A S ω : ℝ) * (cnt A S ω - 1) * (cnt A S ω - 2)) +
        ρ * (cnt A S ω - (cnt A S ω : ℝ) * (cnt A S ω - 1)) := fun ω => by ring
  simp only [h1]
  rw [ex_add, ex_sub, ex_const_mul, ex_const_mul, ex_const_mul, ex_sub, ex_cnt_one A hμ,
    ex_cnt_two A hμ, hl]
  have h3 := ex_cnt_three A hμ S
  rw [hl] at h3
  have q0 : 0 ≤ ∑ i ∈ S, pr μ A i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 := mul_nonneg h0 q0
  nlinarith

omit [Fintype ι] [DecidableEq ι] [Fintype X] in
private theorem cnt_mono_set {S T : Finset ι} (h : S ⊆ T) (ω : ι → X) :
    cnt A S ω ≤ cnt A T ω :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A Chernoff bound for the lower tail. -/
private theorem ex_cnt_lt_le (hμ : ∀ i, IsPW (μ i)) (S : Finset ι) {b : ℝ}
    (hb : 4 * b ≤ ∑ i ∈ S, pr μ A i) :
    ex (pw μ) (fun ω => if (cnt A S ω : ℝ) < b then 1 else 0) ≤ Real.exp (-b) := by
  have hw := isPW_pw hμ
  have h1 : ex (pw μ) (fun ω => Real.exp (-(cnt A S ω : ℝ))) ≤
      Real.exp (-(∑ i ∈ S, pr μ A i) / 2) := by
    clear hb
    induction S using Finset.induction_on with
    | empty => simp [cnt, ex_const hw]
    | insert p S hp ih =>
      rw [ex_cnt_insert hμ A hp (fun n => Real.exp (-(n : ℝ))), Finset.sum_insert hp]
      have h2 : ∀ ω, Real.exp (-((cnt A S ω + 1 : ℕ) : ℝ)) =
          Real.exp (-1) * Real.exp (-(cnt A S ω : ℝ)) := by
        intro ω; rw [← Real.exp_add]; congr 1; push_cast; ring
      simp only [h2]
      rw [ex_const_mul]
      have a0 := pr_nonneg hμ A p
      have a1 := pr_le_one hμ A p
      set a := pr μ A p
      set E := ex (pw μ) (fun ω => Real.exp (-(cnt A S ω : ℝ)))
      have hE : 0 ≤ E := ex_nonneg hw fun ω => (Real.exp_pos _).le
      have he : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        have := Real.add_one_le_exp (1 : ℝ)
        gcongr
        linarith
      have h3 : 1 - a / 2 ≤ Real.exp (-a / 2) := by
        have := Real.add_one_le_exp (-a / 2)
        linarith
      calc a * (Real.exp (-1) * E) + (1 - a) * E = (1 - a * (1 - Real.exp (-1))) * E := by ring
        _ ≤ (1 - a / 2) * E := by gcongr; nlinarith
        _ ≤ Real.exp (-a / 2) * Real.exp (-(∑ i ∈ S, pr μ A i) / 2) := by
            gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ ex (pw μ) (fun ω => Real.exp b * Real.exp (-(cnt A S ω : ℝ))) := by
        refine ex_mono hw fun ω => ?_
        rw [← Real.exp_add]
        split_ifs with h
        · rw [Real.one_le_exp_iff]; linarith
        · exact (Real.exp_pos _).le
    _ ≤ Real.exp b * Real.exp (-(∑ i ∈ S, pr μ A i) / 2) := by
        rw [ex_const_mul]; gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith

end Counts

section Scalar

/-- A perturbed linear recursion stays close to the exponential of the accumulated rates. -/
private theorem abs_sub_exp_le {u x : ℕ → ℝ} {E : ℝ} (hu0 : u 0 = 1) (hu1 : ∀ j, |u j| ≤ 1)
    {n : ℕ} (hx0 : ∀ j < n, 0 ≤ x j) (hx1 : ∀ j < n, x j ≤ 1)
    (hrec : ∀ j < n, |u (j + 1) - (1 - x j) * u j| ≤ E) :
    |u n - Real.exp (-∑ j ∈ range n, x j)| ≤ n * E + ∑ j ∈ range n, x j ^ 2 := by
  induction n with
  | zero => simp [hu0]
  | succ n ih =>
    have h1 := ih (fun j hj => hx0 j (by omega)) (fun j hj => hx1 j (by omega))
      (fun j hj => hrec j (by omega))
    have h2 := hrec n (by omega)
    have x0 := hx0 n (by omega)
    have x1 := hx1 n (by omega)
    have h3 : |1 - x n - Real.exp (-x n)| ≤ x n ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -x n) (by
        rw [abs_neg, abs_of_nonneg x0]
        exact x1)
      rw [abs_sub_comm] at this
      calc _ = |1 + -x n - Real.exp (-x n)| := by ring_nf
        _ ≤ (-x n) ^ 2 := by
          refine le_trans (le_of_eq ?_) this
          rw [abs_sub_comm, abs_sub_comm (-x n)]
          congr 1
          ring
        _ = _ := by ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    set S := Real.exp (-∑ j ∈ range n, x j) with hS
    have hS1 : S ≤ 1 := by
      rw [hS, Real.exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun j hj => hx0 j (by have := Finset.mem_range.1 hj; omega)
    have e1 : Real.exp (-x n) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have hdecomp : u (n + 1) - S * Real.exp (-x n) =
        (u (n + 1) - (1 - x n) * u n) + (1 - x n - Real.exp (-x n)) * u n +
          Real.exp (-x n) * (u n - S) := by ring
    rw [hdecomp]
    calc _ ≤ |u (n + 1) - (1 - x n) * u n| + |(1 - x n - Real.exp (-x n)) * u n| +
          |Real.exp (-x n) * (u n - S)| := abs_add_three _ _ _
      _ ≤ E + x n ^ 2 * 1 + 1 * (n * E + ∑ j ∈ range n, x j ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          gcongr
          exact hu1 n
      _ = _ := by push_cast; ring

end Scalar

section OneHost

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

private theorem abs_step_exp_le {u u' x s E B : ℝ} (hu : |u| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hs : 0 ≤ s) (h1 : |u' - (1 - x) * u| ≤ E) (h2 : |u - Real.exp (-s)| ≤ B) :
    |u' - Real.exp (-(s + x))| ≤ B + E + x ^ 2 := by
  have h3 : |1 - x - Real.exp (-x)| ≤ x ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    calc _ = |Real.exp (-x) - 1 - -x| := by rw [abs_sub_comm]; congr 1; ring
      _ ≤ _ := this
      _ = _ := by ring
  have hS1 : Real.exp (-s) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have e1 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [neg_add, Real.exp_add]
  have hdecomp : u' - Real.exp (-s) * Real.exp (-x) =
      (u' - (1 - x) * u) + (1 - x - Real.exp (-x)) * u +
        Real.exp (-x) * (u - Real.exp (-s)) := by ring
  rw [hdecomp]
  calc _ ≤ |u' - (1 - x) * u| + |(1 - x - Real.exp (-x)) * u| +
        |Real.exp (-x) * (u - Real.exp (-s))| := abs_add_three _ _ _
    _ ≤ E + x ^ 2 * 1 + 1 * B := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
    _ = _ := by ring

/-- The mean of `w` to the number of new infections at a half-edge hit by `n` parasites. -/
private noncomputable def wt (ρ w : ℝ) (n : ℕ) : ℝ := 1 - (1 - w) * rt ρ n

private theorem wt_mem {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    0 ≤ wt ρ w n ∧ wt ρ w n ≤ 1 := by
  have a := rt_nonneg h0 n
  have b := rt_le_one h1 n
  unfold wt
  constructor <;> nlinarith

/-- The uniform weight. -/
private noncomputable def ud (X : Type*) [Fintype X] : X → ℝ := fun _ => 1 / Fintype.card X

omit [DecidableEq X] in
private theorem isPW_ud [Nonempty X] : IsPW (ud X) := by
  refine ⟨fun _ => by unfold ud; positivity, ?_⟩
  simp [ud]

omit [DecidableEq X] in
private theorem ex_ud (f : X → ℝ) : ex (ud X) f = (∑ x, f x) / Fintype.card X := by
  simp only [ex, ud, ← Finset.mul_sum]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem pr_ud (i : ι) (h : X) :
    pr (fun _ : ι => ud X) (fun _ x => x = h) i = 1 / Fintype.card X := by
  simp [pr, ex_ud]

private theorem wt_step {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (n : ℕ) :
    |wt ρ w (n + 1) - wt ρ w n * (1 - (1 - w) * (ρ + n))| ≤ 2 * ρ * n + n * (n - 1) := by
  have hz : 0 ≤ 1 - w := by linarith
  have hz1 : 1 - w ≤ 1 := by linarith
  set z := 1 - w with hzdef
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [wt, rt, hzdef]
    · have e : wt ρ w (1 + 1) - wt ρ w 1 * (1 - z * (ρ + (1 : ℕ))) =
          2 * (z * ρ) - (z * ρ) * (z * ρ) - (z * ρ) * z + 0 := by
        simp only [wt, rt, ← hzdef]; norm_num; ring
      rw [e]
      have b0 : 0 ≤ z * ρ := mul_nonneg hz h0
      have b1 : z * ρ ≤ ρ := by nlinarith
      have b2 : 0 ≤ (z * ρ) * (z * ρ) := mul_nonneg b0 b0
      have b3 : 0 ≤ (z * ρ) * z := mul_nonneg b0 hz
      have b4 : (z * ρ) * (z * ρ) ≤ z * ρ := by nlinarith
      have b5 : (z * ρ) * z ≤ z * ρ := by nlinarith
      rw [abs_le]
      constructor <;> · push_cast; nlinarith
  · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
    have e : wt ρ w (n + 1) - wt ρ w n * (1 - z * (ρ + n)) = (1 - z) * (z * (ρ + n)) := by
      simp only [wt, rt, ← hzdef]
      rw [ite_eq_left (by omega), ite_eq_left h]
      ring
    rw [e]
    have b0 : 0 ≤ z * (ρ + n) := by positivity
    rw [abs_of_nonneg (mul_nonneg (by linarith) b0)]
    have b1 : z * (ρ + n) ≤ ρ + n := by nlinarith
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ n - 1)]

/-- Poisson approximation for the no-interference single-host generating function. -/
private theorem abs_hostPgf_sub_le [Nonempty X] {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (S : Finset ι) {δ : ℝ}
    (hδ : ρ + S.card / Fintype.card X ≤ δ) (hδ1 : δ ≤ 1) :
    |ex (pw fun _ : ι => ud X) (fun ω => ∏ h : X, wt ρ w (cnt (fun _ x => x = h) S ω)) -
      Real.exp (-((1 - w) * (ρ * S.card + S.card * (S.card - 1) / (2 * Fintype.card X))))| ≤
      S.card * (4 * δ ^ 2) := by
  set d : ℝ := (Fintype.card X : ℝ) with hd
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hμ : ∀ i : ι, IsPW ((fun _ : ι => ud X) i) := fun _ => isPW_ud
  have hW := isPW_pw hμ
  induction S using Finset.induction_on with
  | empty => simp [cnt, wt, rt, ex_const hW]
  | insert p S hp ih =>
    have hcard : ((insert p S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hp]; push_cast; ring
    rw [hcard] at hδ ⊢
    have hS0 : (0 : ℝ) ≤ S.card := by positivity
    have hle : ρ + (S.card : ℝ) / d ≤ δ := by
      refine le_trans ?_ hδ
      gcongr
      linarith
    have ih' := ih hle
    have hδ0 : 0 ≤ δ := le_trans (by positivity) hle
    set j : ℝ := (S.card : ℝ) with hj
    have hjd : 0 ≤ j / d := by positivity
    set u := ex (pw fun _ : ι => ud X) (fun ω => ∏ h : X, wt ρ w (cnt (fun _ x => x = h) S ω))
      with hu
    set x := (1 - w) * (ρ + j / d) with hx
    have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by positivity)
    have hxδ : x ≤ δ := by
      calc x ≤ 1 * (ρ + j / d) := by rw [hx]; gcongr; linarith
        _ ≤ δ := by linarith
    have hprod : ∀ ω : ι → X, 0 ≤ ∏ h : X, wt ρ w (cnt (fun _ x => x = h) S ω) ∧
        ∏ h : X, wt ρ w (cnt (fun _ x => x = h) S ω) ≤ 1 := fun ω =>
      ⟨Finset.prod_nonneg fun h _ => (wt_mem h0 h1 hw0 hw1 _).1,
        Finset.prod_le_one₀ (fun h _ => (wt_mem h0 h1 hw0 hw1 _).1)
          fun h _ => (wt_mem h0 h1 hw0 hw1 _).2⟩
    have hu1 : |u| ≤ 1 := by
      rw [abs_of_nonneg (ex_nonneg hW fun ω => (hprod ω).1)]
      exact ex_le_one hW fun ω => (hprod ω).2
    have hsumcnt : ∀ ω : ι → X, ∑ h : X, (cnt (fun _ x => x = h) S ω : ℝ) = j := by
      intro ω
      have := Finset.card_eq_sum_card_fiberwise (f := ω) (s := S) (t := univ) (by simp)
      rw [hj, this]
      push_cast
      rfl
    -- one more parasite
    have hrec : |ex (pw fun _ : ι => ud X)
        (fun ω => ∏ h : X, wt ρ w (cnt (fun _ x => x = h) (insert p S) ω)) - (1 - x) * u| ≤
        2 * ρ * (j / d) + (j / d) ^ 2 := by
      rw [ex_pw_resample hμ p, hu, ← ex_const_mul, ← ex_sub]
      have hpt : ∀ ω : ι → X, |ex (ud X) (fun y =>
          ∏ h : X, wt ρ w (cnt (fun _ x => x = h) (insert p S) (Function.update ω p y))) -
          (1 - x) * ∏ h : X, wt ρ w (cnt (fun _ x => x = h) S ω)| ≤
          2 * ρ * (j / d) + ∑ h : X, 1 / d * ((cnt (fun _ x => x = h) S ω : ℝ) *
            (cnt (fun _ x => x = h) S ω - 1)) := by
        intro ω
        set c : X → ℕ := fun h => cnt (fun _ x => x = h) S ω with hc
        have hupd : ∀ y h : X, cnt (fun _ x => x = h) (insert p S) (Function.update ω p y) =
            c h + if y = h then 1 else 0 := fun y h => cnt_update hp ω y
        simp only [hupd]
        have hP : ∀ y : X, |∏ h : X, wt ρ w (c h + if y = h then 1 else 0) -
            (∏ h : X, wt ρ w (c h)) * (1 - (1 - w) * (ρ + c y))| ≤
            2 * ρ * c y + c y * (c y - 1) := by
          intro y
          rw [← Finset.mul_prod_erase univ _ (mem_univ y),
            ← Finset.mul_prod_erase univ (fun h => wt ρ w (c h)) (mem_univ y)]
          have e1 : ∏ h ∈ univ.erase y, wt ρ w (c h + if y = h then 1 else 0) =
              ∏ h ∈ univ.erase y, wt ρ w (c h) :=
            Finset.prod_congr rfl fun h hh => by
              rw [ite_eq_right (ne_of_mem_erase hh).symm, add_zero]
          rw [e1, ite_eq_left rfl]
          set Q := ∏ h ∈ univ.erase y, wt ρ w (c h)
          have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun h _ => (wt_mem h0 h1 hw0 hw1 _).1
          have hQ1 : Q ≤ 1 := Finset.prod_le_one₀ (fun h _ => (wt_mem h0 h1 hw0 hw1 _).1)
            fun h _ => (wt_mem h0 h1 hw0 hw1 _).2
          have e2 : wt ρ w (c y + 1) * Q - wt ρ w (c y) * Q * (1 - (1 - w) * (ρ + c y)) =
              (wt ρ w (c y + 1) - wt ρ w (c y) * (1 - (1 - w) * (ρ + c y))) * Q := by ring
          rw [e2, abs_mul, abs_of_nonneg hQ0]
          calc _ ≤ (2 * ρ * c y + c y * (c y - 1)) * 1 := by
                have := wt_step h0 h1 hw0 hw1 (c y)
                gcongr
                exact le_trans (abs_nonneg _) this
            _ = _ := mul_one _
        have hsum := hsumcnt ω
        change ∑ h : X, (c h : ℝ) = j at hsum
        set G := ∏ h : X, wt ρ w (c h)
        have e3 : (1 - x) * G = (∑ y : X, G * (1 - (1 - w) * (ρ + c y))) / d := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            hsum]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hd]
          rw [hx]
          field_simp
        rw [e3, ex_ud, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hdpos,
          div_le_iff₀ hdpos]
        calc _ ≤ ∑ y : X, (2 * ρ * c y + c y * (c y - 1)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hP y)
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← Finset.mul_sum]
              field_simp
              simp only [hc]
      calc _ ≤ ex (pw fun _ : ι => ud X) (fun ω => 2 * ρ * (j / d) + ∑ h : X, 1 / d *
              ((cnt (fun _ x => x = h) S ω : ℝ) * (cnt (fun _ x => x = h) S ω - 1))) := by
            refine le_trans ?_ (ex_mono hW hpt)
            unfold ex
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
            rw [abs_mul, abs_of_nonneg (hW.nonneg ω)]
        _ = 2 * ρ * (j / d) + ∑ h : X, 1 / d * ((j * (1 / d)) ^ 2 - j * (1 / d) ^ 2) := by
            rw [ex_add, ex_const hW, ex_sum]
            congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [ex_const_mul, ex_cnt_two _ hμ]
            simp only [pr_ud, Finset.sum_const, nsmul_eq_mul, ← hd, ← hj]
        _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hd]
            have : d * (1 / d * ((j * (1 / d)) ^ 2 - j * (1 / d) ^ 2)) =
                (j / d) ^ 2 - j * (1 / d) ^ 2 := by field_simp
            rw [this]
            have : 0 ≤ j * (1 / d) ^ 2 := by positivity
            linarith
    have hE : 2 * ρ * (j / d) + (j / d) ^ 2 ≤ 3 * δ ^ 2 := by
      have a1 : ρ ≤ δ := by linarith
      have a2 : j / d ≤ δ := by linarith
      have a3 : ρ * (j / d) ≤ δ * δ := by gcongr
      have a4 : (j / d) ^ 2 ≤ δ ^ 2 := by gcongr
      nlinarith
    have hs0 : 0 ≤ (1 - w) * (ρ * j + j * (j - 1) / (2 * d)) := by
      have : 0 ≤ j * (j - 1) := by
        rw [hj]
        rcases Nat.eq_zero_or_pos S.card with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ S.card := by exact_mod_cast h
          exact mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 1 - w := by linarith
      positivity
    have hfin := abs_step_exp_le hu1 hx0 (hxδ.trans hδ1) hs0 hrec ih'
    have e4 : (1 - w) * (ρ * j + j * (j - 1) / (2 * d)) + x =
        (1 - w) * (ρ * (j + 1) + (j + 1) * (j + 1 - 1) / (2 * d)) := by
      rw [hx]; field_simp; ring
    rw [e4] at hfin
    refine hfin.trans ?_
    have : x ^ 2 ≤ δ ^ 2 := by gcongr
    nlinarith

end OneHost

section Chain

variable {N d v : ℕ}

/-- The Bernoulli weight. -/
private noncomputable def bw (ρ : unitInterval) : Bool → ℝ := fun b => if b then (ρ : ℝ) else 1 - ρ

private theorem isPW_bw (ρ : unitInterval) : IsPW (bw ρ) := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold bw; split_ifs
    · exact ρ.2.1
    · exact sub_nonneg.2 ρ.2.2
  · simp [bw]

/-- The weight of one generation of movements. -/
private noncomputable def ew (κ : Type*) [Fintype κ] (d : ℕ) : (κ → Fin d) → ℝ :=
  pw fun _ => ud (Fin d)

/-- The weight of one generation of trials. -/
private noncomputable def cw (κ : Type*) [Fintype κ] (ρ : unitInterval) : (κ → Bool) → ℝ :=
  pw fun _ => bw ρ

private theorem isPW_ew (κ : Type*) [Fintype κ] [DecidableEq κ] (hd : 0 < d) :
    IsPW (ew κ d) := by
  have instLocalAuto1 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact isPW_pw fun _ => isPW_ud

private theorem isPW_cw (κ : Type*) [Fintype κ] [DecidableEq κ] (ρ : unitInterval) :
    IsPW (cw κ ρ) := isPW_pw fun _ => isPW_bw ρ

/-- The one-generation expectation operator. -/
private noncomputable def Top (σ : Matching N d) (ρ : unitInterval) (f : State N v → ℝ)
    (s : State N v) : ℝ :=
  ex (ew (Particle N v) d) fun e => ex (cw (Fin N) ρ) fun c => f (step σ s e c)

private theorem ex_split {κ X : Type*} [Fintype κ] [DecidableEq κ] [Fintype X] (m : X → ℝ) (t : ℕ)
    (Ψ : (Fin t × κ → X) → (κ → X) → ℝ) :
    ex (pw fun _ : Fin (t + 1) × κ => m) (fun ω =>
      Ψ (fun p => ω (p.1.castSucc, p.2)) (fun p => ω (Fin.last t, p))) =
    ex (pw fun _ : Fin t × κ => m) (fun a => ex (pw fun _ : κ => m) (Ψ a)) := by
  let e : (Fin (t + 1) × κ → X) ≃ (Fin t × κ → X) × (κ → X) :=
    { toFun := fun ω => (fun p => ω (p.1.castSucc, p.2), fun p => ω (Fin.last t, p))
      invFun := fun y p => Fin.lastCases (motive := fun _ => X) (y.2 p.2)
        (fun k => y.1 (k, p.2)) p.1
      left_inv := by
        intro ω
        funext p
        obtain ⟨k, p⟩ := p
        refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
      right_inv := by
        intro y
        ext p <;> simp }
  have h : ∀ ω : Fin (t + 1) × κ → X, pw (fun _ => m) ω =
      pw (fun _ => m) (e ω).1 * pw (fun _ => m) (e ω).2 := by
    intro ω
    simp only [pw, Fintype.prod_prod_type, e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
  simp only [ex]
  rw [Fintype.sum_equiv e _ (fun y => pw (fun _ => m) y.1 * pw (fun _ => m) y.2 * Ψ y.1 y.2)
    (fun ω => by rw [h ω]; rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The finite-horizon expectation is an iterate of the one-generation operator. -/
private theorem ex_run (σ : Matching N d) (ρ : unitInterval) (i : Fin N) (t : ℕ)
    (f : State N v → ℝ) :
    ex (ew (Fin t × Particle N v) d) (fun e => ex (cw (Fin t × Fin N) ρ) fun c =>
      f (run σ i t e c)) = (Top σ ρ)^[t] f (initialState i) := by
  induction t generalizing f with
  | zero =>
    simp only [run, Function.iterate_zero, id_eq]
    simp [ex, ew, cw, pw]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ← ih]
    simp only [run]
    have h1 : ∀ e : Fin (t + 1) × Particle N v → Fin d,
        ex (cw (Fin (t + 1) × Fin N) ρ) (fun c =>
          f (step σ (run σ i t (fun p => e (p.1.castSucc, p.2)) (fun p => c (p.1.castSucc, p.2)))
            (fun p => e (Fin.last t, p)) (fun j => c (Fin.last t, j)))) =
        ex (cw (Fin t × Fin N) ρ) (fun a => ex (cw (Fin N) ρ) fun b =>
          f (step σ (run σ i t (fun p => e (p.1.castSucc, p.2)) a)
            (fun p => e (Fin.last t, p)) b)) := fun e =>
      ex_split (bw ρ) t (fun a b => f (step σ (run σ i t (fun p => e (p.1.castSucc, p.2)) a)
            (fun p => e (Fin.last t, p)) b))
    simp only [h1]
    have h2 := ex_split (ud (Fin d)) t (fun (a : Fin t × Particle N v → Fin d) b =>
      ex (cw (Fin t × Fin N) ρ) (fun a' => ex (cw (Fin N) ρ) fun b' =>
          f (step σ (run σ i t a a') b b')))
    refine h2.trans ?_
    unfold ew
    congr 1
    funext a
    rw [ex_comm]
    rfl

open scoped Classical in
private theorem finiteInvasionProb_eq (hd : 0 < d) (ρ : unitInterval) (i : Fin N) (u : ℝ)
    (t : ℕ) :
    finiteInvasionProb d v ρ i u t =
      (∑ σ : Matching N d, (Top σ ρ)^[t]
        (fun s : State N v => if u * N ≤ (cumulativeInfections s : ℝ) then 1 else 0)
        (initialState i)) / (Fintype.card (Matching N d) : ℝ) := by
  have instLocalAuto2 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold finiteInvasionProb
  simp only
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← ex_run]
  set S : Set ((Fin t × Particle N v → Fin d) × (Fin t × Fin N → Bool)) :=
    {ω | u * N ≤ (cumulativeInfections (run σ i t ω.1 ω.2) : ℝ)} with hS
  set m1 : Measure (Fin t × Particle N v → Fin d) :=
    Measure.pi fun _ => uniformOn (Set.univ : Set (Fin d))
  set m2 : Measure (Fin t × Fin N → Bool) := Measure.pi fun _ => bernoulliMeasure true false ρ
  have : ∀ _ : Fin t × Particle N v, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin d))) :=
    fun _ => isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have e1 : ∀ a, m1.real {a} = ew (Fin t × Particle N v) d a := by
    intro a
    simp only [m1, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, ew, pw]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [uniformOn_univ, Measure.count_singleton]
    simp [ud]
  have e2 : ∀ b, m2.real {b} = cw (Fin t × Fin N) ρ b := by
    intro b
    simp only [m2, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, cw, pw]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Measure.real, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    cases b p <;> simp [bw]
  have e3 : ((univ.filter fun ω => ω ∈ S : Finset _) : Set _) = S := by ext; simp
  rw [← e3, ← sum_measureReal_singleton, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [ex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e4 : ({(a, b)} : Set ((Fin t × Particle N v → Fin d) × (Fin t × Fin N → Bool))) =
      {a} ×ˢ {b} := by simp
  rw [e4, measureReal_prod_prod, e1, e2]
  simp only [hS, Set.mem_ofPred_eq]
  split_ifs <;> simp

end Chain

section Value

variable {N d v : ℕ}

private theorem Top_mono (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval)
    {f g : State N v → ℝ} (h : ∀ s, f s ≤ g s) (s : State N v) : Top σ ρ f s ≤ Top σ ρ g s :=
  ex_mono (isPW_ew _ hd) fun _ => ex_mono (isPW_cw _ ρ) fun _ => h _

private theorem Top_const (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (c : ℝ)
    (s : State N v) : Top σ ρ (fun _ => c) s = c := by
  unfold Top
  simp only [ex_const (isPW_cw _ ρ), ex_const (isPW_ew _ hd)]

private theorem Top_add (σ : Matching N d) (ρ : unitInterval) (f g : State N v → ℝ)
    (s : State N v) : Top σ ρ (fun s => f s + g s) s = Top σ ρ f s + Top σ ρ g s := by
  unfold Top
  simp only [ex_add]

private theorem Top_sub (σ : Matching N d) (ρ : unitInterval) (f g : State N v → ℝ)
    (s : State N v) : Top σ ρ (fun s => f s - g s) s = Top σ ρ f s - Top σ ρ g s := by
  unfold Top
  simp only [ex_sub]

private theorem Top_const_mul (σ : Matching N d) (ρ : unitInterval) (f : State N v → ℝ) (c : ℝ)
    (s : State N v) : Top σ ρ (fun s => c * f s) s = c * Top σ ρ f s := by
  unfold Top
  simp only [ex_const_mul]

private theorem iterate_Top_mono (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (t : ℕ)
    {f g : State N v → ℝ} (h : ∀ s, f s ≤ g s) (s : State N v) :
    (Top σ ρ)^[t] f s ≤ (Top σ ρ)^[t] g s := by
  induction t generalizing f g with
  | zero => exact h s
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih fun s => Top_mono hd σ ρ h s

private theorem iterate_Top_const (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (t : ℕ)
    (c : ℝ) (s : State N v) : (Top σ ρ)^[t] (fun _ => c) s = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have : Top σ ρ (fun _ : State N v => c) = fun _ => c := funext fun s => Top_const hd σ ρ c s
    rw [this, ih]

private theorem iterate_Top_sub (σ : Matching N d) (ρ : unitInterval) (t : ℕ)
    (f g : State N v → ℝ) (s : State N v) :
    (Top σ ρ)^[t] (fun s => f s - g s) s = (Top σ ρ)^[t] f s - (Top σ ρ)^[t] g s := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    exact congrArg (fun F => (Top σ ρ)^[t] F s) (funext fun s => Top_sub σ ρ f g s)

private theorem iterate_Top_const_mul (σ : Matching N d) (ρ : unitInterval) (t : ℕ)
    (f : State N v → ℝ) (c : ℝ) (s : State N v) :
    (Top σ ρ)^[t] (fun s => c * f s) s = c * (Top σ ρ)^[t] f s := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    exact congrArg (fun F => (Top σ ρ)^[t] F s) (funext fun s => Top_const_mul σ ρ f c s)

private theorem dead_step (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) {i : Fin N} (h : s.1 i = true) : (step σ s e c).1 i = true := by
  simp [step, h]

private theorem cumulativeInfections_le_step (σ : Matching N d) (s : State N v)
    (e : Particle N v → Fin d) (c : Fin N → Bool) :
    cumulativeInfections s ≤ cumulativeInfections (step σ s e c) := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact dead_step σ s e c hi

open scoped Classical in
/-- The event that at least the fraction `u` of the hosts is dead. -/
private noncomputable def goal (u : ℝ) (s : State N v) : ℝ :=
  if u * N ≤ (cumulativeInfections s : ℝ) then 1 else 0

private theorem goal_mem (u : ℝ) (s : State N v) : 0 ≤ goal u s ∧ goal u s ≤ 1 := by
  unfold goal; split_ifs <;> norm_num

private theorem goal_le_Top (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : goal u s ≤ Top σ ρ (goal u) s := by
  have h : ∀ e c, goal u s ≤ goal u (step σ s e c) := by
    intro e c
    unfold goal
    have h1 : (cumulativeInfections s : ℝ) ≤ cumulativeInfections (step σ s e c) := by
      exact_mod_cast cumulativeInfections_le_step σ s e c
    split_ifs with h2 h3
    · exact le_rfl
    · exact absurd (h2.trans h1) h3
    · exact zero_le_one
    · exact le_rfl
  calc goal u s = Top σ ρ (fun _ => goal u s) s := (Top_const hd σ ρ _ s).symm
    _ ≤ _ := ex_mono (isPW_ew _ hd) fun e => ex_mono (isPW_cw _ ρ) fun c => h e c

private theorem goal_iterate_mono (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : Monotone fun t => (Top σ ρ)^[t] (goal u) s := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [Function.iterate_succ_apply]
  exact iterate_Top_mono hd σ ρ t (goal_le_Top hd σ ρ u) s

private theorem goal_iterate_mem (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (t : ℕ) (s : State N v) :
    0 ≤ (Top σ ρ)^[t] (goal u) s ∧ (Top σ ρ)^[t] (goal u) s ≤ 1 := by
  constructor
  · rw [← iterate_Top_const hd σ ρ t 0 s]
    exact iterate_Top_mono hd σ ρ t (fun s => (goal_mem u s).1) s
  · rw [← iterate_Top_const hd σ ρ t 1 s]
    exact iterate_Top_mono hd σ ρ t (fun s => (goal_mem u s).2) s

/-- The probability that the fraction `u` is eventually reached from the state `s`. -/
private noncomputable def Val (σ : Matching N d) (ρ : unitInterval) (u : ℝ) (s : State N v) : ℝ :=
  ⨆ t, (Top σ ρ)^[t] (goal u) s

private theorem tendsto_Val (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : Tendsto (fun t => (Top σ ρ)^[t] (goal u) s) atTop (𝓝 (Val σ ρ u s)) :=
  tendsto_atTop_ciSup (goal_iterate_mono hd σ ρ u s)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (goal_iterate_mem hd σ ρ u t s).2⟩

private theorem Val_mem (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : 0 ≤ Val σ ρ u s ∧ Val σ ρ u s ≤ 1 :=
  ⟨ge_of_tendsto' (tendsto_Val hd σ ρ u s) fun t => (goal_iterate_mem hd σ ρ u t s).1,
    le_of_tendsto' (tendsto_Val hd σ ρ u s) fun t => (goal_iterate_mem hd σ ρ u t s).2⟩

private theorem goal_le_Val (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : goal u s ≤ Val σ ρ u s :=
  (goal_iterate_mono hd σ ρ u s).ge_of_tendsto (tendsto_Val hd σ ρ u s) 0

private theorem Val_eq_Top (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) : Val σ ρ u s = Top σ ρ (Val σ ρ u) s := by
  have h1 := (tendsto_Val hd σ ρ u s).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ t, ((fun t => (Top σ ρ)^[t] (goal u) s) ∘ fun a => a + 1) t =
      Top σ ρ ((Top σ ρ)^[t] (goal u)) s := by
    intro t
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  rw [tendsto_congr h2]
  unfold Top ex
  refine tendsto_finsetSum _ fun e _ => Tendsto.const_mul _ (tendsto_finsetSum _ fun c _ =>
    Tendsto.const_mul _ (tendsto_Val hd σ ρ u _))

private theorem Val_eq_iterate (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (t : ℕ) (s : State N v) : Val σ ρ u s = (Top σ ρ)^[t] (Val σ ρ u) s := by
  have h : Top σ ρ (Val σ ρ u) = (Val σ ρ u : State N v → ℝ) :=
    funext fun s => (Val_eq_Top hd σ ρ u s).symm
  rw [Function.iterate_fixed h]

private theorem Val_anti (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) {u u' : ℝ}
    (hu : u ≤ u') (s : State N v) : Val σ ρ u' s ≤ Val σ ρ u s := by
  refine le_of_tendsto_of_tendsto' (tendsto_Val hd σ ρ u' s) (tendsto_Val hd σ ρ u s) fun t =>
    iterate_Top_mono hd σ ρ t (fun s => ?_) s
  unfold goal
  have h1 : u * N ≤ u' * N := by gcongr
  split_ifs with h2 h3
  · exact le_rfl
  · exact absurd (h1.trans h2) h3
  · exact zero_le_one
  · exact le_rfl

/-- The invasion probability is the average over the matchings of the eventual probabilities. -/
private theorem invasionProb_eq (hd : 0 < d) (ρ : unitInterval) (i : Fin N) (u : ℝ) :
    invasionProb d v ρ i u =
      (∑ σ : Matching N d, Val σ ρ u (initialState i : State N v)) /
        (Fintype.card (Matching N d) : ℝ) := by
  have h1 : ∀ t, finiteInvasionProb d v ρ i u t =
      (∑ σ : Matching N d, (Top σ ρ)^[t] (goal u) (initialState i : State N v)) /
        (Fintype.card (Matching N d) : ℝ) := fun t => finiteInvasionProb_eq hd ρ i u t
  have hm : Monotone fun t => finiteInvasionProb (N := N) d v ρ i u t := by
    intro a b hab
    simp only [h1]
    gcongr with σ
    exact goal_iterate_mono hd σ ρ u _ hab
  have hlim : Tendsto (fun t => finiteInvasionProb (N := N) d v ρ i u t) atTop
      (𝓝 ((∑ σ : Matching N d, Val σ ρ u (initialState i : State N v)) /
        (Fintype.card (Matching N d) : ℝ))) := by
    simp only [h1]
    exact (tendsto_finsetSum _ fun σ _ => tendsto_Val hd σ ρ u _).div_const _
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hm hlim.bddAbove_range) hlim

end Value

section StepFacts

variable {N d v : ℕ}

/-- The parasite `p` arrives at the host `j` when it uses the half-edge labelled `x`. -/
private def hits (σ : Matching N d) (s : State N v) (j : Fin N) (p : Particle N v) (x : Fin d) :
    Prop :=
  ((s.2 p).map fun i => (σ.1 (i, x)).1) = some j

private instance instDecidableHits (σ : Matching N d) (s : State N v) (j : Fin N)
    (p : Particle N v) : DecidablePred (hits σ s j p) :=
  fun x => inferInstanceAs (Decidable (((s.2 p).map fun i => (σ.1 (i, x)).1) = some j))

/-- The number of parasites arriving at `j`. -/
private def att (σ : Matching N d) (s : State N v) (j : Fin N) (e : Particle N v → Fin d) : ℕ :=
  cnt (hits σ s j) univ e

/-- The host `j` is newly infected. -/
private def fr (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d) (c : Fin N → Bool)
    (j : Fin N) : Bool :=
  !s.1 j && (decide (2 ≤ att σ s j e) || (decide (att σ s j e = 1) && c j))

private theorem step_fst (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) (j : Fin N) : (step σ s e c).1 j = (s.1 j || fr σ s e c j) := rfl

private theorem step_snd (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) (p : Particle N v) : (step σ s e c).2 p =
      if fr σ s e c p.1 then some p.1 else
        match (s.2 p).map (fun i => (σ.1 (i, e p)).1) with
        | none => none
        | some i => if s.1 i then some i else none := rfl

/-- The dead hosts. -/
private def Dead (s : State N v) : Finset (Fin N) := univ.filter fun i => s.1 i = true

/-- The dead hosts that still carry all their offspring. -/
private def Full (s : State N v) : Finset (Fin N) :=
  univ.filter fun i => s.1 i = true ∧ ∀ k, s.2 (i, k) = some i

private theorem mem_Dead {s : State N v} {i : Fin N} : i ∈ Dead s ↔ s.1 i = true := by
  simp [Dead]

private theorem mem_Full {s : State N v} {i : Fin N} :
    i ∈ Full s ↔ s.1 i = true ∧ ∀ k, s.2 (i, k) = some i := by
  simp [Full]

private theorem Full_subset_Dead (s : State N v) : Full s ⊆ Dead s := fun _ hi =>
  mem_Dead.2 (mem_Full.1 hi).1

/-- The newly infected hosts. -/
private def Fresh (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) : Finset (Fin N) := univ.filter fun j => fr σ s e c j = true

private theorem mem_Fresh {σ : Matching N d} {s : State N v} {e : Particle N v → Fin d}
    {c : Fin N → Bool} {j : Fin N} : j ∈ Fresh σ s e c ↔ fr σ s e c j = true := by
  simp [Fresh]

private theorem Fresh_subset_Full (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) : Fresh σ s e c ⊆ Full (step σ s e c) := by
  intro j hj
  rw [mem_Fresh] at hj
  rw [mem_Full, step_fst, hj, Bool.or_true]
  exact ⟨rfl, fun k => by rw [step_snd, ite_eq_left hj]⟩

private theorem Dead_step (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) : Dead (step σ s e c) = Dead s ∪ Fresh σ s e c := by
  ext j
  simp [mem_Dead, mem_Fresh, step_fst]

private theorem card_Dead_step (σ : Matching N d) (s : State N v) (e : Particle N v → Fin d)
    (c : Fin N → Bool) :
    (Dead (step σ s e c)).card = (Dead s).card + (Fresh σ s e c).card := by
  rw [Dead_step, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_Dead] at h1
  rw [mem_Fresh, fr, h1] at h2
  simp at h2

/-- Every living parasite was born. -/
private def Born (s : State N v) : Prop := ∀ p i, s.2 p = some i → s.1 p.1 = true

private theorem Born.step {s : State N v} (h : Born s) (σ : Matching N d)
    (e : Particle N v → Fin d) (c : Fin N → Bool) : Born (step σ s e c) := by
  intro p i hp
  rw [step_fst]
  rw [step_snd] at hp
  split_ifs at hp with h1
  · rw [h1, Bool.or_true]
  · cases hs : s.2 p with
    | none => rw [hs] at hp; simp at hp
    | some k => rw [h p k hs, Bool.true_or]

private theorem Born_initialState (i : Fin N) : Born (initialState i : State N v) := by
  intro p k hp
  simp only [initialState] at hp ⊢
  split_ifs at hp with h
  simpa using h

/-- The number of parasites at the host `j`. -/
private def load (s : State N v) (j : Fin N) : ℕ := (univ.filter fun p => s.2 p = some j).card

private theorem load_of_mem_Full {s : State N v} {i : Fin N} (hi : i ∈ Full s) : v ≤ load s i := by
  have h := (mem_Full.1 hi).2
  calc v = (univ.image fun k : Fin v => ((i, k) : Particle N v)).card := by
        rw [Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2]; simp
    _ ≤ _ := by
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨k, -, rfl⟩ := mem_image.1 hp
        simpa using h k

/-- A host hit by at least two parasites is dead afterwards and carries at least the arrivals or
its offspring. -/
private theorem load_step {s : State N v} (hs : Born s) (σ : Matching N d)
    (e : Particle N v → Fin d) (c : Fin N → Bool) {j : Fin N} (h2 : 2 ≤ att σ s j e) :
    (step σ s e c).1 j = true ∧ min v (att σ s j e) ≤ load (step σ s e c) j := by
  cases hj : s.1 j with
  | false =>
    have hf : fr σ s e c j = true := by simp [fr, hj, h2]
    have h3 := Fresh_subset_Full σ s e c (mem_Fresh.2 hf)
    exact ⟨(mem_Full.1 h3).1, (min_le_left _ _).trans (load_of_mem_Full h3)⟩
  | true =>
    refine ⟨by rw [step_fst, hj, Bool.true_or], (min_le_right _ _).trans ?_⟩
    refine Finset.card_le_card fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have hp' : ((s.2 p).map fun i => (σ.1 (i, e p)).1) = some j := hp
    have hb : fr σ s e c p.1 = false := by
      cases hsp : s.2 p with
      | none => rw [hsp] at hp'; simp at hp'
      | some k => simp [fr, hs p k hsp]
    rw [step_snd, hb, hp']
    simp [hj]

end StepFacts

section CoinExpectation

variable {N d v : ℕ}

private theorem ex_pw_one {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] {μ : ι → X → ℝ}
    (hμ : ∀ i, IsPW (μ i)) (i : ι) (f : X → ℝ) :
    ex (pw μ) (fun ω => f (ω i)) = ex (μ i) f := by
  rw [ex_pw_resample hμ i]
  simp only [Function.update_self]
  exact ex_const (isPW_pw hμ) _

private theorem ex_pw_two {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] {μ : ι → X → ℝ}
    (hμ : ∀ i, IsPW (μ i)) {i j : ι} (hij : i ≠ j) (f : X → X → ℝ) :
    ex (pw μ) (fun ω => f (ω i) (ω j)) = ex (μ i) fun x => ex (μ j) fun y => f x y := by
  rw [ex_pw_resample hμ i]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  rw [ex_pw_one hμ j fun y => ex (μ i) fun x => f x y, ex_comm]

private theorem ex_bw (ρ : unitInterval) (f : Bool → ℝ) :
    ex (bw ρ) f = ρ * f true + (1 - ρ) * f false := by
  simp [ex, bw]

/-- The probability that `j` is newly infected, given the movements. -/
private noncomputable def fp (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (e : Particle N v → Fin d) (j : Fin N) : ℝ :=
  if s.1 j = true then 0 else rt ρ (att σ s j e)

private theorem ex_bw_fr (ρ : unitInterval) (b : Bool) (n : ℕ) (w : ℝ) :
    ex (bw ρ) (fun x => if (!b && (decide (2 ≤ n) || (decide (n = 1) && x))) = true
      then w else 1) = 1 - (1 - w) * if b = true then 0 else rt ρ n := by
  rw [ex_bw]
  cases b with
  | true => simp
  | false =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [rt]
      ring
    · simp [rt, h]
      ring

private theorem ex_cw_prod (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (e : Particle N v → Fin d) (w : ℝ) :
    ex (cw (Fin N) ρ) (fun c => ∏ j, if fr σ s e c j = true then w else 1) =
      ∏ j, (1 - (1 - w) * fp σ ρ s e j) := by
  have h := ex_pw_prod (fun _ : Fin N => bw ρ) fun j x =>
    if (!s.1 j && (decide (2 ≤ att σ s j e) || (decide (att σ s j e = 1) && x))) = true
      then w else 1
  refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [ex_bw_fr]
  rfl

private theorem ex_cw_fr (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (e : Particle N v → Fin d) (j : Fin N) :
    ex (cw (Fin N) ρ) (fun c => if fr σ s e c j = true then (1 : ℝ) else 0) = fp σ ρ s e j := by
  have h := ex_pw_one (fun _ : Fin N => isPW_bw ρ) j fun x =>
    if (!s.1 j && (decide (2 ≤ att σ s j e) || (decide (att σ s j e = 1) && x))) = true
      then (1 : ℝ) else 0
  refine h.trans ?_
  have h2 := ex_bw_fr ρ (s.1 j) (att σ s j e) 0
  have h3 : ∀ x : Bool, (if (!s.1 j && (decide (2 ≤ att σ s j e) ||
      (decide (att σ s j e = 1) && x))) = true then (1 : ℝ) else 0) =
      1 - if (!s.1 j && (decide (2 ≤ att σ s j e) ||
      (decide (att σ s j e = 1) && x))) = true then (0 : ℝ) else 1 := fun x => by
    split_ifs <;> simp
  simp only [h3]
  rw [ex_sub, ex_const (isPW_bw ρ), h2]
  simp [fp]

private theorem ex_cw_fr_mul (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (e : Particle N v → Fin d) {j l : Fin N} (hjl : j ≠ l) :
    ex (cw (Fin N) ρ) (fun c => (if fr σ s e c j = true then (1 : ℝ) else 0) *
      if fr σ s e c l = true then 1 else 0) = fp σ ρ s e j * fp σ ρ s e l := by
  rw [← ex_cw_fr σ ρ s e j, ← ex_cw_fr σ ρ s e l]
  let g : Fin N → Bool → ℝ := fun j x =>
    if (!s.1 j && (decide (2 ≤ att σ s j e) || (decide (att σ s j e = 1) && x))) = true
      then (1 : ℝ) else 0
  have h := ex_pw_two (fun _ : Fin N => isPW_bw ρ) hjl fun x y => g j x * g l y
  have h1 := ex_pw_one (fun _ : Fin N => isPW_bw ρ) j (g j)
  have h2 := ex_pw_one (fun _ : Fin N => isPW_bw ρ) l (g l)
  refine h.trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) h1.symm h2.symm)
  simp only [ex_const_mul, ex_mul_const]

private theorem fp_mem (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (e : Particle N v → Fin d) (j : Fin N) : 0 ≤ fp σ ρ s e j ∧ fp σ ρ s e j ≤ 1 := by
  unfold fp
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨rt_nonneg ρ.2.1 _, rt_le_one ρ.2.2 _⟩

/-- The number of new infections is concentrated above a fixed fraction of its mean. -/
private theorem ex_fresh_lt_le (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    {δ μ θ : ℝ} (hδ : 0 < δ) (hμ0 : 0 < μ)
    (hμ : μ ≤ ∑ j, ex (ew (Particle N v) d) fun e => fp σ ρ s e j) (hθ : θ ≤ (1 - δ) * μ)
    (hδ1 : δ ≤ 1) :
    ex (ew (Particle N v) d) (fun e => ex (cw (Fin N) ρ) fun c =>
      if ((Fresh σ s e c).card : ℝ) < θ then 1 else 0) ≤ 1 / (δ ^ 2 * μ) := by
  have hE := isPW_ew (Particle N v) hd
  have hC := isPW_cw (Fin N) ρ
  set m : ℝ := ∑ j, ex (ew (Particle N v) d) fun e => fp σ ρ s e j with hm
  have hm0 : 0 < m := lt_of_lt_of_le hμ0 hμ
  let I : (Particle N v → Fin d) → (Fin N → Bool) → Fin N → ℝ := fun e c j =>
    if fr σ s e c j = true then 1 else 0
  have hX : ∀ e c, ((Fresh σ s e c).card : ℝ) = ∑ j, I e c j := by
    intro e c
    simp only [I, Fresh, Finset.sum_boole]
  -- first moment
  have h1 : ex (ew (Particle N v) d) (fun e => ex (cw (Fin N) ρ) fun c =>
      ((Fresh σ s e c).card : ℝ)) = m := by
    simp only [hX]
    have : ∀ e, ex (cw (Fin N) ρ) (fun c => ∑ j, I e c j) = ∑ j, fp σ ρ s e j := fun e => by
      rw [ex_sum]
      exact Finset.sum_congr rfl fun j _ => ex_cw_fr σ ρ s e j
    simp only [this]
    rw [ex_sum]
  -- second moment
  have h2 : ex (ew (Particle N v) d) (fun e => ex (cw (Fin N) ρ) fun c =>
      ((Fresh σ s e c).card : ℝ) ^ 2) ≤ m + m ^ 2 := by
    have e1 : ∀ e, ex (cw (Fin N) ρ) (fun c => ((Fresh σ s e c).card : ℝ) ^ 2) ≤
        ∑ j, fp σ ρ s e j + ∑ j, ∑ l ∈ univ.erase j, fp σ ρ s e j * fp σ ρ s e l := by
      intro e
      have : ∀ c, ((Fresh σ s e c).card : ℝ) ^ 2 =
          ∑ j, (I e c j + ∑ l ∈ univ.erase j, I e c j * I e c l) := by
        intro c
        rw [hX, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.add_sum_erase univ _ (mem_univ j)]
        congr 1
        simp only [I]; split_ifs <;> norm_num
      simp only [this]
      rw [ex_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ex_add, ex_sum]
      refine add_le_add (ex_cw_fr σ ρ s e j).le (Finset.sum_le_sum fun l hl => ?_)
      exact (ex_cw_fr_mul σ ρ s e (ne_of_mem_erase hl).symm).le
    refine (ex_mono hE e1).trans ?_
    rw [ex_add, ex_sum, ← hm, ex_sum]
    gcongr
    calc _ ≤ ∑ j, ∑ l, (ex (ew (Particle N v) d) fun e => fp σ ρ s e j) *
          ex (ew (Particle N v) d) fun e => fp σ ρ s e l := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [ex_sum]
          refine le_trans (Finset.sum_le_sum fun l hl => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j univ) fun l _ _ =>
              mul_nonneg (ex_nonneg hE fun e => (fp_mem σ ρ s e j).1)
                (ex_nonneg hE fun e => (fp_mem σ ρ s e l).1))
          unfold fp
          by_cases hj : s.1 j = true
          · simp [hj, ex]
          by_cases hl' : s.1 l = true
          · simp [hl', ex]
          simp only [ite_eq_right hj, ite_eq_right hl']
          have instLocalAuto3 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
          refine ex_cnt_mul_le (fun _ => isPW_ud) (hits σ s j) (hits σ s l) (fun p x h1 h2 => ?_)
            univ _ _ (rt_mono ρ.2.1 ρ.2.2) (rt_mono ρ.2.1 ρ.2.2)
          exact (ne_of_mem_erase hl) (Option.some.inj (h2.symm.trans h1))
      _ = m ^ 2 := by rw [hm, sq, Finset.sum_mul_sum]
  -- the second-moment bound
  have h3 : ∀ e c, (if ((Fresh σ s e c).card : ℝ) < θ then (1 : ℝ) else 0) ≤
      1 / (δ * m) ^ 2 * (((Fresh σ s e c).card : ℝ) ^ 2 - 2 * m * (Fresh σ s e c).card +
        m ^ 2) := by
    intro e c
    have e2 : ((Fresh σ s e c).card : ℝ) ^ 2 - 2 * m * (Fresh σ s e c).card + m ^ 2 =
        (m - (Fresh σ s e c).card) ^ 2 := by ring
    rw [e2]
    split_ifs with h
    · rw [div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]
      have h4 : (1 - δ) * μ ≤ (1 - δ) * m := by
        apply mul_le_mul_of_nonneg_left hμ; linarith
      have : δ * m ≤ m - (Fresh σ s e c).card := by linarith
      gcongr
    · positivity
  refine (ex_mono hE fun e => ex_mono hC fun c => h3 e c).trans ?_
  simp only [ex_const_mul, ex_add, ex_sub, ex_const hC, ex_const hE]
  rw [h1]
  calc _ ≤ 1 / (δ * m) ^ 2 * (m + m ^ 2 - 2 * m * m + m ^ 2) := by gcongr
    _ = 1 / (δ ^ 2 * m) := by field_simp; ring
    _ ≤ _ := by gcongr

end CoinExpectation

section GrowthMean

variable {N d v : ℕ}

private theorem pr_hits (σ : Matching N d) (s : State N v) (j : Fin N) {p : Particle N v}
    {i : Fin N} (hp : s.2 p = some i) :
    pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) p = (ed σ {i} {j} : ℝ) / d := by
  have h : (univ.filter (hits σ s j p)) = univ.filter fun x => (σ.1 (i, x)).1 = j := by
    ext x; simp [hits, hp]
  unfold pr
  rw [ex_ud, Fintype.card_fin, ed_single, Finset.sum_boole, h]

private theorem pr_hits_none (σ : Matching N d) (s : State N v) (j : Fin N) {p : Particle N v}
    (hp : s.2 p = none) :
    pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) p = 0 := by
  unfold pr
  rw [ex_ud, Finset.sum_eq_zero, zero_div]
  intro x _
  rw [ite_eq_right]
  simp [hits, hp]

/-- A family of small terms has a subfamily with a prescribed approximate sum. -/
private theorem exists_sum_between {κ : Type*} (T : Finset κ) (f : κ → ℝ) {τ : ℝ}
    (hf : ∀ p ∈ T, f p ≤ τ / 2) (h : τ / 2 ≤ ∑ p ∈ T, f p) (hτ : 0 < τ) :
    ∃ S ⊆ T, τ / 2 ≤ ∑ p ∈ S, f p ∧ ∑ p ∈ S, f p ≤ τ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty] at h; linarith
  | insert p T hp ih =>
    by_cases h1 : τ / 2 ≤ ∑ p ∈ T, f p
    · obtain ⟨S, hS, h2⟩ := ih (fun q hq => hf q (mem_insert_of_mem hq)) h1
      exact ⟨S, hS.trans (subset_insert _ _), h2⟩
    · refine ⟨insert p T, subset_rfl, h, ?_⟩
      rw [Finset.sum_insert hp]
      have := hf p (mem_insert_self _ _)
      linarith

/-- The infection probability of a living host reached from the set `F` of full hosts. -/
private theorem ex_fp_ge (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (s : State N v)
    (F : Finset (Fin N)) (hF : F ⊆ Full s) {q v' : ℕ} (hq : ∀ i j, ed σ {i} {j} ≤ q)
    (hv' : v' ≤ v) (hv0 : 0 < v') {τ θ m : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8)
    (hqd : (q : ℝ) / d ≤ τ / 16) (hqv : (q : ℝ) / v' ≤ τ)
    (hm : m = (v' : ℝ) ^ 2 / (2 * d) + ρ * v') (hθ : θ * m ≤ τ ^ 2 / 16) {j : Fin N}
    (hj : s.1 j = false) (hjF : (ed σ F {j} : ℝ) ≤ θ * d) :
    (1 - 2 * τ) * m / d * ed σ F {j} ≤ ex (ew (Particle N v) d) fun e => fp σ ρ s e j := by
  have instLocalAuto4 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv0' : (0 : ℝ) < v' := by exact_mod_cast hv0
  have hρ0 : (0 : ℝ) ≤ ρ := ρ.2.1
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hμ : ∀ i : Particle N v, IsPW ((fun _ : Particle N v => ud (Fin d)) i) := fun _ => isPW_ud
  obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin v))) (n := v') (by simpa using hv')
  set S : Finset (Particle N v) := F ×ˢ W with hS
  set P : Particle N v → ℝ := pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) with hP
  have hPS : ∀ p ∈ S, P p = (ed σ {p.1} {j} : ℝ) / d := fun p hp =>
    pr_hits σ s j ((mem_Full.1 (hF (mem_product.1 hp).1)).2 p.2)
  have hPq : ∀ p ∈ S, P p ≤ q / d := fun p hp => by
    rw [hPS p hp]; gcongr; exact hq _ _
  have hP0 : ∀ p, 0 ≤ P p := fun p => pr_nonneg hμ _ p
  set a : ℝ := (ed σ F {j} : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hsum : ∑ p ∈ S, P p = v' * a / d := by
    rw [Finset.sum_congr rfl hPS, hS, Finset.sum_product]
    simp only [Finset.sum_const, hW, nsmul_eq_mul]
    rw [ha, ed_sum_left, ← Finset.mul_sum, ← Finset.sum_div]
    push_cast; ring
  have hge : ∀ S' ⊆ S, ∀ l : ℝ, ∑ p ∈ S', P p = l →
      (l ^ 2 - q / d * l) / 2 - l ^ 3 / 3 + ρ * (l - l ^ 2) ≤
        ex (ew (Particle N v) d) fun e => fp σ ρ s e j := by
    intro S' hS' l hl
    have h1 := ex_rt_ge (hits σ s j) hμ hρ0 S' hl (q := q / d * l) (by
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hPq p (hS' hp)) (hP0 p))
    refine h1.trans (ex_mono (isPW_ew _ hd) fun e => ?_)
    unfold fp
    rw [hj, ite_eq_right (by simp)]
    exact rt_mono hρ0 ρ.2.2 (cnt_mono_set _ (subset_univ _) e)
  rcases Nat.eq_zero_or_pos (ed σ F {j}) with h0 | h0
  · have : a = 0 := by rw [ha, h0]; simp
    rw [this, mul_zero]
    exact ex_nonneg (isPW_ew _ hd) fun e => (fp_mem σ ρ s e j).1
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast h0
  rcases le_total (v' * a / d) (τ / 2) with hl | hl
  · -- few arrivals
    refine le_trans ?_ (hge S subset_rfl _ hsum)
    set l : ℝ := v' * a / d with hldef
    have hl0 : 0 ≤ l := by positivity
    have hlτ : l ≤ τ := by linarith
    have e1 : v' / d * l ≤ l ^ 2 := by
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ hl0
      rw [hldef]; gcongr; nlinarith
    have e2 : q / d * l ≤ τ * l ^ 2 := by
      calc (q : ℝ) / d * l = q / v' * (v' / d * l) := by field_simp
        _ ≤ τ * l ^ 2 := by gcongr
    have e3 : l ^ 3 ≤ τ * l ^ 2 := by
      calc l ^ 3 = l * l ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e4 : ρ * l ^ 2 ≤ ρ * (τ * l) := by
      gcongr
      calc l ^ 2 = l * l := by ring
        _ ≤ _ := by gcongr
    have e5 : (1 - 2 * τ) * m / d * a = (1 - 2 * τ) * (v' / d * l / 2 + ρ * l) := by
      rw [hm, hldef]; field_simp
    rw [e5]
    have h2 : 0 ≤ 1 - 2 * τ := by linarith
    have h3 : 0 ≤ (ρ : ℝ) * l := by positivity
    calc _ ≤ (1 - 2 * τ) * (l ^ 2 / 2 + ρ * l) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg l]
  · -- many arrivals
    obtain ⟨S', hS', h1, h2⟩ := exists_sum_between S P
      (fun p hp => (hPq p hp).trans (hqd.trans (by linarith))) (by rw [hsum]; exact hl) hτ0
    refine le_trans ?_ (hge S' hS' _ rfl)
    set l : ℝ := ∑ p ∈ S', P p with hldef
    have hl0 : 0 ≤ l := by linarith
    have e1 : (1 - 2 * τ) * m / d * a ≤ τ ^ 2 / 16 := by
      calc (1 - 2 * τ) * m / d * a ≤ 1 * m / d * (θ * d) := by gcongr; linarith
        _ = θ * m := by field_simp
        _ ≤ _ := hθ
    refine e1.trans ?_
    have e2 : q / d * l ≤ τ / 16 * τ := by gcongr
    have e3 : l ^ 3 ≤ τ * l ^ 2 := by
      calc l ^ 3 = l * l ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e4 : 0 ≤ (ρ : ℝ) * (l - l ^ 2) := by
      apply mul_nonneg hρ0
      nlinarith
    have e5 : τ ^ 2 / 4 ≤ l ^ 2 := by
      calc τ ^ 2 / 4 = (τ / 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e6 : τ * l ^ 2 ≤ 1 / 8 * l ^ 2 := by gcongr
    nlinarith

/-- The mean number of new infections. -/
private theorem sum_fp_ge (hd : 0 < d) {σ : Matching N d} {ε η : ℝ} (hσ : Sparse σ ε η)
    (hε : 0 < ε) (ρ : unitInterval) (s : State N v)
    (F : Finset (Fin N)) (hF : F ⊆ Full s) {q v' : ℕ} (hq : ∀ i j, ed σ {i} {j} ≤ q)
    (hv' : v' ≤ v) (hv0 : 0 < v') {τ θ m : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8)
    (hqd : (q : ℝ) / d ≤ τ / 16) (hqv : (q : ℝ) / v' ≤ τ)
    (hm : m = (v' : ℝ) ^ 2 / (2 * d) + ρ * v') (hθ : θ * m ≤ τ ^ 2 / 16) (hεθ : 4 * ε ≤ θ)
    (hD : 2 * ((Dead s).card : ℝ) ≤ η * N) :
    (1 - 2 * τ) * m * (F.card - 2 * ε * (Dead s).card) ≤
      ∑ j, ex (ew (Particle N v) d) fun e => fp σ ρ s e j := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ0 : (0 : ℝ) ≤ ρ := ρ.2.1
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hθ0 : 0 < θ := by linarith
  set D := Dead s with hDdef
  have hFD : F ⊆ D := hF.trans (Full_subset_Dead s)
  set J : Finset (Fin N) := univ.filter fun j => θ * d < ed σ {j} D with hJ
  have hJc : (J.card : ℝ) ≤ D.card := by
    refine (hσ.card_le hd hε hεθ D J hD fun j hj => (mem_filter.1 hj).2).trans ?_
    have : 2 * ε / θ ≤ 1 := by rw [div_le_one hθ0]; linarith
    calc 2 * ε / θ * (D.card : ℝ) ≤ 1 * D.card := by gcongr
      _ = _ := one_mul _
  have hDJ : ((D ∪ J).card : ℝ) ≤ 2 * D.card := by
    have : ((D ∪ J).card : ℝ) ≤ D.card + J.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have h1 : (ed σ F (D ∪ J) : ℝ) ≤ ε * d * (2 * D.card) := by
    have h2 := hσ (D ∪ J) (hDJ.trans hD)
    have h3 : (ed σ F (D ∪ J) : ℝ) ≤ ed σ (D ∪ J) (D ∪ J) := by
      exact_mod_cast ed_mono σ (hFD.trans subset_union_left) subset_rfl
    exact h3.trans (h2.trans (by gcongr))
  have h2 : (F.card : ℝ) * d - ε * d * (2 * D.card) ≤ ed σ F (D ∪ J)ᶜ := by
    have : (ed σ F (D ∪ J) : ℝ) + ed σ F (D ∪ J)ᶜ = F.card * d := by
      exact_mod_cast ed_add_compl σ F (D ∪ J)
    linarith
  have hτ2 : 0 ≤ 1 - 2 * τ := by linarith
  calc (1 - 2 * τ) * m * (F.card - 2 * ε * D.card) =
        (1 - 2 * τ) * m / d * (F.card * d - ε * d * (2 * D.card)) := by field_simp
    _ ≤ (1 - 2 * τ) * m / d * ed σ F (D ∪ J)ᶜ := by gcongr
    _ = ∑ j ∈ (D ∪ J)ᶜ, (1 - 2 * τ) * m / d * ed σ F {j} := by
        rw [ed_sum_right, ← Finset.mul_sum]; push_cast; rfl
    _ ≤ ∑ j ∈ (D ∪ J)ᶜ, ex (ew (Particle N v) d) fun e => fp σ ρ s e j := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [mem_compl, mem_union, not_or] at hj
        refine ex_fp_ge hd σ ρ s F hF hq hv' hv0 hτ0 hτ1 hqd hqv hm hθ ?_ ?_
        · have := hj.1
          rw [hDdef, mem_Dead] at this
          simpa using this
        · have h3 : (ed σ {j} D : ℝ) ≤ θ * d := by
            by_contra hc
            push Not at hc
            exact hj.2 (mem_filter.2 ⟨mem_univ _, hc⟩)
          refine le_trans ?_ h3
          rw [ed_comm σ {j} D]
          exact_mod_cast ed_mono σ hFD subset_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        ex_nonneg (isPW_ew _ hd) fun e => (fp_mem σ ρ s e j).1

end GrowthMean

section Finish

variable {N d v : ℕ}

/-- A lower bound for the value from a lower bound after one good generation. -/
private theorem Val_ge_of_step (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval) (u : ℝ)
    (s : State N v) {Bad : (Particle N v → Fin d) → (Fin N → Bool) → Prop}
    [∀ e c, Decidable (Bad e c)] {B P : ℝ} (hB : B ≤ 1)
    (h : ∀ e c, ¬ Bad e c → B ≤ Val σ ρ u (step σ s e c))
    (hP : ex (ew (Particle N v) d) (fun e => ex (cw (Fin N) ρ) fun c =>
      if Bad e c then 1 else 0) ≤ P) : B - P ≤ Val σ ρ u s := by
  have hE := isPW_ew (Particle N v) hd
  have hC := isPW_cw (Fin N) ρ
  rw [Val_eq_Top hd]
  have h1 : ∀ e c, B - (if Bad e c then 1 else 0) ≤ Val σ ρ u (step σ s e c) := by
    intro e c
    split_ifs with hb
    · have := (Val_mem hd σ ρ u (step σ s e c)).1
      linarith
    · simpa using h e c hb
  refine le_trans ?_ (ex_mono hE fun e => ex_mono hC fun c => h1 e c)
  simp only [ex_sub, ex_const hC, ex_const hE]
  linarith

/-- The dead hosts carrying at least `b` parasites. -/
private noncomputable def Loaded (s : State N v) (b : ℝ) : Finset (Fin N) :=
  univ.filter fun j => s.1 j = true ∧ b ≤ load s j

private theorem mem_Loaded {s : State N v} {b : ℝ} {j : Fin N} :
    j ∈ Loaded s b ↔ s.1 j = true ∧ b ≤ load s j := by
  simp [Loaded]

private theorem sum_pr_ge (σ : Matching N d) (s : State N v) {b : ℝ} (j : Fin N) :
    b * ed σ {j} (Loaded s b) / d ≤
      ∑ p, pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) p := by
  have h1 : ∀ p, pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) p =
      ∑ i, if s.2 p = some i then (ed σ {i} {j} : ℝ) / d else 0 := by
    intro p
    cases hp : s.2 p with
    | none => rw [pr_hits_none σ s j hp]; simp
    | some i => rw [pr_hits σ s j hp]; simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i, (∑ p : Particle N v, if s.2 p = some i then (ed σ {i} {j} : ℝ) / d else 0) =
      load s i * ((ed σ {i} {j} : ℝ) / d) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, load]
  simp only [h2]
  calc b * ed σ {j} (Loaded s b) / d = ∑ i ∈ Loaded s b, b * ((ed σ {i} {j} : ℝ) / d) := by
        rw [ed_comm, ed_sum_left, ← Finset.mul_sum, ← Finset.sum_div]; push_cast; ring
    _ ≤ ∑ i ∈ Loaded s b, load s i * ((ed σ {i} {j} : ℝ) / d) := by
        refine Finset.sum_le_sum fun i hi => ?_
        gcongr
        exact (mem_Loaded.1 hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity

/-- Probability that some host in `T` fails to be loaded after one step is `≤ N * exp (-b)`. -/
private theorem ex_not_loaded_le (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval)
    {s : State N v} (hs : Born s) (T : Finset (Fin N)) {b : ℝ} (hb2 : 2 ≤ b) (hbv : b ≤ v)
    (hT : ∀ j ∈ T, 4 * b ≤ ∑ p, pr (fun _ : Particle N v => ud (Fin d)) (hits σ s j) p) :
    ex (ew (Particle N v) d) (fun e => ex (cw (Fin N) ρ) fun c =>
      if ¬ T ⊆ Loaded (step σ s e c) b then 1 else 0) ≤ N * Real.exp (-b) := by
  have instLocalAuto5 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hE := isPW_ew (Particle N v) hd
  have hC := isPW_cw (Fin N) ρ
  have h1 : ∀ e c, (if ¬ T ⊆ Loaded (step σ s e c) b then (1 : ℝ) else 0) ≤
      ∑ j ∈ T, if (att σ s j e : ℝ) < b then 1 else 0 := by
    intro e c
    by_cases h : T ⊆ Loaded (step σ s e c) b
    · rw [ite_eq_right (not_not.2 h)]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    · rw [ite_eq_left h]
      obtain ⟨j, hj, hjn⟩ := Finset.not_subset.1 h
      have h2 : (att σ s j e : ℝ) < b := by
        by_contra hc
        push Not at hc
        have h3 : 2 ≤ att σ s j e := by exact_mod_cast hb2.trans hc
        obtain ⟨h4, h5⟩ := load_step hs σ e c h3
        refine hjn (mem_Loaded.2 ⟨h4, le_trans ?_ (Nat.cast_le.2 h5)⟩)
        push_cast
        exact le_min hbv hc
      calc (1 : ℝ) = if (att σ s j e : ℝ) < b then 1 else 0 := by rw [ite_eq_left h2]
        _ ≤ _ := Finset.single_le_sum (f := fun j => if (att σ s j e : ℝ) < b then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) hj
  refine (ex_mono hE fun e => ex_mono hC fun c => h1 e c).trans ?_
  simp only [ex_const hC]
  rw [ex_sum]
  calc _ ≤ ∑ _j ∈ T, Real.exp (-b) := Finset.sum_le_sum fun j hj =>
        ex_cnt_lt_le (hits σ s j) (fun _ => isPW_ud) univ (hT j hj)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        simpa using Finset.card_le_univ T

private theorem Val_one_of_all_dead (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval)
    (s : State N v) (h : ∀ j, s.1 j = true) : 1 ≤ Val σ ρ 1 s := by
  refine le_trans ?_ (goal_le_Val hd σ ρ 1 s)
  have : cumulativeInfections s = N := by simp [cumulativeInfections, h]
  unfold goal
  rw [this, one_mul, ite_eq_left le_rfl]

/-- If all but few hosts are loaded, then all hosts are infected with high probability. -/
private theorem Val_ge_of_loaded (hd : 0 < d) {σ : Matching N d} {ε η : ℝ} (hσ : Sparse σ ε η)
    (hε : 0 < ε) (hε1 : 8 * ε ≤ 1) (ρ : unitInterval) (t : ℕ) :
    ∀ (s : State N v) (b : ℝ), Born s → 2 * 8 ^ t ≤ b → b ≤ v →
      2 * ((Loaded s b)ᶜ.card : ℝ) ≤ η * N → (4 * ε) ^ t * ((Loaded s b)ᶜ.card : ℝ) < 1 →
      1 - t * (N * Real.exp (-(b / 8 ^ t))) ≤ Val σ ρ 1 s := by
  classical
  induction t with
  | zero =>
    intro s b _ _ _ _ h
    rw [pow_zero, one_mul] at h
    have h0 : (Loaded s b)ᶜ = ∅ := by
      rw [← Finset.card_eq_zero]
      have : (Loaded s b)ᶜ.card < 1 := by exact_mod_cast h
      omega
    rw [Finset.compl_eq_empty_iff] at h0
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact Val_one_of_all_dead hd σ ρ s fun j =>
      (mem_Loaded.1 (h0 ▸ mem_univ j : j ∈ Loaded s b)).1
  | succ t ih =>
    intro s b hs hb2 hbv hU hUt
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h8 : (1 : ℝ) ≤ 8 ^ t := one_le_pow₀ (by norm_num)
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb2
    set U := (Loaded s b)ᶜ with hUdef
    set J : Finset (Fin N) := univ.filter fun j => 1 / 2 * (d : ℝ) < ed σ {j} U with hJ
    have hJc : (J.card : ℝ) ≤ 4 * ε * U.card := by
      have := hσ.card_le hd hε (by linarith : 4 * ε ≤ 1 / 2) U J hU fun j hj => (mem_filter.1 hj).2
      calc (J.card : ℝ) ≤ 2 * ε / (1 / 2) * U.card := this
        _ = _ := by ring
    have hb8 : b / 8 ^ (t + 1) = b / 8 / 8 ^ t := by rw [pow_succ]; field_simp
    have hbig : 2 * 8 ^ t ≤ b / 8 := by rw [pow_succ] at hb2; linarith
    set X : ℝ := N * Real.exp (-(b / 8 ^ (t + 1))) with hX
    have hX0 : 0 ≤ X := by positivity
    have h1 := Val_ge_of_step hd σ ρ 1 s (B := 1 - t * X) (P := X)
      (Bad := fun e c => ¬ Jᶜ ⊆ Loaded (step σ s e c) (b / 8)) (by
        have : 0 ≤ (t : ℝ) * X := by positivity
        linarith) (fun e c hg => by
        rw [not_not] at hg
        have h2 : (Loaded (step σ s e c) (b / 8))ᶜ ⊆ J := by
          intro j hj
          rw [mem_compl] at hj
          by_contra hc
          exact hj (hg (mem_compl.2 hc))
        have h3 : ((Loaded (step σ s e c) (b / 8))ᶜ.card : ℝ) ≤ 4 * ε * U.card :=
          le_trans (Nat.cast_le.2 (Finset.card_le_card h2)) hJc
        have hU0 : (0 : ℝ) ≤ U.card := by positivity
        have h4 := ih (step σ s e c) (b / 8) (hs.step σ e c) hbig (by linarith) (by nlinarith) (by
          calc (4 * ε) ^ t * ((Loaded (step σ s e c) (b / 8))ᶜ.card : ℝ) ≤
                (4 * ε) ^ t * (4 * ε * U.card) := by gcongr
            _ = (4 * ε) ^ (t + 1) * U.card := by ring
            _ < 1 := hUt)
        rw [← hb8] at h4
        exact h4) (by
        refine (ex_not_loaded_le hd σ ρ hs Jᶜ (b := b / 8) (by linarith) (by linarith)
          fun j hj => ?_).trans ?_
        · refine le_trans ?_ (sum_pr_ge σ s (b := b) j)
          have h2 : (ed σ {j} U : ℝ) ≤ 1 / 2 * d := by
            by_contra hc
            push Not at hc
            exact (mem_compl.1 hj) (mem_filter.2 ⟨mem_univ _, hc⟩)
          have h3 : (ed σ {j} (Loaded s b) : ℝ) + ed σ {j} U = d := by
            have := ed_add_compl σ {j} (Loaded s b)
            rw [card_singleton, one_mul] at this
            exact_mod_cast this
          rw [le_div_iff₀ hd']
          nlinarith
        · rw [hX]
          gcongr
          rw [pow_succ]
          linarith)
    refine le_trans (le_of_eq ?_) h1
    push_cast; ring

/-- A positive density of full hosts infects everybody with high probability. -/
private theorem Val_ge_of_dense (hd : 0 < d) {σ : Matching N d} {ε η γ' : ℝ}
    (hσ : Sparse σ ε η) (hε : 0 < ε) (hε1 : 8 * ε ≤ 1) (ρ : unitInterval) (s : State N v)
    (hs : Born s) (hγ1 : γ' ≤ 1)
    (hmix : ∀ J : Finset (Fin N), (∀ j ∈ J, (ed σ {j} (Full s) : ℝ) < γ' * d) →
      (J.card : ℝ) ≤ η / 2 * N) (t : ℕ) (ht : (4 * ε) ^ t * N < 1)
    (hv : 2 * 8 ^ t ≤ γ' * v / 4) :
    1 - (t + 1) * (N * Real.exp (-(γ' * v / 4 / 8 ^ t))) ≤ Val σ ρ 1 s := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h8 : (1 : ℝ) ≤ 8 ^ t := one_le_pow₀ (by norm_num)
  have hv0 : (0 : ℝ) ≤ v := by positivity
  set b := γ' * v / 4 with hb
  have hbv : b ≤ v := by rw [hb]; nlinarith
  set J : Finset (Fin N) := univ.filter fun j => (ed σ {j} (Full s) : ℝ) < γ' * d with hJ
  have hJc := hmix J fun j hj => (mem_filter.1 hj).2
  set X : ℝ := N * Real.exp (-(b / 8 ^ t)) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 := Val_ge_of_step hd σ ρ 1 s (B := 1 - t * X) (P := X)
    (Bad := fun e c => ¬ Jᶜ ⊆ Loaded (step σ s e c) b) (by
      have : 0 ≤ (t : ℝ) * X := by positivity
      linarith) (fun e c hg => by
      rw [not_not] at hg
      have h2 : (Loaded (step σ s e c) b)ᶜ ⊆ J := by
        intro j hj
        rw [mem_compl] at hj
        by_contra hc
        exact hj (hg (mem_compl.2 hc))
      have h3 : ((Loaded (step σ s e c) b)ᶜ.card : ℝ) ≤ η / 2 * N :=
        le_trans (Nat.cast_le.2 (Finset.card_le_card h2)) hJc
      have h4 : ((Loaded (step σ s e c) b)ᶜ.card : ℝ) ≤ N := by
        have := Finset.card_le_univ (Loaded (step σ s e c) b)ᶜ
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      refine Val_ge_of_loaded hd hσ hε hε1 ρ t (step σ s e c) b (hs.step σ e c) hv hbv
        (by linarith) (lt_of_le_of_lt ?_ ht)
      gcongr) (by
      refine (ex_not_loaded_le hd σ ρ hs Jᶜ (b := b) (by linarith) hbv fun j hj => ?_).trans ?_
      · refine le_trans ?_ (sum_pr_ge σ s (b := v) j)
        have h2 : γ' * d ≤ ed σ {j} (Full s) := by
          by_contra hc
          push Not at hc
          exact (mem_compl.1 hj) (mem_filter.2 ⟨mem_univ _, hc⟩)
        have h3 : (ed σ {j} (Full s) : ℝ) ≤ ed σ {j} (Loaded s v) := by
          refine Nat.cast_le.2 (ed_mono σ subset_rfl fun i hi => ?_)
          exact mem_Loaded.2 ⟨(mem_Full.1 hi).1, Nat.cast_le.2 (load_of_mem_Full hi)⟩
        rw [le_div_iff₀ hd', hb]
        calc 4 * (γ' * v / 4) * d = v * (γ' * d) := by ring
          _ ≤ _ := by gcongr; exact h2.trans h3
      · rw [hX]
        gcongr
        exact div_le_self (by linarith) h8)
  refine le_trans (le_of_eq ?_) h1
  ring

end Finish

section Growth

variable {N d v : ℕ}

/-- The full hosts multiply until a positive density of hosts is dead. -/
private theorem Val_ge_growth (hd : 0 < d) {σ : Matching N d} {ε η : ℝ} (hσ : Sparse σ ε η)
    (hε : 0 < ε) (ρ : unitInterval) {q v' : ℕ} (hq : ∀ i j, ed σ {i} {j} ≤ q)
    (hv' : v' ≤ v) (hv0 : 0 < v') {τ θ m : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8)
    (hqd : (q : ℝ) / d ≤ τ / 16) (hqv : (q : ℝ) / v' ≤ τ)
    (hm : m = (v' : ℝ) ^ 2 / (2 * d) + ρ * v') (hθ : θ * m ≤ τ ^ 2 / 16) (hεθ : 4 * ε ≤ θ)
    {K l δ C err L : ℝ} (hl : 1 < l) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : L ≤ (1 - 2 * τ) * m * (1 - 2 * ε * K)) (hL0 : 0 < L)
    (hgrow : l ≤ (1 - δ) * L) (hK : K / l + 1 ≤ K) (hK0 : 0 < K) (hC0 : 0 ≤ C)
    (hC : 1 / (δ ^ 2 * L) ≤ C * (1 - 1 / l)) (herr : 0 ≤ err)
    (hfin : ∀ s : State N v, Born s → η * N < 2 * ((Dead s).card : ℝ) →
      ((Dead s).card : ℝ) ≤ K * (Full s).card → 1 - err ≤ Val σ ρ 1 s) :
    ∀ (n : ℕ) (s : State N v), N - (Dead s).card = n → Born s → 0 < (Full s).card →
      ((Dead s).card : ℝ) ≤ K * (Full s).card →
        1 - C / (Full s).card - err ≤ Val σ ρ 1 s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hF hDK
    have hF' : (0 : ℝ) < (Full s).card := by exact_mod_cast hF
    have hCF : 0 ≤ C / (Full s).card := by positivity
    by_cases hbig : η * N < 2 * ((Dead s).card : ℝ)
    · have := hfin s hs hbig hDK
      linarith
    push Not at hbig
    have hm0 : 0 ≤ m := by
      rw [hm]
      have := ρ.2.1
      positivity
    have hτm : 0 ≤ (1 - 2 * τ) * m := mul_nonneg (by linarith) hm0
    have h1 : L * (Full s).card ≤ ∑ j, ex (ew (Particle N v) d) fun e => fp σ ρ s e j := by
      refine le_trans ?_ (sum_fp_ge hd hσ hε ρ s (Full s) subset_rfl hq hv' hv0 hτ0 hτ1 hqd hqv hm
        hθ hεθ hbig)
      calc L * (Full s).card ≤ (1 - 2 * τ) * m * (1 - 2 * ε * K) * (Full s).card := by gcongr
        _ = (1 - 2 * τ) * m * ((Full s).card - 2 * ε * (K * (Full s).card)) := by ring
        _ ≤ _ := by gcongr
    have h2 := ex_fresh_lt_le hd σ ρ s hδ0 (by positivity) h1
      (θ := l * (Full s).card) (by
        calc l * (Full s).card ≤ (1 - δ) * L * (Full s).card := by gcongr
          _ = _ := by ring) hδ1
    have hl0 : 0 < l := by linarith
    have hCl : 0 ≤ C / (l * (Full s).card) := by positivity
    have h3 := Val_ge_of_step hd σ ρ 1 s (B := 1 - C / (l * (Full s).card) - err)
      (Bad := fun e c => ((Fresh σ s e c).card : ℝ) < l * (Full s).card) (by linarith)
      (fun e c hg => by
        push Not at hg
        have g1 : (Full s).card < (Fresh σ s e c).card := by
          have : ((Full s).card : ℝ) < (Fresh σ s e c).card := by nlinarith
          exact_mod_cast this
        have g2 : (Fresh σ s e c).card ≤ (Full (step σ s e c)).card :=
          card_le_card (Fresh_subset_Full σ s e c)
        have g2' : ((Fresh σ s e c).card : ℝ) ≤ (Full (step σ s e c)).card := by exact_mod_cast g2
        have g3 := card_Dead_step σ s e c
        have g4 : (Dead (step σ s e c)).card ≤ N := by
          simpa using Finset.card_le_univ (Dead (step σ s e c))
        have g5 : ((Dead (step σ s e c)).card : ℝ) ≤ K * (Full (step σ s e c)).card := by
          rw [g3]
          push_cast
          calc ((Dead s).card : ℝ) + (Fresh σ s e c).card ≤
                K * ((Fresh σ s e c).card / l) + (Fresh σ s e c).card := by
                gcongr
                refine hDK.trans ?_
                gcongr
                rw [le_div_iff₀ hl0]
                linarith
            _ = (K / l + 1) * (Fresh σ s e c).card := by ring
            _ ≤ K * (Fresh σ s e c).card := by gcongr
            _ ≤ _ := by gcongr
        have g6 := ih (N - (Dead (step σ s e c)).card) (by omega) (step σ s e c) rfl
          (hs.step σ e c) (by omega) g5
        have g7 : C / (Full (step σ s e c)).card ≤ C / (l * (Full s).card) := by
          gcongr
          exact hg.trans g2'
        linarith) h2
    have h4 : C / (l * (Full s).card) + 1 / (δ ^ 2 * (L * (Full s).card)) ≤
        C / (Full s).card := by
      have e1 : C / (l * (Full s).card) + 1 / (δ ^ 2 * (L * (Full s).card)) =
          (C / l + 1 / (δ ^ 2 * L)) / (Full s).card := by field_simp
      rw [e1]
      gcongr
      have e2 : C * (1 - 1 / l) = C - C / l := by ring
      linarith
    linarith

end Growth

section Iterates

/-- The generating function of the Poisson law with mean `m`. -/
private noncomputable def pgen (m s : ℝ) : ℝ := Real.exp (-(m * (1 - s)))

private theorem pgf_poisson (m : ℝ≥0) (s : ℝ) :
    MathlibExt.Probability.pgf id (poissonMeasure m) s = pgen m s := by
  rw [MathlibExt.Biology.PopulationGenetics.Haldane.pgf_poissonMeasure, pgen]
  congr 1
  ring

private theorem pgen_mem {m : ℝ} (hm : 0 ≤ m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pgen m s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [pgen, Real.exp_le_one_iff]
  have := mul_nonneg hm (sub_nonneg.2 hs.2)
  linarith

private theorem iterate_pgen_mem {m : ℝ} (hm : 0 ≤ m) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (pgen m)^[n] s ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (pgen_mem hm hs)

private theorem pgen_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (pgen m) := by
  intro a b hab
  unfold pgen
  gcongr

private theorem continuous_pgen (m : ℝ) : Continuous (pgen m) := by
  unfold pgen
  fun_prop

private theorem iterate_pgf_eq (m : ℝ≥0) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (MathlibExt.Probability.pgf id (poissonMeasure m))^[n] s = (pgen m)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pgf_poisson m s]
    exact ih (pgen_mem m.2 hs)

/-- The extinction probability is the limit of the iterates at `0`. -/
private theorem tendsto_iterate_pgen_zero (m : ℝ≥0) :
    Tendsto (fun n => (pgen m)^[n] 0) atTop
      (𝓝 (MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m))) := by
  have h := MathlibExt.Probability.GaltonWatson.tendsto_law_real_zero (poissonMeasure m)
  refine h.congr fun n => ?_
  rw [MathlibExt.Probability.GaltonWatson.law_real_zero,
    iterate_pgf_eq m n ⟨le_rfl, zero_le_one⟩]

private theorem extinctionProb_mem (m : ℝ≥0) :
    MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m) ∈
      Set.Icc (0 : ℝ) 1 :=
  (MathlibExt.Probability.GaltonWatson.isLeast_extinctionProb (poissonMeasure m)).1.1

private theorem extinctionProb_fixed (m : ℝ≥0) :
    pgen m (MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m)) =
      MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m) := by
  rw [← pgf_poisson m]
  exact (MathlibExt.Probability.GaltonWatson.isLeast_extinctionProb (poissonMeasure m)).1.2

private theorem extinctionProb_eq_one {m : ℝ≥0} (hm : m ≤ 1) :
    MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m) = 1 := by
  have h1 : poissonMeasure m {1} ≠ 1 := by
    intro h
    have h2 : (poissonMeasure m).real {1} = 1 := by rw [measureReal_def, h, ENNReal.toReal_one]
    rw [poissonMeasure_real_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Real.exp_neg, inv_mul_eq_div, div_eq_one_iff_eq (Real.exp_pos _).ne'] at h2
    linarith [Real.add_one_le_exp (m : ℝ)]
  rw [MathlibExt.Probability.GaltonWatson.extinctionProb_eq_one_iff _ h1,
    MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure]
  exact_mod_cast hm

/-- The iterates at any point below `1` converge to the extinction probability. -/
private theorem tendsto_iterate_pgen (m : ℝ≥0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun n => (pgen m)^[n] s) atTop
      (𝓝 (MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m))) := by
  set q := MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m) with hq
  have hqI := extinctionProb_mem m
  have hqf := extinctionProb_fixed m
  rw [← hq] at hqI hqf
  have hmono := pgen_mono (m := m) m.2
  -- strictly convex: no point of `(q, 1)` is mapped above itself
  have hlt : ∀ a, q < a → a < 1 → pgen m a < a := by
    intro a ha1 ha2
    have hconv := strictConvexOn_exp
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      have : pgen m q = 1 := by simp [pgen, h0]
      rw [hqf] at this
      linarith
    have hne : -((m : ℝ) * (1 - q)) ≠ -((m : ℝ) * (1 - 1)) := by
      intro hc
      have : (m : ℝ) * (1 - q) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hm0 h
      · linarith
    set t := (a - q) / (1 - q) with ht
    have h1q : 0 < 1 - q := by linarith
    have ht0 : 0 < t := div_pos (by linarith) h1q
    have ht1 : 0 < 1 - t := by
      rw [ht, sub_pos, div_lt_one h1q]; linarith
    have h1 := hconv.2 (Set.mem_univ _) (Set.mem_univ _) hne ht1 ht0 (by ring)
    have hat : a = (1 - t) * q + t * 1 := by
      have : t * (1 - q) = a - q := by rw [ht]; field_simp
      linarith
    have h2 : (1 - t) • -((m : ℝ) * (1 - q)) + t • -((m : ℝ) * (1 - 1)) =
        -(m * (1 - a)) := by
      rw [hat]; simp only [smul_eq_mul]; ring
    rw [h2] at h1
    have h3 : Real.exp (-((m : ℝ) * (1 - q))) = q := hqf
    rw [h3] at h1
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul] at h1
    unfold pgen
    linarith
  rcases le_total s q with hsq | hsq
  · -- squeeze between the iterates at `0` and `q`
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_iterate_pgen_zero m)
      tendsto_const_nhds (fun n => hmono.iterate n hs0) (fun n => ?_)
    have h1 := hmono.iterate n hsq
    rwa [Function.iterate_fixed hqf] at h1
  · have hge : ∀ n, q ≤ (pgen m)^[n] s := fun n => by
      have h1 := hmono.iterate n hsq
      rwa [Function.iterate_fixed hqf] at h1
    have hstep : pgen m s ≤ s := by
      rcases hsq.eq_or_lt with h | h
      · rw [← h, hqf]
      · exact (hlt s h hs1).le
    have hanti : Antitone fun n => (pgen m)^[n] s :=
      hmono.antitone_iterate_of_map_le hstep
    have hbdd : BddBelow (Set.range fun n => (pgen m)^[n] s) :=
      ⟨q, by rintro _ ⟨n, rfl⟩; exact hge n⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set l := ⨅ n, (pgen m)^[n] s
    have hfix : pgen m l = l := by
      have h1 := ((continuous_pgen m).tendsto l).comp hlim
      have h2 := hlim.comp (tendsto_add_atTop_nat 1)
      refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    have hlq : q ≤ l := le_ciInf hge
    have hls : l ≤ s := ciInf_le hbdd 0
    have : l = q := by
      rcases hlq.eq_or_lt with h | h
      · exact h.symm
      · exact absurd (hlt l h (lt_of_le_of_lt hls hs1)) (by rw [hfix]; exact lt_irrefl _)
    rw [← this]
    exact hlim

end Iterates

section Asymptotics

variable {d : ℕ → ℕ} {β : ℝ}

private theorem tendsto_size : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

private theorem exists_degree_bounds (hd : Asymptotics.IsTheta atTop (fun n => (d n : ℝ))
      (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop,
      a * ((n + 1 : ℕ) : ℝ) ^ β ≤ d n ∧ (d n : ℝ) ≤ b * ((n + 1 : ℕ) : ℝ) ^ β := by
  obtain ⟨b, hb0, hb⟩ := hd.1.exists_pos
  obtain ⟨a, ha0, ha⟩ := hd.2.exists_pos
  refine ⟨a⁻¹, b, by positivity, hb0, ?_⟩
  filter_upwards [hb.bound, ha.bound] with n h1 h2
  have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ β := by positivity
  have h0' : (0 : ℝ) ≤ d n := by positivity
  rw [Real.norm_of_nonneg h0', Real.norm_of_nonneg h0] at h1
  rw [Real.norm_of_nonneg h0', Real.norm_of_nonneg h0] at h2
  refine ⟨?_, h1⟩
  rw [inv_mul_le_iff₀ ha0]
  exact h2

private theorem tendsto_degree (hβ : 0 < β) (hd : Asymptotics.IsTheta atTop (fun n => (d n : ℝ))
      (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) : Tendsto (fun n => (d n : ℝ)) atTop atTop := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_degree_bounds hd
  refine tendsto_atTop_mono' atTop (h.mono fun n hn => hn.1) ?_
  exact ((tendsto_rpow_atTop hβ).comp tendsto_size).const_mul_atTop ha

private theorem tendsto_degree_div (hβ : β < 1) (hd : Asymptotics.IsTheta atTop
      (fun n => (d n : ℝ)) (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) :
    Tendsto (fun n => (d n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_degree_bounds hd
  have h1 : Tendsto (fun n : ℕ => b * ((n + 1 : ℕ) : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp tendsto_size).const_mul b
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [h] with n hn
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [div_le_iff₀ hN, mul_assoc]
  refine hn.2.trans (le_of_eq ?_)
  congr 1
  nth_rewrite 3 [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
  rw [← Real.rpow_add hN]
  congr 1; ring

/-- Stretched exponentials beat powers. -/
private theorem tendsto_pow_mul_exp_neg_rpow (k : ℕ) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-(a * ((n + 1 : ℕ) : ℝ) ^ θ))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (k / θ) * Real.exp (-a * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ ha
  have h2 := h1.comp ((tendsto_rpow_atTop hθ).comp tendsto_size)
  refine h2.congr fun n => ?_
  have hN : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hN, mul_div_cancel₀ _ hθ.ne', Real.rpow_natCast, neg_mul]

private theorem tendsto_size_mul_exp (hβ : 0 < β) (hd : Asymptotics.IsTheta atTop
      (fun n => (d n : ℝ)) (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) :
    Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_degree_bounds hd
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_mul_exp_neg_rpow 1 ha hβ)
  filter_upwards [h] with n hn
  rw [pow_one]
  gcongr
  exact hn.1

/-- Existence of `q ≥ 1` making the numerical multiplicity-tail bound (`whp_mult`) tend to `0`. -/
private theorem exists_mult_limit (hβ : β < 1) (hd : Asymptotics.IsTheta atTop
      (fun n => (d n : ℝ)) (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) :
    ∃ q : ℕ, 1 ≤ q ∧ Tendsto (fun n => ((n + 1 : ℕ) : ℝ) ^ 2 *
      (2 * q * Real.sqrt ((d n : ℝ) / (n + 1 : ℕ))) ^ q) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_degree_bounds hd
  obtain ⟨q, hq⟩ := exists_nat_gt (4 / (1 - β))
  have h1β : 0 < 1 - β := by linarith
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq0
  refine ⟨q, hq1, ?_⟩
  set r : ℝ := (1 - β) / 2 * q - 2 with hr
  have hr0 : 0 < r := by
    rw [div_lt_iff₀ h1β] at hq
    rw [hr]; linarith
  have h1 : Tendsto (fun n : ℕ => (2 * q * Real.sqrt b) ^ q * ((n + 1 : ℕ) : ℝ) ^ (-r)) atTop
      (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hr0).comp tendsto_size).const_mul ((2 * q * Real.sqrt b) ^ q)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [h] with n hn
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h2 : Real.sqrt ((d n : ℝ) / (n + 1 : ℕ)) ≤
      Real.sqrt b * ((n + 1 : ℕ) : ℝ) ^ (-((1 - β) / 2)) := by
    have h3 : ((n + 1 : ℕ) : ℝ) ^ (-((1 - β) / 2)) =
        Real.sqrt (((n + 1 : ℕ) : ℝ) ^ (-(1 - β))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; congr 1; ring
    rw [h3, ← Real.sqrt_mul hb.le]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hN, mul_assoc]
    refine hn.2.trans (le_of_eq ?_)
    congr 1
    nth_rewrite 3 [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add hN]
    congr 1; ring
  calc _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
        (2 * q * (Real.sqrt b * ((n + 1 : ℕ) : ℝ) ^ (-((1 - β) / 2)))) ^ q := by gcongr
    _ = (2 * q * Real.sqrt b) ^ q *
        (((n + 1 : ℕ) : ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ (-((1 - β) / 2))) ^ q) := by
        rw [← mul_assoc (2 * (q : ℝ)), mul_pow]; ring
    _ = _ := by
        congr 1
        rw [← Real.rpow_natCast (_ ^ _) q, ← Real.rpow_mul hN.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_add hN]
        congr 1; rw [hr]; push_cast; ring

end Asymptotics

section FinishTime

/-- The number of generations that spread the parasites from most hosts to all hosts. -/
private theorem exists_finish_time {v : ℕ → ℕ} {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hv : ∀ᶠ n in atTop, a * ((n + 1 : ℕ) : ℝ) ^ (β / 2) ≤ v n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ g κ : ℝ, 0 < g → 0 < κ →
      ∀ᶠ n in atTop, ∃ t : ℕ, (4 * ε) ^ t * ((n + 1 : ℕ) : ℝ) < 1 ∧ 2 * 8 ^ t ≤ g * v n / 4 ∧
        (t + 1) * (((n + 1 : ℕ) : ℝ) * Real.exp (-(g * v n / 4 / 8 ^ t))) ≤ κ := by
  obtain ⟨j, hj⟩ := exists_nat_ge (4 / β)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
    exact_mod_cast this
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  refine ⟨1 / (4 * 8 ^ j), by positivity, fun ε hε hεj g κ hg hκ => ?_⟩
  have h4 : 0 < β / 4 := by positivity
  set A : ℝ := g * a / 32 with hA
  have hA0 : 0 < A := by positivity
  have l1 := tendsto_pow_mul_exp_neg_rpow 2 hA0 h4
  have l2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (β / 4)) atTop atTop :=
    (tendsto_rpow_atTop h4).comp tendsto_size
  filter_upwards [hv, l1.eventually (gt_mem_nhds (show (0 : ℝ) < κ / 3 by positivity)),
    l2.eventually_ge_atTop (2 / A)] with n h1 h2 h3
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hb : 1 < 8 ^ j := Nat.one_lt_pow hj0.ne' (by norm_num)
  set t0 := Nat.log (8 ^ j) (n + 1) with ht0
  have t1 : n + 1 < (8 ^ j) ^ (t0 + 1) := Nat.lt_pow_succ_log_self hb _
  have t2 : (8 ^ j) ^ t0 ≤ n + 1 := Nat.pow_log_le_self _ (by omega)
  have t3 : t0 ≤ n + 1 := by
    have h5 : t0 < 2 ^ t0 := Nat.lt_two_pow_self
    have h6 : 2 ^ t0 ≤ (8 ^ j) ^ t0 := Nat.pow_le_pow_left (by omega) _
    omega
  -- the load loses a small power of the population size
  have t4 : (8 : ℝ) ^ t0 ≤ ((n + 1 : ℕ) : ℝ) ^ (β / 4) := by
    have e1 : ((8 : ℝ) ^ t0) ^ j ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact_mod_cast t2
    have e2 : ((8 : ℝ) ^ t0) = (((8 : ℝ) ^ t0) ^ j) ^ (1 / (j : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hj0.ne']
    rw [e2]
    calc _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (j : ℝ)) := by gcongr
      _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hN ?_
        rw [div_le_iff₀ hj', ← div_le_iff₀' h4]
        calc 1 / (β / 4) = 4 / β := by field_simp
          _ ≤ j := hj
  have t5 : A * ((n + 1 : ℕ) : ℝ) ^ (β / 4) ≤ g * v n / 4 / 8 ^ (t0 + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have e3 : ((n + 1 : ℕ) : ℝ) ^ (β / 2) =
        ((n + 1 : ℕ) : ℝ) ^ (β / 4) * ((n + 1 : ℕ) : ℝ) ^ (β / 4) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    have e4 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (β / 4) := by positivity
    calc A * ((n + 1 : ℕ) : ℝ) ^ (β / 4) * 8 ^ (t0 + 1) =
          g * a / 4 * (((n + 1 : ℕ) : ℝ) ^ (β / 4) * 8 ^ t0) := by rw [hA, pow_succ]; ring
      _ ≤ g * a / 4 * (((n + 1 : ℕ) : ℝ) ^ (β / 4) * ((n + 1 : ℕ) : ℝ) ^ (β / 4)) := by gcongr
      _ = g * (a * ((n + 1 : ℕ) : ℝ) ^ (β / 2)) / 4 := by rw [e3]; ring
      _ ≤ _ := by gcongr
  refine ⟨t0 + 1, ?_, ?_, ?_⟩
  · have e5 : 4 * ε ≤ 1 / 8 ^ j := by
      calc 4 * ε ≤ 4 * (1 / (4 * 8 ^ j)) := by gcongr
        _ = _ := by field_simp
    calc (4 * ε) ^ (t0 + 1) * ((n + 1 : ℕ) : ℝ) ≤
          (1 / 8 ^ j) ^ (t0 + 1) * ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) / ((8 ^ j) ^ (t0 + 1)) := by rw [div_pow, one_pow]; ring
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast t1
  · have e6 : 2 ≤ A * ((n + 1 : ℕ) : ℝ) ^ (β / 4) := by
      rw [div_le_iff₀ hA0] at h3
      linarith
    exact (le_div_iff₀ (by positivity)).1 (e6.trans t5)
  · have e7 : ((t0 + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      have : ((t0 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast t3
      push_cast at this hN ⊢
      linarith
    calc _ ≤ 3 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) *
          Real.exp (-(A * ((n + 1 : ℕ) : ℝ) ^ (β / 4)))) := by gcongr
      _ = 3 * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(A * ((n + 1 : ℕ) : ℝ) ^ (β / 4)))) := by ring
      _ ≤ κ := by linarith

end FinishTime

section CleanStep

variable {N d v : ℕ}

/-- Every living parasite is at home, on a host that still carries all its offspring. -/
private def Clean (s : State N v) : Prop :=
  ∀ p : Particle N v, s.2 p = if p.1 ∈ Full s then some p.1 else none

private theorem Full_initialState (i : Fin N) : Full (initialState i : State N v) = {i} := by
  ext j
  rw [mem_Full, mem_singleton]
  simp only [initialState, decide_eq_true_eq]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun k => by simp⟩

private theorem Dead_initialState (i : Fin N) : Dead (initialState i : State N v) = {i} := by
  ext j
  rw [mem_Dead, mem_singleton]
  simp [initialState]

private theorem Clean_initialState (i : Fin N) : Clean (initialState i : State N v) := by
  intro p
  rw [Full_initialState]
  by_cases hp : p.1 = i
  · simp [initialState, hp]
  · simp [initialState, hp]

/-- A generation in which no parasite reaches a dead host leaves a clean state. -/
private theorem step_of_clean (hv : 0 < v) (σ : Matching N d) {s : State N v} (hs : Clean s)
    {e : Particle N v → Fin d}
    (he : ∀ p : Particle N v, p.1 ∈ Full s → (σ.1 (p.1, e p)).1 ∉ Dead s) (c : Fin N → Bool) :
    Clean (step σ s e c) ∧ Full (step σ s e c) = Fresh σ s e c := by
  have h1 : ∀ p, (step σ s e c).2 p = if fr σ s e c p.1 = true then some p.1 else none := by
    intro p
    rw [step_snd]
    split_ifs with h
    · rfl
    · by_cases hp : p.1 ∈ Full s
      · rw [hs p, ite_eq_left hp]
        have h2 := he p hp
        rw [mem_Dead] at h2
        simp [h2]
      · rw [hs p, ite_eq_right hp]
        rfl
  have h2 : Full (step σ s e c) = Fresh σ s e c := by
    ext j
    rw [mem_Full, mem_Fresh, step_fst]
    constructor
    · rintro ⟨-, h⟩
      have := h ⟨0, hv⟩
      rw [h1] at this
      by_contra hc
      rw [ite_eq_right hc] at this
      exact absurd this (by simp)
    · intro h
      refine ⟨by rw [h, Bool.or_true], fun k => ?_⟩
      rw [h1]
      exact ite_eq_left h
  refine ⟨fun p => ?_, h2⟩
  rw [h1, h2]
  simp only [mem_Fresh]

open scoped Classical in
/-- The power `w ^ |Full s|` on the clean states. -/
private noncomputable def gw (w : ℝ) (s : State N v) : ℝ :=
  if Clean s then w ^ (Full s).card else 0

private theorem gw_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (s : State N v) :
    0 ≤ gw w s ∧ gw w s ≤ 1 := by
  unfold gw
  split_ifs
  · exact ⟨pow_nonneg hw0 _, pow_le_one₀ hw0 hw1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The mean of `w` to the number of new infections when the half-edges do not interfere. -/
private noncomputable def freeProd (ρ : unitInterval) (w : ℝ) (F : Finset (Fin N))
    (e : Particle N v → Fin d) : ℝ :=
  ∏ i ∈ F, ∏ x : Fin d, wt ρ w (cnt (fun (_ : Fin v) y => y = x) univ fun k => e (i, k))

private theorem freeProd_mem (ρ : unitInterval) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (F : Finset (Fin N)) (e : Particle N v → Fin d) :
    0 ≤ freeProd ρ w F e ∧ freeProd ρ w F e ≤ 1 := by
  have hm : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 := fun a b ha hb =>
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  exact Finset.prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1) hm ⟨zero_le_one, le_rfl⟩ fun i _ =>
    Finset.prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1) hm ⟨zero_le_one, le_rfl⟩ fun x _ =>
      wt_mem ρ.2.1 ρ.2.2 hw0 hw1 _

/-- Without interference the infections of a generation factor over the half-edges. -/
private theorem prod_fp_eq (σ : Matching N d) (ρ : unitInterval) {s : State N v} (hs : Clean s)
    (w : ℝ) {e : Particle N v → Fin d}
    (he : ∀ p : Particle N v, p.1 ∈ Full s → (σ.1 (p.1, e p)).1 ∉ Dead s)
    (h2 : ∀ p p' : Particle N v, p.1 ∈ Full s → p'.1 ∈ Full s →
      (σ.1 (p.1, e p)).1 = (σ.1 (p'.1, e p')).1 → (p.1, e p) = (p'.1, e p')) :
    ∏ j, (1 - (1 - w) * fp σ ρ s e j) = freeProd ρ w (Full s) e := by
  classical
  have hhit : ∀ j p, hits σ s j p (e p) ↔ p.1 ∈ Full s ∧ (σ.1 (p.1, e p)).1 = j := by
    intro j p
    unfold hits
    rw [hs p]
    by_cases hp : p.1 ∈ Full s
    · simp [hp]
    · simp [hp]
  have hatt : ∀ j, att σ s j e =
      (univ.filter fun p : Particle N v => p.1 ∈ Full s ∧ (σ.1 (p.1, e p)).1 = j).card := by
    intro j
    unfold att cnt
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, hhit]
  have hwt0 : wt ρ w 0 = 1 := by simp [wt, rt]
  have hfac : ∀ j, 1 - (1 - w) * fp σ ρ s e j = wt ρ w (att σ s j e) := by
    intro j
    unfold fp
    split_ifs with h
    · have h0 : att σ s j e = 0 := by
        rw [hatt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro p - ⟨hp, ht⟩
        exact he p hp (ht ▸ mem_Dead.2 h)
      rw [h0, hwt0]
      ring
    · rfl
  simp only [hfac]
  set U : Finset (Fin N × Fin d) := (univ.filter fun p : Particle N v => p.1 ∈ Full s).image
    fun p => (p.1, e p) with hU
  have hUmem : ∀ h, h ∈ U ↔ ∃ p : Particle N v, p.1 ∈ Full s ∧ (p.1, e p) = h := by
    intro h
    simp [hU]
  have hinj : Set.InjOn (fun h : Fin N × Fin d => (σ.1 h).1) U := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := (hUmem a).1 ha
    obtain ⟨p', hp', rfl⟩ := (hUmem b).1 hb
    exact h2 p p' hp hp' hab
  have hocc : ∀ h ∈ U, att σ s (σ.1 h).1 e =
      cnt (fun (_ : Fin v) y => y = h.2) univ fun k => e (h.1, k) := by
    intro h hh
    obtain ⟨p0, hp0, rfl⟩ := (hUmem h).1 hh
    rw [hatt]
    unfold cnt
    symm
    refine Finset.card_bij (fun k _ => (p0.1, k)) (fun k hk => ?_) (fun a _ b _ hab => ?_)
      fun p hp => ?_
    · have hk' : e (p0.1, k) = e p0 := by simpa using hk
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hp0, by rw [hk']⟩
    · simpa using hab
    · simp only [mem_filter, mem_univ, true_and] at hp
      have h3 := h2 p p0 hp.1 hp0 hp.2
      rw [Prod.mk.injEq] at h3
      refine ⟨p.2, ?_, Prod.ext h3.1.symm rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← h3.1]
      exact h3.2
  calc ∏ j, wt ρ w (att σ s j e) = ∏ j ∈ U.image fun h => (σ.1 h).1, wt ρ w (att σ s j e) := by
        symm
        refine Finset.prod_subset (subset_univ _) fun j _ hj => ?_
        have h0 : att σ s j e = 0 := by
          rw [hatt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro p - ⟨hp, ht⟩
          exact hj (mem_image.2 ⟨(p.1, e p), (hUmem _).2 ⟨p, hp, rfl⟩, ht⟩)
        rw [h0, hwt0]
    _ = ∏ h ∈ U, wt ρ w (att σ s (σ.1 h).1 e) := Finset.prod_image hinj
    _ = ∏ h ∈ U, wt ρ w (cnt (fun (_ : Fin v) y => y = h.2) univ fun k => e (h.1, k)) :=
        Finset.prod_congr rfl fun h hh => by rw [hocc h hh]
    _ = ∏ h ∈ Full s ×ˢ (univ : Finset (Fin d)),
          wt ρ w (cnt (fun (_ : Fin v) y => y = h.2) univ fun k => e (h.1, k)) := by
        refine Finset.prod_subset (fun h hh => ?_) fun h hh hn => ?_
        · obtain ⟨p, hp, rfl⟩ := (hUmem h).1 hh
          exact mem_product.2 ⟨hp, mem_univ _⟩
        · have h0 : cnt (fun (_ : Fin v) y => y = h.2) univ (fun k => e (h.1, k)) = 0 := by
            unfold cnt
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ hk
            exact hn ((hUmem h).2 ⟨(h.1, k), (mem_product.1 hh).1, Prod.ext rfl hk⟩)
          rw [h0, hwt0]
    _ = freeProd ρ w (Full s) e := by
        unfold freeProd
        exact Finset.prod_product _ _ _

end CleanStep

section OneStep

/-- Independence of the blocks of a product family. -/
private theorem ex_pw_curry {κ ι X : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [Fintype X] (m : X → ℝ) (g : κ → (ι → X) → ℝ) :
    ex (pw fun _ : κ × ι => m) (fun ω => ∏ i, g i (fun k => ω (i, k))) =
      ∏ i, ex (pw fun _ : ι => m) (g i) := by
  rw [← ex_pw_prod (fun _ : κ => pw fun _ : ι => m) g]
  unfold ex
  refine Fintype.sum_equiv (Equiv.curry κ ι X) _ _ fun ω => ?_
  simp only [pw, Fintype.prod_prod_type]
  rfl

private theorem abs_ex_le {Ω : Type*} [Fintype Ω] {w f g : Ω → ℝ} (hw : IsPW w)
    (h : ∀ ω, |f ω| ≤ g ω) : |ex w f| ≤ ex w g := by
  rw [abs_le]
  constructor
  · have h1 := ex_mono hw fun ω => (abs_le.1 (h ω)).1
    have h2 : ex w (fun ω => -g ω) = -ex w g := by
      have := ex_const_mul w g (-1)
      simpa using this
    linarith
  · exact ex_mono hw fun ω => (abs_le.1 (h ω)).2

private theorem abs_pow_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) : |a ^ n - b ^ n| ≤ n * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 n), abs_of_nonneg hb0]
    have h5 := mul_nonneg (sub_nonneg.2 (pow_le_one₀ ha0 ha1 : a ^ n ≤ 1)) (abs_nonneg (a - b))
    have h6 := mul_nonneg (abs_nonneg (a ^ n - b ^ n)) (sub_nonneg.2 hb1)
    push_cast
    nlinarith

variable {N d v : ℕ}

/-- No-interference single-host generating function (counting distinct half-edges as targets). -/
private noncomputable def hostPgf (d v : ℕ) (ρ : unitInterval) (w : ℝ) : ℝ :=
  ex (pw fun _ : Fin v => ud (Fin d)) fun a =>
    ∏ x : Fin d, wt ρ w (cnt (fun (_ : Fin v) y => y = x) univ a)

private theorem ex_freeProd (hd : 0 < d) (ρ : unitInterval) (w : ℝ) (F : Finset (Fin N)) :
    ex (ew (Particle N v) d) (freeProd ρ w F) = hostPgf d v ρ w ^ F.card := by
  classical
  have instLocalAuto6 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let g : Fin N → (Fin v → Fin d) → ℝ := fun i a =>
    if i ∈ F then ∏ x : Fin d, wt ρ w (cnt (fun (_ : Fin v) y => y = x) univ a) else 1
  have h1 : (freeProd ρ w F : (Particle N v → Fin d) → ℝ) =
      fun e => ∏ i, g i fun k => e (i, k) := by
    funext e
    simp only [freeProd, g]
    rw [Finset.prod_ite_mem, univ_inter]
  have h2 : ∀ i, ex (pw fun _ : Fin v => ud (Fin d)) (g i) =
      if i ∈ F then hostPgf d v ρ w else 1 := by
    intro i
    by_cases hi : i ∈ F
    · simp only [g, ite_eq_left hi]
      rfl
    · simp only [g, ite_eq_right hi]
      exact ex_const (isPW_pw fun _ => isPW_ud) 1
  rw [h1]
  refine (ex_pw_curry (ud (Fin d)) g).trans ?_
  simp only [h2]
  rw [Finset.prod_ite_mem, univ_inter, Finset.prod_const]

private theorem hostPgf_mem (hd : 0 < d) (ρ : unitInterval) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ hostPgf d v ρ w ∧ hostPgf d v ρ w ≤ 1 := by
  have instLocalAuto7 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 := fun a b ha hb =>
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have h : ∀ a : Fin v → Fin d,
      0 ≤ ∏ x : Fin d, wt ρ w (cnt (fun (_ : Fin v) y => y = x) univ a) ∧
        ∏ x : Fin d, wt ρ w (cnt (fun (_ : Fin v) y => y = x) univ a) ≤ 1 := fun a =>
    Finset.prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1) hm ⟨zero_le_one, le_rfl⟩ fun x _ =>
      wt_mem ρ.2.1 ρ.2.2 hw0 hw1 _
  exact ⟨ex_nonneg (isPW_pw fun _ => isPW_ud) fun a => (h a).1,
    ex_le_one (isPW_pw fun _ => isPW_ud) fun a => (h a).2⟩

/-- The infections of a generation factor unless a parasite reaches a dead host or two parasites
meet through different half-edges. -/
private theorem abs_ex_gw_sub_le (hv : 0 < v) (σ : Matching N d) (ρ : unitInterval)
    {s : State N v} (hs : Clean s) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (e : Particle N v → Fin d) :
    |ex (cw (Fin N) ρ) (fun c => gw w (step σ s e c)) - freeProd ρ w (Full s) e| ≤
      ∑ p ∈ Full s ×ˢ (univ : Finset (Fin v)),
        (if (σ.1 (p.1, e p)).1 ∈ Dead s then (1 : ℝ) else 0) +
      ∑ a ∈ twins σ (Dead s), ∑ k : Fin v × Fin v,
        (if e (a.1.1, k.1) = a.1.2 then (1 : ℝ) else 0) *
          if e (a.2.1, k.2) = a.2.2 then 1 else 0 := by
  classical
  have hC := isPW_cw (Fin N) ρ
  have b1 : ∀ p : Particle N v, (0 : ℝ) ≤ if (σ.1 (p.1, e p)).1 ∈ Dead s then (1 : ℝ) else 0 :=
    fun p => by split_ifs <;> norm_num
  have b2 : ∀ (a : (Fin N × Fin d) × (Fin N × Fin d)) (k : Fin v × Fin v),
      (0 : ℝ) ≤ (if e (a.1.1, k.1) = a.1.2 then (1 : ℝ) else 0) *
        if e (a.2.1, k.2) = a.2.2 then 1 else 0 :=
    fun a k => by split_ifs <;> norm_num
  have B1 := Finset.sum_nonneg fun p (_ : p ∈ Full s ×ˢ (univ : Finset (Fin v))) => b1 p
  have B2 := Finset.sum_nonneg fun a (_ : a ∈ twins σ (Dead s)) =>
    Finset.sum_nonneg fun k (_ : k ∈ (univ : Finset (Fin v × Fin v))) => b2 a k
  have x0 : 0 ≤ ex (cw (Fin N) ρ) (fun c => gw w (step σ s e c)) :=
    ex_nonneg hC fun c => (gw_mem hw0 hw1 _).1
  have x1 : ex (cw (Fin N) ρ) (fun c => gw w (step σ s e c)) ≤ 1 :=
    ex_le_one hC fun c => (gw_mem hw0 hw1 _).2
  obtain ⟨y0, y1⟩ := freeProd_mem ρ hw0 hw1 (Full s) e
  have hone : |ex (cw (Fin N) ρ) (fun c => gw w (step σ s e c)) - freeProd ρ w (Full s) e| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  by_cases he : ∀ p : Particle N v, p.1 ∈ Full s → (σ.1 (p.1, e p)).1 ∉ Dead s
  · by_cases h2 : ∀ p p' : Particle N v, p.1 ∈ Full s → p'.1 ∈ Full s →
        (σ.1 (p.1, e p)).1 = (σ.1 (p'.1, e p')).1 → (p.1, e p) = (p'.1, e p')
    · have h3 : ex (cw (Fin N) ρ) (fun c => gw w (step σ s e c)) = freeProd ρ w (Full s) e := by
        rw [← prod_fp_eq σ ρ hs w he h2, ← ex_cw_prod]
        congr 1
        funext c
        obtain ⟨h4, h5⟩ := step_of_clean hv σ hs he c
        unfold gw
        rw [ite_eq_left h4, h5, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rfl
      rw [h3, sub_self, abs_zero]
      linarith
    · push Not at h2
      obtain ⟨p, p', hp, hp', ht, hne⟩ := h2
      have ha : ((p.1, e p), (p'.1, e p')) ∈ twins σ (Dead s) := by
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨Full_subset_Dead s hp, mem_univ _⟩,
          mem_product.2 ⟨Full_subset_Dead s hp', mem_univ _⟩⟩, hne, ht, he p hp⟩
      have h3 := Finset.single_le_sum (fun a (_ : a ∈ twins σ (Dead s)) =>
        Finset.sum_nonneg fun k (_ : k ∈ (univ : Finset (Fin v × Fin v))) => b2 a k) ha
      have h4 := Finset.single_le_sum (fun k (_ : k ∈ (univ : Finset (Fin v × Fin v))) =>
        b2 ((p.1, e p), (p'.1, e p')) k) (mem_univ (p.2, p'.2))
      have h5 : (1 : ℝ) = (if e (p.1, p.2) = e p then (1 : ℝ) else 0) *
          if e (p'.1, p'.2) = e p' then 1 else 0 := by simp
      have h6 := h5.le.trans (h4.trans h3)
      linarith
  · push Not at he
    obtain ⟨p, hp, ht⟩ := he
    have h3 := Finset.single_le_sum (fun p (_ : p ∈ Full s ×ˢ (univ : Finset (Fin v))) => b1 p)
      (mem_product.2 ⟨hp, mem_univ p.2⟩ : p ∈ Full s ×ˢ (univ : Finset (Fin v)))
    simp only [ite_eq_left ht] at h3
    linarith

private theorem ex_land_le (hd : 0 < d) (σ : Matching N d) (D : Finset (Fin N)) {q : ℕ}
    (hq : ∀ i j, ed σ {i} {j} ≤ q) (p : Particle N v) :
    ex (ew (Particle N v) d) (fun e => if (σ.1 (p.1, e p)).1 ∈ D then (1 : ℝ) else 0) ≤
      D.card * (q / d) := by
  have instLocalAuto8 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := ex_pw_one (μ := fun _ : Particle N v => ud (Fin d)) (fun _ => isPW_ud) p
    (fun x => if (σ.1 (p.1, x)).1 ∈ D then (1 : ℝ) else 0)
  have h2 : ∑ x : Fin d, (if (σ.1 (p.1, x)).1 ∈ D then (1 : ℝ) else 0) ≤ D.card * q := by
    calc ∑ x : Fin d, (if (σ.1 (p.1, x)).1 ∈ D then (1 : ℝ) else 0) =
          ∑ x : Fin d, ∑ j ∈ D, if (σ.1 (p.1, x)).1 = j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_ite_eq]
      _ = ∑ j ∈ D, (ed σ {p.1} {j} : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ed_single, Finset.sum_boole]
      _ ≤ ∑ _j ∈ D, (q : ℝ) := Finset.sum_le_sum fun j _ => Nat.cast_le.2 (hq _ _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine h1.le.trans ?_
  rw [ex_ud, Fintype.card_fin, mul_div_assoc']
  gcongr

private theorem ex_meet_le (hd : 0 < d) {a : (Fin N × Fin d) × (Fin N × Fin d)} (ha : a.1 ≠ a.2)
    (k : Fin v × Fin v) :
    ex (ew (Particle N v) d) (fun e => (if e (a.1.1, k.1) = a.1.2 then (1 : ℝ) else 0) *
      if e (a.2.1, k.2) = a.2.2 then 1 else 0) ≤ (1 / d) ^ 2 := by
  have instLocalAuto9 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hE := isPW_ew (Particle N v) hd
  by_cases h : ((a.1.1, k.1) : Particle N v) = (a.2.1, k.2)
  · have h7 : a.1.1 = a.2.1 := by
      have h8 := congrArg Prod.fst h
      exact h8
    have h0 : ∀ e : Particle N v → Fin d, (if e (a.1.1, k.1) = a.1.2 then (1 : ℝ) else 0) *
        (if e (a.2.1, k.2) = a.2.2 then 1 else 0) ≤ 0 := by
      intro e
      rw [← h]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h7 (h1.symm.trans h2)) ha
      all_goals norm_num
    refine (ex_mono hE h0).trans ?_
    rw [ex_const hE]
    positivity
  · have h1 := ex_pw_two (μ := fun _ : Particle N v => ud (Fin d)) (fun _ => isPW_ud) h
      (fun x y => (if x = a.1.2 then (1 : ℝ) else 0) * if y = a.2.2 then 1 else 0)
    refine h1.le.trans (le_of_eq ?_)
    simp only [ex_const_mul, ex_mul_const, ex_ud, Finset.sum_ite_eq', mem_univ, ite_true,
      Fintype.card_fin]
    ring

/-- One generation from a clean state. -/
private theorem abs_Top_gw_sub_le (hd : 0 < d) (hv : 0 < v) (σ : Matching N d) (ρ : unitInterval)
    {s : State N v} (hs : Clean s) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {q : ℕ}
    (hq : ∀ i j, ed σ {i} {j} ≤ q) {δ : ℝ} (hδ : (ρ : ℝ) + v / d ≤ δ) (hδ1 : δ ≤ 1) :
    |Top σ ρ (gw w) s -
        Real.exp (-((1 - w) * (ρ * v + v * (v - 1) / (2 * d)))) ^ (Full s).card| ≤
      (Full s).card * v * ((Dead s).card * (q / d)) +
        (twins σ (Dead s)).card * (v / d) ^ 2 + (Full s).card * (v * (4 * δ ^ 2)) := by
  have instLocalAuto10 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hE := isPW_ew (Particle N v) hd
  have h1 : |Top σ ρ (gw w) s - hostPgf d v ρ w ^ (Full s).card| ≤
      (Full s).card * v * ((Dead s).card * (q / d)) +
        (twins σ (Dead s)).card * (v / d) ^ 2 := by
    rw [← ex_freeProd hd ρ w (Full s)]
    unfold Top
    rw [← ex_sub]
    refine (abs_ex_le hE (abs_ex_gw_sub_le hv σ ρ hs hw0 hw1)).trans ?_
    rw [ex_add, ex_sum, ex_sum]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _p ∈ Full s ×ˢ (univ : Finset (Fin v)), ((Dead s).card : ℝ) * (q / d) :=
            Finset.sum_le_sum fun p _ => ex_land_le hd σ (Dead s) hq p
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_univ, Fintype.card_fin]
            push_cast
            ring
    · calc _ ≤ ∑ _a ∈ twins σ (Dead s), ∑ _k : Fin v × Fin v, (1 / (d : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [ex_sum]
            exact Finset.sum_le_sum fun k _ => ex_meet_le hd (mem_filter.1 ha).2.1 k
        _ = _ := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
              Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have h2 : |hostPgf d v ρ w - Real.exp (-((1 - w) * (ρ * v + v * (v - 1) / (2 * d))))| ≤
      v * (4 * δ ^ 2) := by
    have := abs_hostPgf_sub_le (ι := Fin v) (X := Fin d) ρ.2.1 ρ.2.2 hw0 hw1 univ (δ := δ)
      (by simpa using hδ) hδ1
    unfold hostPgf
    simpa only [card_univ, Fintype.card_fin] using this
  have h3 : 0 ≤ (1 - w) * (ρ * v + v * (v - 1) / (2 * d) : ℝ) := by
    have h4 : 0 ≤ (ρ : ℝ) * v := mul_nonneg ρ.2.1 (by linarith)
    have h5 : 0 ≤ (v : ℝ) * (v - 1) / (2 * d) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨g0, g1⟩ := hostPgf_mem (v := v) hd ρ hw0 hw1
  have h4 := abs_pow_sub_le g0 g1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 h3))
    (Full s).card
  calc _ ≤ |Top σ ρ (gw w) s - hostPgf d v ρ w ^ (Full s).card| +
        |hostPgf d v ρ w ^ (Full s).card -
          Real.exp (-((1 - w) * (ρ * v + v * (v - 1) / (2 * d)))) ^ (Full s).card| :=
        abs_sub_le _ _ _
    _ ≤ _ := by
        refine add_le_add h1 (h4.trans ?_)
        gcongr

end OneStep

section Early

variable {d v : ℕ → ℕ} {ρ : ℕ → unitInterval} {m : ℝ}

/-- One generation composes the generating functions of the numbers of full hosts, uniformly over
the clean states with boundedly many dead hosts. -/
private def OneStepLimit (d v : ℕ → ℕ) (ρ : ℕ → unitInterval) (m : ℝ) : Prop :=
  ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ (K : ℕ) (κ : ℝ), 0 < κ → ∀ᶠ p in whp d,
    ∀ s : State (p.1 + 1) (v p.1), Clean s → (Dead s).card ≤ K →
      |Top p.2 (ρ p.1) (gw w) s - pgen m w ^ (Full s).card| ≤ κ

private theorem rate_nonneg {d v : ℕ} (hv : 0 < v) (ρ : unitInterval) {w : ℝ} (hw1 : w ≤ 1) :
    0 ≤ (1 - w) * (ρ * v + v * (v - 1) / (2 * d) : ℝ) := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have h4 : 0 ≤ (ρ : ℝ) * v := mul_nonneg ρ.2.1 (by linarith)
  have h5 : 0 ≤ (v : ℝ) * (v - 1) / (2 * d) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  exact mul_nonneg (by linarith) (by linarith)

private theorem oneStepLimit (hd : ∀ n, 0 < d n)
    (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) atTop (𝓝 0))
    (hdN : Tendsto (fun n => (d n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0)) {q : ℕ}
    (hq : ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q) (hv : Tendsto v atTop atTop) {c2 x : ℝ}
    (hc : Tendsto (fun n => (v n : ℝ) ^ 2 / d n) atTop (𝓝 c2))
    (hx : Tendsto (fun n => (ρ n : ℝ) * v n) atTop (𝓝 x)) (hm : m = c2 / 2 + x)
    (hm0 : 0 ≤ m) : OneStepLimit d v ρ m := by
  intro w hw K κ hκ
  have hvinv : Tendsto (fun n => ((v n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hv)
  have hvpos : ∀ᶠ n in atTop, 0 < v n := hv.eventually_gt_atTop 0
  have hvd : Tendsto (fun n => (v n : ℝ) / d n) atTop (𝓝 0) := by
    have h := hc.mul hvinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hvpos] with n hn
    have h1 : (v n : ℝ) ≠ 0 := by positivity
    field_simp
  have hρ : Tendsto (fun n => (ρ n : ℝ)) atTop (𝓝 0) := by
    have h := hx.mul hvinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hvpos] with n hn
    have h1 : (v n : ℝ) ≠ 0 := by positivity
    field_simp
  have hδ : Tendsto (fun n => (ρ n : ℝ) + v n / d n) atTop (𝓝 0) := by simpa using hρ.add hvd
  have hvδ : Tendsto (fun n => (v n : ℝ) * (4 * ((ρ n : ℝ) + v n / d n) ^ 2)) atTop (𝓝 0) := by
    have h1 := ((hx.add hc).mul hδ).const_mul 4
    rw [mul_zero, mul_zero] at h1
    refine h1.congr fun n => ?_
    ring
  have hexp : Tendsto (fun n => Real.exp (-((1 - w) *
      ((ρ n : ℝ) * v n + v n * (v n - 1) / (2 * d n))))) atTop (𝓝 (pgen m w)) := by
    have h1 := (hx.add (hc.div_const 2)).sub (hvd.div_const 2)
    have h2 := (Real.continuous_exp.tendsto _).comp ((h1.const_mul (1 - w)).neg)
    have h3 : Real.exp (-((1 - w) * (x + c2 / 2 - 0 / 2))) = pgen m w := by
      unfold pgen
      rw [hm]
      congr 1
      ring
    rw [h3] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    congr 1
    ring
  have hc0 : 0 ≤ c2 := ge_of_tendsto' hc fun n => by positivity
  set κ' : ℝ := κ / (c2 + 1) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hE : Tendsto (fun n => (K : ℝ) * K * q * ((v n : ℝ) / d n) + κ' * ((v n : ℝ) ^ 2 / d n) +
      K * ((v n : ℝ) * (4 * ((ρ n : ℝ) + v n / d n) ^ 2)) +
      K * |Real.exp (-((1 - w) * ((ρ n : ℝ) * v n + v n * (v n - 1) / (2 * d n)))) - pgen m w|)
      atTop (𝓝 (κ' * c2)) := by
    have h1 := (((hvd.const_mul ((K : ℝ) * K * q)).add (hc.const_mul κ')).add
      (hvδ.const_mul (K : ℝ))).add ((hexp.sub_const (pgen m w)).abs.const_mul (K : ℝ))
    simpa using h1
  have hlt : κ' * c2 < κ := by
    rw [hκ', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hq, whp_twins hlim hdN hq K hκ'0, whp_of_eventually hvpos,
    whp_of_eventually (hδ.eventually (gt_mem_nhds one_pos)),
    whp_of_eventually (hE.eventually (gt_mem_nhds hlt))] with p h1 h2 h3 h4 h5
  intro s hs hsK
  have h6 := abs_Top_gw_sub_le (hd p.1) h3 p.2 (ρ p.1) hs hw.1 hw.2 h1 le_rfl h4.le
  have hFK : ((Full s).card : ℝ) ≤ K :=
    Nat.cast_le.2 ((card_le_card (Full_subset_Dead s)).trans hsK)
  have hDK : ((Dead s).card : ℝ) ≤ K := Nat.cast_le.2 hsK
  have hd' : (0 : ℝ) < d p.1 := by exact_mod_cast hd p.1
  have htw : ((twins p.2 (Dead s)).card : ℝ) ≤ κ' * d p.1 := by
    rcases (Dead s).eq_empty_or_nonempty with h0 | h0
    · have h7 : twins p.2 (Dead s) = ∅ := by rw [h0]; simp [twins]
      rw [h7, card_empty, Nat.cast_zero]
      positivity
    · exact h2 _ h0 hsK
  have h7 := abs_pow_sub_le (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (rate_nonneg (d := d p.1) h3 (ρ p.1) hw.2)))
    (pgen_mem hm0 hw).1 (pgen_mem hm0 hw).2 (Full s).card
  refine (abs_sub_le _ _ _).trans ((add_le_add h6 h7).trans (le_trans ?_ h5.le))
  have h8 : κ' * d p.1 * ((v p.1 : ℝ) / d p.1) ^ 2 = κ' * ((v p.1 : ℝ) ^ 2 / d p.1) := by
    field_simp
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · calc ((Full s).card : ℝ) * v p.1 * ((Dead s).card * (q / d p.1)) ≤
          K * v p.1 * (K * (q / d p.1)) := by gcongr
      _ = _ := by ring
  · rw [← h8]
    gcongr
  · gcongr
  · gcongr

open scoped Classical in
/-- The indicator of the states that are not clean or have more than `K` dead hosts. -/
private noncomputable def far {N v : ℕ} (K : ℕ) (s : State N v) : ℝ :=
  if Clean s ∧ (Dead s).card ≤ K then 0 else 1

private theorem far_mem {N v : ℕ} (K : ℕ) (s : State N v) : 0 ≤ far K s ∧ far K s ≤ 1 := by
  unfold far
  split_ifs <;> norm_num

private theorem far_eq_zero {N v : ℕ} {K : ℕ} {s : State N v} (hs : Clean s)
    (hK : (Dead s).card ≤ K) : far K s = 0 := by
  unfold far
  rw [ite_eq_left ⟨hs, hK⟩]

private theorem far_eq_one {N v : ℕ} {K : ℕ} {s : State N v}
    (h : ¬ (Clean s ∧ (Dead s).card ≤ K)) : far K s = 1 := by
  unfold far
  rw [ite_eq_right h]

/-- One generation keeps the clean states with boundedly many dead hosts tight. -/
private theorem exists_far_step (hm : 0 ≤ m) (h1 : OneStepLimit d v ρ m) (hd : ∀ n, 0 < d n)
    (K : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K' : ℕ, ∀ᶠ p in whp d, ∀ s : State (p.1 + 1) (v p.1), Clean s → (Dead s).card ≤ K →
      Top p.2 (ρ p.1) (far K') s ≤ κ := by
  have hcont : Tendsto (fun w => pgen m w ^ K) (𝓝[<] 1) (𝓝 1) := by
    have h2 : pgen m 1 ^ K = 1 := by simp [pgen]
    have h3 : Tendsto (fun w => pgen m w ^ K) (𝓝 1) (𝓝 (pgen m 1 ^ K)) :=
      ((continuous_pgen m).pow K).continuousAt
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨w, hw1, hw2, hw0⟩ : ∃ w : ℝ, 1 - κ / 4 < pgen m w ^ K ∧ w < 1 ∧ 0 < w := by
    have e1 := hcont.eventually (lt_mem_nhds (show 1 - κ / 4 < 1 by linarith))
    have e2 : ∀ᶠ w in 𝓝[<] (1 : ℝ), w < 1 := self_mem_nhdsWithin
    have e3 : ∀ᶠ w in 𝓝[<] (1 : ℝ), 0 < w := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    exact (e1.and (e2.and e3)).exists
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hw2
  refine ⟨K + L, ?_⟩
  filter_upwards [h1 w ⟨hw0.le, hw2.le⟩ K (κ / 4) (by positivity)] with p h2
  intro s hs hsK
  have h3 : ∀ e c, far (K + L) (step p.2 s e c) ≤ 2 * (1 - gw w (step p.2 s e c)) := by
    intro e c
    have hg := gw_mem hw0.le hw2.le (step p.2 s e c)
    by_cases h : Clean (step p.2 s e c) ∧ (Dead (step p.2 s e c)).card ≤ K + L
    · rw [far_eq_zero h.1 h.2]
      linarith
    · rw [far_eq_one h]
      by_cases hcl : Clean (step p.2 s e c)
      · have h4 : K + L < (Dead (step p.2 s e c)).card := by
          by_contra hc
          exact h ⟨hcl, not_lt.1 hc⟩
        rw [card_Dead_step] at h4
        have h5 := card_le_card (Fresh_subset_Full p.2 s e c)
        have h6 : gw w (step p.2 s e c) ≤ 1 / 2 := by
          unfold gw
          rw [ite_eq_left hcl]
          exact (pow_le_pow_of_le_one hw0.le hw2.le (by omega)).trans hL.le
        linarith
      · have h6 : gw w (step p.2 s e c) = 0 := by
          unfold gw
          rw [ite_eq_right hcl]
        rw [h6]
        norm_num
  have h4 : Top p.2 (ρ p.1) (far (K + L)) s ≤ 2 * (1 - Top p.2 (ρ p.1) (gw w) s) := by
    have h5 := Top_const_mul p.2 (ρ p.1) (fun s => 1 - gw w s) 2 s
    rw [Top_sub, Top_const (hd p.1)] at h5
    rw [← h5]
    exact ex_mono (isPW_ew _ (hd p.1)) fun e => ex_mono (isPW_cw _ (ρ p.1)) fun c => h3 e c
  have h5 := (abs_le.1 (h2 s hs hsK)).1
  have h6 : pgen m w ^ K ≤ pgen m w ^ (Full s).card :=
    pow_le_pow_of_le_one (pgen_mem hm ⟨hw0.le, hw2.le⟩).1 (pgen_mem hm ⟨hw0.le, hw2.le⟩).2
      ((card_le_card (Full_subset_Dead s)).trans hsK)
  linarith

/-- Finitely many generations keep the clean states with boundedly many dead hosts tight. -/
private theorem exists_far_iterate (hm : 0 ≤ m) (h1 : OneStepLimit d v ρ m) (hd : ∀ n, 0 < d n)
    (K t : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K' : ℕ, ∀ᶠ p in whp d, ∀ s : State (p.1 + 1) (v p.1), Clean s → (Dead s).card ≤ K →
      (Top p.2 (ρ p.1))^[t] (far K') s ≤ κ := by
  induction t generalizing κ with
  | zero =>
    refine ⟨K, Eventually.of_forall fun p s hs hsK => ?_⟩
    rw [Function.iterate_zero, id, far_eq_zero hs hsK]
    exact hκ.le
  | succ t ih =>
    obtain ⟨K1, hK1⟩ := ih (half_pos hκ)
    obtain ⟨K', hK'⟩ := exists_far_step hm h1 hd K1 (half_pos hκ)
    refine ⟨K', ?_⟩
    filter_upwards [hK1, hK'] with p h2 h3
    intro s hs hsK
    rw [Function.iterate_succ_apply]
    have h4 : ∀ s' : State (p.1 + 1) (v p.1),
        Top p.2 (ρ p.1) (far K') s' ≤ κ / 2 - (-1) * far K1 s' := by
      intro s'
      by_cases h : Clean s' ∧ (Dead s').card ≤ K1
      · rw [far_eq_zero h.1 h.2]
        have := h3 s' h.1 h.2
        linarith
      · rw [far_eq_one h]
        have h5 := Top_mono (hd p.1) p.2 (ρ p.1) (fun s => (far_mem K' s).2) s'
        rw [Top_const (hd p.1)] at h5
        linarith
    refine (iterate_Top_mono (hd p.1) p.2 (ρ p.1) t h4 s).trans ?_
    rw [iterate_Top_sub, iterate_Top_const (hd p.1), iterate_Top_const_mul]
    have := h2 s hs hsK
    linarith

/-- The generating function of the number of full hosts after finitely many generations. -/
private theorem iterate_gw (hm : 0 ≤ m) (h1 : OneStepLimit d v ρ m) (hd : ∀ n, 0 < d n) (t : ℕ) :
    ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ (K : ℕ) (κ : ℝ), 0 < κ → ∀ᶠ p in whp d,
      ∀ s : State (p.1 + 1) (v p.1), Clean s → (Dead s).card ≤ K →
        |(Top p.2 (ρ p.1))^[t] (gw w) s - (pgen m)^[t] w ^ (Full s).card| ≤ κ := by
  induction t with
  | zero =>
    intro w _ K κ hκ
    refine Eventually.of_forall fun p s hs _ => ?_
    simp only [Function.iterate_zero, id, gw, ite_eq_left hs, sub_self, abs_zero]
    exact hκ.le
  | succ t ih =>
    intro w hw K κ hκ
    have hκ3 : 0 < κ / 3 := by positivity
    obtain ⟨K', hK'⟩ := exists_far_iterate hm h1 hd K t hκ3
    have hw' := pgen_mem hm hw
    filter_upwards [hK', h1 w hw K' (κ / 3) hκ3, ih (pgen m w) hw' K (κ / 3) hκ3] with p h2 h3 h4
    intro s hs hsK
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h5 : ∀ s' : State (p.1 + 1) (v p.1),
        |Top p.2 (ρ p.1) (gw w) s' - gw (pgen m w) s'| ≤ κ / 3 - (-1) * far K' s' := by
      intro s'
      by_cases h : Clean s' ∧ (Dead s').card ≤ K'
      · rw [far_eq_zero h.1 h.2]
        have h6 := h3 s' h.1 h.2
        have h7 : gw (pgen m w) s' = pgen m w ^ (Full s').card := by
          unfold gw
          rw [ite_eq_left h.1]
        rw [h7]
        linarith
      · rw [far_eq_one h]
        have g1 := Top_mono (hd p.1) p.2 (ρ p.1) (fun s => (gw_mem hw.1 hw.2 s).2) s'
        have g2 := Top_mono (hd p.1) p.2 (ρ p.1) (fun s => (gw_mem hw.1 hw.2 s).1) s'
        rw [Top_const (hd p.1)] at g1 g2
        have g3 := gw_mem hw'.1 hw'.2 s'
        rw [abs_le]
        constructor <;> linarith [g3.1, g3.2]
    have h6 : (Top p.2 (ρ p.1))^[t] (Top p.2 (ρ p.1) (gw w)) s -
        (Top p.2 (ρ p.1))^[t] (gw (pgen m w)) s ≤ κ / 3 + κ / 3 := by
      rw [← iterate_Top_sub]
      refine (iterate_Top_mono (hd p.1) p.2 (ρ p.1) t (fun s' => (abs_le.1 (h5 s')).2) s).trans ?_
      rw [iterate_Top_sub, iterate_Top_const (hd p.1), iterate_Top_const_mul]
      have := h2 s hs hsK
      linarith
    have h7 : (Top p.2 (ρ p.1))^[t] (gw (pgen m w)) s -
        (Top p.2 (ρ p.1))^[t] (Top p.2 (ρ p.1) (gw w)) s ≤ κ / 3 + κ / 3 := by
      rw [← iterate_Top_sub]
      refine (iterate_Top_mono (hd p.1) p.2 (ρ p.1) t (fun s' => ?_) s).trans
        (b := (Top p.2 (ρ p.1))^[t] (fun s' => κ / 3 - (-1) * far K' s') s) ?_
      · have := (abs_le.1 (h5 s')).1
        linarith
      rw [iterate_Top_sub, iterate_Top_const (hd p.1), iterate_Top_const_mul]
      have := h2 s hs hsK
      linarith
    have h8 := abs_le.1 (h4 s hs hsK)
    rw [abs_le]
    constructor <;> linarith [h8.1, h8.2]

/-- A clean state without parasites never changes. -/
private theorem Val_of_extinct {N d v : ℕ} (hd : 0 < d) (σ : Matching N d) (ρ : unitInterval)
    {u : ℝ} {s : State N v} (hs : Clean s) (hF : Full s = ∅) (hu : ((Dead s).card : ℝ) < u * N) :
    Val σ ρ u s = 0 := by
  have h0 : ∀ p, s.2 p = none := fun p => by rw [hs p, hF]; simp
  have h1 : ∀ e c, step σ s e c = s := by
    intro e c
    have hatt : ∀ j, att σ s j e = 0 := by
      intro j
      unfold att cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      unfold hits at hp
      rw [h0 p] at hp
      simp at hp
    have hfr : ∀ j, fr σ s e c j = false := by
      intro j
      unfold fr
      rw [hatt j]
      simp
    refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
    · rw [step_fst, hfr, Bool.or_false]
    · rw [step_snd, hfr, h0 p]
      rfl
  have h2 : ∀ f : State N v → ℝ, Top σ ρ f s = f s := by
    intro f
    unfold Top
    simp only [h1]
    simp only [ex_const (isPW_cw (Fin N) ρ), ex_const (isPW_ew (Particle N v) hd)]
  have h3 : ∀ t, (Top σ ρ)^[t] (goal u) s = 0 := by
    intro t
    induction t with
    | zero =>
      rw [Function.iterate_zero, id]
      unfold goal
      rw [ite_eq_right]
      push Not
      exact hu
    | succ t ih => rw [Function.iterate_succ_apply', h2, ih]
  exact tendsto_nhds_unique (tendsto_Val hd σ ρ u s) (by simp only [h3]; exact tendsto_const_nhds)

/-- The invasion probability is at most the survival probability in the limit. -/
private theorem whp_Val_le (hm : 0 ≤ m) (h1 : OneStepLimit d v ρ m) (hd : ∀ n, 0 < d n)
    (initial : (n : ℕ) → Fin (n + 1)) {z : ℝ} (hz : Tendsto (fun n => (pgen m)^[n] 0) atTop (𝓝 z))
    {u : ℝ} (hu : 0 < u) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p in whp d,
      Val p.2 (ρ p.1) u (initialState (initial p.1) : State (p.1 + 1) (v p.1)) ≤ 1 - z + κ := by
  have hκ3 : 0 < κ / 3 := by positivity
  obtain ⟨T, hT⟩ := (hz.eventually (lt_mem_nhds (show z - κ / 3 < z by linarith))).exists
  obtain ⟨K, hK⟩ := exists_far_iterate hm h1 hd 1 T hκ3
  have hbig : ∀ᶠ n : ℕ in atTop, (K : ℝ) < u * ((n + 1 : ℕ) : ℝ) :=
    (tendsto_size.const_mul_atTop hu).eventually_gt_atTop _
  filter_upwards [hK, iterate_gw hm h1 hd T 0 ⟨le_rfl, zero_le_one⟩ 1 (κ / 3) hκ3,
    whp_of_eventually hbig] with p h2 h3 h4
  set s0 : State (p.1 + 1) (v p.1) := initialState (initial p.1) with hs0
  have c0 : Clean s0 := Clean_initialState _
  have c1 : (Dead s0).card = 1 := by rw [hs0, Dead_initialState, card_singleton]
  have c2 : (Full s0).card = 1 := by rw [hs0, Full_initialState, card_singleton]
  have h5 : ∀ s : State (p.1 + 1) (v p.1),
      Val p.2 (ρ p.1) u s ≤ 1 - (gw 0 s - far K s) := by
    intro s
    have hV := (Val_mem (hd p.1) p.2 (ρ p.1) u s).2
    have hfar := (far_mem K s).1
    by_cases hc : Clean s
    · by_cases hF : Full s = ∅
      · have hg : gw 0 s = 1 := by
          unfold gw
          rw [ite_eq_left hc, hF, card_empty, pow_zero]
        rw [hg]
        by_cases hD : (Dead s).card ≤ K
        · rw [Val_of_extinct (hd p.1) p.2 (ρ p.1) hc hF
            (lt_of_le_of_lt (Nat.cast_le.2 hD) h4)]
          linarith
        · rw [far_eq_one fun h => hD h.2]
          linarith
      · have hg : gw 0 s = 0 := by
          unfold gw
          rw [ite_eq_left hc, zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hF))]
        rw [hg]
        linarith
    · have hg : gw 0 s = 0 := by
        unfold gw
        rw [ite_eq_right hc]
      rw [hg]
      linarith
  rw [Val_eq_iterate (hd p.1) p.2 (ρ p.1) u T]
  refine (iterate_Top_mono (hd p.1) p.2 (ρ p.1) T h5 s0).trans ?_
  rw [iterate_Top_sub, iterate_Top_const (hd p.1), iterate_Top_sub]
  have h6 := (abs_le.1 (h3 s0 c0 c1.le)).1
  rw [c2, pow_one] at h6
  have h7 := h2 s0 c0 c1.le
  linarith

/-- With almost the survival probability the infection reaches a clean state with many full
hosts. -/
private theorem whp_le_Val (hm : 0 ≤ m) (h1 : OneStepLimit d v ρ m) (hd : ∀ n, 0 < d n)
    (initial : (n : ℕ) → Fin (n + 1)) {z : ℝ} (hz : Tendsto (fun n => (pgen m)^[n] 0) atTop (𝓝 z))
    (hz' : Tendsto (fun n => (pgen m)^[n] (1 / 2)) atTop (𝓝 z)) (M : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℕ, ∀ᶠ p in whp d, ∀ B : ℝ, 0 ≤ B →
      (∀ s : State (p.1 + 1) (v p.1), Clean s → (Dead s).card ≤ K → M ≤ (Full s).card →
        B ≤ Val p.2 (ρ p.1) 1 s) →
      B * (1 - z - κ) ≤
        Val p.2 (ρ p.1) 1 (initialState (initial p.1) : State (p.1 + 1) (v p.1)) := by
  set κ' : ℝ := κ / (3 + 4 * 2 ^ M) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hκκ : κ' * (3 + 4 * 2 ^ M) = κ := by rw [hκ']; field_simp
  obtain ⟨T, hT1, hT2, hT3⟩ := ((hz.eventually (lt_mem_nhds (show z - κ' < z by linarith))).and
    ((hz.eventually (gt_mem_nhds (show z < z + κ' by linarith))).and
      (hz'.eventually (gt_mem_nhds (show z < z + κ' by linarith))))).exists
  obtain ⟨K, hK⟩ := exists_far_iterate hm h1 hd 1 T hκ'0
  refine ⟨K, ?_⟩
  filter_upwards [hK, iterate_gw hm h1 hd T 0 ⟨le_rfl, zero_le_one⟩ 1 κ' hκ'0,
    iterate_gw hm h1 hd T (1 / 2) ⟨by norm_num, by norm_num⟩ 1 κ' hκ'0] with p h2 h3 h4
  intro B hB hBV
  set s0 : State (p.1 + 1) (v p.1) := initialState (initial p.1) with hs0
  have c0 : Clean s0 := Clean_initialState _
  have c1 : (Dead s0).card = 1 := by rw [hs0, Dead_initialState, card_singleton]
  have c2 : (Full s0).card = 1 := by rw [hs0, Full_initialState, card_singleton]
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  have h5 : ∀ s : State (p.1 + 1) (v p.1),
      B * ((1 - gw 0 s) - (2 ^ M * (gw (1 / 2) s - gw 0 s) - (-1) * far K s)) ≤
        Val p.2 (ρ p.1) 1 s := by
    intro s
    have hV := (Val_mem (hd p.1) p.2 (ρ p.1) 1 s).1
    have key : ∀ y : ℝ, y ≤ 0 → B * y ≤ Val p.2 (ρ p.1) 1 s := fun y hy =>
      (mul_nonpos_of_nonneg_of_nonpos hB hy).trans hV
    by_cases h : Clean s ∧ (Dead s).card ≤ K
    · rw [far_eq_zero h.1 h.2]
      have g1 : gw (1 / 2) s = (1 / 2 : ℝ) ^ (Full s).card := by
        unfold gw
        rw [ite_eq_left h.1]
      have g0 : gw 0 s = (0 : ℝ) ^ (Full s).card := by
        unfold gw
        rw [ite_eq_left h.1]
      rcases Nat.eq_zero_or_pos (Full s).card with h6 | h6
      · refine key _ (le_of_eq ?_)
        rw [g1, g0, h6]
        norm_num
      · rw [zero_pow h6.ne'] at g0
        rw [g0]
        by_cases hM : M ≤ (Full s).card
        · refine le_trans ?_ (hBV s h.1 h.2 hM)
          have g2 : 0 ≤ (2 : ℝ) ^ M * gw (1 / 2) s :=
            mul_nonneg h2M.le (gw_mem (by norm_num) (by norm_num) s).1
          nlinarith
        · refine key _ ?_
          rw [g1]
          have g2 : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (Full s).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_le.1 hM).le
          have g3 : (2 : ℝ) ^ M * (1 / 2) ^ M = 1 := by rw [← mul_pow]; norm_num
          have g4 : (2 : ℝ) ^ M * (1 / 2) ^ M ≤ 2 ^ M * (1 / 2 : ℝ) ^ (Full s).card := by gcongr
          linarith
    · refine key _ ?_
      rw [far_eq_one h]
      have g0 := gw_mem le_rfl zero_le_one s
      have g1 : gw 0 s ≤ gw (1 / 2) s := by
        unfold gw
        split_ifs
        · gcongr
          norm_num
        · exact le_rfl
      have g2 : 0 ≤ (2 : ℝ) ^ M * (gw (1 / 2) s - gw 0 s) :=
        mul_nonneg h2M.le (by linarith)
      linarith [g0.1]
  rw [Val_eq_iterate (hd p.1) p.2 (ρ p.1) 1 T]
  refine le_trans ?_ (iterate_Top_mono (hd p.1) p.2 (ρ p.1) T h5 s0)
  rw [iterate_Top_const_mul, iterate_Top_sub, iterate_Top_sub, iterate_Top_const (hd p.1),
    iterate_Top_sub, iterate_Top_const_mul, iterate_Top_sub, iterate_Top_const_mul]
  have h6 := abs_le.1 (h3 s0 c0 c1.le)
  have h7 := abs_le.1 (h4 s0 c0 c1.le)
  rw [c2, pow_one] at h6 h7
  have h8 := h2 s0 c0 c1.le
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h9 : (2 : ℝ) ^ M * ((Top p.2 (ρ p.1))^[T] (gw (1 / 2)) s0 -
      (Top p.2 (ρ p.1))^[T] (gw 0) s0) ≤ 2 ^ M * (4 * κ') := by
    gcongr
    linarith [h6.1, h7.2]
  have h10 : κ = 3 * κ' + 2 ^ M * (4 * κ') := by rw [← hκκ]; ring
  linarith [h6.2]

end Early

section WhpGrowth

variable {d v v' : ℕ → ℕ} {ρ : ℕ → unitInterval}

/-- Many full hosts infect everybody, with high probability uniformly over the states whose dead
hosts are at most `K` times as many as the full hosts. -/
private theorem whp_growth (hd : ∀ n, 0 < d n)
    (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) atTop (𝓝 0))
    (hdt : Tendsto d atTop atTop) {q : ℕ} (hq : ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hvlow : ∀ᶠ n in atTop, a * ((n + 1 : ℕ) : ℝ) ^ (β / 2) ≤ v n)
    (hv' : ∀ᶠ n in atTop, v' n ≤ v n) (hv't : Tendsto v' atTop atTop) {m : ℝ}
    (hm : Tendsto (fun n => (v' n : ℝ) ^ 2 / (2 * d n) + ρ n * v' n) atTop (𝓝 m))
    {l δ C K κ : ℝ} (hl : 1 < l) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hgrow : l < (1 - δ) * m)
    (hC0 : 0 ≤ C) (hC : 1 / (δ ^ 2 * m) < C * (1 - 1 / l)) (hK : K / l + 1 ≤ K) (hK0 : 0 < K)
    (hκ : 0 < κ) :
    ∀ᶠ p in whp d, ∀ s : State (p.1 + 1) (v p.1), Born s → 0 < (Full s).card →
      ((Dead s).card : ℝ) ≤ K * (Full s).card →
        1 - C / (Full s).card - κ ≤ Val p.2 (ρ p.1) 1 s := by
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hδ1).le h
    linarith
  let ψ : ℝ → ℝ := fun z => (1 - 2 * z) * (m - z) * (1 - 2 * z * K)
  have hψ : Tendsto ψ (𝓝[>] 0) (𝓝 m) := by
    have h1 : Continuous ψ := by fun_prop
    have h2 : ψ 0 = m := by simp [ψ]
    have h3 := h1.tendsto 0
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨z, z1, z2, z3, z4, z5, z6, z7⟩ : ∃ z : ℝ, l < (1 - δ) * ψ z ∧
      1 / (δ ^ 2 * ψ z) < C * (1 - 1 / l) ∧ 0 < ψ z ∧ 0 < z ∧ z < 1 / 8 ∧ z < m ∧
        z < 1 / (2 * K) := by
    have e1 := (hψ.const_mul (1 - δ)).eventually (lt_mem_nhds hgrow)
    have e2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 1 / (δ ^ 2 * ψ z) < C * (1 - 1 / l) := by
      have h1 : Tendsto (fun z => 1 / (δ ^ 2 * ψ z)) (𝓝[>] 0) (𝓝 (1 / (δ ^ 2 * m))) :=
        tendsto_const_nhds.div (hψ.const_mul (δ ^ 2)) (by positivity)
      exact h1.eventually (gt_mem_nhds hC)
    have e3 := hψ.eventually (lt_mem_nhds hm0)
    have e4 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
    have e5 : ∀ r : ℝ, 0 < r → ∀ᶠ z in 𝓝[>] (0 : ℝ), z < r := fun r hr =>
      nhdsWithin_le_nhds (gt_mem_nhds hr)
    exact (e1.and (e2.and (e3.and (e4.and ((e5 _ (by norm_num)).and ((e5 _ hm0).and
      (e5 _ (by positivity)))))))).exists
  set θ : ℝ := z ^ 2 / (16 * (m + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨ε₀, hε₀, hfinish⟩ := exists_finish_time hβ ha hvlow
  set ε : ℝ := min z (min (θ / 4) (min ε₀ (1 / 8))) with hεdef
  have hε : 0 < ε := lt_min z4 (lt_min (by positivity) (lt_min hε₀ (by norm_num)))
  have hεz : ε ≤ z := min_le_left _ _
  have hεθ : 4 * ε ≤ θ := by
    have : ε ≤ θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεε : ε ≤ ε₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε8 : 8 * ε ≤ 1 := by
    have : ε ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨η, hη, hsparse⟩ := whp_sparse hlim hε
  set γ : ℝ := min (η / (2 * K)) 1 with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) one_pos
  obtain ⟨γ₁, hγ₁, hmix⟩ := whp_mixing hdt hγ0 (min_le_right _ _)
    (η := min (η / 2) (γ / 24)) (lt_min (by positivity) (by positivity)) (min_le_right _ _)
  have hg0 : 0 < min γ₁ 1 := lt_min hγ₁ one_pos
  have hdtr : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hdt
  have hvtr : Tendsto (fun n => (v' n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hv't
  have hqd : ∀ᶠ n in atTop, (q : ℝ) / d n < z / 16 :=
    (tendsto_const_nhds.div_atTop hdtr).eventually (gt_mem_nhds (by positivity))
  have hqv : ∀ᶠ n in atTop, (q : ℝ) / v' n < z :=
    (tendsto_const_nhds.div_atTop hvtr).eventually (gt_mem_nhds z4)
  filter_upwards [hsparse, hmix, hq, whp_of_eventually hv',
    whp_of_eventually (hv't.eventually_gt_atTop 0), whp_of_eventually hqd, whp_of_eventually hqv,
    whp_of_eventually (hm.eventually (lt_mem_nhds (show m - z < m by linarith))),
    whp_of_eventually (hm.eventually (gt_mem_nhds (show m < m + 1 by linarith))),
    whp_of_eventually (hfinish ε hε hεε (min γ₁ 1) κ hg0 hκ)] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨t, t1, t2, t3⟩ := h10
  intro s hs hF hDK
  refine Val_ge_growth (hd p.1) h1 hε (ρ p.1) h3 h4 h5 z4 z5.le h6.le h7.le rfl (θ := θ) ?_ hεθ
    (L := ψ z) hl hδ0 hδ1.le ?_ z3 z1.le hK hK0 hC0 z2.le hκ.le ?_ _ s rfl hs hF hDK
  · calc θ * ((v' p.1 : ℝ) ^ 2 / (2 * d p.1) + ρ p.1 * v' p.1) ≤ θ * (m + 1) := by gcongr
      _ = z ^ 2 / 16 := by rw [hθ]; field_simp
  · have k1 : 0 ≤ 1 - 2 * z * K := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * K)).1 z7
      linarith
    have k2 : 1 - 2 * z * K ≤ 1 - 2 * ε * K := by
      have := mul_le_mul_of_nonneg_right hεz hK0.le
      linarith
    have k3 : 0 ≤ 1 - 2 * z := by linarith
    have k4 : 0 ≤ (v' p.1 : ℝ) ^ 2 / (2 * d p.1) + ρ p.1 * v' p.1 := by linarith
    calc ψ z ≤ (1 - 2 * z) * ((v' p.1 : ℝ) ^ 2 / (2 * d p.1) + ρ p.1 * v' p.1) *
          (1 - 2 * z * K) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8.le k3) k1
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (mul_nonneg k3 k4)
  · intro s' hs' hbig hDK'
    have hdens : γ * ((p.1 + 1 : ℕ) : ℝ) ≤ (Full s').card := by
      calc γ * ((p.1 + 1 : ℕ) : ℝ) ≤ η / (2 * K) * ((p.1 + 1 : ℕ) : ℝ) := by
            gcongr
            exact min_le_left _ _
        _ ≤ _ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
    have k := Val_ge_of_dense (hd p.1) h1 hε hε8 (ρ p.1) s' hs' (min_le_right _ _)
      (fun J hJ => (h2 (Full s') J hdens fun j hj => (hJ j hj).trans_le (by
        gcongr
        exact min_le_left _ _)).trans (by
          gcongr
          exact min_le_left _ _)) t t1 t2
    linarith

end WhpGrowth

section Assembly

variable {d v : ℕ → ℕ} {ρ : ℕ → unitInterval} {β : ℝ}

private theorem Clean.born {N v : ℕ} {s : State N v} (hs : Clean s) : Born s := by
  intro p i hp
  by_cases h : p.1 ∈ Full s
  · exact (mem_Full.1 h).1
  · rw [hs p, ite_eq_right h] at hp
    exact absurd hp (by simp)

/-- Limits of the values of the initial states are limits of the invasion probabilities. -/
private theorem tendsto_invasionProb_of_whp (hd : ∀ n, 0 < d n)
    (heven : ∀ n, Even ((n + 1) * d n)) (initial : (n : ℕ) → Fin (n + 1)) {u L : ℝ}
    (hL : 0 ≤ L ∧ L ≤ 1) (h : ∀ κ : ℝ, 0 < κ → ∀ᶠ p in whp d,
      |Val p.2 (ρ p.1) u (initialState (initial p.1) : State (p.1 + 1) (v p.1)) - L| ≤ κ) :
    Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 L) := by
  have h1 : (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) = fun n =>
      (∑ σ : Matching (n + 1) (d n),
        Val σ (ρ n) u (initialState (initial n) : State (n + 1) (v n))) /
        (Fintype.card (Matching (n + 1) (d n)) : ℝ) :=
    funext fun n => invasionProb_eq (hd n) (ρ n) (initial n) u
  rw [h1]
  exact tendsto_average (f := fun n σ =>
    Val σ (ρ n) u (initialState (initial n) : State (n + 1) (v n)))
    (fun n σ => Val_mem (hd n) σ (ρ n) u _) hL (fun n => card_matching_pos (heven n)) h

private theorem tendsto_sq_div {c : ℝ}
    (h : Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 c)) :
    Tendsto (fun n => (v n : ℝ) ^ 2 / d n) atTop (𝓝 (c ^ 2)) :=
  (h.pow 2).congr fun n => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Offspring of order `≥ r * √(d n)` is eventually bounded below by `a * (n + 1) ^ (β / 2)`. -/
private theorem exists_offspring_bound (hd : Asymptotics.IsTheta atTop (fun n => (d n : ℝ))
      (fun n => ((n + 1 : ℕ) : ℝ) ^ β)) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ n in atTop, r * Real.sqrt (d n) ≤ v n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a * ((n + 1 : ℕ) : ℝ) ^ (β / 2) ≤ v n := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_degree_bounds hd
  refine ⟨r * Real.sqrt a, by positivity, ?_⟩
  filter_upwards [h, hab] with n h1 h2
  refine le_trans ?_ h1
  rw [mul_assoc]
  gcongr
  refine Real.le_sqrt_of_sq_le ?_
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h3 : (((n + 1 : ℕ) : ℝ) ^ (β / 2)) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, Real.sq_sqrt ha.le, h3]
  exact h2.1

/-- In the supercritical regime the infection reaches every host with almost the survival
probability. -/
private theorem whp_supercritical (hd : ∀ n, 0 < d n)
    (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) atTop (𝓝 0))
    (hdt : Tendsto d atTop atTop) {q : ℕ} (hq : ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q)
    (hβ : 0 < β) {a : ℝ} (ha : 0 < a)
    (hvlow : ∀ᶠ n in atTop, a * ((n + 1 : ℕ) : ℝ) ^ (β / 2) ≤ v n) (hv : Tendsto v atTop atTop)
    {m : ℝ} (hm : Tendsto (fun n => (v n : ℝ) ^ 2 / (2 * d n) + ρ n * v n) atTop (𝓝 m))
    (hm1 : 1 < m) (h1 : OneStepLimit d v ρ m) (initial : (n : ℕ) → Fin (n + 1)) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : Tendsto (fun n => (pgen m)^[n] 0) atTop (𝓝 z))
    (hz' : Tendsto (fun n => (pgen m)^[n] (1 / 2)) atTop (𝓝 z)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p in whp d, 1 - z - κ₀ ≤
      Val p.2 (ρ p.1) 1 (initialState (initial p.1) : State (p.1 + 1) (v p.1)) := by
  have hm0 : 0 < m := by linarith
  set κ : ℝ := min (κ₀ / 3) (1 / 4) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ3 : 3 * κ ≤ κ₀ := by
    have : κ ≤ κ₀ / 3 := min_le_left _ _
    linarith
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  set l : ℝ := (1 + m) / 2 with hl
  have hl1 : 1 < l := by rw [hl]; linarith
  set δ : ℝ := (m - 1) / (4 * m) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by linarith)]
    linarith
  have hgrow : l < (1 - δ) * m := by
    have : (1 - δ) * m = m - (m - 1) / 4 := by rw [hδ]; field_simp
    rw [this, hl]
    linarith
  have hl' : 0 < 1 - 1 / l := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hl1
  set C : ℝ := (1 / (δ ^ 2 * m) + 1) / (1 - 1 / l) with hC
  have hC0 : 0 ≤ C := by positivity
  have hCl : 1 / (δ ^ 2 * m) < C * (1 - 1 / l) := by
    rw [hC, div_mul_cancel₀ _ hl'.ne']
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (C / κ))
  have hM0 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM0' : 0 < M := by exact_mod_cast hM0
  have hCM : C / M ≤ κ := by
    rw [div_le_iff₀ hM0]
    have := (le_max_right _ _).trans_lt hM
    rw [div_lt_iff₀ hκ] at this
    linarith
  obtain ⟨K₁, hK₁⟩ := whp_le_Val hm0.le h1 hd initial hz hz' M hκ
  set K : ℝ := max K₁ (l / (l - 1)) with hK
  have hl2 : 0 < l - 1 := by linarith
  have hK2 : l / (l - 1) ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK2
  have hKl : K / l + 1 ≤ K := by
    rw [div_le_iff₀ hl2] at hK2
    have hl0 : 0 < l := by linarith
    rw [div_add_one hl0.ne', div_le_iff₀ hl0]
    linarith
  filter_upwards [hK₁, whp_growth hd hlim hdt hq hβ ha hvlow (Eventually.of_forall fun n => le_rfl)
    hv hm hl1 hδ0 hδ1 hgrow hC0 hCl hKl hK0 hκ] with p h2 h3
  have h4 := h2 (1 - 2 * κ) (by linarith) fun s hs hsK hsM => by
    have hF : 0 < (Full s).card := by omega
    have hF1 : (1 : ℝ) ≤ (Full s).card := by exact_mod_cast hF
    have hMF : (M : ℝ) ≤ (Full s).card := by exact_mod_cast hsM
    have h5 := h3 s hs.born hF (by
      calc ((Dead s).card : ℝ) ≤ K₁ := by exact_mod_cast hsK
        _ ≤ K := le_max_left _ _
        _ ≤ K * (Full s).card := le_mul_of_one_le_right hK0.le hF1)
    have h6 : C / (Full s).card ≤ C / M := by gcongr
    linarith
  refine le_trans ?_ h4
  nlinarith

/-- With many more than `√(d n)` offspring the infection reaches every host. -/
private theorem whp_strong (hd : ∀ n, 0 < d n)
    (hlim : Tendsto (fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(d n : ℝ))) atTop (𝓝 0))
    (hdt : Tendsto d atTop atTop) {q : ℕ} (hq : ∀ᶠ p in whp d, ∀ i j, ed p.2 {i} {j} ≤ q)
    (hβ : 0 < β) {a : ℝ} (ha : 0 < a)
    (hvlow : ∀ᶠ n in atTop, a * ((n + 1 : ℕ) : ℝ) ^ (β / 2) ≤ v n) (hv : Tendsto v atTop atTop)
    {x : ℝ} (hx : Tendsto (fun n => (ρ n : ℝ) * v n) atTop (𝓝 x))
    (hs : Tendsto (fun n => Real.sqrt (d n) / (v n : ℝ)) atTop (𝓝 0))
    (initial : (n : ℕ) → Fin (n + 1)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p in whp d, 1 - κ ≤
      Val p.2 (ρ p.1) 1 (initialState (initial p.1) : State (p.1 + 1) (v p.1)) := by
  set m : ℝ := max 8 (18 / κ) with hm
  have hm8 : 8 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hCκ : 9 / m ≤ κ / 2 := by
    rw [div_le_iff₀ hm0]
    have : 18 / κ ≤ m := le_max_right _ _
    rw [div_le_iff₀ hκ] at this
    linarith
  set A : ℝ := Real.sqrt (2 * m) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hA2 : A ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hsq : Tendsto (fun n => Real.sqrt (d n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hdt)
  let v' : ℕ → ℕ := fun n => ⌊A * Real.sqrt (d n)⌋₊
  have hv't : Tendsto v' atTop atTop :=
    tendsto_nat_floor_atTop.comp (hsq.const_mul_atTop hA0)
  have hv'd : Tendsto (fun n => (v' n : ℝ) / Real.sqrt (d n)) atTop (𝓝 A) :=
    (tendsto_nat_floor_mul_div_atTop hA0.le).comp hsq
  have hvpos := hv.eventually_gt_atTop 0
  have hv'v : Tendsto (fun n => (v' n : ℝ) / v n) atTop (𝓝 0) := by
    have h1 := hv'd.mul hs
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : Real.sqrt (d n) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd n)).ne'
    field_simp
  have hle : ∀ᶠ n in atTop, v' n ≤ v n := by
    filter_upwards [hv'v.eventually (gt_mem_nhds one_pos), hvpos] with n h1 h2
    have h3 : (0 : ℝ) < v n := by exact_mod_cast h2
    rw [div_lt_one h3] at h1
    exact_mod_cast h1.le
  have hρ : Tendsto (fun n => (ρ n : ℝ) * v' n) atTop (𝓝 0) := by
    have h1 := hx.mul hv'v
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hvpos] with n h2
    have h3 : (v n : ℝ) ≠ 0 := by positivity
    field_simp
  have hmlim : Tendsto (fun n => (v' n : ℝ) ^ 2 / (2 * d n) + ρ n * v' n) atTop (𝓝 m) := by
    have h1 := ((tendsto_sq_div hv'd).div_const 2).add hρ
    have h2 : A ^ 2 / 2 + 0 = m := by rw [hA2]; ring
    rw [h2] at h1
    refine h1.congr fun n => ?_
    rw [div_div, mul_comm (d n : ℝ) 2]
  have hC : 1 / ((1 / 2 : ℝ) ^ 2 * m) < 9 / m * (1 - 1 / 2) := by
    have e1 : 1 / ((1 / 2 : ℝ) ^ 2 * m) = 4 / m := by field_simp; norm_num
    have e2 : 9 / m * (1 - 1 / 2) = (9 / 2) / m := by ring
    rw [e1, e2]
    gcongr
    norm_num
  filter_upwards [whp_growth hd hlim hdt hq hβ ha hvlow hle hv't hmlim (l := 2) (δ := 1 / 2)
    (K := 2) one_lt_two (by norm_num) (by norm_num) (by linarith) (by positivity) hC (by norm_num)
    two_pos (half_pos hκ)] with p h1
  have h2 := h1 (initialState (initial p.1)) (Born_initialState _)
    (by rw [Full_initialState, card_singleton]; exact one_pos)
    (by rw [Full_initialState, Dead_initialState, card_singleton]; norm_num)
  rw [Full_initialState, card_singleton, Nat.cast_one, div_one] at h2
  linarith

end Assembly

/-- The invasion threshold on a regular configuration multigraph. The sequence is indexed
by `n` with `N = n + 1` hosts, so each population is nonempty; positive degrees and even
`N * d n` are the admissibility conditions for the random walk and the half-edge matching.
There is one initially infected host and `v n` offspring at each infection. All movement
choices and singleton-infection trials are independent as in Definition 2.1.

Assume `d n = Θ(N^β)`, `0 < β < 1`, `v n → ∞`, and `ρ n * v n → x ∈ [0,1]`.
If `v n = o(√(d n))`, every fixed positive-fraction invasion probability tends to zero.
If `v n ~ c √(d n)` with `c > 0`, every such probability tends to the survival probability
of the Galton–Watson process with Poisson offspring of mean `c²/2 + x`; when this mean is
at most one, that survival probability and all these invasion limits are zero.
If `√(d n) = o(v n)`, the probability of eventually infecting every host tends to one.

Source: V. Brouard and C. Pokalyuk, "Invasion of cooperative parasites in moderately
structured host populations", Stochastic Processes and their Applications 153 (2022),
221–263, https://doi.org/10.1016/j.spa.2022.06.024; arXiv:2201.02249,
Definition 2.1, Theorem 2.2 and Propositions 3.3, 4.1 and 5.1. -/
public theorem tendsto_invasionProb (d v : ℕ → ℕ) (ρ : ℕ → unitInterval)
    (initial : (n : ℕ) → Fin (n + 1)) (β : ℝ) (x : ℝ≥0)
    (hdegree : ∀ n, 0 < d n) (heven : ∀ n, Even ((n + 1) * d n))
    (hβ : 0 < β ∧ β < 1) (hx : x ≤ 1)
    (hd : Asymptotics.IsTheta atTop (fun n => (d n : ℝ))
      (fun n => ((n + 1 : ℕ) : ℝ) ^ β))
    (hv : Tendsto v atTop atTop)
    (hρv : Tendsto (fun n => (ρ n : ℝ) * v n) atTop (𝓝 (x : ℝ))) :
    (Asymptotics.IsLittleO atTop (fun n => (v n : ℝ)) (fun n => Real.sqrt (d n)) →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 0)) ∧
    (∀ c : ℝ≥0, 0 < c →
      Asymptotics.IsEquivalent atTop (fun n => (v n : ℝ))
        (fun n => (c : ℝ) * Real.sqrt (d n)) →
      (∀ u : ℝ, 0 < u → u ≤ 1 →
        Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop
          (𝓝 (1 - MathlibExt.Probability.GaltonWatson.extinctionProb
            (poissonMeasure (c ^ 2 / 2 + x))))) ∧
      (c ^ 2 / 2 + x ≤ 1 →
        (1 - MathlibExt.Probability.GaltonWatson.extinctionProb
          (poissonMeasure (c ^ 2 / 2 + x)) = 0) ∧
        ∀ u : ℝ, 0 < u → u ≤ 1 →
          Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 0))) ∧
    (Asymptotics.IsLittleO atTop (fun n => Real.sqrt (d n)) (fun n => (v n : ℝ)) →
      Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) 1) atTop (𝓝 1))
    := by
  have hdt := tendsto_degree hβ.1 hd
  have hdt' : Tendsto d atTop atTop := tendsto_natCast_atTop_iff.1 hdt
  have hlim := tendsto_size_mul_exp hβ.1 hd
  have hdN := tendsto_degree_div hβ.2 hd
  obtain ⟨q, hq1, hq2⟩ := exists_mult_limit hβ.2 hd
  have hq := whp_mult hdegree hdN hq1 hq2
  have hsqrt : ∀ n, 0 < Real.sqrt (d n) := fun n =>
    Real.sqrt_pos.2 (by exact_mod_cast hdegree n)
  -- the upper bound, for offspring numbers of order at most `√(d n)`
  have hstep : ∀ c : ℝ≥0, Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 (c : ℝ)) →
      OneStepLimit d v ρ ((c ^ 2 / 2 + x : ℝ≥0) : ℝ) := fun c hc =>
    oneStepLimit hdegree hlim hdN hq hv (tendsto_sq_div hc) hρv (by push_cast; ring)
      (NNReal.coe_nonneg _)
  have hupper : ∀ c : ℝ≥0, Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 (c : ℝ)) →
      ∀ u : ℝ, 0 < u → ∀ κ : ℝ, 0 < κ → ∀ᶠ p in whp d,
        Val p.2 (ρ p.1) u (initialState (initial p.1) : State (p.1 + 1) (v p.1)) ≤
          1 - MathlibExt.Probability.GaltonWatson.extinctionProb
            (poissonMeasure (c ^ 2 / 2 + x)) + κ := fun c hc u hu κ hκ =>
    whp_Val_le (NNReal.coe_nonneg _) (hstep c hc) hdegree initial (tendsto_iterate_pgen_zero _)
      hu hκ
  have hsub : ∀ c : ℝ≥0, Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 (c : ℝ)) →
      c ^ 2 / 2 + x ≤ 1 → ∀ u : ℝ, 0 < u →
        Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 0) := by
    intro c hc hm u hu
    refine tendsto_invasionProb_of_whp hdegree heven initial ⟨le_rfl, zero_le_one⟩ fun κ hκ => ?_
    filter_upwards [hupper c hc u hu κ hκ] with p h1
    rw [extinctionProb_eq_one hm] at h1
    rw [sub_zero, abs_of_nonneg (Val_mem (hdegree p.1) p.2 (ρ p.1) u _).1]
    linarith
  refine ⟨fun hvo u hu _ => ?_, fun c hc hvc => ?_, fun hvo => ?_⟩
  · have h0 : Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 ((0 : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_zero]
      exact hvo.tendsto_div_nhds_zero
    exact hsub 0 h0 (by simpa using hx) u hu
  · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have h0 : Tendsto (fun n => (v n : ℝ) / Real.sqrt (d n)) atTop (𝓝 (c : ℝ)) := by
      have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n =>
        (mul_pos hc' (hsqrt n)).ne')).1 hvc
      have h2 := h1.const_mul (c : ℝ)
      rw [mul_one] at h2
      refine h2.congr fun n => ?_
      have h3 := (hsqrt n).ne'
      simp only [Pi.div_apply]
      field_simp
    refine ⟨fun u hu hu1 => ?_, fun hm => ⟨?_, fun u hu _ => hsub c h0 hm u hu⟩⟩
    · by_cases hm : c ^ 2 / 2 + x ≤ 1
      · rw [extinctionProb_eq_one hm, sub_self]
        exact hsub c h0 hm u hu
      have hm1 : (1 : ℝ) < ((c ^ 2 / 2 + x : ℝ≥0) : ℝ) := by exact_mod_cast not_le.1 hm
      obtain ⟨z0, z1⟩ := extinctionProb_mem (c ^ 2 / 2 + x)
      obtain ⟨a, ha, hlow⟩ := exists_offspring_bound (v := v) hd (half_pos hc') (by
        filter_upwards [h0.eventually (lt_mem_nhds (half_lt_self hc'))] with n h1
        rw [lt_div_iff₀ (hsqrt n)] at h1
        exact h1.le)
      have hmlim : Tendsto (fun n => (v n : ℝ) ^ 2 / (2 * d n) + ρ n * v n) atTop
          (𝓝 ((c ^ 2 / 2 + x : ℝ≥0) : ℝ)) := by
        have h1 := ((tendsto_sq_div h0).div_const 2).add hρv
        have h2 : (c : ℝ) ^ 2 / 2 + x = ((c ^ 2 / 2 + x : ℝ≥0) : ℝ) := by push_cast; ring
        rw [h2] at h1
        refine h1.congr fun n => ?_
        rw [div_div, mul_comm (d n : ℝ) 2]
      refine tendsto_invasionProb_of_whp hdegree heven initial
        ⟨by linarith, by linarith⟩ fun κ hκ => ?_
      filter_upwards [hupper c h0 u hu κ hκ, whp_supercritical hdegree hlim hdt' hq hβ.1 ha hlow hv
        hmlim hm1 (hstep c h0) initial z0 (tendsto_iterate_pgen_zero _)
        (tendsto_iterate_pgen _ (by norm_num) (by norm_num)) hκ] with p h1 h2
      have h3 := h2.trans (Val_anti (hdegree p.1) p.2 (ρ p.1) hu1 _)
      rw [abs_le]
      constructor <;> linarith
    · rw [extinctionProb_eq_one hm, sub_self]
  · have h0 := hvo.tendsto_div_nhds_zero
    have hvpos := hv.eventually_gt_atTop 0
    obtain ⟨a, ha, hlow⟩ := exists_offspring_bound (v := v) hd one_pos (by
      filter_upwards [h0.eventually (gt_mem_nhds one_pos), hvpos] with n h1 h2
      have h3 : (0 : ℝ) < v n := by exact_mod_cast h2
      rw [div_lt_one h3] at h1
      linarith)
    refine tendsto_invasionProb_of_whp hdegree heven initial ⟨zero_le_one, le_rfl⟩ fun κ hκ => ?_
    filter_upwards [whp_strong hdegree hlim hdt' hq hβ.1 ha hlow hv hρv h0 initial hκ] with p h1
    have h2 := (Val_mem (hdegree p.1) p.2 (ρ p.1) 1
      (initialState (initial p.1) : State (p.1 + 1) (v p.1))).2
    rw [abs_le]
    constructor <;> linarith

end WantedExt.Biology.CooperativeParasiteInvasionWanted
