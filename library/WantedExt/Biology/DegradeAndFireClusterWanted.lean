/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.DegradeAndFireSynchrony.Model

/-!
# Delay stabilization of cluster periodic orbits in degrade-and-fire populations

Degrade-and-fire oscillators share an activator `A` with `Ȧ = m - β * A`, where `m` is the mean
repressor concentration. Each repressor decreases at unit speed and, on reaching `0` at time `t`,
is reset to `R + ν * A(t - τ)`. A cluster distribution `n : Fin K → ℕ` groups the `∑ k, n k`
oscillators into `K` clusters; in its partially synchronized subspace the members of a cluster
share one concentration. A section state is taken immediately before the oscillators at `0` fire
and carries the activator history on `[-τ, 0]`. The return map, its admissible data and the
stability notions of Definition 4.1 follow Fernandez–Tanzi §2.2, §4 and Appendix A.
-/

@[expose] public section

namespace WantedExt.Biology.DegradeAndFireClusterWanted

open WantedExt.Biology.DegradeAndFireSynchronyWanted (flowFwd Amax)

/-- The oscillators of a population with cluster distribution `n`: `⟨k, j⟩` is member `j` of
cluster `k`, which has `n k` members, so the population has `∑ k, n k` oscillators.

Source: B. Fernandez and M. Tanzi, "Feedback-delay dependence of the stability of cluster
periodic orbits in populations of degrade-and-fire oscillators with common activator",
Journal of Mathematical Biology 90 (2025), 27, §4.1,
https://doi.org/10.1007/s00285-024-02169-7; preprint arXiv:2405.07752. -/
abbrev Pop {K : ℕ} (n : Fin K → ℕ) : Type :=
  (k : Fin K) × Fin (n k)

/-- The mean repressor concentration at time `s` of one return from section data `x` with reset
values `r`: oscillator `i` is at `x i - s` up to its firing time `x i`, where it takes the left
limit `0`, and at `r i - (s - x i)` afterwards.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, equation (2),
§2.2.4 and the proof of Lemma A.1, https://doi.org/10.1007/s00285-024-02169-7. -/
noncomputable def meanTraj {K : ℕ} {n : Fin K → ℕ} (x r : Pop n → ℝ) (s : ℝ) : ℝ :=
  (∑ i, (x i - s + if x i < s then r i else 0)) / ∑ k, (n k : ℝ)

/-- The activator concentration at time `s` of one return from the section state `p`, whose
second component is the activator history, with reset values `r`: the history `p.2 s` for
`s ≤ 0`, and afterwards the solution `flowFwd` of `Ȧ = m - β * A` from `p.2 0`, with `m` the
mean repressor concentration `meanTraj p.1 r`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, equations
(2)–(3) and §2.2.4, https://doi.org/10.1007/s00285-024-02169-7. -/
noncomputable def actVal (β : ℝ) {K : ℕ} {n : Fin K → ℕ} (p : (Pop n → ℝ) × (ℝ → ℝ))
    (r : Pop n → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then p.2 s else flowFwd (meanTraj p.1 r) β s (p.2 0)

/-- Reset values of the first firing of each oscillator after the section: a solution `r` of
`r i = R + ν * actVal β p r (p.1 i - τ)`, the reset rule `R + ν * A(t - τ)` of equation (1) at
the firing time `t = p.1 i`, chosen when one exists, and `R` for every oscillator otherwise.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, equation (1)
and §2.2.4, https://doi.org/10.1007/s00285-024-02169-7. -/
noncomputable def chosenResets (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ}
    (p : (Pop n → ℝ) × (ℝ → ℝ)) : Pop n → ℝ := by
  classical
  exact if h : ∃ r : Pop n → ℝ, ∀ i, r i = R + ν * actVal β p r (p.1 i - τ)
    then Classical.choose h else fun _ => R

/-- The state at time `t` of the trajectory from the section state `p`, before any oscillator
fires a second time: with `r = chosenResets R β ν τ p`, oscillator `i` is at `p.1 i - t` up to
its firing time `p.1 i` and at `r i - (t - p.1 i)` afterwards, and the history becomes
`s ↦ actVal β p r (t + s)`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, §2.2.4,
https://doi.org/10.1007/s00285-024-02169-7. -/
noncomputable def flowAt (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ}
    (p : (Pop n → ℝ) × (ℝ → ℝ)) (t : ℝ) : (Pop n → ℝ) × (ℝ → ℝ) :=
  (fun i => if t ≤ p.1 i then p.1 i - t else chosenResets R β ν τ p i - (t - p.1 i),
    fun s => actVal β p (chosenResets R β ν τ p) (t + s))

/-- The return map to the section: the state `flowAt` at the return time
`t_R = R + ν * p.2 (-τ)`, the reset of the oscillators at `0`, which fire again then. With
`r = chosenResets R β ν τ p` and `A = actVal β p r`, an oscillator with `p.1 i < t_R` is at
`p.1 i + r i - t_R` then, which is `p.1 i + ν * (A (p.1 i - τ) - p.2 (-τ))` when `r` solves the
reset equations, as in equation (9); the new history is `s ↦ A (t_R + s)`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, §2.2.4,
equation (9) and Appendix A, https://doi.org/10.1007/s00285-024-02169-7. -/
noncomputable def returnMap (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ}
    (p : (Pop n → ℝ) × (ℝ → ℝ)) : (Pop n → ℝ) × (ℝ → ℝ) :=
  flowAt R β ν τ p (R + ν * p.2 (-τ))

/-- Admissible section data with delay `τ`: every repressor concentration lies in
`[0, R + ν * Amax R β ν]` and some is `0` (those oscillators fire now); the history lies in
`[0, Amax R β ν]` on `[-τ, 0]` (the invariant region `Q` of (6)) and is Lipschitz there with
constant `β * Amax R β ν` (Appendix A); and every concentration is below the return time
`R + ν * p.2 (-τ)`, so that every oscillator fires before the oscillators at `0` fire again.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, (6),
Lemma 2.2, §2.2.4 and Appendix A, https://doi.org/10.1007/s00285-024-02169-7. -/
def admissible (R β ν τ : ℝ) {K : ℕ} (n : Fin K → ℕ) : Set ((Pop n → ℝ) × (ℝ → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ R + ν * Amax R β ν) ∧ (∃ i, p.1 i = 0) ∧
    (∀ s ∈ Set.Icc (-τ) 0, 0 ≤ p.2 s ∧ p.2 s ≤ Amax R β ν) ∧
    (∀ s ∈ Set.Icc (-τ) 0, ∀ s' ∈ Set.Icc (-τ) 0,
      |p.2 s - p.2 s'| ≤ β * Amax R β ν * |s - s'|) ∧
    ∀ i, p.1 i < R + ν * p.2 (-τ)}

/-- The state of the partially synchronized subspace with cluster concentrations `y` and activator
history `h`: every member of cluster `k` is at `y k`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, §4.1,
https://doi.org/10.1007/s00285-024-02169-7. -/
def clusterState {K : ℕ} (n : Fin K → ℕ) (y : Fin K → ℝ) (h : ℝ → ℝ) :
    (Pop n → ℝ) × (ℝ → ℝ) :=
  (fun i => y i.1, h)

/-- `p` lies within `ε` of `q`: each repressor concentration differs by at most `ε`, and so does
the history at each time of `[-τ, 0]` (the maximum of the source's norms `‖·‖_N` and `‖·‖_0`).

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, §2.1 and
Definition 4.1, https://doi.org/10.1007/s00285-024-02169-7. -/
def Within (τ ε : ℝ) {K : ℕ} {n : Fin K → ℕ} (p q : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ i, |p.1 i - q.1 i| ≤ ε) ∧ ∀ s ∈ Set.Icc (-τ) 0, |p.2 s - q.2 s| ≤ ε

/-- `p` is a fixed point of the return map with delay `τ`: the repressor concentrations return to
their values, and so does the history on `[-τ, 0]`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, §4.1,
https://doi.org/10.1007/s00285-024-02169-7. -/
def IsFixedState (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ} (p : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  (returnMap R β ν τ p).1 = p.1 ∧ Set.EqOn (returnMap R β ν τ p).2 p.2 (Set.Icc (-τ) 0)

/-- **Fernandez–Tanzi, Definition 4.1(i).** The fixed point `q` is exponentially stable inside
its partially synchronized subspace: there are `ε₀, C > 0` and `γ ∈ (0, 1)` such that, for every
`ε ∈ (0, ε₀)`, every admissible state `p` of the subspace (the members of each cluster share one
value) in the same section (`0` wherever `q` is `0`) that lies within `ε` of `q` has admissible
return iterates, the `m`-th within `C * γ ^ m * ε` of `q`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27,
Definition 4.1(i), which asks a single return to contract by `γ`,
https://doi.org/10.1007/s00285-024-02169-7. -/
def IsExpStableInSubspace (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ}
    (q : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
    ∀ p ∈ admissible R β ν τ n, (∀ i j : Pop n, i.1 = j.1 → p.1 i = p.1 j) →
      (∀ i, q.1 i = 0 → p.1 i = 0) → Within τ ε p q →
        ∀ m : ℕ, (returnMap R β ν τ)^[m] p ∈ admissible R β ν τ n ∧
          Within τ (C * γ ^ m * ε) ((returnMap R β ν τ)^[m] p) q

/-- `p` smears at most cluster `k`: the members of every other cluster share one value, and some
member of cluster `k` is at `0`, so that the section is taken at the first firing in cluster `k`.
The members of cluster `k` then form the sub-clusters of Definition 4.1(ii), one of them at `0`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27,
Definition 4.1(ii) and Lemma 4.3, https://doi.org/10.1007/s00285-024-02169-7. -/
def SmearsCluster {K : ℕ} {n : Fin K → ℕ} (k : Fin K) (p : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ i j : Pop n, i.1 = j.1 → i.1 ≠ k → p.1 i = p.1 j) ∧ ∃ i : Pop n, i.1 = k ∧ p.1 i = 0

/-- The weighted closeness of Definition 4.1(ii) for smearing cluster `k`: the members of the
other clusters, and the history at each time of `[-τ, 0]`, differ from `q` by at most `ε`, and
`C₁` times the difference at each member of cluster `k` is at most `ε`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27,
Definition 4.1(ii), https://doi.org/10.1007/s00285-024-02169-7. -/
def SmearWithin (τ C₁ ε : ℝ) {K : ℕ} {n : Fin K → ℕ} (k : Fin K)
    (p q : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ i, i.1 ≠ k → |p.1 i - q.1 i| ≤ ε) ∧ (∀ i, i.1 = k → C₁ * |p.1 i - q.1 i| ≤ ε) ∧
    ∀ s ∈ Set.Icc (-τ) 0, |p.2 s - q.2 s| ≤ ε

/-- **Fernandez–Tanzi, Definition 4.1(ii).** The fixed point `q`, taken at a section where
cluster `k` fires, is exponentially stable with respect to small perturbations that smear cluster
`k`: there are `ε₀, C₁, C₂ > 0` and `γ ∈ (0, 1)` such that, for every `ε ∈ (0, ε₀)`, every
admissible state `p` that smears at most cluster `k` and satisfies `SmearWithin τ C₁ ε k p q` has
admissible return iterates, the `m`-th satisfying `SmearWithin τ C₁ (C₂ * γ ^ m * ε) k`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27,
Definition 4.1(ii), https://doi.org/10.1007/s00285-024-02169-7. -/
def IsExpStableToSmearing (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ} (k : Fin K)
    (q : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
    ∀ p ∈ admissible R β ν τ n, SmearsCluster k p → SmearWithin τ C₁ ε k p q →
      ∀ m : ℕ, (returnMap R β ν τ)^[m] p ∈ admissible R β ν τ n ∧
        SmearWithin τ C₁ (C₂ * γ ^ m * ε) k ((returnMap R β ν τ)^[m] p) q

/-- The fixed point `q`, taken at a section where cluster `k` fires, is unstable with respect to
some arbitrarily small perturbations of cluster `k`: for some `ε > 0`, every `δ > 0` admits an
admissible state `p` within `δ` of `q` that smears at most cluster `k` and has a return iterate,
reached through admissible iterates, that is not within `ε` of `q`.

Source: B. Fernandez and M. Tanzi, Journal of Mathematical Biology 90 (2025), 27, Lemma 4.3 and
Theorem 4.4(i), https://doi.org/10.1007/s00285-024-02169-7. -/
def IsUnstableToSmearing (R β ν τ : ℝ) {K : ℕ} {n : Fin K → ℕ} (k : Fin K)
    (q : (Pop n → ℝ) × (ℝ → ℝ)) : Prop :=
  ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ p ∈ admissible R β ν τ n, SmearsCluster k p ∧ Within τ δ p q ∧
    ∃ m : ℕ, (∀ j < m, (returnMap R β ν τ)^[j] p ∈ admissible R β ν τ n) ∧
      ¬ Within τ ε ((returnMap R β ν τ)^[m] p) q

/-- **Fernandez–Tanzi, Theorem 4.4.** Let `R, β, ν > 0` satisfy the order-preservation condition
(8), `ν < β / (1 + β * R)`, and let `n` be a cluster distribution whose clusters are nonempty.
Suppose that, at zero delay, the cluster state with pairwise distinct cluster concentrations `y`
and activator value `A₀` is an admissible fixed point of the return map and is exponentially
stable inside its partially synchronized subspace (Definition 4.1(i)). For `q : ℕ`, the
distribution `fun l => q * n l` scales every cluster by `q`, and its cluster state with the same
`y` and `A₀` is the scaled fixed point. Each cluster `k` is examined at the section where it
fires, the state `flowAt` at its firing time `y k`. Then:

1. there is `q₀ : ℕ` such that, at zero delay and for every `q > q₀`, the scaled fixed point is,
   at the section of each cluster `k`, unstable with respect to some arbitrarily small
   perturbations of cluster `k`;
2. there is `τ₀ ∈ (0, R]` such that, for every `q ≥ 1`, the scaled fixed point continues to
   small delays: there are cluster concentrations `yc τ` and histories `hc τ`, with `yc` and
   `τ ↦ hc τ 0` continuous on `[0, τ₀)` and equal to `y` and `A₀` at `τ = 0`, such that, for
   every `τ ∈ (0, τ₀)`, the scaled cluster state with `yc τ` and `hc τ` is an admissible fixed
   point of the return map with delay `τ` and, at the section of each cluster `k` (time
   `yc τ k`), is exponentially stable with respect to small perturbations that smear cluster `k`
   (Definition 4.1(ii)).

Section data carry the activator history on `[-τ, 0]`, as in the source's §4, and are admissible
in the sense of `admissible`, the assumptions of its Appendix A.

Source: B. Fernandez and M. Tanzi, "Feedback-delay dependence of the stability of cluster
periodic orbits in populations of degrade-and-fire oscillators with common activator",
Journal of Mathematical Biology 90 (2025), 27, Theorem 4.4, with Definition 4.1, §4.5 and
Appendix A, https://doi.org/10.1007/s00285-024-02169-7; preprint arXiv:2405.07752,
https://doi.org/10.48550/arXiv.2405.07752. -/
public theorem_wanted delay_stabilization_of_cluster_periodic_orbits
    (R β ν : ℝ) (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hO : ν < β / (1 + β * R))
    {K : ℕ} (n : Fin K → ℕ) (hn : ∀ k, 0 < n k) (y : Fin K → ℝ) (A₀ : ℝ)
    (hy : Function.Injective y)
    (hadm : clusterState n y (fun _ => A₀) ∈ admissible R β ν 0 n)
    (hfix : IsFixedState R β ν 0 (clusterState n y (fun _ => A₀)))
    (hstab : IsExpStableInSubspace R β ν 0 (clusterState n y (fun _ => A₀))) :
    (∃ q₀ : ℕ, ∀ q : ℕ, q₀ < q → ∀ k : Fin K,
      IsUnstableToSmearing R β ν 0 k
        (flowAt R β ν 0 (clusterState (fun l => q * n l) y (fun _ => A₀)) (y k))) ∧
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ R ∧ ∀ q : ℕ, 0 < q →
      ∃ yc : ℝ → Fin K → ℝ, ∃ hc : ℝ → ℝ → ℝ,
        ContinuousOn yc (Set.Ico 0 τ₀) ∧ yc 0 = y ∧
        ContinuousOn (fun τ => hc τ 0) (Set.Ico 0 τ₀) ∧ hc 0 0 = A₀ ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          clusterState (fun l => q * n l) (yc τ) (hc τ) ∈
              admissible R β ν τ (fun l => q * n l) ∧
            IsFixedState R β ν τ (clusterState (fun l => q * n l) (yc τ) (hc τ)) ∧
            ∀ k : Fin K, IsExpStableToSmearing R β ν τ k
              (flowAt R β ν τ (clusterState (fun l => q * n l) (yc τ) (hc τ)) (yc τ k))

end WantedExt.Biology.DegradeAndFireClusterWanted
