/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import MathlibExt.Combinatorics.Graph.Blob
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Counting level-1 phylogenetic networks

Bouvel, Gambette and Mansouri count rooted and unrooted level-1 phylogenetic networks (galled
trees) with labelled leaves through their exponential generating functions, which satisfy
equations of the form `F = z φ(F)`, and derive exact and asymptotic counts and the asymptotic
normality of the numbers of cycles and of edges on cycles.

* Rooted networks are the `RootedBinaryNetwork`s of `Domains.Biology.Phylogenetics.TreeOfBlobs`
  with no multiple arcs, no redundant blob and at most one reticulation in each blob
  (`IsRootedLevelOne`); unrooted networks are loopless connected multigraphs with degrees `3`
  and `1`, the leaves labelled, each blob with at least two vertices meeting at least three cut
  edges and being a cycle (`IsUnrootedLevelOne`). Blobs and cut edges are those of
  `MathlibExt.Combinatorics.Graph.Blob`.
* Networks are counted up to isomorphism fixing every leaf label (`rootedCount`,
  `unrootedCount`), and a random network of fixed size is a uniformly random isomorphism class
  (`uniformProb`); the numbers of cycles and of edges on cycles are invariant under isomorphism,
  so an event about them is the set of classes containing a network with that value.
* `levelOne_network_counts` states Theorems 4.1 and 5.1 and Propositions 4.2, 4.3, 5.3 and 5.5 of
  the source.

Source: M. Bouvel, P. Gambette and M. Mansouri, "Counting phylogenetic networks of level 1 and
2", Journal of Mathematical Biology 81 (2020), 1357–1395, doi:10.1007/s00285-020-01543-5; read as
arXiv:1909.10460v3, whose numbering is used here: Section 2 (definitions), Table 2, Theorem 4.1,
Propositions 4.2 and 4.3, Theorem 5.1 and Propositions 5.3 and 5.5.
-/

@[expose] public section

namespace WantedExt.Biology.LevelOneNetworkCountWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs
open Filter Topology Asymptotics PowerSeries ProbabilityTheory
open scoped Nat

/-! ### Rooted level-1 networks -/

/-- **Rooted level-1 network** (Bouvel, Gambette and Mansouri, Section 2.1). A rooted binary
phylogenetic network `N` (`RootedBinaryNetwork`: a finite directed acyclic multigraph with a root
of in-degree `0` and out-degree `2`, leaves of in-degree `1` and out-degree `0` labelled bijectively
by `X`, and other vertices of in-degree `1` and out-degree `2` or of in-degree `2` and out-degree
`1`) is a rooted level-1 network when

* it has no multiple arcs: two edges with the same parent and the same child are equal;
* it has no redundant blob: every blob `H` (bridgeless component) of its underlying multigraph
  with at least two vertices is the tail end of at least two cut edges, that is, at least two cut
  edges of the underlying multigraph have their parent in `H` and their child outside `H`;
* it has level at most `1`: every blob contains at most one reticulation, a vertex of
  in-degree `2`. -/
def IsRootedLevelOne {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E) :
    Prop :=
  (∀ e f : E, N.src e = N.src f → N.tgt e = N.tgt f → e = f) ∧
    (∀ H : Graph V E, N.toGraph.IsBlob H → H.vertexSet.Nontrivial →
      2 ≤ Nat.card {e : E // N.toGraph.IsBridge e ∧ N.src e ∈ H.vertexSet ∧
        N.tgt e ∉ H.vertexSet}) ∧
    ∀ H : Graph V E, N.toGraph.IsBlob H →
      Nat.card {v : V // v ∈ H.vertexSet ∧ Nat.card {e : E // N.tgt e = v} = 2} ≤ 1

/-- **Presentations of rooted level-1 networks** with leaves labelled by `Fin n`: a rooted
level-1 network on the vertex set `Fin a` and the edge set `Fin b`, for some `a` and `b`. -/
def RootedModel (n : ℕ) : Type :=
  Σ a b : ℕ, {N : RootedBinaryNetwork (Fin n) (Fin a) (Fin b) // IsRootedLevelOne N}

/-- **Isomorphism of rooted networks fixing the leaf labels**: bijections of the vertices and of
the edges that carry parents to parents, children to children, the root to the root and each
labelled leaf to the leaf with the same label. -/
def RootedIso {n : ℕ} (p q : RootedModel n) : Prop :=
  ∃ (fv : Fin p.1 ≃ Fin q.1) (fe : Fin p.2.1 ≃ Fin q.2.1),
    (∀ e, q.2.2.1.src (fe e) = fv (p.2.2.1.src e)) ∧
      (∀ e, q.2.2.1.tgt (fe e) = fv (p.2.2.1.tgt e)) ∧
      fv p.2.2.1.root = q.2.2.1.root ∧ ∀ x, fv (p.2.2.1.leaf x) = q.2.2.1.leaf x

/-- **Number `r_n` of rooted level-1 networks with `n` labelled leaves**, up to isomorphism fixing
the leaf labels. On a single leaf the only network is the one-vertex network (Bouvel, Gambette
and Mansouri, Section 2.1), so `r_1 = 1`. -/
noncomputable def rootedCount (n : ℕ) : ℕ :=
  if n = 1 then 1 else Nat.card (Quot (RootedIso (n := n)))

/-- **Number of cycles** of a rooted network: its blobs with at least two vertices. -/
noncomputable def rootedCycleCount {n : ℕ} (p : RootedModel n) : ℕ :=
  Nat.card {H : Graph (Fin p.1) (Fin p.2.1) //
    p.2.2.1.toGraph.IsBlob H ∧ H.vertexSet.Nontrivial}

/-- **Number of arcs on cycles** of a rooted network: the edges of its blobs with at least two
vertices. -/
noncomputable def rootedCycleArcCount {n : ℕ} (p : RootedModel n) : ℕ :=
  Nat.card {e : Fin p.2.1 // ∃ H : Graph (Fin p.1) (Fin p.2.1),
    p.2.2.1.toGraph.IsBlob H ∧ H.vertexSet.Nontrivial ∧ e ∈ H.edgeSet}

/-! ### Unrooted level-1 networks -/

/-- **Unrooted level-1 network** (Bouvel, Gambette and Mansouri, Section 2.2). A multigraph `G` on
the vertex set `V` and the edge set `E`, with leaf labelling `leaf : X → V`, is an unrooted
level-1 network on `X` when

* every element of `V` is a vertex and every element of `E` is an edge of `G`;
* `G` is loopless and connected;
* every vertex has degree `3` or `1`, the degree being its number of incident edges, and the
  vertices of degree `1`, the leaves, are labelled bijectively by `X` through `leaf`;
* every blob `H` (bridgeless component) of `G` with at least two vertices meets at least three
  cut edges, edges with exactly one end in `H`;
* every blob with at least two vertices is a cycle: each of its vertices lies on exactly two of
  its edges. -/
def IsUnrootedLevelOne {X V E : Type*} (G : Graph V E) (leaf : X → V) : Prop :=
  G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ (∀ e x, ¬ G.IsLink e x x) ∧
    G.toSimpleGraph.Connected ∧ Function.Injective leaf ∧
    (∀ v, Nat.card {e // G.Inc e v} = 3 ∨ Nat.card {e // G.Inc e v} = 1) ∧
    (∀ v, v ∈ Set.range leaf ↔ Nat.card {e // G.Inc e v} = 1) ∧
    (∀ H : Graph V E, G.IsBlob H → H.vertexSet.Nontrivial →
      3 ≤ Nat.card {e // e ∈ G.edgeCut H.vertexSet ∧ G.IsBridge e}) ∧
    ∀ H : Graph V E, G.IsBlob H → H.vertexSet.Nontrivial →
      ∀ v ∈ H.vertexSet, Nat.card {e // H.Inc e v} = 2

/-- **Presentations of unrooted level-1 networks** with leaves labelled by `Fin n`: an unrooted
level-1 network on the vertex set `Fin a` and the edge set `Fin b`, for some `a` and `b`. -/
def UnrootedModel (n : ℕ) : Type :=
  Σ a b : ℕ, {p : Graph (Fin a) (Fin b) × (Fin n → Fin a) // IsUnrootedLevelOne p.1 p.2}

/-- **Isomorphism of unrooted networks fixing the leaf labels**: bijections of the vertices and of
the edges that preserve the ends of every edge and carry each labelled leaf to the leaf with the
same label. -/
def UnrootedIso {n : ℕ} (p q : UnrootedModel n) : Prop :=
  ∃ (fv : Fin p.1 ≃ Fin q.1) (fe : Fin p.2.1 ≃ Fin q.2.1),
    (∀ e x y, p.2.2.1.1.IsLink e x y ↔ q.2.2.1.1.IsLink (fe e) (fv x) (fv y)) ∧
      ∀ i, fv (p.2.2.1.2 i) = q.2.2.1.2 i

/-- **Number `g_n` of unrooted level-1 networks with `n + 1` labelled leaves**, up to isomorphism
fixing the leaf labels. -/
noncomputable def unrootedCount (n : ℕ) : ℕ :=
  Nat.card (Quot (UnrootedIso (n := n + 1)))

/-- **Number of cycles** of an unrooted network: its blobs with at least two vertices. -/
noncomputable def unrootedCycleCount {n : ℕ} (p : UnrootedModel n) : ℕ :=
  Nat.card {H : Graph (Fin p.1) (Fin p.2.1) // p.2.2.1.1.IsBlob H ∧ H.vertexSet.Nontrivial}

/-- **Number of edges on cycles** of an unrooted network: the edges of its blobs with at least two
vertices. -/
noncomputable def unrootedCycleEdgeCount {n : ℕ} (p : UnrootedModel n) : ℕ :=
  Nat.card {e : Fin p.2.1 // ∃ H : Graph (Fin p.1) (Fin p.2.1),
    p.2.2.1.1.IsBlob H ∧ H.vertexSet.Nontrivial ∧ e ∈ H.edgeSet}

/-! ### Generating functions and random networks -/

/-- **Exponential generating function** `∑_{n ≥ 1} c_n z^n / n!` of a sequence `c`, as a formal
power series over `ℚ` with constant coefficient `0`. -/
noncomputable def egf (c : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (c n : ℚ) / (n ! : ℚ)

/-- **Probability of an event under the uniform law on isomorphism classes.** For a relation `r`
on presentations `P` and a statistic `Y : P → ℕ`, the probability that a uniformly random class of
`Quot r` contains a presentation whose statistic lies in `S`. -/
noncomputable def uniformProb {P : Type} (r : P → P → Prop) (Y : P → ℕ) (S : Set ℕ) : ℝ :=
  (Nat.card {c : Quot r // ∃ p, Quot.mk r p = c ∧ Y p ∈ S} : ℝ) / (Nat.card (Quot r) : ℝ)

/-- **Mean** of the statistic `Y` under the uniform law on the classes of `Quot r`. -/
noncomputable def uniformMean {P : Type} (r : P → P → Prop) (Y : P → ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * uniformProb r Y {k}

/-- **Variance** of the statistic `Y` under the uniform law on the classes of `Quot r`. -/
noncomputable def uniformVariance {P : Type} (r : P → P → Prop) (Y : P → ℕ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) - uniformMean r Y) ^ 2 * uniformProb r Y {k}

/-- **Asymptotic normality** of statistics `Y_n` of uniformly random classes of `Quot (r n)`: for
some constants `μ` and `σ²`, `E Y_n = μ n + O(1)` and `Var Y_n = σ² n + O(1)`, and
`(Y_n - E Y_n) / √(Var Y_n)` converges in distribution to the standard normal law, that is, for
every real `x` the probability that it is at most `x` tends to the standard normal distribution
function at `x`. -/
def IsAsymptoticallyNormal {P : ℕ → Type} (r : ∀ n, P n → P n → Prop) (Y : ∀ n, P n → ℕ) :
    Prop :=
  ∃ μ σ2 : ℝ,
    (fun n : ℕ => uniformMean (r n) (Y n) - μ * n) =O[atTop] (fun _ => (1 : ℝ)) ∧
      (fun n : ℕ => uniformVariance (r n) (Y n) - σ2 * n) =O[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => uniformProb (r n) (Y n)
        {k | ((k : ℝ) - uniformMean (r n) (Y n)) / Real.sqrt (uniformVariance (r n) (Y n)) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 1) x))

/-- **Counting level-1 phylogenetic networks** (Bouvel, Gambette and Mansouri, Theorem 4.1,
Propositions 4.2 and 4.3, Theorem 5.1, Propositions 5.3 and 5.5, Table 2).

1. *Unrooted networks.* Let `g_n` be the number of unrooted level-1 networks with `n + 1`
   labelled leaves and `G(z) = ∑_{n ≥ 1} g_n z^n / n!`. Then
   `G = z + G² / 2 + G² / (2 (1 - G))`, equivalently `G = z φ(G)` with
   `φ(u) = (2 - 2u) / (u² - 4u + 2)`, and `g_n = (n - 1)! [u^{n-1}] φ(u)^n` for `n ≥ 1`; the
   sequence begins `g_1, …, g_5 = 1, 2, 15, 192, 3450`; and `g_n ∼ c₁ c₂^n n^{n-1}` for
   constants `c₁ ≈ 0.20748` and `c₂ ≈ 1.89004` (to the digits shown).
2. *Rooted networks.* Let `r_n` be the number of rooted level-1 networks with `n` labelled leaves
   (`r_1 = 1`) and `R(z) = ∑_{n ≥ 1} r_n z^n / n!`. Then
   `R = z + R² / 2 + R² / (1 - R) + R³ / (2 (1 - R)²)`, equivalently `R = z φ(R)` with
   `φ(u) = 1 / (1 - u / 2 - u / (1 - u) - (u / (1 - u))² / 2)`; `R` has radius of convergence
   `1 / 8`, in the form `(r_n / n!)^{1/n} → 8`; the sequence begins
   `r_1, …, r_6 = 1, 3, 36, 723, 20280, 730755`; and `r_n ∼ c₁ (8 / e)^n n^{n-1}` for a
   constant `c₁ ≈ 0.1339` (to the digits shown).
3. *Cycles.* In both models, the number of cycles and the number of edges (arcs) on cycles of a
   uniformly random network of fixed size (rooted networks with `n` labelled leaves, unrooted ones
   with `n + 1`) are asymptotically normal (`IsAsymptoticallyNormal`).

Source: M. Bouvel, P. Gambette and M. Mansouri, "Counting phylogenetic networks of level 1 and
2", Journal of Mathematical Biology 81 (2020), 1357–1395, doi:10.1007/s00285-020-01543-5; read as
arXiv:1909.10460v3, Table 2, Theorem 4.1, Propositions 4.2 and 4.3, Theorem 5.1 and Propositions
5.3 and 5.5. -/
theorem_wanted levelOne_network_counts :
    (egf unrootedCount = X + 2⁻¹ * egf unrootedCount ^ 2 +
        2⁻¹ * egf unrootedCount ^ 2 * (1 - egf unrootedCount)⁻¹ ∧
      egf unrootedCount = X * ((2 - 2 * egf unrootedCount) *
        (egf unrootedCount ^ 2 - 4 * egf unrootedCount + 2)⁻¹) ∧
      (∀ n : ℕ, 1 ≤ n → (unrootedCount n : ℚ) =
        ((n - 1)! : ℚ) * coeff (n - 1) (((2 - 2 * X) * (X ^ 2 - 4 * X + 2)⁻¹) ^ n)) ∧
      unrootedCount 1 = 1 ∧ unrootedCount 2 = 2 ∧ unrootedCount 3 = 15 ∧
      unrootedCount 4 = 192 ∧ unrootedCount 5 = 3450 ∧
      ∃ c₁ c₂ : ℝ, |c₁ - 0.20748| < 0.000005 ∧ |c₂ - 1.89004| < 0.000005 ∧
        (fun n : ℕ => (unrootedCount n : ℝ)) ~[atTop]
          fun n : ℕ => c₁ * c₂ ^ n * (n : ℝ) ^ (n - 1)) ∧
    (egf rootedCount = X + 2⁻¹ * egf rootedCount ^ 2 +
        egf rootedCount ^ 2 * (1 - egf rootedCount)⁻¹ +
        2⁻¹ * egf rootedCount ^ 3 * ((1 - egf rootedCount) ^ 2)⁻¹ ∧
      egf rootedCount = X * (1 - 2⁻¹ * egf rootedCount -
        egf rootedCount * (1 - egf rootedCount)⁻¹ -
        2⁻¹ * (egf rootedCount * (1 - egf rootedCount)⁻¹) ^ 2)⁻¹ ∧
      Tendsto (fun n : ℕ => ((rootedCount n : ℝ) / (n ! : ℝ)) ^ ((1 : ℝ) / n)) atTop (𝓝 8) ∧
      rootedCount 1 = 1 ∧ rootedCount 2 = 3 ∧ rootedCount 3 = 36 ∧ rootedCount 4 = 723 ∧
      rootedCount 5 = 20280 ∧ rootedCount 6 = 730755 ∧
      ∃ c₁ : ℝ, |c₁ - 0.1339| < 0.00005 ∧
        (fun n : ℕ => (rootedCount n : ℝ)) ~[atTop]
          fun n : ℕ => c₁ * (8 / Real.exp 1) ^ n * (n : ℝ) ^ (n - 1)) ∧
    IsAsymptoticallyNormal (fun n => UnrootedIso (n := n + 1)) (fun _ => unrootedCycleCount) ∧
    IsAsymptoticallyNormal (fun n => UnrootedIso (n := n + 1)) (fun _ => unrootedCycleEdgeCount) ∧
    IsAsymptoticallyNormal (fun n => RootedIso (n := n)) (fun _ => rootedCycleCount) ∧
    IsAsymptoticallyNormal (fun n => RootedIso (n := n)) (fun _ => rootedCycleArcCount)

end WantedExt.Biology.LevelOneNetworkCountWanted
