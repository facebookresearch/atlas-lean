/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
public import Domains.Biology.Ecology.IsothermalTheorem
public import Domains.Biology.Ecology.LGraphSuppressor.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evolutionary regimes of the birth-death Moran process on graphs

A mutant of fitness $r > 0$ invades a population of residents of fitness $1$ on the vertices of a
connected graph $G$ with $N$ vertices, under the birth-death Moran process: an individual is
chosen to reproduce with probability proportional to its fitness, and its offspring replaces a
uniformly chosen neighbour. Let $\Phi_G(r)$ be the fixation probability of a single mutant placed
at a uniformly random vertex (`Domains.Biology.Ecology.BirthDeathMoran.fixationProb`) and, for
$r \ne 1$, $\Phi_0(r) = (1 - r^{-1})/(1 - r^{-N})$ that of the well-mixed population of size $N$
(`WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation`). At $r = 1$ the formula reads
$0/0$ and `moranFixation` is $0$ by the convention $x / 0 = 0$, while the well-mixed fixation
probability is $1/N$; the comparisons below are meaningful for $r > 0$, $r \ne 1$. For fitness
values in a set, $G$ amplifies selection if $\Phi_G > \Phi_0$ there and suppresses it if
$\Phi_G < \Phi_0$ there; a transition is a fitness at which the regime changes.

## Main definitions

* `fixationGap G r`: the difference $\Phi_G(r) - \Phi_0(r)$ for $r \ne 1$; at $r = 1$ it is
  $\Phi_G(1)$, for instance $1$ on the graph with one vertex.
* `IsAmplifierOn G s`, `IsSuppressorOn G s`: the two regimes on a set $s$ of fitness values.
* `HasUniqueSuppressorAmplifierTransitionAt G r`, `HasUniqueAmplifierSuppressorTransitionAt G r`:
  a unique transition at $r > 1$, from suppression to amplification or back.
* `graphIsoSetoid N`, `connectedClassCount N P`: isomorphism of graphs on $N$ vertices, and the
  number of isomorphism classes of connected graphs on $N$ vertices with a property $P$.
* `lGraphNM N n m`: for $n + m \le N - 2$, the ℓ-graph $\ell_N^{n,m}$: a clique $K_{N-2}$ with two
  adjacent extra vertices joined to disjoint sets of $n$ and $m$ vertices of the clique.

## Main results

* `moranFixation_eq_div_geom_sum`: $\Phi_0(r) = r^{N-1} / (r^{N-1} + \cdots + r + 1)$ for $r > 0$,
  $r \ne 1$ and $N \ge 1$.
* `lGraphNM_adj`: adjacency in $\ell_N^{n,m}$, in the form that `instDecidableRelAdjLGraphNM`
  decides.
* `lGraphNM_six_iso`: $\ell_6^{2,2}$ is the ℓ-graph $\ell_6$ of
  `Domains.Biology.Ecology.LGraphSuppressor.lGraph`.

## Implementation notes

The definitions are not exposed. `fixationGap_def`, `isAmplifierOn_iff`, `isSuppressorOn_iff`,
`hasUniqueSuppressorAmplifierTransitionAt_iff`, `hasUniqueAmplifierSuppressorTransitionAt_iff`,
`graphIsoSetoid_iff`, `connectedClassCount_def` and `lGraphNM_adj` unfold them for importing
modules.

## References

* [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions
  in structured populations* (Introduction, (1); Mathematical model, (3)–(7);
  Results)][alcaldecuesta2018regime].
-/

public section

open Finset

namespace Domains.Biology.Ecology.EvolutionaryRegimes

open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

section Regimes

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Fixation gap of a graph.** For a finite simple graph $G$ with $N$ vertices and a real $r$,
this is $\Phi_G(r) - \Phi_0(r)$, where $\Phi_G(r)$ is the fixation probability, under the
birth-death Moran process on $G$, of a single mutant of fitness $r$ placed at a uniformly random
vertex among residents of fitness $1$ (`BirthDeathMoran.fixationProb`), and
$\Phi_0(r) = (1 - r^{-1})/(1 - r^{-N})$ is the fixation probability of the same mutant in the
well-mixed population of size $N$ (`moranFixation`). For $N \ge 1$ and $r > 0$ both terms are
fixation probabilities, except $\Phi_0$ at $r = 1$; with no vertices both terms are $0$.
`BirthDeathMoran.fixationProb` is defined for every real $r$, and for $r \le 0$ the gap has no
probabilistic meaning. At $r = 1$, where the formula for $\Phi_0$ reads $0/0$, `moranFixation` is
$0$ by the convention $x / 0 = 0$, and the gap is $\Phi_G(1)$.

Source: [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime
transitions in structured populations* (Introduction, (1); Mathematical model,
(3)–(7))][alcaldecuesta2018regime]. -/
noncomputable def fixationGap (r : ℝ) : ℝ :=
  BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) - moranFixation r (Fintype.card V)

-- Unfolds `fixationGap`.
theorem fixationGap_def (r : ℝ) :
    fixationGap G r = BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) -
      moranFixation r (Fintype.card V) := by
  rw [fixationGap]

/-- **Amplifier of selection on a set of fitness values.** A finite simple graph $G$ is an
amplifier of selection for the fitness values in a set $s$ when $\Phi_G(r) > \Phi_0(r)$ for every
$r \in s$ (`fixationGap`): for $r > 0$, $r \ne 1$, on $G$ a single mutant of fitness $r$ fixes
with larger probability than in the well-mixed population of the same size. At $r = 1$ the
condition reads $\Phi_G(1) > 0$, by the convention of `fixationGap`; for $r \le 0$ it has no
probabilistic meaning.

Source: introduced here, for the amplifiers of selection of [F. Alcalde Cuesta, P. González
Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in structured populations*
(Introduction, after Fig 1)][alcaldecuesta2018regime], which are defined there for connected
graphs and the intervals $(r_0, r_1)$ with $1 \le r_0 < r_1 \le +\infty$. -/
def IsAmplifierOn (s : Set ℝ) : Prop :=
  ∀ r ∈ s, 0 < fixationGap G r

-- Unfolds `IsAmplifierOn`.
theorem isAmplifierOn_iff {s : Set ℝ} : IsAmplifierOn G s ↔ ∀ r ∈ s, 0 < fixationGap G r :=
  Iff.rfl

/-- **Suppressor of selection on a set of fitness values.** A finite simple graph $G$ is a
suppressor of selection for the fitness values in a set $s$ when $\Phi_G(r) < \Phi_0(r)$ for every
$r \in s$ (`fixationGap`): for $r > 0$, $r \ne 1$, on $G$ a single mutant of fitness $r$ fixes
with smaller probability than in the well-mixed population of the same size. At $r = 1$ the
condition reads $\Phi_G(1) < 0$, by the convention of `fixationGap`; for $r \le 0$ it has no
probabilistic meaning.

Source: introduced here, for the suppressors of selection of [F. Alcalde Cuesta, P. González
Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in structured populations*
(Introduction, after Fig 1)][alcaldecuesta2018regime], which are defined there for connected
graphs and the intervals $(r_0, r_1)$ with $1 \le r_0 < r_1 \le +\infty$. -/
def IsSuppressorOn (s : Set ℝ) : Prop :=
  ∀ r ∈ s, fixationGap G r < 0

-- Unfolds `IsSuppressorOn`.
theorem isSuppressorOn_iff {s : Set ℝ} : IsSuppressorOn G s ↔ ∀ r ∈ s, fixationGap G r < 0 :=
  Iff.rfl

/-- **A unique transition from suppression to amplification.** A finite simple graph $G$ has a
unique transition from the suppression to the amplification regime at $r_c$ when $r_c > 1$, $G$
is a suppressor of selection for all fitness values $1 < r < r_c$ and an amplifier of selection
for all $r > r_c$ (`IsSuppressorOn`, `IsAmplifierOn`).

Source: introduced here, for the suppressors that become amplifiers at a unique critical value of
[F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in
structured populations* (Introduction, before Fig 2, and the caption of Fig 2; Results, after
Table 1)][alcaldecuesta2018regime], where a transition at $r_c > 1$ is defined locally, by the
regimes on intervals $(r_0, r_c)$ and $(r_c, r_1)$, for connected graphs. -/
def HasUniqueSuppressorAmplifierTransitionAt (rc : ℝ) : Prop :=
  1 < rc ∧ IsSuppressorOn G (Set.Ioo 1 rc) ∧ IsAmplifierOn G (Set.Ioi rc)

-- Unfolds `HasUniqueSuppressorAmplifierTransitionAt`.
theorem hasUniqueSuppressorAmplifierTransitionAt_iff {rc : ℝ} :
    HasUniqueSuppressorAmplifierTransitionAt G rc ↔
      1 < rc ∧ IsSuppressorOn G (Set.Ioo 1 rc) ∧ IsAmplifierOn G (Set.Ioi rc) :=
  Iff.rfl

/-- **A unique transition from amplification to suppression.** A finite simple graph $G$ has a
unique transition from the amplification to the suppression regime at $r_c$ when $r_c > 1$, $G$
is an amplifier of selection for all fitness values $1 < r < r_c$ and a suppressor of selection
for all $r > r_c$ (`IsAmplifierOn`, `IsSuppressorOn`).

Source: introduced here, for the amplifiers that become suppressors at a unique critical value of
[F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in
structured populations* (Introduction, before Fig 2; Results, "Transitions from the amplification
to the suppression regime")][alcaldecuesta2018regime], where a transition at $r_c > 1$ is defined
locally, by the regimes on intervals $(r_0, r_c)$ and $(r_c, r_1)$, for connected graphs. -/
def HasUniqueAmplifierSuppressorTransitionAt (rc : ℝ) : Prop :=
  1 < rc ∧ IsAmplifierOn G (Set.Ioo 1 rc) ∧ IsSuppressorOn G (Set.Ioi rc)

-- Unfolds `HasUniqueAmplifierSuppressorTransitionAt`.
theorem hasUniqueAmplifierSuppressorTransitionAt_iff {rc : ℝ} :
    HasUniqueAmplifierSuppressorTransitionAt G rc ↔
      1 < rc ∧ IsAmplifierOn G (Set.Ioo 1 rc) ∧ IsSuppressorOn G (Set.Ioi rc) :=
  Iff.rfl

end Regimes

/-- **Isomorphism of graphs on $N$ vertices.** For a natural number $N$, two simple graphs on the
vertex set $\{0, \dots, N - 1\}$ are equivalent when they are isomorphic, that is, when a
bijection of the vertex set carries the edges of one onto the edges of the other.

Source: derived here. -/
def graphIsoSetoid (N : ℕ) : Setoid (SimpleGraph (Fin N)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

-- Unfolds `graphIsoSetoid`.
theorem graphIsoSetoid_iff {N : ℕ} {G H : SimpleGraph (Fin N)} :
    graphIsoSetoid N G H ↔ Nonempty (G ≃g H) :=
  Iff.rfl

/-- **Number of connected graphs with a property, up to isomorphism.** For a natural number $N$ and
a property $P$ of simple graphs on the vertex set $\{0, \dots, N - 1\}$, this is the number of
isomorphism classes (`graphIsoSetoid`) of the connected graphs with property $P$ on these
vertices, as a natural number; for a property invariant under isomorphism it counts the connected
graphs of order $N$ with that property, each up to isomorphism.

Source: derived here. -/
noncomputable def connectedClassCount (N : ℕ) (P : SimpleGraph (Fin N) → Prop) : ℕ :=
  (Quotient.mk (graphIsoSetoid N) '' {G | G.Connected ∧ P G}).ncard

-- Unfolds `connectedClassCount`.
theorem connectedClassCount_def (N : ℕ) (P : SimpleGraph (Fin N) → Prop) :
    connectedClassCount N P =
      (Quotient.mk (graphIsoSetoid N) '' {G | G.Connected ∧ P G}).ncard := by
  rw [connectedClassCount]

/-- **ℓ-graph $\ell_N^{n,m}$.** For natural numbers $N$, $n$ and $m$, the graph on the vertices
$c_i$ = `Sum.inl i` ($i < N - 2$) and the two extra vertices $u_j$ = `Sum.inr j` ($j < 2$) in
which the vertices $c_i$ form a clique $K_{N-2}$, $u_0$ and $u_1$ are adjacent, $u_0$ is joined to
$c_i$ for $i < n$, and $u_1$ is joined to $c_i$ for $n \le i < n + m$; for $n + m \le N - 2$ the
extra vertices are joined to disjoint sets of $n$ and $m$ vertices of the clique, and the graph has
$N$ vertices for $N \ge 2$.

Source: introduced here, for the ℓ-graphs $\ell_N^{n,m}$ of [F. Alcalde Cuesta, P. González
Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in structured populations*
(Results, "Regime transitions for ℓ-graphs")][alcaldecuesta2018regime], which are defined there
for $n + m \le N - 2$. -/
def lGraphNM (N n m : ℕ) : SimpleGraph (Fin (N - 2) ⊕ Fin 2) where
  Adj x y := x ≠ y ∧ match x, y with
    | .inl _, .inl _ => True
    | .inl i, .inr j | .inr j, .inl i =>
      if j = 0 then (i : ℕ) < n else n ≤ (i : ℕ) ∧ (i : ℕ) < n + m
    | .inr _, .inr _ => True
  symm := ⟨fun x y ⟨hne, h⟩ => ⟨hne.symm, by
    rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Adjacency in the ℓ-graph $\ell_N^{n,m}$.** For natural numbers $N$, $n$ and $m$ and vertices
$x$, $y$ of `lGraphNM N n m`, $x$ and $y$ are adjacent if and only if $x \ne y$ and, whenever one of
them is a clique vertex $c_i$ and the other an extra vertex $u_j$, $i < n$ if $j = 0$ and
$n \le i < n + m$ if $j = 1$.

Source: derived here. -/
theorem lGraphNM_adj {N n m : ℕ} {x y : Fin (N - 2) ⊕ Fin 2} :
    (lGraphNM N n m).Adj x y ↔ x ≠ y ∧ ∀ (i : Fin (N - 2)) (j : Fin 2),
      (x = .inl i ∧ y = .inr j ∨ x = .inr j ∧ y = .inl i) →
        if j = 0 then (i : ℕ) < n else n ≤ (i : ℕ) ∧ (i : ℕ) < n + m := by
  rcases x with i | j <;> rcases y with i' | j' <;> simp [lGraphNM]

instance instDecidableRelAdjLGraphNM (N n m : ℕ) : DecidableRel (lGraphNM N n m).Adj :=
  fun _ _ => decidable_of_iff' _ lGraphNM_adj

/-- **The well-mixed fixation probability as a ratio of polynomials.** For a real $r > 0$ with
$r \ne 1$ and a natural number $N \ge 1$,

$$\Phi_0(r) = \frac{1 - r^{-1}}{1 - r^{-N}} = \frac{r^{N-1}}{r^{N-1} + r^{N-2} + \cdots + r + 1}.$$

Source: [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime
transitions in structured populations* (Introduction, (1))][alcaldecuesta2018regime]; the proof is
derived here. -/
theorem moranFixation_eq_div_geom_sum {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    moranFixation r N = r ^ (N - 1) / ∑ k ∈ range N, r ^ k := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hsub : r - 1 ≠ 0 := sub_ne_zero.2 hr1
  have hpow : r ^ (M + 1) - 1 ≠ 0 := by
    intro h
    rcases lt_or_gt_of_ne hr1 with h1 | h1
    · have := pow_lt_one₀ hr.le h1 (by omega : M + 1 ≠ 0)
      linarith
    · have := one_lt_pow₀ h1 (by omega : M + 1 ≠ 0)
      linarith
  rw [moranFixation, geom_sum_eq hr1, Nat.add_sub_cancel, inv_pow]
  field_simp
  ring

/-- **$\ell_6^{2,2}$ is the ℓ-graph $\ell_6$.** The ℓ-graph $\ell_6^{2,2}$ (`lGraphNM 6 2 2`), a
clique $K_4$ with two adjacent extra vertices joined to disjoint pairs of its vertices, is
isomorphic to the ℓ-graph $\ell_6$ (`LGraphSuppressor.lGraph 2`), a clique $K_4$ split into two
halves with an extra vertex joined to each half and the two extra vertices adjacent.

Source: derived here, for the identification $\ell_6 = \ell_6^{2,2}$ of [F. Alcalde Cuesta,
P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions in structured
populations* (Results, "Regime transitions for ℓ-graphs")][alcaldecuesta2018regime]. -/
theorem lGraphNM_six_iso : Nonempty (lGraphNM 6 2 2 ≃g LGraphSuppressor.lGraph 2) := by
  let e : Fin (6 - 2) ⊕ Fin 2 ≃ Fin 2 × Fin 2 ⊕ Fin 2 :=
    Equiv.sumCongr (finProdFinEquiv (m := 2) (n := 2)).symm (Equiv.refl _)
  exact ⟨⟨e, by decide⟩⟩

end Domains.Biology.Ecology.EvolutionaryRegimes
