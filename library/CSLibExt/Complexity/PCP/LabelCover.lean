/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Label Cover (projection games)

A Label Cover instance is a bipartite multigraph with left vertices $U$, right vertices $W$ and
edges $E$, finite label sets $\beta$ and $\gamma$, and a projection $\pi_e : \beta \to \gamma$ on
each edge. A labelling $\ell : U \to \beta$, $r : W \to \gamma$ satisfies an edge $e = (u, w)$ when
$\pi_e(\ell(u)) = r(w)$, and the value of the instance is the largest fraction of satisfied edges.

The value is that of the uniform-edge game: the referee draws a uniform edge $e = (u, w)$, keeps
$e$, gives $u$ to one prover and $w$ to the other, and accepts answers $a$ and $b$ when
$\pi_e(a) = b$. A `TwoProverGame` on the endpoints cannot always express this game: its referee
predicate sees only the two questions and the two answers, and when two parallel edges carry
different projections, no predicate of the endpoint pair and the answers reproduces both checks.

## Main definitions

* `Cslib.Complexity.PCP.LabelCoverInstance`: Label Cover instances.
* `LabelCoverInstance.Satisfies`: a labelling satisfies an edge.
* `LabelCoverInstance.value`: the value of an instance with finite vertex sets, a finite nonempty
  edge set and a nonempty left label set.
* `gapLabelCover`: the instances of value at least $c$ and those of value at most $s$; for
  $0 < s < c \le 1$ these are the yes and no instances of
  $\mathrm{GapLabelCover}_{\beta, \gamma}(c, s)$.

## Main results

* `LabelCoverInstance.isGreatest_value`: under the hypotheses of `value`, the value is the largest
  fraction of satisfied edges, and some labelling attains it.
* `disjoint_gapLabelCover`: for $s < c$ the two sets of `gapLabelCover` are disjoint.
* `LabelCoverInstance.satisfies_iff`, `mem_gapLabelCover_fst`, `mem_gapLabelCover_snd`: the
  definitions unfolded.

## Conventions

* Multigraph: the edges form a type $E$ with maps to $U$ and $W$; parallel edges count separately.
* Finite label sets: the parameters `[Finite β] [Finite γ]`; the vertex and edge types may be
  infinite, and `value` takes them finite.
-/

public section

set_option autoImplicit false

namespace Cslib.Complexity.PCP

/-- **Label Cover instance.** A Label Cover instance consists of a bipartite multigraph with left
vertices $U$, right vertices $W$ and edges $E$, where each edge $e$ joins the left vertex
`left e` to the right vertex `right e` and distinct edges may join the same two vertices, finite
label sets $\beta$ (left) and $\gamma$ (right), and for each edge $e = (u, w)$ a projection
$\pi_e : \beta \to \gamma$ (`proj e`). The vertex and edge types need not be finite.

Source: Derived here from the [Label Cover (projection games)](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/label-cover-projection-games.md). -/
structure LabelCoverInstance (U W E β γ : Type*) [Finite β] [Finite γ] where
  /-- The left endpoint of each edge. -/
  left : E → U
  /-- The right endpoint of each edge. -/
  right : E → W
  /-- The projection $\pi_e : \beta \to \gamma$ on each edge $e$. -/
  proj : E → β → γ

namespace LabelCoverInstance

variable {U W E β γ : Type*} [Finite β] [Finite γ]

/-- **Satisfied edge of a Label Cover instance.** For a Label Cover instance, a labelling
$\ell : U \to \beta$ of the left vertices and $r : W \to \gamma$ of the right vertices satisfies
the edge $e = (u, w)$ when $\pi_e(\ell(u)) = r(w)$.

Source: Derived here from the [Label Cover (projection games)](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/label-cover-projection-games.md). -/
def Satisfies (I : LabelCoverInstance U W E β γ) (ℓ : U → β) (r : W → γ) (e : E) : Prop :=
  I.proj e (ℓ (I.left e)) = r (I.right e)

/-- **Satisfied edges, unfolded.** For a Label Cover instance, a labelling $\ell : U \to \beta$,
$r : W \to \gamma$ satisfies the edge $e$ exactly when $\pi_e(\ell(u)) = r(w)$, where $u$ is
`left e` and $w$ is `right e`.

Source: derived here. -/
theorem satisfies_iff (I : LabelCoverInstance U W E β γ) (ℓ : U → β) (r : W → γ) (e : E) :
    I.Satisfies ℓ r e ↔ I.proj e (ℓ (I.left e)) = r (I.right e) :=
  Iff.rfl

/-- **Value of a Label Cover instance.** For a Label Cover instance with finite vertex sets $U$ and
$W$, a finite nonempty edge set $E$ and finite label sets $\beta$ and $\gamma$ with $\beta$
nonempty, the value is the maximum, over all labellings $\ell : U \to \beta$ and
$r : W \to \gamma$, of the fraction of satisfied edges:

$$\mathrm{val} = \max_{\ell, r} \frac{\#\{e \in E : \pi_e(\ell(u_e)) = r(w_e)\}}{\# E},$$

where $e = (u_e, w_e)$ and parallel edges are counted separately. The edge set is nonempty so that
the fraction is defined, and the left label set is nonempty so that labellings exist.

Source: Derived here from the [Label Cover (projection games)](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/label-cover-projection-games.md). -/
noncomputable def value [Finite U] [Finite W] [Fintype E] [Nonempty E] [Nonempty β]
    (I : LabelCoverInstance U W E β γ) : ℝ :=
  haveI : Nonempty γ := ⟨I.proj (Classical.arbitrary E) (Classical.arbitrary β)⟩
  letI := Fintype.ofFinite ((U → β) × (W → γ))
  (Finset.univ.image fun σ : (U → β) × (W → γ) =>
    (Nat.card {e : E // I.Satisfies σ.1 σ.2 e} : ℝ) / Fintype.card E).max'
      (Finset.univ_nonempty.image _)

/-- **The value of a Label Cover instance is attained.** For a Label Cover instance with finite
vertex sets, a finite nonempty edge set $E$ and finite label sets $\beta$ and $\gamma$ with $\beta$
nonempty, the value is the greatest fraction of satisfied edges
$\#\{e \in E : \pi_e(\ell(u_e)) = r(w_e)\} / \# E$ over the labellings $\ell : U \to \beta$ and
$r : W \to \gamma$, and some labelling attains it.

This is Mathlib's `Finset.max'_mem` and `Finset.le_max'` for the finite set of the fractions of
edges satisfied by the labellings.

Source: derived here. -/
theorem isGreatest_value [Finite U] [Finite W] [Fintype E] [Nonempty E] [Nonempty β]
    (I : LabelCoverInstance U W E β γ) :
    IsGreatest (Set.range fun σ : (U → β) × (W → γ) =>
      (Nat.card {e : E // I.Satisfies σ.1 σ.2 e} : ℝ) / Fintype.card E) I.value := by
  have : Nonempty γ := ⟨I.proj (Classical.arbitrary E) (Classical.arbitrary β)⟩
  let _ := Fintype.ofFinite ((U → β) × (W → γ))
  have hmem (x : ℝ) : x ∈ Finset.univ.image (fun σ : (U → β) × (W → γ) =>
      (Nat.card {e : E // I.Satisfies σ.1 σ.2 e} : ℝ) / Fintype.card E) ↔
      x ∈ Set.range (fun σ : (U → β) × (W → γ) =>
        (Nat.card {e : E // I.Satisfies σ.1 σ.2 e} : ℝ) / Fintype.card E) := by
    simp
  unfold value
  exact ⟨(hmem _).mp (Finset.max'_mem _ _), fun x hx => Finset.le_max' _ x ((hmem _).mpr hx)⟩

end LabelCoverInstance

/-- **Gap Label Cover.** For label sets $\beta$ and $\gamma$ and real numbers $c$ and $s$, the
pair of the set of Label Cover instances of value at least $c$ (first component) and the set of
those of value at most $s$ (second component). For $0 < s < c \le 1$ these are the yes and no
instances of the promise problem $\mathrm{GapLabelCover}_{\beta, \gamma}(c, s)$; for other $c$
and $s$ they are only these two threshold sets. Here the instances are those with left vertex set
$U$, right vertex set $W$ and edge set $E$, taken finite with $E$ nonempty, and finite label sets
$\beta$ and $\gamma$ with $\beta$ nonempty, so that the value is defined.

Source: Derived here from the [Label Cover (projection games)](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/label-cover-projection-games.md). -/
def gapLabelCover (U W E β γ : Type*) [Finite U] [Finite W] [Fintype E] [Finite β] [Finite γ]
    [Nonempty E] [Nonempty β] (c s : ℝ) :
    Set (LabelCoverInstance U W E β γ) × Set (LabelCoverInstance U W E β γ) :=
  ({I | c ≤ I.value}, {I | I.value ≤ s})

section Gap

variable {U W E β γ : Type*} [Finite U] [Finite W] [Fintype E] [Finite β] [Finite γ]
  [Nonempty E] [Nonempty β] {c s : ℝ}

/-- **The first set of Gap Label Cover.** A Label Cover instance, with finite vertex sets, a finite
nonempty edge set and finite label sets with the left one nonempty, lies in the first component of
`gapLabelCover U W E β γ c s` exactly when its value is at least $c$.

Source: derived here. -/
theorem mem_gapLabelCover_fst {I : LabelCoverInstance U W E β γ} :
    I ∈ (gapLabelCover U W E β γ c s).1 ↔ c ≤ I.value :=
  Iff.rfl

/-- **The second set of Gap Label Cover.** A Label Cover instance, with finite vertex sets, a
finite nonempty edge set and finite label sets with the left one nonempty, lies in the second
component of `gapLabelCover U W E β γ c s` exactly when its value is at most $s$.

Source: derived here. -/
theorem mem_gapLabelCover_snd {I : LabelCoverInstance U W E β γ} :
    I ∈ (gapLabelCover U W E β γ c s).2 ↔ I.value ≤ s :=
  Iff.rfl

/-- **Disjointness of the two sets of Gap Label Cover.** For label sets $\beta$ and $\gamma$
and real numbers $s < c$, no Label Cover instance (with finite vertex sets, a finite
nonempty edge set and finite label sets, the left one nonempty) has value both at least $c$ and at
most $s$: the two components of `gapLabelCover U W E β γ c s` are disjoint.

Source: derived here. -/
theorem disjoint_gapLabelCover (hsc : s < c) :
    Disjoint (gapLabelCover U W E β γ c s).1 (gapLabelCover U W E β γ c s).2 := by
  rw [Set.disjoint_left]
  intro I hc hs
  rw [mem_gapLabelCover_fst] at hc
  rw [mem_gapLabelCover_snd] at hs
  linarith

end Gap

end Cslib.Complexity.PCP
