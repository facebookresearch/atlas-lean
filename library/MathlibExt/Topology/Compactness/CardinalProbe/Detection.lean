/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Witness
public import MathlibExt.Topology.Compactness.CardinalProbe.Tubes
import Mathlib.Tactic

/-!
# One fixed probe for each infinite cardinal
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] tailTopology

private lemma closed_slice {P : Type*} [TopologicalSpace P] (p : P) {f : X → Y}
    (h : IsClosedMap (Prod.map f (id : P → P))) : IsClosedMap f := by
  intro C cl
  have image := h (C ×ˢ (Set.univ : Set P)) (cl.prod isClosed_univ)
  have read : f '' C = (fun y : Y => (y, p)) ⁻¹' (Prod.map f id '' (C ×ˢ Set.univ)) := by
    rw [prodMap_image_prod, image_id]; ext y; simp
  rw [read]; exact image.preimage (continuous_id.prodMk continuous_const)

/-- **A finite-subset tail probe detects closed maps with initially κ-compact fibers.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
Let $I$ be infinite, of cardinality $\kappa$, and let $f:X\to Y$ be any map between
topological spaces. Then $f\times\mathrm{id}_{P_I}$ is a closed map if and only if $f$ is
closed and every fiber $f^{-1}(y)$ is initially $\kappa$-compact: every family of open subsets
of $X$ indexed by a set of cardinality at most $\kappa$ (in the universe of $I$) that covers
the fiber has a finite subfamily that covers it.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem probe_iff (I : Type u) [Infinite I] (f : X → Y) :
    IsClosedMap (Prod.map f (id : Option (Finset I) → _)) ↔
      IsClosedMap f ∧ ∀ y, Initial (#I) (f ⁻¹' {y}) := by
  constructor
  · intro h; refine ⟨closed_slice (none : Option (Finset I)) h, ?_⟩
    intro y; apply (single_index I _).mpr; intro U op cov; by_contra bad
    obtain ⟨cl, _, miss, lim⟩ := bad_image f y U op cov bad
    exact miss ((h _ cl).closure_eq ▸ lim)
  · rintro ⟨c, fib⟩; exact closed_product c fib local_size

/-- **The single cardinal probe tests every parameter of bounded local character.**
Here $P_I$ is the set of finite subsets of $I$ together with one extra point $\infty$; every
finite subset is an isolated point, and the neighborhoods of $\infty$ are exactly the sets
that contain $\infty$ and, for some finite $F\subseteq I$, every finite $G\supseteq F$.
Let $I$ be infinite and let $f:X\to Y$ be any map between topological spaces. Then
$f\times\mathrm{id}_{P_I}$ is a closed map if and only if $f\times\mathrm{id}_Z$ is a closed
map for every topological space $Z$ in the universe of $I$ in which every point has a
neighborhood basis indexed by a set of cardinality at most $|I|$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem all_tests (I : Type u) [Infinite I] (f : X → Y) :
    IsClosedMap (Prod.map f (id : Option (Finset I) → _)) ↔
      ∀ (Z : Type u) [TopologicalSpace Z], LocalSize (#I) Z →
        IsClosedMap (Prod.map f (id : Z → Z)) := by
  refine ⟨fun h Z _ hz => ?_, fun h => h _ local_size⟩
  obtain ⟨c, fib⟩ := (probe_iff I f).mp h; exact closed_product c fib hz

lemma cardinal_test (κ : Cardinal.{u}) (hi : ℵ₀ ≤ κ) (f : X → Y) :
    IsClosedMap (Prod.map f (id : Option (Finset κ.out) → _)) ↔
      IsClosedMap f ∧ ∀ y, Initial κ (Set.univ : Set (f ⁻¹' {y})) := by
  have : Infinite κ.out := infinite_iff.mpr (by simpa using hi)
  rw [probe_iff, mk_out]; exact and_congr_right fun _ => forall_congr' fun y => initial_subspace _

lemma projection_iff (I : Type u) [Infinite I] (X : Type*) [TopologicalSpace X] :
    IsClosedMap (Prod.snd : X × Option (Finset I) → _) ↔ Initial (#I) (Set.univ : Set X) := by
  let f : X → Unit := fun _ => ()
  let e := Homeomorph.punitProd (Option (Finset I))
  constructor
  · intro h
    have prod : IsClosedMap (Prod.map f (id : Option (Finset I) → _)) := e.symm.isClosedMap.comp h
    simpa [f] using ((probe_iff I f).mp prod).2 ()
  · intro h; have H := (probe_iff I f).mpr ⟨isClosedMap_const, fun y => by simpa [f] using h⟩
    exact e.isClosedMap.comp H

end Topology.CardinalProbe
