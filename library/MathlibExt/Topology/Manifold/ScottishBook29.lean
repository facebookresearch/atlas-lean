/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Connected.TotallyDisconnected
public import MathlibExt.Topology.Manifold.SphereSimplicity.Local

/-!
# Normal subgroups of the identity component of the sphere homeomorphism group

For positive dimensions use one-point compactification charts with arbitrary
poles. In dimension zero evaluation into the finite sphere is constant on the
identity component. The proof does not use the stated exclusion of dimension four.
-/

@[expose] public section

namespace MathlibExt.Topology.Manifold.ScottishBook29Wanted

/-- The topology on a homeomorphism group: the topology induced by the
embedding `h ↦ (h, h⁻¹)` into continuous maps with the compact-open topology.
This is the usual topology on the homeomorphism group; Mathlib has no
`TopologicalSpace` instance on `Homeomorph`, so it is supplied here. -/
local instance homeomorphTopologicalSpace {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced (fun h : X ≃ₜ X => ((h : C(X, X)), (h.symm : C(X, X))))
    inferInstance

/--
**Normal subgroups of the identity component of the homeomorphism group of a sphere.** Let
$n \ne 4$ be a natural number and let $S^n$ be the unit sphere in $\mathbb{R}^{n+1}$. Give the
group $\mathrm{Homeo}(S^n)$ of homeomorphisms of $S^n$ the topology induced by the embedding
$h \mapsto (h, h^{-1})$ into pairs of continuous self-maps of $S^n$ with the compact-open
topology, and let $G_0$ be the connected component of the identity in $\mathrm{Homeo}(S^n)$.
If $N$ is a subgroup of $\mathrm{Homeo}(S^n)$ contained in $G_0$ such that $h k h^{-1} \in N$
for all $h \in G_0$ and $k \in N$, then either $N$ is the trivial subgroup or $G_0 \subseteq N$.
In other words, the only normal subgroups of $G_0$ are the trivial one and $G_0$ itself.

This is Ulam's Problem 29 of the Scottish Book, which asked the question for every $n$; the
case $n = 4$ is excluded here. The restriction $n \ne 4$ is the caveat attached to the sphere
case in the Encyclopedia of Mathematics; Epstein's theorem itself is stated for manifolds in
general.

Source: S. Ulam, Problem 29 of the Scottish Book; D. B. A. Epstein,
The simplicity of certain groups of homeomorphisms, Compositio Mathematica
22 (1970), 165-173; see the commentary in R. D. Mauldin (ed.),
The Scottish Book, 2nd ed. (Birkhäuser, 2015).
-/
theorem identity_component_of_sphere_homeomorphism_group_simple :
    ∀ (n : ℕ), n ≠ 4 →
      ∀ (N : Subgroup (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))),
      (∀ h ∈ N, h ∈ connectedComponent 1) →
      (∀ h ∈ connectedComponent 1, ∀ k ∈ N, h * k * h⁻¹ ∈ N) →
      N = ⊥ ∨ ∀ h, h ∈ connectedComponent 1 → h ∈ N := by
  intro n _ N hN hn
  cases n with
  | zero =>
    let X := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)
    let e : OnePoint (Fin 0 → ℝ) ≃ₜ X := onePointEquivSphereOfFinrankEq (by simp)
    have : Finite X := Finite.of_surjective e e.surjective
    left
    apply (Subgroup.eq_bot_iff_forall N).mpr
    intro g hg
    apply Homeomorph.ext
    intro x
    have hc : Continuous (fun h : X ≃ₜ X => h x) :=
      (SphereSimplicity.joint_eval
        (Topology.IsInducing.induced (SphereSimplicity.observes X))).1.comp
        (continuous_id.prodMk continuous_const)
    have he := hc.mapsTo_connectedComponent 1 (hN g hg)
    rw [connectedComponent_eq_singleton] at he
    exact he
  | succ m =>
    by_cases h : N = ⊥
    · exact Or.inl h
    rw [Subgroup.eq_bot_iff_forall] at h
    push Not at h
    obtain ⟨k, hk, hne⟩ := h
    right
    have charts (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :
        ∃ c : OnePoint ((Fin m → ℝ) × ℝ) ≃ₜ
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1), c OnePoint.infty = p := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
        ⟨by simp⟩
      have hd := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ)
        (n := m + 1) (ne_zero_of_mem_unit_sphere p)
      have he : Module.finrank ℝ ((Fin m → ℝ) × ℝ) = _ :=
        (show Module.finrank ℝ ((Fin m → ℝ) × ℝ) = m + 1 by
          simp [Module.finrank_prod]).trans hd.symm
      obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq he
      exact ⟨e.toHomeomorph.onePointCongr.trans
        (onePointHyperplaneHomeoUnitSphere (mem_sphere_zero_iff_norm.mp p.2)), rfl⟩
    exact fun _ hg => SphereSimplicity.component_le_of_charts
      (Topology.IsInducing.induced _) m charts N hn k hk hne hg

end MathlibExt.Topology.Manifold.ScottishBook29Wanted
