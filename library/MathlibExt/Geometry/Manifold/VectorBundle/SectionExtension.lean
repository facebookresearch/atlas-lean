/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Extending smooth sections from closed sets

Let `V → M` be a real vector bundle over a Hausdorff σ-compact smooth manifold `M` with a
finite-dimensional model, and let `n ≤ ∞`. This file shows:

* a section given on a closed set `A`, which near each point of `A` agrees on `A` with some local
  `C^n` section, extends to a global `C^n` section whose support (the closure of its nonzero set)
  lies in any prescribed open neighborhood `U` of `A`
  (`exists_contMDiffSection_eqOn_of_isClosed`);
* when `V` is a `C^n` vector bundle, every vector of every fiber is the value of a global `C^n`
  section, which may be chosen with support in any prescribed neighborhood of the base point
  (`exists_contMDiffSection_apply_eq_of_mem_nhds`, `exists_contMDiffSection_apply_eq`);
* when the model fiber is finite-dimensional, a family of sections that is linearly independent
  at every point of `A`, with as many members as the rank, and locally extendable as above,
  extends to global `C^n` sections forming a local frame on an open neighborhood of `A`
  (`exists_isLocalFrameOn_eqOn_of_isClosed`).

The support of a section `s` is taken to be the closure of `{x | s x ≠ 0}` in `M`, since
`tsupport` only applies to non-dependent functions. The proof reduces to Mathlib's
`exists_contMDiffSection_forall_mem_convex_of_local`, which glues local sections with a smooth
partition of unity.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Lemma 10.12, Exercise 10.14 and Proposition 10.15 (c).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Set

open scoped Topology Bundle Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞} [ContMDiffVectorBundle n F V I]

omit [ContMDiffVectorBundle n F V I] in
/-- Let `V` be a real vector bundle over a Hausdorff σ-compact smooth manifold `M` with a
finite-dimensional model, and let `n ≤ ∞`. Let `A` be a closed subset of `M`, `U` an open set
containing `A`, and `σ` a section of `V` such that every point of `A` has a neighborhood `W` and
a section `τ` that is `C^n` on `W` and equal to `σ` on `W ∩ A`. Then there is a global `C^n`
section `s` that is equal to `σ` on `A` and whose support, the closure of `{x | s x ≠ 0}`, is
contained in `U`. The values of `σ` outside `A` play no role. -/
theorem exists_contMDiffSection_eqOn_of_isClosed {A U : Set M} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (σ : (x : M) → V x)
    (hσ : ∀ x ∈ A, ∃ W ∈ 𝓝 x, ∃ τ : (y : M) → V y,
      CMDiff[W] n (T% τ) ∧ ∀ y ∈ W ∩ A, τ y = σ y) :
    ∃ s : Cₛ^n⟮I; F, V⟯, (∀ x ∈ A, s x = σ x) ∧ closure {x | s x ≠ 0} ⊆ U := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Shrink `U` to an open neighborhood `U'` of `A` whose closure lies in `U`.
  obtain ⟨U', hU', hAU', hU'U⟩ := normal_exists_closure_subset hA hU hAU
  -- Prescribe `σ` on `A`, anything on `U' \ A` and zero outside `U'`.
  let t : ∀ x, Set (V x) := fun x ↦ if x ∈ A then {σ x} else if x ∈ U' then univ else {0}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    simp only [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
    · exact convex_singleton _
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I V t ht fun x₀ ↦ by
    by_cases hx₀ : x₀ ∈ A
    · obtain ⟨W, hW, τ, hτ, hτσ⟩ := hσ x₀ hx₀
      refine ⟨W ∩ U', Filter.inter_mem hW (hU'.mem_nhds (hAU' hx₀)), τ,
        hτ.mono inter_subset_left, fun y hy ↦ ?_⟩
      by_cases hyA : y ∈ A
      · simp [t, hyA, hτσ y ⟨hy.1, hyA⟩]
      · simp [t, hyA, hy.2]
    · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hx₀, fun _ ↦ 0,
        (contMDiff_zeroSection ℝ V).contMDiffOn, fun y hy ↦ ?_⟩
      have hyA : y ∉ A := hy
      by_cases hyU' : y ∈ U' <;> simp [t, hyA, hyU']
  refine ⟨s, fun x hx ↦ by simpa [t, hx] using hs x, ?_⟩
  refine (closure_mono fun x hx ↦ ?_).trans hU'U
  by_contra hxU'
  have hxA : x ∉ A := fun h ↦ hxU' (hAU' h)
  exact hx (by simpa [t, hxA, hxU'] using hs x)

/-- Let `V` be a `C^n` real vector bundle, with `n ≤ ∞`, over a Hausdorff σ-compact smooth
manifold `M` with a finite-dimensional model. For every point `x`, every vector `v` of the fiber
over `x` and every neighborhood `U` of `x`, there is a global `C^n` section `s` with `s x = v`
whose support, the closure of `{y | s y ≠ 0}`, is contained in `U`. -/
theorem exists_contMDiffSection_apply_eq_of_mem_nhds {x : M} (v : V x) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ s : Cₛ^n⟮I; F, V⟯, s x = v ∧ closure {y | s y ≠ 0} ⊆ U := by
  classical
  obtain ⟨s, hs, hsupp⟩ := exists_contMDiffSection_eqOn_of_isClosed (I := I) (n := n)
    (isClosed_singleton (x := x)) isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hU)) (Pi.single x v)
    fun y hy ↦ by
      obtain ⟨W, hW, hτ⟩ := FiberBundle.exists_contMDiffOn_extend I F (k := n) v
      exact ⟨W, hy ▸ hW, FiberBundle.extend F v, hτ, fun z hz ↦ by
        obtain rfl : z = x := hz.2
        simp⟩
  exact ⟨s, by simpa using hs x rfl, hsupp.trans interior_subset⟩

/-- Let `V` be a `C^n` real vector bundle, with `n ≤ ∞`, over a Hausdorff σ-compact smooth
manifold `M` with a finite-dimensional model. Every vector `v` of the fiber over any point `x` is
the value at `x` of a global `C^n` section. -/
theorem exists_contMDiffSection_apply_eq {x : M} (v : V x) :
    ∃ s : Cₛ^n⟮I; F, V⟯, s x = v :=
  (exists_contMDiffSection_apply_eq_of_mem_nhds (I := I) v Filter.univ_mem).imp fun _ h ↦ h.1

omit [T2Space M] [SigmaCompactSpace M] in
/-- If sections that are continuous at `p` take linearly independent values at `p`, their values
stay linearly independent near `p`. -/
private theorem eventually_linearIndependent_of_continuousAt [FiniteDimensional ℝ F] {κ : Type*}
    {σ : κ → (x : M) → V x} {p : M} (hσ : ∀ i, ContinuousAt (T% (σ i)) p)
    (hli : LinearIndependent ℝ (σ · p)) :
    ∀ᶠ y in 𝓝 p, LinearIndependent ℝ (σ · y) := by
  let e := trivializationAt F V p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have := VectorBundle.finiteDimensional ℝ F V p
  have : Finite κ := hli.finite_of_isNoetherian
  -- The sections read in the trivialization `e`.
  let g : M → κ → F := fun y i ↦ (e ⟨y, σ i y⟩).2
  have hg : ContinuousAt g p := continuousAt_pi.2 fun i ↦
    ((e.continuousAt (e.mem_source.2 hpe)).comp (hσ i)).snd
  have hgp : LinearIndependent ℝ (g p) := by
    have h := hli.map' (e.linearEquivAt ℝ p hpe).toLinearMap (e.linearEquivAt ℝ p hpe).ker
    simpa [g, Function.comp_def, Trivialization.linearEquivAt_apply] using h
  filter_upwards [hg.eventually hgp.eventually, e.open_baseSet.mem_nhds hpe] with y hy hye
  refine LinearIndependent.of_comp (e.linearEquivAt ℝ y hye).toLinearMap ?_
  simpa [g, Function.comp_def, Trivialization.linearEquivAt_apply] using hy

omit [ContMDiffVectorBundle n F V I] in
/-- Let `V` be a real vector bundle over a Hausdorff σ-compact smooth manifold `M` with a
finite-dimensional model, whose model fiber `F` is finite-dimensional, and let `n ≤ ∞`. Let `A` be
a closed subset of `M` and `σ i`, for `i` in a finite type `ι` with `finrank ℝ F` elements,
sections of `V` such that the vectors `σ i x` are linearly independent for every `x ∈ A`, and every
point of `A` has, for each `i`, a neighborhood `W` and a section that is `C^n` on `W` and equal to
`σ i` on `W ∩ A`. Then there are an open set `W` containing `A` and global `C^n` sections `s i`,
equal to `σ i` on `A`, that form a `C^n` local frame of `V` on `W`. -/
theorem exists_isLocalFrameOn_eqOn_of_isClosed [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ F) {A : Set M} (hA : IsClosed A)
    (σ : ι → (x : M) → V x) (hli : ∀ x ∈ A, LinearIndependent ℝ (σ · x))
    (hσ : ∀ i, ∀ x ∈ A, ∃ W ∈ 𝓝 x, ∃ τ : (y : M) → V y,
      CMDiff[W] n (T% τ) ∧ ∀ y ∈ W ∩ A, τ y = σ i y) :
    ∃ W : Set M, IsOpen W ∧ A ⊆ W ∧ ∃ s : ι → Cₛ^n⟮I; F, V⟯,
      (∀ i, ∀ x ∈ A, s i x = σ i x) ∧ IsLocalFrameOn I F n (fun i x ↦ s i x) W := by
  choose s hs _ using fun i ↦ exists_contMDiffSection_eqOn_of_isClosed (I := I) (n := n) hA
    isOpen_univ (subset_univ A) (σ i) (hσ i)
  -- The points where the extended sections are linearly independent form an open set.
  let W : Set M := {x | LinearIndependent ℝ (fun i ↦ s i x)}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx ↦
    eventually_linearIndependent_of_continuousAt
      (fun i ↦ (s i).contMDiff.continuous.continuousAt) hx
  have hAW : A ⊆ W := fun x hx ↦ by
    have h : (fun i ↦ s i x) = (σ · x) := funext fun i ↦ hs i x hx
    simpa [W, h] using hli x hx
  refine ⟨W, hW, hAW, s, hs, ?_⟩
  exact
    { linearIndependent := fun hx ↦ hx
      generating := fun {x} hx ↦ by
        have := VectorBundle.finiteDimensional ℝ F V x
        refine (LinearIndependent.span_eq_top_of_card_eq_finrank' hx ?_).ge
        rw [hι, VectorBundle.finrank_eq ℝ F V]
      contMDiffOn := fun i ↦ (s i).contMDiff.contMDiffOn }
