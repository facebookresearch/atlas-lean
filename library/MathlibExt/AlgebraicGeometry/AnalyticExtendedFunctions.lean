/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticFunctionLimits

/-!
# Holomorphic extension of functions from a dense set

Let `Ω` be a dense set of complex points. A function on `Ω` that agrees on `Ω`, near every point of
an open set, with a holomorphic function has a unique holomorphic extension to the open set, given
by its limits along `Ω`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf

open TopologicalSpace Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {Ω : Set (space X)}
  {f g : space X → ℂ} {p : space X}

variable (d Ω f p) in
/-- The function `f` agrees on `Ω`, near the point `p`, with a holomorphic function. -/
def ExtendsAt : Prop :=
  ∃ N : Opens (space X), p ∈ N ∧ ∃ e : space X → ℂ, HolOn X d N e ∧ ∀ q ∈ N, q ∈ Ω → f q = e q

theorem extendsAt_iff : ExtendsAt d Ω f p ↔ ∃ N : Opens (space X), p ∈ N ∧
    ∃ e : space X → ℂ, HolOn X d N e ∧ ∀ q ∈ N, q ∈ Ω → f q = e q := by
  rw [ExtendsAt]

theorem extendsAt_of_holOn {N : Opens (space X)} (hp : p ∈ N) (h : HolOn X d N f) :
    ExtendsAt d Ω f p :=
  extendsAt_iff.2 ⟨N, hp, f, h, fun _ _ _ ↦ rfl⟩

theorem ExtendsAt.congr (h : ExtendsAt d Ω f p) {N : Opens (space X)} (hp : p ∈ N)
    (hfg : ∀ q ∈ N, q ∈ Ω → g q = f q) : ExtendsAt d Ω g p := by
  obtain ⟨N', hp', e, he, h⟩ := extendsAt_iff.1 h
  exact extendsAt_iff.2 ⟨N ⊓ N', ⟨hp, hp'⟩, e, he.mono (N := (N' : Set (space X)))
    (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
    (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N' from fun q hq ↦ hq.2),
    fun q hq hq' ↦ (hfg q hq.1 hq').trans (h q hq.2 hq')⟩

theorem ExtendsAt.add (hf : ExtendsAt d Ω f p) (hg : ExtendsAt d Ω g p) :
    ExtendsAt d Ω (fun q ↦ f q + g q) p := by
  obtain ⟨N, hp, e, he, h⟩ := extendsAt_iff.1 hf
  obtain ⟨N', hp', e', he', h'⟩ := extendsAt_iff.1 hg
  exact extendsAt_iff.2 ⟨N ⊓ N', ⟨hp, hp'⟩, fun q ↦ e q + e' q,
    (he.mono (N := (N : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N from fun q hq ↦ hq.1)).add
    (he'.mono (N := (N' : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N' from fun q hq ↦ hq.2)),
    fun q hq hq' ↦ by rw [h q hq.1 hq', h' q hq.2 hq']⟩

theorem ExtendsAt.mul (hf : ExtendsAt d Ω f p) (hg : ExtendsAt d Ω g p) :
    ExtendsAt d Ω (fun q ↦ f q * g q) p := by
  obtain ⟨N, hp, e, he, h⟩ := extendsAt_iff.1 hf
  obtain ⟨N', hp', e', he', h'⟩ := extendsAt_iff.1 hg
  exact extendsAt_iff.2 ⟨N ⊓ N', ⟨hp, hp'⟩, fun q ↦ e q * e' q,
    (he.mono (N := (N : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N from fun q hq ↦ hq.1)).mul
    (he'.mono (N := (N' : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N' from fun q hq ↦ hq.2)),
    fun q hq hq' ↦ by rw [h q hq.1 hq', h' q hq.2 hq']⟩

theorem extendsAt_const (r : ℂ) : ExtendsAt d Ω (fun _ ↦ r) p :=
  extendsAt_of_holOn (N := ⊤) trivial (holOn_const _ r)

theorem ExtendsAt.pow (hf : ExtendsAt d Ω f p) (n : ℕ) : ExtendsAt d Ω (fun q ↦ f q ^ n) p := by
  induction n with
  | zero => simpa using extendsAt_const (d := d) (Ω := Ω) (p := p) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

variable (Ω f p) in
/-- The limit of a function along `Ω`. -/
def ext : ℂ := limUnder (𝓝[Ω] p) f

/-- Two functions continuous on an open set agree there if they agree on its intersection with a
dense set. This is a corollary of `Set.EqOn.of_subset_closure` and
`Dense.open_subset_closure_inter`. -/
theorem eq_of_eq_on_dense (hΩ : Dense Ω) {N : Opens (space X)} (hf : ContinuousOn f N)
    (hg : ContinuousOn g N) (h : ∀ q ∈ N, q ∈ Ω → f q = g q) (hp : p ∈ N) : f p = g p := by
  have heq : Set.EqOn f g (↑N ∩ Ω) := fun q hq ↦ h q hq.1 hq.2
  exact heq.of_subset_closure hf hg Set.inter_subset_left (hΩ.open_subset_closure_inter N.2) hp

theorem ext_eq (hΩ : Dense Ω) {N : Opens (space X)} (hg : HolOn X d N g)
    (h : ∀ q ∈ N, q ∈ Ω → f q = g q) (hp : p ∈ N) : ext Ω f p = g p := by
  have : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hΩ p)
  have h₂ : Tendsto g (𝓝[Ω] p) (𝓝 (g p)) :=
    (hg.continuousOn.continuousAt (N.2.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds
  rw [ext]
  refine Tendsto.limUnder_eq (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (N.2.mem_nhds hp)] with q hq hq'
  exact (h q hq' hq).symm

/-- A function that extends near a point has a holomorphic extension there, given by its limits. -/
theorem ExtendsAt.exists_ext (hΩ : Dense Ω) (h : ExtendsAt d Ω f p) :
    ∃ N : Opens (space X), p ∈ N ∧ HolOn X d N (ext Ω f) ∧ ∀ q ∈ N, q ∈ Ω → f q = ext Ω f q := by
  obtain ⟨N, hp, e, he, h⟩ := extendsAt_iff.1 h
  have h₁ (q : space X) (hq : q ∈ N) : ext Ω f q = e q := ext_eq hΩ he h hq
  exact ⟨N, hp, he.congr h₁, fun q hq hq' ↦ (h q hq hq').trans (h₁ q hq).symm⟩

theorem holOn_ext (hΩ : Dense Ω) {N : Set (space X)} (h : ∀ p ∈ N, ExtendsAt d Ω f p) :
    HolOn X d N (ext Ω f) := by
  refine holOn_of_locally fun p hp ↦ ?_
  obtain ⟨N', hp', h', -⟩ := (h p hp).exists_ext hΩ
  exact ⟨N', N'.2.mem_nhds hp', h'⟩

theorem ext_of_mem (hΩ : Dense Ω) (h : ExtendsAt d Ω f p) (hp : p ∈ Ω) : ext Ω f p = f p := by
  obtain ⟨N, hp', -, h'⟩ := h.exists_ext hΩ
  exact (h' p hp' hp).symm

theorem ext_mul (hΩ : Dense Ω) (hf : ExtendsAt d Ω f p) (hg : ExtendsAt d Ω g p) :
    ext Ω (fun q ↦ f q * g q) p = ext Ω f p * ext Ω g p := by
  obtain ⟨N, hp, h, h'⟩ := hf.exists_ext hΩ
  obtain ⟨N', hp', h₁, h₁'⟩ := hg.exists_ext hΩ
  refine ext_eq (N := N ⊓ N') hΩ
    ((h.mono (N := (N : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N from fun q hq ↦ hq.1)).mul
    (h₁.mono (N := (N' : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N' from fun q hq ↦ hq.2)))
    (fun q hq hq' ↦ by rw [h' q hq.1 hq', h₁' q hq.2 hq']) ⟨hp, hp'⟩

theorem ext_congr (hΩ : Dense Ω) (hf : ExtendsAt d Ω f p) {N : Opens (space X)} (hp : p ∈ N)
    (h : ∀ q ∈ N, q ∈ Ω → g q = f q) : ext Ω g p = ext Ω f p := by
  obtain ⟨N', hp', h₁, h₁'⟩ := hf.exists_ext hΩ
  exact ext_eq (N := N ⊓ N') hΩ
    (h₁.mono (N := (N' : Set (space X))) (N' := ((N ⊓ N' : Opens (space X)) : Set (space X)))
      (show ((N ⊓ N' : Opens (space X)) : Set (space X)) ⊆ N' from fun q hq ↦ hq.2))
    (fun q hq hq' ↦ (h q hq.1 hq').trans (h₁' q hq.2 hq')) ⟨hp, hp'⟩

end MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
