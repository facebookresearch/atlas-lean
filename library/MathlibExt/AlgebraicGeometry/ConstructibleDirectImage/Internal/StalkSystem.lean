/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.NhdsWithin

/-!
# Stalk systems and complexes of sections

A stalk system over a space `B` is a vector space `M` with two families of subspaces
`N b ≤ Z b`, both open in `b`. The quotients `Z b ⧸ N b` are its stalks. The example to keep
in mind is a complex of soft sheaves: `M` consists of its compactly supported global sections
in one degree, `Z b` of those which are closed near `b`, and `N b` of those which are exact
near `b`. The condition `StalkSystem.IsLocSys H S b` says that the stalks are finite dimensional
and constant along the subset `S` near `b`.

A `SectionComplex k B` is a complex of vector spaces with, for each point `b` of `B`, the
subcomplex `V b` of sections vanishing near `b`. Its stalk complexes are the quotients by the
`V b`, and `SectionComplex.sys` is the stalk system of their cohomology in one degree. The outer
terms of a short exact sequence of section complexes have locally constant cohomology along a
subset when the two other terms do (`SectionComplex.ShortExact.isLocSys_left`,
`SectionComplex.ShortExact.isLocSys_right`).
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

/-- A vector space of sections over `B`, with the subspaces `Z b` of sections that define an
element of the stalk at `b` and `N b` of those that define zero. -/
structure StalkSystem (k : Type) [Field k] (B : Type) [TopologicalSpace B] where
  /-- The space of sections. -/
  M : Type
  /-- The sections form an abelian group. -/
  [addCommGroup : AddCommGroup M]
  /-- The sections form a vector space over `k`. -/
  [module : Module k M]
  /-- The sections defining an element of the stalk at a point. -/
  Z : B → Submodule k M
  /-- The sections defining zero in the stalk at a point. -/
  N : B → Submodule k M
  /-- Null sections define an element of the stalk. -/
  le : ∀ b, N b ≤ Z b
  /-- To define an element of the stalk is an open condition on the point. -/
  open_Z : ∀ b, ∀ m ∈ Z b, ∀ᶠ b' in 𝓝 b, m ∈ Z b'
  /-- To be null is an open condition on the point. -/
  open_N : ∀ b, ∀ m ∈ N b, ∀ᶠ b' in 𝓝 b, m ∈ N b'

attribute [instance] StalkSystem.addCommGroup StalkSystem.module

section Linear

variable {k : Type*} [Field k] {B : Type*} [TopologicalSpace B]

/-- An open family of subspaces contains a fixed finite-dimensional space near any point where
it does. -/
theorem eventually_le_of_open {M : Type*} [AddCommGroup M] [Module k M]
    {W : B → Submodule k M} {b : B} (hW : ∀ m ∈ W b, ∀ᶠ b' in 𝓝 b, m ∈ W b')
    (E : Submodule k M) [FiniteDimensional k E] (hE : E ≤ W b) : ∀ᶠ b' in 𝓝 b, E ≤ W b' := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional E).mpr ‹_›
  have : ∀ᶠ b' in 𝓝 b, ∀ m ∈ s, m ∈ W b' :=
    (Filter.eventually_all_finset s).mpr fun m hm ↦ hW m (hE (Submodule.subset_span hm))
  filter_upwards [this] with b' h
  exact Submodule.span_le.mpr h

/-- A linear relation which is total on a subspace contains the graph of a linear map on it. -/
theorem exists_linearMap_of_rel {M M' : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] (R : Submodule k (M × M')) (E : Submodule k M)
    (h : ∀ m ∈ E, ∃ m', (m, m') ∈ R) : ∃ σ : E →ₗ[k] M', ∀ e : E, ((e : M), σ e) ∈ R := by
  let R' : Submodule k (M × M') := R ⊓ E.comap (LinearMap.fst k M M')
  let p : R' →ₗ[k] E := ((LinearMap.fst k M M').comp R'.subtype).codRestrict E fun r ↦ r.2.2
  have hp : Function.Surjective p := fun e ↦ by
    obtain ⟨m', hm'⟩ := h e e.2
    exact ⟨⟨(e, m'), hm', e.2⟩, rfl⟩
  obtain ⟨g, hg⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨((LinearMap.snd k M M').comp R'.subtype).comp g, fun e ↦ ?_⟩
  have h1 : (g e : M × M').1 = e := congrArg Subtype.val (LinearMap.congr_fun hg e)
  have h2 := (g e).2.1
  rwa [← Prod.mk.eta (p := (g e : M × M')), h1] at h2

/- The graph of a linear map on a finite-dimensional space stays in an open family of linear
relations. -/
private theorem eventually_graph_of_open {M M' : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] {R : B → Submodule k (M × M')} {b : B}
    (hR : ∀ r ∈ R b, ∀ᶠ b' in 𝓝 b, r ∈ R b') (E : Submodule k M) [FiniteDimensional k E]
    (σ : E →ₗ[k] M') (hσ : ∀ e : E, ((e : M), σ e) ∈ R b) :
    ∀ᶠ b' in 𝓝 b, ∀ e : E, ((e : M), σ e) ∈ R b' := by
  let g : E →ₗ[k] M × M' := E.subtype.prod σ
  have h := eventually_le_of_open hR (LinearMap.range g) (by rintro _ ⟨e, rfl⟩; exact hσ e)
  filter_upwards [h] with b' hb e
  exact hb ⟨e, rfl⟩

end Linear

namespace StalkSystem

variable {k : Type} [Field k] {B : Type} [TopologicalSpace B]

/-- For each finite-dimensional `E ≤ Z b₀`, `E ⊓ N b ≤ N b₀` for `b` near `b₀` within `S`. -/
def CoInj (H : StalkSystem k B) (S : Set B) (b₀ : B) : Prop :=
  ∀ E : Submodule k H.M, FiniteDimensional k E → E ≤ H.Z b₀ →
    ∀ᶠ b in 𝓝[S] b₀, E ⊓ H.N b ≤ H.N b₀

/-- Surjectivity of the comparison of the stalk at `b₀` with the nearby stalks along `S`,
from a finite-dimensional space of sections. -/
def CoSurj (H : StalkSystem k B) (S : Set B) (b₀ : B) : Prop :=
  ∃ E : Submodule k H.M, FiniteDimensional k E ∧ E ≤ H.Z b₀ ∧
    ∀ᶠ b in 𝓝[S] b₀, H.Z b ≤ E ⊔ H.N b

/-- The stalks are finite dimensional and constant along `S` near `b₀`. -/
structure IsLocSys (H : StalkSystem k B) (S : Set B) (b₀ : B) : Prop where
  /-- Each finite-dimensional `E ≤ H.Z b₀` has its own neighbourhood for the `CoInj` test. -/
  coInj : H.CoInj S b₀
  /-- The comparison maps are surjective. -/
  coSurj : H.CoSurj S b₀

private theorem CoInj.mono {H : StalkSystem k B} {S T : Set B} {b₀ : B} (h : H.CoInj S b₀)
    (hT : 𝓝[T] b₀ ≤ 𝓝[S] b₀) : H.CoInj T b₀ := fun E hE hEZ ↦ hT (h E hE hEZ)

private theorem CoSurj.mono {H : StalkSystem k B} {S T : Set B} {b₀ : B} (h : H.CoSurj S b₀)
    (hT : 𝓝[T] b₀ ≤ 𝓝[S] b₀) : H.CoSurj T b₀ := by
  obtain ⟨E, hE, hEZ, h⟩ := h
  exact ⟨E, hE, hEZ, hT h⟩

/-- Local constancy along `S` near `b₀` only depends on the neighbourhoods of `b₀` within
`S`, and passes to smaller sets. -/
theorem IsLocSys.mono {H : StalkSystem k B} {S T : Set B} {b₀ : B} (h : H.IsLocSys S b₀)
    (hT : 𝓝[T] b₀ ≤ 𝓝[S] b₀) : H.IsLocSys T b₀ := ⟨h.coInj.mono hT, h.coSurj.mono hT⟩

/-- A system whose stalks vanish along `S` near `b₀` and at `b₀` is locally constant. -/
theorem isLocSys_of_le {H : StalkSystem k B} {S : Set B} {b₀ : B} (h₀ : H.Z b₀ ≤ H.N b₀)
    (h : ∀ᶠ b in 𝓝[S] b₀, H.Z b ≤ H.N b) : H.IsLocSys S b₀ where
  coInj _ _ hE := Eventually.of_forall fun _ ↦ inf_le_left.trans (hE.trans h₀)
  coSurj := ⟨⊥, inferInstance, bot_le, h.mono fun _ hb ↦ hb.trans le_sup_right⟩

/- A morphism of stalk systems, given by linear relations open in the point. Connecting
homomorphisms are of this form. -/
private structure Rel (H₁ H₂ : StalkSystem k B) where
  /- The relation at a point. -/
  R : B → Submodule k (H₁.M × H₂.M)
  /- The relation is open in the point. -/
  open_R : ∀ b, ∀ r ∈ R b, ∀ᶠ b' in 𝓝 b, r ∈ R b'
  /- Every section defining an element of the stalk is related to some section. -/
  dom : ∀ b, ∀ m ∈ H₁.Z b, ∃ m', (m, m') ∈ R b
  /- Related sections define elements of the target stalk. -/
  cod : ∀ b, ∀ r ∈ R b, r.2 ∈ H₂.Z b
  /- Related sections define elements of the source stalk. -/
  cod' : ∀ b, ∀ r ∈ R b, r.1 ∈ H₁.Z b
  /- The relation induces a well-defined map on stalks. -/
  null : ∀ b, ∀ r ∈ R b, r.1 ∈ H₁.N b → r.2 ∈ H₂.N b

/- Exactness at the middle term of two composable morphisms, at every stalk. -/
private structure Rel.Exact {H₁ H₂ H₃ : StalkSystem k B} (f : Rel H₁ H₂) (g : Rel H₂ H₃) :
    Prop where
  /- The composite is zero. -/
  comp : ∀ b m₁ m₂ m₃, (m₁, m₂) ∈ f.R b → (m₂, m₃) ∈ g.R b → m₃ ∈ H₃.N b
  /- The kernel is contained in the image. -/
  ex : ∀ b m₂ m₃, (m₂, m₃) ∈ g.R b → m₃ ∈ H₃.N b → ∃ m₁, (m₁, m₂) ∈ f.R b

variable {H₁ H₂ H₃ H₄ H₅ : StalkSystem k B} {S : Set B} {b₀ : B}

/- The four lemma for injectivity. -/
private theorem Rel.coInj_middle {f : Rel H₁ H₂} {g : Rel H₂ H₃} {h : Rel H₃ H₄} (hfg : f.Exact g)
    (hgh : g.Exact h) (s₁ : H₁.CoSurj S b₀) (i₂ : H₂.CoInj S b₀) (i₄ : H₄.CoInj S b₀) :
    H₃.CoInj S b₀ := by
  intro E hE hEZ
  obtain ⟨E₁, hE₁, hE₁Z, hs₁⟩ := s₁
  obtain ⟨σ, hσ⟩ := exists_linearMap_of_rel (h.R b₀) E fun m hm ↦ h.dom b₀ m (hEZ hm)
  let K : Submodule k H₃.M := ((H₄.N b₀).comap σ).map E.subtype
  have hKE : K ≤ E := by rintro _ ⟨e, -, rfl⟩; exact e.2
  have hK : FiniteDimensional k K := Submodule.finiteDimensional_of_le hKE
  have hKmem (e : E) (he : σ e ∈ H₄.N b₀) : (e : H₃.M) ∈ K := ⟨e, he, rfl⟩
  let g' : Submodule k (H₃.M × H₂.M) :=
    (g.R b₀).comap (LinearEquiv.prodComm k H₃.M H₂.M).toLinearMap
  obtain ⟨τ, hτ⟩ := exists_linearMap_of_rel g' K (by
    rintro _ ⟨e, he, rfl⟩
    exact hgh.ex b₀ _ _ (hσ e) he)
  have hτ (e : K) : (τ e, (e : H₃.M)) ∈ g.R b₀ := hτ e
  obtain ⟨ρ, hρ⟩ := exists_linearMap_of_rel (f.R b₀) E₁ fun m hm ↦ f.dom b₀ m (hE₁Z hm)
  let E₂ : Submodule k H₂.M := LinearMap.range τ ⊔ LinearMap.range ρ
  have hE₂Z : E₂ ≤ H₂.Z b₀ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨e, rfl⟩; exact g.cod' b₀ _ (hτ e)
    · rintro _ ⟨e, rfl⟩; exact f.cod b₀ _ (hρ e)
  have hτ' : ∀ᶠ b in 𝓝 b₀, ∀ e : K, (τ e, (e : H₃.M)) ∈ g.R b := by
    have := eventually_le_of_open (g.open_R b₀) (LinearMap.range (τ.prod K.subtype))
      (by rintro _ ⟨e, rfl⟩; exact hτ e)
    filter_upwards [this] with b hb e
    exact hb ⟨e, rfl⟩
  have hσ' := eventually_graph_of_open (h.open_R b₀) E σ hσ
  have hρ' := eventually_graph_of_open (f.open_R b₀) E₁ ρ hρ
  have hi₄ := i₄ (LinearMap.range σ) inferInstance
    (by rintro _ ⟨e, rfl⟩; exact h.cod b₀ _ (hσ e))
  have hi₂ := i₂ E₂ inferInstance hE₂Z
  filter_upwards [hs₁, hi₂, hi₄, mem_nhdsWithin_of_mem_nhds hτ', mem_nhdsWithin_of_mem_nhds hσ',
    mem_nhdsWithin_of_mem_nhds hρ'] with b hs₁ hi₂ hi₄ hτb hσb hρb
  rintro e ⟨heE, heN⟩
  have h4 : σ ⟨e, heE⟩ ∈ H₄.N b₀ := hi₄ ⟨⟨_, rfl⟩, h.null b _ (hσb ⟨e, heE⟩) heN⟩
  have heK : e ∈ K := hKmem ⟨e, heE⟩ h4
  obtain ⟨m₁, hm₁⟩ := hfg.ex b _ _ (hτb ⟨e, heK⟩) heN
  obtain ⟨e₁, he₁, n₁, hn₁, hsum⟩ := Submodule.mem_sup.mp (hs₁ (f.cod' b _ hm₁))
  have hd : (n₁, τ ⟨e, heK⟩ - ρ ⟨e₁, he₁⟩) ∈ f.R b := by
    obtain rfl : e₁ + n₁ = m₁ := hsum
    simpa using (f.R b).sub_mem hm₁ (hρb ⟨e₁, he₁⟩)
  have hN₂ : τ ⟨e, heK⟩ - ρ ⟨e₁, he₁⟩ ∈ H₂.N b₀ :=
    hi₂ ⟨E₂.sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩),
      f.null b _ hd hn₁⟩
  obtain ⟨x, hx⟩ := g.dom b₀ _ (f.cod b₀ _ (hρ ⟨e₁, he₁⟩))
  have hxN : x ∈ H₃.N b₀ := hfg.comp b₀ _ _ _ (hρ ⟨e₁, he₁⟩) hx
  have : e - x ∈ H₃.N b₀ := g.null b₀ (_, _) ((g.R b₀).sub_mem (hτ ⟨e, heK⟩) hx) hN₂
  simpa using (H₃.N b₀).add_mem this hxN

/- The four lemma for surjectivity. -/
private theorem Rel.coSurj_middle {g : Rel H₂ H₃} {h : Rel H₃ H₄} {l : Rel H₄ H₅} (hgh : g.Exact h)
    (hhl : h.Exact l) (s₂ : H₂.CoSurj S b₀) (s₄ : H₄.CoSurj S b₀) (i₅ : H₅.CoInj S b₀) :
    H₃.CoSurj S b₀ := by
  obtain ⟨E₂, hE₂, hE₂Z, hs₂⟩ := s₂
  obtain ⟨E₄, hE₄, hE₄Z, hs₄⟩ := s₄
  obtain ⟨σ, hσ⟩ := exists_linearMap_of_rel (l.R b₀) E₄ fun m hm ↦ l.dom b₀ m (hE₄Z hm)
  let K : Submodule k H₄.M := ((H₅.N b₀).comap σ).map E₄.subtype
  have hKE : K ≤ E₄ := by rintro _ ⟨e, -, rfl⟩; exact e.2
  have hK : FiniteDimensional k K := Submodule.finiteDimensional_of_le hKE
  have hKmem (e : E₄) (he : σ e ∈ H₅.N b₀) : (e : H₄.M) ∈ K := ⟨e, he, rfl⟩
  let h' : Submodule k (H₄.M × H₃.M) :=
    (h.R b₀).comap (LinearEquiv.prodComm k H₄.M H₃.M).toLinearMap
  obtain ⟨τ, hτ⟩ := exists_linearMap_of_rel h' K (by
    rintro _ ⟨e, he, rfl⟩
    exact hhl.ex b₀ _ _ (hσ e) he)
  have hτ (e : K) : (τ e, (e : H₄.M)) ∈ h.R b₀ := hτ e
  obtain ⟨ρ, hρ⟩ := exists_linearMap_of_rel (g.R b₀) E₂ fun m hm ↦ g.dom b₀ m (hE₂Z hm)
  have hτ' : ∀ᶠ b in 𝓝 b₀, ∀ e : K, (τ e, (e : H₄.M)) ∈ h.R b := by
    have := eventually_le_of_open (h.open_R b₀) (LinearMap.range (τ.prod K.subtype))
      (by rintro _ ⟨e, rfl⟩; exact hτ e)
    filter_upwards [this] with b hb e
    exact hb ⟨e, rfl⟩
  have hσ' := eventually_graph_of_open (l.open_R b₀) E₄ σ hσ
  have hρ' := eventually_graph_of_open (g.open_R b₀) E₂ ρ hρ
  have hi₅ := i₅ (LinearMap.range σ) inferInstance
    (by rintro _ ⟨e, rfl⟩; exact l.cod b₀ _ (hσ e))
  refine ⟨LinearMap.range τ ⊔ LinearMap.range ρ, inferInstance, sup_le ?_ ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩; exact h.cod' b₀ _ (hτ e)
  · rintro _ ⟨e, rfl⟩; exact g.cod b₀ _ (hρ e)
  filter_upwards [hs₂, hs₄, hi₅, mem_nhdsWithin_of_mem_nhds hτ', mem_nhdsWithin_of_mem_nhds hσ',
    mem_nhdsWithin_of_mem_nhds hρ'] with b hs₂ hs₄ hi₅ hτb hσb hρb z hz
  obtain ⟨m₄, hm₄⟩ := h.dom b z hz
  obtain ⟨e₄, he₄, n₄, hn₄, rfl⟩ := Submodule.mem_sup.mp (hs₄ (h.cod b _ hm₄))
  obtain ⟨m₅, hm₅⟩ := l.dom b _ (h.cod b _ hm₄)
  have hm₅N : m₅ ∈ H₅.N b := hhl.comp b _ _ _ hm₄ hm₅
  have h5 : m₅ - σ ⟨e₄, he₄⟩ ∈ H₅.N b := by
    refine l.null b (n₄, _) ?_ hn₄
    simpa using (l.R b).sub_mem hm₅ (hσb ⟨e₄, he₄⟩)
  have hσN : σ ⟨e₄, he₄⟩ ∈ H₅.N b₀ :=
    hi₅ ⟨⟨_, rfl⟩, by simpa using (H₅.N b).sub_mem hm₅N h5⟩
  have heK : e₄ ∈ K := hKmem ⟨e₄, he₄⟩ hσN
  have h4 : (z - τ ⟨e₄, heK⟩, n₄) ∈ h.R b := by
    simpa using (h.R b).sub_mem hm₄ (hτb ⟨e₄, heK⟩)
  obtain ⟨m₂, hm₂⟩ := hgh.ex b _ _ h4 hn₄
  obtain ⟨e₂, he₂, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp (hs₂ (g.cod' b _ hm₂))
  have h3 : z - τ ⟨e₄, heK⟩ - ρ ⟨e₂, he₂⟩ ∈ H₃.N b := by
    refine g.null b (n₂, _) ?_ hn₂
    simpa using (g.R b).sub_mem hm₂ (hρb ⟨e₂, he₂⟩)
  have : z = (τ ⟨e₄, heK⟩ + ρ ⟨e₂, he₂⟩) + (z - τ ⟨e₄, heK⟩ - ρ ⟨e₂, he₂⟩) := by abel
  rw [this]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩) h3

/- The five lemma: the middle term of an exact sequence of stalk systems is locally constant
when the four outer terms are. -/
private theorem Rel.isLocSys_middle {f : Rel H₁ H₂} {g : Rel H₂ H₃} {h : Rel H₃ H₄} {l : Rel H₄ H₅}
    (hfg : f.Exact g) (hgh : g.Exact h) (hhl : h.Exact l) (l₁ : H₁.IsLocSys S b₀)
    (l₂ : H₂.IsLocSys S b₀) (l₄ : H₄.IsLocSys S b₀) (l₅ : H₅.IsLocSys S b₀) :
    H₃.IsLocSys S b₀ :=
  ⟨Rel.coInj_middle hfg hgh l₁.coSurj l₂.coInj l₄.coInj,
    Rel.coSurj_middle hgh hhl l₂.coSurj l₄.coSurj l₅.coInj⟩

/-- Transfer of local constancy along a map of base spaces continuous at the point and a linear map
of sections which is an isomorphism on the stalks involved. -/
theorem IsLocSys.transfer {B' : Type} [TopologicalSpace B'] {H : StalkSystem k B}
    {H' : StalkSystem k B'} {S : Set B} {S' : Set B'} {b₀ : B} (θ : H.M →ₗ[k] H'.M) (β : B → B')
    (h' : H'.IsLocSys S' (β b₀)) (hβ : Tendsto β (𝓝[S] b₀) (𝓝[S'] (β b₀)))
    (hZ : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H.Z b, θ m ∈ H'.Z (β b)) (hZ₀ : ∀ m ∈ H.Z b₀, θ m ∈ H'.Z (β b₀))
    (hN : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H.N b, θ m ∈ H'.N (β b))
    (inj : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H.Z b, θ m ∈ H'.N (β b) → m ∈ H.N b)
    (inj₀ : ∀ m ∈ H.Z b₀, θ m ∈ H'.N (β b₀) → m ∈ H.N b₀)
    (surj : ∀ m' ∈ H'.Z (β b₀), ∃ m ∈ H.Z b₀, m' - θ m ∈ H'.N (β b₀)) : H.IsLocSys S b₀ where
  coInj E hE hEZ := by
    have h := hβ.eventually (h'.coInj (E.map θ) (Module.Finite.map E θ)
      (by rintro _ ⟨m, hm, rfl⟩; exact hZ₀ m (hEZ hm)))
    filter_upwards [h, hN] with b h hN m hm
    exact inj₀ m (hEZ hm.1) (h ⟨⟨m, hm.1, rfl⟩, hN m hm.2⟩)
  coSurj := by
    obtain ⟨E', hE', hE'Z, h⟩ := h'.coSurj
    let R (b' : B') (b : B) : Submodule k (H'.M × H.M) :=
      { carrier := {p | p.2 ∈ H.Z b ∧ p.1 - θ p.2 ∈ H'.N b'}
        zero_mem' := ⟨zero_mem _, by simp⟩
        add_mem' := fun {p q} hp hq ↦ ⟨add_mem hp.1 hq.1, by
          have := add_mem hp.2 hq.2
          rwa [sub_add_sub_comm, ← map_add] at this⟩
        smul_mem' := fun c p hp ↦ ⟨Submodule.smul_mem _ c hp.1, by
          have := Submodule.smul_mem _ c hp.2
          rwa [smul_sub, ← map_smul] at this⟩ }
    obtain ⟨ε, hε⟩ := exists_linearMap_of_rel (R (β b₀) b₀) E' fun m' hm' ↦ surj m' (hE'Z hm')
    have h1 : ∀ᶠ b in 𝓝 b₀, LinearMap.range ε ≤ H.Z b := eventually_le_of_open (H.open_Z b₀) _
      (by rintro _ ⟨e, rfl⟩; exact (hε e).1)
    have h2 : ∀ᶠ b' in 𝓝 (β b₀), LinearMap.range (E'.subtype - θ ∘ₗ ε) ≤ H'.N b' :=
      eventually_le_of_open (H'.open_N (β b₀)) _ (by rintro _ ⟨e, rfl⟩; exact (hε e).2)
    refine ⟨LinearMap.range ε, inferInstance, by rintro _ ⟨e, rfl⟩; exact (hε e).1, ?_⟩
    filter_upwards [hβ.eventually h, mem_nhdsWithin_of_mem_nhds h1,
      (hβ.mono_right nhdsWithin_le_nhds).eventually h2, hZ, inj] with b h h1 h2 hZ inj z hz
    obtain ⟨e, he, n, hn, hsum⟩ := Submodule.mem_sup.mp (h (hZ z hz))
    refine Submodule.mem_sup.mpr ⟨ε ⟨e, he⟩, ⟨_, rfl⟩, z - ε ⟨e, he⟩, ?_, by abel⟩
    refine inj _ (sub_mem hz (h1 ⟨_, rfl⟩)) ?_
    have := add_mem hn (h2 ⟨⟨e, he⟩, rfl⟩)
    rw [map_sub, ← hsum]
    convert this using 1
    simp only [LinearMap.sub_apply, Submodule.subtype_apply, LinearMap.comp_apply]
    abel

/-- Transfer of local constancy along a linear map of sections in the direction of the map. -/
theorem IsLocSys.transfer' {B' : Type} [TopologicalSpace B'] {H : StalkSystem k B}
    {H' : StalkSystem k B'} {S : Set B} {S' : Set B'} {b₀ : B} (θ : H'.M →ₗ[k] H.M) (β : B → B')
    (h' : H'.IsLocSys S' (β b₀)) (hβ : Tendsto β (𝓝[S] b₀) (𝓝[S'] (β b₀)))
    (hZ₀ : ∀ m ∈ H'.Z (β b₀), θ m ∈ H.Z b₀)
    (hN : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H'.N (β b), θ m ∈ H.N b)
    (hN₀ : ∀ m ∈ H'.N (β b₀), θ m ∈ H.N b₀)
    (inj : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H'.Z (β b), θ m ∈ H.N b → m ∈ H'.N (β b))
    (surj : ∀ᶠ b in 𝓝[S] b₀, ∀ m ∈ H.Z b, ∃ m' ∈ H'.Z (β b), m - θ m' ∈ H.N b)
    (surj₀ : ∀ m ∈ H.Z b₀, ∃ m' ∈ H'.Z (β b₀), m - θ m' ∈ H.N b₀) : H.IsLocSys S b₀ where
  coInj E hE hEZ := by
    let R : Submodule k (H.M × H'.M) :=
      { carrier := {p | p.2 ∈ H'.Z (β b₀) ∧ p.1 - θ p.2 ∈ H.N b₀}
        zero_mem' := ⟨zero_mem _, by simp⟩
        add_mem' := fun {p q} hp hq ↦ ⟨add_mem hp.1 hq.1, by
          have := add_mem hp.2 hq.2
          rwa [sub_add_sub_comm, ← map_add] at this⟩
        smul_mem' := fun c p hp ↦ ⟨Submodule.smul_mem _ c hp.1, by
          have := Submodule.smul_mem _ c hp.2
          rwa [smul_sub, ← map_smul] at this⟩ }
    obtain ⟨ε, hε⟩ := exists_linearMap_of_rel R E fun m hm ↦ surj₀ m (hEZ hm)
    have h1 := hβ.eventually (h'.coInj (LinearMap.range ε) inferInstance
      (by rintro _ ⟨e, rfl⟩; exact (hε e).1))
    have h2 : ∀ᶠ b in 𝓝 b₀, LinearMap.range (E.subtype - θ ∘ₗ ε) ≤ H.N b :=
      eventually_le_of_open (H.open_N b₀) _ (by rintro _ ⟨e, rfl⟩; exact (hε e).2)
    have h3 : ∀ᶠ b' in 𝓝 (β b₀), LinearMap.range ε ≤ H'.Z b' :=
      eventually_le_of_open (H'.open_Z (β b₀)) _ (by rintro _ ⟨e, rfl⟩; exact (hε e).1)
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds h2,
      (hβ.mono_right nhdsWithin_le_nhds).eventually h3, inj] with b h1 h2 h3 inj e he
    have h4 : θ (ε ⟨e, he.1⟩) ∈ H.N b := by
      have := sub_mem he.2 (h2 ⟨⟨e, he.1⟩, rfl⟩)
      simpa using this
    have h5 := h1 ⟨⟨_, rfl⟩, inj _ (h3 ⟨_, rfl⟩) h4⟩
    simpa using add_mem (hε ⟨e, he.1⟩).2 (hN₀ _ h5)
  coSurj := by
    obtain ⟨E', hE', hE'Z, h⟩ := h'.coSurj
    refine ⟨E'.map θ, Module.Finite.map E' θ, ?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; exact hZ₀ m (hE'Z hm)
    filter_upwards [hβ.eventually h, hN, surj] with b h hN surj z hz
    obtain ⟨m', hm', hd⟩ := surj z hz
    obtain ⟨e, he, n, hn, rfl⟩ := Submodule.mem_sup.mp (h hm')
    refine Submodule.mem_sup.mpr ⟨θ e, ⟨e, he, rfl⟩, z - θ e, ?_, by abel⟩
    have := add_mem hd (hN n hn)
    rwa [map_add, ← sub_sub, sub_add_cancel] at this

end StalkSystem

/-- A complex of vector spaces of sections over `B`, with the subcomplexes of sections vanishing
near each point. -/
structure SectionComplex (k : Type) [Field k] (B : Type) [TopologicalSpace B] where
  /-- The sections in each degree. -/
  X : ℤ → Type
  /-- The sections in each degree form an abelian group. -/
  [addCommGroup : ∀ j, AddCommGroup (X j)]
  /-- The sections in each degree form a vector space over `k`. -/
  [module : ∀ j, Module k (X j)]
  /-- The differentials; only those between consecutive degrees are used. -/
  d : ∀ i j, X i →ₗ[k] X j
  /-- The composite of two differentials is zero. -/
  d_comp_d : ∀ i j l (s : X i), d j l (d i j s) = 0
  /-- The sections vanishing near a point. -/
  V : B → ∀ j, Submodule k (X j)
  /-- The differentials preserve vanishing near a point. -/
  d_mem : ∀ {b i j s}, s ∈ V b i → d i j s ∈ V b j
  /-- Vanishing near a point is an open condition on the point. -/
  open_V : ∀ b j, ∀ s ∈ V b j, ∀ᶠ b' in 𝓝 b, s ∈ V b' j

attribute [instance] SectionComplex.addCommGroup SectionComplex.module

namespace SectionComplex

variable {k : Type} [Field k] {B : Type} [TopologicalSpace B]

/-- The stalk system of the cohomology in degree `j`. -/
abbrev sys (F : SectionComplex k B) (j : ℤ) : StalkSystem k B where
  M := F.X j
  Z b := (F.V b (j + 1)).comap (F.d j (j + 1))
  N b := LinearMap.range (F.d (j - 1) j) ⊔ F.V b j
  le b := by
    refine sup_le ?_ fun s hs ↦ F.d_mem hs
    rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap, F.d_comp_d]
    exact zero_mem _
  open_Z b s hs := F.open_V b _ _ hs
  open_N b s hs := by
    obtain ⟨_, ⟨t, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    filter_upwards [F.open_V b _ v hv] with b' h
    exact Submodule.add_mem_sup ⟨t, rfl⟩ h

variable (F : SectionComplex k B) {i j : ℤ} {b : B}

/-- A section is a stalk cycle at `b` iff it is closed near `b` (`Submodule.mem_comap`). -/
theorem mem_Z (hij : i + 1 = j) {s : F.X i} : s ∈ (F.sys i).Z b ↔ F.d i j s ∈ F.V b j := by
  subst hij
  exact Submodule.mem_comap

/-- A section is null at `b` if and only if it is, near `b`, the differential of a section. -/
theorem mem_N (hij : i + 1 = j) {s : F.X j} :
    s ∈ (F.sys j).N b ↔ ∃ t : F.X i, s - F.d i j t ∈ F.V b j := by
  obtain rfl : i = j - 1 := by omega
  refine ⟨fun h ↦ ?_, fun ⟨t, h⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨t, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨t, by simpa using hv⟩
  · exact Submodule.mem_sup.mpr ⟨_, ⟨t, rfl⟩, _, h, by abel⟩

/-- The sections vanishing near `b` are null at `b`. -/
theorem V_le_N : F.V b j ≤ (F.sys j).N b := le_sup_right

/-- The stalk cohomology at `b` vanishes in all degrees greater than `c`. -/
def VanishAt (c : ℤ) (b : B) : Prop := ∀ j, c < j → (F.sys j).Z b ≤ (F.sys j).N b

variable {F} in
/-- Vanishing in degrees greater than `c` implies vanishing in degrees greater than any `c' ≥ c`. -/
theorem VanishAt.mono {c c' : ℤ} (h : F.VanishAt c b) (hc : c ≤ c') : F.VanishAt c' b :=
  fun j hj ↦ h j (hc.trans_lt hj)

/-- A morphism of section complexes. -/
structure Hom (F G : SectionComplex k B) where
  /-- The linear maps in each degree. -/
  f : ∀ j, F.X j →ₗ[k] G.X j
  /-- The linear maps commute with the differentials. -/
  comm : ∀ i j s, f j (F.d i j s) = G.d i j (f i s)
  /-- The linear maps preserve vanishing near a point. -/
  map_V : ∀ {b j s}, s ∈ F.V b j → f j s ∈ G.V b j

variable {F} {G H : SectionComplex k B}

private theorem Hom.map_N (φ : Hom F G) {s : F.X j} (h : s ∈ (F.sys j).N b) :
    φ.f j s ∈ (G.sys j).N b := by
  obtain ⟨t, ht⟩ := (F.mem_N (sub_add_cancel j 1)).mp h
  refine (G.mem_N (sub_add_cancel j 1)).mpr ⟨φ.f _ t, ?_⟩
  rw [← φ.comm, ← map_sub]
  exact φ.map_V ht

private theorem Hom.map_Z (φ : Hom F G) {s : F.X j} (h : s ∈ (F.sys j).Z b) :
    φ.f j s ∈ (G.sys j).Z b := by
  rw [G.mem_Z rfl, ← φ.comm]
  exact φ.map_V h

/- The morphism of stalk systems induced by a morphism of section complexes. -/
private def Hom.rel (φ : Hom F G) (j : ℤ) : StalkSystem.Rel (F.sys j) (G.sys j) where
  R b :=
    { carrier := {p | p.1 ∈ (F.sys j).Z b ∧ p.2 - φ.f j p.1 ∈ (G.sys j).N b}
      zero_mem' := ⟨zero_mem _, by simp⟩
      add_mem' := fun {p q} hp hq ↦ ⟨add_mem hp.1 hq.1, by
        have := add_mem hp.2 hq.2
        rwa [sub_add_sub_comm, ← map_add] at this⟩
      smul_mem' := fun c p hp ↦ ⟨Submodule.smul_mem _ c hp.1, by
        have := Submodule.smul_mem _ c hp.2
        rwa [smul_sub, ← map_smul] at this⟩ }
  open_R b p hp := ((F.sys j).open_Z b _ hp.1).and ((G.sys j).open_N b _ hp.2)
  dom b s hs := ⟨φ.f j s, hs, by simp⟩
  cod b p hp := by
    have := add_mem ((G.sys j).le b hp.2) (φ.map_Z hp.1)
    simpa using this
  cod' b p hp := hp.1
  null b p hp h := by
    have := add_mem hp.2 (φ.map_N h)
    simpa using this

/-- Short exact sequences of section complexes, stated on the stalk complexes. -/
structure ShortExact (φ : Hom F G) (ψ : Hom G H) : Prop where
  /-- The composite of the two morphisms is zero. -/
  zero : ∀ j s, ψ.f j (φ.f j s) = 0
  /-- The first morphism is injective on the stalk complexes. -/
  inj : ∀ {b j s}, φ.f j s ∈ G.V b j → s ∈ F.V b j
  /-- On the stalk complexes, the kernel of the second morphism lies in the image of the first. -/
  exact : ∀ {b j g}, ψ.f j g ∈ H.V b j → ∃ s, g - φ.f j s ∈ G.V b j
  /-- The second morphism is surjective on the stalk complexes. -/
  surj : ∀ b j h, ∃ g, h - ψ.f j g ∈ H.V b j

namespace ShortExact

variable {φ : Hom F G} {ψ : Hom G H} (e : ShortExact φ ψ)

include e in
/- The connecting morphism of the long exact sequence. -/
private def conn (i j : ℤ) (hij : i + 1 = j) : StalkSystem.Rel (H.sys i) (F.sys j) where
  R b :=
    { carrier := {p | ∃ g : G.X i, p.1 - ψ.f i g ∈ H.V b i ∧ G.d i j g - φ.f j p.2 ∈ G.V b j}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro p q ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩
        refine ⟨g + g', ?_, ?_⟩
        · have := add_mem h1 h1'
          rwa [sub_add_sub_comm, ← map_add] at this
        · have := add_mem h2 h2'
          rwa [sub_add_sub_comm, ← map_add, ← map_add] at this
      smul_mem' := by
        rintro c p ⟨g, h1, h2⟩
        refine ⟨c • g, ?_, ?_⟩
        · have := Submodule.smul_mem _ c h1
          rwa [smul_sub, ← map_smul] at this
        · have := Submodule.smul_mem _ c h2
          rwa [smul_sub, ← map_smul, ← map_smul] at this }
  open_R b p hp := by
    obtain ⟨g, h1, h2⟩ := hp
    filter_upwards [H.open_V b _ _ h1, G.open_V b _ _ h2] with b' h1 h2
    exact ⟨g, h1, h2⟩
  dom b h hh := by
    obtain ⟨g, hg⟩ := e.surj b i h
    have h1 : ψ.f j (G.d i j g) ∈ H.V b j := by
      have := sub_mem ((H.mem_Z hij).mp hh) (H.d_mem (j := j) hg)
      rwa [map_sub, sub_sub_cancel, ← ψ.comm] at this
    obtain ⟨s, hs⟩ := e.exact h1
    exact ⟨s, g, hg, hs⟩
  cod b p hp := by
    obtain ⟨g, h1, h2⟩ := hp
    refine (F.mem_Z rfl).mpr (e.inj ?_)
    have := neg_mem (G.d_mem (j := j + 1) h2)
    rwa [map_sub, G.d_comp_d, zero_sub, neg_neg, ← φ.comm] at this
  cod' b p hp := by
    obtain ⟨g, h1, h2⟩ := hp
    refine (H.mem_Z hij).mpr ?_
    have := add_mem (H.d_mem (j := j) h1) (ψ.map_V h2)
    rwa [map_sub, map_sub, e.zero, sub_zero, ψ.comm, sub_add_cancel] at this
  null b p hp h := by
    obtain ⟨g, h1, h2⟩ := hp
    obtain ⟨h₀, hh₀⟩ := (H.mem_N (sub_add_cancel i 1)).mp h
    obtain ⟨g₀, hg₀⟩ := e.surj b (i - 1) h₀
    have h3 : ψ.f i (g - G.d (i - 1) i g₀) ∈ H.V b i := by
      have := sub_mem (add_mem hh₀ (H.d_mem (j := i) hg₀)) h1
      rw [map_sub, ← ψ.comm] at this
      rw [map_sub]
      convert this using 1
      abel
    obtain ⟨s₀, hs₀⟩ := e.exact h3
    refine (F.mem_N hij).mpr ⟨s₀, e.inj ?_⟩
    have := sub_mem (G.d_mem (j := j) hs₀) h2
    rw [map_sub, map_sub, G.d_comp_d, sub_zero, ← φ.comm] at this
    rw [map_sub]
    convert this using 1
    abel

include e in
private theorem exact₂ (j : ℤ) : (φ.rel j).Exact (ψ.rel j) where
  comp b s g h h1 h2 := by
    have := add_mem h2.2 (ψ.map_N h1.2)
    simpa [e.zero] using this
  ex b g h h2 hh := by
    have h3 : ψ.f j g ∈ (H.sys j).N b := by simpa using sub_mem hh h2.2
    obtain ⟨h₀, hh₀⟩ := (H.mem_N (sub_add_cancel j 1)).mp h3
    obtain ⟨g₀, hg₀⟩ := e.surj b (j - 1) h₀
    have h4 : ψ.f j (g - G.d (j - 1) j g₀) ∈ H.V b j := by
      have := add_mem hh₀ (H.d_mem (j := j) hg₀)
      rw [map_sub, ← ψ.comm] at this
      rw [map_sub]
      convert this using 1
      abel
    obtain ⟨s, hs⟩ := e.exact h4
    refine ⟨s, (F.mem_Z rfl).mpr (e.inj ?_), (G.mem_N (sub_add_cancel j 1)).mpr ⟨g₀, ?_⟩⟩
    · have := sub_mem ((G.mem_Z rfl).mp h2.1) (G.d_mem (j := j + 1) hs)
      rw [map_sub, map_sub, G.d_comp_d, sub_zero, sub_sub_cancel, ← φ.comm] at this
      exact this
    · rw [sub_right_comm]; exact hs

include e in
private theorem exact₃ (i j : ℤ) (hij : i + 1 = j) : (ψ.rel i).Exact (e.conn i j hij) where
  comp b g h s h1 h2 := by
    have h3 : (ψ.f i g, (0 : F.X j)) ∈ (e.conn i j hij).R b :=
      ⟨g, by simp, by simpa using (G.mem_Z hij).mp h1.1⟩
    have := (e.conn i j hij).null b _ (sub_mem h2 h3) h1.2
    simpa using this
  ex b h s h1 hs := by
    obtain ⟨g, h1, h2⟩ := h1
    obtain ⟨s₀, hs₀⟩ := (F.mem_N hij).mp hs
    refine ⟨g - φ.f i s₀, (G.mem_Z hij).mpr ?_, H.V_le_N ?_⟩
    · have := add_mem h2 (φ.map_V hs₀)
      rw [map_sub, φ.comm] at this
      rw [map_sub]
      convert this using 1
      abel
    · rw [map_sub, e.zero, sub_zero]; exact h1

include e in
private theorem exact₁ (i j : ℤ) (hij : i + 1 = j) : (e.conn i j hij).Exact (φ.rel j) where
  comp b h s g h1 h2 := by
    obtain ⟨g₀, -, h1⟩ := h1
    have h3 : φ.f j s ∈ (G.sys j).N b :=
      (G.mem_N hij).mpr ⟨g₀, by rw [← neg_sub]; exact neg_mem h1⟩
    simpa using add_mem h2.2 h3
  ex b s g h1 hg := by
    have h2 : φ.f j s ∈ (G.sys j).N b := by simpa using sub_mem hg h1.2
    obtain ⟨g₀, hg₀⟩ := (G.mem_N hij).mp h2
    exact ⟨ψ.f i g₀, g₀, by simp, by rw [← neg_sub]; exact neg_mem hg₀⟩

variable {S : Set B} {b₀ : B}

include e in
/-- The kernel of a surjection of section complexes has locally constant cohomology along `S`
near `b₀` when the source and the target do. -/
theorem isLocSys_left (hG : ∀ j, (G.sys j).IsLocSys S b₀)
    (hH : ∀ j, (H.sys j).IsLocSys S b₀) (j : ℤ) : (F.sys j).IsLocSys S b₀ :=
  StalkSystem.Rel.isLocSys_middle (e.exact₃ (j - 1) j (sub_add_cancel j 1))
    (e.exact₁ (j - 1) j (sub_add_cancel j 1)) (e.exact₂ j) (hG _) (hH _) (hG _) (hH _)

include e in
/-- The cokernel of an injection of section complexes has locally constant cohomology along `S`
near `b₀` when the source and the target do. -/
theorem isLocSys_right (hF : ∀ j, (F.sys j).IsLocSys S b₀)
    (hG : ∀ j, (G.sys j).IsLocSys S b₀) (j : ℤ) : (H.sys j).IsLocSys S b₀ :=
  StalkSystem.Rel.isLocSys_middle (e.exact₂ j) (e.exact₃ j (j + 1) rfl)
    (e.exact₁ j (j + 1) rfl) (hF _) (hG _) (hF _) (hG _)

include e in
/-- The kernel of a surjection of section complexes has no stalk cohomology in degrees greater
than `c + 1` if the source has none there and the target has none in degrees greater than `c`. -/
theorem vanishAt_left {c : ℤ} (hG : G.VanishAt (c + 1) b) (hH : H.VanishAt c b) :
    F.VanishAt (c + 1) b := by
  intro j hj s hs
  have h1 : (s, φ.f j s) ∈ (φ.rel j).R b := ⟨hs, by simp⟩
  obtain ⟨h, hh⟩ := (e.exact₁ (j - 1) j (sub_add_cancel j 1)).ex b _ _ h1 (hG j hj (φ.map_Z hs))
  exact (e.conn _ _ _).null b _ hh (hH _ (by omega) ((e.conn _ _ _).cod' b _ hh))

include e in
/-- The cokernel of an injection of section complexes has no stalk cohomology in degrees greater
than `c` if the source and the target have none there. -/
theorem vanishAt_right {c : ℤ} (hF : F.VanishAt c b) (hG : G.VanishAt c b) :
    H.VanishAt c b := by
  intro j hj h hh
  obtain ⟨s, hs⟩ := (e.conn j (j + 1) rfl).dom b h hh
  obtain ⟨g, hg⟩ := (e.exact₃ j (j + 1) rfl).ex b _ _ hs
    (hF _ (by omega) ((e.conn _ _ _).cod b _ hs))
  exact (ψ.rel j).null b _ hg (hG j hj hg.1)

end ShortExact

/-- The direct sum of two section complexes. -/
abbrev prod (F G : SectionComplex k B) : SectionComplex k B where
  X j := F.X j × G.X j
  d i j := (F.d i j).prodMap (G.d i j)
  d_comp_d i j l s := by simp [F.d_comp_d, G.d_comp_d]
  V b j := (F.V b j).prod (G.V b j)
  d_mem h := ⟨F.d_mem h.1, G.d_mem h.2⟩
  open_V b j _ hs := (F.open_V b j _ hs.1).and (G.open_V b j _ hs.2)

variable {S : Set B} {b₀ : B}

/-- A direct sum has locally constant cohomology along `S` near `b₀` if both terms do. -/
theorem isLocSys_prod (hF : (F.sys j).IsLocSys S b₀) (hG : (G.sys j).IsLocSys S b₀) :
    ((F.prod G).sys j).IsLocSys S b₀ := by
  have hN (b : B) (s : F.X j) (t : G.X j) (h : (s, t) ∈ ((F.prod G).sys j).N b) :
      s ∈ (F.sys j).N b ∧ t ∈ (G.sys j).N b := by
    obtain ⟨u, hu⟩ := ((F.prod G).mem_N (sub_add_cancel j 1)).mp h
    exact ⟨(F.mem_N (sub_add_cancel j 1)).mpr ⟨u.1, hu.1⟩,
      (G.mem_N (sub_add_cancel j 1)).mpr ⟨u.2, hu.2⟩⟩
  have hN' (b : B) (s : F.X j) (t : G.X j) (h1 : s ∈ (F.sys j).N b) (h2 : t ∈ (G.sys j).N b) :
      (s, t) ∈ ((F.prod G).sys j).N b := by
    obtain ⟨u, hu⟩ := (F.mem_N (sub_add_cancel j 1)).mp h1
    obtain ⟨v, hv⟩ := (G.mem_N (sub_add_cancel j 1)).mp h2
    exact ((F.prod G).mem_N (sub_add_cancel j 1)).mpr ⟨(u, v), hu, hv⟩
  constructor
  · intro E hE hEZ
    have i₁ := hF.coInj (E.map (LinearMap.fst k (F.X j) (G.X j))) (Module.Finite.map E _)
      (by rintro _ ⟨m, hm, rfl⟩; exact (hEZ hm).1)
    have i₂ := hG.coInj (E.map (LinearMap.snd k (F.X j) (G.X j))) (Module.Finite.map E _)
      (by rintro _ ⟨m, hm, rfl⟩; exact (hEZ hm).2)
    filter_upwards [i₁, i₂] with b i₁ i₂
    rintro ⟨s, t⟩ hm
    obtain ⟨h1, h2⟩ := hN b s t hm.2
    exact hN' b₀ s t (i₁ ⟨⟨_, hm.1, rfl⟩, h1⟩) (i₂ ⟨⟨_, hm.1, rfl⟩, h2⟩)
  · obtain ⟨E₁, hE₁, hE₁Z, s₁⟩ := hF.coSurj
    obtain ⟨E₂, hE₂, hE₂Z, s₂⟩ := hG.coSurj
    refine ⟨E₁.prod E₂, Module.Finite.iff_fg.mpr
      (((Submodule.fg_iff_finiteDimensional _).mpr hE₁).prod
        ((Submodule.fg_iff_finiteDimensional _).mpr hE₂)),
      fun m hm ↦ ⟨hE₁Z hm.1, hE₂Z hm.2⟩, ?_⟩
    filter_upwards [s₁, s₂] with b s₁ s₂
    rintro ⟨s, t⟩ hm
    obtain ⟨e₁, he₁, n₁, hn₁, h1⟩ := Submodule.mem_sup.mp (s₁ hm.1)
    obtain ⟨e₂, he₂, n₂, hn₂, h2⟩ := Submodule.mem_sup.mp (s₂ hm.2)
    exact Submodule.mem_sup.mpr ⟨(e₁, e₂), ⟨he₁, he₂⟩, (n₁, n₂), hN' b _ _ hn₁ hn₂,
      Prod.ext h1 h2⟩

/-- A direct sum has no stalk cohomology in degrees greater than `c` if both terms have none. -/
theorem vanishAt_prod {c : ℤ} (hF : F.VanishAt c b) (hG : G.VanishAt c b) :
    (F.prod G).VanishAt c b := by
  rintro j hj ⟨s, t⟩ hst
  obtain ⟨u, hu⟩ := (F.mem_N (sub_add_cancel j 1)).mp (hF j hj hst.1)
  obtain ⟨v, hv⟩ := (G.mem_N (sub_add_cancel j 1)).mp (hG j hj hst.2)
  exact ((F.prod G).mem_N (sub_add_cancel j 1)).mpr ⟨(u, v), hu, hv⟩

end SectionComplex

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
