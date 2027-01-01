/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import MathlibExt.AlgebraicGeometry.NearbyCycleProperMaps
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
import MathlibExt.AlgebraicGeometry.BettiKunneth.Stalks
import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper
import MathlibExt.Topology.Sheaves.ExactNearCompact

/-!
# Bounded constructibility of nearby and vanishing cycles

Let `X` be a complex variety, `s` a regular function on `X`, `A` a reduced algebraic
presentation of its zero fibre and `R` a functorial K-injective resolution on the exponential
cover of `X(ℂ)` defined by `s`. This module proves that the actual global nearby and vanishing
cycle functors `MathlibExt.AlgebraicGeometry.NearbyCycleComplexes.nearbyFunctor A R` and
`MathlibExt.AlgebraicGeometry.NearbyCycleComplexes.vanishingFunctor A R` send bounded
constructible complexes of sheaves of `ℚ`-vector spaces on `X(ℂ)` to bounded constructible
complexes on `A.Z(ℂ)`.

## Main results

* `WantedExt.AlgebraicGeometry.NearbyCycles.boundedConstructibleCycles`: both functors preserve
  bounded algebraic constructibility.

## Proof

The proof uses neither resolution of singularities nor Whitney stratifications.

* The nearby cycles of `K` are computed by a bounded below complex `C` of flasque sheaves on the
  exponential cover, quasi-isomorphic to the inverse image of `K` along the projection `q`:
  `Hʲ(Rψ K) ≅ i⁻¹ Hʲ(q_* C)`.
* The global sections of `C` form a complex of vector spaces with supports. Its cohomology at
  the filter `q⁻¹ (𝓝 x)` is the stalk of `Hʲ(q_* C)` at `x`, and finite-rank local constancy of
  these stalks along a set is local constancy of that cohomology.
* An affine chart identifies the complex points of an affine open with a closed subset of `ℂᴺ`,
  and the exponential cover over it with a closed subset of `ℂᴺ × ℂ` (coordinates `(x, z)`,
  with `t = exp (2πiz)`). The chart image and the strata of `K` are cut out by the vanishing
  patterns of finitely many polynomials in `(x, t)`.
* The core theorem, by induction on `N`: if the cohomology is locally constant along the
  vanishing patterns of finitely many polynomials in `(x, t)`, then the cohomology at
  `𝓝 x ×ˢ {Im z → ∞}` is locally constant along the vanishing patterns of finitely many
  polynomials in `x`; moreover, if the cohomology at the points near `x ×ˢ {Im z → ∞}` vanishes
  in all degrees `≥ b`, the cohomology there vanishes in all degrees `≥ b + N`. The induction
  step removes powers of `t`, normalises one variable by a polynomial automorphism and pushes
  along that variable. It tracks the roots continuously along the strata on which the degree
  and the number of distinct roots are constant; minors of Sylvester-type matrices make these
  strata algebraic. The topological input is Mayer–Vietoris over rectangles and the acyclicity
  of cells.
* A smooth stratification of `A.Z` on whose strata these polynomials have constant vanishing
  patterns makes every cohomology sheaf of `Rψ K` a local system on every stratum. For the
  vanishing cycles, the long exact cohomology sequence of the triangle `i⁻¹ K → Rψ K → Rφ K`
  and a five lemma for local constancy give the same.

## References

* Massey, *Notes on Perverse Sheaves and Vanishing Cycles*, the section
  on nearby and vanishing cycles: traditional definitions, the Milnor
  triangle, perverse preservation and proper direct image (pp. 25--35).
  https://arxiv.org/abs/math/9908107v14
* Dimca, *Sheaves in Topology*, §4.2.
* de Cataldo--Migliorini, *The decomposition theorem, perverse sheaves
  and the topology of algebraic maps*, §5.5, Theorem 5.5.3.
  https://arxiv.org/abs/0712.0349
-/

noncomputable section

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

/-- A complex of rational vector spaces with supports in `Y`. -/
private structure SC (Y : Type) [TopologicalSpace Y] where
  S : ℕ → Type
  [acg : ∀ n, AddCommGroup (S n)]
  [mod : ∀ n, Module ℚ (S n)]
  d : ∀ n, S n →ₗ[ℚ] S (n + 1)
  dd : ∀ n s, d (n + 1) (d n s) = 0
  bot : ∀ s : S 0, s = 0
  van : ∀ {n}, S n → Set Y
  van_open : ∀ {n} (s : S n), IsOpen (van s)
  van_zero : ∀ n, van (0 : S n) = univ
  van_add : ∀ {n} (s t : S n), van s ∩ van t ⊆ van (s + t)
  van_smul : ∀ {n} (c : ℚ) (s : S n), van s ⊆ van (c • s)
  van_d : ∀ {n} (s : S n), van s ⊆ van (d n s)
  glue : ∀ {n} (s : S n) (A B : Set Y), IsOpen A → IsOpen B → A ∩ B ⊆ van s →
    ∃ t, A ⊆ van (s - t) ∧ B ⊆ van t
  lim : ∀ {n : ℕ} (O : ℕ → Set Y), (∀ j, IsOpen (O j)) → Monotone O → ∀ s : ℕ → S n,
    (∀ j, O j ⊆ van (s (j + 1) - s j)) → ∃ t : S n, ∀ j, O j ⊆ van (t - s j)

attribute [instance] SC.acg SC.mod

/-- Filters with a basis of open sets. -/
private def OpenB {Y : Type} [TopologicalSpace Y] (F : Filter Y) : Prop :=
  ∀ A ∈ F, interior A ∈ F

namespace SC

variable {Y : Type} [TopologicalSpace Y] (I : SC Y)

/-- Sections vanishing near a filter. -/
private def V (n : ℕ) (F : Filter Y) : Submodule ℚ (I.S n) where
  carrier := {s | I.van s ∈ F}
  zero_mem' := by simp [I.van_zero]
  add_mem' {a b} ha hb := mem_of_superset (inter_mem ha hb) (I.van_add a b)
  smul_mem' c x hx := mem_of_superset hx (I.van_smul c x)

/-- Cocycles near a filter, in cohomological degree `n`. -/
private def Z (n : ℕ) (F : Filter Y) : Submodule ℚ (I.S (n + 1)) :=
  (I.V (n + 1 + 1) F).comap (I.d (n + 1))

/-- Coboundaries near a filter, in cohomological degree `n`. -/
private def B (n : ℕ) (F : Filter Y) : Submodule ℚ (I.S (n + 1)) :=
  I.V (n + 1) F ⊔ LinearMap.range (I.d n)

variable {I}

private lemma mem_V {n : ℕ} {F : Filter Y} {s : I.S n} : s ∈ I.V n F ↔ I.van s ∈ F := Iff.rfl

private lemma mem_Z {n : ℕ} {F : Filter Y} {s : I.S (n + 1)} :
    s ∈ I.Z n F ↔ I.d (n + 1) s ∈ I.V (n + 1 + 1) F := Iff.rfl

private lemma mem_B {n : ℕ} {F : Filter Y} {s : I.S (n + 1)} :
    s ∈ I.B n F ↔ ∃ v ∈ I.V (n + 1) F, ∃ t, v + I.d n t = s := by
  simp only [B, Submodule.mem_sup, LinearMap.mem_range, exists_exists_eq_and]

private lemma d_mem_V {n : ℕ} {F : Filter Y} {s : I.S n} (h : s ∈ I.V n F) :
    I.d n s ∈ I.V (n + 1) F := mem_of_superset h (I.van_d s)

private lemma V_le_B (n : ℕ) (F : Filter Y) : I.V (n + 1) F ≤ I.B n F := le_sup_left

private lemma d_mem_B (n : ℕ) (F : Filter Y) (t : I.S n) : I.d n t ∈ I.B n F :=
  Submodule.mem_sup_right ⟨t, rfl⟩

private lemma B_le_Z (n : ℕ) (F : Filter Y) : I.B n F ≤ I.Z n F := by
  intro s hs
  obtain ⟨v, hv, t, rfl⟩ := mem_B.1 hs
  rw [mem_Z, map_add, I.dd, add_zero]
  exact d_mem_V hv

private lemma V_mono (n : ℕ) {F G : Filter Y} (h : G ≤ F) : I.V n F ≤ I.V n G := fun _ hs ↦ h hs

private lemma Z_mono (n : ℕ) {F G : Filter Y} (h : G ≤ F) : I.Z n F ≤ I.Z n G :=
  fun _ hs ↦ V_mono _ h hs

private lemma B_mono (n : ℕ) {F G : Filter Y} (h : G ≤ F) : I.B n F ≤ I.B n G :=
  sup_le_sup_right (V_mono _ h) _

private lemma V_sup (n : ℕ) (F G : Filter Y) : I.V n (F ⊔ G) = I.V n F ⊓ I.V n G := by
  ext s; exact Filter.mem_sup

private lemma Z_sup (n : ℕ) (F G : Filter Y) : I.Z n (F ⊔ G) = I.Z n F ⊓ I.Z n G := by
  simp only [Z, V_sup, Submodule.comap_inf]

private lemma V_inf (n : ℕ) {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) :
    I.V n (F ⊓ G) = I.V n F ⊔ I.V n G := by
  apply le_antisymm
  · intro s hs
    obtain ⟨A, hA, C, hC, h⟩ := Filter.mem_inf_iff_superset.1 (mem_V.1 hs)
    obtain ⟨t, h₁, h₂⟩ := I.glue s (interior A) (interior C) isOpen_interior isOpen_interior
      ((inter_subset_inter interior_subset interior_subset).trans h)
    rw [← sub_add_cancel s t]
    exact Submodule.add_mem_sup (mem_of_superset (hF A hA) h₁) (mem_of_superset (hG C hC) h₂)
  · exact sup_le (V_mono _ inf_le_left) (V_mono _ inf_le_right)

/-- Gluing cocycles which are cohomologous on the overlap. -/
private lemma glue_Z (n : ℕ) {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) {a b : I.S (n + 1)}
    (ha : a ∈ I.Z n F) (hb : b ∈ I.Z n G) (h : a - b ∈ I.B n (F ⊓ G)) :
    ∃ c ∈ I.Z n (F ⊔ G), c - a ∈ I.B n F ∧ c - b ∈ I.B n G := by
  obtain ⟨v, hv, t, ht⟩ := mem_B.1 h
  rw [V_inf _ hF hG] at hv
  obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := Submodule.mem_sup.1 hv
  have e₁ : a - v₁ - a ∈ I.B n F := by
    rw [sub_sub_cancel_left]; exact neg_mem (V_le_B _ _ h₁)
  have e₂ : a - v₁ - b ∈ I.B n G := by
    have : a - v₁ - b = v₂ + I.d n t := by rw [sub_right_comm, ← ht]; abel
    rw [this]
    exact add_mem (V_le_B _ _ h₂) (d_mem_B _ _ _)
  refine ⟨a - v₁, ?_, e₁, e₂⟩
  rw [Z_sup]
  refine ⟨sub_mem ha (B_le_Z _ _ (V_le_B _ _ h₁)), ?_⟩
  have := add_mem (B_le_Z _ _ e₂) hb
  rwa [sub_add_cancel] at this

/-- Two primitives glue when their difference is, up to coboundaries, a difference of cocycles. -/
private lemma glue_B (n : ℕ) {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) {v₁ v₂ : I.S (n + 1 +
    1)}
    {t₁ t₂ : I.S (n + 1)} (h₁ : v₁ ∈ I.V _ F) (h₂ : v₂ ∈ I.V _ G)
    (e : v₁ + I.d _ t₁ = v₂ + I.d _ t₂)
    (h : t₁ - t₂ ∈ I.Z n F ⊔ I.Z n G ⊔ I.B n (F ⊓ G)) :
    v₁ + I.d _ t₁ ∈ I.B (n + 1) (F ⊔ G) := by
  obtain ⟨x, hx, w', hw', e'⟩ := Submodule.mem_sup.1 h
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨w, hw, u, rfl⟩ := mem_B.1 hw'
  rw [V_inf _ hF hG] at hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
  have e₁ : v₁ + I.d _ t₁ - I.d _ (t₁ - z₁ - w₁) = v₁ + I.d _ z₁ + I.d _ w₁ := by
    simp only [map_sub]; abel
  have e₂ : v₁ + I.d _ t₁ - I.d _ (t₁ - z₁ - w₁) = v₂ - I.d _ z₂ - I.d _ w₂ := by
    have : t₁ - z₁ - w₁ = t₂ + z₂ + w₂ + I.d _ u := by
      calc t₁ - z₁ - w₁ = (t₁ - t₂) - z₁ - w₁ + t₂ := by abel
        _ = _ := by rw [← e']; abel
    rw [this, e]
    simp only [map_add, I.dd]; abel
  rw [← sub_add_cancel (v₁ + I.d _ t₁) (I.d _ (t₁ - z₁ - w₁))]
  refine add_mem (V_le_B _ _ ?_) (d_mem_B _ _ _)
  rw [V_sup]
  constructor
  · rw [e₁]; exact add_mem (add_mem h₁ hz₁) (d_mem_V hw₁)
  · rw [e₂]; exact sub_mem (sub_mem h₂ hz₂) (d_mem_V hw₂)

/-- In degree zero there are no nontrivial coboundaries. -/
private lemma B_zero (F : Filter Y) : I.B 0 F = I.V 1 F := by
  refine le_antisymm (sup_le le_rfl ?_) le_sup_left
  rintro _ ⟨t, rfl⟩
  rw [I.bot t, map_zero]
  exact zero_mem _

private lemma glue_B' (n : ℕ) {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) {c : I.S (n + 1)}
    (h₁ : c ∈ I.B n F) (h₂ : c ∈ I.B n G)
    (h : ∀ m, n = m + 1 → I.Z m (F ⊓ G) ≤ I.Z m F ⊔ I.Z m G ⊔ I.B m (F ⊓ G)) :
    c ∈ I.B n (F ⊔ G) := by
  cases n with
  | zero => rw [B_zero] at *; rw [V_sup]; exact ⟨h₁, h₂⟩
  | succ n =>
    obtain ⟨v₁, hv₁, t₁, rfl⟩ := mem_B.1 h₁
    obtain ⟨v₂, hv₂, t₂, e⟩ := mem_B.1 h₂
    refine glue_B n hF hG hv₁ hv₂ e.symm (h n rfl ?_)
    rw [mem_Z, map_sub]
    have : I.d (n + 1) t₁ - I.d (n + 1) t₂ = v₂ - v₁ := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact (add_comm _ _).trans e.symm
    rw [this]
    exact sub_mem (V_mono _ inf_le_right hv₂) (V_mono _ inf_le_left hv₁)

variable (I) in
/-- Restriction from `F` to the finer filter `G` is an isomorphism in degree `n`. -/
private def Iso (n : ℕ) (F G : Filter Y) : Prop :=
  G ≤ F ∧ I.Z n F ⊓ I.B n G ≤ I.B n F ∧ I.Z n G ≤ I.Z n F ⊔ I.B n G

private lemma Iso.refl (n : ℕ) (F : Filter Y) : I.Iso n F F := ⟨le_rfl, inf_le_right, le_sup_left⟩

private lemma Iso.trans {n : ℕ} {F G H : Filter Y} (h : I.Iso n F G) (h' : I.Iso n G H) :
    I.Iso n F H := by
  refine ⟨h'.1.trans h.1, fun s hs ↦ h.2.1 ⟨hs.1, h'.2.1 ⟨Z_mono _ h.1 hs.1, hs.2⟩⟩, ?_⟩
  refine h'.2.2.trans (sup_le (h.2.2.trans (sup_le_sup_left (B_mono _ h'.1) _)) le_sup_right)

/-- Two out of three. -/
private lemma Iso.of_trans {n : ℕ} {F G H : Filter Y} (h : I.Iso n F H) (h' : I.Iso n G H)
    (hGF : G ≤ F) : I.Iso n F G := by
  refine ⟨hGF, fun s hs ↦ h.2.1 ⟨hs.1, B_mono _ h'.1 hs.2⟩, fun s hs ↦ ?_⟩
  obtain ⟨z, hz, b, hb, e⟩ := Submodule.mem_sup.1 (h.2.2 (Z_mono _ h'.1 hs))
  have : s - z ∈ I.B n G := h'.2.1 ⟨sub_mem hs (Z_mono _ hGF hz), by rwa [← e, add_sub_cancel_left]⟩
  rw [← add_sub_cancel z s]
  exact Submodule.add_mem_sup hz this

/-- Excision. -/
private lemma Iso.excision {F G : Filter Y} (hF : OpenB F) (hG : OpenB G)
    (h : ∀ n, I.Iso n G (F ⊓ G)) (n : ℕ) : I.Iso n (F ⊔ G) F := by
  refine ⟨le_sup_left, fun s hs ↦ ?_, fun a ha ↦ ?_⟩
  · have hZ : s ∈ I.Z n G := Z_mono _ le_sup_right hs.1
    refine glue_B' n hF hG hs.2 ((h n).2.1 ⟨hZ, B_mono _ inf_le_left hs.2⟩) fun m _ ↦ ?_
    exact (h m).2.2.trans (sup_le_sup_right le_sup_right _)
  · obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 ((h n).2.2 (Z_mono _ inf_le_left ha))
    obtain ⟨z, hz, h₁, -⟩ := glue_Z n hF hG ha hb (by rwa [← e, add_sub_cancel_left])
    rw [← sub_sub_cancel z a]
    exact sub_mem (Submodule.mem_sup_left hz) (Submodule.mem_sup_right h₁)

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

section Abstract

variable {X E P : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup P] [Module ℚ P]

/-- A family of subquotients `Z x / B x` of `E` is locally constant of finite rank along `l`. -/
private def LCF (l : Filter X) (Z B : X → Submodule ℚ E) : Prop :=
  ∃ M : Submodule ℚ E, FiniteDimensional ℚ M ∧ ∀ᶠ x in l, M ⊓ B x = ⊥ ∧ M ⊔ B x = Z x

/-- Membership at the base point persists along `l`. -/
private def Op (l : Filter X) (x₀ : X) (Z : X → Submodule ℚ E) : Prop :=
  ∀ s ∈ Z x₀, ∀ᶠ x in l, s ∈ Z x

private lemma Op.fd {l : Filter X} {x₀ : X} {Z : X → Submodule ℚ E} (h : Op l x₀ Z)
    (M : Submodule ℚ E) [FiniteDimensional ℚ M] (hM : M ≤ Z x₀) : ∀ᶠ x in l, M ≤ Z x := by
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional M).2 ‹_›
  have : ∀ᶠ x in l, ∀ s ∈ S, s ∈ Z x := by
    rw [Filter.eventually_all_finset]
    exact fun s hs ↦ h s (hM (hS ▸ Submodule.subset_span hs))
  filter_upwards [this] with x hx
  rw [← hS, Submodule.span_le]
  exact hx

private lemma Op.map {l : Filter X} {x₀ : X} {Z : X → Submodule ℚ E} (h : Op l x₀ Z)
    [FiniteDimensional ℚ P] (f : P →ₗ[ℚ] E) (hf : ∀ p, f p ∈ Z x₀) :
    ∀ᶠ x in l, ∀ p, f p ∈ Z x := by
  filter_upwards [h.fd (LinearMap.range f) (by rintro _ ⟨p, rfl⟩; exact hf p)] with x hx p
  exact hx ⟨p, rfl⟩

private lemma linear_choice (R : Submodule ℚ (P × E)) (h : ∀ p, ∃ e, (p, e) ∈ R) :
    ∃ f : P →ₗ[ℚ] E, ∀ p, (p, f p) ∈ R := by
  obtain ⟨g, hg⟩ := ((LinearMap.fst ℚ P E).comp R.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun p ↦ by
      obtain ⟨e, he⟩ := h p
      exact ⟨⟨(p, e), he⟩, rfl⟩)
  refine ⟨(LinearMap.snd ℚ P E).comp (R.subtype.comp g), fun p ↦ ?_⟩
  have e : ((g p : P × E)).1 = p := LinearMap.congr_fun hg p
  have : (p, ((g p : P × E)).2) = (g p : P × E) := Prod.ext e.symm rfl
  change (p, ((g p : P × E)).2) ∈ R
  rw [this]
  exact (g p).2

/-- Linear choice of representatives modulo `B` in `Z`. -/
private lemma exists_rep (f : P →ₗ[ℚ] E) (Z B : Submodule ℚ E) (h : ∀ p, f p ∈ Z ⊔ B) :
    ∃ g : P →ₗ[ℚ] E, ∀ p, g p ∈ Z ∧ f p - g p ∈ B := by
  let R : Submodule ℚ (P × E) := (Z.comap (LinearMap.snd ℚ P E)) ⊓
    (B.comap (f.comp (LinearMap.fst ℚ P E) - LinearMap.snd ℚ P E))
  exact linear_choice R fun p ↦ by
    obtain ⟨z, hz, b, hb, e⟩ := Submodule.mem_sup.1 (h p)
    exact ⟨z, hz, by change f p - z ∈ B; rwa [← e, add_sub_cancel_left]⟩

variable {l : Filter X} {x₀ : X}

private lemma LCF.rigid (hl : pure x₀ ≤ l) {Z B : X → Submodule ℚ E} (hB : Op l x₀ B)
    (h : LCF l Z B) [FiniteDimensional ℚ P] (f : P →ₗ[ℚ] E) (hf : ∀ p, f p ∈ Z x₀) :
    ∀ᶠ x in l, ∀ p, f p ∈ B x → f p ∈ B x₀ := by
  obtain ⟨M, hM, h⟩ := h
  have h₀ := (hl h).2
  obtain ⟨g, hg⟩ := exists_rep f M (B x₀) fun p ↦ h₀ ▸ hf p
  filter_upwards [hB.map (f - g) fun p ↦ (hg p).2, h] with x h₁ h₂ p hp
  have : g p ∈ M ⊓ B x := ⟨(hg p).1, by
    have := sub_mem hp (h₁ p)
    simpa using this⟩
  rw [h₂.1, Submodule.mem_bot] at this
  simpa [this] using (hg p).2

private lemma LCF.iso {Z B Z' B' : X → Submodule ℚ E} (h : LCF l Z B)
    (h' : ∀ᶠ x in l, Z x ≤ Z' x ∧ B x ≤ B' x ∧ B' x ≤ Z' x ∧ Z x ⊓ B' x ≤ B x ∧ Z' x ≤ Z x ⊔ B' x) :
    LCF l Z' B' := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, h'] with x ⟨h₁, h₂⟩ ⟨k₁, k₂, k₃, k₄, k₅⟩
  have hMZ : M ≤ Z x := h₂ ▸ le_sup_left
  constructor
  · rw [eq_bot_iff, ← h₁]
    exact le_inf inf_le_left ((inf_le_inf_right _ hMZ).trans k₄)
  · refine le_antisymm (sup_le (hMZ.trans k₁) k₃) (k₅.trans ?_)
    rw [← h₂, sup_assoc]
    exact sup_le_sup_left (sup_le k₂ le_rfl) _

private lemma LCF.iso' (hl : pure x₀ ≤ l) {Z B Z' B' : X → Submodule ℚ E} (h : LCF l Z' B')
    (oZ : Op l x₀ Z) (oB : Op l x₀ B')
    (h' : ∀ᶠ x in l, Z x ≤ Z' x ∧ B x ≤ B' x ∧ B x ≤ Z x ∧ Z x ⊓ B' x ≤ B x ∧ Z' x ≤ Z x ⊔ B' x) :
    LCF l Z B := by
  obtain ⟨M, hM, h⟩ := h
  have k := hl h'
  have hMZ : M ≤ Z' x₀ := (hl h).2 ▸ le_sup_left
  obtain ⟨g, hg⟩ := exists_rep M.subtype (Z x₀) (B' x₀) fun p ↦ k.2.2.2.2 (hMZ p.2)
  refine ⟨LinearMap.range g, inferInstance, ?_⟩
  filter_upwards [h, h', oZ.map g fun p ↦ (hg p).1, oB.map (M.subtype - g) fun p ↦ (hg p).2]
    with x ⟨h₁, h₂⟩ ⟨k₁, k₂, k₃, k₄, k₅⟩ o₁ o₂
  constructor
  · rw [eq_bot_iff]
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    have : (m : E) ∈ M ⊓ B' x := ⟨m.2, by
      have := add_mem (o₂ m) (k₂ hm)
      rwa [LinearMap.sub_apply, sub_add_cancel] at this⟩
    rw [h₁, Submodule.mem_bot] at this
    have : m = 0 := Subtype.ext this
    simp [this]
  · refine le_antisymm (sup_le ?_ k₃) fun z hz ↦ ?_
    · rintro _ ⟨m, rfl⟩; exact o₁ m
    · obtain ⟨m, hm, b, hb, e⟩ := Submodule.mem_sup.1 (h₂ ▸ k₁ hz)
      have : z - g ⟨m, hm⟩ ∈ B x := k₄ ⟨sub_mem hz (o₁ _), by
        have := add_mem (o₂ ⟨m, hm⟩) hb
        rwa [LinearMap.sub_apply, Submodule.subtype_apply, sub_add_eq_add_sub, e] at this⟩
      rw [← add_sub_cancel (g ⟨m, hm⟩) z]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ this

private lemma LCF.ext {Z Y B : X → Submodule ℚ E} (h : LCF l Y B) (h' : LCF l Z Y)
    (hle : ∀ᶠ x in l, B x ≤ Y x) : LCF l Z B := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨N, hN, h'⟩ := h'
  refine ⟨M ⊔ N, inferInstance, ?_⟩
  filter_upwards [h, h', hle] with x ⟨h₁, h₂⟩ ⟨k₁, k₂⟩ hx
  constructor
  · rw [eq_bot_iff]
    rintro s ⟨hs, hb⟩
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 hs
    have hmY : m ∈ Y x := h₂ ▸ Submodule.mem_sup_left hm
    have : n ∈ N ⊓ Y x := ⟨hn, by have := sub_mem (hx hb) hmY; simpa using this⟩
    rw [k₁, Submodule.mem_bot] at this
    subst this
    rw [← h₁]
    exact ⟨by simpa using hm, hb⟩
  · rw [← k₂, ← h₂]
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
        (le_sup_right.trans le_sup_right)
    · exact sup_le (le_sup_right.trans le_sup_left) (sup_le_sup_right le_sup_left _)

private lemma LCF.mono {Z B : X → Submodule ℚ E} {l' : Filter X} (h : LCF l Z B) (h' : l' ≤ l) :
    LCF l' Z B := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, h' h⟩

private lemma LCF.comap {X' : Type} {Z B : X → Submodule ℚ E} {l' : Filter X'} (h : LCF l Z B)
    {f : X' → X} (hf : Tendsto f l' l) : LCF l' (fun x ↦ Z (f x)) (fun x ↦ B (f x)) := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, hf.eventually h⟩

end Abstract

namespace SC

variable {X Y : Type} [TopologicalSpace Y] (I : SC Y) {l : Filter X} {x₀ : X}

/-- Local constancy of finite rank, in degree `n`, of the cohomology along a family of filters. -/
private def LC (n : ℕ) (l : Filter X) (F : X → Filter Y) : Prop :=
  LCF l (fun x ↦ I.Z n (F x)) (fun x ↦ I.B n (F x))

/-- A family of filters is open at `x₀` along `l`. -/
private def _root_.NearbyCyclesConstructibility.OpF (l : Filter X) (x₀ : X) (F : X → Filter Y) :
    Prop :=
  ∀ A ∈ F x₀, ∀ᶠ x in l, A ∈ F x

variable {I}

private lemma opV {F : X → Filter Y} (h : OpF l x₀ F) (n : ℕ) : Op l x₀ (fun x ↦ I.V n (F x)) :=
  fun _ hs ↦ h _ hs

private lemma opZ {F : X → Filter Y} (h : OpF l x₀ F) (n : ℕ) : Op l x₀ (fun x ↦ I.Z n (F x)) :=
  fun _ hs ↦ h _ hs

private lemma opB {F : X → Filter Y} (h : OpF l x₀ F) (n : ℕ) : Op l x₀ (fun x ↦ I.B n (F x)) := by
  intro s hs
  obtain ⟨v, hv, t, rfl⟩ := mem_B.1 hs
  filter_upwards [h _ hv] with x hx
  exact mem_B.2 ⟨v, hx, t, rfl⟩

private lemma LC.iso {n : ℕ} {F G : X → Filter Y} (h : I.LC n l F) (h' : ∀ᶠ x in l, I.Iso n (F x)
    (G x)) :
    I.LC n l G :=
  LCF.iso h (h'.mono fun _ hx ↦ ⟨Z_mono _ hx.1, B_mono _ hx.1, B_le_Z _ _, hx.2.1, hx.2.2⟩)

private lemma LC.iso' (hl : pure x₀ ≤ l) {n : ℕ} {F G : X → Filter Y} (h : I.LC n l G)
    (hF : OpF l x₀ F) (hG : OpF l x₀ G) (h' : ∀ᶠ x in l, I.Iso n (F x) (G x)) :
    I.LC n l F :=
  LCF.iso' hl h (opZ hF n) (opB hG n)
    (h'.mono fun _ hx ↦ ⟨Z_mono _ hx.1, B_mono _ hx.1, B_le_Z _ _, hx.2.1, hx.2.2⟩)

private lemma LC.out {n : ℕ} {F : X → Filter Y} (h : I.LC n l F) : ∃ M : Submodule ℚ (I.S (n + 1)),
    FiniteDimensional ℚ M ∧ ∀ᶠ x in l, M ⊓ I.B n (F x) = ⊥ ∧ M ⊔ I.B n (F x) = I.Z n (F x) := h

omit [TopologicalSpace Y] in
private lemma _root_.NearbyCyclesConstructibility.OpF.sup {F G : X → Filter Y} (hF : OpF l x₀ F)
    (hG : OpF l x₀ G) :
    OpF l x₀ (fun x ↦ F x ⊔ G x) := fun A hA ↦ by
  filter_upwards [hF A hA.1, hG A hA.2] with x h₁ h₂ using ⟨h₁, h₂⟩

omit [TopologicalSpace Y] in
private lemma _root_.NearbyCyclesConstructibility.OpF.inf {F G : X → Filter Y} (hF : OpF l x₀ F)
    (hG : OpF l x₀ G) :
    OpF l x₀ (fun x ↦ F x ⊓ G x) := fun A hA ↦ by
  obtain ⟨S, hS, T, hT, rfl⟩ := Filter.mem_inf_iff.1 hA
  filter_upwards [hF S hS, hG T hT] with x h₁ h₂ using Filter.inter_mem_inf h₁ h₂

section MV

variable {A C : X → Filter Y}

private lemma mv_ker (hl : pure x₀ ≤ l) (hA : ∀ x, OpenB (A x)) (hC : ∀ x, OpenB (C x))
    (oA : OpF l x₀ A) (oC : OpF l x₀ C) (n : ℕ) (h₁ : I.LC n l A) (h₂ : I.LC n l C)
    (h₃ : I.LC n l fun x ↦ A x ⊓ C x) :
    LCF l (fun x ↦ I.Z n (A x ⊔ C x)) (fun x ↦ I.B n (A x) ⊓ I.B n (C x)) := by
  obtain ⟨M, hM, h₁⟩ := h₁.out
  obtain ⟨N, hN, h₂⟩ := h₂.out
  have hMZ : M ≤ I.Z n (A x₀) := (hl h₁).2 ▸ le_sup_left
  have hNZ : N ≤ I.Z n (C x₀) := (hl h₂).2 ▸ le_sup_left
  let D : (M × N) →ₗ[ℚ] I.S (n + 1) :=
    M.subtype.comp (LinearMap.fst ℚ M N) - N.subtype.comp (LinearMap.snd ℚ M N)
  let K : Submodule ℚ (M × N) := (I.B n (A x₀ ⊓ C x₀)).comap D
  let R : Submodule ℚ (K × I.S (n + 1)) :=
    ((I.Z n (A x₀ ⊔ C x₀)).comap (LinearMap.snd ℚ _ _)) ⊓
    ((I.B n (A x₀)).comap (LinearMap.snd ℚ _ _ -
      (M.subtype.comp (LinearMap.fst ℚ M N)).comp (K.subtype.comp (LinearMap.fst ℚ _ _)))) ⊓
    ((I.B n (C x₀)).comap (LinearMap.snd ℚ _ _ -
      (N.subtype.comp (LinearMap.snd ℚ M N)).comp (K.subtype.comp (LinearMap.fst ℚ _ _))))
  obtain ⟨c, hc⟩ := linear_choice R fun p ↦ by
    obtain ⟨c, h, h', h''⟩ := glue_Z n (hA x₀) (hC x₀) (hMZ p.1.1.2) (hNZ p.1.2.2) p.2
    exact ⟨c, ⟨h, h'⟩, h''⟩
  refine ⟨LinearMap.range c, inferInstance, ?_⟩
  have e₀ := (opZ (oA.sup oC) n).map c fun p ↦ (hc p).1.1
  have e₁ := (opB oA n).map (c - (M.subtype.comp (LinearMap.fst ℚ M N)).comp K.subtype)
    fun p ↦ (hc p).1.2
  have e₂ := (opB oC n).map (c - (N.subtype.comp (LinearMap.snd ℚ M N)).comp K.subtype)
    fun p ↦ (hc p).2
  have e₃ := LCF.rigid hl (opB (oA.inf oC) n) h₃ D fun p ↦
    sub_mem (Z_mono _ inf_le_left (hMZ p.1.2)) (Z_mono _ inf_le_right (hNZ p.2.2))
  filter_upwards [h₁, h₂, e₀, e₁, e₂, e₃] with x ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ e₀ e₁ e₂ e₃
  replace e₁ : ∀ p : K, c p - p.1.1 ∈ I.B n (A x) := e₁
  replace e₂ : ∀ p : K, c p - p.1.2 ∈ I.B n (C x) := e₂
  constructor
  · rw [eq_bot_iff]
    rintro _ ⟨⟨k, rfl⟩, ha, hb⟩
    have ka : (k.1.1 : I.S (n + 1)) ∈ M ⊓ I.B n (A x) :=
      ⟨k.1.1.2, by simpa using sub_mem ha (e₁ k)⟩
    have kb : (k.1.2 : I.S (n + 1)) ∈ N ⊓ I.B n (C x) :=
      ⟨k.1.2.2, by simpa using sub_mem hb (e₂ k)⟩
    rw [h₁, Submodule.mem_bot] at ka
    rw [h₂, Submodule.mem_bot] at kb
    have : k = 0 := Subtype.ext (Prod.ext (Subtype.ext ka) (Subtype.ext kb))
    simp [this]
  · apply le_antisymm
    · refine sup_le (by rintro _ ⟨k, rfl⟩; exact e₀ k) ?_
      rw [Z_sup]
      exact inf_le_inf (B_le_Z _ _) (B_le_Z _ _)
    · intro z hz
      rw [Z_sup] at hz
      obtain ⟨m, hm, b, hb, e⟩ := Submodule.mem_sup.1 (h₁' ▸ hz.1)
      obtain ⟨m', hm', b', hb', e'⟩ := Submodule.mem_sup.1 (h₂' ▸ hz.2)
      have hK : ((⟨m, hm⟩, ⟨m', hm'⟩) : M × N) ∈ K := by
        apply e₃
        change m - m' ∈ _
        have : m - m' = b' - b := by
          rw [sub_eq_sub_iff_add_eq_add]
          exact e.trans (e'.symm.trans (add_comm m' b'))
        rw [this]
        exact sub_mem (B_mono _ inf_le_right hb') (B_mono _ inf_le_left hb)
      rw [← add_sub_cancel (c ⟨_, hK⟩) z]
      refine Submodule.add_mem_sup ⟨_, rfl⟩ ⟨?_, ?_⟩
      · have := sub_mem hb (e₁ ⟨_, hK⟩)
        rwa [sub_sub_eq_add_sub, add_comm b, e] at this
      · have := sub_mem hb' (e₂ ⟨_, hK⟩)
        rwa [sub_sub_eq_add_sub, add_comm b', e'] at this

private lemma mv_coker (hl : pure x₀ ≤ l) (hA : ∀ x, OpenB (A x)) (hC : ∀ x, OpenB (C x))
    (oA : OpF l x₀ A) (oC : OpF l x₀ C) (n : ℕ) (h₁ : I.LC n l A) (h₂ : I.LC n l C)
    (h₃ : I.LC n l fun x ↦ A x ⊓ C x) :
    LCF l (fun x ↦ I.B (n + 1) (A x) ⊓ I.B (n + 1) (C x)) (fun x ↦ I.B (n + 1) (A x ⊔ C x)) := by
  have hr := fun (P : Submodule ℚ (I.S (n + 1))) (_ : FiniteDimensional ℚ P)
    (hP : P ≤ I.Z n (A x₀ ⊓ C x₀)) ↦
    LCF.rigid hl (opB (oA.inf oC) n) h₃ P.subtype fun p ↦ hP p.2
  obtain ⟨M, hM, h₁⟩ := h₁.out
  obtain ⟨N, hN, h₂⟩ := h₂.out
  obtain ⟨Q, hQ, h₃⟩ := h₃.out
  have hMZ : M ≤ I.Z n (A x₀) := (hl h₁).2 ▸ le_sup_left
  have hNZ : N ≤ I.Z n (C x₀) := (hl h₂).2 ▸ le_sup_left
  have hQZ : Q ≤ I.Z n (A x₀ ⊓ C x₀) := (hl h₃).2 ▸ le_sup_left
  let T : X → Submodule ℚ (I.S (n + 1)) :=
    fun x ↦ I.Z n (A x) ⊔ I.Z n (C x) ⊔ I.B n (A x ⊓ C x)
  have oT : Op l x₀ T := by
    intro s hs
    obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.1 hs
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    filter_upwards [opZ oA n a ha, opZ oC n c hc, opB (oA.inf oC) n b hb] with x h₁ h₂ h₃
    exact Submodule.add_mem_sup (Submodule.add_mem_sup h₁ h₂) h₃
  obtain ⟨U, hU, hU'⟩ : ∃ U ≤ Q, U ⊓ T x₀ = ⊥ ∧ Q ≤ U ⊔ T x₀ := by
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl ((T x₀).comap Q.subtype)
    refine ⟨U.map Q.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro _ ⟨⟨u, hu, rfl⟩, hT⟩
      have : u ∈ (T x₀).comap Q.subtype ⊓ U := ⟨hT, hu⟩
      rw [hU.inf_eq_bot, Submodule.mem_bot] at this
      simp [this]
    · intro q hq
      have : (⟨q, hq⟩ : Q) ∈ (T x₀).comap Q.subtype ⊔ U := hU.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨t, ht, u, hu, e⟩ := Submodule.mem_sup.1 this
      have e' : (t : I.S (n + 1)) + u = q := congrArg Subtype.val e
      rw [← e']
      exact add_mem (Submodule.mem_sup_right ht) (Submodule.mem_sup_left ⟨u, hu, rfl⟩)
  have : FiniteDimensional ℚ U := Submodule.finiteDimensional_of_le hU
  obtain ⟨δ, hδ⟩ := exists_rep ((I.d (n + 1)).comp U.subtype) (I.V (n + 1 + 1) (A x₀))
    (I.V (n + 1 + 1) (C x₀)) fun u ↦ by
      rw [← V_inf _ (hA x₀) (hC x₀)]
      exact hQZ (hU u.2)
  refine ⟨LinearMap.range δ, inferInstance, ?_⟩
  have e₁ := (opV oA (n + 1 + 1)).map δ fun p ↦ (hδ p).1
  have e₂ := (opV oC (n + 1 + 1)).map ((I.d (n + 1)).comp U.subtype - δ) fun p ↦ (hδ p).2
  have e₃ := hr (Q ⊔ M ⊔ N) inferInstance
    (sup_le (sup_le hQZ (hMZ.trans (Z_mono _ inf_le_left))) (hNZ.trans (Z_mono _ inf_le_right)))
  have e₄ := oT.fd (Q ⊓ T x₀) inf_le_right
  filter_upwards [h₁, h₂, h₃, e₁, e₂, e₃, e₄] with x ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ⟨h₃, h₃'⟩ e₁ e₂ e₃ e₄
  replace e₂ : ∀ p : U, I.d (n + 1) p - δ p ∈ I.V (n + 1 + 1) (C x) := e₂
  constructor
  · rw [eq_bot_iff]
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨v, hv, t, e⟩ := mem_B.1 hu
    rw [V_sup] at hv
    have k₁ : t ∈ I.Z n (A x) := by
      rw [mem_Z, ← add_sub_cancel_left v (I.d (n + 1) t), e]
      exact sub_mem (e₁ u) hv.1
    have k₂ : (u : I.S (n + 1)) - t ∈ I.Z n (C x) := by
      rw [mem_Z, map_sub]
      have : I.d (n + 1) u - I.d (n + 1) t = (I.d (n + 1) u - δ u) + v := by rw [← e]; abel
      rw [this]
      exact add_mem (e₂ u) hv.2
    obtain ⟨m, hm, b, hb, e'⟩ := Submodule.mem_sup.1 (h₁' ▸ k₁)
    obtain ⟨m', hm', b', hb', e''⟩ := Submodule.mem_sup.1 (h₂' ▸ k₂)
    have k₃ : (u : I.S (n + 1)) - m - m' ∈ I.B n (A x₀ ⊓ C x₀) := by
      refine e₃ ⟨_, sub_mem (sub_mem ?_ ?_) ?_⟩ ?_
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hU u.2))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hm)
      · exact Submodule.mem_sup_right hm'
      · have : (u : I.S (n + 1)) - m - m' = b + b' := by
          calc (u : I.S (n + 1)) - m - m' = t + (u - t) - m - m' := by abel
            _ = (m + b) + (m' + b') - m - m' := by rw [e', e'']
            _ = b + b' := by abel
        change (u : I.S (n + 1)) - m - m' ∈ _
        rw [this]
        exact add_mem (B_mono _ inf_le_left hb) (B_mono _ inf_le_right hb')
    have k₄ : (u : I.S (n + 1)) ∈ U ⊓ T x₀ := by
      refine ⟨u.2, ?_⟩
      have : (u : I.S (n + 1)) = m + m' + (u - m - m') := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup (hMZ hm) (hNZ hm')) k₃
    rw [hU'.1, Submodule.mem_bot] at k₄
    have : u = 0 := Subtype.ext k₄
    simp [this]
  · apply le_antisymm
    · refine sup_le ?_ (le_inf (B_mono _ le_sup_left) (B_mono _ le_sup_right))
      rintro _ ⟨u, rfl⟩
      refine ⟨V_le_B _ _ (e₁ u), ?_⟩
      rw [← sub_sub_cancel (I.d (n + 1) u) (δ u)]
      exact sub_mem (d_mem_B _ _ _) (V_le_B _ _ (e₂ u))
    · rintro y ⟨hy, hy'⟩
      obtain ⟨v₁, hv₁, t₁, rfl⟩ := mem_B.1 hy
      obtain ⟨v₂, hv₂, t₂, e⟩ := mem_B.1 hy'
      have k₁ : t₁ - t₂ ∈ I.Z n (A x ⊓ C x) := by
        rw [mem_Z, map_sub]
        have : I.d (n + 1) t₁ - I.d (n + 1) t₂ = v₂ - v₁ := by
          rw [sub_eq_sub_iff_add_eq_add]
          exact (add_comm _ _).trans e.symm
        rw [this]
        exact sub_mem (V_mono _ inf_le_right hv₂) (V_mono _ inf_le_left hv₁)
      obtain ⟨q, hq, b, hb, e'⟩ := Submodule.mem_sup.1 (h₃' ▸ k₁)
      obtain ⟨u, hu, t, ht, e''⟩ := Submodule.mem_sup.1 (hU'.2 hq)
      have ht' : t ∈ T x := e₄ ⟨by
        have := sub_mem hq (hU hu)
        rwa [← e'', add_sub_cancel_left] at this, ht⟩
      let w : U := ⟨u, hu⟩
      have key : (v₁ + δ w) + I.d (n + 1) t₁ ∈ I.B (n + 1) (A x ⊔ C x) := by
        refine glue_B n (hA x) (hC x) (v₂ := v₂ + (δ w - I.d (n + 1) u)) (t₂ := t₂ + u)
          (add_mem hv₁ (e₁ w)) (add_mem hv₂ ?_) ?_ ?_
        · have := neg_mem (e₂ w)
          rwa [neg_sub] at this
        · calc v₁ + δ w + I.d (n + 1) t₁ = (v₁ + I.d (n + 1) t₁) + δ w := by abel
            _ = (v₂ + I.d (n + 1) t₂) + δ w := by rw [e]
            _ = _ := by rw [map_add]; abel
        · have : t₁ - (t₂ + u) = t + b := by
            rw [← sub_sub, ← e', ← e'']; abel
          rw [this]
          exact add_mem ht' (Submodule.mem_sup_right hb)
      rw [show v₁ + I.d (n + 1) t₁ = - δ w + ((v₁ + δ w) + I.d (n + 1) t₁) by abel]
      exact Submodule.add_mem_sup (neg_mem ⟨w, rfl⟩) key

/-- Mayer–Vietoris: local constancy for `A`, `C` and their overlap gives it for the union. -/
private lemma LC.mv (hl : pure x₀ ≤ l) (hA : ∀ x, OpenB (A x)) (hC : ∀ x, OpenB (C x))
    (oA : OpF l x₀ A) (oC : OpF l x₀ C) (h₁ : ∀ n, I.LC n l A) (h₂ : ∀ n, I.LC n l C)
    (h₃ : ∀ n, I.LC n l fun x ↦ A x ⊓ C x) (n : ℕ) : I.LC n l fun x ↦ A x ⊔ C x := by
  refine LCF.ext ?_ (mv_ker hl hA hC oA oC n (h₁ n) (h₂ n) (h₃ n))
    (.of_forall fun x ↦ le_inf (B_mono _ le_sup_left) (B_mono _ le_sup_right))
  cases n with
  | zero =>
    refine ⟨⊥, inferInstance, .of_forall fun x ↦ ⟨bot_inf_eq _, ?_⟩⟩
    simp only [B_zero, V_sup, bot_sup_eq]
  | succ n => exact mv_coker hl hA hC oA oC n (h₁ n) (h₂ n) (h₃ n)

/-- Vanishing under Mayer–Vietoris. -/
private lemma mv_bound {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) {n : ℕ}
    (h₁ : I.Z (n + 1) F ≤ I.B (n + 1) F) (h₂ : I.Z (n + 1) G ≤ I.B (n + 1) G)
    (h₃ : I.Z n (F ⊓ G) ≤ I.B n (F ⊓ G)) :
    I.Z (n + 1) (F ⊔ G) ≤ I.B (n + 1) (F ⊔ G) := by
  intro s hs
  rw [Z_sup] at hs
  refine glue_B' _ hF hG (h₁ hs.1) (h₂ hs.2) fun m hm ↦ ?_
  obtain rfl : n = m := by omega
  exact h₃.trans le_sup_right

private lemma Iso.bound {n : ℕ} {F G : Filter Y} (h : I.Iso n F G) (h' : I.Z n G ≤ I.B n G) :
    I.Z n F ≤ I.B n F := fun _ hs ↦ h.2.1 ⟨hs, h' (Z_mono _ h.1 hs)⟩

end MV

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

section OpenB

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

private lemma OpenB.nhds (y : Y) : OpenB (𝓝 y) := fun _ h ↦ interior_mem_nhds.2 h

private lemma OpenB.nhdsSet (s : Set Y) : OpenB (𝓝ˢ s) := fun _ h ↦ by
  rw [mem_nhdsSet_iff_forall] at *
  exact fun x hx ↦ interior_mem_nhds.2 (h x hx)

private lemma OpenB.principal {O : Set Y} (h : IsOpen O) : OpenB (𝓟 O) := fun _ hA ↦
  mem_principal.2 (interior_maximal (mem_principal.1 hA) h)

private lemma OpenB.top : OpenB (⊤ : Filter Y) := by
  rw [← principal_univ]; exact .principal isOpen_univ

private lemma OpenB.inf {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) : OpenB (F ⊓ G) := fun A hA
    ↦ by
  obtain ⟨S, hS, T, hT, rfl⟩ := Filter.mem_inf_iff.1 hA
  rw [interior_inter]
  exact inter_mem_inf (hF S hS) (hG T hT)

private lemma OpenB.sup {F G : Filter Y} (hF : OpenB F) (hG : OpenB G) : OpenB (F ⊔ G) :=
  fun A hA ↦ ⟨hF A hA.1, hG A hA.2⟩

private lemma OpenB.comap {G : Filter Y'} (hG : OpenB G) {g : Y → Y'} (hg : Continuous g) :
    OpenB (G.comap g) := fun A hA ↦ by
  obtain ⟨S, hS, h⟩ := hA
  exact ⟨_, hG S hS, (preimage_interior_subset_interior_preimage hg).trans (interior_mono h)⟩

private lemma OpenB.prod {F : Filter Y} {G : Filter Y'} (hF : OpenB F) (hG : OpenB G) :
    OpenB (F ×ˢ G) := by
  rw [Filter.prod_eq_inf]
  exact (hF.comap continuous_fst).inf (hG.comap continuous_snd)

private lemma OpenB.pi {ι : Type} [Finite ι] {f : ι → Filter ℝ} (h : ∀ i, OpenB (f i)) :
    OpenB (Filter.pi f) := fun A hA ↦ by
  obtain ⟨T, hT, t, ht, h'⟩ := Filter.mem_pi.1 hA
  refine mem_of_superset (Filter.pi_mem_pi hT fun i _ ↦ h i _ (ht i)) ?_
  exact interior_maximal ((Set.pi_mono fun i _ ↦ interior_subset).trans h')
    (isOpen_set_pi hT fun i _ ↦ isOpen_interior)

end OpenB

namespace SC

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-- Direct image along a map which is continuous on an open subset, after restriction to it. -/
private def push (I : SC Y) (W : Set Y) (hW : IsOpen W) (g : Y → Y') (hg : ContinuousOn g W) : SC
    Y' where
  S := I.S
  d := I.d
  dd := I.dd
  bot := I.bot
  van s := interior {y | ∀ p ∈ W, g p = y → p ∈ I.van s}
  van_open _ := isOpen_interior
  van_zero n := by simp [I.van_zero]
  van_add s t := by
    rw [← interior_inter]
    exact interior_mono fun y hy p hp e ↦ I.van_add s t ⟨hy.1 p hp e, hy.2 p hp e⟩
  van_smul c s := interior_mono fun y hy p hp e ↦ I.van_smul c s (hy p hp e)
  van_d s := interior_mono fun y hy p hp e ↦ I.van_d s (hy p hp e)
  glue s A C hA hC h := by
    obtain ⟨t, h₁, h₂⟩ := I.glue s (W ∩ g ⁻¹' A) (W ∩ g ⁻¹' C)
      (hg.isOpen_inter_preimage hW hA) (hg.isOpen_inter_preimage hW hC)
      (fun p hp ↦ interior_subset (h ⟨hp.1.2, hp.2.2⟩) p hp.1.1 rfl)
    exact ⟨t, interior_maximal (fun y hy p hp e ↦ h₁ ⟨hp, show g p ∈ A by rwa [e]⟩) hA,
      interior_maximal (fun y hy p hp e ↦ h₂ ⟨hp, show g p ∈ C by rwa [e]⟩) hC⟩
  lim O hO hm s h := by
    obtain ⟨t, ht⟩ := I.lim (fun j ↦ W ∩ g ⁻¹' O j) (fun j ↦ hg.isOpen_inter_preimage hW (hO j))
      (fun i j hij ↦ inter_subset_inter_right _ (preimage_mono (hm hij))) s
      (fun j p hp ↦ interior_subset (h j hp.2) p hp.1 rfl)
    exact ⟨t, fun j ↦ interior_maximal
      (fun y hy p hp e ↦ ht j ⟨hp, show g p ∈ O j by rwa [e]⟩) (hO j)⟩

section push

variable (I : SC Y) {W : Set Y} (hW : IsOpen W) {g : Y → Y'} (hg : ContinuousOn g W)

private lemma push_mem {n : ℕ} (s : I.S n) {G : Filter Y'} (hG : OpenB G) :
    (I.push W hW g hg).van s ∈ G ↔ I.van s ∈ G.comap g ⊓ 𝓟 W := by
  rw [Filter.mem_inf_principal]
  constructor
  · intro h
    exact ⟨_, mem_of_superset h interior_subset, fun p hp hpW ↦ hp p hpW rfl⟩
  · rintro ⟨O, hO, h⟩
    refine mem_of_superset (hG O hO) (interior_mono fun y hy p hp e ↦ h ?_ hp)
    change g p ∈ O
    rwa [e]

private lemma push_Z {n : ℕ} (s : I.S (n + 1)) {G : Filter Y'} (hG : OpenB G) :
    s ∈ (I.push W hW g hg).Z n G ↔ s ∈ I.Z n (G.comap g ⊓ 𝓟 W) :=
  I.push_mem hW hg _ hG

private lemma push_B {n : ℕ} (s : I.S (n + 1)) {G : Filter Y'} (hG : OpenB G) :
    s ∈ (I.push W hW g hg).B n G ↔ s ∈ I.B n (G.comap g ⊓ 𝓟 W) := by
  refine mem_B.trans (Iff.trans ?_ mem_B.symm)
  exact exists_congr fun v ↦ and_congr_left fun _ ↦ I.push_mem hW hg _ hG

private lemma push_LC {X : Type} {l : Filter X} {n : ℕ} {F : X → Filter Y'} (hF : ∀ x, OpenB (F x))
    :
    (I.push W hW g hg).LC n l F ↔ I.LC n l (fun x ↦ (F x).comap g ⊓ 𝓟 W) := by
  have h₁ : ∀ x, ((I.push W hW g hg).Z n (F x) : Submodule ℚ (I.S (n + 1))) =
    I.Z n ((F x).comap g ⊓ 𝓟 W) := fun x ↦ Submodule.ext fun s ↦ I.push_Z hW hg s (hF x)
  have h₂ : ∀ x, ((I.push W hW g hg).B n (F x) : Submodule ℚ (I.S (n + 1))) =
    I.B n ((F x).comap g ⊓ 𝓟 W) := fun x ↦ Submodule.ext fun s ↦ I.push_B hW hg s (hF x)
  exact (iff_of_eq (congrArg₂ (LCF (E := I.S (n + 1)) l) (funext h₁) (funext h₂)))

private lemma push_bound {n : ℕ} {F : Filter Y'} (hF : OpenB F) :
    (I.push W hW g hg).Z n F ≤ (I.push W hW g hg).B n F ↔
      I.Z n (F.comap g ⊓ 𝓟 W) ≤ I.B n (F.comap g ⊓ 𝓟 W) :=
  forall_congr' fun s ↦ imp_congr (I.push_Z hW hg s hF) (I.push_B hW hg s hF)

private lemma push_Iso {n : ℕ} {F G : Filter Y'} (hF : OpenB F) (hG : OpenB G) (h : G ≤ F) :
    (I.push W hW g hg).Iso n F G ↔ I.Iso n (F.comap g ⊓ 𝓟 W) (G.comap g ⊓ 𝓟 W) := by
  have h₁ : ∀ G, OpenB G → ((I.push W hW g hg).Z n G : Submodule ℚ (I.S (n + 1))) =
    I.Z n (G.comap g ⊓ 𝓟 W) := fun G hG ↦ Submodule.ext fun s ↦ I.push_Z hW hg s hG
  have h₂ : ∀ G, OpenB G → ((I.push W hW g hg).B n G : Submodule ℚ (I.S (n + 1))) =
    I.B n (G.comap g ⊓ 𝓟 W) := fun G hG ↦ Submodule.ext fun s ↦ I.push_B hW hg s hG
  refine and_congr (iff_of_true h (inf_le_inf_right _ (comap_mono h))) ?_
  refine and_congr ?_ ?_
  · refine forall_congr' fun s ↦ imp_congr (and_congr ?_ ?_) ?_
    · exact I.push_Z hW hg s hF
    · exact I.push_B hW hg s hG
    · exact I.push_B hW hg s hF
  · refine forall_congr' fun s ↦ imp_congr (I.push_Z hW hg s hG) ?_
    have := congrArg₂ (fun (a b : Submodule ℚ (I.S (n + 1))) ↦ s ∈ a ⊔ b) (h₁ F hF) (h₂ G hG)
    exact iff_of_eq this

end push

/-! ### One real direction -/

variable {I : SC Y}

/-- Sets near `g ⁻¹ [a, b]`, relative to `G`. -/
private def IF (G : Filter Y) (g : Y → ℝ) (a b : ℝ) : Filter Y := G ⊓ (𝓝ˢ (Icc a b)).comap g

section Interval

variable {G : Filter Y} {g : Y → ℝ}

private lemma IF_open (hG : OpenB G) (hg : Continuous g) (a b : ℝ) : OpenB (IF G g a b) :=
  hG.inf ((OpenB.nhdsSet _).comap hg)

omit [TopologicalSpace Y] in
private lemma IF_mono {a b a' b' : ℝ} (h : Icc a b ⊆ Icc a' b') : IF G g a b ≤ IF G g a' b' :=
  inf_le_inf_left _ (comap_mono (nhdsSet_mono h))

omit [TopologicalSpace Y] in
private lemma IF_sup {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    IF G g a b ⊔ IF G g b c = IF G g a c := by
  rw [IF, IF, IF, ← inf_sup_left, ← Filter.comap_sup, ← nhdsSet_union, Icc_union_Icc_eq_Icc h h']

omit [TopologicalSpace Y] in
private lemma IF_inf {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    IF G g a b ⊓ IF G g b c = IF G g b b := by
  apply le_antisymm
  · rw [IF, IF, IF, ← inf_inf_distrib_left, ← Filter.comap_inf]
    refine inf_le_inf_left _ (comap_mono fun U hU ↦ ?_)
    rw [Icc_self, nhdsSet_singleton] at hU
    obtain ⟨l, u, hl, hU⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
    refine mem_of_superset (inter_mem_inf (isOpen_Iio.mem_nhdsSet.2 fun x hx ↦ ?_)
      (isOpen_Ioi.mem_nhdsSet.2 fun x hx ↦ ?_)) (fun x hx ↦ hU ⟨hx.2, hx.1⟩)
    · exact hx.2.trans_lt hl.2
    · exact hl.1.trans_le hx.1
  · exact le_inf (IF_mono (Icc_subset_Icc h le_rfl)) (IF_mono (Icc_subset_Icc le_rfl h'))

private lemma ev_Icc {t : ℝ} {R : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, R x) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), ∀ x ∈ Icc q.1 q.2, R x := by
  obtain ⟨l, u, hl, hU⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Ioi_mem_nhds hl.1) (Iio_mem_nhds hl.2)] with q hq x hx
  exact hU ⟨lt_of_lt_of_le hq.1 hx.1, lt_of_le_of_lt hx.2 hq.2⟩

omit [TopologicalSpace Y] in
private lemma IF_op (t : ℝ) : OpF (𝓝 (t, t)) (t, t) (fun q : ℝ × ℝ ↦ IF G g q.1 q.2) := by
  rintro A hA
  obtain ⟨S, hS, T, ⟨U, hU, hT⟩, rfl⟩ := Filter.mem_inf_iff.1 hA
  simp only [Icc_self, nhdsSet_singleton] at hU
  filter_upwards [ev_Icc (eventually_mem_nhds_iff.2 hU)] with q hq
  exact inter_mem_inf hS ⟨U, mem_nhdsSet_iff_forall.2 hq, hT⟩

private lemma interval_induction {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z)
    (hl : ∀ t ∈ Icc a b, ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), a ≤ q.1 → q.1 ≤ q.2 → q.2 ≤ b → P q.1 q.2) :
    P a b := by
  have h : ∀ t : Icc a b, ∃ O : Set ℝ, IsOpen O ∧ t.1 ∈ O ∧
      ∀ x ∈ O, ∀ y ∈ O, a ≤ x → x ≤ y → y ≤ b → P x y := by
    intro t
    have := hl t t.2
    rw [nhds_prod_eq] at this
    obtain ⟨U, hU, V, hV, h⟩ := Filter.mem_prod_iff.1 this
    obtain ⟨O, hO, hO', ht⟩ := mem_nhds_iff.1 (inter_mem hU hV)
    exact ⟨O, hO', ht, fun x hx y hy ↦ h (mk_mem_prod (hO hx).1 (hO hy).2)⟩
  choose O hO ht h using h
  obtain ⟨u, hu₀, hu, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun t ↦ Subtype.val ⁻¹' O t) (fun t ↦ (hO t).preimage continuous_subtype_val)
    (fun t _ ↦ mem_iUnion.2 ⟨t, ht t⟩)
  have key : ∀ n, P (u 0) (u n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨i, hi⟩ := hc 0
      have := hi ⟨le_rfl, hu (Nat.le_succ 0)⟩
      exact h i _ this _ this (u 0).2.1 le_rfl (u 0).2.2
    | succ n ih =>
      obtain ⟨i, hi⟩ := hc n
      refine hg _ _ _ (u 0).2.1 (hu (Nat.zero_le n)) (hu (Nat.le_succ n)) (u (n + 1)).2.2 ih ?_
      exact h i _ (hi ⟨le_rfl, hu (Nat.le_succ n)⟩) _ (hi ⟨hu (Nat.le_succ n), le_rfl⟩)
        (u n).2.1 (hu (Nat.le_succ n)) (u (n + 1)).2.2
  have := key m
  rwa [hu₀, hm m le_rfl] at this

private lemma interval_surj (hG : OpenB G) (hg : Continuous g) {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, I.LC n (𝓝 t) (fun t ↦ IF G g t t)) :
    ∀ t ∈ Icc a b, I.Z n (IF G g t t) ≤ I.Z n (IF G g a b) ⊔ I.B n (IF G g t t) := by
  refine interval_induction (P := fun a b ↦ ∀ t ∈ Icc a b,
    I.Z n (IF G g t t) ≤ I.Z n (IF G g a b) ⊔ I.B n (IF G g t t)) hab ?_ ?_
  · intro x y z _ hxy hyz _ h₁ h₂ t ht s hs
    have hA := IF_open hG hg x y
    have hC := IF_open hG hg y z
    rw [← IF_sup hxy hyz]
    rcases le_total t y with hty | hty
    · obtain ⟨s₁, hs₁, b₁, hb₁, e₁⟩ := Submodule.mem_sup.1 (h₁ t ⟨ht.1, hty⟩ hs)
      obtain ⟨s₂, hs₂, b₂, hb₂, e₂⟩ := Submodule.mem_sup.1 (h₂ y ⟨le_rfl, hyz⟩
        (Z_mono _ (IF_mono (Icc_subset_Icc hxy le_rfl)) hs₁))
      obtain ⟨c, hc, hc₁, -⟩ := glue_Z n hA hC hs₁ hs₂ (by
        rwa [IF_inf hxy hyz, ← e₂, add_sub_cancel_left])
      have : s = c + (b₁ - (c - s₁)) := by rw [← e₁]; abel
      rw [this]
      exact Submodule.add_mem_sup hc (sub_mem hb₁ (B_mono _ (IF_mono (Icc_subset_Icc ht.1 hty))
          hc₁))
    · obtain ⟨s₁, hs₁, b₁, hb₁, e₁⟩ := Submodule.mem_sup.1 (h₂ t ⟨hty, ht.2⟩ hs)
      obtain ⟨s₂, hs₂, b₂, hb₂, e₂⟩ := Submodule.mem_sup.1 (h₁ y ⟨hxy, le_rfl⟩
        (Z_mono _ (IF_mono (Icc_subset_Icc le_rfl hyz)) hs₁))
      obtain ⟨c, hc, -, hc₁⟩ := glue_Z n hA hC hs₂ hs₁ (by
        rw [IF_inf hxy hyz, ← e₂, sub_add_cancel_left]; exact neg_mem hb₂)
      have : s = c + (b₁ - (c - s₁)) := by rw [← e₁]; abel
      rw [this]
      exact Submodule.add_mem_sup hc (sub_mem hb₁ (B_mono _ (IF_mono (Icc_subset_Icc hty ht.2))
          hc₁))
  · intro t₀ ht₀
    obtain ⟨M, hM, h⟩ := (h t₀ ht₀).out
    have h₀ := (h.self_of_nhds).2
    have := (opZ (IF_op (G := G) (g := g) t₀) n).fd M (h₀ ▸ le_sup_left)
    filter_upwards [this, ev_Icc h] with q hq hq' _ _ _ t ht
    rw [← (hq' t ht).2]
    exact sup_le_sup_right hq _

private lemma interval_iso (hG : OpenB G) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ n, ∀ t ∈ Icc a b, I.LC n (𝓝 t) (fun t ↦ IF G g t t)) (n : ℕ) :
    ∀ t ∈ Icc a b, I.Iso n (IF G g a b) (IF G g t t) := by
  intro t₁ ht₁
  refine ⟨IF_mono (Icc_subset_Icc ht₁.1 ht₁.2), ?_, interval_surj hG hg hab (h n) t₁ ht₁⟩
  rintro s ⟨hs, hs₁⟩
  have hloc : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝 t,
      (s ∈ I.B n (IF G g x x) ↔ s ∈ I.B n (IF G g t t)) := by
    intro t ht
    have op : OpF (𝓝 t) t (fun x ↦ IF G g x x) := fun A hA ↦
      (Continuous.tendsto (f := fun x : ℝ ↦ (x, x)) (by fun_prop) t).eventually (IF_op t A hA)
    have hr := LCF.rigid (pure_le_nhds t) (opB op n) (h n t ht)
      (LinearMap.toSpanSingleton ℚ _ s) fun c ↦ by
        rw [LinearMap.toSpanSingleton_apply]
        exact Submodule.smul_mem _ _ (Z_mono _ (IF_mono (Icc_subset_Icc ht.1 ht.2)) hs)
    by_cases hB : s ∈ I.B n (IF G g t t)
    · filter_upwards [opB op n s hB] with x hx
      exact iff_of_true hx hB
    · filter_upwards [hr] with x hx
      refine iff_of_false (fun h' ↦ hB ?_) hB
      have := hx 1
      simp only [LinearMap.toSpanSingleton_apply, one_smul] at this
      exact this h'
  have hall : ∀ t ∈ Icc a b, s ∈ I.B n (IF G g t t) := by
    have key : ∀ t ∈ Icc a b, (s ∈ I.B n (IF G g t t) ↔ s ∈ I.B n (IF G g a a)) := by
      refine interval_induction (P := fun x y ↦ ∀ t ∈ Icc x y,
        (s ∈ I.B n (IF G g t t) ↔ s ∈ I.B n (IF G g x x))) hab ?_ ?_
      · intro x y z _ hxy hyz _ h₁ h₂ t ht
        rcases le_total t y with hty | hty
        · exact h₁ t ⟨ht.1, hty⟩
        · exact (h₂ t ⟨hty, ht.2⟩).trans (h₁ y ⟨hxy, le_rfl⟩)
      · intro t₀ ht₀
        filter_upwards [ev_Icc (hloc t₀ ht₀)] with q hq _ hq' _ t ht
        exact (hq t ht).trans (hq q.1 ⟨le_rfl, hq'⟩).symm
    exact fun t ht ↦ (key t ht).2 ((key t₁ ht₁).1 hs₁)
  refine interval_induction (P := fun x y ↦ s ∈ I.B n (IF G g x y)) hab ?_ ?_
  · intro x y z hax hxy hyz hzb h₁ h₂
    rw [← IF_sup hxy hyz]
    refine glue_B' n (IF_open hG hg x y) (IF_open hG hg y z) h₁ h₂ fun m _ ↦ ?_
    rw [IF_inf hxy hyz]
    refine (interval_surj hG hg hyz (fun t ht ↦ h m t
      ⟨(hax.trans hxy).trans ht.1, ht.2.trans hzb⟩) y ⟨le_rfl, hyz⟩).trans ?_
    exact sup_le_sup_right le_sup_right _
  · intro t₀ ht₀
    filter_upwards [opB (IF_op (G := G) (g := g) t₀) n s (hall t₀ ht₀)] with q hq _ _ _ using hq

end Interval

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

section Cube

variable {m : ℕ} {I : SC (Fin m → ℝ)}

/-- Sets near the cube of size `R` in the directions of `T`, and near `p` in the others. -/
private def CF (T : Finset (Fin m)) (R : ℝ) (p : Fin m → ℝ) : Filter (Fin m → ℝ) :=
  Filter.pi fun i ↦ if i ∈ T then 𝓝ˢ (Icc (-R) R) else 𝓝 (p i)

private lemma CF_open (T : Finset (Fin m)) (R : ℝ) (p : Fin m → ℝ) : OpenB (CF T R p) := by
  refine OpenB.pi fun i ↦ ?_
  split_ifs
  exacts [OpenB.nhdsSet _, OpenB.nhds _]

private lemma CF_empty (R : ℝ) (p : Fin m → ℝ) : CF ∅ R p = 𝓝 p := by
  simp [CF, nhds_pi]

private lemma pi_split {f : Fin m → Filter ℝ} (k : Fin m) :
    Filter.pi f = (Filter.pi (Function.update f k ⊤)) ⊓ (f k).comap (fun x ↦ x k) := by
  apply le_antisymm
  · refine le_inf (Filter.pi_mono fun i ↦ ?_) (Filter.tendsto_iff_comap.1 (Filter.tendsto_eval_pi f
      k))
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  · refine le_iInf fun i ↦ ?_
    by_cases h : i = k
    · subst h; exact inf_le_right
    · refine inf_le_left.trans ((iInf_le _ i).trans ?_)
      simp [h]

private lemma cube_step {T : Finset (Fin m)} {k : Fin m} (hk : k ∉ T) {R : ℝ} (hR : 0 ≤ R)
    (hI : ∀ n p, I.LC n (𝓝 p) 𝓝)
    (h : ∀ n p, (∀ i ∈ T, p i ∈ Icc (-R) R) → I.Iso n (CF T R p) (𝓝 p)) (n : ℕ) (p : Fin m → ℝ)
    (hp : ∀ i ∈ insert k T, p i ∈ Icc (-R) R) : I.Iso n (CF (insert k T) R p) (𝓝 p) := by
  let f : Fin m → Filter ℝ := fun i ↦ if i ∈ T then 𝓝ˢ (Icc (-R) R) else 𝓝 (p i)
  let G := Filter.pi (Function.update f k ⊤)
  have hG : OpenB G := OpenB.pi fun i ↦ by
    by_cases h : i = k
    · subst h; simpa using OpenB.top
    · simp only [ne_eq, h, not_false_eq_true, Function.update_of_ne, f]
      split_ifs
      exacts [OpenB.nhdsSet _, OpenB.nhds _]
  have e₁ : CF (insert k T) R p = IF G (fun x ↦ x k) (-R) R := by
    rw [CF, pi_split k, IF]
    refine congrArg₂ (· ⊓ ·) (congrArg Filter.pi (funext fun i ↦ ?_)) (by simp)
    by_cases h : i = k
    · subst h; simp
    · simp [h, f]
  have e₂ : ∀ t, CF T R (Function.update p k t) = IF G (fun x ↦ x k) t t := by
    intro t
    rw [CF, pi_split k, IF]
    refine congrArg₂ (· ⊓ ·) (congrArg Filter.pi (funext fun i ↦ ?_)) (by simp [hk])
    by_cases h : i = k
    · subst h; simp
    · simp [h, f]
  have hup : ∀ t, ∀ i ∈ T, Function.update p k t i ∈ Icc (-R) R := by
    intro t i hi
    have : i ≠ k := fun e ↦ hk (e ▸ hi)
    simpa [this] using hp i (Finset.mem_insert_of_mem hi)
  have key := interval_iso (I := I) (G := G) (g := fun x ↦ x k) hG (continuous_apply k)
    (neg_le_self hR) (fun n t _ ↦ ?_) n (p k) (hp k (Finset.mem_insert_self k T))
  · rw [e₁]
    refine key.trans ?_
    rw [← e₂, Function.update_eq_self]
    exact h n p fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
  · have hc : Continuous fun t ↦ Function.update p k t := by fun_prop
    refine LC.iso' (G := fun t ↦ 𝓝 (Function.update p k t)) (pure_le_nhds t)
      ((hI n (Function.update p k t)).comap (hc.tendsto t)) ?_ ?_ (.of_forall fun t' ↦ ?_)
    · exact fun A hA ↦ (Continuous.tendsto (f := fun x : ℝ ↦ (x, x)) (by fun_prop) t).eventually
        (IF_op t A hA)
    · exact fun A hA ↦ (hc.tendsto t).eventually (eventually_mem_nhds_iff.2 hA)
    · rw [← e₂]
      exact h n _ (hup t')

private lemma cube_iso {R : ℝ} (hR : 0 ≤ R) (hI : ∀ n p, I.LC n (𝓝 p) 𝓝) (T : Finset (Fin m)) :
    ∀ n p, (∀ i ∈ T, p i ∈ Icc (-R) R) → I.Iso n (CF T R p) (𝓝 p) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro n p _; rw [CF_empty]; exact .refl _ _
  | insert k T hk ih => exact cube_step hk hR hI ih

/-- The standard exhaustion by cubes. -/
private def KF (m : ℕ) (R : ℝ) : Filter (Fin m → ℝ) := Filter.pi fun _ ↦ 𝓝ˢ (Icc (-R) R)

private lemma KF_eq (R : ℝ) (p : Fin m → ℝ) : KF m R = CF Finset.univ R p := by simp [KF, CF]

private lemma KF_open (R : ℝ) : OpenB (KF m R) := OpenB.pi fun _ ↦ OpenB.nhdsSet _

private lemma KF_mono {R R' : ℝ} (h : R ≤ R') : KF m R ≤ KF m R' :=
  Filter.pi_mono fun _ ↦ nhdsSet_mono (Icc_subset_Icc (neg_le_neg h) h)

private lemma subset_of_KF {R : ℝ} {A : Set (Fin m → ℝ)} (h : A ∈ KF m R) :
    (Set.pi univ fun _ ↦ Ioo (-R) R) ⊆ A := by
  obtain ⟨T, _, t, ht, h'⟩ := Filter.mem_pi.1 h
  exact fun x hx ↦ h' fun i _ ↦ subset_of_mem_nhdsSet (ht i) (Ioo_subset_Icc_self (hx i trivial))

private lemma exists_sequence {α : ℕ → Type} (r : ∀ j, α j → α (j + 1) → Prop) (a : α 0)
    (h : ∀ j x, ∃ y, r j x y) : ∃ f : ∀ j, α j, f 0 = a ∧ ∀ j, r j (f j) (f (j + 1)) := by
  choose g hg using h
  exact ⟨fun j ↦ Nat.rec a (fun j x ↦ g j x) j, rfl, fun j ↦ hg j _⟩

/-- A complex with locally constant cohomology on `ℝᵐ` has the cohomology of any of its stalks. -/
private theorem euclidean_iso (hI : ∀ n p, I.LC n (𝓝 p) 𝓝) (n : ℕ) (p : Fin m → ℝ) :
    I.Iso n ⊤ (𝓝 p) := by
  let R : ℕ → ℝ := fun j ↦ ‖p‖ + 1 + j
  have hR₀ : ∀ j, 0 ≤ R j := fun j ↦ by positivity
  have hRm : ∀ j, R j ≤ R (j + 1) := fun j ↦ by simp [R]
  let O : ℕ → Set (Fin m → ℝ) := fun j ↦ Set.pi univ fun _ ↦ Ioo (-R j) (R j)
  have hO : ∀ j, IsOpen (O j) := fun j ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hOm : Monotone O := monotone_nat_of_le_succ fun j ↦
    Set.pi_mono fun _ _ ↦ Ioo_subset_Ioo (neg_le_neg (hRm j)) (hRm j)
  have hOu : ⋃ j, O j = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨j, fun i _ ↦ abs_lt.1 ?_⟩
    have h₁ := norm_le_pi_norm x i
    have h₂ := norm_nonneg p
    rw [Real.norm_eq_abs] at h₁
    simp only [R]
    linarith
  have hiso : ∀ n j, I.Iso n (KF m (R j)) (𝓝 p) := by
    intro n j
    rw [KF_eq _ p]
    refine cube_iso (hR₀ j) hI _ n p fun i _ ↦ abs_le.1 ?_
    have h₁ := norm_le_pi_norm p i
    rw [Real.norm_eq_abs] at h₁
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    simp only [R]
    linarith
  have htop : ∀ {n} (s : I.S n), (∀ j, O j ⊆ I.van s) → s ∈ I.V n ⊤ := fun s hs ↦ by
    rw [mem_V, Filter.mem_top, eq_univ_iff_forall]
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hOu.ge (mem_univ x))
    exact hs j hj
  -- cocycles on consecutive cubes which agree at `p` agree up to a coboundary
  have hinj : ∀ n j s, s ∈ I.Z n (KF m (R j)) → s ∈ I.B n (𝓝 p) →
      s ∈ I.B n (KF m (R j)) := fun n j s h h' ↦ (hiso n j).2.1 ⟨h, h'⟩
  refine ⟨le_top, ?_, ?_⟩
  · rintro s ⟨hs, hs'⟩
    have hB : ∀ j, s ∈ I.B n (KF m (R j)) := fun j ↦ hinj n j s (Z_mono _ le_top hs) hs'
    cases n with
    | zero =>
      rw [B_zero]
      refine htop s fun j ↦ subset_of_KF ?_
      have := hB j
      rwa [B_zero] at this
    | succ n =>
      let α : ℕ → Type := fun j ↦ {t : I.S (n + 1) // s - I.d (n + 1) t ∈ I.V _ (KF m (R j))}
      have hα : ∀ j, ∃ t : I.S (n + 1), s - I.d (n + 1) t ∈ I.V _ (KF m (R j)) := by
        intro j
        obtain ⟨v, hv, t, e⟩ := mem_B.1 (hB j)
        exact ⟨t, by rwa [← e, add_sub_cancel_right]⟩
      obtain ⟨a₀, ha₀⟩ := hα 0
      obtain ⟨f, -, hf⟩ := exists_sequence (α := α)
        (fun j x y ↦ y.1 - x.1 ∈ I.V _ (KF m (R j))) ⟨a₀, ha₀⟩ (by
          rintro j ⟨t, ht⟩
          obtain ⟨t', ht'⟩ := hα (j + 1)
          have h₁ : t' - t ∈ I.Z n (KF m (R j)) := by
            rw [mem_Z, map_sub, ← sub_sub_sub_cancel_left _ _ s]
            exact sub_mem ht (V_mono _ (KF_mono (hRm j)) ht')
          obtain ⟨z, hz, b, hb, e⟩ := Submodule.mem_sup.1
            ((hiso n (j + 1)).2.2 (Z_mono _ (hiso n j).1 h₁))
          obtain ⟨v, hv, u, e'⟩ := mem_B.1 (hinj n j b (by
            have := sub_mem h₁ (Z_mono _ (KF_mono (hRm j)) hz)
            rwa [← e, add_sub_cancel_left] at this) hb)
          refine ⟨⟨t' - z - I.d n u, ?_⟩, ?_⟩
          · rw [map_sub, map_sub, I.dd, sub_zero, sub_sub_eq_add_sub, add_sub_right_comm]
            exact add_mem ht' hz
          · change t' - z - I.d n u - t ∈ _
            have : t' - z - I.d n u - t = v := by
              calc t' - z - I.d n u - t = (t' - t) - z - I.d n u := by abel
                _ = (z + (v + I.d n u)) - z - I.d n u := by rw [e', e]
                _ = v := by abel
            rwa [this])
      obtain ⟨t, ht⟩ := I.lim O hO hOm (fun j ↦ (f j).1) fun j ↦ subset_of_KF (hf j)
      refine mem_B.2 ⟨s - I.d (n + 1) t, htop _ fun j x hx ↦ ?_, t, sub_add_cancel _ _⟩
      have h₁ := I.van_d _ (ht j hx)
      have h₂ := subset_of_KF (f j).2 hx
      have := (I.V _ (𝓟 {x})).sub_mem (x := s - I.d (n + 1) (f j).1)
        (y := I.d (n + 1) (t - (f j).1)) (by simpa [mem_V] using h₂) (by simpa [mem_V] using h₁)
      rw [map_sub, sub_sub_sub_cancel_right] at this
      simpa [mem_V] using this
  · intro z hz
    let α : ℕ → Type := fun j ↦ {s : I.S (n + 1) // s ∈ I.Z n (KF m (R j))}
    obtain ⟨s₀, hs₀, b₀, hb₀, e₀⟩ := Submodule.mem_sup.1 ((hiso n 0).2.2 hz)
    obtain ⟨f, hf₀, hf⟩ := exists_sequence (α := α)
      (fun j x y ↦ y.1 - x.1 ∈ I.V _ (KF m (R j))) ⟨s₀, hs₀⟩ (by
        rintro j ⟨s, hs⟩
        obtain ⟨s', hs', b, hb, e⟩ := Submodule.mem_sup.1
          ((hiso n (j + 1)).2.2 (Z_mono _ (hiso n j).1 hs))
        obtain ⟨v, hv, u, e'⟩ := mem_B.1 (hinj n j b (by
          have := sub_mem hs (Z_mono _ (KF_mono (hRm j)) hs')
          rwa [← e, add_sub_cancel_left] at this) hb)
        refine ⟨⟨s' + I.d n u, add_mem hs' (B_le_Z _ _ (d_mem_B _ _ _))⟩, ?_⟩
        change s' + I.d n u - s ∈ _
        have : s' + I.d n u - s = - v := by rw [← e, ← e']; abel
        rw [this]
        exact neg_mem hv)
    obtain ⟨t, ht⟩ := I.lim O hO hOm (fun j ↦ (f j).1) fun j ↦ subset_of_KF (hf j)
    have htZ : t ∈ I.Z n ⊤ := by
      refine htop _ fun j x hx ↦ ?_
      have h₁ := I.van_d _ (ht j hx)
      have h₂ := subset_of_KF (mem_Z.1 (f j).2) hx
      have := (I.V _ (𝓟 {x})).add_mem (x := I.d (n + 1) (f j).1)
        (y := I.d (n + 1) (t - (f j).1)) (by simpa [mem_V] using h₂) (by simpa [mem_V] using h₁)
      rw [map_sub, add_sub_cancel] at this
      simpa [mem_V] using this
    have h₁ : t - s₀ ∈ I.B n (𝓝 p) := by
      refine V_le_B _ _ (mem_of_superset ((hO 0).mem_nhds ?_) (by simpa [hf₀] using ht 0))
      refine fun i _ ↦ abs_lt.1 ?_
      have h₁ := norm_le_pi_norm p i
      rw [Real.norm_eq_abs] at h₁
      simp only [R, Nat.cast_zero, add_zero]
      linarith
    have : z = t + (b₀ - (t - s₀)) := by rw [← e₀]; abel
    rw [this]
    exact Submodule.add_mem_sup htZ (sub_mem hb₀ h₁)

end Cube

/-! ### Cells -/

/-- An open subset homeomorphic to a Euclidean space. -/
private def _root_.NearbyCyclesConstructibility.Cell {Y : Type} [TopologicalSpace Y] (O : Set Y) :
    Prop :=
  IsOpen O ∧ ∃ m : ℕ, Nonempty (O ≃ₜ (Fin m → ℝ))

private theorem cell_iso {Y : Type} [TopologicalSpace Y] {I : SC Y} {O : Set Y} (hO : Cell O)
    (h : ∀ n, ∀ y ∈ O, I.LC n (𝓝 y) 𝓝) (n : ℕ) (y : Y) (hy : y ∈ O) : I.Iso n (𝓟 O) (𝓝 y) := by
  classical
  obtain ⟨hO, m, ⟨e⟩⟩ := hO
  let g : Y → (Fin m → ℝ) := fun y ↦ if h : y ∈ O then e ⟨y, h⟩ else 0
  let k : (Fin m → ℝ) → Y := fun q ↦ (e.symm q).1
  have hg : ContinuousOn g O := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert e.continuous using 1
    ext x : 1
    simp [g]
  have hk : IsOpenEmbedding k := hO.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hkO : ∀ q, k q ∈ O := fun q ↦ (e.symm q).2
  have hgk : ∀ q, g (k q) = q := fun q ↦ by simp [g, k]
  have hkg : ∀ y ∈ O, k (g y) = y := fun y hy ↦ by simp [g, k, hy]
  have hF : ∀ F : Filter (Fin m → ℝ), F.comap g ⊓ 𝓟 O = F.map k := by
    intro F
    ext A
    rw [Filter.mem_inf_principal, Filter.mem_map]
    constructor
    · rintro ⟨S, hS, h⟩
      refine mem_of_superset hS fun q hq ↦ h (show g (k q) ∈ S by rwa [hgk]) (hkO q)
    · exact fun h ↦ ⟨_, h, fun p hp hpO ↦ by
        have : k (g p) ∈ A := hp
        rwa [hkg p hpO] at this⟩
  have hN : ∀ q, (𝓝 q).comap g ⊓ 𝓟 O = 𝓝 (k q) := fun q ↦ by
    rw [hF, hk.map_nhds_eq]
  have key := euclidean_iso (I := I.push O hO g hg) (fun n q ↦ by
    rw [push_LC _ _ _ OpenB.nhds]
    simp only [hN]
    exact (h n _ (hkO q)).comap (hk.continuous.tendsto q)) n (g y)
  rw [push_Iso _ _ _ OpenB.top (OpenB.nhds _) le_top, hN, hkg y hy] at key
  simpa using key

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

/-- The exponential `z ↦ exp (2πiz)`. -/
private noncomputable def ex (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

/-- Polynomials in `t` with coefficients in `ℂ[x₀, …, xₙ₋₁]`. -/
private abbrev Pol (n : ℕ) := Polynomial (MvPolynomial (Fin n) ℂ)

/-- Evaluation of a polynomial at `(x, t)`. -/
private noncomputable def ev {n : ℕ} (x : Fin n → ℂ) (t : ℂ) : Pol n →+* ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval x) t

/-- The space `ℂⁿ × ℂ`, whose last coordinate is the logarithm `z` of `t`. -/
private abbrev Mn (n : ℕ) := (Fin n → ℂ) × ℂ

/-- Points at which the same members of `P` vanish as at `y`. -/
private def At {n : ℕ} (P : Finset (Pol n)) (y : Mn n) : Set (Mn n) :=
  {y' | ∀ p ∈ P, (ev y'.1 (ex y'.2) p = 0 ↔ ev y.1 (ex y.2) p = 0)}

/-- Points at which the same members of `Q` vanish as at `x`. -/
private def At' {n : ℕ} (Q : Finset (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x' | ∀ q ∈ Q, (MvPolynomial.eval x' q = 0 ↔ MvPolynomial.eval x q = 0)}

/-- Neighbourhoods of `+i∞`. -/
private def ioo : Filter ℂ := atTop.comap Complex.im

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

section Cells

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

private lemma Cell.nonempty {O : Set Y} (h : Cell O) : O.Nonempty := by
  obtain ⟨-, m, ⟨e⟩⟩ := h
  exact ⟨_, (e.symm 0).2⟩

private lemma Cell.preimage {O : Set Y'} (h : Cell O) (e : Y ≃ₜ Y') : Cell (e ⁻¹' O) := by
  obtain ⟨hO, m, ⟨f⟩⟩ := h
  exact ⟨hO.preimage e.continuous, m, ⟨(e.sets rfl).trans f⟩⟩

private lemma Cell.prod {O : Set Y} {N : Set Y'} (h : Cell O) (h' : Cell N) : Cell (O ×ˢ N) := by
  obtain ⟨hO, m, ⟨e⟩⟩ := h
  obtain ⟨hN, k, ⟨f⟩⟩ := h'
  refine ⟨hO.prod hN, m + k, ⟨(Homeomorph.Set.prod O N).trans ((e.prodCongr f).trans ?_)⟩⟩
  exact (Homeomorph.sumArrowHomeomorphProdArrow (ι := Fin m) (ι' := Fin k) (X := ℝ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) finSumFinEquiv)

private lemma cell_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) : Cell (Metric.ball x r) := by
  refine ⟨Metric.isOpen_ball, Module.finrank ℝ E, ⟨?_⟩⟩
  let e := (OpenPartialHomeomorph.univBall x r).toHomeomorphSourceTarget
  rw [OpenPartialHomeomorph.univBall_source, OpenPartialHomeomorph.univBall_target x hr] at e
  exact e.symm.trans ((Homeomorph.Set.univ E).trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (Module.finrank_fin_fun ℝ).symm).toHomeomorph)

private lemma cell_Ioo {a b : ℝ} (h : a < b) : Cell (Ioo a b) := by
  have := cell_ball ((a + b) / 2) (r := (b - a) / 2) (by linarith)
  rw [Real.ball_eq_Ioo] at this
  convert this using 2 <;> ring

private lemma cell_univ : Cell (univ : Set ℝ) :=
  ⟨isOpen_univ, 1, ⟨(Homeomorph.Set.univ ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ).symm⟩⟩

private lemma cell_Ioi (c : ℝ) : Cell (Ioi c) := by
  have h : Cell (Ioi (0 : ℝ)) := by
    refine ⟨isOpen_Ioi, 1, ⟨Real.expOrderIso.toHomeomorph.symm.trans
      (Homeomorph.funUnique (Fin 1) ℝ).symm⟩⟩
  have := h.preimage (Homeomorph.addRight (-c))
  convert this using 1
  ext x
  simp

/-- Open rectangles. -/
private def Rect (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d}

private lemma cell_rect {a b c d : ℝ} (h : a < b) (h' : c < d) : Cell (Rect a b c d) :=
  ((cell_Ioo h).prod (cell_Ioo h')).preimage Complex.equivRealProdCLM.toHomeomorph

private lemma cell_upper (c : ℝ) : Cell {z : ℂ | c < z.im} := by
  have := (cell_univ.prod (cell_Ioi c)).preimage Complex.equivRealProdCLM.toHomeomorph
  convert this using 1
  ext z
  simp

private lemma rect_basis {ρ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 ρ) : ∃ a b c d, ρ ∈ Rect a b c d ∧
    Rect a b c d ⊆ U := by
  have : U ∈ (𝓝 ρ.re).comap Complex.re ⊓ (𝓝 ρ.im).comap Complex.im := by
    have h := Complex.equivRealProdCLM.toHomeomorph.nhds_eq_comap ρ
    rw [h, nhds_prod_eq, Filter.prod_eq_inf, Filter.comap_inf, Filter.comap_comap,
      Filter.comap_comap] at hU
    exact hU
  obtain ⟨S, ⟨S', hS', hS⟩, T, ⟨T', hT', hT⟩, rfl⟩ := Filter.mem_inf_iff.1 this
  obtain ⟨a, b, h, h'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hS'
  obtain ⟨c, d, k, k'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hT'
  exact ⟨a, b, c, d, ⟨h, k⟩, fun z hz ↦ ⟨hS (h' hz.1), hT (k' hz.2)⟩⟩

/-- Filters with a basis of cells. -/
private def CB (G : Filter Y) : Prop := ∀ A ∈ G, ∃ N ⊆ A, N ∈ G ∧ Cell N

private lemma CB.openB {G : Filter Y} (h : CB G) : OpenB G := fun A hA ↦ by
  obtain ⟨N, hN, hN', c⟩ := h A hA
  exact mem_of_superset hN' (interior_maximal hN c.1)

private lemma CB.prod {F : Filter Y} {G : Filter Y'} (hF : CB F) (hG : CB G) : CB (F ×ˢ G) := by
  intro A hA
  obtain ⟨S, hS, T, hT, h⟩ := Filter.mem_prod_iff.1 hA
  obtain ⟨N, hN, hN', c⟩ := hF S hS
  obtain ⟨N₁, hN₁, hN₁', c₁⟩ := hG T hT
  exact ⟨_, (prod_mono hN hN₁).trans h, prod_mem_prod hN' hN₁', c.prod c₁⟩

private lemma CB.nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) : CB (𝓝 x) := fun A hA ↦ by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨_, h, Metric.ball_mem_nhds x hr, cell_ball x hr⟩

private lemma CB.im_atTop : CB (atTop.comap Complex.im) := fun A hA ↦ by
  obtain ⟨S, hS, h⟩ := hA
  obtain ⟨c, hc⟩ := Filter.mem_atTop_sets.1 hS
  refine ⟨_, fun z hz ↦ h (hc _ (le_of_lt hz)), ⟨Ioi c, Ioi_mem_atTop c, subset_rfl⟩, cell_upper c⟩

end Cells

namespace SC

variable {V : Type} [TopologicalSpace V] {I : SC (ℂ × V)}

/-- All cohomology sheaves are locally constant near `y`. -/
private def LCat {Y : Type} [TopologicalSpace Y] (I : SC Y) (y : Y) : Prop :=
  ∀ n, I.LC n (𝓝 y) 𝓝

private lemma cut {D₁ D₂ : Set ℂ} (h₁ : IsOpen D₁) (h₂ : Cell D₂) (h₁₂ : Cell (D₁ ∩ D₂)) {N : Set V}
    (hN : Cell N) (h : ∀ z ∈ D₂, ∀ v ∈ N, I.LCat (z, v)) (n : ℕ) :
    I.Iso n (𝓟 ((D₁ ∪ D₂) ×ˢ N)) (𝓟 (D₁ ×ˢ N)) := by
  rw [union_prod, ← sup_principal]
  have hI : 𝓟 (D₁ ×ˢ N) ⊓ 𝓟 (D₂ ×ˢ N) = 𝓟 ((D₁ ∩ D₂) ×ˢ N) := by
    rw [inf_principal, prod_inter_prod, inter_self]
  refine Iso.excision (.principal (h₁.prod hN.1)) (.principal (h₂.prod hN).1) (fun n ↦ ?_) n
  rw [hI]
  obtain ⟨p, hp⟩ := (h₁₂.prod hN).nonempty
  refine Iso.of_trans (H := 𝓝 p) (cell_iso (h₂.prod hN) (fun n y hy ↦ h _ hy.1 _ hy.2 n) n p
    ⟨hp.1.2, hp.2⟩) (cell_iso (h₁₂.prod hN) (fun n y hy ↦ h _ hy.1.2 _ hy.2 n) n p hp) ?_
  exact principal_mono.2 (prod_mono_left inter_subset_right)

private lemma Iso.colim {Y : Type} [TopologicalSpace Y] {I : SC Y} {F G : Filter Y} (hle : G ≤ F)
    (h : ∀ A ∈ G, ∀ C ∈ F, ∃ U W, W ∈ F ∧ W ⊆ C ∧ U ∈ G ∧ U ⊆ A ∧ ∀ n, I.Iso n (𝓟 W) (𝓟 U))
    (n : ℕ) : I.Iso n F G := by
  refine ⟨hle, ?_, fun s hs ↦ ?_⟩
  · rintro s ⟨hs, hs'⟩
    obtain ⟨v, hv, t, rfl⟩ := mem_B.1 hs'
    obtain ⟨U, W, hW, hWC, hU, hUA, h⟩ := h _ (mem_V.1 hv) _ (mem_V.1 (mem_Z.1 hs))
    refine B_mono _ (le_principal_iff.2 hW) ((h n).2.1 ⟨?_, ?_⟩)
    · exact mem_principal.2 hWC
    · exact add_mem (V_le_B _ _ (mem_principal.2 hUA)) (d_mem_B _ _ _)
  · obtain ⟨U, W, hW, -, hU, hUA, h⟩ := h _ (mem_V.1 (mem_Z.1 hs)) univ univ_mem
    have := (h n).2.2 (show s ∈ I.Z n (𝓟 U) from mem_principal.2 hUA)
    have hle : I.Z n (𝓟 W) ⊔ I.B n (𝓟 U) ≤ I.Z n F ⊔ I.B n G :=
      sup_le_sup (Z_mono _ (le_principal_iff.2 hW)) (B_mono _ (le_principal_iff.2 hU))
    exact hle this

private lemma isOpen_rect (a b c d : ℝ) : IsOpen (Rect a b c d) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma shrink {G : Filter V} (hG : CB G) {a b c d : ℝ} {ρ : ℂ} (hρ : ρ ∈ Rect a b c d)
    (H : ∀ O ∈ 𝓝 ρ, ∀ᶠ v in G, ∀ z ∈ Rect a b c d, z ∉ O → I.LCat (z, v)) (n : ℕ) :
    I.Iso n (𝓟 (Rect a b c d) ×ˢ G) (𝓝 ρ ×ˢ G) := by
  refine Iso.colim (Filter.prod_mono_left _ (le_principal_iff.2 ((isOpen_rect _ _ _ _).mem_nhds
      hρ)))
    (fun A hA C hC ↦ ?_) n
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.1 hA
  obtain ⟨S', hS', T', hT', hST'⟩ := Filter.mem_prod_iff.1 hC
  obtain ⟨a₁, b₁, c₁, d₁, h₁, h₁'⟩ := rect_basis hS
  obtain ⟨a', ha, ha'⟩ := exists_between (max_lt hρ.1.1 h₁.1.1)
  obtain ⟨b', hb', hb⟩ := exists_between (lt_min hρ.1.2 h₁.1.2)
  obtain ⟨c', hc, hc'⟩ := exists_between (max_lt hρ.2.1 h₁.2.1)
  obtain ⟨d', hd', hd⟩ := exists_between (lt_min hρ.2.2 h₁.2.2)
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between ha'
  obtain ⟨b₂, hb₂, hb₂'⟩ := exists_between hb'
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between hc'
  obtain ⟨d₂, hd₂, hd₂'⟩ := exists_between hd'
  rw [max_lt_iff] at ha hc
  rw [lt_min_iff] at hb hd
  obtain ⟨N, hNs, hN, cN⟩ := hG _ (inter_mem (inter_mem hT hT')
    (H (Rect a₂ b₂ c₂ d₂) ((isOpen_rect _ _ _ _).mem_nhds ⟨⟨ha₂', hb₂⟩, ⟨hc₂', hd₂⟩⟩)))
  have hL : ∀ z ∈ Rect a b c d, z ∉ Rect a₂ b₂ c₂ d₂ → ∀ v ∈ N, I.LCat (z, v) :=
    fun z hz hz' v hv ↦ (hNs hv).2 z hz hz'
  have hU : Rect a' b' c' d' ⊆ S := fun z hz ↦
    h₁' ⟨⟨ha.2.trans hz.1.1, hz.1.2.trans hb.2⟩, ⟨hc.2.trans hz.2.1, hz.2.2.trans hd.2⟩⟩
  refine ⟨Rect a' b' c' d' ×ˢ N, Rect a b c d ×ˢ N, prod_mem_prod (mem_principal_self _) hN,
    (prod_mono (mem_principal.1 hS') fun v hv ↦ (hNs hv).1.2).trans hST',
    prod_mem_prod ((isOpen_rect _ _ _ _).mem_nhds ⟨⟨ha', hb'⟩, ⟨hc', hd'⟩⟩) hN,
    (prod_mono hU fun v hv ↦ (hNs hv).1.1).trans hST, fun n ↦ ?_⟩
  have h₁ : I.Iso n (𝓟 (Rect a b c d ×ˢ N)) (𝓟 (Rect a' b c d ×ˢ N)) := by
    have e : Rect a b c d = Rect a' b c d ∪ Rect a a₂ c d := by
      ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
    have e' : Rect a' b c d ∩ Rect a a₂ c d = Rect a' a₂ c d := by
      ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
    rw [e]
    refine cut (isOpen_rect _ _ _ _) (cell_rect (by linarith) (by linarith))
      (e' ▸ cell_rect ha₂ (by linarith)) cN (fun z hz ↦ hL z ?_ ?_) n
    · exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
    · exact fun h ↦ absurd h.1.1 (not_lt.2 hz.1.2.le)
  have h₂ : I.Iso n (𝓟 (Rect a' b c d ×ˢ N)) (𝓟 (Rect a' b' c d ×ˢ N)) := by
    have e : Rect a' b c d = Rect a' b' c d ∪ Rect b₂ b c d := by
      ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
    have e' : Rect a' b' c d ∩ Rect b₂ b c d = Rect b₂ b' c d := by
      ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
    rw [e]
    refine cut (isOpen_rect _ _ _ _) (cell_rect (by linarith) (by linarith))
      (e' ▸ cell_rect hb₂' (by linarith)) cN (fun z hz ↦ hL z ?_ ?_) n
    · exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
    · exact fun h ↦ absurd h.1.2 (not_lt.2 hz.1.1.le)
  have h₃ : I.Iso n (𝓟 (Rect a' b' c d ×ˢ N)) (𝓟 (Rect a' b' c' d ×ˢ N)) := by
    have e : Rect a' b' c d = Rect a' b' c' d ∪ Rect a' b' c c₂ := by
      ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
    have e' : Rect a' b' c' d ∩ Rect a' b' c c₂ = Rect a' b' c' c₂ := by
      ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
    rw [e]
    refine cut (isOpen_rect _ _ _ _) (cell_rect (by linarith) (by linarith))
      (e' ▸ cell_rect (by linarith) hc₂) cN (fun z hz ↦ hL z ?_ ?_) n
    · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
    · exact fun h ↦ absurd h.2.1 (not_lt.2 hz.2.2.le)
  have h₄ : I.Iso n (𝓟 (Rect a' b' c' d ×ˢ N)) (𝓟 (Rect a' b' c' d' ×ˢ N)) := by
    have e : Rect a' b' c' d = Rect a' b' c' d' ∪ Rect a' b' d₂ d := by
      ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
    have e' : Rect a' b' c' d' ∩ Rect a' b' d₂ d = Rect a' b' d₂ d' := by
      ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
    rw [e]
    refine cut (isOpen_rect _ _ _ _) (cell_rect (by linarith) (by linarith))
      (e' ▸ cell_rect (by linarith) hd₂') cN (fun z hz ↦ hL z ?_ ?_) n
    · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    · exact fun h ↦ absurd h.2.2 (not_lt.2 hz.2.1.le)
  exact ((h₁.trans h₂).trans h₃).trans h₄

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {Y : Type} [TopologicalSpace Y] {I : SC Y}

/-- Under `I.LC n (𝓝 p) 𝓝`, a filter `F` with `I.Iso n F (𝓝 p)` satisfies `I.LC n l (fun _ ↦ F)`
for the constant family at `F`. -/
private lemma lc_const {X : Type} {l : Filter X} {n : ℕ} {F : Filter Y} {p : Y}
    (hp : I.LC n (𝓝 p) 𝓝) (h : I.Iso n F (𝓝 p)) : I.LC n l (fun _ ↦ F) := by
  have h₀ : I.LC n (pure p) (fun _ ↦ 𝓝 p) := by
    obtain ⟨M, hM, h'⟩ := hp
    exact ⟨M, hM, Filter.eventually_pure.2 (Filter.eventually_pure.1 (h'.filter_mono
      (pure_le_nhds p)))⟩
  have h₁ : I.LC n (pure p) (fun _ ↦ F) :=
    LC.iso' le_rfl h₀ (fun A hA ↦ Filter.eventually_pure.2 hA)
      (fun A hA ↦ Filter.eventually_pure.2 hA) (Filter.eventually_pure.2 h)
  obtain ⟨M, hM, h'⟩ := h₁
  exact ⟨M, hM, .of_forall fun _ ↦ Filter.eventually_pure.1 h'⟩

end SC

/-- Neighbourhoods of `+i∞` in the logarithmic coordinate. -/
private lemma ioo_eq : ioo = atTop.comap Complex.im := rfl

variable {n : ℕ}

/-- The family of filters computing nearby cycles at the points of `ℂⁿ`. -/
private noncomputable def Psi (x : Fin n → ℂ) : Filter (Mn n) := 𝓝 x ×ˢ ioo

private lemma cb_psi (x : Fin n → ℂ) : CB (Psi x) := (CB.nhds x).prod CB.im_atTop

private lemma cell_box (x : Fin n → ℂ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Cell (Metric.ball x r ×ˢ {z : ℂ | c < z.im}) :=
  (cell_ball x hr).prod (cell_upper c)

private lemma box_mem_psi {x₀ x : Fin n → ℂ} {r : ℝ} (hx : x ∈ Metric.ball x₀ r) (c : ℝ) :
    Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im} ∈ Psi x :=
  prod_mem_prod (Metric.isOpen_ball.mem_nhds hx) ⟨Ici (c + 1), Ici_mem_atTop _,
    fun z hz ↦ show c < z.im by have : c + 1 ≤ z.im := hz; linarith⟩

namespace SC

variable {I : SC (Mn n)}

/-- Nested cells `U ⊆ O` on which the cohomology is locally constant on `O` have isomorphic
cohomology. -/
private lemma cell_cell_iso {O U : Set (Mn n)} (hO : Cell O) (hU : Cell U) (hUO : U ⊆ O)
    (h : ∀ y ∈ O, I.LCat y) (k : ℕ) : I.Iso k (𝓟 O) (𝓟 U) := by
  obtain ⟨p, hp⟩ := hU.nonempty
  exact Iso.of_trans (cell_iso hO (fun k y hy ↦ h y hy k) k p (hUO hp))
    (cell_iso hU (fun k y hy ↦ h y (hUO hy) k) k p hp) (principal_mono.2 hUO)

/-- Box lemma: local constancy on a box near `+i∞` makes the nearby cohomology locally
constant of finite rank. -/
private theorem box {x₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) {c : ℝ}
    (h : ∀ y ∈ Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im}, I.LCat y) (k : ℕ) :
    I.LC k (𝓝 x₀) Psi := by
  set O := Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im}
  have hO : Cell O := cell_box x₀ hr c
  have hiso : ∀ x ∈ Metric.ball x₀ r, ∀ k, I.Iso k (𝓟 O) (Psi x) := by
    intro x hx k
    refine Iso.colim (le_principal_iff.2 (box_mem_psi hx c)) (fun A hA C hC ↦ ?_) k
    obtain ⟨U, hUA, hU, cU⟩ := cb_psi x _ (inter_mem hA (box_mem_psi hx c))
    exact ⟨U, O, mem_principal_self O, mem_principal.1 hC, hU, hUA.trans inter_subset_left,
      cell_cell_iso hO cU (hUA.trans inter_subset_right) h⟩
  obtain ⟨p, hp⟩ := hO.nonempty
  have hc : I.LC k (𝓝 x₀) (fun _ ↦ 𝓟 O) :=
    lc_const (h p hp k) (cell_iso hO (fun k y hy ↦ h y hy k) k p hp)
  exact hc.iso (eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    fun x hx ↦ hiso x hx k)

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology CategoryTheory Opposite TopologicalSpace

namespace NearbyCyclesConstructibility

namespace Sh

variable {Z : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℚ) Z)

/-- Global sections. -/
private abbrev G : Type := F.obj.obj (op ⊤)

/-- Restriction of global sections. -/
private def res (V : Opens Z) : G F →ₗ[ℚ] F.obj.obj (op V) := (F.obj.map (homOfLE le_top).op).hom

/-- The set of points near which a global section vanishes. -/
private def van (s : G F) : Set Z := {x | ∃ V : Opens Z, x ∈ V ∧ res F V s = 0}

variable {F}

private lemma res_res {V W : Opens Z} (h : W ≤ V) (s : G F) :
    F.obj.map (homOfLE h).op (res F V s) = res F W s := by
  simp only [res]
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

private lemma res_mono {V W : Opens Z} (h : W ≤ V) {s : G F} (hs : res F V s = 0) : res F W s = 0
    := by
  rw [← res_res h, hs, map_zero]

private lemma isOpen_van (s : G F) : IsOpen (van F s) := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨V, hx, hV⟩ ↦ ⟨V, fun y hy ↦ ⟨V, hy, hV⟩, V.2, hx⟩

private lemma res_eq_zero {V : Opens Z} {s : G F} (h : (V : Set Z) ⊆ van F s) : res F V s = 0 := by
  choose W hW hW' using fun x : V ↦ h x.2
  refine F.eq_of_locally_eq' (fun x ↦ W x ⊓ V) V (fun _ ↦ homOfLE inf_le_right)
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hW _, hx⟩) _ _ fun x ↦ ?_
  rw [res_res, map_zero]
  exact res_mono inf_le_left (hW' x)

private lemma subset_van {V : Opens Z} {s : G F} (h : res F V s = 0) : (V : Set Z) ⊆ van F s :=
  fun _ hx ↦ ⟨V, hx, h⟩

/-- Two sections which agree on the overlap glue. -/
private lemma exists_glue {U V : Opens Z} (s : F.obj.obj (op U)) (t : F.obj.obj (op V))
    (h : F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s =
      F.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t) :
    ∃ r : F.obj.obj (op (U ⊔ V)),
      F.obj.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op r = s ∧
        F.obj.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op r = t := by
  let W : Bool → Opens Z := fun b ↦ cond b U V
  let sf : ∀ b, F.obj.obj (op (W b)) := fun b ↦ match b with
    | true => s
    | false => t
  have hle : ∀ b, W b ≤ U ⊔ V := by
    rintro (_ | _)
    exacts [le_sup_right, le_sup_left]
  have mm : ∀ {A B C : Opens Z} (a : op A ⟶ op B) (b : op B ⟶ op C) (c : op A ⟶ op C)
      (x : F.obj.obj (op A)), F.obj.map b (F.obj.map a x) = F.obj.map c x := by
    intro A B C a b c x
    rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
    rfl
  obtain ⟨r, hr, -⟩ := F.existsUnique_gluing' W (U ⊔ V) (fun b ↦ homOfLE (hle b))
    (sup_le (le_iSup W true) (le_iSup W false)) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · have h' := congrArg (F.obj.map (homOfLE (le_inf inf_le_right inf_le_left :
          V ⊓ U ≤ U ⊓ V)).op) h
        rw [mm, mm] at h'
        exact h'.symm
      · exact h
      · rfl)
  exact ⟨r, hr true, hr false⟩

variable [F.IsFlasque]

private lemma exists_ext {V : Opens Z} (x : F.obj.obj (op V)) : ∃ t : G F, res F V t = x :=
  (ModuleCat.epi_iff_surjective _).mp (TopCat.Presheaf.IsFlasque.epi (F := F.obj) (homOfLE
      le_top).op) x

private lemma glue (s : G F) {A B : Opens Z} (h : res F (A ⊓ B) s = 0) :
    ∃ t : G F, res F A (s - t) = 0 ∧ res F B t = 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_glue (F := F) (res F A s) 0 (by rw [res_res, map_zero, h])
  obtain ⟨t, rfl⟩ := exists_ext r
  refine ⟨t, ?_, ?_⟩
  · rw [map_sub, ← res_res (le_sup_left : A ≤ A ⊔ B) t, hr, sub_self]
  · rw [← res_res (le_sup_right : B ≤ A ⊔ B) t, hr']

private lemma lim (O : ℕ → Opens Z) (hO : Monotone O) (s : ℕ → G F)
    (h : ∀ j, res F (O j) (s (j + 1) - s j) = 0) :
    ∃ t : G F, ∀ j, res F (O j) (t - s j) = 0 := by
  have key : ∀ i j, i ≤ j → res F (O i) (s j) = res F (O i) (s i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact res_mono (hO hij) (h j)
  obtain ⟨r, hr, -⟩ := F.existsUnique_gluing' O (⨆ j, O j) (fun j ↦ homOfLE (le_iSup O j))
    le_rfl (fun j ↦ res F (O j) (s j)) (by
      intro i j
      change F.obj.map (homOfLE inf_le_left).op (res F (O i) (s i)) =
        F.obj.map (homOfLE inf_le_right).op (res F (O j) (s j))
      rw [res_res, res_res]
      rcases le_total i j with hij | hij
      · rw [← res_res (inf_le_left : O i ⊓ O j ≤ O i) (s j), key i j hij, res_res]
      · rw [← res_res (inf_le_right : O i ⊓ O j ≤ O j) (s i), key j i hij, res_res])
  obtain ⟨t, rfl⟩ := exists_ext r
  refine ⟨t, fun j ↦ ?_⟩
  rw [map_sub, ← res_res (le_iSup O j) t]
  rw [hr j, sub_self]

end Sh

end NearbyCyclesConstructibility

end

section

open Set Filter Topology CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace NearbyCyclesConstructibility

namespace Sh

variable {Z : TopCat.{0}} (C : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) Z) ℤ) (m : ℤ)

/-- The differential on global sections. -/
private def dG (n : ℕ) : G (C.X (m + n)) →ₗ[ℚ] G (C.X (m + ((n + 1 : ℕ) : ℤ))) :=
  ((C.d (m + n) (m + ((n + 1 : ℕ) : ℤ))).hom.app (op ⊤)).hom

private lemma res_dG (n : ℕ) (V : Opens Z) (s : G (C.X (m + n))) :
    res _ V (dG C m n s) = (C.d (m + n) (m + ((n + 1 : ℕ) : ℤ))).hom.app (op V) (res _ V s) :=
  (NatTrans.naturality_apply (C.d (m + n) (m + ((n + 1 : ℕ) : ℤ))).hom
    (homOfLE (le_top : V ≤ ⊤)).op s).symm

private lemma dG_dG (n : ℕ) (s : G (C.X (m + n))) : dG C m (n + 1) (dG C m n s) = 0 := by
  have h := C.d_comp_d (m + n) (m + ((n + 1 : ℕ) : ℤ)) (m + ((n + 1 + 1 : ℕ) : ℤ))
  have h' := congrArg (fun f ↦ f.hom.app (op ⊤) s) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h'
  exact h'

/-- Sections of a zero sheaf vanish. -/
private lemma eq_zero_of_isZero {F : TopCat.Sheaf (ModuleCat.{0} ℚ) Z} (hF : IsZero F) (s : G F) :
    s = 0 := by
  have h := congrArg (fun f : F ⟶ F ↦ f.hom.app (op ⊤) s) (hF.eq_of_src (𝟙 F) 0)
  simpa using h

variable [hf : ∀ i, (C.X i).IsFlasque]

/-- A bounded below complex of flasque sheaves as a supported complex. -/
private noncomputable def toSC (hm : IsZero (C.X m)) : SC Z where
  S n := G (C.X (m + n))
  d := dG C m
  dd := dG_dG C m
  bot s := eq_zero_of_isZero (by simpa using hm) s
  van s := van _ s
  van_open s := isOpen_van s
  van_zero n := eq_univ_of_forall fun x ↦ ⟨⊤, trivial, map_zero _⟩
  van_add s t := fun x ⟨⟨V, hx, hV⟩, ⟨W, hy, hW⟩⟩ ↦ ⟨V ⊓ W, ⟨hx, hy⟩, by
    rw [map_add, res_mono inf_le_left hV, res_mono inf_le_right hW, add_zero]⟩
  van_smul c s := fun x ⟨V, hx, hV⟩ ↦ ⟨V, hx, by rw [map_smul, hV, smul_zero]⟩
  van_d s := fun x ⟨V, hx, hV⟩ ↦ ⟨V, hx, by rw [res_dG, hV, map_zero]⟩
  glue s A B hA hB h := by
    obtain ⟨t, h₁, h₂⟩ := glue s (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (res_eq_zero h)
    exact ⟨t, subset_van h₁, subset_van h₂⟩
  lim O hO hm s h := by
    obtain ⟨t, ht⟩ := lim (fun j ↦ ⟨O j, hO j⟩) (fun i j hij ↦ hm hij) s
      fun j ↦ res_eq_zero (h j)
    exact ⟨t, fun j ↦ subset_van (ht j)⟩

end Sh

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {A V : Type} [TopologicalSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {I : SC (A × V)}

/-- Two nested cells with locally constant cohomology have the same cohomology. -/
private lemma cell_cell_iso' {Y : Type} [TopologicalSpace Y] {J : SC Y} {O U : Set Y} (hO : Cell O)
    (hU : Cell U) (hUO : U ⊆ O) (h : ∀ y ∈ O, J.LCat y) (k : ℕ) : J.Iso k (𝓟 O) (𝓟 U) := by
  obtain ⟨p, hp⟩ := hU.nonempty
  exact Iso.of_trans (cell_iso hO (fun k y hy ↦ h y hy k) k p (hUO hp))
    (cell_iso hU (fun k y hy ↦ h y (hUO hy) k) k p hp) (principal_mono.2 hUO)

/-- Tube lemma: if the cohomology is locally constant on `D × B(v₀, r)` for a cell `D`, then
the cohomology near `D × {v}` is locally constant of finite rank in `v` near `v₀`. -/
private theorem tube {D : Set A} (hD : Cell D) {v₀ : V} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ D ×ˢ Metric.ball v₀ r, I.LCat y) (k : ℕ) :
    I.LC k (𝓝 v₀) (fun v ↦ 𝓟 D ×ˢ 𝓝 v) := by
  set O := D ×ˢ Metric.ball v₀ r
  have hO : Cell O := hD.prod (cell_ball v₀ hr)
  have hmem : ∀ v ∈ Metric.ball v₀ r, O ∈ 𝓟 D ×ˢ 𝓝 v := fun v hv ↦
    prod_mem_prod (mem_principal_self D) (Metric.isOpen_ball.mem_nhds hv)
  have hiso : ∀ v ∈ Metric.ball v₀ r, I.Iso k (𝓟 O) (𝓟 D ×ˢ 𝓝 v) := by
    intro v hv
    refine Iso.colim (le_principal_iff.2 (hmem v hv)) (fun S hS C hC ↦ ?_) k
    obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Filter.mem_prod_iff.1 (inter_mem hS (hmem v hv))
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.1 hS₂
    have hU : Cell (D ×ˢ Metric.ball v ρ) := hD.prod (cell_ball v hρ)
    have hUS : D ×ˢ Metric.ball v ρ ⊆ S ∩ O :=
      (prod_mono (mem_principal.1 hS₁) hρ').trans hS₁₂
    exact ⟨D ×ˢ Metric.ball v ρ, O, mem_principal_self O, mem_principal.1 hC,
      prod_mem_prod (mem_principal_self D) (Metric.ball_mem_nhds v hρ),
      hUS.trans inter_subset_left,
      cell_cell_iso' hO hU (hUS.trans inter_subset_right) h⟩
  obtain ⟨p, hp⟩ := hO.nonempty
  have hc : I.LC k (𝓝 v₀) (fun _ ↦ 𝓟 O) :=
    lc_const (h p hp k) (cell_iso hO (fun k y hy ↦ h y hy k) k p hp)
  exact hc.iso (eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    fun v hv ↦ hiso v hv)

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {A V : Type} [TopologicalSpace A] [TopologicalSpace V]

omit [TopologicalSpace A] [TopologicalSpace V] in
private lemma comap_snd_inf (D : Set A) (F : Filter V) :
    F.comap Prod.snd ⊓ 𝓟 (D ×ˢ (univ : Set V)) = 𝓟 D ×ˢ F := by
  rw [Filter.prod_eq_inf, comap_principal, prod_univ, inf_comm]

private lemma openB_prod_principal {D : Set A} (hD : IsOpen D) {F : Filter V} (hF : OpenB F) :
    OpenB (𝓟 D ×ˢ F) :=
  (OpenB.principal hD).prod hF

variable {m : ℕ} {I : SC (ℂ × Mn m)}

/-- Pushing forward along the last coordinates of a tube `D × (ℂᵐ × ℂ)`. -/
private noncomputable def tubePush (I : SC (ℂ × Mn m)) {D : Set ℂ} (hD : IsOpen D) : SC (Mn m) :=
  I.push (D ×ˢ univ) (hD.prod isOpen_univ) Prod.snd continuous_snd.continuousOn

private lemma psi_openB (x : Fin m → ℂ) : OpenB (Psi x) := (cb_psi x).openB

/-- Nearby cohomology of the direct image along a tube is the nearby cohomology over the tube. -/
private lemma tubePush_LC {D : Set ℂ} (hD : IsOpen D) {X : Type} {l : Filter X}
    {F : X → Filter (Mn m)} (hF : ∀ x, OpenB (F x)) (k : ℕ) :
    (tubePush I hD).LC k l F ↔ I.LC k l (fun x ↦ 𝓟 D ×ˢ F x) := by
  rw [tubePush, push_LC _ _ _ hF]
  simp only [comap_snd_inf]

/-- Root case: along a curve `x' ↦ ρ x'` of points of the tube near which there is no other
singular point, the nearby cohomology of `I` is that of its direct image along the tube. -/
private theorem root_case {D : Set ℂ} (hD : IsOpen D) {X : Type} {l : Filter X}
    {x' : X → Fin m → ℂ} {ρ : X → ℂ}
    (H : ∀ᶠ x in l, ∀ k, I.Iso k (𝓟 D ×ˢ Psi (x' x)) (𝓝 (ρ x) ×ˢ Psi (x' x))) (k : ℕ)
    (hP : (tubePush I hD).LC k l (fun x ↦ Psi (x' x))) :
    I.LC k l (fun x ↦ 𝓝 (ρ x) ×ˢ Psi (x' x)) := by
  rw [tubePush_LC hD (fun x ↦ psi_openB (x' x))] at hP
  exact hP.iso (H.mono fun x hx ↦ hx k)

/-- The hypothesis of `root_case` from the shrink lemma. -/
private theorem root_case_iso {a b c d : ℝ} {x' : Fin m → ℂ} {ρ : ℂ} (hρ : ρ ∈ Rect a b c d)
    (H : ∀ O ∈ 𝓝 ρ, ∀ᶠ v in Psi x', ∀ z ∈ Rect a b c d, z ∉ O → I.LCat (z, v)) (k : ℕ) :
    I.Iso k (𝓟 (Rect a b c d) ×ˢ Psi x') (𝓝 ρ ×ˢ Psi x') :=
  shrink (cb_psi x') hρ H k

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma opF_tube (D : Set ℂ) {l : Filter V} {v₀ : V} (hl : l ≤ 𝓝 v₀) :
    OpF l v₀ (fun v ↦ 𝓟 D ×ˢ 𝓝 v) := by
  intro S hS
  obtain ⟨T₁, hT₁, T₂, hT₂, h⟩ := Filter.mem_prod_iff.1 hS
  filter_upwards [hl (eventually_mem_nhds_iff.2 hT₂)] with v hv
  exact mem_of_superset (prod_mem_prod hT₁ hv) h

/-- Mayer–Vietoris for tubes: if the nearby cohomology over `D₁` and over `D₂` is locally
constant of finite rank along `l`, and there are no singular points over the cell `D₁ ∩ D₂` near
`v₀`, then the nearby cohomology over `D₁ ∪ D₂` is locally constant of finite rank. -/
private theorem tube_mv {D₁ D₂ : Set ℂ} (h₁ : IsOpen D₁) (h₂ : IsOpen D₂) (h₁₂ : Cell (D₁ ∩ D₂))
    {l : Filter V} {v₀ : V} (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ y ∈ (D₁ ∩ D₂) ×ˢ Metric.ball v₀ r, I.LCat y)
    (hD₁ : ∀ k, I.LC k l (fun v ↦ 𝓟 D₁ ×ˢ 𝓝 v)) (hD₂ : ∀ k, I.LC k l (fun v ↦ 𝓟 D₂ ×ˢ 𝓝 v))
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (D₁ ∪ D₂) ×ˢ 𝓝 v) := by
  have e₁ : ∀ v : V, 𝓟 (D₁ ∪ D₂) ×ˢ 𝓝 v = 𝓟 D₁ ×ˢ 𝓝 v ⊔ 𝓟 D₂ ×ˢ 𝓝 v := fun v ↦ by
    rw [← sup_principal, Filter.sup_prod]
  have e₂ : ∀ v : V, 𝓟 D₁ ×ˢ 𝓝 v ⊓ 𝓟 D₂ ×ˢ 𝓝 v = 𝓟 (D₁ ∩ D₂) ×ˢ 𝓝 v := fun v ↦ by
    rw [Filter.prod_inf_prod, inf_principal, inf_idem]
  simp only [e₁]
  refine LC.mv hl (fun v ↦ openB_prod_principal h₁ (OpenB.nhds v))
    (fun v ↦ openB_prod_principal h₂ (OpenB.nhds v)) (opF_tube D₁ hl') (opF_tube D₂ hl')
    hD₁ hD₂ (fun k ↦ ?_) k
  simp only [e₂]
  exact (tube h₁₂ hr hreg k).mono hl'

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

/-- One singular curve: if near each `v` the only singular points over the rectangle are near
`(r v, v)`, then the nearby cohomology over the rectangle is that along the curve. -/
private theorem tube_one_root {a b c d : ℝ} {l : Filter V} {v₀ : V} (hl : pure v₀ ≤ l)
    {r : V → ℂ} (hr : Tendsto (fun v ↦ (r v, v)) l (𝓝 (r v₀, v₀)))
    (hin : ∀ᶠ v in l, r v ∈ Rect a b c d)
    (hloc : ∀ᶠ v in l, ∀ O ∈ 𝓝 (r v), ∀ᶠ w in 𝓝 v, ∀ z ∈ Rect a b c d, z ∉ O → I.LCat (z, w))
    (hcurve : ∀ k, I.LC k l (fun v ↦ 𝓝 (r v, v))) (hl' : l ≤ 𝓝 v₀) (k : ℕ) :
    I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  refine LC.iso' hl (hcurve k) (opF_tube _ hl') (fun A hA ↦ ?_) ?_
  · exact hr.eventually (eventually_mem_nhds_iff.2 hA)
  · filter_upwards [hin, hloc] with v hv hv'
    rw [nhds_prod_eq]
    exact shrink (CB.nhds v) hv hv' k

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

/-- Closed rectangles. -/
private def CR (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}

private lemma isClosed_CR (a b c d : ℝ) : IsClosed (CR a b c d) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

private lemma rect_subset_CR (a b c d : ℝ) : Rect a b c d ⊆ CR a b c d :=
  fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

/-- A real number in an open interval avoiding a finite set, with a margin. -/
private lemma exists_gap {T : Set ℝ} (hT : T.Finite) {α β : ℝ} (h : α < β) :
    ∃ c δ, α < c ∧ c < β ∧ 0 < δ ∧ ∀ t ∈ T, t ∉ Icc (c - δ) (c + δ) := by
  obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := ((Set.Ioo_infinite h).sdiff hT).nonempty
  have hpos : ∀ t ∈ T, 0 < |t - c| := fun t ht ↦ abs_pos.2 (sub_ne_zero.2 fun e ↦ hc (e ▸ ht))
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t ∈ T, δ < |t - c| := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨t₀, ht₀, hmin⟩ := hT.toFinset.exists_min_image (fun t ↦ |t - c|)
      (by simpa using hne)
    rw [Set.Finite.mem_toFinset] at ht₀
    refine ⟨|t₀ - c| / 2, half_pos (hpos t₀ ht₀), fun t ht ↦ ?_⟩
    have := hpos t₀ ht₀
    have := hmin t (by simpa using ht)
    linarith
  refine ⟨c, δ, hc₁, hc₂, hδ, fun t ht hmem ↦ ?_⟩
  have := hδ' t ht
  have : |t - c| ≤ δ := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  linarith

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)} {ι : Type} [Finite ι] (r : ι → V → ℂ) {l : Filter V} {v₀ : V}
  {D0 : Set ℂ}

/-- The singular points near `v₀` lie near the roots at `v₀`. -/
private def Glob (I : SC (ℂ × V)) (r : ι → V → ℂ) (v₀ : V) (D0 : Set ℂ) : Prop :=
  ∀ O ∈ 𝓝ˢ (range fun i ↦ r i v₀), ∀ᶠ w in 𝓝 v₀, ∀ z ∈ D0, z ∉ O → I.LCat (z, w)

/-- Rectangles in `D0` with no root at `v₀` on their boundary. -/
private def Good (r : ι → V → ℂ) (v₀ : V) (D0 : Set ℂ) (a b c d : ℝ) : Prop :=
  a < b ∧ c < d ∧ Rect a b c d ⊆ D0 ∧ ∀ i, r i v₀ ∈ Rect a b c d ∨ r i v₀ ∉ CR a b c d

/-- Number of roots at `v₀` in a rectangle. -/
private noncomputable def cnt (r : ι → V → ℂ) (v₀ : V) (a b c d : ℝ) : ℕ :=
  {i | r i v₀ ∈ Rect a b c d}.ncard

variable {r}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι] in
private lemma reg_of_avoid (hglob : Glob I r v₀ D0) {a b c d : ℝ} (hD : Rect a b c d ⊆ D0)
    (h : ∀ i, r i v₀ ∉ CR a b c d) : ∃ ε > 0, ∀ y ∈ Rect a b c d ×ˢ Metric.ball v₀ ε, I.LCat y := by
  have hO : (CR a b c d)ᶜ ∈ 𝓝ˢ (range fun i ↦ r i v₀) :=
    (isClosed_CR a b c d).isOpen_compl.mem_nhdsSet.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 (hglob _ hO)
  exact ⟨ε, hε, fun y hy ↦ h' hy.2 y.1 (hD hy.1) fun h'' ↦ h'' (rect_subset_CR _ _ _ _ hy.1)⟩

/-- Splitting a rectangle along a vertical strip free of roots. -/
private lemma split_re (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀) (hglob : Glob I r v₀ D0) {N : ℕ}
    (ih : ∀ a b c d, Good r v₀ D0 a b c d → cnt r v₀ a b c d ≤ N →
      ∀ k, I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v))
    {a b c d : ℝ} (hg : Good r v₀ D0 a b c d) (hN : cnt r v₀ a b c d ≤ N + 1) {p q : ι}
    (hp : r p v₀ ∈ Rect a b c d) (hq : r q v₀ ∈ Rect a b c d) (hpq : (r p v₀).re < (r q v₀).re)
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨hab, hcd, hD, hb⟩ := hg
  obtain ⟨e, δ, he₁, he₂, hδ, hgap⟩ := exists_gap (Set.finite_range fun i ↦ (r i v₀).re) hpq
  have hpa := hp.1.1
  have hqb := hq.1.2
  set δ' := min δ (min ((e - a) / 2) ((b - e) / 2)) with hδ'
  have hδ'₀ : 0 < δ' := lt_min hδ (lt_min (by linarith) (by linarith))
  have hδ'₁ : δ' ≤ δ := min_le_left _ _
  have hδ'₂ : δ' ≤ (e - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'₃ : δ' ≤ (b - e) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have gap : ∀ i, (r i v₀).re < e - δ ∨ e + δ < (r i v₀).re := by
    intro i
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hgap _ ⟨i, rfl⟩ ⟨h.1, h.2⟩
  have hU : Rect a b c d = Rect a (e + δ') c d ∪ Rect (e - δ') b c d := by
    ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      rcases lt_or_ge z.re e with h | h
      · exact Or.inl ⟨⟨h₁, by linarith⟩, h₃⟩
      · exact Or.inr ⟨⟨by linarith, h₂⟩, h₃⟩
    · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
      · exact ⟨⟨h₁, by linarith⟩, h₃⟩
      · exact ⟨⟨by linarith, h₂⟩, h₃⟩
  have hI : Rect a (e + δ') c d ∩ Rect (e - δ') b c d = Rect (e - δ') (e + δ') c d := by
    ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨h₄, h₅⟩, h₆⟩⟩; exact ⟨⟨h₄, h₂⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨⟨by linarith, h₂⟩, h₃⟩, ⟨⟨h₁, by linarith⟩, h₃⟩⟩
  have hsub₁ : Rect a (e + δ') c d ⊆ Rect a b c d := fun z hz ↦
    ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  have hsub₂ : Rect (e - δ') b c d ⊆ Rect a b c d := fun z hz ↦
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have hin : ∀ i, r i v₀ ∈ CR a b c d → r i v₀ ∈ Rect a b c d := fun i h ↦
    (hb i).resolve_right fun h' ↦ h' h
  have hfin : {i | r i v₀ ∈ Rect a b c d}.Finite := Set.toFinite _
  -- the two halves
  have g₁ : Good r v₀ D0 a (e + δ') c d := by
    refine ⟨by linarith, hcd, hsub₁.trans hD, fun i ↦ ?_⟩
    by_cases h : r i v₀ ∈ CR a (e + δ') c d
    · have h' := hin i ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
      rcases gap i with g | g
      · exact Or.inl ⟨⟨h'.1.1, by linarith⟩, h'.2⟩
      · exact absurd h.1.2 (by linarith)
    · exact Or.inr h
  have g₂ : Good r v₀ D0 (e - δ') b c d := by
    refine ⟨by linarith, hcd, hsub₂.trans hD, fun i ↦ ?_⟩
    by_cases h : r i v₀ ∈ CR (e - δ') b c d
    · have h' := hin i ⟨⟨by linarith [h.1.1], h.1.2⟩, h.2⟩
      rcases gap i with g | g
      · exact absurd h.1.1 (by linarith)
      · exact Or.inl ⟨⟨by linarith, h'.1.2⟩, h'.2⟩
    · exact Or.inr h
  have c₁ : cnt r v₀ a (e + δ') c d ≤ N := by
    have : {i | r i v₀ ∈ Rect a (e + δ') c d} ⊂ {i | r i v₀ ∈ Rect a b c d} := by
      refine ⟨fun i hi ↦ hsub₁ hi, fun h ↦ ?_⟩
      have := (h hq).1.2
      rcases gap q with g | g <;> linarith
    have := Set.ncard_lt_ncard this hfin
    unfold cnt at hN ⊢
    omega
  have c₂ : cnt r v₀ (e - δ') b c d ≤ N := by
    have : {i | r i v₀ ∈ Rect (e - δ') b c d} ⊂ {i | r i v₀ ∈ Rect a b c d} := by
      refine ⟨fun i hi ↦ hsub₂ hi, fun h ↦ ?_⟩
      have := (h hp).1.1
      rcases gap p with g | g <;> linarith
    have := Set.ncard_lt_ncard this hfin
    unfold cnt at hN ⊢
    omega
  have hsub₃ : Rect (e - δ') (e + δ') c d ⊆ Rect a b c d := fun z hz ↦
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  obtain ⟨ε, hε, hreg⟩ := reg_of_avoid (a := e - δ') (b := e + δ') (c := c) (d := d) hglob
    (hsub₃.trans hD) (fun i h ↦ by
      rcases gap i with g | g
      · linarith [h.1.1]
      · linarith [h.1.2])
  rw [hU]
  refine tube_mv (isOpen_rect _ _ _ _) (isOpen_rect _ _ _ _)
    (hI ▸ cell_rect (by linarith) hcd) hl hl' hε (hI ▸ hreg) (ih _ _ _ _ g₁ c₁)
    (ih _ _ _ _ g₂ c₂) k

/-- Splitting a rectangle along a horizontal strip free of roots. -/
private lemma split_im (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀) (hglob : Glob I r v₀ D0) {N : ℕ}
    (ih : ∀ a b c d, Good r v₀ D0 a b c d → cnt r v₀ a b c d ≤ N →
      ∀ k, I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v))
    {a b c d : ℝ} (hg : Good r v₀ D0 a b c d) (hN : cnt r v₀ a b c d ≤ N + 1) {p q : ι}
    (hp : r p v₀ ∈ Rect a b c d) (hq : r q v₀ ∈ Rect a b c d) (hpq : (r p v₀).im < (r q v₀).im)
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨hab, hcd, hD, hb⟩ := hg
  obtain ⟨e, δ, he₁, he₂, hδ, hgap⟩ := exists_gap (Set.finite_range fun i ↦ (r i v₀).im) hpq
  have hpa := hp.2.1
  have hqb := hq.2.2
  set δ' := min δ (min ((e - c) / 2) ((d - e) / 2)) with hδ'
  have hδ'₀ : 0 < δ' := lt_min hδ (lt_min (by linarith) (by linarith))
  have hδ'₁ : δ' ≤ δ := min_le_left _ _
  have hδ'₂ : δ' ≤ (e - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'₃ : δ' ≤ (d - e) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have gap : ∀ i, (r i v₀).im < e - δ ∨ e + δ < (r i v₀).im := by
    intro i
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hgap _ ⟨i, rfl⟩ ⟨h.1, h.2⟩
  have hU : Rect a b c d = Rect a b c (e + δ') ∪ Rect a b (e - δ') d := by
    ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; constructor
    · rintro ⟨h₃, ⟨h₁, h₂⟩⟩
      rcases lt_or_ge z.im e with h | h
      · exact Or.inl ⟨h₃, ⟨h₁, by linarith⟩⟩
      · exact Or.inr ⟨h₃, ⟨by linarith, h₂⟩⟩
    · rintro (⟨h₃, ⟨h₁, h₂⟩⟩ | ⟨h₃, ⟨h₁, h₂⟩⟩)
      · exact ⟨h₃, ⟨h₁, by linarith⟩⟩
      · exact ⟨h₃, ⟨by linarith, h₂⟩⟩
  have hI : Rect a b c (e + δ') ∩ Rect a b (e - δ') d = Rect a b (e - δ') (e + δ') := by
    ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; constructor
    · rintro ⟨⟨h₃, ⟨h₁, h₂⟩⟩, ⟨h₆, ⟨h₄, h₅⟩⟩⟩; exact ⟨h₃, ⟨h₄, h₂⟩⟩
    · rintro ⟨h₃, ⟨h₁, h₂⟩⟩; exact ⟨⟨h₃, ⟨by linarith, h₂⟩⟩, ⟨h₃, ⟨h₁, by linarith⟩⟩⟩
  have hsub₁ : Rect a b c (e + δ') ⊆ Rect a b c d := fun z hz ↦
    ⟨hz.1, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hsub₂ : Rect a b (e - δ') d ⊆ Rect a b c d := fun z hz ↦
    ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hin : ∀ i, r i v₀ ∈ CR a b c d → r i v₀ ∈ Rect a b c d := fun i h ↦
    (hb i).resolve_right fun h' ↦ h' h
  have hfin : {i | r i v₀ ∈ Rect a b c d}.Finite := Set.toFinite _
  have g₁ : Good r v₀ D0 a b c (e + δ') := by
    refine ⟨hab, by linarith, hsub₁.trans hD, fun i ↦ ?_⟩
    by_cases h : r i v₀ ∈ CR a b c (e + δ')
    · have h' := hin i ⟨h.1, ⟨h.2.1, by linarith [h.2.2]⟩⟩
      rcases gap i with g | g
      · exact Or.inl ⟨h'.1, ⟨h'.2.1, by linarith⟩⟩
      · exact absurd h.2.2 (by linarith)
    · exact Or.inr h
  have g₂ : Good r v₀ D0 a b (e - δ') d := by
    refine ⟨hab, by linarith, hsub₂.trans hD, fun i ↦ ?_⟩
    by_cases h : r i v₀ ∈ CR a b (e - δ') d
    · have h' := hin i ⟨h.1, ⟨by linarith [h.2.1], h.2.2⟩⟩
      rcases gap i with g | g
      · exact absurd h.2.1 (by linarith)
      · exact Or.inl ⟨h'.1, ⟨by linarith, h'.2.2⟩⟩
    · exact Or.inr h
  have c₁ : cnt r v₀ a b c (e + δ') ≤ N := by
    have : {i | r i v₀ ∈ Rect a b c (e + δ')} ⊂ {i | r i v₀ ∈ Rect a b c d} := by
      refine ⟨fun i hi ↦ hsub₁ hi, fun h ↦ ?_⟩
      have := (h hq).2.2
      rcases gap q with g | g <;> linarith
    have := Set.ncard_lt_ncard this hfin
    unfold cnt at hN ⊢
    omega
  have c₂ : cnt r v₀ a b (e - δ') d ≤ N := by
    have : {i | r i v₀ ∈ Rect a b (e - δ') d} ⊂ {i | r i v₀ ∈ Rect a b c d} := by
      refine ⟨fun i hi ↦ hsub₂ hi, fun h ↦ ?_⟩
      have := (h hp).2.1
      rcases gap p with g | g <;> linarith
    have := Set.ncard_lt_ncard this hfin
    unfold cnt at hN ⊢
    omega
  have hsub₃ : Rect a b (e - δ') (e + δ') ⊆ Rect a b c d := fun z hz ↦
    ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  obtain ⟨ε, hε, hreg⟩ := reg_of_avoid (a := a) (b := b) (c := e - δ') (d := e + δ') hglob
    (hsub₃.trans hD) (fun i h ↦ by
      rcases gap i with g | g
      · linarith [h.2.1]
      · linarith [h.2.2])
  rw [hU]
  refine tube_mv (isOpen_rect _ _ _ _) (isOpen_rect _ _ _ _)
    (hI ▸ cell_rect hab (by linarith)) hl hl' hε (hI ▸ hreg) (ih _ _ _ _ g₁ c₁)
    (ih _ _ _ _ g₂ c₂) k

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)} {ι : Type} [Finite ι] {r : ι → V → ℂ} {l : Filter V} {v₀ : V}
  {D0 : Set ℂ}

/-- Near each `v` along `l`, the singular points lie near the roots at `v`. -/
private def Loc (I : SC (ℂ × V)) (r : ι → V → ℂ) (l : Filter V) (D0 : Set ℂ) : Prop :=
  ∀ᶠ v in l, ∀ O ∈ 𝓝ˢ (range fun i ↦ r i v), ∀ᶠ w in 𝓝 v, ∀ z ∈ D0, z ∉ O → I.LCat (z, w)

/-- Push lemma, topological part: if the singular points over `D0` near `v₀` move along
finitely many curves of distinct roots, along each of which the cohomology is locally constant
of finite rank, then the nearby cohomology over every good rectangle is locally constant of finite
rank. -/
private theorem tube_roots (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀)
    (hr : ∀ i, Tendsto (fun v ↦ (r i v, v)) l (𝓝 (r i v₀, v₀)))
    (hinj : Function.Injective fun i ↦ r i v₀) (hglob : Glob I r v₀ D0) (hloc : Loc I r l D0)
    (hcurve : ∀ i k, I.LC k l (fun v ↦ 𝓝 (r i v, v))) (N : ℕ) :
    ∀ a b c d, Good r v₀ D0 a b c d → cnt r v₀ a b c d ≤ N →
      ∀ k, I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  induction N with
  | zero =>
    intro a b c d hg hN k
    obtain ⟨hab, hcd, hD, hb⟩ := hg
    have hempty : ∀ i, r i v₀ ∉ CR a b c d := by
      intro i
      refine (hb i).resolve_left fun h ↦ ?_
      have := (Set.ncard_pos (Set.toFinite {i | r i v₀ ∈ Rect a b c d})).2 ⟨i, h⟩
      unfold cnt at hN
      omega
    obtain ⟨ε, hε, h⟩ := reg_of_avoid hglob hD hempty
    exact (tube (cell_rect hab hcd) hε h k).mono hl'
  | succ N ih =>
    intro a b c d hg hN k
    by_cases hle : cnt r v₀ a b c d ≤ N
    · exact ih a b c d hg hle k
    obtain ⟨hab, hcd, hD, hb⟩ := hg
    rcases Nat.lt_or_ge 1 (cnt r v₀ a b c d) with h2 | h1
    · obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h2
      have hne : r p v₀ ≠ r q v₀ := fun e ↦ hpq (hinj e)
      rcases lt_trichotomy (r p v₀).re (r q v₀).re with h | h | h
      · exact split_re hl hl' hglob ih ⟨hab, hcd, hD, hb⟩ hN hp hq h k
      · rcases lt_or_gt_of_ne (fun e ↦ hne (Complex.ext h e)) with h' | h'
        · exact split_im hl hl' hglob ih ⟨hab, hcd, hD, hb⟩ hN hp hq h' k
        · exact split_im hl hl' hglob ih ⟨hab, hcd, hD, hb⟩ hN hq hp h' k
      · exact split_re hl hl' hglob ih ⟨hab, hcd, hD, hb⟩ hN hq hp h k
    · -- exactly one root
      have h1' : cnt r v₀ a b c d = 1 := by omega
      obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 h1'
      have hiR : r i v₀ ∈ Rect a b c d := by
        have : i ∈ {j | r j v₀ ∈ Rect a b c d} := hi ▸ rfl
        exact this
      have hother : ∀ j, j ≠ i → r j v₀ ∉ CR a b c d := by
        intro j hj
        refine (hb j).resolve_left fun h ↦ hj ?_
        have : j ∈ {j | r j v₀ ∈ Rect a b c d} := h
        rw [hi] at this
        exact this
      have hrj : ∀ j, Tendsto (r j) l (𝓝 (r j v₀)) := fun j ↦
        (continuous_fst.tendsto _).comp (hr j)
      have hev : ∀ᶠ v in l, ∀ j, j ≠ i → r j v ∉ CR a b c d := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj : j = i
        · exact .of_forall fun _ h ↦ absurd hj h
        · filter_upwards [(hrj j).eventually
            ((isClosed_CR a b c d).isOpen_compl.mem_nhds (hother j hj))] with v hv _ using hv
      refine tube_one_root hl (hr i) ((hrj i).eventually ((isOpen_rect _ _ _ _).mem_nhds hiR))
        ?_ (hcurve i) hl' k
      filter_upwards [hloc, hev] with v hv hv' O hO
      have hO' : O ∪ (CR a b c d)ᶜ ∈ 𝓝ˢ (range fun j ↦ r j v) := by
        rw [mem_nhdsSet_iff_forall]
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = i
        · subst hj; exact mem_of_superset hO subset_union_left
        · exact mem_of_superset ((isClosed_CR a b c d).isOpen_compl.mem_nhds (hv' j hj))
            subset_union_right
      filter_upwards [hv _ hO'] with w hw z hz hzO
      exact hw z (hD hz) fun h ↦ h.elim hzO fun h' ↦ h' (rect_subset_CR _ _ _ _ hz)

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

/-- Zeros of a jointly continuous family on a compact set stay near the zeros of the limit. -/
private lemma nonvanish_near {V : Type} [TopologicalSpace V] (f : V → ℂ → ℂ)
    (hf : Continuous fun p : V × ℂ ↦ f p.1 p.2) {K : Set ℂ} (hK : IsCompact K) {v₀ : V}
    {Z : Set ℂ} (hZ : ∀ z ∈ K, f v₀ z = 0 → z ∈ Z) :
    ∀ O ∈ 𝓝ˢ Z, ∀ᶠ w in 𝓝 v₀, ∀ z ∈ K, z ∉ O → f w z ≠ 0 := by
  intro O hO
  have hZO : Z ⊆ interior O := subset_interior_iff_mem_nhdsSet.2 hO
  have hK' : IsCompact (K \ interior O) := hK.diff isOpen_interior
  have key := hK'.eventually_forall_of_forall_eventually (x₀ := v₀)
    (P := fun w z ↦ f w z ≠ 0) fun z hz ↦ by
      have h0 : f v₀ z ≠ 0 := fun h ↦ hz.2 (hZO (hZ z hz.1 h))
      exact hf.continuousAt.eventually_ne h0
  filter_upwards [key] with w hw z hz hzO
  exact hw z ⟨hz, fun h ↦ hzO (interior_subset h)⟩

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)} {ι : Type} {r : ι → V → ℂ} {l : Filter V} {v₀ : V} {D0 : Set ℂ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Confinement of the singular points near `v₀`, from a defining function. -/
private theorem glob_of_fun (f : V → ℂ → ℂ) (hf : Continuous fun p : V × ℂ ↦ f p.1 p.2)
    {K : Set ℂ} (hK : IsCompact K) (hD0 : D0 ⊆ K)
    (hsing : ∀ w z, z ∈ D0 → f w z ≠ 0 → I.LCat (z, w))
    (hZ : ∀ z ∈ K, f v₀ z = 0 → z ∈ range fun i ↦ r i v₀) : Glob I r v₀ D0 := by
  intro O hO
  filter_upwards [nonvanish_near f hf hK hZ O hO] with w hw z hz hzO
  exact hsing w z hz (hw z (hD0 hz) hzO)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Confinement of the singular points along `l`, from a defining function. -/
private theorem loc_of_fun (f : V → ℂ → ℂ) (hf : Continuous fun p : V × ℂ ↦ f p.1 p.2)
    {K : Set ℂ} (hK : IsCompact K) (hD0 : D0 ⊆ K)
    (hsing : ∀ w z, z ∈ D0 → f w z ≠ 0 → I.LCat (z, w))
    (hZ : ∀ᶠ v in l, ∀ z ∈ K, f v z = 0 → z ∈ range fun i ↦ r i v) : Loc I r l D0 := by
  filter_upwards [hZ] with v hv O hO
  exact glob_of_fun f hf hK hD0 hsing hv O hO

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {V : Type} {l : Filter V} {v₀ : V} (g : V → ℂ[X])

private lemma exists_small_eps {d : ℕ} (hd : d ≠ 0) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ((d + 1) * ε) ^ (d : ℝ)⁻¹ * M < η := by
  have hp : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))
  have hc : ContinuousAt (fun ε : ℝ ↦ ((d + 1) * ε) ^ (d : ℝ)⁻¹ * M) 0 :=
    ((Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).comp
      (continuous_const.mul continuous_id).continuousAt).mul continuousAt_const
  have h0 : ((d + 1) * (0 : ℝ)) ^ (d : ℝ)⁻¹ * M < η := by
    rw [mul_zero, Real.zero_rpow hp.ne', zero_mul]; exact hη
  obtain ⟨ε, h₁, h₂⟩ := ((hc.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    |>.and self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ ∧ 0 < ε).exists
  exact ⟨ε, h₂, h₁⟩

variable {g}

/-- Every root of the limit polynomial has a nearby root, if the degree is eventually constant. -/
private lemma near_root (hg0 : g v₀ ≠ 0)
    (hc : ∀ i, Tendsto (fun v ↦ (g v).coeff i) l (𝓝 ((g v₀).coeff i)))
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree) {ρ : ℂ} (hρ : (g v₀).IsRoot ρ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ v in l, ∃ b ∈ (g v).roots, ‖ρ - b‖ < η := by
  set d := (g v₀).natDegree with hd
  have hlc0 : (g v₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  have hd0 : d ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, IsRoot, eval_C] at hρ
    exact hlc0 (by rw [leadingCoeff, ← hd, h, hρ])
  obtain ⟨ε, hε, hbound⟩ := exists_small_eps hd0 (max ‖ρ‖ 1) hη
  have hlc : Tendsto (fun v ↦ (g v).leadingCoeff) l (𝓝 (g v₀).leadingCoeff) := by
    refine (hc d).congr' ?_
    filter_upwards [hdeg] with v hv
    rw [leadingCoeff, hv]
  let f := C (g v₀).leadingCoeff⁻¹ * g v₀
  have hf : f.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc0)
  have hfd : f.natDegree = d := natDegree_C_mul (inv_ne_zero hlc0)
  have hclose : ∀ i, ∀ᶠ v in l, ‖(C (g v).leadingCoeff⁻¹ * g v).coeff i - f.coeff i‖ < ε := by
    intro i
    have ht : Tendsto (fun v ↦ (C (g v).leadingCoeff⁻¹ * g v).coeff i) l (𝓝 (f.coeff i)) := by
      simp only [coeff_C_mul, f]
      exact (hlc.inv₀ hlc0).mul (hc i)
    have := (ht.sub_const (f.coeff i)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  have hall : ∀ᶠ v in l, ∀ i ∈ Finset.range (d + 1),
      ‖(C (g v).leadingCoeff⁻¹ * g v).coeff i - f.coeff i‖ < ε :=
    (Finset.eventually_all _).2 fun i _ ↦ hclose i
  have hlcv : ∀ᶠ v in l, (g v).leadingCoeff ≠ 0 := hlc.eventually_ne hlc0
  filter_upwards [hall, hlcv, hdeg] with v hv hv' hvd
  have hgv : (C (g v).leadingCoeff⁻¹ * g v).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hv')
  have hgvd : (C (g v).leadingCoeff⁻¹ * g v).natDegree = d := by
    rw [natDegree_C_mul (inv_ne_zero hv'), hvd]
  obtain ⟨b, hb, hb'⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε
    (f := f) (g := C (g v).leadingCoeff⁻¹ * g v) (a := ρ)
    (by simp only [f, eval_mul, eval_C]; rw [hρ.eq_zero, mul_zero]) hf hgv
    (by rw [hgvd, hfd]) (fun i ↦ by
      by_cases hi : i ≤ d
      · exact hv i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
          sub_zero, norm_zero]
        exact hε) (IsAlgClosed.splits _)
  rw [roots_C_mul _ (inv_ne_zero hv')] at hb
  rw [hfd] at hb'
  exact ⟨b, hb, hb'.trans hbound⟩

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {V : Type} {l : Filter V} {v₀ : V} {g : V → ℂ[X]}

/-- Root tracking: if the degree and the number of distinct roots are eventually constant, then
each root of the limit has exactly one nearby root, and every root is near a root of the limit. -/
private theorem roots_track (hg0 : g v₀ ≠ 0)
    (hc : ∀ i, Tendsto (fun v ↦ (g v).coeff i) l (𝓝 ((g v₀).coeff i)))
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree)
    (hcnt : ∀ᶠ v in l, (g v).roots.toFinset.card = (g v₀).roots.toFinset.card)
    {η : ℝ} (hη : 0 < η)
    (hsep : ∀ ρ ∈ (g v₀).roots.toFinset, ∀ ρ' ∈ (g v₀).roots.toFinset, ‖ρ - ρ'‖ < 2 * η →
      ρ = ρ') :
    ∀ᶠ v in l, (∀ ρ ∈ (g v₀).roots.toFinset, ∃ b ∈ (g v).roots.toFinset, ‖ρ - b‖ < η ∧
        ∀ b' ∈ (g v).roots.toFinset, ‖ρ - b'‖ < η → b' = b) ∧
      ∀ b ∈ (g v).roots.toFinset, ∃ ρ ∈ (g v₀).roots.toFinset, ‖ρ - b‖ < η := by
  set R₀ := (g v₀).roots.toFinset
  have hnear : ∀ᶠ v in l, ∀ ρ ∈ R₀, ∃ b ∈ (g v).roots, ‖ρ - b‖ < η :=
    (Finset.eventually_all _).2 fun ρ hρ ↦ near_root hg0 hc hdeg
      ((mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)) hη
  filter_upwards [hnear, hcnt] with v hv hvc
  choose φ hφ hφ' using hv
  have hφR : ∀ ρ (hρ : ρ ∈ R₀), φ ρ hρ ∈ (g v).roots.toFinset := fun ρ hρ ↦
    Multiset.mem_toFinset.2 (hφ ρ hρ)
  have hinj : ∀ ρ (hρ : ρ ∈ R₀) ρ' (hρ' : ρ' ∈ R₀), φ ρ hρ = φ ρ' hρ' → ρ = ρ' := by
    intro ρ hρ ρ' hρ' e
    refine hsep ρ hρ ρ' hρ' ?_
    calc ‖ρ - ρ'‖ = ‖(ρ - φ ρ hρ) - (ρ' - φ ρ' hρ')‖ := by rw [e]; congr 1; ring
      _ ≤ ‖ρ - φ ρ hρ‖ + ‖ρ' - φ ρ' hρ'‖ := norm_sub_le _ _
      _ < η + η := add_lt_add (hφ' ρ hρ) (hφ' ρ' hρ')
      _ = 2 * η := by ring
  have hsurj : ∀ b ∈ (g v).roots.toFinset, ∃ ρ, ∃ hρ : ρ ∈ R₀, φ ρ hρ = b := by
    intro b hb
    obtain ⟨ρ, hρ, e⟩ := Finset.surj_on_of_inj_on_of_card_le φ hφR
      (fun a₁ a₂ h₁ h₂ e ↦ hinj a₁ h₁ a₂ h₂ e) hvc.le b hb
    exact ⟨ρ, hρ, e.symm⟩
  refine ⟨fun ρ hρ ↦ ⟨φ ρ hρ, hφR ρ hρ, hφ' ρ hρ, fun b' hb' hb'' ↦ ?_⟩, fun b hb ↦ ?_⟩
  · obtain ⟨ρ', hρ', rfl⟩ := hsurj b' hb'
    have : ρ = ρ' := hsep ρ hρ ρ' hρ' (by
      calc ‖ρ - ρ'‖ = ‖(ρ - φ ρ' hρ') - (ρ' - φ ρ' hρ')‖ := by congr 1; ring
        _ ≤ ‖ρ - φ ρ' hρ'‖ + ‖ρ' - φ ρ' hρ'‖ := norm_sub_le _ _
        _ < η + η := add_lt_add hb'' (hφ' ρ' hρ')
        _ = 2 * η := by ring)
    subst this
    rfl
  · obtain ⟨ρ, hρ, rfl⟩ := hsurj b hb
    exact ⟨ρ, hρ, hφ' ρ hρ⟩

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

/-- A positive separation radius for a finite set of points. -/
private lemma exists_sep (R : Finset ℂ) : ∃ η > 0, ∀ ρ ∈ R, ∀ ρ' ∈ R, ‖ρ - ρ'‖ < 2 * η → ρ = ρ' :=
    by
  classical
  set S := ((R ×ˢ R).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ ‖p.1 - p.2‖
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun ρ hρ ρ' hρ' _ ↦ ?_⟩
    by_contra hne
    have : ‖ρ - ρ'‖ ∈ S := Finset.mem_image.2 ⟨(ρ, ρ'), by simp [hρ, hρ', hne], rfl⟩
    simp [hS] at this
  · have hpos : 0 < S.min' hS := by
      obtain ⟨p, hp, e⟩ := Finset.mem_image.1 (S.min'_mem hS)
      rw [← e]
      exact norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
    refine ⟨S.min' hS / 2, half_pos hpos, fun ρ hρ ρ' hρ' h ↦ ?_⟩
    by_contra hne
    have hm : ‖ρ - ρ'‖ ∈ S := Finset.mem_image.2 ⟨(ρ, ρ'), by simp [hρ, hρ', hne], rfl⟩
    have := S.min'_le _ hm
    linarith

variable {V : Type} {l : Filter V} {v₀ : V} {g : V → ℂ[X]}

/-- Labelled root curves along a family with eventually constant degree and number of distinct
roots. -/
private theorem root_curves (hg0 : g v₀ ≠ 0)
    (hc : ∀ i, Tendsto (fun v ↦ (g v).coeff i) l (𝓝 ((g v₀).coeff i)))
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree)
    (hcnt : ∀ᶠ v in l, (g v).roots.toFinset.card = (g v₀).roots.toFinset.card) :
    ∃ r : (g v₀).roots.toFinset → V → ℂ, (∀ i, r i v₀ = i) ∧ (∀ i, Tendsto (r i) l (𝓝 i)) ∧
      (∀ i, ∀ᶠ v in l, r i v ∈ (g v).roots.toFinset) ∧
      ∀ᶠ v in l, ∀ z, z ∈ (g v).roots.toFinset → z ∈ range fun i ↦ r i v := by
  classical
  set R₀ := (g v₀).roots.toFinset
  obtain ⟨η₀, hη₀, hsep⟩ := exists_sep R₀
  let r : R₀ → V → ℂ := fun i v ↦
    if h : ∃ b ∈ (g v).roots.toFinset, ‖(i : ℂ) - b‖ < η₀ then h.choose else i
  have hr : ∀ (i : R₀) (v : V), (∃ b ∈ (g v).roots.toFinset, ‖(i : ℂ) - b‖ < η₀) →
      r i v ∈ (g v).roots.toFinset ∧ ‖(i : ℂ) - r i v‖ < η₀ := by
    intro i v h
    simp only [r, h, ↓reduceDIte]
    exact h.choose_spec
  have htr := roots_track hg0 hc hdeg hcnt hη₀ hsep
  refine ⟨r, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h := hr i v₀ ⟨i, i.2, by simpa using hη₀⟩
    exact hsep _ h.1 _ i.2 (by rw [norm_sub_rev]; linarith [h.2])
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set η := min ε η₀
    have hη : 0 < η := lt_min hε hη₀
    have htr' := roots_track hg0 hc hdeg hcnt hη fun ρ hρ ρ' hρ' h ↦
      hsep ρ hρ ρ' hρ' (h.trans_le (by linarith [min_le_right ε η₀]))
    filter_upwards [htr, htr'] with v hv hv'
    have h₁ := hv.1
    have h₂ := hv'.1
    obtain ⟨b, hb, hb', -⟩ := h₂ i i.2
    obtain ⟨b₀, hb₀, -, huniq⟩ := h₁ i i.2
    have hri := hr i v ⟨b, hb, hb'.trans_le (min_le_right _ _)⟩
    have e₁ := huniq _ hri.1 hri.2
    have e₂ := huniq b hb (hb'.trans_le (min_le_right _ _))
    rw [dist_eq_norm, norm_sub_rev, e₁, ← e₂]
    exact hb'.trans_le (min_le_left _ _)
  · filter_upwards [htr] with v hv
    obtain ⟨b, hb, hb', -⟩ := hv.1 i i.2
    exact (hr i v ⟨b, hb, hb'⟩).1
  · filter_upwards [htr] with v hv z hz
    obtain ⟨h₁, h₂⟩ := hv
    obtain ⟨ρ, hρ, hρz⟩ := h₂ z hz
    obtain ⟨b, hb, -, huniq⟩ := h₁ ρ hρ
    have hri := hr ⟨ρ, hρ⟩ v ⟨z, hz, hρz⟩
    exact ⟨⟨ρ, hρ⟩, (huniq _ hri.1 hri.2).trans (huniq z hz hρz).symm⟩

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma continuous_eval_family {g : V → ℂ[X]} {N : ℕ} (hN : ∀ v, (g v).natDegree ≤ N)
    (hc : ∀ i, Continuous fun v ↦ (g v).coeff i) :
    Continuous fun p : V × ℂ ↦ (g p.1).eval p.2 := by
  have e : (fun p : V × ℂ ↦ (g p.1).eval p.2) =
      fun p ↦ ∑ i ∈ Finset.range (N + 1), (g p.1).coeff i * p.2 ^ i := by
    funext p
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (hN p.1)) p.2
  rw [e]
  exact continuous_finsetSum _ fun i _ ↦
    ((hc i).comp continuous_fst).mul (continuous_snd.pow i)

/-- Push lemma for one polynomial family: over a rectangle whose boundary avoids the roots at
`v₀`, along a filter on which the degree and the number of distinct roots are constant, the
nearby cohomology is locally constant of finite rank, provided it is so along every root curve. -/
private theorem push_one {g : V → ℂ[X]} {N : ℕ} (hN : ∀ v, (g v).natDegree ≤ N)
    (hc : ∀ i, Continuous fun v ↦ (g v).coeff i) {v₀ : V} (hg0 : g v₀ ≠ 0)
    {l : Filter V} (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀)
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree)
    (hcnt : ∀ᶠ v in l, (g v).roots.toFinset.card = (g v₀).roots.toFinset.card)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbd : ∀ ρ ∈ (g v₀).roots.toFinset, ρ ∈ Rect a b c d ∨ ρ ∉ CR a b c d)
    (hsing : ∀ w z, z ∈ Rect a b c d → (g w).eval z ≠ 0 → I.LCat (z, w))
    (hcurve : ∀ r : V → ℂ, Tendsto r l (𝓝 (r v₀)) → (r v₀ ∈ (g v₀).roots.toFinset) →
      (∀ᶠ v in l, r v ∈ (g v).roots.toFinset) → ∀ k, I.LC k l (fun v ↦ 𝓝 (r v, v)))
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨r, hr₀, hrt, hroot, hrange⟩ := root_curves hg0
    (fun i ↦ ((hc i).tendsto v₀).mono_left hl') hdeg hcnt
  have hne : ∀ᶠ v in l, g v ≠ 0 := by
    have hlc : (g v₀).coeff (g v₀).natDegree ≠ 0 := leadingCoeff_ne_zero.2 hg0
    filter_upwards [(((hc _).tendsto v₀).mono_left hl').eventually_ne hlc] with v hv e
    rw [e, coeff_zero] at hv
    exact hv rfl
  have hf := continuous_eval_family hN hc
  have hK : IsCompact (CR a b c d) := by
    have : CR a b c d = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d) := by
      ext z; simp only [CR, mem_ofPred_eq, mem_Icc, mem_preimage, mem_prod,
        ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
    rw [this, Homeomorph.isCompact_preimage]
    exact isCompact_Icc.prod isCompact_Icc
  have hD0 := rect_subset_CR a b c d
  refine tube_roots (D0 := Rect a b c d) (r := r) hl hl'
    (fun i ↦ by rw [hr₀]; exact (hrt i).prodMk_nhds hl')
    (fun i j e ↦ Subtype.ext (by simpa [hr₀] using e))
    (glob_of_fun (fun w z ↦ (g w).eval z) hf hK hD0 hsing fun z _ hz ↦
      ⟨⟨z, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hz)⟩, hr₀ _⟩)
    (loc_of_fun (fun w z ↦ (g w).eval z) hf hK hD0 hsing ?_)
    (fun i k ↦ hcurve (r i) (by rw [hr₀]; exact hrt i) (by rw [hr₀]; exact (i : _).2)
      (hroot i) k) _ _ _ _ _ ⟨hab, hcd, le_rfl, fun i ↦ by rw [hr₀]; exact hbd i i.2⟩ le_rfl k
  filter_upwards [hrange, hne] with v hv hv' z _ hz
  exact hv z (Multiset.mem_toFinset.2 ((mem_roots hv').2 hz))

end SC

end NearbyCyclesConstructibility

end

section

open Module

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K] {m : Type} [Finite m] {p : ℕ}

/-- A tall matrix has injective `mulVec` iff some maximal square row-submatrix is invertible. -/
private theorem mulVec_injective_iff_exists_det (A : Matrix m (Fin p) K) :
    Function.Injective A.mulVec ↔ ∃ r : Fin p → m, (A.submatrix r id).det ≠ 0 := by
  classical
  have := Fintype.ofFinite m
  constructor
  · intro h
    have hrank : A.rank = p := by
      rw [Matrix.rank, ← Matrix.coe_mulVecLin] at *
      rw [LinearMap.finrank_range_of_inj h, finrank_fin_fun]
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
    have : Finite κ := hli.finite
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = p := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        ← Matrix.rank_eq_finrank_span_row, hrank]
    let e : Fin p ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨a ∘ e, ?_⟩
    have hli' : LinearIndependent K (A.submatrix (a ∘ e) id).row :=
      hli.comp e e.injective
    have := (Matrix.linearIndependent_row_iff_isUnit.1 hli')
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  · rintro ⟨r, hr⟩ v w hvw
    have hu : IsUnit (A.submatrix r id) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hr)
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hu
    apply hinj
    funext i
    have := congrFun hvw (r i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

variable {n : ℕ}

private lemma continuous_ev (p : Pol n) : Continuous fun y : (Fin n → ℂ) × ℂ ↦ ev y.1 y.2 p := by
  have e : (fun y : (Fin n → ℂ) × ℂ ↦ ev y.1 y.2 p) =
      fun y ↦ ∑ i ∈ Finset.range (p.natDegree + 1), MvPolynomial.eval y.1 (p.coeff i) * y.2 ^ i :=
          by
    funext y
    exact Polynomial.eval₂_eq_sum_range _ _
  rw [e]
  exact continuous_finsetSum _ fun i _ ↦
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma norm_ex (z : ℂ) : ‖ex z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [ex, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Points near `(x₀, +i∞)` are near `(x₀, t = 0)`. -/
private lemma eventually_ex_small {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, ∀ z : ℂ, c < z.im → ‖ex z‖ < δ :=
    by
  refine ⟨-Real.log δ / (2 * Real.pi), fun z hz ↦ ?_⟩
  rw [norm_ex, ← Real.exp_log hδ, Real.exp_lt_exp]
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [div_lt_iff₀ hπ] at hz
  linarith

namespace SC

variable {I : SC (Mn n)}

/-- Regular case: if no member of `P` vanishes at `(x₀, t = 0)` and the cohomology is locally
constant wherever no member of `P` vanishes, the nearby cohomology at `x₀` is locally constant of
finite rank. -/
private theorem regular_case {P : Finset (Pol n)} {x₀ : Fin n → ℂ} (hP : ∀ p ∈ P, ev x₀ 0 p ≠ 0)
    (hsing : ∀ y : Mn n, (∀ p ∈ P, ev y.1 (ex y.2) p ≠ 0) → I.LCat y) (k : ℕ) :
    I.LC k (𝓝 x₀) Psi := by
  have hev : ∀ᶠ y : (Fin n → ℂ) × ℂ in 𝓝 (x₀, 0), ∀ p ∈ P, ev y.1 y.2 p ≠ 0 :=
    (Finset.eventually_all _).2 fun p hp ↦ (continuous_ev p).continuousAt.eventually_ne (hP p hp)
  rw [nhds_prod_eq] at hev
  obtain ⟨U, hU, T, hT, h⟩ := Filter.mem_prod_iff.1 hev
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨c, hc⟩ := eventually_ex_small hδ
  refine box hr (c := c) (fun y hy ↦ hsing y fun p hp ↦ ?_) k
  exact h (mk_mem_prod (hrU hy.1) (hδT (by simpa using hc y.2 hy.2))) p hp

end SC

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K] [DecidableEq K]

private lemma rootMultiplicity_gcd {f h : K[X]} (hf : f ≠ 0) (hh : h ≠ 0) (a : K) :
    (gcd f h).rootMultiplicity a = min (f.rootMultiplicity a) (h.rootMultiplicity a) := by
  have hg : gcd f h ≠ 0 := fun e ↦ hf (((gcd_eq_zero_iff f h).1 e).1)
  · refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · exact (le_rootMultiplicity_iff hf).2 (((le_rootMultiplicity_iff hg).1 le_rfl).trans
          (gcd_dvd_left f h))
      · exact (le_rootMultiplicity_iff hh).2 (((le_rootMultiplicity_iff hg).1 le_rfl).trans
          (gcd_dvd_right f h))
    · exact (le_rootMultiplicity_iff hg).2 (dvd_gcd
        ((le_rootMultiplicity_iff hf).1 (min_le_left _ _))
        ((le_rootMultiplicity_iff hh).1 (min_le_right _ _)))

/-- Number of distinct roots: `#roots + deg gcd(g, g') = deg g` over an algebraically closed
field of characteristic zero. -/
private theorem card_roots_toFinset_add_natDegree_gcd [IsAlgClosed K] [CharZero K] {g : K[X]}
    (hg : g ≠ 0) : g.roots.toFinset.card + (gcd g (derivative g)).natDegree = g.natDegree := by
  by_cases hd : derivative g = 0
  · have h0 : g.natDegree = 0 := derivative_eq_zero.1 hd
    rw [hd, gcd_zero_right, natDegree_normalize, h0, eq_C_of_natDegree_eq_zero h0, roots_C]
    simp
  set R := g.roots.toFinset
  set d := gcd g (derivative g)
  have hd0 : d ≠ 0 := fun e ↦ hg (((gcd_eq_zero_iff _ _).1 e).1)
  have hdeg : g.natDegree = Multiset.card g.roots := (IsAlgClosed.splits g).natDegree_eq_card_roots
  have hdeg' : d.natDegree = Multiset.card d.roots := (IsAlgClosed.splits d).natDegree_eq_card_roots
  have hsub : ∀ a ∈ d.roots, a ∈ R := by
    intro a ha
    have ha' := (mem_roots hd0).1 ha
    exact Multiset.mem_toFinset.2 ((mem_roots hg).2 (ha'.dvd (gcd_dvd_left _ _)))
  have hcount : ∀ a ∈ R, 1 + d.roots.count a = g.roots.count a := by
    intro a ha
    have hroot : g.IsRoot a := (mem_roots hg).1 (Multiset.mem_toFinset.1 ha)
    rw [count_roots, count_roots, rootMultiplicity_gcd hg hd,
      derivative_rootMultiplicity_of_root hroot]
    have : 0 < g.rootMultiplicity a := (rootMultiplicity_pos hg).2 hroot
    omega
  rw [hdeg, hdeg', ← Multiset.sum_count_eq_card hsub, ← Multiset.toFinset_sum_count_eq,
    Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hcount

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K] [DecidableEq K]

/-- The truncated Sylvester map `(u, w) ↦ u f + w h`, with `deg u < deg h - j` and
`deg w < deg f - j`, is injective iff `deg gcd(f, h) ≤ j`. -/
private theorem sylvester_injective_iff {f h : K[X]} (hf : f ≠ 0) (hh : h ≠ 0) (j : ℕ) :
    (∀ u w : K[X], u.natDegree < h.natDegree - j ∨ u = 0 → w.natDegree < f.natDegree - j ∨ w = 0 →
      u * f + w * h = 0 → u = 0 ∧ w = 0) ↔ (gcd f h).natDegree ≤ j := by
  set d := gcd f h
  have hd : d ≠ 0 := fun e ↦ hf (((gcd_eq_zero_iff f h).1 e).1)
  set f₁ := f / d
  set h₁ := h / d
  have ef : f = d * f₁ := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left f h)).symm
  have eh : h = d * h₁ := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right f h)).symm
  have hf₁ : f₁ ≠ 0 := fun e ↦ hf (by rw [ef, e, mul_zero])
  have hh₁ : h₁ ≠ 0 := fun e ↦ hh (by rw [eh, e, mul_zero])
  have hcop : IsCoprime f₁ h₁ := isCoprime_div_gcd_div_gcd hh
  have df : f.natDegree = d.natDegree + f₁.natDegree := by rw [ef, natDegree_mul hd hf₁]
  have dh : h.natDegree = d.natDegree + h₁.natDegree := by rw [eh, natDegree_mul hd hh₁]
  constructor
  · intro H
    by_contra hlt
    push Not at hlt
    have := H h₁ (-f₁) (Or.inl (by omega)) (Or.inl (by rw [natDegree_neg]; omega))
      (by rw [ef, eh]; ring)
    exact hh₁ this.1
  · intro hle u w hu hw e
    have e' : d * (u * f₁ + w * h₁) = 0 := by rw [← e, ef, eh]; ring
    have e'' : u * f₁ = -(w * h₁) := by
      have := (mul_eq_zero.1 e').resolve_left hd
      linear_combination this
    have hdvd : h₁ ∣ u := hcop.symm.dvd_of_dvd_mul_right ⟨-w, by rw [e'']; ring⟩
    have hu0 : u = 0 := by
      by_contra hu0
      have := natDegree_le_of_dvd hdvd hu0
      rcases hu with hu | hu
      · omega
      · exact hu0 hu
    subst hu0
    refine ⟨rfl, ?_⟩
    rw [zero_mul, zero_add] at e
    exact (mul_eq_zero.1 e).resolve_right hh

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K] [DecidableEq K]

/-- Injectivity of the `j`-th truncated Sylvester map of `f` and `h`. -/
private def SylInj (j : ℕ) (f h : K[X]) : Prop :=
  ∀ u w : K[X], u.natDegree < h.natDegree - j ∨ u = 0 → w.natDegree < f.natDegree - j ∨ w = 0 →
    u * f + w * h = 0 → u = 0 ∧ w = 0

/-- The pattern of a polynomial: its degree and which truncated Sylvester maps of `(g, g')` are
injective. Polynomials with the same pattern have the same number of distinct roots. -/
private theorem card_roots_eq_of_pattern [IsAlgClosed K] [CharZero K] {g g' : K[X]} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hdeg : g.natDegree = g'.natDegree)
    (hsyl : ∀ j, SylInj j g (derivative g) ↔ SylInj j g' (derivative g')) :
    g.roots.toFinset.card = g'.roots.toFinset.card := by
  by_cases h0 : g.natDegree = 0
  · have h0' : g'.natDegree = 0 := hdeg ▸ h0
    rw [eq_C_of_natDegree_eq_zero h0, eq_C_of_natDegree_eq_zero h0', roots_C, roots_C]
  have hd : derivative g ≠ 0 := derivative_ne_zero.2 h0
  have hd' : derivative g' ≠ 0 := derivative_ne_zero.2 (hdeg ▸ h0)
  have hgcd : (gcd g (derivative g)).natDegree = (gcd g' (derivative g')).natDegree := by
    have key : ∀ j, (gcd g (derivative g)).natDegree ≤ j ↔
        (gcd g' (derivative g')).natDegree ≤ j := fun j ↦
      (sylvester_injective_iff hg hd j).symm.trans ((hsyl j).trans
        (sylvester_injective_iff hg' hd' j))
    exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)
  have e := card_roots_toFinset_add_natDegree_gcd hg
  have e' := card_roots_toFinset_add_natDegree_gcd hg'
  omega

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Classical in
/-- The pattern stratum of a family of polynomials through `v₀`. -/
private def Atom (g : V → ℂ[X]) (v₀ : V) : Set V :=
  {v | g v ≠ 0 ∧ (g v).natDegree = (g v₀).natDegree ∧
    ∀ j, SylInj j (g v) (derivative (g v)) ↔ SylInj j (g v₀) (derivative (g v₀))}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma mem_atom {g : V → ℂ[X]} {v₀ : V} (h : g v₀ ≠ 0) : v₀ ∈ Atom g v₀ :=
  ⟨h, rfl, fun _ ↦ Iff.rfl⟩

namespace SC

variable {I : SC (ℂ × V)}

/-- Push lemma along a pattern stratum. -/
private theorem push_atom {g : V → ℂ[X]} {N : ℕ} (hN : ∀ v, (g v).natDegree ≤ N)
    (hc : ∀ i, Continuous fun v ↦ (g v).coeff i) {v₀ : V} (hg0 : g v₀ ≠ 0)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbd : ∀ ρ ∈ (g v₀).roots.toFinset, ρ ∈ Rect a b c d ∨ ρ ∉ CR a b c d)
    (hsing : ∀ w z, z ∈ Rect a b c d → (g w).eval z ≠ 0 → I.LCat (z, w))
    (hcurve : ∀ r : V → ℂ, Tendsto r (𝓝[Atom g v₀] v₀) (𝓝 (r v₀)) →
      r v₀ ∈ (g v₀).roots.toFinset → (∀ᶠ v in 𝓝[Atom g v₀] v₀, r v ∈ (g v).roots.toFinset) →
      ∀ k, I.LC k (𝓝[Atom g v₀] v₀) (fun v ↦ 𝓝 (r v, v)))
    (k : ℕ) : I.LC k (𝓝[Atom g v₀] v₀) (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  have hmem : Atom g v₀ ∈ 𝓝[Atom g v₀] v₀ := self_mem_nhdsWithin
  refine push_one hN hc hg0 (pure_le_nhdsWithin (mem_atom hg0)) nhdsWithin_le_nhds
    (Filter.mem_of_superset hmem fun v hv ↦ hv.2.1)
    (Filter.mem_of_superset hmem fun v hv ↦ card_roots_eq_of_pattern hv.1 hg0 hv.2.1 hv.2.2)
    hab hcd hbd hsing hcurve k

end SC

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K] [DecidableEq K]

/-- The family `Xⁱ f` (`i < a`) and `Xⁱ h` (`i < b`). -/
private noncomputable def sylFam (a b : ℕ) (f h : K[X]) : Fin a ⊕ Fin b → K[X]
  | .inl i => X ^ (i : ℕ) * f
  | .inr i => X ^ (i : ℕ) * h

omit [DecidableEq K] in
private lemma sum_sylFam (a b : ℕ) (f h : K[X]) (c : Fin a ⊕ Fin b → K) :
    ∑ i, c i • sylFam a b f h i =
      (∑ i : Fin a, C (c (.inl i)) * X ^ (i : ℕ)) * f +
        (∑ i : Fin b, C (c (.inr i)) * X ^ (i : ℕ)) * h := by
  rw [Fintype.sum_sum_type, Finset.sum_mul, Finset.sum_mul]
  simp only [sylFam, smul_eq_C_mul, mul_assoc]

omit [DecidableEq K] in
private lemma poly_of_lt {a : ℕ} {u : K[X]} (hu : u.natDegree < a ∨ u = 0) :
    u = ∑ i : Fin a, C (u.coeff i) * X ^ (i : ℕ) := by
  rcases hu with hu | rfl
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (u.coeff i) * X ^ i)]
    exact as_sum_range_C_mul_X_pow' u hu
  · simp

omit [DecidableEq K] in
private lemma natDegree_sum_lt (a : ℕ) (c : Fin a → K) :
    (∑ i : Fin a, C (c i) * X ^ (i : ℕ)).natDegree < a ∨ ∑ i : Fin a, C (c i) * X ^ (i : ℕ) = 0 :=
        by
  by_cases h : ∑ i : Fin a, C (c i) * X ^ (i : ℕ) = 0
  · exact Or.inr h
  left
  rw [natDegree_lt_iff_degree_lt h]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
  intro i _
  exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 i.2)

omit [DecidableEq K] in
private lemma coeff_sum_fin (a : ℕ) (c : Fin a → K) (i : Fin a) :
    (∑ k : Fin a, C (c k) * X ^ (k : ℕ)).coeff i = c i := by
  simp [Fin.val_inj]

omit [DecidableEq K] in
/-- Injectivity of a truncated Sylvester map is linear independence of `Xⁱ f, Xⁱ h`. -/
private theorem sylInj_iff_linearIndependent (j : ℕ) (f h : K[X]) :
    SylInj j f h ↔
      LinearIndependent K (sylFam (h.natDegree - j) (f.natDegree - j) f h) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H c hc
    rw [sum_sylFam] at hc
    obtain ⟨hu, hw⟩ := H _ _ (natDegree_sum_lt _ _) (natDegree_sum_lt _ _) hc
    rintro (i | i)
    · have := congrArg (fun p ↦ p.coeff i) hu
      rwa [coeff_sum_fin, coeff_zero] at this
    · have := congrArg (fun p ↦ p.coeff i) hw
      rwa [coeff_sum_fin, coeff_zero] at this
  · intro H u w hu hw e
    have hc := H (Sum.elim (fun i ↦ u.coeff i) (fun i ↦ w.coeff i)) (by
      rw [sum_sylFam]
      simpa only [Sum.elim_inl, Sum.elim_inr, ← poly_of_lt hu, ← poly_of_lt hw] using e)
    constructor
    · rw [poly_of_lt hu]
      exact Finset.sum_eq_zero fun i _ ↦ by simpa using hc (.inl i)
    · rw [poly_of_lt hw]
      exact Finset.sum_eq_zero fun i _ ↦ by simpa using hc (.inr i)

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K]

/-- The matrix of the first `N` coefficients of a family of polynomials. -/
private def coeffMat (N : ℕ) {ι : Type} (v : ι → K[X]) : Matrix (Fin N) ι K := fun r i ↦ (v
    i).coeff r

/-- The coefficient vector map. -/
private noncomputable def coeffVec (N : ℕ) : K[X] →ₗ[K] Fin N → K := LinearMap.pi fun r ↦ lcoeff K r

/-- A family of polynomials of degree `< N` is linearly independent iff its coefficient matrix has
injective `mulVec`. -/
private theorem linearIndependent_iff_coeffMat {N : ℕ} {ι : Type} [Fintype ι] (v : ι → K[X])
    (hv : ∀ i, (v i).degree < N) :
    LinearIndependent K v ↔ Function.Injective (coeffMat N v).mulVec := by
  rw [Matrix.mulVec_injective_iff]
  have e : (coeffMat N v).col = coeffVec N ∘ v := by
    funext i r
    rfl
  rw [e]
  refine ⟨fun h ↦ h.map ?_, fun h ↦ h.of_comp _⟩
  rw [Submodule.disjoint_def]
  intro x hx hker
  have hdeg : x ∈ degreeLT K N :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact mem_degreeLT.2 (hv i)) hx
  rw [mem_degreeLT] at hdeg
  ext r
  rw [coeff_zero]
  by_cases hr : r < N
  · exact congrFun hker ⟨r, hr⟩
  · exact coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast not_lt.1 hr))

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

variable {K : Type} [Field K]

private lemma degree_X_pow_mul_lt {i N : ℕ} {f : K[X]} (h : i + f.natDegree < N) :
    (X ^ i * f).degree < (N : WithBot ℕ) := by
  refine (degree_le_natDegree).trans_lt ?_
  have : (X ^ i * f).natDegree ≤ i + f.natDegree :=
    (natDegree_mul_le).trans (by rw [natDegree_X_pow])
  exact_mod_cast this.trans_lt h

/-- Injectivity of a truncated Sylvester map is the nonvanishing of some maximal minor of the
matrix of coefficients of `Xⁱ f, Xⁱ h`. -/
private theorem sylInj_iff_exists_minor (j : ℕ) (f h : K[X]) {N : ℕ}
    (hN : f.natDegree + h.natDegree < N) :
    SylInj j f h ↔ ∃ r : Fin (h.natDegree - j + (f.natDegree - j)) → Fin N,
      ((coeffMat N (sylFam (h.natDegree - j) (f.natDegree - j) f h ∘
        finSumFinEquiv.symm)).submatrix r id).det ≠ 0 := by
  rw [sylInj_iff_linearIndependent, ← linearIndependent_equiv finSumFinEquiv.symm,
    linearIndependent_iff_coeffMat (N := N), mulVec_injective_iff_exists_det]
  intro i
  simp only [Function.comp_apply]
  rcases finSumFinEquiv.symm i with i | i
  · exact degree_X_pow_mul_lt (by have := i.2; omega)
  · exact degree_X_pow_mul_lt (by have := i.2; omega)

end NearbyCyclesConstructibility

end

section

open Polynomial

namespace NearbyCyclesConstructibility

private lemma sylInj_minor {g : ℂ[X]} {d N : ℕ} (j : ℕ) (h : g.natDegree = d)
    (h' : (derivative g).natDegree = d - 1) (hN : d + (d - 1) < N) :
    SylInj j g (derivative g) ↔ ∃ r : Fin (d - 1 - j + (d - j)) → Fin N,
      ((coeffMat N (sylFam (d - 1 - j) (d - j) g (derivative g) ∘
        finSumFinEquiv.symm)).submatrix r id).det ≠ 0 := by
  have := sylInj_iff_exists_minor j g (derivative g) (N := N) (by omega)
  rwa [h, h'] at this

/-- The matrix of coefficients of `Xⁱ G, Xⁱ G'` over any commutative ring. -/
private noncomputable def sylMat {R : Type} [CommRing R] (N a b : ℕ) (G : R[X]) :
    Matrix (Fin N) (Fin (a + b)) R := fun r k ↦
  (Sum.elim (fun i : Fin a ↦ X ^ (i : ℕ) * G) (fun i : Fin b ↦ X ^ (i : ℕ) * derivative G)
    (finSumFinEquiv.symm k)).coeff r

private lemma map_sylMat {R : Type} [CommRing R] (N a b : ℕ) (G : R[X]) (φ : R →+* ℂ) :
    coeffMat N (sylFam a b (G.map φ) (derivative (G.map φ)) ∘ finSumFinEquiv.symm) =
      (sylMat N a b G).map φ := by
  ext r k
  simp only [coeffMat, sylMat, Function.comp_apply, Matrix.map_apply]
  rcases finSumFinEquiv.symm k with i | i
  · simp only [sylFam, Sum.elim_inl, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
  · simp only [sylFam, Sum.elim_inr, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X,
      derivative_map]

open Classical in
/-- Finitely many coefficients and minors of `G` whose vanishing pattern under a specialization
decides whether the specialized polynomial is zero, its degree and its number of distinct
roots. -/
private theorem exists_pattern {R : Type} [CommRing R] (G : R[X]) : ∃ S : Finset R,
    ∀ φ ψ : R →+* ℂ, (∀ s ∈ S, φ s = 0 ↔ ψ s = 0) →
      (G.map φ = 0 ↔ G.map ψ = 0) ∧ (G.map φ).natDegree = (G.map ψ).natDegree ∧
        (G.map φ).roots.toFinset.card = (G.map ψ).roots.toFinset.card := by
  let N₀ := G.natDegree
  let N := 2 * N₀ + 1
  let m (d j : ℕ) (r : Fin (d - 1 - j + (d - j)) → Fin N) : R :=
    ((sylMat N (d - 1 - j) (d - j) G).submatrix r id).det
  refine ⟨(Finset.range (N₀ + 1)).image G.coeff ∪ (Finset.range (N₀ + 1)).biUnion fun d ↦
    (Finset.range (N₀ + 1)).biUnion fun j ↦ Finset.univ.image (m d j), fun φ ψ h ↦ ?_⟩
  have hc : ∀ i, φ (G.coeff i) = 0 ↔ ψ (G.coeff i) = 0 := fun i ↦ by
    by_cases hi : i ≤ N₀
    · exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, map_zero]
  have h0 : G.map φ = 0 ↔ G.map ψ = 0 := by
    constructor <;> intro e <;> ext i <;> have := congrArg (fun p ↦ p.coeff i) e <;>
      simp only [coeff_map, coeff_zero] at this ⊢
    · exact (hc i).1 this
    · exact (hc i).2 this
  have hdeg : (G.map φ).natDegree = (G.map ψ).natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      have := coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_map] at this ⊢
      exact (hc i).2 this
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      have := coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_map] at this ⊢
      exact (hc i).1 this
  refine ⟨h0, hdeg, ?_⟩
  by_cases hz : G.map φ = 0
  · rw [hz, h0.1 hz]
  have hd : (G.map φ).natDegree ≤ N₀ := natDegree_map_le
  refine card_roots_eq_of_pattern hz (fun e ↦ hz (h0.2 e)) hdeg fun j ↦ ?_
  by_cases hj : j ≤ N₀
  · rw [sylInj_minor (N := N) j rfl (natDegree_derivative _) (by omega),
      sylInj_minor (N := N) j hdeg.symm (by rw [natDegree_derivative, hdeg]) (by omega),
      map_sylMat, map_sylMat]
    refine exists_congr fun r ↦ not_congr ?_
    rw [Matrix.submatrix_map, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det]
    exact h _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le hd), Finset.mem_biUnion.2
        ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), Finset.mem_image_of_mem _
          (Finset.mem_univ r)⟩⟩))
  · have key : ∀ g : ℂ[X], g.natDegree ≤ N₀ → SylInj j g (derivative g) := by
      intro g hg u w hu hw _
      have h₁ : (derivative g).natDegree - j = 0 := by
        rw [natDegree_derivative]; omega
      have h₂ : g.natDegree - j = 0 := by omega
      rw [h₁] at hu
      rw [h₂] at hw
      exact ⟨hu.resolve_left (Nat.not_lt_zero _), hw.resolve_left (Nat.not_lt_zero _)⟩
    exact iff_of_true (key _ hd) (key _ natDegree_map_le)

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

private lemma isCompact_CR (a b c d : ℝ) : IsCompact (CR a b c d) := by
  have : CR a b c d = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d) := by
    ext z; simp only [CR, mem_ofPred_eq, mem_Icc, mem_preimage, mem_prod,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
  rw [this, Homeomorph.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Confinement of the singular points near `v₀`, from a defining function near `v₀`. -/
private theorem glob_of_fun' {ι : Type} {r : ι → V → ℂ} {v₀ : V} {D0 : Set ℂ} (f : V → ℂ → ℂ)
    (hf : Continuous fun p : V × ℂ ↦ f p.1 p.2) {K : Set ℂ} (hK : IsCompact K) (hD0 : D0 ⊆ K)
    (hsing : ∀ᶠ w in 𝓝 v₀, ∀ z ∈ D0, f w z ≠ 0 → I.LCat (z, w))
    (hZ : ∀ z ∈ K, f v₀ z = 0 → z ∈ range fun i ↦ r i v₀) : Glob I r v₀ D0 := by
  intro O hO
  filter_upwards [nonvanish_near f hf hK hZ O hO, hsing] with w hw hs z hz hzO
  exact hs z hz (hw z (hD0 hz) hzO)

/-- Local form of the push lemma for one polynomial family: regularity off the roots is only
required for parameters near `v₀`. -/
private theorem push_near {g : V → ℂ[X]} {N : ℕ} (hN : ∀ v, (g v).natDegree ≤ N)
    (hc : ∀ i, Continuous fun v ↦ (g v).coeff i) {v₀ : V} (hg0 : g v₀ ≠ 0)
    {l : Filter V} (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀)
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree)
    (hcnt : ∀ᶠ v in l, (g v).roots.toFinset.card = (g v₀).roots.toFinset.card)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbd : ∀ ρ ∈ (g v₀).roots.toFinset, ρ ∈ Rect a b c d ∨ ρ ∉ CR a b c d)
    (hsing : ∀ᶠ w in 𝓝 v₀, ∀ z ∈ Rect a b c d, (g w).eval z ≠ 0 → I.LCat (z, w))
    (hcurve : ∀ r : V → ℂ, Tendsto r l (𝓝 (r v₀)) → r v₀ ∈ (g v₀).roots.toFinset →
      (∀ᶠ v in l, r v ∈ (g v).roots.toFinset) →
      (∃ O ∈ 𝓝 (r v₀), ∀ᶠ v in l, ∀ z ∈ (g v).roots.toFinset, z ∈ O → z = r v) →
      ∀ k, I.LC k l (fun v ↦ 𝓝 (r v, v)))
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨r, hr₀, hrt, hroot, hrange⟩ := root_curves hg0
    (fun i ↦ ((hc i).tendsto v₀).mono_left hl') hdeg hcnt
  have hne : ∀ᶠ v in l, g v ≠ 0 := by
    have hlc : (g v₀).coeff (g v₀).natDegree ≠ 0 := leadingCoeff_ne_zero.2 hg0
    filter_upwards [(((hc _).tendsto v₀).mono_left hl').eventually_ne hlc] with v hv e
    rw [e, coeff_zero] at hv
    exact hv rfl
  have huniq : ∀ i, ∃ O ∈ 𝓝 (r i v₀),
      ∀ᶠ v in l, ∀ z ∈ (g v).roots.toFinset, z ∈ O → z = r i v := by
    intro i
    have hs : ∀ j, ∃ O ∈ 𝓝 (i : ℂ), ∀ᶠ v in l, r j v ∈ O → j = i := by
      intro j
      by_cases hj : j = i
      · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ ↦ hj⟩
      obtain ⟨A, hA, C, hC, hAC⟩ := Filter.disjoint_iff.1
        (disjoint_nhds_nhds.2 fun e : (i : ℂ) = j ↦ hj (Subtype.ext e.symm))
      exact ⟨A, hA, ((hrt j).eventually hC).mono fun v hv hv' ↦ (disjoint_left.1 hAC hv' hv).elim⟩
    choose O hO hO' using hs
    refine ⟨⋂ j, O j, by rw [hr₀]; exact Filter.iInter_mem.2 hO, ?_⟩
    filter_upwards [hrange, eventually_all.2 hO'] with v hv hv' z hz hzO
    obtain ⟨j, rfl⟩ := hv z hz
    rw [hv' j (mem_iInter.1 hzO j)]
  have hf := continuous_eval_family hN hc
  have hK := isCompact_CR a b c d
  have hD0 := rect_subset_CR a b c d
  refine tube_roots (D0 := Rect a b c d) (r := r) hl hl'
    (fun i ↦ by rw [hr₀]; exact (hrt i).prodMk_nhds hl')
    (fun i j e ↦ Subtype.ext (by simpa [hr₀] using e))
    (glob_of_fun' (fun w z ↦ (g w).eval z) hf hK hD0 hsing fun z _ hz ↦
      ⟨⟨z, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hz)⟩, hr₀ _⟩) ?_
    (fun i k ↦ hcurve (r i) (by rw [hr₀]; exact hrt i) (by rw [hr₀]; exact (i : _).2)
      (hroot i) (huniq i) k)
    _ _ _ _ _ ⟨hab, hcd, le_rfl, fun i ↦ by rw [hr₀]; exact hbd i i.2⟩ le_rfl k
  filter_upwards [hrange, hne, hl' hsing.eventually_nhds] with v hv hv' hs
  exact glob_of_fun' (fun w z ↦ (g w).eval z) hf hK hD0 hs fun z _ hz ↦
    hv z (Multiset.mem_toFinset.2 ((mem_roots hv').2 hz))

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

/-- The statement of the core theorem for a finite set `P`. -/
private def CoreProp (n : ℕ) (P : Finset (Pol n)) : Prop :=
  ∃ Q : Finset (MvPolynomial (Fin n) ℂ), ∀ (I : SC (Mn n)) (x₀ : Fin n → ℂ),
    (∀ᶠ y in Psi x₀, ∀ k, I.LC k (𝓝[At P y] y) 𝓝) →
    (∀ k, I.LC k (𝓝[At' Q x₀] x₀) Psi) ∧
    ∀ b, (∀ᶠ y in Psi x₀, ∀ k ≥ b, I.Z k (𝓝 y) ≤ I.B k (𝓝 y)) →
      ∀ k ≥ b + n, I.Z k (Psi x₀) ≤ I.B k (Psi x₀)

namespace SC

variable {Y Y' X X' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {I : SC Y}

private lemma LC.comap {n : ℕ} {l : Filter X} {F : X → Filter Y} (h : I.LC n l F) {l' : Filter X'}
    {f : X' → X} (hf : Tendsto f l' l) : I.LC n l' (fun x ↦ F (f x)) :=
  LCF.comap h hf

variable (I) in
/-- Transport along a homeomorphism. -/
private noncomputable def tr (e : Y ≃ₜ Y') : SC Y' :=
  I.push univ isOpen_univ e e.continuous.continuousOn

private lemma tr_LC (e : Y ≃ₜ Y') {l : Filter X} {n : ℕ} {F : X → Filter Y'} (hF : ∀ x, OpenB (F
    x)) :
    (I.tr e).LC n l F ↔ I.LC n l (fun x ↦ (F x).comap e) := by
  rw [tr, push_LC _ _ _ hF]
  simp only [principal_univ, inf_top_eq]

private lemma tr_bound (e : Y ≃ₜ Y') {n : ℕ} {F : Filter Y'} (hF : OpenB F) :
    (I.tr e).Z n F ≤ (I.tr e).B n F ↔ I.Z n (F.comap e) ≤ I.B n (F.comap e) := by
  rw [tr, push_bound _ _ _ hF]
  simp only [principal_univ, inf_top_eq]

private lemma tr_LC_nhds (e : Y ≃ₜ Y') {l : Filter Y'} {n : ℕ} :
    (I.tr e).LC n l 𝓝 ↔ I.LC n l (fun y ↦ 𝓝 (e.symm y)) := by
  rw [tr_LC e OpenB.nhds]
  simp only [Homeomorph.comap_nhds_eq]

private lemma tr_bound_nhds (e : Y ≃ₜ Y') {n : ℕ} (y : Y') :
    (I.tr e).Z n (𝓝 y) ≤ (I.tr e).B n (𝓝 y) ↔ I.Z n (𝓝 (e.symm y)) ≤ I.B n (𝓝 (e.symm y)) := by
  rw [tr_bound e (OpenB.nhds y), Homeomorph.comap_nhds_eq]

/-- Transport of local constancy along a pattern set. -/
private lemma tr_atom (e : Y ≃ₜ Y') {n : ℕ} {A : Set Y} {y : Y'} (h : I.LC n (𝓝[A] (e.symm y)) 𝓝) :
    (I.tr e).LC n (𝓝[e.symm ⁻¹' A] y) 𝓝 := by
  rw [tr_LC_nhds]
  exact h.comap (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (e.symm.continuous.tendsto y |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ h ↦ h))

end SC

/-! ### Powers of `t` -/

private lemma ex_ne_zero (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

private lemma exists_red {n : ℕ} (p : Pol n) (hp : p ≠ 0) :
    ∃ q : Pol n, ∃ k : ℕ, p = X ^ k * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨q, _, by simpa using hq, fun h ↦ hd ?_⟩
  simpa using X_dvd_iff.2 h

open Classical in
/-- `p` with the largest power of `t` dividing it removed. -/
private noncomputable def red {n : ℕ} (p : Pol n) : Pol n :=
  if h : p ≠ 0 then Classical.choose (exists_red p h) else p

private lemma red_spec {n : ℕ} {p : Pol n} (hp : p ≠ 0) :
    ∃ k : ℕ, p = X ^ k * red p ∧ (red p).coeff 0 ≠ 0 := by
  have hp' : ¬ p = 0 := hp
  simp only [red, ne_eq, hp', not_false_eq_true, ↓reduceDIte]
  exact Classical.choose_spec (exists_red p hp)

private lemma ev_X {n : ℕ} (x : Fin n → ℂ) (t : ℂ) : ev x t X = t := eval₂_X _ _

private lemma ev_red {n : ℕ} {p : Pol n} (hp : p ≠ 0) (x : Fin n → ℂ) (z : ℂ) :
    ev x (ex z) p = 0 ↔ ev x (ex z) (red p) = 0 := by
  obtain ⟨k, hk, -⟩ := red_spec hp
  conv_lhs => rw [hk]
  rw [map_mul, map_pow, ev_X, mul_eq_zero, or_iff_right (pow_ne_zero _ (ex_ne_zero z))]

open Classical in
private lemma at_red {n : ℕ} {P : Finset (Pol n)} (hP : ∀ p ∈ P, p ≠ 0) (y : Mn n) :
    At (P.image red) y = At P y := by
  ext y'
  simp only [At, mem_ofPred_eq, Finset.forall_mem_image]
  exact forall₂_congr fun p hp ↦ by rw [← ev_red (hP p hp), ← ev_red (hP p hp)]

open Classical in
private theorem core_red {n : ℕ} {P : Finset (Pol n)} (hP : ∀ p ∈ P, p ≠ 0)
    (h : CoreProp n (P.image red)) : CoreProp n P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun I x₀ hI ↦ hQ I x₀ ?_⟩
  simpa only [at_red hP] using hI

/-! ### Polynomial changes of coordinates -/

section aut

variable {m : ℕ} (σ : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)

/-- The map of points of a polynomial automorphism. -/
private noncomputable def pt (x : Fin m → ℂ) : Fin m → ℂ := fun i ↦ MvPolynomial.eval x (σ (.X i))

private lemma eval_comp_aut (x : Fin m → ℂ) :
    (MvPolynomial.eval x).comp (σ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ) =
      MvPolynomial.eval (pt σ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have := σ.commutes r
    rw [MvPolynomial.algebraMap_eq] at this
    simp [this]
  · intro i
    simp [pt]

private lemma eval_aut (x : Fin m → ℂ) (q : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval x (σ q) = MvPolynomial.eval (pt σ x) q :=
  DFunLike.congr_fun (eval_comp_aut σ x) q

private lemma continuous_pt : Continuous (pt σ) :=
  continuous_pi fun _ ↦ MvPolynomial.continuous_eval _

/-- The homeomorphism of points of a polynomial automorphism. -/
private noncomputable def ptH : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) where
  toFun := pt σ
  invFun := pt σ.symm
  left_inv x := funext fun i ↦ by
    rw [pt, ← eval_aut, AlgEquiv.apply_symm_apply, MvPolynomial.eval_X]
  right_inv x := funext fun i ↦ by
    rw [pt, ← eval_aut, AlgEquiv.symm_apply_apply, MvPolynomial.eval_X]
  continuous_toFun := continuous_pt σ
  continuous_invFun := continuous_pt σ.symm

private lemma ev_map_aut (x : Fin m → ℂ) (t : ℂ) (p : Pol m) :
    ev x t (p.map (σ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ)) = ev (pt σ x) t p := by
  simp only [ev, coe_eval₂RingHom, eval₂_map, eval_comp_aut]

end aut

/-- A homeomorphism of `ℂⁿ` acting on `ℂⁿ × ℂ`. -/
private noncomputable def fib {m : ℕ} (φ : (Fin m → ℂ) ≃ₜ (Fin m → ℂ)) : Mn m ≃ₜ Mn m :=
  φ.prodCongr (Homeomorph.refl ℂ)

private lemma comap_psi {m : ℕ} (φ : (Fin m → ℂ) ≃ₜ (Fin m → ℂ)) (x : Fin m → ℂ) :
    (Psi x).comap (fib φ) = Psi (φ.symm x) := by
  change comap (fun p : Mn m ↦ (φ p.1, id p.2)) (𝓝 x ×ˢ ioo) = _
  rw [← Filter.prod_comap_comap_eq, comap_id, Homeomorph.comap_nhds_eq]
  rfl

private lemma tendsto_fib {m : ℕ} (φ : (Fin m → ℂ) ≃ₜ (Fin m → ℂ)) (x : Fin m → ℂ) :
    Tendsto (fib φ) (Psi x) (Psi (φ x)) :=
  (φ.continuous.tendsto x).prodMap tendsto_id

open Classical in
/-- The core statement is invariant under polynomial automorphisms of `ℂⁿ`. -/
private theorem core_aut {m : ℕ} (σ : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (P : Finset (Pol m))
    (h : CoreProp m (P.image (Polynomial.map (σ : MvPolynomial (Fin m) ℂ →+* _)))) :
    CoreProp m P := by
  obtain ⟨Q', hQ'⟩ := h
  refine ⟨Q'.image σ.symm, fun I x₀ hI ↦ ?_⟩
  set Ψ : Mn m ≃ₜ Mn m := fib (ptH σ)
  set x₁ := pt σ.symm x₀
  have hx₁ : ptH σ x₁ = x₀ := (ptH σ).right_inv x₀
  have hΨ : Tendsto Ψ (Psi x₁) (Psi x₀) := hx₁ ▸ tendsto_fib (ptH σ) x₁
  have hpsi : ∀ x, (Psi x).comap Ψ.symm = Psi (pt σ x) := fun x ↦ comap_psi (ptH σ).symm x
  have hAt : ∀ y, Ψ ⁻¹' (At P (Ψ y)) = At (P.image (Polynomial.map (σ : _ →+* _))) y := by
    intro y
    ext y'
    simp only [At, mem_preimage, mem_ofPred_eq, Finset.forall_mem_image, ev_map_aut]
    rfl
  obtain ⟨h1, h2⟩ := hQ' (I.tr Ψ.symm) x₁ (by
    filter_upwards [hΨ.eventually hI] with y hy k
    have := SC.tr_atom Ψ.symm (A := At P (Ψ y)) (y := y) (by rw [Homeomorph.symm_symm]; exact hy k)
    rwa [Homeomorph.symm_symm, hAt] at this)
  refine ⟨fun k ↦ ?_, fun b hb k hk ↦ ?_⟩
  · have := (SC.tr_LC Ψ.symm SC.psi_openB).1 (h1 k)
    simp only [hpsi] at this
    have ht : Tendsto (pt σ.symm) (𝓝[At' (Q'.image σ.symm) x₀] x₀) (𝓝[At' Q' x₁] x₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_pt σ.symm).tendsto x₀ |>.mono_left nhdsWithin_le_nhds) ?_
      refine eventually_nhdsWithin_of_forall fun x hx q hq ↦ ?_
      have := hx (σ.symm q) (Finset.mem_image_of_mem _ hq)
      rwa [eval_aut, eval_aut] at this
    have := this.comap ht
    simpa only [show ∀ x, pt σ (pt σ.symm x) = x from (ptH σ).right_inv] using this
  · have := h2 b (by
      filter_upwards [hΨ.eventually hb] with y hy k hk
      rw [SC.tr_bound_nhds, Homeomorph.symm_symm]
      exact hy k hk) k hk
    rwa [SC.tr_bound Ψ.symm (SC.psi_openB x₁), hpsi, show pt σ x₁ = x₀ from hx₁] at this

/-! ### Splitting off the first coordinate -/

/-- `ℂⁿ⁺¹ ≃ ℂ × ℂⁿ`. -/
private noncomputable def bs (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₜ ℂ × (Fin n → ℂ) where
  toFun x := (x 0, Fin.tail x)
  invFun a := Fin.cons a.1 a.2
  left_inv x := by simp
  right_inv a := by simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply _)
  continuous_invFun := continuous_fst.finCons (A := fun _ ↦ ℂ) continuous_snd

private lemma bs_apply {n : ℕ} (x : Fin (n + 1) → ℂ) : bs n x = (x 0, Fin.tail x) := rfl

private lemma bs_symm_apply {n : ℕ} (a : ℂ × (Fin n → ℂ)) : (bs n).symm a = Fin.cons a.1 a.2 := rfl

/-- `ℂⁿ⁺¹ × ℂ ≃ ℂ × (ℂⁿ × ℂ)`. -/
private noncomputable def spl (n : ℕ) : Mn (n + 1) ≃ₜ ℂ × Mn n where
  toFun y := (y.1 0, (Fin.tail y.1, y.2))
  invFun a := (Fin.cons a.1 a.2.1, a.2.2)
  left_inv y := by simp
  right_inv a := by simp
  continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk
    ((continuous_pi fun i ↦ (continuous_apply _).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := (continuous_fst.finCons (A := fun _ ↦ ℂ)
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)

private lemma spl_apply {n : ℕ} (y : Mn (n + 1)) : spl n y = (y.1 0, (Fin.tail y.1, y.2)) := rfl

private lemma spl_symm_apply {n : ℕ} (a : ℂ × Mn n) : (spl n).symm a = (Fin.cons a.1 a.2.1, a.2.2)
    := rfl

private lemma comap_spl {n : ℕ} (a : ℂ × (Fin n → ℂ)) :
    (𝓝 a.1 ×ˢ Psi a.2).comap (spl n) = Psi ((bs n).symm a) := by
  have h : 𝓝 ((bs n).symm a) = (𝓝 a.1 ×ˢ 𝓝 a.2).comap (bs n) := by
    rw [← nhds_prod_eq, Homeomorph.comap_nhds_eq]
  simp only [Psi, h, Filter.prod_eq_inf, comap_inf, comap_comap]
  rw [inf_assoc]
  have e1 : Prod.fst ∘ spl n = (Prod.fst ∘ bs n) ∘ Prod.fst := funext fun _ ↦ rfl
  have e2 : (Prod.fst ∘ Prod.snd) ∘ spl n = (Prod.snd ∘ bs n) ∘ Prod.fst := funext fun _ ↦ rfl
  have e3 : (Prod.snd ∘ Prod.snd) ∘ spl n = (Prod.snd : Mn (n + 1) → ℂ) := funext fun _ ↦ rfl
  rw [e1, e2, e3]

private lemma tendsto_spl_symm {n : ℕ} (ρ : ℂ) (x' : Fin n → ℂ) :
    Tendsto (spl n).symm (𝓝 ρ ×ˢ Psi x') (Psi ((bs n).symm (ρ, x'))) := by
  have h1 : Tendsto (fun a : ℂ × Mn n ↦ (a.1, a.2.1)) (𝓝 ρ ×ˢ Psi x') (𝓝 (ρ, x')) := by
    rw [nhds_prod_eq]
    exact tendsto_fst.prodMk ((tendsto_fst (f := 𝓝 x') (g := ioo)).comp tendsto_snd)
  exact (((bs n).symm.continuous.tendsto _).comp h1).prodMk
    ((tendsto_snd (f := 𝓝 x') (g := ioo)).comp tendsto_snd) |>.congr fun _ ↦ rfl

/-- The core statement in split coordinates. -/
private def MainProp (n : ℕ) (P : Finset (Pol (n + 1))) : Prop :=
  ∃ Q : Finset (MvPolynomial (Fin (n + 1)) ℂ), ∀ (I : SC (ℂ × Mn n)) (ρ : ℂ) (x' : Fin n → ℂ),
    (∀ᶠ y in 𝓝 ρ ×ˢ Psi x', ∀ k, I.LC k (𝓝[(spl n).symm ⁻¹' At P ((spl n).symm y)] y) 𝓝) →
    (∀ k, I.LC k (𝓝[(bs n).symm ⁻¹' At' Q ((bs n).symm (ρ, x'))] (ρ, x'))
      (fun a ↦ 𝓝 a.1 ×ˢ Psi a.2)) ∧
    ∀ b, (∀ᶠ y in 𝓝 ρ ×ˢ Psi x', ∀ k ≥ b, I.Z k (𝓝 y) ≤ I.B k (𝓝 y)) →
      ∀ k ≥ b + (n + 1), I.Z k (𝓝 ρ ×ˢ Psi x') ≤ I.B k (𝓝 ρ ×ˢ Psi x')

private theorem core_split {n : ℕ} {P : Finset (Pol (n + 1))} (h : MainProp n P) : CoreProp (n + 1)
    P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun I x₀ hI ↦ ?_⟩
  have hx : (bs n).symm (x₀ 0, Fin.tail x₀) = x₀ := (bs n).symm_apply_apply x₀
  have ht := tendsto_spl_symm (n := n) (x₀ 0) (Fin.tail x₀)
  rw [hx] at ht
  obtain ⟨h1, h2⟩ := hQ (I.tr (spl n)) (x₀ 0) (Fin.tail x₀) (by
    filter_upwards [ht.eventually hI] with y hy k
    exact SC.tr_atom (spl n) (hy k))
  refine ⟨fun k ↦ ?_, fun b hb k hk ↦ ?_⟩
  · have := (SC.tr_LC (spl n) fun a ↦ (OpenB.nhds _).prod (SC.psi_openB _)).1 (h1 k)
    simp only [comap_spl, hx] at this
    have hb : Tendsto (bs n) (𝓝[At' Q x₀] x₀) (𝓝[(bs n).symm ⁻¹' At' Q x₀] (bs n x₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((bs n).continuous.tendsto x₀ |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx ↦ by
          rwa [mem_preimage, (bs n).symm_apply_apply])
    have := this.comap hb
    simpa only [(bs n).symm_apply_apply] using this
  · have := h2 b (by
      filter_upwards [ht.eventually hb] with y hy k hk
      rw [SC.tr_bound_nhds]
      exact hy k hk) k (by omega)
    rw [SC.tr_bound (spl n) ((OpenB.nhds _).prod (SC.psi_openB _))] at this
    have e := comap_spl (n := n) (x₀ 0, Fin.tail x₀)
    rw [hx] at e
    rwa [e] at this

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

namespace SC

/-- A bound on the cohomology passes from a coarser filter to an isomorphic finer one. -/
private lemma Iso.bound' {Y : Type} [TopologicalSpace Y] {I : SC Y} {n : ℕ} {F G : Filter Y}
    (h : I.Iso n F G) (h' : I.Z n F ≤ I.B n F) : I.Z n G ≤ I.B n G :=
  h.2.2.trans (sup_le (h'.trans (B_mono _ h.1)) le_rfl)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

/-- Bound over a rectangle whose only possible singular point is `z`. -/
private lemma tube_bound_one {v : V} {R : Finset ℂ} {D : Set ℂ}
    (hglob : ∀ O ∈ 𝓝ˢ (R : Set ℂ), ∀ᶠ w in 𝓝 v, ∀ z ∈ D, z ∉ O → I.LCat (z, w))
    {m : ℕ} (hpt : ∀ z ∈ D, ∀ k ≥ m, I.Z k (𝓝 (z, v)) ≤ I.B k (𝓝 (z, v)))
    {a b c d : ℝ} (hD : Rect a b c d ⊆ D) {z : ℂ} (hz : z ∈ Rect a b c d)
    (hR : ∀ ρ ∈ R, ρ = z ∨ ρ ∉ CR a b c d) (k : ℕ) (hk : m ≤ k) :
    I.Z k (𝓟 (Rect a b c d) ×ˢ 𝓝 v) ≤ I.B k (𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  refine (shrink (CB.nhds v) hz (fun O hO ↦ ?_) k).bound ?_
  · have hO' : O ∪ (CR a b c d)ᶜ ∈ 𝓝ˢ (R : Set ℂ) := by
      rw [mem_nhdsSet_iff_forall]
      intro ρ hρ
      rcases hR ρ hρ with rfl | h
      · exact mem_of_superset hO subset_union_left
      · exact mem_of_superset ((isClosed_CR a b c d).isOpen_compl.mem_nhds h) subset_union_right
    filter_upwards [hglob _ hO'] with w hw y hy hyO
    exact hw y (hD hy) fun h ↦ h.elim hyO fun h' ↦ h' (rect_subset_CR _ _ _ _ hy)
  · rw [← nhds_prod_eq]
    exact hpt z (hD hz) k hk

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Bound for the union of two tubes. -/
private lemma tube_bound_union {v : V} {D₁ D₂ : Set ℂ} (h₁ : IsOpen D₁) (h₂ : IsOpen D₂) {k : ℕ}
    (b₁ : I.Z (k + 1) (𝓟 D₁ ×ˢ 𝓝 v) ≤ I.B (k + 1) (𝓟 D₁ ×ˢ 𝓝 v))
    (b₂ : I.Z (k + 1) (𝓟 D₂ ×ˢ 𝓝 v) ≤ I.B (k + 1) (𝓟 D₂ ×ˢ 𝓝 v))
    (b₃ : I.Z k (𝓟 (D₁ ∩ D₂) ×ˢ 𝓝 v) ≤ I.B k (𝓟 (D₁ ∩ D₂) ×ˢ 𝓝 v)) :
    I.Z (k + 1) (𝓟 (D₁ ∪ D₂) ×ˢ 𝓝 v) ≤ I.B (k + 1) (𝓟 (D₁ ∪ D₂) ×ˢ 𝓝 v) := by
  have e₂ : 𝓟 D₁ ×ˢ 𝓝 v ⊓ 𝓟 D₂ ×ˢ 𝓝 v = 𝓟 (D₁ ∩ D₂) ×ˢ 𝓝 v := by
    rw [Filter.prod_inf_prod, inf_principal, inf_idem]
  rw [← sup_principal, Filter.sup_prod]
  exact mv_bound (openB_prod_principal h₁ (OpenB.nhds v)) (openB_prod_principal h₂ (OpenB.nhds v))
    b₁ b₂ (by rwa [e₂])

/-- A cut position in `(p, q)` with a margin free of a finite set, inside `(a, b)`. -/
private lemma exists_cut (R : Finset ℂ) (f : ℂ → ℝ) {a b p q : ℝ} (ha : a < p) (hb : q < b)
    (hpq : p < q) : ∃ s t, a < s ∧ s < t ∧ t < b ∧ p < t ∧ s < q ∧
      ∀ ρ ∈ R, f ρ < s ∨ t < f ρ := by
  obtain ⟨e, δ, he₁, he₂, hδ, hgap⟩ := exists_gap ((R.finite_toSet).image f) hpq
  have h₁ : a < e := ha.trans he₁
  have h₂ : e < b := he₂.trans hb
  refine ⟨max (e - δ) ((a + e) / 2), min (e + δ) ((e + b) / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_max_of_lt_right (by linarith)
  · exact (max_lt (by linarith) (by linarith) : _ < e).trans
      (lt_min (by linarith) (by linarith))
  · exact min_lt_of_right_lt (by linarith)
  · exact he₁.trans (lt_min (by linarith) (by linarith))
  · exact (max_lt (by linarith) (by linarith) : _ < e).trans he₂
  · intro ρ hρ
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hgap _ ⟨ρ, hρ, rfl⟩ ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩

/-- The induction on the number of singular points behind `tube_bound`. -/
private lemma tube_bound_aux {v : V} {R : Finset ℂ} {D : Set ℂ}
    (hglob : ∀ O ∈ 𝓝ˢ (R : Set ℂ), ∀ᶠ w in 𝓝 v, ∀ z ∈ D, z ∉ O → I.LCat (z, w))
    {m : ℕ} (hpt : ∀ z ∈ D, ∀ k ≥ m, I.Z k (𝓝 (z, v)) ≤ I.B k (𝓝 (z, v)))
    (k : ℕ) (hk : m ≤ k) (N : ℕ) : ∀ a b c d : ℝ, a < b → c < d → Rect a b c d ⊆ D →
      (∀ ρ ∈ R, ρ ∈ Rect a b c d ∨ ρ ∉ CR a b c d) → ((R : Set ℂ) ∩ Rect a b c d).ncard ≤ N →
      I.Z (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) ≤ I.B (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  induction N with
  | zero =>
    intro a b c d hab hcd hD hb hN
    obtain ⟨z, hz⟩ := (cell_rect hab hcd).nonempty
    refine tube_bound_one hglob hpt hD hz (fun ρ hρ ↦ Or.inr ((hb ρ hρ).resolve_left fun h ↦ ?_))
      _ (by omega)
    have := (Set.ncard_pos (R.finite_toSet.inter_of_left _)).2 ⟨ρ, hρ, h⟩
    omega
  | succ N ih =>
    intro a b c d hab hcd hD hb hN
    have hfin : ((R : Set ℂ) ∩ Rect a b c d).Finite := R.finite_toSet.inter_of_left _
    rcases Nat.lt_or_ge 1 ((R : Set ℂ) ∩ Rect a b c d).ncard with h2 | h1
    · obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard hfin).1 h2
      have hcard : ∀ {A : Set ℂ} {x : ℂ}, A ⊆ Rect a b c d → x ∈ (R : Set ℂ) ∩ Rect a b c d →
          x ∉ A → ((R : Set ℂ) ∩ A).ncard ≤ N := fun {A x} hA hx hxA ↦ by
        have : (R : Set ℂ) ∩ A ⊂ (R : Set ℂ) ∩ Rect a b c d :=
          ⟨inter_subset_inter_right _ hA, fun h ↦ hxA (h hx).2⟩
        have := Set.ncard_lt_ncard this hfin
        omega
      have hre : ∀ p ∈ (R : Set ℂ) ∩ Rect a b c d, ∀ q ∈ (R : Set ℂ) ∩ Rect a b c d,
          p.re < q.re → I.Z (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) ≤
            I.B (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
        intro p hp q hq h
        obtain ⟨s, t, has, hst, htb, hpt', hsq, hgap⟩ :=
          exists_cut R Complex.re hp.2.1.1 hq.2.1.2 h
        have hU : Rect a b c d = Rect a t c d ∪ Rect s b c d := by
          ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
        have hI : Rect a t c d ∩ Rect s b c d = Rect s t c d := by
          ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
        have s₁ : Rect a t c d ⊆ Rect a b c d := hU ▸ subset_union_left
        have s₂ : Rect s b c d ⊆ Rect a b c d := hU ▸ subset_union_right
        obtain ⟨z, hz⟩ := (cell_rect hst hcd).nonempty
        rw [hU]
        refine tube_bound_union (isOpen_rect _ _ _ _) (isOpen_rect _ _ _ _)
          (ih _ _ _ _ (has.trans hst) hcd (s₁.trans hD) (fun ρ hρ ↦ ?_) (hcard s₁ hq fun h' ↦ ?_))
          (ih _ _ _ _ (hst.trans htb) hcd (s₂.trans hD) (fun ρ hρ ↦ ?_) (hcard s₂ hp fun h' ↦ ?_))
          (hI ▸ tube_bound_one hglob hpt ((hI ▸ inter_subset_left.trans s₁ :
            Rect s t c d ⊆ Rect a b c d).trans hD) hz (fun ρ hρ ↦ Or.inr fun h' ↦ ?_) k hk)
        · have h₁ := hb ρ hρ
          have h₂ := hgap ρ hρ
          simp only [Rect, CR, mem_ofPred_eq, mem_Ioo, mem_Icc] at h₁ ⊢
          grind
        · have := hgap q hq.1
          have := h'.1.2
          grind
        · have h₁ := hb ρ hρ
          have h₂ := hgap ρ hρ
          simp only [Rect, CR, mem_ofPred_eq, mem_Ioo, mem_Icc] at h₁ ⊢
          grind
        · have := hgap p hp.1
          have := h'.1.1
          grind
        · have := hgap ρ hρ
          have := h'.1.1
          have := h'.1.2
          grind
      have him : ∀ p ∈ (R : Set ℂ) ∩ Rect a b c d, ∀ q ∈ (R : Set ℂ) ∩ Rect a b c d,
          p.im < q.im → I.Z (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) ≤
            I.B (k + 1) (𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
        intro p hp q hq h
        obtain ⟨s, t, hcs, hst, htd, hpt', hsq, hgap⟩ :=
          exists_cut R Complex.im hp.2.2.1 hq.2.2.2 h
        have hU : Rect a b c d = Rect a b c t ∪ Rect a b s d := by
          ext z; simp only [Rect, mem_union, mem_ofPred_eq, mem_Ioo]; grind
        have hI : Rect a b c t ∩ Rect a b s d = Rect a b s t := by
          ext z; simp only [Rect, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; grind
        have s₁ : Rect a b c t ⊆ Rect a b c d := hU ▸ subset_union_left
        have s₂ : Rect a b s d ⊆ Rect a b c d := hU ▸ subset_union_right
        obtain ⟨z, hz⟩ := (cell_rect hab hst).nonempty
        rw [hU]
        refine tube_bound_union (isOpen_rect _ _ _ _) (isOpen_rect _ _ _ _)
          (ih _ _ _ _ hab (hcs.trans hst) (s₁.trans hD) (fun ρ hρ ↦ ?_) (hcard s₁ hq fun h' ↦ ?_))
          (ih _ _ _ _ hab (hst.trans htd) (s₂.trans hD) (fun ρ hρ ↦ ?_) (hcard s₂ hp fun h' ↦ ?_))
          (hI ▸ tube_bound_one hglob hpt ((hI ▸ inter_subset_left.trans s₁ :
            Rect a b s t ⊆ Rect a b c d).trans hD) hz (fun ρ hρ ↦ Or.inr fun h' ↦ ?_) k hk)
        · have h₁ := hb ρ hρ
          have h₂ := hgap ρ hρ
          simp only [Rect, CR, mem_ofPred_eq, mem_Ioo, mem_Icc] at h₁ ⊢
          grind
        · have := hgap q hq.1
          have := h'.2.2
          grind
        · have h₁ := hb ρ hρ
          have h₂ := hgap ρ hρ
          simp only [Rect, CR, mem_ofPred_eq, mem_Ioo, mem_Icc] at h₁ ⊢
          grind
        · have := hgap p hp.1
          have := h'.2.1
          grind
        · have := hgap ρ hρ
          have := h'.2.1
          have := h'.2.2
          grind
      rcases lt_trichotomy p.re q.re with h | h | h
      · exact hre p hp q hq h
      · rcases lt_or_gt_of_ne (fun e ↦ hpq (Complex.ext h e)) with h' | h'
        · exact him p hp q hq h'
        · exact him q hq p hp h'
      · exact hre q hq p hp h
    · obtain ⟨z, hz, hz'⟩ : ∃ z ∈ Rect a b c d, ∀ ρ ∈ (R : Set ℂ) ∩ Rect a b c d, ρ = z := by
        rcases ((R : Set ℂ) ∩ Rect a b c d).eq_empty_or_nonempty with h | ⟨z, hz⟩
        · obtain ⟨z, hz⟩ := (cell_rect hab hcd).nonempty
          exact ⟨z, hz, fun ρ hρ ↦ by rw [h] at hρ; exact hρ.elim⟩
        · exact ⟨z, hz.2, fun ρ hρ ↦ (Set.ncard_le_one hfin).1 h1 ρ hρ z hz⟩
      exact tube_bound_one hglob hpt hD hz
        (fun ρ hρ ↦ (hb ρ hρ).imp_left fun h ↦ hz' ρ ⟨hρ, h⟩) _ (by omega)

/-- Bound for tubes: if the stalk cohomology vanishes in degrees `≥ b` over a rectangle, and near
`v` the singular points over it are confined near finitely many points inside it, then the
cohomology near the rectangle times `v` vanishes in degrees `≥ b + 1`. -/
private theorem tube_bound {v : V} {R : Finset ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hR : ∀ ρ ∈ R, ρ ∈ Rect a b c d)
    (hglob : ∀ O ∈ 𝓝ˢ (R : Set ℂ), ∀ᶠ w in 𝓝 v, ∀ z ∈ Rect a b c d, z ∉ O → I.LCat (z, w))
    {m : ℕ} (hpt : ∀ z ∈ Rect a b c d, ∀ k ≥ m, I.Z k (𝓝 (z, v)) ≤ I.B k (𝓝 (z, v)))
    (k : ℕ) (hk : m + 1 ≤ k) :
    I.Z k (𝓟 (Rect a b c d) ×ˢ 𝓝 v) ≤ I.B k (𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  exact tube_bound_aux hglob hpt j (by omega) _ a b c d hab hcd subset_rfl
    (fun ρ hρ ↦ Or.inl (hR ρ hρ)) le_rfl

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

private lemma continuous_ex : Continuous ex :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma continuous_evex {n : ℕ} (p : Pol n) : Continuous fun y : Mn n ↦ ev y.1 (ex y.2) p :=
  (continuous_ev p).comp (continuous_fst.prodMk (continuous_ex.comp continuous_snd))

private lemma tendsto_ex : Tendsto ex ioo (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨c, hc⟩ := eventually_ex_small hδ
  exact ⟨Ici (c + 1), Ici_mem_atTop _, fun z hz ↦ by
    have : c + 1 ≤ z.im := hz
    simpa using hc z (by linarith)⟩

private lemma tendsto_psi {n : ℕ} (x : Fin n → ℂ) :
    Tendsto (fun y : Mn n ↦ (y.1, ex y.2)) (Psi x) (𝓝 (x, 0)) := by
  rw [nhds_prod_eq]
  exact tendsto_fst.prodMk (tendsto_ex.comp tendsto_snd)

/-- Sets in `Psi x` contain boxes. -/
private lemma exists_box {n : ℕ} {x : Fin n → ℂ} {S : Set (Mn n)} (hS : S ∈ Psi x) :
    ∃ r > 0, ∃ c : ℝ, Metric.ball x r ×ˢ {z : ℂ | c < z.im} ⊆ S := by
  obtain ⟨U, hU, T, ⟨T', hT', hT⟩, h⟩ := Filter.mem_prod_iff.1 hS
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨c, hc⟩ := Filter.mem_atTop_sets.1 hT'
  exact ⟨r, hr, c, fun y hy ↦ h (mk_mem_prod (hrU hy.1) (hT (hc _ (le_of_lt hy.2))))⟩

namespace SC

variable {n : ℕ} {I : SC (Mn n)}

/-- Where no member of `P` vanishes, local constancy along the pattern set is local constancy. -/
private lemma lcat_of_ne {P : Finset (Pol n)} {y : Mn n} (h : ∀ k, I.LC k (𝓝[At P y] y) 𝓝)
    (hne : ∀ p ∈ P, ev y.1 (ex y.2) p ≠ 0) : I.LCat y := by
  have hA : At P y ∈ 𝓝 y := by
    filter_upwards [(Finset.eventually_all _).2 fun p hp ↦
      (continuous_evex p).continuousAt.eventually_ne (hne p hp)] with y' hy' p hp
    exact iff_of_false (hy' p hp) (hne p hp)
  intro k
  simpa only [nhdsWithin_eq_nhds.2 hA] using h k

private lemma box_iso {x₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) {c : ℝ}
    (h : ∀ y ∈ Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im}, I.LCat y) (k : ℕ) :
    I.Iso k (𝓟 (Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im})) (Psi x₀) := by
  set O := Metric.ball x₀ r ×ˢ {z : ℂ | c < z.im}
  have hO : Cell O := cell_box x₀ hr c
  have hx := Metric.mem_ball_self (x := x₀) hr
  refine Iso.colim (le_principal_iff.2 (box_mem_psi hx c)) (fun A hA C hC ↦ ?_) k
  obtain ⟨U, hUA, hU, cU⟩ := cb_psi x₀ _ (inter_mem hA (box_mem_psi hx c))
  exact ⟨U, O, mem_principal_self O, mem_principal.1 hC, hU, hUA.trans inter_subset_left,
    cell_cell_iso hO cU (hUA.trans inter_subset_right) h⟩

/-- Local regular case, with the bound. -/
private theorem local_regular {P : Finset (Pol n)} {x₀ : Fin n → ℂ} (hP : ∀ p ∈ P, ev x₀ 0 p ≠ 0)
    (hI : ∀ᶠ y in Psi x₀, ∀ k, I.LC k (𝓝[At P y] y) 𝓝) :
    (∀ k, I.LC k (𝓝 x₀) Psi) ∧
      ∀ b, (∀ᶠ y in Psi x₀, ∀ k ≥ b, I.Z k (𝓝 y) ≤ I.B k (𝓝 y)) →
        ∀ k ≥ b, I.Z k (Psi x₀) ≤ I.B k (Psi x₀) := by
  have hev : ∀ᶠ y in Psi x₀, ∀ p ∈ P, ev y.1 (ex y.2) p ≠ 0 :=
    (tendsto_psi x₀).eventually ((Finset.eventually_all _).2 fun p hp ↦
      (continuous_ev p).continuousAt.eventually_ne (hP p hp))
  have hreg : ∀ᶠ y in Psi x₀, I.LCat y := by
    filter_upwards [hI, hev] with y h1 h2 using lcat_of_ne h1 h2
  refine ⟨fun k ↦ ?_, fun b hb k hk ↦ ?_⟩
  · obtain ⟨r, hr, c, h⟩ := exists_box hreg
    exact box hr (c := c) (fun y hy ↦ h hy) k
  · obtain ⟨r, hr, c, h⟩ := exists_box (hreg.and hb)
    obtain ⟨p, hp⟩ := (cell_box x₀ hr c).nonempty
    refine (box_iso hr (fun y hy ↦ (h hy).1) k).bound' ?_
    exact (cell_iso (cell_box x₀ hr c) (fun k y hy ↦ (h hy).1 k) k p hp).bound ((h hp).2 k hk)

end SC

private lemma ev_zero {n : ℕ} (x : Fin n → ℂ) (p : Pol n) :
    ev x 0 p = MvPolynomial.eval x (p.coeff 0) := eval₂_at_zero _

/-- The base case `n = 0` of the core theorem. -/
private theorem core_zero {P : Finset (Pol 0)} (hP : ∀ p ∈ P, p.coeff 0 ≠ 0) : CoreProp 0 P := by
  refine ⟨∅, fun I x₀ hI ↦ ?_⟩
  have h0 : ∀ p ∈ P, ev x₀ 0 p ≠ 0 := by
    intro p hp
    rw [ev_zero, MvPolynomial.eq_C_of_isEmpty (p.coeff 0), MvPolynomial.eval_C]
    intro h
    apply hP p hp
    rw [MvPolynomial.eq_C_of_isEmpty (p.coeff 0), h, map_zero]
  obtain ⟨h1, h2⟩ := SC.local_regular h0 hI
  exact ⟨fun k ↦ (h1 k).mono nhdsWithin_le_nhds, fun b hb k hk ↦ h2 b hb k (by omega)⟩

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {n : ℕ}

set_option maxSynthPendingDepth 3 in
/-- Polynomials in `(x₀, x', t)` as polynomials in `x₀` over `Pol n`. -/
private noncomputable def Θ (n : ℕ) : Pol (n + 1) →+* Polynomial (Pol n) :=
  eval₂RingHom ((mapRingHom (C : MvPolynomial (Fin n) ℂ →+* Pol n)).comp
    (MvPolynomial.finSuccEquiv ℂ n : MvPolynomial (Fin (n + 1)) ℂ →+*
      Polynomial (MvPolynomial (Fin n) ℂ))) (C X)

/-- `p` as a polynomial in the first variable, specialised at `(x', t)`. -/
private noncomputable def fam (p : Pol (n + 1)) (w : (Fin n → ℂ) × ℂ) : ℂ[X] := (Θ n p).map (ev w.1
    w.2)

private lemma ev_C (x : Fin n → ℂ) (t : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    ev x t (C q) = MvPolynomial.eval x q := eval₂_C _ _

set_option maxSynthPendingDepth 3 in
private lemma eval_fam (p : Pol (n + 1)) (w : (Fin n → ℂ) × ℂ) (a : ℂ) :
    (fam p w).eval a = ev (Fin.cons a w.1) w.2 p := by
  have : (evalRingHom a).comp ((mapRingHom (ev w.1 w.2)).comp (Θ n)) = ev (Fin.cons a w.1) w.2 := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.coe_comp, Function.comp_apply, Θ, coe_eval₂RingHom, eval₂_C,
        coe_mapRingHom, Polynomial.map_map, coe_evalRingHom, ev_C,
        MvPolynomial.eval_eq_eval_mv_eval']
      congr 2
      ext q' <;> simp [ev_C]
    · simp [Θ, ev_X]
  exact DFunLike.congr_fun this p

private lemma coeff_fam (p : Pol (n + 1)) (w : (Fin n → ℂ) × ℂ) (i : ℕ) :
    (fam p w).coeff i = ev w.1 w.2 ((Θ n p).coeff i) := coeff_map _ _

private lemma continuous_coeff_fam (p : Pol (n + 1)) (i : ℕ) : Continuous fun w ↦ (fam p w).coeff i
    := by
  simp only [coeff_fam]
  exact continuous_ev _

private lemma natDegree_fam_le (p : Pol (n + 1)) (w : (Fin n → ℂ) × ℂ) :
    (fam p w).natDegree ≤ (Θ n p).natDegree := natDegree_map_le

private lemma continuous_eval_fam (p : Pol (n + 1)) :
    Continuous fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦ (fam p q.1).eval q.2 :=
  SC.continuous_eval_family (natDegree_fam_le p) (continuous_coeff_fam p)

private lemma fam_prod (P : Finset (Pol (n + 1))) (w : (Fin n → ℂ) × ℂ) :
    fam (∏ p ∈ P, p) w = ∏ p ∈ P, fam p w := by
  simp only [fam, map_prod, Polynomial.map_prod]

private lemma fam_zero (p : Pol (n + 1)) (x' : Fin n → ℂ) :
    fam p (x', 0) = (MvPolynomial.finSuccEquiv ℂ n (p.coeff 0)).map (MvPolynomial.eval x') := by
  refine Polynomial.funext fun a ↦ ?_
  rw [eval_fam, ev_zero, MvPolynomial.eval_eq_eval_mv_eval']

/-- A polynomial over `ℂ[x']` with unit leading coefficient keeps its degree when specialised. -/
private lemma natDegree_map_unit {G : Polynomial (MvPolynomial (Fin n) ℂ)} (hG : IsUnit
    G.leadingCoeff)
    (x' : Fin n → ℂ) :
    (G.map (MvPolynomial.eval x')).natDegree = G.natDegree ∧ G.map (MvPolynomial.eval x') ≠ 0 := by
  have h : MvPolynomial.eval x' G.leadingCoeff ≠ 0 := (hG.map (MvPolynomial.eval x')).ne_zero
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero _ h, fun e ↦ h ?_⟩
  have := congrArg (fun q ↦ q.coeff G.natDegree) e
  simpa [coeff_map] using this

/-- A pattern set given by `exists_pattern`. -/
private noncomputable def pat {R : Type} [CommRing R] (G : R[X]) : Finset R :=
  Classical.choose (exists_pattern G)

private lemma pat_spec {R : Type} [CommRing R] (G : R[X]) {φ ψ : R →+* ℂ}
    (h : ∀ s ∈ pat G, φ s = 0 ↔ ψ s = 0) :
    (G.map φ = 0 ↔ G.map ψ = 0) ∧ (G.map φ).natDegree = (G.map ψ).natDegree ∧
      (G.map φ).roots.toFinset.card = (G.map ψ).roots.toFinset.card :=
  Classical.choose_spec (exists_pattern G) φ ψ h

namespace SC

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : SC (ℂ × V)}

/-- Push lemma near `v₀`, where local constancy along root curves is only needed for the roots
inside the rectangle. -/
private theorem push_near' {g : V → ℂ[X]} {N : ℕ} (hN : ∀ v, (g v).natDegree ≤ N)
    (hc : ∀ i, Continuous fun v ↦ (g v).coeff i) {v₀ : V} (hg0 : g v₀ ≠ 0)
    {l : Filter V} (hl : pure v₀ ≤ l) (hl' : l ≤ 𝓝 v₀)
    (hdeg : ∀ᶠ v in l, (g v).natDegree = (g v₀).natDegree)
    (hcnt : ∀ᶠ v in l, (g v).roots.toFinset.card = (g v₀).roots.toFinset.card)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbd : ∀ ρ ∈ (g v₀).roots.toFinset, ρ ∈ Rect a b c d ∨ ρ ∉ CR a b c d)
    (hsing : ∀ᶠ w in 𝓝 v₀, ∀ z ∈ Rect a b c d, (g w).eval z ≠ 0 → I.LCat (z, w))
    (hcurve : ∀ r : V → ℂ, Tendsto r l (𝓝 (r v₀)) → r v₀ ∈ (g v₀).roots.toFinset →
      r v₀ ∈ Rect a b c d → (∀ᶠ v in l, r v ∈ (g v).roots.toFinset) →
      (∃ O ∈ 𝓝 (r v₀), ∀ᶠ v in l, ∀ z ∈ (g v).roots.toFinset, z ∈ O → z = r v) →
      ∀ k, I.LC k l (fun v ↦ 𝓝 (r v, v)))
    (k : ℕ) : I.LC k l (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  obtain ⟨r, hr₀, hrt, hroot, hrange⟩ := root_curves hg0
    (fun i ↦ ((hc i).tendsto v₀).mono_left hl') hdeg hcnt
  let r' : {i : (g v₀).roots.toFinset // (i : ℂ) ∈ Rect a b c d} → V → ℂ := fun j ↦ r j.1
  have hne : ∀ᶠ v in l, g v ≠ 0 := by
    have hlc : (g v₀).coeff (g v₀).natDegree ≠ 0 := leadingCoeff_ne_zero.2 hg0
    filter_upwards [(((hc _).tendsto v₀).mono_left hl').eventually_ne hlc] with v hv e
    rw [e, coeff_zero] at hv
    exact hv rfl
  have huniq : ∀ i, ∃ O ∈ 𝓝 (r i v₀),
      ∀ᶠ v in l, ∀ z ∈ (g v).roots.toFinset, z ∈ O → z = r i v := by
    intro i
    have hs : ∀ j, ∃ O ∈ 𝓝 (i : ℂ), ∀ᶠ v in l, r j v ∈ O → j = i := by
      intro j
      by_cases hj : j = i
      · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ ↦ hj⟩
      obtain ⟨A, hA, C, hC, hAC⟩ := Filter.disjoint_iff.1
        (disjoint_nhds_nhds.2 fun e : (i : ℂ) = j ↦ hj (Subtype.ext e.symm))
      exact ⟨A, hA, ((hrt j).eventually hC).mono fun v hv hv' ↦ (disjoint_left.1 hAC hv' hv).elim⟩
    choose O hO hO' using hs
    refine ⟨⋂ j, O j, by rw [hr₀]; exact Filter.iInter_mem.2 hO, ?_⟩
    filter_upwards [hrange, eventually_all.2 hO'] with v hv hv' z hz hzO
    obtain ⟨j, rfl⟩ := hv z hz
    rw [hv' j (mem_iInter.1 hzO j)]
  have hout : ∀ᶠ v in l, ∀ i : (g v₀).roots.toFinset, (i : ℂ) ∉ Rect a b c d →
      r i v ∉ CR a b c d := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : (i : ℂ) ∈ Rect a b c d
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · have hi' : (i : ℂ) ∉ CR a b c d := (hbd i i.2).resolve_left hi
      filter_upwards [(hrt i).eventually ((isClosed_CR a b c d).isOpen_compl.mem_nhds hi')]
        with v hv _ using hv
  have hrange' : ∀ᶠ v in l, ∀ z ∈ (g v).roots.toFinset, z ∈ CR a b c d →
      z ∈ range fun j ↦ r' j v := by
    filter_upwards [hrange, hout] with v hv hv' z hz hzK
    obtain ⟨i, rfl⟩ := hv z hz
    by_cases hi : (i : ℂ) ∈ Rect a b c d
    · exact ⟨⟨i, hi⟩, rfl⟩
    · exact absurd hzK (hv' i hi)
  have hf := continuous_eval_family hN hc
  have hK := isCompact_CR a b c d
  have hD0 := rect_subset_CR a b c d
  refine tube_roots (D0 := Rect a b c d) (r := r') hl hl'
    (fun j ↦ by simp only [r']; rw [hr₀]; exact (hrt j.1).prodMk_nhds hl')
    (fun i j e ↦ Subtype.ext (Subtype.ext (by simpa [r', hr₀] using e)))
    (glob_of_fun' (fun w z ↦ (g w).eval z) hf hK hD0 hsing fun z hzK hz ↦ ?_) ?_
    (fun j k ↦ hcurve (r j.1) (by rw [hr₀]; exact hrt j.1) (by rw [hr₀]; exact j.1.2)
      (by rw [hr₀]; exact j.2) (hroot j.1) (huniq j.1) k)
    _ _ _ _ _ ⟨hab, hcd, le_rfl, fun j ↦ Or.inl (by simp only [r']; rw [hr₀]; exact j.2)⟩ le_rfl k
  · have hzm : z ∈ (g v₀).roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hg0).2 hz)
    have hzR : z ∈ Rect a b c d := (hbd z hzm).resolve_right fun h ↦ h hzK
    exact ⟨⟨⟨z, hzm⟩, hzR⟩, hr₀ _⟩
  · filter_upwards [hrange', hne, hl' hsing.eventually_nhds] with v hv hv' hs
    exact glob_of_fun' (fun w z ↦ (g w).eval z) hf hK hD0 hs fun z hzK hz ↦
      hv z (Multiset.mem_toFinset.2 ((mem_roots hv').2 hz)) hzK

end SC

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {n : ℕ}

/-- The specialisation of `p` at `v = (x', z)`, that is at `t = exp (2πiz)`. -/
private noncomputable def sv (p : Pol (n + 1)) (v : Mn n) : ℂ[X] := fam p (v.1, ex v.2)

private lemma continuous_coeff_sv (p : Pol (n + 1)) (i : ℕ) :
    Continuous fun v : Mn n ↦ (sv p v).coeff i :=
  (continuous_coeff_fam p i).comp (continuous_fst.prodMk (continuous_ex.comp continuous_snd))

private lemma eval_sv (p : Pol (n + 1)) (v : Mn n) (a : ℂ) :
    (sv p v).eval a = ev (Fin.cons a v.1) (ex v.2) p := eval_fam _ _ _

private lemma continuous_eval_sv (p : Pol (n + 1)) : Continuous fun q : Mn n × ℂ ↦ (sv p q.1).eval
    q.2 :=
  (continuous_eval_fam p).comp
    (((continuous_fst.prodMk (continuous_ex.comp continuous_snd)).comp continuous_fst).prodMk
      continuous_snd)

private lemma sv_eq_map (p : Pol (n + 1)) (v : Mn n) : sv p v = (Θ n p).map (ev v.1 (ex v.2)) := rfl

/-- Pattern sets in split coordinates. -/
private noncomputable abbrev AS (P : Finset (Pol (n + 1))) (y : ℂ × Mn n) : Set (ℂ × Mn n) :=
  (spl n).symm ⁻¹' At P ((spl n).symm y)

private lemma mem_AS {P : Finset (Pol (n + 1))} {y y' : ℂ × Mn n} :
    y' ∈ AS P y ↔ ∀ p ∈ P, ((sv p y'.2).eval y'.1 = 0 ↔ (sv p y.2).eval y.1 = 0) := by
  simp only [eval_sv]
  rfl

private lemma SC.lcat_split {P : Finset (Pol (n + 1))} {I : SC (ℂ × Mn n)} {y : ℂ × Mn n}
    (h : ∀ k, I.LC k (𝓝[AS P y] y) 𝓝) (hne : ∀ p ∈ P, (sv p y.2).eval y.1 ≠ 0) : I.LCat y := by
  have hA : AS P y ∈ 𝓝 y := by
    filter_upwards [(Finset.eventually_all _).2 fun p hp ↦
      ((continuous_eval_sv p).comp
        (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_ne (hne p hp)] with y' hy'
    exact mem_AS.2 fun p hp ↦ iff_of_false (hy' p hp) (hne p hp)
  intro k
  simpa only [nhdsWithin_eq_nhds.2 hA] using h k

section main

variable (P : Finset (Pol (n + 1)))

/-- The product of the members of `P`. -/
private noncomputable def gt : Pol (n + 1) := ∏ p ∈ P, p

/-- The product of the constant terms in `t`. -/
private noncomputable def hh : MvPolynomial (Fin (n + 1)) ℂ := ∏ p ∈ P, p.coeff 0

open Classical in
/-- The polynomials in `(x', t)` whose pattern fixes the root structure. -/
private noncomputable def Pp : Finset (Pol n) :=
  (pat (Θ n (gt P)) ∪ P.biUnion fun p ↦ pat (Θ n p)).filter (· ≠ 0)

variable {P}

private lemma fam_gt_zero (x' : Fin n → ℂ) :
    fam (gt P) (x', 0) = (MvPolynomial.finSuccEquiv ℂ n (hh P)).map (MvPolynomial.eval x') := by
  rw [fam_zero, gt, hh, coeff_zero_prod]

private lemma eval_hh (x' : Fin n → ℂ) (a : ℂ) :
    MvPolynomial.eval (Fin.cons a x') (hh P) = (fam (gt P) (x', 0)).eval a := by
  rw [fam_gt_zero, MvPolynomial.eval_eq_eval_mv_eval']

private lemma sv_dvd {p : Pol (n + 1)} (hp : p ∈ P) (v : Mn n) : sv p v ∣ sv (gt P) v := by
  rw [sv, sv, gt, fam_prod]
  exact Finset.dvd_prod_of_mem _ hp

private lemma pat_Pp {G : Polynomial (Pol n)} (hG : pat G ⊆ Pp P ∪ {0}) {v v₀ : Mn n}
    (hv : v ∈ At (Pp P) v₀) :
    (G.map (ev v.1 (ex v.2)) = 0 ↔ G.map (ev v₀.1 (ex v₀.2)) = 0) ∧
      (G.map (ev v.1 (ex v.2))).natDegree = (G.map (ev v₀.1 (ex v₀.2))).natDegree ∧
      (G.map (ev v.1 (ex v.2))).roots.toFinset.card =
        (G.map (ev v₀.1 (ex v₀.2))).roots.toFinset.card := by
  refine pat_spec G fun s hs ↦ ?_
  rcases Finset.mem_union.1 (hG hs) with h | h
  · exact hv s h
  · rw [Finset.mem_singleton.1 h, map_zero, map_zero]

open Classical in
private lemma pat_gt_sub : pat (Θ n (gt P)) ⊆ Pp P ∪ {0} := by
  intro s hs
  by_cases h : s = 0
  · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hs, h⟩)

open Classical in
private lemma pat_p_sub {p : Pol (n + 1)} (hp : p ∈ P) : pat (Θ n p) ⊆ Pp P ∪ {0} := by
  intro s hs
  by_cases h : s = 0
  · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, hs⟩), h⟩)

private lemma exists_rect {G : ℂ[X]} (hG : G ≠ 0) {ρ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 ρ) :
    ∃ a b c d, a < b ∧ c < d ∧ ρ ∈ Rect a b c d ∧ CR a b c d ⊆ U ∧
      ∀ z ∈ CR a b c d, G.eval z = 0 → z = ρ := by
  classical
  have hF : ((G.roots.toFinset.erase ρ : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 ρ :=
    (G.roots.toFinset.erase ρ).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨a, b, c, d, hρ, hsub⟩ := rect_basis (inter_mem hU hF)
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hρ
  have hCR : CR ((a + ρ.re) / 2) ((ρ.re + b) / 2) ((c + ρ.im) / 2) ((ρ.im + d) / 2) ⊆
      Rect a b c d := fun z hz ↦
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  refine ⟨(a + ρ.re) / 2, (ρ.re + b) / 2, (c + ρ.im) / 2, (ρ.im + d) / 2, by linarith,
    by linarith, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun z hz ↦ (hsub (hCR hz)).1, fun z hz h0 ↦ ?_⟩
  by_contra hne
  exact (hsub (hCR hz)).2 (by simp [hne, mem_roots hG, h0])

private lemma setup (hlc : IsUnit (MvPolynomial.finSuccEquiv ℂ n (hh P)).leadingCoeff)
    {Pr : ℂ × Mn n → Prop} {ρ : ℂ} {x'₀ : Fin n → ℂ}
    (hPr : ∀ᶠ y in 𝓝 ρ ×ˢ Psi x'₀, Pr y) :
    ∃ a b c d, a < b ∧ c < d ∧ ρ ∈ Rect a b c d ∧
      (∀ z ∈ CR a b c d, (fam (gt P) (x'₀, 0)).eval z = 0 → z = ρ) ∧
      ∃ r > 0, ∃ c₀ : ℝ,
        (∀ z ∈ CR a b c d, ∀ v ∈ Metric.ball x'₀ r ×ˢ {z : ℂ | c₀ < z.im}, Pr (z, v)) ∧
        ∀ v ∈ Metric.ball x'₀ r ×ˢ {z : ℂ | c₀ < z.im}, sv (gt P) v ≠ 0 ∧
          ∀ z ∈ CR a b c d, (sv (gt P) v).eval z = 0 → z ∈ Rect a b c d := by
  obtain ⟨U, hU, T, hT, hUT⟩ := Filter.mem_prod_iff.1 hPr
  have hG0 := (natDegree_map_unit hlc x'₀).2
  rw [← fam_gt_zero] at hG0
  obtain ⟨a, b, c, d, hab, hcd, hρ, hCU, hroot⟩ := exists_rect hG0 hU
  have hE : ∀ᶠ v in Psi x'₀, ∀ z ∈ CR a b c d, z ∉ Rect a b c d →
      (sv (gt P) v).eval z ≠ 0 := by
    have := nonvanish_near (fun w z ↦ (fam (gt P) w).eval z) (continuous_eval_fam (gt P))
      (isCompact_CR a b c d) (v₀ := (x'₀, 0)) (Z := {ρ}) (fun z hz h ↦ hroot z hz h)
      (Rect a b c d) (by rw [nhdsSet_singleton]; exact (SC.isOpen_rect _ _ _ _).mem_nhds hρ)
    exact (tendsto_psi x'₀).eventually this
  obtain ⟨r, hr, c₀, hbox⟩ := exists_box (inter_mem hT hE)
  refine ⟨a, b, c, d, hab, hcd, hρ, hroot, r, hr, c₀,
    fun z hz v hv ↦ hUT (mk_mem_prod (hCU hz) (hbox hv).1), fun v hv ↦ ⟨?_, fun z hz h ↦ ?_⟩⟩
  · intro h0
    have hz : (⟨a, c⟩ : ℂ) ∈ CR a b c d := ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hcd.le⟩⟩
    exact (hbox hv).2 _ hz (fun h ↦ lt_irrefl _ h.1.1) (by rw [h0, eval_zero])
  · by_contra h'
    exact (hbox hv).2 z hz h' h

/-- The hypothesis of the induction for the direct image along the tube. -/
private lemma hyp_J {I : SC (ℂ × Mn n)} {a b c d : ℝ} (hab : a < b) (hcd : c < d) {W : Set (Mn n)}
    (hWo : IsOpen W)
    (hreg : ∀ z ∈ Rect a b c d, ∀ v ∈ W, ∀ k, I.LC k (𝓝[AS P (z, v)] (z, v)) 𝓝)
    (hW : ∀ v ∈ W, sv (gt P) v ≠ 0 ∧
      ∀ z ∈ CR a b c d, (sv (gt P) v).eval z = 0 → z ∈ Rect a b c d)
    {v₀ : Mn n} (hv₀ : v₀ ∈ W) (k : ℕ) :
    I.LC k (𝓝[At (Pp P) v₀] v₀) (fun v ↦ 𝓟 (Rect a b c d) ×ˢ 𝓝 v) := by
  set l := 𝓝[At (Pp P) v₀] v₀
  have hmem : At (Pp P) v₀ ∈ l := self_mem_nhdsWithin
  have hl : pure v₀ ≤ l := pure_le_nhdsWithin fun _ _ ↦ Iff.rfl
  have hl' : l ≤ 𝓝 v₀ := nhdsWithin_le_nhds
  have hWl : ∀ᶠ v in l, v ∈ W := hl' (hWo.mem_nhds hv₀)
  have hg0 := (hW v₀ hv₀).1
  refine SC.push_near' (g := sv (gt P)) (fun v ↦ natDegree_fam_le _ _) (continuous_coeff_sv _)
    hg0 hl hl' (by filter_upwards [hmem] with v hv using (pat_Pp pat_gt_sub hv).2.1)
    (by filter_upwards [hmem] with v hv using (pat_Pp pat_gt_sub hv).2.2) hab hcd ?_ ?_ ?_ k
  · intro ρ hρ
    by_cases h : ρ ∈ CR a b c d
    · exact Or.inl ((hW v₀ hv₀).2 ρ h ((mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)))
    · exact Or.inr h
  · filter_upwards [hWo.mem_nhds hv₀] with w hw z hz hne
    refine SC.lcat_split (hreg z hz w hw) fun p hp h0 ↦ hne ?_
    obtain ⟨q, hq⟩ := sv_dvd hp w
    rw [hq, eval_mul, h0, zero_mul]
  · rintro r hr - hrR - ⟨O, hO, huniq⟩ k
    obtain ⟨η, hη, hηO⟩ := Metric.mem_nhds_iff.1 hO
    have key : ∀ p ∈ P, ∀ᶠ v in l, ((sv p v).eval (r v) = 0 ↔ (sv p v₀).eval (r v₀) = 0) := by
      intro p hp
      by_cases h0 : (sv p v₀).eval (r v₀) = 0
      · have hp0 : sv p v₀ ≠ 0 := fun e ↦ hg0 (by
          obtain ⟨q, hq⟩ := sv_dvd hp v₀
          rw [hq, e, zero_mul])
        have hc : ∀ i, Tendsto (fun v ↦ (sv p v).coeff i) l (𝓝 ((sv p v₀).coeff i)) :=
          fun i ↦ ((continuous_coeff_sv p i).tendsto v₀).mono_left hl'
        have hdeg : ∀ᶠ v in l, (sv p v).natDegree = (sv p v₀).natDegree := by
          filter_upwards [hmem] with v hv using (pat_Pp (pat_p_sub hp) hv).2.1
        filter_upwards [near_root hp0 hc hdeg h0 hη, huniq, hWl] with v ⟨b', hb', hb'η⟩ hu hvW
        refine iff_of_true ?_ h0
        have hb'0 : (sv p v).eval b' = 0 := isRoot_of_mem_roots hb'
        have hbg : b' ∈ (sv (gt P) v).roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots (hW v hvW).1]
          obtain ⟨q, hq⟩ := sv_dvd hp v
          rw [IsRoot, hq, eval_mul, hb'0, zero_mul]
        have := hu b' hbg (hηO (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hb'η))
        rwa [← this]
      · have ht : Tendsto (fun v ↦ (sv p v).eval (r v)) l (𝓝 ((sv p v₀).eval (r v₀))) :=
          ((continuous_eval_sv p).tendsto (v₀, r v₀)).comp
            ((tendsto_id.mono_left hl').prodMk_nhds hr)
        filter_upwards [ht.eventually_ne h0] with v hv using iff_of_false hv h0
    have ht : Tendsto (fun v ↦ (r v, v)) l (𝓝[AS P (r v₀, v₀)] (r v₀, v₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr.prodMk_nhds hl')
        (by filter_upwards [(Finset.eventually_all _).2 key] with v hv using mem_AS.2 hv)
    exact (hreg (r v₀) hrR v₀ hv₀ k).comap ht

/-- Near the base point, along a filter on which the root structure of `G` is constant, the
nearby cohomology over the rectangle is that at the root. -/
private lemma iso_atom (hlc : IsUnit (MvPolynomial.finSuccEquiv ℂ n (hh P)).leadingCoeff)
    {I : SC (ℂ × Mn n)} {ρ : ℂ} {x'₀ : Fin n → ℂ} {a b c d : ℝ} (hρ : ρ ∈ Rect a b c d)
    (hroot : ∀ z ∈ CR a b c d, (fam (gt P) (x'₀, 0)).eval z = 0 → z = ρ)
    {r : ℝ} (hr : 0 < r) {c₀ : ℝ}
    (hreg : ∀ z ∈ Rect a b c d, ∀ v ∈ Metric.ball x'₀ r ×ˢ {z : ℂ | c₀ < z.im},
      ∀ k, I.LC k (𝓝[AS P (z, v)] (z, v)) 𝓝)
    {l₀ : Filter (ℂ × (Fin n → ℂ))} (hl₀ : l₀ ≤ 𝓝 (ρ, x'₀))
    (h1 : ∀ᶠ y in l₀, MvPolynomial.eval (Fin.cons ρ x'₀) (hh P) = 0 →
      MvPolynomial.eval (Fin.cons y.1 y.2) (hh P) = 0)
    (h2 : ∀ᶠ y in l₀, (fam (gt P) (y.2, 0)).roots.toFinset.card =
      (fam (gt P) (x'₀, 0)).roots.toFinset.card) :
    ∀ᶠ y in l₀, ∀ k, I.Iso k (𝓟 (Rect a b c d) ×ˢ Psi y.2) (𝓝 y.1 ×ˢ Psi y.2) := by
  have hne : ∀ x', fam (gt P) (x', 0) ≠ 0 := fun x' ↦ by
    rw [fam_gt_zero]; exact (natDegree_map_unit hlc x').2
  have hdeg : ∀ x', (fam (gt P) (x', 0)).natDegree = (fam (gt P) (x'₀, 0)).natDegree :=
    fun x' ↦ by rw [fam_gt_zero, fam_gt_zero, (natDegree_map_unit hlc x').1,
      (natDegree_map_unit hlc x'₀).1]
  obtain ⟨rc, hr₀, hrt, hroot', hrange⟩ := root_curves (g := fun y : ℂ × (Fin n → ℂ) ↦
    fam (gt P) (y.2, 0)) (v₀ := (ρ, x'₀)) (hne x'₀)
    (fun i ↦ (((continuous_coeff_fam (gt P) i).comp
      (continuous_snd.prodMk continuous_const)).tendsto (ρ, x'₀)).mono_left hl₀)
    (Eventually.of_forall fun y ↦ hdeg y.2) h2
  have hout : ∀ᶠ y in l₀, ∀ i : (fam (gt P) (x'₀, 0)).roots.toFinset,
      (i : ℂ) ∉ CR a b c d → rc i y ∉ CR a b c d := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : (i : ℂ) ∈ CR a b c d
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · filter_upwards [(hrt i).eventually ((isClosed_CR a b c d).isOpen_compl.mem_nhds hi)]
        with y hy _ using hy
  have hin : ∀ᶠ y in l₀, y.1 ∈ Rect a b c d :=
    ((continuous_fst.tendsto _).mono_left hl₀).eventually ((SC.isOpen_rect _ _ _ _).mem_nhds hρ)
  have hball : ∀ᶠ y in l₀, y.2 ∈ Metric.ball x'₀ r :=
    ((continuous_snd.tendsto _).mono_left hl₀).eventually (Metric.ball_mem_nhds _ hr)
  have hα : ∀ᶠ y in l₀, ∀ z ∈ CR a b c d, (fam (gt P) (y.2, 0)).eval z = 0 → z = y.1 := by
    filter_upwards [hrange, hout, hin, h1] with y hy hy' hyR hy1 z hzK hz
    obtain ⟨i, rfl⟩ := hy z (Multiset.mem_toFinset.2 ((mem_roots (hne _)).2 hz))
    have hi : (i : ℂ) ∈ CR a b c d := by
      by_contra h
      exact hy' i h hzK
    have hiρ : (i : ℂ) = ρ :=
      hroot i hi ((mem_roots (hne _)).1 (Multiset.mem_toFinset.1 i.2))
    have hρ0 : MvPolynomial.eval (Fin.cons ρ x'₀) (hh P) = 0 := by
      rw [eval_hh, ← hiρ]
      exact (mem_roots (hne _)).1 (Multiset.mem_toFinset.1 i.2)
    have hy10 : (fam (gt P) (y.2, 0)).eval y.1 = 0 := by
      rw [← eval_hh]
      exact hy1 hρ0
    obtain ⟨j, hj⟩ := hy y.1 (Multiset.mem_toFinset.2 ((mem_roots (hne _)).2 hy10))
    have hjK : (j : ℂ) ∈ CR a b c d := by
      by_contra h
      have hj' : rc j y = y.1 := hj
      exact hy' j h (hj' ▸ rect_subset_CR _ _ _ _ hyR)
    have hjρ : (j : ℂ) = ρ :=
      hroot j hjK ((mem_roots (hne _)).1 (Multiset.mem_toFinset.1 j.2))
    have hji : j = i := Subtype.ext (hjρ.trans hiρ.symm)
    rw [← hji]
    exact hj
  filter_upwards [hα, hin, hball] with y hy hyR hyb k
  refine SC.root_case_iso hyR (fun O hO ↦ ?_) k
  have hnv := nonvanish_near (fun w z ↦ (fam (gt P) w).eval z) (continuous_eval_fam _)
    (isCompact_CR a b c d) (v₀ := (y.2, 0)) (Z := {y.1}) (fun z hz h ↦ hy z hz h) O
    (by rwa [nhdsSet_singleton])
  filter_upwards [(tendsto_psi y.2).eventually hnv, box_mem_psi hyb c₀] with v hv hvW z hz hzO
  refine SC.lcat_split (hreg z hz v hvW) fun p hp h0 ↦ hv z (rect_subset_CR _ _ _ _ hz) hzO ?_
  obtain ⟨q, hq⟩ := sv_dvd hp v
  change (sv (gt P) v).eval z = 0
  rw [hq, eval_mul, h0, zero_mul]

/-- The bound for the direct image along the tube. -/
private lemma bound_J {I : SC (ℂ × Mn n)} {a b c d : ℝ} (hab : a < b) (hcd : c < d) {W : Set (Mn n)}
    (hWo : IsOpen W)
    (hreg : ∀ z ∈ Rect a b c d, ∀ v ∈ W, ∀ k, I.LC k (𝓝[AS P (z, v)] (z, v)) 𝓝)
    (hW : ∀ v ∈ W, sv (gt P) v ≠ 0 ∧
      ∀ z ∈ CR a b c d, (sv (gt P) v).eval z = 0 → z ∈ Rect a b c d)
    {m : ℕ} (hpt : ∀ z ∈ Rect a b c d, ∀ v ∈ W, ∀ k ≥ m, I.Z k (𝓝 (z, v)) ≤ I.B k (𝓝 (z, v)))
    {v₀ : Mn n} (hv₀ : v₀ ∈ W) (k : ℕ) (hk : m + 1 ≤ k) :
    I.Z k (𝓟 (Rect a b c d) ×ˢ 𝓝 v₀) ≤ I.B k (𝓟 (Rect a b c d) ×ˢ 𝓝 v₀) := by
  classical
  have hg0 := (hW v₀ hv₀).1
  set R := (sv (gt P) v₀).roots.toFinset.filter (· ∈ Rect a b c d)
  have hZ : ∀ z ∈ CR a b c d, (sv (gt P) v₀).eval z = 0 → z ∈ (R : Set ℂ) := fun z hz h ↦ by
    simp only [R, Finset.coe_filter, Multiset.mem_toFinset, mem_roots hg0]
    exact ⟨h, (hW v₀ hv₀).2 z hz h⟩
  refine SC.tube_bound hab hcd (R := R) (fun ρ hρ ↦ (Finset.mem_filter.1 hρ).2)
    (fun O hO ↦ ?_) (fun z hz k hk ↦ hpt z hz v₀ hv₀ k hk) k hk
  filter_upwards [nonvanish_near (fun w z ↦ (sv (gt P) w).eval z) (continuous_eval_sv _)
    (isCompact_CR a b c d) hZ O hO, hWo.mem_nhds hv₀] with w hw hwW z hz hzO
  refine SC.lcat_split (hreg z hz w hwW) fun p hp h0 ↦ hw z (rect_subset_CR _ _ _ _ hz) hzO ?_
  obtain ⟨q, hq⟩ := sv_dvd hp w
  rw [hq, eval_mul, h0, zero_mul]

end main

private lemma SC.tubePush_bound {m : ℕ} {I : SC (ℂ × Mn m)} {D : Set ℂ} (hD : IsOpen D) {k : ℕ}
    {F : Filter (Mn m)} (hF : OpenB F) :
    (SC.tubePush I hD).Z k F ≤ (SC.tubePush I hD).B k F ↔
      I.Z k (𝓟 D ×ˢ F) ≤ I.B k (𝓟 D ×ˢ F) := by
  rw [SC.tubePush, SC.push_bound _ _ _ hF, SC.comap_snd_inf]

end NearbyCyclesConstructibility

end

section

open Set Filter Topology Polynomial

namespace NearbyCyclesConstructibility

variable {n : ℕ}

private lemma eval_bs_rename (y : ℂ × (Fin n → ℂ)) (q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval ((bs n).symm y) (MvPolynomial.rename Fin.succ q) =
      MvPolynomial.eval y.2 q := by
  rw [MvPolynomial.eval_rename]
  congr 1

private lemma isOpen_box (x : Fin n → ℂ) (r c : ℝ) :
    IsOpen (Metric.ball x r ×ˢ {z : ℂ | c < z.im}) :=
  Metric.isOpen_ball.prod (isOpen_lt continuous_const Complex.continuous_im)

open Classical in
/-- The induction step in split coordinates. -/
private theorem main_prop (ih : ∀ P' : Finset (Pol n), (∀ p ∈ P', p ≠ 0) → CoreProp n P')
    {P : Finset (Pol (n + 1))}
    (hlc : IsUnit (MvPolynomial.finSuccEquiv ℂ n (hh P)).leadingCoeff) : MainProp n P := by
  obtain ⟨Q', hQ'⟩ := ih (Pp P) (fun p hp ↦ (Finset.mem_filter.1 hp).2)
  set ren : MvPolynomial (Fin n) ℂ → MvPolynomial (Fin (n + 1)) ℂ :=
    fun q ↦ MvPolynomial.rename Fin.succ q
  refine ⟨insert (hh P) (Q'.image ren ∪
    (pat (MvPolynomial.finSuccEquiv ℂ n (hh P))).image ren), fun I ρ x'₀ hI ↦ ?_⟩
  set Q := insert (hh P) (Q'.image ren ∪ (pat (MvPolynomial.finSuccEquiv ℂ n (hh P))).image ren)
  set l₀ := 𝓝[(bs n).symm ⁻¹' At' Q ((bs n).symm (ρ, x'₀))] (ρ, x'₀)
  have hl₀ : l₀ ≤ 𝓝 (ρ, x'₀) := nhdsWithin_le_nhds
  have hmem : (bs n).symm ⁻¹' At' Q ((bs n).symm (ρ, x'₀)) ∈ l₀ := self_mem_nhdsWithin
  have h1 : ∀ᶠ y in l₀, MvPolynomial.eval (Fin.cons ρ x'₀) (hh P) = 0 →
      MvPolynomial.eval (Fin.cons y.1 y.2) (hh P) = 0 := by
    filter_upwards [hmem] with y hy h0
    exact (hy (hh P) (Finset.mem_insert_self _ _)).2 h0
  have h2 : ∀ᶠ y in l₀, (fam (gt P) (y.2, 0)).roots.toFinset.card =
      (fam (gt P) (x'₀, 0)).roots.toFinset.card := by
    filter_upwards [hmem] with y hy
    rw [fam_gt_zero, fam_gt_zero]
    refine (pat_spec _ fun s hs ↦ ?_).2.2
    have := hy (ren s) (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hs)))
    rwa [eval_bs_rename, eval_bs_rename] at this
  have hsnd : Tendsto Prod.snd l₀ (𝓝[At' Q' x'₀] x'₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_snd.tendsto _).mono_left hl₀) ?_
    filter_upwards [hmem] with y hy q hq
    have := hy (ren q) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hq)))
    rwa [eval_bs_rename, eval_bs_rename] at this
  refine ⟨fun k ↦ ?_, fun b hb k hk ↦ ?_⟩
  · obtain ⟨a, b, c, d, hab, hcd, hρ, hroot, r, hr, c₀, hPr, hW⟩ := setup hlc hI
    obtain ⟨hJ1, -⟩ := hQ' (SC.tubePush I (SC.isOpen_rect a b c d)) x'₀ (by
      filter_upwards [box_mem_psi (Metric.mem_ball_self hr) c₀] with v₀ hv₀ k
      rw [SC.tubePush_LC _ (fun _ ↦ OpenB.nhds _)]
      exact hyp_J hab hcd (isOpen_box x'₀ r c₀)
        (fun z hz v hv ↦ hPr z (rect_subset_CR _ _ _ _ hz) v hv) hW hv₀ k)
    exact SC.root_case (SC.isOpen_rect a b c d) (x' := Prod.snd) (ρ := Prod.fst)
      (iso_atom hlc hρ hroot hr (fun z hz v hv ↦ hPr z (rect_subset_CR _ _ _ _ hz) v hv)
        hl₀ h1 h2) k ((hJ1 k).comap hsnd)
  · obtain ⟨a, b', c, d, hab, hcd, hρ, hroot, r, hr, c₀, hPr, hW⟩ := setup hlc (hI.and hb)
    obtain ⟨-, hJ2⟩ := hQ' (SC.tubePush I (SC.isOpen_rect a b' c d)) x'₀ (by
      filter_upwards [box_mem_psi (Metric.mem_ball_self hr) c₀] with v₀ hv₀ k
      rw [SC.tubePush_LC _ (fun _ ↦ OpenB.nhds _)]
      exact hyp_J hab hcd (isOpen_box x'₀ r c₀)
        (fun z hz v hv ↦ (hPr z (rect_subset_CR _ _ _ _ hz) v hv).1) hW hv₀ k)
    have hJb : ∀ᶠ v in Psi x'₀, ∀ k ≥ b + 1, (SC.tubePush I (SC.isOpen_rect a b' c d)).Z k (𝓝 v) ≤
        (SC.tubePush I (SC.isOpen_rect a b' c d)).B k (𝓝 v) := by
      filter_upwards [box_mem_psi (Metric.mem_ball_self hr) c₀] with v₀ hv₀ k hk
      rw [SC.tubePush_bound _ (OpenB.nhds _)]
      exact bound_J hab hcd (isOpen_box x'₀ r c₀)
        (fun z hz v hv ↦ (hPr z (rect_subset_CR _ _ _ _ hz) v hv).1) hW
        (fun z hz v hv k hk ↦ (hPr z (rect_subset_CR _ _ _ _ hz) v hv).2 k hk) hv₀ k hk
    have hbd := hJ2 (b + 1) hJb k (by omega)
    rw [SC.tubePush_bound _ (SC.psi_openB _)] at hbd
    have hiso := (iso_atom hlc hρ hroot hr
      (fun z hz v hv ↦ (hPr z (rect_subset_CR _ _ _ _ hz) v hv).1) hl₀ h1 h2).self_of_nhdsWithin
      (fun _ _ ↦ Iff.rfl)
    exact (hiso k).bound' hbd

open Classical in
private lemma red_coeff {m : ℕ} {P : Finset (Pol m)} (hP : ∀ p ∈ P, p ≠ 0) :
    ∀ p ∈ P.image red, p.coeff 0 ≠ 0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨k, -, h⟩ := red_spec (hP q hq)
  exact h

open Classical in
/-- The induction step. -/
private theorem core_succ (ih : ∀ P' : Finset (Pol n), (∀ p ∈ P', p ≠ 0) → CoreProp n P')
    {P : Finset (Pol (n + 1))} (hP : ∀ p ∈ P, p ≠ 0) : CoreProp (n + 1) P := by
  refine core_red hP ?_
  have hh0 : hh (P.image red) ≠ 0 := Finset.prod_ne_zero_iff.2 (red_coeff hP)
  set σ := NoetherNormalization.varChange (hh (P.image red))
  refine core_aut σ (P.image red) (core_split (main_prop ih ?_))
  have : hh ((P.image red).image (Polynomial.map (σ : MvPolynomial (Fin (n + 1)) ℂ →+* _))) =
      σ (hh (P.image red)) := by
    have hinj : Set.InjOn (Polynomial.map
        (σ : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ))
        (P.image red : Set (Pol (n + 1))) := fun p _ q _ e ↦
      Polynomial.map_injective _ σ.injective e
    rw [hh, Finset.prod_image hinj, hh, map_prod]
    simp only [coeff_map]
    rfl
  rw [this]
  exact NoetherNormalization.varChange_leadingCoeff_isUnit _ hh0

open Classical in
private theorem core_all : ∀ (n : ℕ) (P : Finset (Pol n)), (∀ p ∈ P, p ≠ 0) → CoreProp n P
  | 0, _, hP => core_red hP (core_zero (red_coeff hP))
  | n + 1, _, hP => core_succ (core_all n) hP

end NearbyCyclesConstructibility

end

section

open Set Filter Topology

namespace NearbyCyclesConstructibility

/-- The core theorem: local constancy along the strata of finitely many polynomials in `(x, t)`
gives local constancy of the cohomology at `𝓝 x ×ˢ ioo` along strata of polynomials in `x`. -/
private theorem core (n : ℕ) (P : Finset (Pol n)) (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ Q : Finset (MvPolynomial (Fin n) ℂ), ∀ (I : SC (Mn n)) (x₀ : Fin n → ℂ),
      (∀ᶠ y in Psi x₀, ∀ k, I.LC k (𝓝[At P y] y) 𝓝) →
      (∀ k, I.LC k (𝓝[At' Q x₀] x₀) Psi) ∧
      ∀ b, (∀ᶠ y in Psi x₀, ∀ k ≥ b, I.Z k (𝓝 y) ≤ I.B k (𝓝 y)) →
        ∀ k ≥ b + n, I.Z k (Psi x₀) ≤ I.B k (Psi x₀) :=
  core_all n P hP

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

namespace NearbyCyclesConstructibility

/-- The germ of a section, as a linear map. -/
private noncomputable def gm {Z : TopCat.{0}} (F : QSheaf Z) (U : Opens Z) (x : Z) (hx : x ∈ U) :
    F.obj.obj (op U) →ₗ[ℚ] F.presheaf.stalk x :=
  (F.presheaf.germ U x hx).hom

/-- Along `l`, the stalks of `F` are freely spanned by the germs of one finite-dimensional space
of sections over a neighbourhood of `x₀`. -/
private def StLC {Z : TopCat.{0}} (F : QSheaf Z) (l : Filter Z) (x₀ : Z) : Prop :=
  ∃ U : Opens Z, x₀ ∈ U ∧ ∃ M : Submodule ℚ (F.obj.obj (op U)), FiniteDimensional ℚ M ∧
    ∀ᶠ x in l, ∃ hx : x ∈ U, Function.Bijective (gm F U x hx ∘ₗ M.subtype)

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth (st)

namespace NearbyCyclesConstructibility

private lemma push_id {E : TopCat.{0}} (C : QCochain E) : (cochainPushforward (𝟙 E)).obj C = C := by
  rfl

section Sections

variable {W : TopCat.{0}}

/-- A morphism of sheaves on sections. -/
private noncomputable def ap {F G : QSheaf W} (f : F ⟶ G) (U : Opens W) :
    F.obj.obj (op U) →ₗ[ℚ] G.obj.obj (op U) := (f.hom.app (op U)).hom

/-- Restriction of sections. -/
private noncomputable def rs (F : QSheaf W) {U V : Opens W} (h : V ≤ U) :
    F.obj.obj (op U) →ₗ[ℚ] F.obj.obj (op V) := (F.obj.map (homOfLE h).op).hom

private lemma ap_rs {F G : QSheaf W} (f : F ⟶ G) {U V : Opens W} (h : V ≤ U) (s : F.obj.obj (op U))
    :
    ap f V (rs F h s) = rs G h (ap f U s) :=
  NatTrans.naturality_apply f.hom (homOfLE h).op s

private lemma ap_comp {F G H : QSheaf W} (f : F ⟶ G) (g : G ⟶ H) (U : Opens W) (s : F.obj.obj (op
    U)) :
    ap (f ≫ g) U s = ap g U (ap f U s) := rfl

private lemma rs_rs (F : QSheaf W) {U V V' : Opens W} (h : V ≤ U) (h' : V' ≤ V) (s : F.obj.obj (op
    U)) :
    rs F h' (rs F h s) = rs F (h'.trans h) s := by
  simp only [rs]
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

private lemma rs_self (F : QSheaf W) {U : Opens W} (h : U ≤ U) (s : F.obj.obj (op U)) :
    rs F h s = s := by
  change F.obj.map (𝟙 _) s = s
  rw [F.obj.map_id]
  rfl

private lemma gm_rs (F : QSheaf W) {U V : Opens W} (h : V ≤ U) {x : W} (hx : x ∈ V)
    (s : F.obj.obj (op U)) : gm F V x hx (rs F h s) = gm F U x (h hx) s :=
  F.presheaf.germ_res_apply (homOfLE h) x hx s

private lemma st_gm {F G : QSheaf W} (f : F ⟶ G) (U : Opens W) {x : W} (hx : x ∈ U)
    (s : F.obj.obj (op U)) : ((st x).map f).hom (gm F U x hx s) = gm G U x hx (ap f U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.hom s

private lemma exists_gm (F : QSheaf W) {x : W} (t : F.presheaf.stalk x) :
    ∃ (U : Opens W) (hx : x ∈ U) (s : F.obj.obj (op U)), gm F U x hx s = t :=
  F.presheaf.exists_germ_eq t

private lemma gm_eq_zero (F : QSheaf W) {U : Opens W} {x : W} (hx : x ∈ U) {s : F.obj.obj (op U)}
    (h : gm F U x hx s = 0) : ∃ (V : Opens W) (_ : x ∈ V) (hV : V ≤ U), rs F hV s = 0 := by
  obtain ⟨V, hV, i, i', e⟩ := F.presheaf.germ_eq x hx hx s 0 (h.trans (map_zero _).symm)
  exact ⟨V, hV, i.le, e.trans (map_zero _)⟩

/-- Sections over `U`, as a functor. -/
private noncomputable def sec (U : Opens W) : QSheaf W ⥤ ModuleCat.{0} ℚ :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)

private instance (U : Opens W) : PreservesFiniteLimits (sec U) := by
  unfold sec; infer_instance

private instance (U : Opens W) : (sec U).PreservesZeroMorphisms := by
  refine ⟨fun _ _ ↦ ?_⟩
  rfl

private lemma ap_injective {F G : QSheaf W} (f : F ⟶ G) [Mono f] (U : Opens W) :
    Function.Injective (ap f U) :=
  (ModuleCat.mono_iff_injective ((sec U).map f)).1 inferInstance

end Sections

section Complex

variable {W : TopCat.{0}} (D : QCochain W) {i j k : ℤ}

private lemma exists_cycle (hk : j + 1 = k) (U : Opens W) (s : (D.X j).obj.obj (op U))
    (h : ap (D.d j k) U s = 0) :
    ∃ z : (D.cycles j).obj.obj (op U), ap (D.iCycles j) U z = s := by
  have e : (ShortComplex.mk (D.iCycles j) (D.d j k) (D.iCycles_d j k)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (D.cyclesIsKernel j k (by simpa using hk))
  have e' := e.map_of_mono_of_preservesKernel (sec U)
    (inferInstanceAs (Mono (D.iCycles j))) inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 e' s h

private lemma d_cycle (U : Opens W) (z : (D.cycles j).obj.obj (op U)) :
    ap (D.d j k) U (ap (D.iCycles j) U z) = 0 := by
  rw [← ap_comp, D.iCycles_d]
  rfl

/-- The class of a cocycle. -/
private noncomputable def cl (j : ℤ) (U : Opens W) :
    (D.cycles j).obj.obj (op U) →ₗ[ℚ] (D.homology j).obj.obj (op U) := ap (D.homologyπ j) U

private lemma cl_gm_eq_zero (hi : i + 1 = j) {U : Opens W} {x : W} (hx : x ∈ U)
    (z : (D.cycles j).obj.obj (op U)) : gm _ U x hx (cl D j U z) = 0 ↔
      ∃ (V : Opens W) (_ : x ∈ V) (hV : V ≤ U) (t : (D.X i).obj.obj (op V)),
        ap (D.d i j) V t = rs _ hV (ap (D.iCycles j) U z) := by
  have hi' : (ComplexShape.up ℤ).prev j = i := by simp [← hi]
  constructor
  · intro h
    have e : (ShortComplex.mk (D.toCycles i j) (D.homologyπ j)
        (D.toCycles_comp_homologyπ i j)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (D.homologyIsCokernel i j hi')
    have e' := e.map_of_epi_of_preservesCokernel (st x)
      (inferInstanceAs (Epi (D.homologyπ j))) inferInstance
    obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 e' (gm _ U x hx z)
      ((st_gm _ U hx z).trans h)
    obtain ⟨V, hV, t, rfl⟩ := exists_gm _ t
    have ht' : gm _ V x hV (ap (D.toCycles i j) V t) = gm _ U x hx z :=
      (st_gm _ V hV t).symm.trans ht
    have h0 : gm _ (V ⊓ U) x ⟨hV, hx⟩ (rs _ inf_le_left (ap (D.toCycles i j) V t) -
        rs _ inf_le_right z) = 0 := by
      have a := gm_rs _ (inf_le_left : V ⊓ U ≤ V) ⟨hV, hx⟩ (ap (D.toCycles i j) V t)
      have b := gm_rs _ (inf_le_right : V ⊓ U ≤ U) ⟨hV, hx⟩ z
      rw [map_sub, a, b, ht', sub_self]
    obtain ⟨V', hx', hV', h1⟩ := gm_eq_zero _ _ h0
    refine ⟨V', hx', hV'.trans inf_le_right, rs _ (hV'.trans inf_le_left) t, ?_⟩
    rw [map_sub, rs_rs, rs_rs, sub_eq_zero] at h1
    rw [← ap_rs, ← h1, ap_rs, ap_rs, ← ap_comp, D.toCycles_i]
  · rintro ⟨V, hV, hVU, t, ht⟩
    have : rs _ hVU z = ap (D.toCycles i j) V t := by
      apply ap_injective (D.iCycles j) V
      rw [ap_rs, ← ht, ← ap_comp, D.toCycles_i]
    rw [← gm_rs _ hVU hV, cl, ← ap_rs, this, ← ap_comp, D.toCycles_comp_homologyπ]
    exact map_zero _

private lemma exists_cl_gm {x : W} (g : (D.homology j).presheaf.stalk x) :
    ∃ (U : Opens W) (hx : x ∈ U) (z : (D.cycles j).obj.obj (op U)),
      gm _ U x hx (cl D j U z) = g := by
  have : Epi ((st x).map (D.homologyπ j)) := inferInstance
  obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this g
  obtain ⟨V, hV, t, rfl⟩ := exists_gm _ t
  exact ⟨V, hV, t, (st_gm _ V hV t).symm⟩

end Complex

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

namespace NearbyCyclesConstructibility

variable {E W : TopCat.{0}}

/-- Restriction of a global section of `F` to a section of its direct image. -/
private noncomputable def rr (q : E ⟶ W) (F : QSheaf E) (U : Opens W) :
    Sh.G F →ₗ[ℚ] ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) q).obj F).obj.obj (op U) :=
  Sh.res F ((Opens.map q).obj U)

private lemma rs_rr (q : E ⟶ W) (F : QSheaf E) {U V : Opens W} (h : V ≤ U) (s : Sh.G F) :
    rs _ h (rr q F U s) = rr q F V s :=
  Sh.res_res (F := F) (V := (Opens.map q).obj U) (W := (Opens.map q).obj V)
    (fun _ hy ↦ h hy) s

private lemma exists_rr (q : E ⟶ W) (F : QSheaf E) [F.IsFlasque] (U : Opens W)
    (t : ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) q).obj F).obj.obj (op U)) :
    ∃ s, rr q F U s = t :=
  Sh.exists_ext (F := F) (V := (Opens.map q).obj U) t

private lemma van_mem_comap (q : E ⟶ W) (F : QSheaf E) (x : W) (s : Sh.G F) :
    Sh.van F s ∈ (𝓝 x).comap q ↔ ∃ U : Opens W, x ∈ U ∧ rr q F U s = 0 := by
  constructor
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, hO, hO', hx⟩ := mem_nhds_iff.1 hA
    exact ⟨⟨O, hO'⟩, hx, Sh.res_eq_zero fun y hy ↦ h (hO hy)⟩
  · rintro ⟨U, hx, h⟩
    exact ⟨U, U.2.mem_nhds hx, Sh.subset_van (V := (Opens.map q).obj U) h⟩

variable (C : QCochain E) [hf : ∀ i, (C.X i).IsFlasque] (m : ℤ) (hm : IsZero (C.X m))
  (q : E ⟶ W)

omit hf in
private lemma ap_rr (n : ℕ) (U : Opens W) (s : Sh.G (C.X (m + n))) :
    ap (((cochainPushforward q).obj C).d (m + n) (m + ((n + 1 : ℕ) : ℤ))) U (rr q _ U s) =
      rr q _ U (Sh.dG C m n s) :=
  (Sh.res_dG C m n ((Opens.map q).obj U) s).symm

private lemma mem_Z_iff (n : ℕ) (x : W) (s : (Sh.toSC C m hm).S (n + 1)) :
    s ∈ (Sh.toSC C m hm).Z n ((𝓝 x).comap q) ↔ ∃ U : Opens W, x ∈ U ∧
      ap (((cochainPushforward q).obj C).d (m + ((n + 1 : ℕ) : ℤ))
        (m + ((n + 1 + 1 : ℕ) : ℤ))) U (rr q _ U s) = 0 := by
  refine (van_mem_comap q _ x (Sh.dG C m (n + 1) s)).trans ?_
  exact exists_congr fun U ↦ and_congr_right fun _ ↦
    iff_of_eq (congrArg (· = 0) (ap_rr C m q (n + 1) U s).symm)

private lemma mem_B_iff (n : ℕ) (x : W) (s : (Sh.toSC C m hm).S (n + 1)) :
    s ∈ (Sh.toSC C m hm).B n ((𝓝 x).comap q) ↔ ∃ U : Opens W, x ∈ U ∧
      ∃ t, ap (((cochainPushforward q).obj C).d (m + n)
        (m + ((n + 1 : ℕ) : ℤ))) U t = rr q _ U s := by
  constructor
  · intro h
    obtain ⟨v, hv, t, rfl⟩ := SC.mem_B.1 h
    obtain ⟨U, hx, hU⟩ := (van_mem_comap q _ x v).1 hv
    refine ⟨U, hx, rr q _ U t, ?_⟩
    refine (ap_rr C m q n U t).trans (Eq.trans ?_ (map_add _ v _).symm)
    exact (zero_add _).symm.trans
      (congrArg (· + rr q _ U ((Sh.toSC C m hm).d n t)) hU.symm)
  · rintro ⟨U, hx, t, ht⟩
    obtain ⟨t, rfl⟩ := exists_rr q _ U t
    refine SC.mem_B.2 ⟨s - (Sh.toSC C m hm).d n t, (van_mem_comap q _ x _).2 ⟨U, hx, ?_⟩, t,
      sub_add_cancel _ _⟩
    refine (map_sub _ s _).trans (sub_eq_zero.2 ?_)
    exact ht.symm.trans (ap_rr C m q n U t)

private lemma cl_eq_zero_iff (n : ℕ) {x : W} {U : Opens W} (hx : x ∈ U)
    (z : (((cochainPushforward q).obj C).cycles (m + ((n + 1 : ℕ) : ℤ))).obj.obj (op U))
    (s : (Sh.toSC C m hm).S (n + 1)) (hz : ap (HomologicalComplex.iCycles _ _) U z = rr q _ U s) :
    gm _ U x hx (cl _ _ U z) = 0 ↔ s ∈ (Sh.toSC C m hm).B n ((𝓝 x).comap q) := by
  rw [cl_gm_eq_zero (i := m + n) _ (by push_cast; ring), mem_B_iff]
  constructor
  · rintro ⟨V, hV, h, t, ht⟩
    exact ⟨V, hV, t, by rw [ht, hz]; exact rs_rr q _ h s⟩
  · rintro ⟨V, hV, t, ht⟩
    refine ⟨V ⊓ U, ⟨hV, hx⟩, inf_le_right, rs _ inf_le_left t, ?_⟩
    rw [ap_rs, ht, hz]
    exact (rs_rr q _ _ s).trans (rs_rr q _ _ s).symm

/-- The cohomology at `q⁻¹ (𝓝 x)` is the stalk of the cohomology of `q_* C`. -/
private lemma stalk_map (n : ℕ) (x : W) :
    ∃ f : (Sh.toSC C m hm).Z n ((𝓝 x).comap q) →ₗ[ℚ]
        (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ))).presheaf.stalk x,
      Function.Surjective f ∧
      (∀ s, f s = 0 ↔ s.1 ∈ (Sh.toSC C m hm).B n ((𝓝 x).comap q)) ∧
      ∀ (U : Opens W) (hx : x ∈ U)
        (z : (((cochainPushforward q).obj C).cycles (m + ((n + 1 : ℕ) : ℤ))).obj.obj (op U)) s,
        ap (HomologicalComplex.iCycles _ _) U z = rr q _ U s.1 →
          f s = gm _ U x hx (cl _ _ U z) := by
  let R : Submodule ℚ ((Sh.toSC C m hm).Z n ((𝓝 x).comap q) ×
      (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ))).presheaf.stalk x) :=
    { carrier := {p | ∃ (U : Opens W) (hx : x ∈ U) (z : _),
        ap (HomologicalComplex.iCycles _ _) U z = rr q _ U p.1.1 ∧
          gm _ U x hx (cl ((cochainPushforward q).obj C) _ U z) = p.2}
      zero_mem' := ⟨⊤, trivial, 0, by
        rw [map_zero]; exact (map_zero _).symm, by rw [map_zero, map_zero]; rfl⟩
      add_mem' := by
        rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨U, hx, z, hz, hz'⟩ ⟨V, hy, w, hw, hw'⟩
        refine ⟨U ⊓ V, ⟨hx, hy⟩, rs _ inf_le_left z + rs _ inf_le_right w, ?_, ?_⟩
        · rw [map_add, ap_rs, ap_rs, hz, hw]
          exact (congrArg₂ _ (rs_rr q _ _ _) (rs_rr q _ _ _)).trans (map_add _ a.1 b.1).symm
        · have h₁ := gm_rs _ (inf_le_left : U ⊓ V ≤ U) ⟨hx, hy⟩ (cl _ _ U z)
          have h₂ := gm_rs _ (inf_le_right : U ⊓ V ≤ V) ⟨hx, hy⟩ (cl _ _ V w)
          rw [map_add, map_add]
          refine congrArg₂ _ ?_ ?_
          · rw [← hz', ← h₁]; exact congrArg _ (ap_rs _ _ _)
          · rw [← hw', ← h₂]; exact congrArg _ (ap_rs _ _ _)
      smul_mem' := by
        rintro c ⟨a, a'⟩ ⟨U, hx, z, hz, hz'⟩
        refine ⟨U, hx, c • z, ?_, ?_⟩
        · rw [map_smul, hz]
          exact (map_smul _ c a.1).symm
        · rw [map_smul, map_smul, hz']; rfl }
  have hR : ∀ s, ∃ g, (s, g) ∈ R := fun s ↦ by
    obtain ⟨U, hx, hU⟩ := (mem_Z_iff C m hm q n x s.1).1 s.2
    obtain ⟨z, hz⟩ := exists_cycle _ (by push_cast; ring) U _ hU
    exact ⟨_, U, hx, z, hz, rfl⟩
  have hR₀ : ∀ s g, (s, g) ∈ R → (g = 0 ↔ s.1 ∈ (Sh.toSC C m hm).B n ((𝓝 x).comap q)) := by
    rintro s _ ⟨U, hx, z, hz, rfl⟩
    exact cl_eq_zero_iff C m hm q n hx z s.1 hz
  have hu : ∀ s g g', (s, g) ∈ R → (s, g') ∈ R → g = g' := fun s g g' h h' ↦ by
    have h₂ := R.sub_mem h h'
    rw [Prod.mk_sub_mk, sub_self] at h₂
    exact sub_eq_zero.1 ((hR₀ _ _ h₂).2 (zero_mem _))
  obtain ⟨f, hf'⟩ := linear_choice R hR
  refine ⟨f, fun g ↦ ?_, fun s ↦ hR₀ s _ (hf' s), fun U hx z s hz ↦
    hu s _ _ (hf' s) ⟨U, hx, z, hz, rfl⟩⟩
  obtain ⟨U, hx, z, rfl⟩ := exists_cl_gm _ g
  obtain ⟨s, hs⟩ := exists_rr q _ U (ap (HomologicalComplex.iCycles _ _) U z)
  have hsZ : s ∈ (Sh.toSC C m hm).Z n ((𝓝 x).comap q) :=
    (mem_Z_iff C m hm q n x s).2 ⟨U, hx, by rw [hs]; exact d_cycle _ U z⟩
  exact ⟨⟨s, hsZ⟩, hu _ _ _ (hf' _) ⟨U, hx, z, hs.symm, rfl⟩⟩

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

namespace NearbyCyclesConstructibility

/-- Linear choice of preimages. -/
private lemma lift_choice {P A B : Type} [AddCommGroup P] [Module ℚ P] [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (a : P →ₗ[ℚ] B) (b : A →ₗ[ℚ] B) (h : ∀ p, ∃ e, b e = a p) :
    ∃ f : P →ₗ[ℚ] A, ∀ p, b (f p) = a p := by
  obtain ⟨f, hf⟩ := linear_choice
    (LinearMap.ker (b ∘ₗ LinearMap.snd ℚ P A - a ∘ₗ LinearMap.fst ℚ P A)) fun p ↦ by
      obtain ⟨e, he⟩ := h p
      exact ⟨e, by simp [he]⟩
  exact ⟨f, fun p ↦ by simpa [sub_eq_zero] using hf p⟩

/-- A common neighbourhood for a finite-dimensional space. -/
private lemma exists_common {W : TopCat.{0}} {P : Type} [AddCommGroup P] [Module ℚ P]
    [FiniteDimensional ℚ P] (x₀ : W) (Q : Opens W → Submodule ℚ P)
    (hQ : ∀ U V, V ≤ U → Q U ≤ Q V) (h : ∀ p, ∃ V, x₀ ∈ V ∧ p ∈ Q V) :
    ∃ V, x₀ ∈ V ∧ ∀ p, p ∈ Q V := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℚ) (M := P)
  have key : ∀ T : Finset P, ∃ V, x₀ ∈ V ∧ ∀ p ∈ T, p ∈ Q V := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨⊤, trivial, by simp⟩
    | insert a T _ ih =>
      obtain ⟨V, hV, hT⟩ := ih
      obtain ⟨V', hV', ha⟩ := h a
      refine ⟨V ⊓ V', ⟨hV, hV'⟩, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hQ _ _ inf_le_right ha
      · exact hQ _ _ inf_le_left (hT p hp)
  obtain ⟨V, hV, hT⟩ := key S
  refine ⟨V, hV, fun p ↦ ?_⟩
  have : (⊤ : Submodule ℚ P) ≤ Q V := hS ▸ Submodule.span_le.2 hT
  exact this trivial

variable {E W : TopCat.{0}} (C : QCochain E) [∀ i, (C.X i).IsFlasque] (m : ℤ)
  (hm : IsZero (C.X m))

/-- Local constancy of the cohomology at the filters `q⁻¹ (𝓝 x)` gives it for `Hʲ(q_* C)`. -/
private theorem stLC_of_LC' (q : E ⟶ W) {l : Filter W} {x₀ : W} (hx : pure x₀ ≤ l) (hl : l ≤ 𝓝 x₀)
    (n : ℕ)
    (h : (Sh.toSC C m hm).LC n l (fun x ↦ (𝓝 x).comap q)) :
    StLC (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ))) l x₀ := by
  obtain ⟨M, hM, h⟩ := h.out
  let D := (cochainPushforward q).obj C
  let j : ℤ := m + ((n + 1 : ℕ) : ℤ)
  let r : ∀ U : Opens W, M →ₗ[ℚ] (D.X j).obj.obj (op U) := fun U ↦ rr q (C.X j) U ∘ₗ M.subtype
  have hMZ : M ≤ (Sh.toSC C m hm).Z n ((𝓝 x₀).comap q) := (hx h).2 ▸ le_sup_left
  obtain ⟨U, hU, hd⟩ := exists_common x₀
    (fun U ↦ LinearMap.ker (ap (D.d j (m + ((n + 1 + 1 : ℕ) : ℤ))) U ∘ₗ r U))
    (fun U V hVU p hp ↦ by
      have e : r V p = rs _ hVU (r U p) := (rs_rr q _ hVU _).symm
      have hp' : ap (D.d j (m + ((n + 1 + 1 : ℕ) : ℤ))) U (r U p) = 0 := hp
      change ap _ V (r V p) = 0
      rw [e, ap_rs, hp', map_zero])
    (fun p ↦ (mem_Z_iff C m hm q n x₀ p.1).1 (hMZ p.2))
  obtain ⟨φ, hφ⟩ := lift_choice (r U) (ap (D.iCycles j) U) fun p ↦
    exists_cycle D (by simp only [j]; push_cast; ring) U _ (hd p)
  refine ⟨U, hU, LinearMap.range (cl D j U ∘ₗ φ), inferInstance, ?_⟩
  filter_upwards [h, hl (U.2.mem_nhds hU)] with x ⟨h₁, h₂⟩ hxU
  refine ⟨hxU, (injective_iff_map_eq_zero _).2 ?_, fun g ↦ ?_⟩
  · rintro ⟨_, p, rfl⟩ hp
    have : p.1 ∈ M ⊓ (Sh.toSC C m hm).B n ((𝓝 x).comap q) :=
      ⟨p.2, (cl_eq_zero_iff C m hm q n hxU (φ p) p.1 (hφ p)).1 hp⟩
    rw [h₁, Submodule.mem_bot] at this
    have hp0 : p = 0 := Subtype.ext this
    subst hp0
    exact Subtype.ext (map_zero _)
  · obtain ⟨f, hf, hf₀, hf₁⟩ := stalk_map C m hm q n x
    obtain ⟨⟨s, hs⟩, rfl⟩ := hf g
    obtain ⟨p, hp, b, hb, rfl⟩ := Submodule.mem_sup.1 (h₂.ge hs)
    refine ⟨⟨_, ⟨p, hp⟩, rfl⟩, ?_⟩
    have hpZ : p ∈ (Sh.toSC C m hm).Z n ((𝓝 x).comap q) := h₂ ▸ Submodule.mem_sup_left hp
    have hbZ := SC.B_le_Z _ _ hb
    have e : f ⟨p + b, hs⟩ = f ⟨p, hpZ⟩ + f ⟨b, hbZ⟩ := map_add f ⟨p, hpZ⟩ ⟨b, hbZ⟩
    rw [e, (hf₀ ⟨b, hbZ⟩).2 hb, add_zero]
    exact (hf₁ U hxU (φ ⟨p, hp⟩) ⟨p, hpZ⟩ (hφ ⟨p, hp⟩)).symm

/-- The converse, for the direct image. -/
private theorem LC_of_stLC' (q : E ⟶ W) {l : Filter W} {x₀ : W} (hl : l ≤ 𝓝 x₀) (n : ℕ)
    (h : StLC (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ))) l x₀) :
    (Sh.toSC C m hm).LC n l (fun x ↦ (𝓝 x).comap q) := by
  obtain ⟨U, hU, M, hM, h⟩ := h
  let D := (cochainPushforward q).obj C
  let j : ℤ := m + ((n + 1 : ℕ) : ℤ)
  obtain ⟨V, hV, hd⟩ := exists_common x₀
    (fun V : Opens W ↦ (LinearMap.range (cl D j (V ⊓ U))).comap
      (rs (D.homology j) (inf_le_right : V ⊓ U ≤ U) ∘ₗ M.subtype))
    (fun V V' hVV p hp ↦ by
      obtain ⟨z, hz⟩ := hp
      refine ⟨rs _ (inf_le_inf_right U hVV) z, ?_⟩
      refine (ap_rs _ _ _).trans ((congrArg _ hz).trans ?_)
      exact rs_rs _ _ _ _)
    (fun p ↦ by
      obtain ⟨V, hV, z, hz⟩ := exists_cl_gm D (gm _ U x₀ hU p.1)
      have h₁ := gm_rs _ (inf_le_left : V ⊓ U ≤ V) ⟨hV, hU⟩ (cl D j V z)
      have h₂ := gm_rs _ (inf_le_right : V ⊓ U ≤ U) ⟨hV, hU⟩ p.1
      obtain ⟨V', hV', hle, e⟩ := gm_eq_zero (D.homology j) (⟨hV, hU⟩ : x₀ ∈ V ⊓ U)
        ((map_sub _ _ _).trans (sub_eq_zero.2 (h₁.trans (hz.trans h₂.symm))))
      have hle' : V' ⊓ U ≤ V' := inf_le_left
      refine ⟨V', hV', rs _ (hle'.trans (hle.trans inf_le_left)) z, ?_⟩
      refine (ap_rs _ _ _).trans ?_
      rw [map_sub, rs_rs, rs_rs, sub_eq_zero] at e
      have e' := congrArg (rs _ hle') e
      rw [rs_rs, rs_rs] at e'
      exact e')
  obtain ⟨ψ, hψ⟩ := lift_choice _ _ hd
  have hφ₀ : ∃ φ : M →ₗ[ℚ] (Sh.toSC C m hm).S (n + 1), ∀ p,
      rr q (C.X j) (V ⊓ U) (φ p) = ap (D.iCycles j) (V ⊓ U) (ψ p) :=
    lift_choice (ap (D.iCycles j) (V ⊓ U) ∘ₗ ψ) (rr q (C.X j) (V ⊓ U))
      fun p ↦ exists_rr q _ _ _
  obtain ⟨φ, hφ⟩ := hφ₀
  refine ⟨LinearMap.range φ, inferInstance, ?_⟩
  filter_upwards [h, hl ((V ⊓ U).2.mem_nhds ⟨hV, hU⟩)] with x ⟨hxU, hi, hs⟩ hx
  have hφZ : ∀ p, φ p ∈ (Sh.toSC C m hm).Z n ((𝓝 x).comap q) := fun p ↦
    (mem_Z_iff C m hm q n x (φ p)).2 ⟨V ⊓ U, hx, by
      rw [hφ]; exact d_cycle D (V ⊓ U) (ψ p)⟩
  have hg : ∀ p, gm _ (V ⊓ U) x hx (cl D j (V ⊓ U) (ψ p)) = gm _ U x hxU p.1 := fun p ↦ by
    rw [hψ p]
    exact gm_rs _ inf_le_right hx p.1
  constructor
  · rw [eq_bot_iff]
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    have h₀ := (cl_eq_zero_iff C m hm q n hx (ψ p) (φ p) (hφ p).symm).2 hp
    have : p = 0 := hi (((hg p).symm.trans h₀).trans (map_zero _).symm)
    rw [this, map_zero]
    exact zero_mem _
  · refine le_antisymm (sup_le ?_ (SC.B_le_Z _ _)) fun s hsZ ↦ ?_
    · rintro _ ⟨p, rfl⟩
      exact hφZ p
    · obtain ⟨f, -, hf₀, hf₁⟩ := stalk_map C m hm q n x
      obtain ⟨p, hp⟩ := hs (f ⟨s, hsZ⟩)
      have e : f ⟨φ p, hφZ p⟩ = f ⟨s, hsZ⟩ :=
        (hf₁ _ hx (ψ p) ⟨φ p, hφZ p⟩ (hφ p).symm).trans ((hg p).trans hp)
      have e₀ := (hf₀ (⟨s, hsZ⟩ - ⟨φ p, hφZ p⟩)).1 (by rw [map_sub, e, sub_self])
      rw [← add_sub_cancel (φ p) s]
      exact Submodule.add_mem_sup ⟨p, rfl⟩ e₀

/-- Vanishing of a stalk of `Hʲ(q_* C)`. -/
private theorem subsingleton_stalk' (q : E ⟶ W) (x : W) (n : ℕ)
    (h : (Sh.toSC C m hm).Z n ((𝓝 x).comap q) ≤ (Sh.toSC C m hm).B n ((𝓝 x).comap q)) :
    Subsingleton ((((cochainPushforward q).obj C).homology
      (m + ((n + 1 : ℕ) : ℤ))).presheaf.stalk x) := by
  obtain ⟨f, hf, hf₀, -⟩ := stalk_map C m hm q n x
  refine subsingleton_of_forall_eq 0 fun g ↦ ?_
  obtain ⟨s, rfl⟩ := hf g
  exact (hf₀ s).2 (h s.2)

/-- Vanishing of the cohomology sheaf of `q_* C` gives vanishing of the cohomology. -/
private theorem Z_le_B_of_isZero' (q : E ⟶ W) (n : ℕ)
    (h : IsZero (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ)))) (x : W) :
    (Sh.toSC C m hm).Z n ((𝓝 x).comap q) ≤ (Sh.toSC C m hm).B n ((𝓝 x).comap q) := by
  intro s hs
  obtain ⟨f, -, hf₀, -⟩ := stalk_map C m hm q n x
  have := ModuleCat.subsingleton_of_isZero
    ((MathlibExt.AlgebraicGeometry.BettiKunneth.st x).map_isZero h)
  exact (hf₀ ⟨s, hs⟩).1 (this.elim _ _)

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

namespace NearbyCyclesConstructibility

variable {E W : TopCat.{0}} (C : QCochain E) [∀ i, (C.X i).IsFlasque] (m : ℤ)
  (hm : IsZero (C.X m))

/-- Local constancy of the cohomology at the filters `q⁻¹ (𝓝 x)` gives it for `Hʲ(q_* C)`. -/
private theorem stLC_of_LC (q : E ⟶ W) {l : Filter W} {x₀ : W} (hx : pure x₀ ≤ l) (hl : l ≤ 𝓝 x₀)
    (n : ℕ)
    (h : (Sh.toSC C m hm).LC n l (fun x ↦ (𝓝 x).comap q)) :
    StLC (((cochainPushforward q).obj C).homology (m + ((n + 1 : ℕ) : ℤ))) l x₀ := by
  exact stLC_of_LC' C m hm q hx hl n h

/-- The converse for the complex itself. -/
private theorem LC_of_stLC {l : Filter E} {x₀ : E} (hl : l ≤ 𝓝 x₀) (n : ℕ)
    (h : StLC (C.homology (m + ((n + 1 : ℕ) : ℤ))) l x₀) :
    (Sh.toSC C m hm).LC n l 𝓝 := by
  have h' : StLC (((cochainPushforward (𝟙 E)).obj C).homology (m + ((n + 1 : ℕ) : ℤ))) l x₀ := by
    rw [push_id]
    exact h
  simpa only [TopCat.hom_id, ContinuousMap.coe_id, comap_id] using
    LC_of_stLC' C m hm (𝟙 E) hl n h'

/-- Vanishing of a stalk of `Hʲ(q_* C)`. -/
private theorem subsingleton_stalk (q : E ⟶ W) (x : W) (n : ℕ)
    (h : (Sh.toSC C m hm).Z n ((𝓝 x).comap q) ≤ (Sh.toSC C m hm).B n ((𝓝 x).comap q)) :
    Subsingleton ((((cochainPushforward q).obj C).homology
      (m + ((n + 1 : ℕ) : ℤ))).presheaf.stalk x) := by
  exact subsingleton_stalk' C m hm q x n h

/-- Vanishing of the cohomology sheaf gives vanishing of the cohomology at every point. -/
private theorem Z_le_B_of_isZero (n : ℕ) (h : IsZero (C.homology (m + ((n + 1 : ℕ) : ℤ)))) (x : E) :
    (Sh.toSC C m hm).Z n (𝓝 x) ≤ (Sh.toSC C m hm).B n (𝓝 x) := by
  have h' : IsZero (((cochainPushforward (𝟙 E)).obj C).homology (m + ((n + 1 : ℕ) : ℤ))) := by
    rw [push_id]
    exact h
  simpa only [TopCat.hom_id, ContinuousMap.coe_id, comap_id] using
    Z_le_B_of_isZero' C m hm (𝟙 E) n h' x

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth (st pb pf pbAdj stPull stPush stPull_hom_app
  isIso_of_st)

namespace NearbyCyclesConstructibility

variable {Z W : TopCat.{0}} {V₀ : Type} [AddCommGroup V₀] [Module ℚ V₀]

/-- Germs are natural in the sheaf. -/
private lemma gm_map {F G : QSheaf Z} (e : F ⟶ G) (U : Opens Z) (x : Z) (hx : x ∈ U)
    (s : F.obj.obj (op U)) :
    gm G U x hx ((e.hom.app (op U)).hom s) = ((st x).map e).hom (gm F U x hx s) :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx e.hom s).symm

/-- Germs are compatible with restriction. -/
private lemma gm_res (F : QSheaf Z) {U V : Opens Z} (h : V ≤ U) (x : Z) (hx : x ∈ V)
    (s : F.obj.obj (op U)) :
    gm F V x hx ((F.obj.map (homOfLE h).op).hom s) = gm F U x (h hx) s :=
  TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE h) x hx s

private lemma bij_congr {A B : Type*} {f g : A → B} (h : Function.Bijective f) (e : ∀ v, f v = g v)
    :
    Function.Bijective g :=
  funext e ▸ h

private lemma bijective_of_isIso {A B : ModuleCat.{0} ℚ} (g : A ⟶ B) [IsIso g] :
    Function.Bijective g.hom :=
  ConcreteCategory.bijective_of_isIso g

/-- Local constancy, stated for a linear map instead of a submodule. -/
private lemma StLC.of_map {F : QSheaf Z} {l : Filter Z} {x₀ : Z} [FiniteDimensional ℚ V₀] (U :
    Opens Z)
    (hU : x₀ ∈ U) (φ : V₀ →ₗ[ℚ] F.obj.obj (op U))
    (h : ∀ᶠ x in l, ∃ hx : x ∈ U, Function.Bijective (gm F U x hx ∘ₗ φ)) : StLC F l x₀ := by
  refine ⟨U, hU, LinearMap.range φ, inferInstance, h.mono fun x ⟨hx, h⟩ ↦ ⟨hx, ?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, v, rfl⟩ hv
    have : v = 0 := (injective_iff_map_eq_zero _).1 h.1 v hv
    subst this
    simp
  · intro y
    obtain ⟨v, rfl⟩ := h.2 y
    exact ⟨⟨φ v, v, rfl⟩, rfl⟩

/-- Families of sections with the same germs at a point have the same germs nearby. -/
private lemma gm_eq_near (F : QSheaf Z) [FiniteDimensional ℚ V₀] {U U' : Opens Z} {x₀ : Z} (h : x₀
    ∈ U)
    (h' : x₀ ∈ U') (φ : V₀ →ₗ[ℚ] F.obj.obj (op U)) (ψ : V₀ →ₗ[ℚ] F.obj.obj (op U'))
    (he : ∀ v, gm F U x₀ h (φ v) = gm F U' x₀ h' (ψ v)) :
    ∀ᶠ x in 𝓝 x₀, ∀ (hx : x ∈ U) (hx' : x ∈ U') (v : V₀),
      gm F U x hx (φ v) = gm F U' x hx' (ψ v) := by
  let b := Module.finBasis ℚ V₀
  have hb : ∀ i, ∀ᶠ x in 𝓝 x₀, ∀ (hx : x ∈ U) (hx' : x ∈ U'),
      gm F U x hx (φ (b i)) = gm F U' x hx' (ψ (b i)) := by
    intro i
    obtain ⟨W, hW, i₁, i₂, e⟩ :=
      TopCat.Presheaf.germ_eq F.presheaf x₀ h h' (φ (b i)) (ψ (b i)) (he (b i))
    filter_upwards [W.isOpen.mem_nhds hW] with x hx h₁ h₂
    rw [← gm_res F i₁.le x hx, ← gm_res F i₂.le x hx]
    exact congrArg (gm F W x hx) e
  filter_upwards [eventually_all.2 hb] with x hx h₁ h₂ v
  exact LinearMap.congr_fun (b.ext (f₁ := gm F U x h₁ ∘ₗ φ) (f₂ := gm F U' x h₂ ∘ₗ ψ)
    fun i ↦ hx i h₁ h₂) v

/-- A finite-dimensional family of germs lifts to a family of sections. -/
private lemma exists_lift (F : QSheaf Z) [FiniteDimensional ℚ V₀] (x₀ : Z)
    (g : V₀ →ₗ[ℚ] F.presheaf.stalk x₀) :
    ∃ (U : Opens Z) (h : x₀ ∈ U) (φ : V₀ →ₗ[ℚ] F.obj.obj (op U)),
      ∀ v, gm F U x₀ h (φ v) = g v := by
  let b := Module.finBasis ℚ V₀
  choose U hU s hs using fun i ↦ TopCat.Presheaf.exists_germ_eq F.presheaf (g (b i))
  have hle : ∀ i, (⨅ i, U i) ≤ U i := fun i ↦ iInf_le U i
  have hx : x₀ ∈ ⨅ i, U i := by
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.2 hU
  refine ⟨⨅ i, U i, hx, b.constr ℚ fun i ↦ (F.obj.map (homOfLE (hle i)).op).hom (s i),
    fun v ↦ ?_⟩
  refine LinearMap.congr_fun (b.ext (f₁ := gm F _ x₀ hx ∘ₗ b.constr ℚ _) (f₂ := g) fun i ↦ ?_) v
  rw [LinearMap.comp_apply, b.constr_basis, gm_res]
  exact hs i

/-- The section of the inverse image defined by a section. -/
private noncomputable def pullS (q : Z ⟶ W) (F : QSheaf W) (U : Opens W) :
    F.obj.obj (op U) →ₗ[ℚ]
      ((pullback ℚ q).obj F).obj.obj (op ((Opens.map q).obj U)) :=
  (((pbAdj q).unit.app F).hom.app (op U)).hom

/-- The germ of a pulled back section is the pulled back germ. -/
private lemma gm_pull (q : Z ⟶ W) (F : QSheaf W) (U : Opens W) (x : Z) (hx : q x ∈ U)
    (s : F.obj.obj (op U)) :
    gm ((pullback ℚ q).obj F) ((Opens.map q).obj U) x hx (pullS q F U s) =
      ((stPull q x).hom.app F).hom (gm F U (q x) hx s) := by
  rw [stPull_hom_app]
  have h₁ := gm_map ((pbAdj q).unit.app F) U (q x) hx s
  have h₂ := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} ℚ) q
    ((pb q).obj F).obj U x hx) (pullS q F U s)
  refine h₂.symm.trans ?_
  exact congrArg (fun t ↦ (stPush q x ((pb q).obj F)).hom t) h₁

private lemma stPull_bijective (q : Z ⟶ W) (F : QSheaf W) (x : Z) :
    Function.Bijective ((stPull q x).hom.app F).hom :=
  bijective_of_isIso _

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth (st pb pf pbAdj stPull stPush stPull_hom_app
  isIso_of_st)

namespace NearbyCyclesConstructibility

/-- The constant sheaf. -/
private noncomputable abbrev cst (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) : QSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).obj V

/-- Constant sheaves are left adjoint to global sections. -/
private noncomputable abbrev cstAdj (X : TopCat.{0}) :=
  constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) (isTerminalTop (α := Opens X))

/-- The constant sections of a constant sheaf. -/
private noncomputable def cstS (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) :
    V →ₗ[ℚ] (cst X V).obj.obj (op ⊤) :=
  ((cstAdj X).unit.app V).hom

private lemma germ_const_bijective (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) (x : X) :
    Function.Bijective
      (TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj V) ⊤ x trivial).hom := by
  constructor
  · intro s t h
    obtain ⟨W, hW, i₁, i₂, e⟩ :=
      TopCat.Presheaf.germ_eq ((Functor.const (Opens X)ᵒᵖ).obj V) x trivial trivial s t h
    exact e
  · intro t
    obtain ⟨U, hU, s, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq ((Functor.const (Opens X)ᵒᵖ).obj V) t
    exact ⟨s, (TopCat.Presheaf.germ_res_apply ((Functor.const (Opens X)ᵒᵖ).obj V)
      (homOfLE le_top : U ⟶ ⊤) x hU s).symm⟩

/-- The germ map on global constant sections of a constant sheaf is bijective at every point. -/
private lemma gm_cstS_bijective (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) (x : X) :
    Function.Bijective (gm (cst X V) ⊤ x trivial ∘ₗ cstS X V) := by
  let P := (Functor.const (Opens X)ᵒᵖ).obj V
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} ℚ) P
  refine bij_congr ((bijective_of_isIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map
    (toSheafify (Opens.grothendieckTopology X) P))).comp (germ_const_bijective X V x)) fun v ↦ ?_
  have e : cstS X V v = ((toSheafify (Opens.grothendieckTopology X) P).app (op ⊤)).hom v := by
    simp [cstS, cstAdj, constantSheafAdj, P]
  rw [LinearMap.comp_apply, e]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial
    (toSheafify (Opens.grothendieckTopology X) P) v

/-- A map to the global sections that is bijective on all germs trivialises a sheaf. -/
private lemma nonempty_iso_cst {X : TopCat.{0}} (H : QSheaf X) (V : ModuleCat.{0} ℚ)
    (φ : V →ₗ[ℚ] H.obj.obj (op ⊤))
    (h : ∀ x, Function.Bijective (gm H ⊤ x trivial ∘ₗ φ)) : Nonempty (H ≅ cst X V) := by
  let a : cst X V ⟶ H := ((cstAdj X).homEquiv V H).symm (ModuleCat.ofHom φ)
  have ha : ∀ v, (a.hom.app (op ⊤)).hom (cstS X V v) = φ v := by
    intro v
    have h₁ := ((cstAdj X).homEquiv V H).apply_symm_apply (ModuleCat.ofHom φ)
    rw [Adjunction.homEquiv_unit] at h₁
    exact ConcreteCategory.congr_hom h₁ v
  have : IsIso a := isIso_of_st a fun x ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (Function.Bijective.of_comp_iff _ (gm_cstS_bijective X V x)).1
      (bij_congr (h x) fun v ↦ ?_)
    refine Eq.trans ?_ (gm_map a ⊤ x trivial (cstS X V v))
    rw [ha]
    rfl
  exact ⟨(asIso a).symm⟩

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth (st pb pf pbAdj stPull stPush stPull_hom_app
  isIso_of_st)

namespace NearbyCyclesConstructibility

variable {Z : TopCat.{0}} {l : Filter Z} {x₀ : Z}

/-- Local constancy makes the stalk at the base point finite-dimensional. -/
private lemma StLC.finite {F : QSheaf Z} (hl : pure x₀ ≤ l) (h : StLC F l x₀) :
    FiniteDimensional ℚ (F.presheaf.stalk x₀) := by
  obtain ⟨U, hU, M, hM, h⟩ := h
  obtain ⟨hx, hb⟩ : ∃ hx : x₀ ∈ U, Function.Bijective (gm F U x₀ hx ∘ₗ M.subtype) := hl h
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ hb)

/-- Under local constancy every family of sections representing the stalk at the base point
represents the stalks along the filter. -/
private lemma StLC.bijective {F : QSheaf Z} (hl : pure x₀ ≤ l) (hl' : l ≤ 𝓝 x₀) (h : StLC F l x₀)
    {U : Opens Z} (hU : x₀ ∈ U) (ψ : F.presheaf.stalk x₀ →ₗ[ℚ] F.obj.obj (op U))
    (hψ : ∀ v, gm F U x₀ hU (ψ v) = v) :
    ∀ᶠ x in l, ∃ hx : x ∈ U, Function.Bijective (gm F U x hx ∘ₗ ψ) := by
  obtain ⟨U', hU', M, hM, h⟩ := h
  obtain ⟨hx₀, hb⟩ : ∃ hx : x₀ ∈ U', Function.Bijective (gm F U' x₀ hx ∘ₗ M.subtype) := hl h
  have hn := gm_eq_near F hU' hU M.subtype (ψ ∘ₗ gm F U' x₀ hU' ∘ₗ M.subtype)
    fun v ↦ (hψ _).symm
  filter_upwards [h, hl' hn, hl' (U.isOpen.mem_nhds hU)] with x ⟨hx, hbx⟩ hnx hxU
  refine ⟨hxU, (Function.Bijective.of_comp_iff _ hb).1 (bij_congr hbx fun v ↦ ?_)⟩
  exact hnx hx hxU v

/-- Representing sections are compatible with a morphism of sheaves near the base point. -/
private lemma near_comm {F G : QSheaf Z} (a : F ⟶ G) [FiniteDimensional ℚ (F.presheaf.stalk x₀)]
    {U U' : Opens Z} (hU : x₀ ∈ U) (hU' : x₀ ∈ U')
    (ψ : F.presheaf.stalk x₀ →ₗ[ℚ] F.obj.obj (op U)) (hψ : ∀ v, gm F U x₀ hU (ψ v) = v)
    (ψ' : G.presheaf.stalk x₀ →ₗ[ℚ] G.obj.obj (op U')) (hψ' : ∀ v, gm G U' x₀ hU' (ψ' v) = v) :
    ∀ᶠ x in 𝓝 x₀, ∀ (hx : x ∈ U) (hx' : x ∈ U'),
      ((st x).map a).hom ∘ₗ gm F U x hx ∘ₗ ψ = (gm G U' x hx' ∘ₗ ψ') ∘ₗ ((st x₀).map a).hom := by
  have hn := gm_eq_near G hU hU' ((a.hom.app (op U)).hom ∘ₗ ψ) (ψ' ∘ₗ ((st x₀).map a).hom)
    fun v ↦ by
      refine (gm_map a U x₀ hU (ψ v)).trans ?_
      exact (congrArg _ (hψ v)).trans (hψ' _).symm
  filter_upwards [hn] with x hn hx hx'
  refine LinearMap.ext fun v ↦ ?_
  exact (gm_map a U x hx (ψ v)).symm.trans (hn hx hx' v)

private lemma StLC.five_aux {F₀ F₁ F₂ F₃ F₄ : QSheaf Z} (a₀ : F₀ ⟶ F₁) (a₁ : F₁ ⟶ F₂) (a₂ : F₂ ⟶ F₃)
    (a₃ : F₃ ⟶ F₄) (e₀ : ∀ x, Function.Exact ((st x).map a₀).hom ((st x).map a₁).hom)
    (e₁ : ∀ x, Function.Exact ((st x).map a₁).hom ((st x).map a₂).hom)
    (e₂ : ∀ x, Function.Exact ((st x).map a₂).hom ((st x).map a₃).hom)
    (hl : pure x₀ ≤ l) (hl' : l ≤ 𝓝 x₀) (h₀ : StLC F₀ l x₀) (h₁ : StLC F₁ l x₀)
    (h₃ : StLC F₃ l x₀) (h₄ : StLC F₄ l x₀) : StLC F₂ l x₀ := by
  have f₀ := h₀.finite hl
  have f₁ := h₁.finite hl
  have f₃ := h₃.finite hl
  have f₄ := h₄.finite hl
  have f₂ : FiniteDimensional ℚ (F₂.presheaf.stalk x₀) := by
    have n₁ : IsNoetherian ℚ ((st x₀).obj F₁) :=
      (inferInstance : IsNoetherian ℚ (F₁.presheaf.stalk x₀))
    have n₃ : IsNoetherian ℚ ((st x₀).obj F₃) :=
      (inferInstance : IsNoetherian ℚ (F₃.presheaf.stalk x₀))
    have n₂ : IsNoetherian ℚ ((st x₀).obj F₂) :=
      isNoetherian_of_range_eq_ker ((st x₀).map a₁).hom ((st x₀).map a₂).hom
        (LinearMap.exact_iff.1 (e₁ x₀)).symm
    exact (inferInstance : Module.Finite ℚ ((st x₀).obj F₂))
  obtain ⟨U₀, u₀, ψ₀, k₀⟩ := exists_lift F₀ x₀ LinearMap.id
  obtain ⟨U₁, u₁, ψ₁, k₁⟩ := exists_lift F₁ x₀ LinearMap.id
  obtain ⟨U₂, u₂, ψ₂, k₂⟩ := exists_lift F₂ x₀ LinearMap.id
  obtain ⟨U₃, u₃, ψ₃, k₃⟩ := exists_lift F₃ x₀ LinearMap.id
  obtain ⟨U₄, u₄, ψ₄, k₄⟩ := exists_lift F₄ x₀ LinearMap.id
  refine StLC.of_map U₂ u₂ ψ₂ ?_
  filter_upwards [h₀.bijective hl hl' u₀ ψ₀ k₀, h₁.bijective hl hl' u₁ ψ₁ k₁,
    h₃.bijective hl hl' u₃ ψ₃ k₃, h₄.bijective hl hl' u₄ ψ₄ k₄, hl' (U₂.isOpen.mem_nhds u₂),
    hl' (near_comm a₀ u₀ u₁ ψ₀ k₀ ψ₁ k₁), hl' (near_comm a₁ u₁ u₂ ψ₁ k₁ ψ₂ k₂),
    hl' (near_comm a₂ u₂ u₃ ψ₂ k₂ ψ₃ k₃), hl' (near_comm a₃ u₃ u₄ ψ₃ k₃ ψ₄ k₄)]
    with x ⟨x₀, b₀⟩ ⟨x₁, b₁⟩ ⟨x₃, b₃⟩ ⟨x₄, b₄⟩ x₂ c₀ c₁ c₂ c₃
  exact ⟨x₂, LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _ (c₀ x₀ x₁) (c₁ x₁ x₂) (c₂ x₂ x₃) (c₃ x₃ x₄) (e₀ _) (e₁ _) (e₂ _)
    (e₀ x) (e₁ x) (e₂ x) b₀.2 b₁ b₃ b₄.1⟩

/-- Exactness of sheaves gives exactness on stalks. -/
private lemma exact_st (S : ShortComplex (QSheaf Z)) (hS : S.Exact) (x : Z) :
    Function.Exact ((st x).map S.f).hom ((st x).map S.g).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.map (st x))

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth (st stPull)

namespace NearbyCyclesConstructibility

private lemma StLC.of_iso {Z : TopCat.{0}} {F G : QSheaf Z} (e : F ≅ G) {l : Filter Z} {x₀ : Z}
    (h : StLC F l x₀) : StLC G l x₀ := by
  obtain ⟨U, hU, M, hM, h⟩ := h
  refine StLC.of_map U hU ((e.hom.hom.app (op U)).hom ∘ₗ M.subtype) (h.mono fun x ⟨hx, h⟩ ↦
    ⟨hx, ?_⟩)
  refine bij_congr ((bijective_of_isIso ((st x).map e.hom)).comp h) fun v ↦ ?_
  exact (gm_map e.hom U x hx v.1).symm

private theorem StLC.pullback {E W : TopCat.{0}} (q : E ⟶ W) {F : QSheaf W} {l : Filter W}
    {l' : Filter E} {y₀ : E} (hl : Tendsto q l' l) (h : StLC F l (q y₀)) :
    StLC ((pullback ℚ q).obj F) l' y₀ := by
  obtain ⟨U, hU, M, hM, h⟩ := h
  refine StLC.of_map ((Opens.map q).obj U) hU (pullS q F U ∘ₗ M.subtype)
    ((hl.eventually h).mono fun x ⟨hx, h⟩ ↦ ⟨hx, ?_⟩)
  refine bij_congr ((stPull_bijective q F x).comp h) fun v ↦ ?_
  exact (gm_pull q F U x hx v.1).symm

private theorem stLC_of_localSystem {T Z : TopCat.{0}} (f : T ⟶ Z) (hf : IsInducing f) (F : QSheaf
    Z)
    (h : IsFiniteRankLocalSystem ℚ T ((pullback ℚ f).obj F)) (t : T) :
    StLC F ((𝓝 t).map f) (f t) := by
  have _ := hf
  obtain ⟨V, ht, V₀, hV₀, ⟨e⟩⟩ := h t
  let j : TopCat.of V ⟶ T := openInclusion T V
  let G : QSheaf T := (pullback ℚ f).obj F
  let H : QSheaf (TopCat.of V) := (pullback ℚ j).obj G
  let t' : TopCat.of V := ⟨t, ht⟩
  let φ : V₀ →ₗ[ℚ] H.obj.obj (op ⊤) := (e.inv.hom.app (op ⊤)).hom ∘ₗ cstS _ V₀
  have hφ : ∀ x, Function.Bijective (gm H ⊤ x trivial ∘ₗ φ) := fun x ↦ by
    refine bij_congr ((bijective_of_isIso ((st x).map e.inv)).comp (gm_cstS_bijective _ V₀ x))
      fun v ↦ ?_
    exact (gm_map e.inv ⊤ x trivial (cstS _ V₀ v)).symm
  let c (x : TopCat.of V) : F.presheaf.stalk (f (j x)) →ₗ[ℚ] H.presheaf.stalk x :=
    ((stPull j x).hom.app G).hom ∘ₗ ((stPull f (j x)).hom.app F).hom
  have hc : ∀ x, Function.Bijective (c x) := fun x ↦
    (stPull_bijective j G x).comp (stPull_bijective f F (j x))
  obtain ⟨U, hU, ψ, hψ⟩ := exists_lift F (f t)
    ((LinearEquiv.ofBijective (c t') (hc t')).symm.toLinearMap ∘ₗ gm H ⊤ t' trivial ∘ₗ φ)
  let ψ' := pullS j G _ ∘ₗ pullS f F U ∘ₗ ψ
  have key : ∀ (x : TopCat.of V) (hx : f (j x) ∈ U) (v : V₀),
      gm H _ x hx (ψ' v) = c x (gm F U _ hx (ψ v)) := fun x hx v ↦ by
    refine (gm_pull j G _ x hx _).trans ?_
    exact congrArg _ (gm_pull f F U (j x) hx _)
  have hn := gm_eq_near H (x₀ := t') trivial hU φ ψ' fun v ↦ by
    refine Eq.trans ?_ (key t' hU v).symm
    refine Eq.trans ?_ (congrArg (c t') (hψ v)).symm
    exact ((LinearEquiv.ofBijective (c t') (hc t')).apply_symm_apply _).symm
  refine StLC.of_map U hU ψ ?_
  rw [eventually_map, ← map_nhds_subtype_coe_eq_nhds ht (V.isOpen.mem_nhds ht), eventually_map]
  have hU' : ∀ᶠ x : TopCat.of V in 𝓝 t', f (j x) ∈ U :=
    ((Opens.map j).obj ((Opens.map f).obj U)).isOpen.mem_nhds hU
  filter_upwards [hn, hU'] with x hx hxU
  refine ⟨hxU, ?_⟩
  refine (Function.Bijective.of_comp_iff' (hc x) _).1 (bij_congr (hφ x) fun v ↦ ?_)
  exact (hx trivial hxU v).trans (key x hxU v)

private theorem localSystem_of_stLC {T Z : TopCat.{0}} (f : T ⟶ Z) (F : QSheaf Z)
    (h : ∀ t, StLC F ((𝓝 t).map f) (f t)) :
    IsFiniteRankLocalSystem ℚ T ((pullback ℚ f).obj F) := by
  intro t
  obtain ⟨U, hU, M, hM, h⟩ := StLC.pullback f tendsto_map (h t)
  obtain ⟨S, hS, hSo, ht⟩ := eventually_nhds_iff.1 h
  let V : Opens T := ⟨S, hSo⟩
  let j : TopCat.of V ⟶ T := openInclusion T V
  let G : QSheaf T := (pullback ℚ f).obj F
  have hV : (Opens.map j).obj U = ⊤ := top_unique fun x _ ↦ (hS x.1 x.2).1
  refine ⟨V, ht, ModuleCat.of ℚ M, hM, ?_⟩
  let H : QSheaf (TopCat.of V) := (pullback ℚ j).obj G
  let r : H.obj.obj (op ((Opens.map j).obj U)) →ₗ[ℚ] H.obj.obj (op ⊤) :=
    (H.obj.map (homOfLE hV.ge).op).hom
  refine nonempty_iso_cst H (ModuleCat.of ℚ M) (r ∘ₗ pullS j G U ∘ₗ M.subtype) fun x ↦ ?_
  obtain ⟨hx, hb⟩ := hS x.1 x.2
  refine bij_congr ((stPull_bijective j G x).comp hb) fun v ↦ ?_
  refine (gm_pull j G U x hx v.1).symm.trans ?_
  exact (gm_res H hV.ge x trivial _).symm

/-- Five-term closure. -/
private theorem StLC.five {Z : TopCat.{0}} (S : ComposableArrows (QSheaf Z) 4) (hS : S.Exact)
    {l : Filter Z} {x₀ : Z} (hl : pure x₀ ≤ l) (hl' : l ≤ 𝓝 x₀)
    (h₀ : StLC (S.obj 0) l x₀) (h₁ : StLC (S.obj 1) l x₀) (h₃ : StLC (S.obj 3) l x₀)
    (h₄ : StLC (S.obj 4) l x₀) : StLC (S.obj 2) l x₀ :=
  StLC.five_aux (S.map' 0 1) (S.map' 1 2) (S.map' 2 3) (S.map' 3 4)
    (exact_st _ (hS.exact 0)) (exact_st _ (hS.exact 1)) (exact_st _ (hS.exact 2)) hl hl' h₀ h₁ h₃ h₄

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

section General

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Quasi-isomorphic K-injective complexes are related by a homotopy equivalence. -/
private lemma exists_homotopyEquivalence_of_isKInjective {P I J : CochainComplex C ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : P ⟶ I) (g : P ⟶ J) [QuasiIso f] [QuasiIso g] :
    ∃ h : I ⟶ J, HomologicalComplex.homotopyEquivalences C (.up ℤ) h := by
  let e : DerivedCategory.Q.obj I ≅ DerivedCategory.Q.obj J :=
    (asIso (DerivedCategory.Q.map f)).symm ≪≫ asIso (DerivedCategory.Q.map g)
  let c := DerivedCategory.quotientCompQhIso C
  obtain ⟨h', hh'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (.up ℤ)).obj I) J).2 (c.hom.app I ≫ e.hom ≫ c.inv.app J)
  obtain ⟨h, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective h'
  refine ⟨h, (CochainComplex.IsKInjective.quasiIso_iff h).1 ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have : DerivedCategory.Q.map h = e.hom := by
    rw [← cancel_epi (c.hom.app I), ← DerivedCategory.quotientCompQhIso_hom_naturality, hh']
    simp [c]
  rw [this]
  infer_instance

/-- An exact functor commutes with the homology of complexes. -/
private lemma nonempty_homology_map_iso (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (L : CochainComplex C ℤ) (j : ℤ) :
    Nonempty (((F.mapHomologicalComplex (.up ℤ)).obj L).homology j ≅ F.obj (L.homology j)) :=
  ⟨(F.mapHomologicalComplexHomologyIso (.up ℤ) j).app L⟩

/-- The homology of an object of the derived category, in terms of a representative. -/
private noncomputable def homologyQIso (L : CochainComplex C ℤ) (j : ℤ) :
    (DerivedCategory.homologyFunctor C j).obj (DerivedCategory.Q.obj L) ≅ L.homology j :=
  (DerivedCategory.homologyFunctorFactors C j).app L

end General

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

/-- The homology of the inverse image of a complex of sheaves. -/
private lemma nonempty_homology_cochainPullback {Z W : TopCat.{0}} (f : Z ⟶ W) (L : QCochain W) (j
    : ℤ) :
    Nonempty (((cochainPullback f).obj L).homology j ≅ (pullback ℚ f).obj (L.homology j)) :=
  nonempty_homology_map_iso (pullback ℚ f) L j

/-- The homology of the derived inverse image. -/
private lemma nonempty_homology_derivedPullback {Z W : TopCat.{0}} (f : Z ⟶ W) (K : QDerived W) (j
    : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ j).obj ((derivedPullback ℚ f).obj K) ≅
      (pullback ℚ f).obj ((DerivedCategory.homologyFunctor _ j).obj K)) := by
  let L := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨a⟩ := nonempty_homology_cochainPullback f L j
  exact ⟨(DerivedCategory.homologyFunctor _ j).mapIso ((derivedPullback ℚ f).mapIso e.symm ≪≫
    (pullback ℚ f).mapDerivedCategoryFactors.app L) ≪≫ homologyQIso _ j ≪≫ a ≪≫
      (pullback ℚ f).mapIso ((homologyQIso L j).symm ≪≫
        (DerivedCategory.homologyFunctor _ j).mapIso e)⟩

/-- A complex of sheaves with homology bounded below has a bounded below resolution by
flasque sheaves which is K-injective. -/
private lemma exists_flasque_resolution {Z : TopCat.{0}} (P : QCochain Z) (a : ℤ)
    (hP : ∀ j < a, IsZero (P.homology j)) :
    ∃ (C : QCochain Z) (f : P ⟶ C), QuasiIso f ∧ C.IsKInjective ∧ (∀ i, (C.X i).IsFlasque) ∧
      ∀ i ≤ a - 1, IsZero (C.X i) := by
  have : P.IsGE a := (P.isGE_iff a).2 fun i hi ↦ (P.exactAt_iff_isZero_homology i).2 (hP i hi)
  obtain ⟨C, f, hf, hC, hC'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (P.truncGE a) a
  refine ⟨C, P.πTruncGE a ≫ f, inferInstance, C.isKInjective_of_injective a, fun i ↦ ?_,
    fun i hi ↦ C.isZero_of_isStrictlyGE a i (by lia)⟩
  exact _root_.MathlibExt.Topology.Sheaves.isFlasque_of_injective (C.X i)

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

variable {X : ComplexScheme} {s : Γ(X.left, ⊤)} (A : ZeroFiber X s)
  (R : FunctorialResolution (exponentialCover X s)) (K : QDerived (space X))

set_option maxSynthPendingDepth 3 in
/-- A bounded below flasque model computing the nearby cycles. -/
private theorem exists_flasque_model
    (hK : ∃ a : ℤ, ∀ j < a, IsZero ((DerivedCategory.homologyFunctor _ j).obj K)) :
    ∃ (C : QCochain (exponentialCover X s)) (m : ℤ), (∀ i, (C.X i).IsFlasque) ∧
      (∀ i ≤ m, IsZero (C.X i)) ∧
      (∀ j, Nonempty (C.homology j ≅ (pullback ℚ (coverProjection X s)).obj
        ((DerivedCategory.homologyFunctor _ j).obj K))) ∧
      ∀ j, Nonempty ((DerivedCategory.homologyFunctor _ j).obj ((nearbyFunctor A R).obj K) ≅
        (pullback ℚ (spaceMap A.i)).obj
          (((cochainPushforward (coverProjection X s)).obj C).homology j)) := by
  obtain ⟨a, ha⟩ := hK
  let q := coverProjection X s
  let L := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let P := (cochainPullback q).obj L
  have hP : ∀ j, Nonempty (P.homology j ≅ (pullback ℚ q).obj
      ((DerivedCategory.homologyFunctor _ j).obj K)) := fun j ↦ by
    obtain ⟨b⟩ := nonempty_homology_cochainPullback q L j
    exact ⟨b ≪≫ (pullback ℚ q).mapIso ((homologyQIso L j).symm ≪≫
      (DerivedCategory.homologyFunctor _ j).mapIso e)⟩
  obtain ⟨C, f, hf, hC, hC₁, hC₂⟩ := exists_flasque_resolution P a fun j hj ↦
    ((pullback ℚ q).map_isZero (ha j hj)).of_iso (hP j).some
  have : (R.functor.obj P).IsKInjective := R.isKInjective P
  have hR : QuasiIso (R.inclusion.app P) := R.quasiIso P
  obtain ⟨h, hh⟩ := exists_homotopyEquivalence_of_isKInjective f
    (show P ⟶ R.functor.obj P from R.inclusion.app P)
  have hh' : QuasiIso ((cochainPushforward q).map h) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) q).homotopyEquivalences_mapHomologicalComplex_map
        _ hh)
  refine ⟨C, a - 1, hC₁, hC₂, fun j ↦ ⟨(asIso (HomologicalComplex.homologyMap f j)).symm ≪≫
    (hP j).some⟩, fun j ↦ ?_⟩
  obtain ⟨b⟩ := nonempty_homology_cochainPullback (spaceMap A.i)
    ((cochainPushforward q).obj (R.functor.obj P)) j
  exact ⟨(DerivedCategory.homologyFunctor _ j).mapIso ((nearbyFunctor A R).mapIso e.symm ≪≫
    (Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso (QSheaf (space X)) (.up ℤ))
      (nearbyCochain A R ⋙ DerivedCategory.Q) (nearbyFunctor A R)).app L) ≪≫
    homologyQIso _ j ≪≫ b ≪≫ (pullback ℚ (spaceMap A.i)).mapIso
      (asIso (HomologicalComplex.homologyMap ((cochainPushforward q).map h) j)).symm⟩

/-- Five-term exact cohomology segment associated to the vanishing-cycles distinguished triangle.
-/
private theorem vanishing_exact (j : ℤ) : ∃ S : ComposableArrows (QSheaf (space A.Z)) 4, S.Exact ∧
    Nonempty (S.obj 0 ≅ (pullback ℚ (spaceMap A.i)).obj
      ((DerivedCategory.homologyFunctor _ j).obj K)) ∧
    Nonempty (S.obj 1 ≅ (DerivedCategory.homologyFunctor _ j).obj ((nearbyFunctor A R).obj K)) ∧
    Nonempty (S.obj 2 ≅
      (DerivedCategory.homologyFunctor _ j).obj ((vanishingFunctor A R).obj K)) ∧
    Nonempty (S.obj 3 ≅ (pullback ℚ (spaceMap A.i)).obj
      ((DerivedCategory.homologyFunctor _ (j + 1)).obj K)) ∧
    Nonempty (S.obj 4 ≅
      (DerivedCategory.homologyFunctor _ (j + 1)).obj ((nearbyFunctor A R).obj K)) := by
  let T := (cycleTriangles A R).obj K
  have hT := cycleTriangles_distinguished A R K
  have h₁ : ∀ n, Nonempty ((DerivedCategory.homologyFunctor _ n).obj T.obj₁ ≅
      (pullback ℚ (spaceMap A.i)).obj ((DerivedCategory.homologyFunctor _ n).obj K)) := fun n ↦ by
    obtain ⟨b⟩ := nonempty_homology_derivedPullback (spaceMap A.i) K n
    exact ⟨(DerivedCategory.homologyFunctor _ n).mapIso ((cycleFirstIso A R).app K) ≪≫ b⟩
  refine ⟨ComposableArrows.mk₄ ((DerivedCategory.homologyFunctor _ j).map T.mor₁)
    ((DerivedCategory.homologyFunctor _ j).map T.mor₂)
    (DerivedCategory.HomologySequence.δ T j (j + 1) rfl)
    ((DerivedCategory.homologyFunctor _ (j + 1)).map T.mor₁), ?_, h₁ j, ⟨Iso.refl _⟩,
    ⟨Iso.refl _⟩, h₁ (j + 1), ⟨Iso.refl _⟩⟩
  exact ComposableArrows.exact_of_δ₀
    (DerivedCategory.HomologySequence.exact₂ T hT j).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀
      (DerivedCategory.HomologySequence.exact₃ T hT j (j + 1) rfl).exact_toComposableArrows
      (DerivedCategory.HomologySequence.exact₁ T hT j (j + 1) rfl).exact_toComposableArrows)

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry

namespace NearbyCyclesConstructibility

/-- The coordinates of a complex point, extended by zero outside `U`. -/
private noncomputable def crd {X : ComplexScheme} {U : X.left.Opens} {N : ℕ}
    (c : Fin N → Γ(X.left, U)) (p : space X) : Fin N → ℂ := fun i ↦ evalExtend U (c i) p

/-- The regular function given by a polynomial in the coordinates. -/
private noncomputable def pfun {X : ComplexScheme} {U : X.left.Opens} {N : ℕ}
    (c : Fin N → Γ(X.left, U)) : MvPolynomial (Fin N) ℂ →+* Γ(X.left, U) :=
  MvPolynomial.eval₂Hom (constHom (y := X.hom) U) c

private lemma eval_pfun {X : ComplexScheme} {U : X.left.Opens} {N : ℕ} (c : Fin N → Γ(X.left, U))
    (r : MvPolynomial (Fin N) ℂ) (p : space X) (hp : ComplexPoints.Mem p U) :
    evalExtend U (pfun c r) p = MvPolynomial.eval (crd c p) r := by
  refine (evalExtend_of_mem _ hp).trans ?_
  have h : (evalHom p hp).comp (pfun c) = MvPolynomial.eval (crd c p) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [RingHom.comp_apply, pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        MvPolynomial.eval_C]
      exact eval_constHom a p hp
    · rw [RingHom.comp_apply, pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.eval_X]
      exact (evalExtend_of_mem _ hp).symm
  exact congr($h r)

section Points

variable {X : ComplexScheme} {U V : X.left.Opens}

private lemma local_fraction (hU : IsAffineOpen U) (g : Γ(X.left, V))
    (p : space X) (hpU : ComplexPoints.Mem p U) (hpV : ComplexPoints.Mem p V) :
    ∃ (b a : Γ(X.left, U)) (k : ℕ), evalExtend U b p ≠ 0 ∧
      ∀ q : space X, ComplexPoints.Mem q U → evalExtend U b q ≠ 0 → ComplexPoints.Mem q V ∧
        evalExtend V g q = evalExtend U a q / evalExtend U b q ^ k := by
  obtain ⟨b, hbV, hbp⟩ := hU.exists_basicOpen_le
    ⟨schemePoint p, (schemePoint_mem_iff p V).mpr hpV⟩ ((schemePoint_mem_iff p U).mpr hpU)
  let locInst : IsLocalization.Away b Γ(X.left, X.left.basicOpen b) := hU.isLocalization_basicOpen b
  obtain ⟨k, a, he⟩ := IsLocalization.Away.surj b (X.left.presheaf.map (homOfLE hbV).op g)
  refine ⟨b, a, k, ?_, fun q hqU hq ↦ ?_⟩
  · rw [evalExtend_of_mem _ hpU]
    exact (mem_basicOpen_iff b hpU).1 ((schemePoint_mem_iff p _).mp hbp)
  rw [evalExtend_of_mem _ hqU] at hq
  have hqb := (mem_basicOpen_iff b hqU).2 hq
  refine ⟨hqb.mono hbV, ?_⟩
  rw [evalExtend_of_mem _ hqU, evalExtend_of_mem _ hqU, evalExtend_of_mem _ (hqb.mono hbV)]
  apply (eq_div_iff (pow_ne_zero _ hq)).mpr
  have hr := congrArg (evalHom q hqb) he
  change eval (X.left.presheaf.map (homOfLE hbV).op g *
      X.left.presheaf.map (homOfLE (X.left.basicOpen_le b)).op b ^ k) q hqb =
      eval (X.left.presheaf.map (homOfLE (X.left.basicOpen_le b)).op a) q hqb at hr
  have h₁ := ComplexPoints.eval_map hbV g q hqb
  have h₂ := ComplexPoints.eval_map (X.left.basicOpen_le b) a q hqb
  have h₃ := ComplexPoints.eval_map (X.left.basicOpen_le b) b q hqb
  have h₄ := (eval_mul q hqb _ _).symm.trans hr
  rw [← h₁, ← h₂, ← h₃]
  refine Eq.trans ?_ h₄
  exact congrArg _ (eval_pow q hqb _ _).symm

/-- The complex point given by a character of the functions on an affine open. -/
private lemma exists_point (hU : IsAffineOpen U) (φ : Γ(X.left, U) →+* ℂ)
    (hφ : ∀ r, φ (constHom (y := X.hom) U r) = r) :
    ∃ p : space X, ComplexPoints.Mem p U ∧ ∀ g, evalExtend U g p = φ g := by
  let p : space X := ⟨Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec, by
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec X.hom
      (isAffineOpen_top _) hU (show U ≤ X.hom ⁻¹ᵁ ⊤ by simp), IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    exact ConcreteCategory.hom_ext _ _ hφ⟩
  have hp : ComplexPoints.Mem p U := by
    change (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  refine ⟨p, hp, fun g ↦ ?_⟩
  rw [evalExtend_of_mem _ hp]
  have h : Spec.map (CommRingCat.ofHom (evalHom p hp)) ≫ hU.fromSpec =
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
    change Spec.map ((ComplexPoints.hom p).appLE U ⊤ hp.ge ≫ (Scheme.ΓSpecIso _).hom) ≫ _ =
      ComplexPoints.hom p
    rw [Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec (ComplexPoints.hom p) hU (isAffineOpen_top _) hp.ge,
      IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]
  rw [cancel_mono, Spec.map_inj] at h
  exact congr($(h) g)

variable {N : ℕ} {c : Fin N → Γ(X.left, U)}

private lemma continuousOn_crd (c : Fin N → Γ(X.left, U)) :
    ContinuousOn (crd c) {p | ComplexPoints.Mem p U} :=
  continuousOn_pi.2 fun i ↦ continuousOn_evalExtend U (c i)

/-- The coordinates induce the analytic topology. -/
private lemma nhds_crd (hU : IsAffineOpen U) (hc : Function.Surjective (pfun c)) {p : space X}
    (hp : ComplexPoints.Mem p U) :
    (𝓝 (crd c p)).comap (crd c) ⊓ 𝓟 {p : space X | ComplexPoints.Mem p U} = 𝓝 p := by
  have hUo : {p : space X | ComplexPoints.Mem p U} ∈ 𝓝 p := (isOpen_setOf_mem U).mem_nhds hp
  apply le_antisymm
  · refine le_of_le_of_eq ?_ (nhds_generateFrom (g := basicSets X.hom) (a := p)).symm
    refine le_iInf₂ fun s hs ↦ ?_
    obtain ⟨hps, V, g, O, hO, rfl⟩ := hs
    obtain ⟨hpV, hgp⟩ := hps
    obtain ⟨b, a, k, hbp, hval⟩ := local_fraction hU g p hp hpV
    obtain ⟨b', rfl⟩ := hc b
    obtain ⟨a', rfl⟩ := hc a
    rw [eval_pfun c b' p hp] at hbp
    have h₁ : ∀ᶠ z in 𝓝 (crd c p), MvPolynomial.eval z b' ≠ 0 :=
      (MvPolynomial.continuous_eval b').continuousAt.eventually_ne hbp
    have hq := (MvPolynomial.continuous_eval a').continuousAt.div
      ((MvPolynomial.continuous_eval b').continuousAt.pow k) (pow_ne_zero k hbp)
    have h₂ := (hval p hp (by rwa [eval_pfun c b' p hp])).2
    rw [evalExtend_of_mem _ hpV, eval_pfun c b' p hp, eval_pfun c a' p hp] at h₂
    rw [h₂] at hgp
    refine le_principal_iff.2 (mem_inf_principal.2 (mem_comap.2 ?_))
    refine ⟨_, h₁.and (hq (hO.mem_nhds hgp)), fun q hq hqU ↦ ?_⟩
    obtain ⟨hq₁, hq₂⟩ := hq
    obtain ⟨h₃, h₄⟩ := hval q hqU (by rwa [eval_pfun c b' q hqU])
    refine ⟨h₃, ?_⟩
    rw [evalExtend_of_mem _ h₃, eval_pfun c b' q hqU, eval_pfun c a' q hqU] at h₄
    rw [h₄]
    exact hq₂
  · refine le_inf ?_ (le_principal_iff.2 hUo)
    rw [← tendsto_iff_comap]
    exact (continuousOn_crd c).continuousAt hUo

/-- The points of an affine open are the zeros of the relations between the coordinates. -/
private lemma exists_crd_eq (hU : IsAffineOpen U) (hc : Function.Surjective (pfun c)) {z : Fin N →
    ℂ}
    (hz : ∀ r, pfun c r = 0 → MvPolynomial.eval z r = 0) :
    ∃ p : space X, ComplexPoints.Mem p U ∧ crd c p = z := by
  let φ : Γ(X.left, U) →+* ℂ := RingHom.liftOfSurjective (pfun c) hc
    ⟨MvPolynomial.eval z, fun r hr ↦ hz r hr⟩
  have hφ : ∀ r, φ (pfun c r) = MvPolynomial.eval z r :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _
  obtain ⟨p, hp, h⟩ := exists_point hU φ fun r ↦ by
    have := hφ (MvPolynomial.C r)
    rwa [pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval_C] at this
  refine ⟨p, hp, funext fun i ↦ ?_⟩
  have := hφ (MvPolynomial.X i)
  rw [pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval_X] at this
  rw [crd, h, this]

/-- Coordinates on an affine open. -/
private lemma exists_coordinates [IsComplexVariety X] (hU : IsAffineOpen U) :
    ∃ (N : ℕ) (c : Fin N → Γ(X.left, U)), Function.Surjective (pfun c) := by
  have h₁ := X.hom.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  have h₂ : (constHom (y := X.hom) U).FiniteType :=
    h₁.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  let algInst := (constHom (y := X.hom) U).toAlgebra
  have h₃ : Algebra.FiniteType ℂ Γ(X.left, U) := h₂
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h₃
  refine ⟨n, fun i ↦ f (MvPolynomial.X i), ?_⟩
  have : pfun (fun i ↦ f (MvPolynomial.X i)) = f.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (f.commutes a).symm
    · rw [pfun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rfl
  rw [this]
  exact hf

end Points

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves

namespace NearbyCyclesConstructibility

section Range

variable {T X : ComplexScheme} (i : T ⟶ X)

private lemma schemePoint_spaceMap (t : space T) :
    schemePoint (spaceMap i t) = i.left (schemePoint t) := rfl

/-- A complex point lies in an immersed variety as soon as its scheme point does. -/
private lemma mem_range_spaceMap_iff [IsImmersion i.left] (x : space X) :
    x ∈ Set.range (spaceMap i) ↔ schemePoint x ∈ Set.range i.left := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨schemePoint t, rfl⟩
  rintro ⟨t, ht⟩
  have hs : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  let q := pullback.snd i.left (ComplexPoints.hom x)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback t z
      (ht.trans (congrArg (ComplexPoints.hom x) (Subsingleton.elim _ _)))
    exact ⟨w, hw⟩
  have : Surjective q := ⟨hq⟩
  have : IsClosedImmersion q := by
    have h : IsClosed (Set.range q) := by
      rw [hq.range_eq]
      exact isClosed_univ
    exact .of_isPreimmersion q h
  have : IsReduced (Spec (.of ℂ)) := inferInstance
  have : IsIso q := isIso_of_isClosedImmersion_of_surjective q
  let l := inv q ≫ pullback.fst i.left (ComplexPoints.hom x)
  have hl : l ≫ i.left = ComplexPoints.hom x := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  have hl' : l ≫ T.hom = 𝟙 _ := by
    rw [← Over.w i, ← Category.assoc, hl]
    exact hom_comp x
  exact ⟨⟨l, hl'⟩, ComplexPoints.ext hl⟩

/-- Every complex point lies in the image of at least one stratum of `S`. -/
private theorem exists_stratum {X : ComplexScheme} [IsComplexVariety X] (S :
    AlgebraicStratification X)
    (x : space X) : ∃ b, x ∈ Set.range (spaceMap (S.inclusion b)) := by
  have h : schemePoint x ∈ ⋃ a, Set.range (S.inclusion a).left := by
    rw [S.cover]
    trivial
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 h
  exact ⟨b, (mem_range_spaceMap_iff _ x).2 hb⟩

end Range

section Inducing

variable {Y Y' Y'' : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {y' : Y' ⟶ Spec (.of ℂ)}
  {y'' : Y'' ⟶ Spec (.of ℂ)}

private lemma isInducing_map_of_isOpenImmersion (j : Y ⟶ Y') (hj : j ≫ y' = y) [IsOpenImmersion j] :
    IsInducing (ComplexPoints.map j hj) := by
  rw [isInducing_iff]
  refine le_antisymm (continuous_iff_le_induced.1 (continuous_map j hj)) ?_
  refine le_generateFrom ?_
  rintro _ ⟨U, g, V, hV, rfl⟩
  refine ⟨basicSet (j ''ᵁ U) ((j.appIso U).inv g) V, isOpen_basicSet _ _ hV, ?_⟩
  have hU : j ⁻¹ᵁ j ''ᵁ U = U := j.preimage_image_eq U
  ext p
  have key : ∀ hp : ComplexPoints.Mem p U, ∀ hp' : (ComplexPoints.map j hj p).Mem (j ''ᵁ U),
      eval ((j.appIso U).inv g) (ComplexPoints.map j hj p) hp' = eval g p hp := by
    intro hp hp'
    rw [eval_map_point j hj _ p hp']
    have h₁ : p.Mem (j ⁻¹ᵁ j ''ᵁ U) := hp'
    have h₂ := eval_map (y := y) hU.ge (j.app (j ''ᵁ U) ((j.appIso U).inv g)) p hp
    rw [← h₂]
    congr 1
    have h₃ := j.appIso_inv_app U
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc, h₃]
    rw [← Functor.map_comp]
    exact congr($(Y.presheaf.map_id (op U)) g)
  constructor
  · rintro ⟨hp, h⟩
    have hp' : p.Mem U := by
      rw [← hU]
      exact hp
    exact ⟨hp', by rwa [key hp' hp] at h⟩
  · rintro ⟨hp, h⟩
    have hp' : (ComplexPoints.map j hj p).Mem (j ''ᵁ U) := by
      rw [map_mem_iff, hU]
      exact hp
    exact ⟨hp', by rwa [key hp hp']⟩

private lemma map_injective (j : Y ⟶ Y') (hj : j ≫ y' = y) [Mono j] :
    Function.Injective (ComplexPoints.map j hj) := by
  intro p q h
  have := congrArg ComplexPoints.hom h
  rw [map_hom, map_hom, cancel_mono] at this
  exact ComplexPoints.ext this

private lemma isInducing_map_of_isClosedImmersion (j : Y ⟶ Y') (hj : j ≫ y' = y) [IsClosedImmersion
    j] :
    IsInducing (ComplexPoints.map j hj) := by
  have h := isProperMap_map j hj
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap h.continuous
    (map_injective j hj) h.isClosedMap).isInducing

/-- An immersion of complex varieties induces the analytic topology. -/
private theorem isInducing_spaceMap {T X : ComplexScheme} [IsComplexVariety T] [IsComplexVariety X]
    (i : T ⟶ X) [IsImmersion i.left] : IsInducing (spaceMap i) := by
  have h₁ := isInducing_map_of_isOpenImmersion i.left.coborderRange.ι
    (y' := X.hom) (y := i.left.coborderRange.ι ≫ X.hom) rfl
  have hw : i.left.liftCoborder ≫ i.left.coborderRange.ι ≫ X.hom = T.hom := by
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι, Over.w i]
  have h₂ := isInducing_map_of_isClosedImmersion i.left.liftCoborder hw
  have e : (spaceMap i : ComplexPoints T.hom → ComplexPoints X.hom) =
      ComplexPoints.map i.left.coborderRange.ι rfl ∘ ComplexPoints.map i.left.liftCoborder hw := by
    funext p
    refine ComplexPoints.ext ?_
    change ComplexPoints.hom p ≫ i.left = (ComplexPoints.hom p ≫ _) ≫ _
    rw [Category.assoc, Scheme.Hom.liftCoborder_ι]
  have h := h₁.comp h₂
  rw [← e] at h
  exact h

end Inducing

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry

namespace NearbyCyclesConstructibility

/-- The chart of the exponential cover over an affine open. -/
private noncomputable def chart {X : ComplexScheme} (s : Γ(X.left, ⊤)) {U : X.left.Opens} {N : ℕ}
    (c : Fin N → Γ(X.left, U)) (e : exponentialCover X s) : Mn N := (crd c e.1.1, e.1.2)

/-- Part of the exponential cover over an open. -/
private def ovr {X : ComplexScheme} (s : Γ(X.left, ⊤)) (U : X.left.Opens) : Set (exponentialCover X
    s) :=
  {e | ComplexPoints.Mem e.1.1 U}

section Patterns

variable {X : ComplexScheme} {U : X.left.Opens} {N : ℕ} {c : Fin N → Γ(X.left, U)}

private lemma noetherianSpace_left (X : ComplexScheme) [IsComplexVariety X] : NoetherianSpace
    X.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  infer_instance

open Classical in
/-- An open set is given, on an affine open, by the nonvanishing of finitely many polynomials. -/
private lemma exists_open_pattern [IsComplexVariety X] (hU : IsAffineOpen U)
    (hc : Function.Surjective (pfun c)) (O : X.left.Opens) :
    ∃ G : Finset (MvPolynomial (Fin N) ℂ), ∀ x : space X, ComplexPoints.Mem x U →
      (schemePoint x ∈ O ↔ ∃ g ∈ G, MvPolynomial.eval (crd c x) g ≠ 0) := by
  have := noetherianSpace_left X
  have hK : IsCompact ((O ⊓ U : X.left.Opens) : Set X.left) := NoetherianSpace.isCompact _
  have h (w : (O ⊓ U : X.left.Opens)) : ∃ r : MvPolynomial (Fin N) ℂ,
      X.left.basicOpen (pfun c r) ≤ O ∧ (w : X.left) ∈ X.left.basicOpen (pfun c r) := by
    obtain ⟨b, hb, hw⟩ := hU.exists_basicOpen_le ⟨w, w.2.1⟩ w.2.2
    obtain ⟨r, rfl⟩ := hc b
    exact ⟨r, hb, hw⟩
  choose r hr hr' using h
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun w ↦ (X.left.basicOpen (pfun c (r w)) : Set X.left))
    (fun w ↦ (X.left.basicOpen _).isOpen) fun w hw ↦ Set.mem_iUnion.2 ⟨⟨w, hw⟩, hr' ⟨w, hw⟩⟩
  refine ⟨t.image r, fun x hx ↦ ?_⟩
  have key (g : MvPolynomial (Fin N) ℂ) : schemePoint x ∈ X.left.basicOpen (pfun c g) ↔
      MvPolynomial.eval (crd c x) g ≠ 0 := by
    rw [← eval_pfun c g x hx]
    refine (schemePoint_mem_iff x _).trans ((mem_basicOpen_iff _ hx).trans (not_congr ?_))
    exact Eq.congr_left (evalExtend_of_mem _ hx).symm
  constructor
  · intro hO
    obtain ⟨w, hw, hw'⟩ := Set.mem_iUnion₂.1 (ht ⟨hO, (schemePoint_mem_iff x U).2 hx⟩)
    exact ⟨r w, Finset.mem_image_of_mem r hw, (key _).1 hw'⟩
  · rintro ⟨g, hg, hg'⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hg
    exact hr w ((key _).2 hg')

open Classical in
/-- Polynomials whose vanishing pattern decides on which stratum a point lies. -/
private lemma exists_strata_pattern [IsComplexVariety X] (hU : IsAffineOpen U)
    (hc : Function.Surjective (pfun c)) (S : AlgebraicStratification X) :
    ∃ R : Finset (MvPolynomial (Fin N) ℂ),
      ∀ x x' : space X, ComplexPoints.Mem x U → ComplexPoints.Mem x' U →
        crd c x' ∈ At' R (crd c x) →
        ∀ b, x ∈ Set.range (spaceMap (S.inclusion b)) →
          x' ∈ Set.range (spaceMap (S.inclusion b)) := by
  have h (b : Fin S.count) : ∃ O O' : X.left.Opens,
      Set.range (S.inclusion b).left = (O : Set X.left) ∩ (O' : Set X.left)ᶜ := by
    obtain ⟨A, B, hA, hB, h⟩ := (S.inclusion b).left.isLocallyClosed_range
    exact ⟨⟨A, hA⟩, ⟨Bᶜ, hB.isOpen_compl⟩, by simpa using h⟩
  choose O O' hO using h
  choose G hG using fun b ↦ exists_open_pattern hU hc (O b)
  choose G' hG' using fun b ↦ exists_open_pattern hU hc (O' b)
  refine ⟨Finset.univ.biUnion fun b ↦ G b ∪ G' b, fun x x' hx hx' hR b hb ↦ ?_⟩
  rw [mem_range_spaceMap_iff, hO] at hb ⊢
  have hR' : ∀ g ∈ G b ∪ G' b, (MvPolynomial.eval (crd c x') g = 0 ↔
      MvPolynomial.eval (crd c x) g = 0) := fun g hg ↦
    hR g (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, hg⟩)
  obtain ⟨h₁, h₂⟩ := hb
  constructor
  · obtain ⟨g, hg, hg'⟩ := (hG b x hx).1 h₁
    exact (hG b x' hx').2 ⟨g, hg, fun e ↦ hg' ((hR' g (Finset.mem_union_left _ hg)).1 e)⟩
  · intro h₃
    obtain ⟨g, hg, hg'⟩ := (hG' b x' hx').1 h₃
    exact h₂ ((hG' b x hx).2 ⟨g, hg, fun e ↦ hg' ((hR' g (Finset.mem_union_right _ hg)).2 e)⟩)

end Patterns

section Cover

variable {X : ComplexScheme} {s : Γ(X.left, ⊤)} {U : X.left.Opens} {N : ℕ}
  {c : Fin N → Γ(X.left, U)}

private lemma comap_prod_aux {E Y Z W : Type} (q : E → Y) (z : E → W) (k : Y → Z) (A : Set Y)
    {m : Filter Z} (l : Filter W) {n : Filter Y} (h : m.comap k ⊓ 𝓟 A = n) :
    (m ×ˢ l).comap (fun e ↦ (k (q e), z e)) ⊓ 𝓟 (q ⁻¹' A) = n.comap q ⊓ l.comap z := by
  rw [← h, comap_inf, comap_principal, Filter.prod_eq_inf, comap_inf, comap_comap, comap_comap,
    comap_comap, inf_right_comm]
  rfl

private lemma nhds_cover (e : exponentialCover X s) :
    𝓝 e = (𝓝 e.1.1).comap (coverProjection X s) ⊓
      (𝓝 e.1.2).comap fun e : exponentialCover X s ↦ e.1.2 := by
  have h : 𝓝 e = (𝓝 e.1).comap Subtype.val := nhds_induced _ _
  rw [h, nhds_prod_eq, Filter.prod_eq_inf, comap_inf, comap_comap, comap_comap]
  rfl

/-- The chart pulls back a product filter to the expected filter of the cover. -/
private lemma comap_chart (hU : IsAffineOpen U) (hc : Function.Surjective (pfun c)) {x : space X}
    (hx : ComplexPoints.Mem x U) (l : Filter ℂ) :
    (𝓝 (crd c x) ×ˢ l).comap (chart s c) ⊓ 𝓟 (ovr s U) =
      (𝓝 x).comap (coverProjection X s) ⊓ l.comap fun e : exponentialCover X s ↦ e.1.2 := by
  exact comap_prod_aux (coverProjection X s) (fun e : exponentialCover X s ↦ e.1.2) (crd c)
    {p : space X | ComplexPoints.Mem p U} l (nhds_crd hU hc hx)

/-- Near a zero of the regular function, the logarithm tends to `+i∞`. -/
private lemma tendsto_im {x : space X} (hx : regularValue X s x = 0) :
    Tendsto (fun e : exponentialCover X s ↦ e.1.2.im)
      ((𝓝 x).comap (coverProjection X s)) atTop := by
  have h₁ : Tendsto (fun e : exponentialCover X s ↦ ‖regularValue X s e.1.1‖)
      ((𝓝 x).comap (coverProjection X s)) (𝓝 0) := by
    have := ((regularValue_continuous X s).tendsto x).norm
    rw [hx, norm_zero] at this
    exact this.comp tendsto_comap
  have h₂ : (fun e : exponentialCover X s ↦ ‖regularValue X s e.1.1‖) =
      fun e ↦ Real.exp (-(2 * Real.pi * e.1.2.im)) := by
    funext e
    rw [← norm_ex, e.2]
    rfl
  rw [h₂, Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff] at h₁
  exact (tendsto_const_mul_atTop_of_pos (by positivity)).1 h₁

private lemma regularValue_eq {x : space X} (hx : ComplexPoints.Mem x U) :
    regularValue X s x = evalExtend U (X.left.presheaf.map (homOfLE le_top).op s) x :=
  ((evalExtend_of_mem _ hx).trans (ComplexPoints.eval_map le_top s x hx)).symm

open Classical in
/-- Equations for the image of the chart. -/
private lemma exists_equations [IsComplexVariety X] (hU : IsAffineOpen U)
    (hc : Function.Surjective (pfun c)) : ∃ P : Finset (Pol N), (∀ p ∈ P, p ≠ 0) ∧
      chart s c '' ovr s U = {y | ∀ p ∈ P, ev y.1 (ex y.2) p = 0} := by
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker (pfun c)) : (RingHom.ker (pfun c)).FG)
  obtain ⟨f, hf⟩ := hc (X.left.presheaf.map (homOfLE le_top).op s)
  have hC (x : Fin N → ℂ) (t : ℂ) (r : MvPolynomial (Fin N) ℂ) :
      ev x t (Polynomial.C r) = MvPolynomial.eval x r := Polynomial.eval₂_C _ _
  have hX (x : Fin N → ℂ) (t : ℂ) : ev x t Polynomial.X = t := Polynomial.eval₂_X _ _
  refine ⟨insert (Polynomial.C f - Polynomial.X) ((G.filter (· ≠ 0)).image Polynomial.C),
    fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · intro h
      have := congrArg (fun p : Pol N ↦ p.coeff 1) h
      simp at this
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
      exact Polynomial.C_ne_zero.2 (Finset.mem_filter.1 hg).2
  ext y
  constructor
  · rintro ⟨e, he, rfl⟩ p hp
    have he' : ComplexPoints.Mem e.1.1 U := he
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [map_sub, hC, hX, sub_eq_zero]
      refine (eval_pfun c f e.1.1 he').symm.trans ?_
      rw [hf, ← regularValue_eq he']
      exact e.2
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
      rw [hC]
      refine (eval_pfun c g e.1.1 he').symm.trans ?_
      have : pfun c g = 0 := by
        rw [← RingHom.mem_ker, ← hG]
        exact Ideal.subset_span (Finset.mem_filter.1 hg).1
      rw [this]
      exact (evalExtend_of_mem _ he').trans (eval_zero _ he')
  · intro hy
    have h₁ : ∀ g ∈ G, MvPolynomial.eval y.1 g = 0 := fun g hg ↦ by
      by_cases h0 : g = 0
      · rw [h0, map_zero]
      · rw [← hC y.1 (ex y.2)]
        exact hy _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg, h0⟩)))
    have h₂ : RingHom.ker (pfun c) ≤ RingHom.ker (MvPolynomial.eval y.1) := by
      rw [← hG, Ideal.span_le]
      exact fun g hg ↦ h₁ g hg
    obtain ⟨p, hp, hpy⟩ := exists_crd_eq hU hc fun r hr ↦ h₂ hr
    have h₃ := hy _ (Finset.mem_insert_self _ _)
    rw [map_sub, hC, hX, sub_eq_zero, ← hpy, ← eval_pfun c f p hp, hf, ← regularValue_eq hp] at h₃
    exact ⟨⟨(p, y.2), h₃⟩, hp, Prod.ext hpy rfl⟩

end Cover

open Classical in
/-- Affine charts, with polynomials cutting out the image and the strata. -/
private theorem exists_chart (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤))
    (S : AlgebraicStratification X) (U : X.left.Opens) (hU : IsAffineOpen U) :
    ∃ (N : ℕ) (c : Fin N → Γ(X.left, U)) (P : Finset (Pol N))
      (R : Finset (MvPolynomial (Fin N) ℂ)),
      (∀ p ∈ P, p ≠ 0) ∧ IsOpen (ovr s U) ∧ ContinuousOn (chart s c) (ovr s U) ∧
      IsClosed (chart s c '' ovr s U) ∧
      (∀ e ∈ ovr s U, (𝓝 (chart s c e)).comap (chart s c) ⊓ 𝓟 (ovr s U) = 𝓝 e) ∧
      (∀ x : space X, ComplexPoints.Mem x U → regularValue X s x = 0 →
        (Psi (crd c x)).comap (chart s c) ⊓ 𝓟 (ovr s U) =
          (𝓝 x).comap (coverProjection X s)) ∧
      (∀ y ∈ chart s c '' ovr s U, At P y ⊆ chart s c '' ovr s U) ∧
      (∀ y ∉ chart s c '' ovr s U, Disjoint (At P y) (chart s c '' ovr s U)) ∧
      (∀ e ∈ ovr s U, ∀ e' ∈ ovr s U, chart s c e' ∈ At P (chart s c e) →
        ∀ b, e.1.1 ∈ Set.range (spaceMap (S.inclusion b)) →
          e'.1.1 ∈ Set.range (spaceMap (S.inclusion b))) ∧
      (∀ x x' : space X, ComplexPoints.Mem x U → ComplexPoints.Mem x' U →
        crd c x' ∈ At' R (crd c x) →
        ∀ b, x ∈ Set.range (spaceMap (S.inclusion b)) →
          x' ∈ Set.range (spaceMap (S.inclusion b))) := by
  obtain ⟨N, c, hc⟩ := exists_coordinates (X := X) hU
  obtain ⟨P, hP, him⟩ := exists_equations (s := s) hU hc
  obtain ⟨R, hR⟩ := exists_strata_pattern hU hc S
  have hopen : IsOpen (ovr s U) :=
    (isOpen_setOf_mem U).preimage (coverProjection X s).hom.continuous
  have hnhds : ∀ e ∈ ovr s U, (𝓝 (chart s c e)).comap (chart s c) ⊓ 𝓟 (ovr s U) = 𝓝 e := by
    intro e he
    rw [nhds_cover, ← comap_chart hU hc he, ← nhds_prod_eq]
    rfl
  refine ⟨N, c, P ∪ (R.filter (· ≠ 0)).image Polynomial.C, R, fun p hp ↦ ?_, hopen, ?_, ?_, hnhds,
    fun x hx hs ↦ ?_, fun y hy y' hy' ↦ ?_, fun y hy ↦ ?_, fun e he e' he' h ↦ ?_, hR⟩
  · rcases Finset.mem_union.1 hp with hp | hp
    · exact hP p hp
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
      exact Polynomial.C_ne_zero.2 (Finset.mem_filter.1 hg).2
  · intro e he
    refine ContinuousAt.continuousWithinAt (tendsto_iff_comap.2 ?_)
    exact (hnhds e he).ge.trans inf_le_left
  · rw [him]
    have hex : Continuous ex := by
      unfold ex
      fun_prop
    have h : {y : Mn N | ∀ p ∈ P, ev y.1 (ex y.2) p = 0} =
        ⋂ p ∈ P, {y : Mn N | ev y.1 (ex y.2) p = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h]
    refine isClosed_biInter fun p _ ↦ isClosed_eq ?_ continuous_const
    exact (continuous_ev p).comp (continuous_fst.prodMk (hex.comp continuous_snd))
  · refine (comap_chart hU hc hx ioo).trans (inf_eq_left.2 ?_)
    rw [ioo, comap_comap, ← tendsto_iff_comap]
    exact tendsto_im hs
  · rw [him] at hy ⊢
    exact fun p hp ↦ (hy' p (Finset.mem_union_left _ hp)).2 (hy p hp)
  · refine Set.disjoint_left.2 fun y' hy' h ↦ hy ?_
    rw [him] at h ⊢
    exact fun p hp ↦ (hy' p (Finset.mem_union_left _ hp)).1 (h p hp)
  · refine hR e.1.1 e'.1.1 he he' fun g hg ↦ ?_
    by_cases h0 : g = 0
    · rw [h0, map_zero, map_zero]
    · have := h _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg, h0⟩)))
      have hC (x : Fin N → ℂ) (t : ℂ) : ev x t (Polynomial.C g) = MvPolynomial.eval x g :=
        Polynomial.eval₂_C _ _
      rwa [hC, hC] at this

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves

namespace NearbyCyclesConstructibility

/-- A set of scheme points lying in one of the opens `U a`, on which each function in `F a` is
either identically zero or nowhere zero. -/
private def AdaptedSet {Y : Scheme.{0}} {ι : Type} (U : ι → Y.Opens) (F : ∀ a, Finset Γ(Y, U a))
    (R : Set Y) : Prop :=
  ∃ a, R ⊆ U a ∧ ∀ f ∈ F a, Disjoint R (Y.basicOpen f : Set Y) ∨ R ⊆ Y.basicOpen f

private lemma AdaptedSet.mono {Y : Scheme.{0}} {ι : Type} {U : ι → Y.Opens} {F : ∀ a, Finset Γ(Y, U
    a)}
    {R R' : Set Y} (h : AdaptedSet U F R) (hR : R' ⊆ R) : AdaptedSet U F R' := by
  obtain ⟨a, ha, hF⟩ := h
  exact ⟨a, hR.trans ha, fun f hf ↦ (hF f hf).imp (fun h ↦ h.mono_left hR) fun h ↦ hR.trans h⟩

/-- Every nonempty set has a nonempty relatively open adapted subset. -/
private lemma exists_adaptedSet {Y : Scheme.{0}} {ι : Type} (U : ι → Y.Opens) (hU : ⨆ a, U a = ⊤)
    (F : ∀ a, Finset Γ(Y, U a)) (C : Set Y) (hC : C.Nonempty) :
    ∃ O : Y.Opens, (C ∩ O).Nonempty ∧ AdaptedSet U F (C ∩ O) := by
  classical
  obtain ⟨z, hz⟩ := hC
  obtain ⟨a, ha⟩ : ∃ a, z ∈ U a := by
    rw [← Opens.mem_iSup, hU]
    trivial
  suffices h : ∀ s : Finset Γ(Y, U a), ∃ O : Y.Opens, O ≤ U a ∧ (C ∩ O).Nonempty ∧
      ∀ f ∈ s, Disjoint (C ∩ O) (Y.basicOpen f : Set Y) ∨ C ∩ O ⊆ Y.basicOpen f by
    obtain ⟨O, hO, hne, hf⟩ := h (F a)
    exact ⟨O, hne, a, Set.inter_subset_right.trans hO, hf⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨U a, le_rfl, ⟨z, hz, ha⟩, by simp⟩
  | insert g s _ ih =>
    obtain ⟨O, hO, hne, hf⟩ := ih
    by_cases hd : Disjoint (C ∩ O) (Y.basicOpen g : Set Y)
    · exact ⟨O, hO, hne, (Finset.forall_mem_insert _ _ _).mpr ⟨Or.inl hd, hf⟩⟩
    · obtain ⟨x, hx, hxg⟩ := Set.not_disjoint_iff.mp hd
      have hsub : C ∩ (O ⊓ Y.basicOpen g : Y.Opens) ⊆ C ∩ O := fun y hy ↦ ⟨hy.1, hy.2.1⟩
      refine ⟨O ⊓ Y.basicOpen g, inf_le_left.trans hO, ⟨x, hx.1, hx.2, hxg⟩,
        (Finset.forall_mem_insert _ _ _).mpr ⟨Or.inr fun y hy ↦ hy.2.2, fun f h ↦ ?_⟩⟩
      exact (hf f h).imp (fun h ↦ h.mono_left hsub) fun h ↦ hsub.trans h

/-- A smooth complex variety with a locally closed immersion into `X`. -/
private structure SmPiece (X : ComplexScheme) where
  /-- The source variety. -/
  T : ComplexScheme
  /-- The source is a complex variety. -/
  variety : IsComplexVariety T
  /-- The immersion, over `ℂ`. -/
  ι : T ⟶ X
  /-- The map is a locally closed immersion. -/
  immersion : IsImmersion ι.left
  /-- The source is smooth over `ℂ`. -/
  smooth : Smooth T.hom

private lemma isNoetherian_left' (X : ComplexScheme) [IsComplexVariety X] : IsNoetherian X.left :=
    by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  exact {}

/-- Every nonempty relatively open subset `Z ∩ V` of a closed subset `Z` contains a nonempty
relatively open subset of `Z` which is the image of a smooth piece. (The reduced vanishing-ideal
subscheme and smooth-locus setup adapts
`MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf`.) -/
private lemma exists_smPiece (X : ComplexScheme) [IsComplexVariety X]
    (Z : Closeds X.left) (V : X.left.Opens) (hZ : ((Z : Set X.left) ∩ V).Nonempty) :
    ∃ P : SmPiece X, (Set.range P.ι.left).Nonempty ∧ Set.range P.ι.left ⊆ V ∧
      ∃ O : Set X.left, IsOpen O ∧ Set.range P.ι.left = (Z : Set X.left) ∩ O := by
  obtain ⟨I, hI⟩ : ∃ I, I = Scheme.IdealSheafData.vanishingIdeal Z := ⟨_, rfl⟩
  have hrange : Set.range I.subschemeι = (Z : Set X.left) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hred : IsReduced I.subscheme := by
    have (U : X.left.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
      have : _root_.IsReduced (Γ(X.left, U) ⧸ I.ideal U) := by
        rw [← Ideal.isRadical_iff_quotient_reduced, hI,
          Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _
      change IsReduced (Spec (.of (Γ(X.left, U) ⧸ I.ideal U)))
      infer_instance
    exact @IsReduced.of_openCover _ I.subschemeCover.openCover this
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ X.hom)
  have : LocallyOfFinitePresentation (I.subschemeι ≫ X.hom) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let W : I.subscheme.Opens := (I.subschemeι ≫ X.hom).smoothLocus ⊓ I.subschemeι ⁻¹ᵁ V
  have hW : (W : Set I.subscheme).Nonempty := by
    obtain ⟨z, hz, hzV⟩ := hZ
    rw [← hrange] at hz
    obtain ⟨y, rfl⟩ := hz
    have hd := Scheme.Hom.dense_smoothLocus_of_perfectField (K := ℂ) (I.subschemeι ≫ X.hom)
    obtain ⟨w, hw, hw'⟩ := hd.inter_open_nonempty _ (I.subschemeι ⁻¹ᵁ V).isOpen ⟨y, hzV⟩
    exact ⟨w, hw', hw⟩
  have hsm : Smooth (W.ι ≫ I.subschemeι ≫ X.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_le_iff.mp (W.ι_preimage_self.ge.trans (W.ι.preimage_mono inf_le_left))
  let T : ComplexScheme := Over.mk (W.ι ≫ I.subschemeι ≫ X.hom)
  have hT : IsComplexVariety T := by
    have : IsReduced T.left := show IsReduced W.toScheme from inferInstance
    have : IsSeparated T.hom :=
      show IsSeparated (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    have : LocallyOfFiniteType T.hom :=
      show LocallyOfFiniteType (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    have : QuasiCompact T.hom :=
      show QuasiCompact (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    exact IsComplexVariety.of_isReduced T
  let ι : T ⟶ X := Over.homMk (W.ι ≫ I.subschemeι) (Category.assoc _ _ _)
  have hι : IsImmersion ι.left := show IsImmersion (W.ι ≫ I.subschemeι) from inferInstance
  have hrangeι : Set.range ι.left = I.subschemeι '' (W : Set I.subscheme) := by
    change Set.range (W.ι ≫ I.subschemeι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  obtain ⟨O, hO, hOW⟩ :=
    I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
  refine ⟨⟨T, hT, ι, hι, hsm⟩, ?_, ?_, O, hO, ?_⟩
  · rw [hrangeι]
    exact hW.image _
  · change Set.range ι.left ⊆ _
    rw [hrangeι]
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  · change Set.range ι.left = _
    rw [hrangeι, ← hOW, Set.image_preimage_eq_inter_range, hrange, Set.inter_comm]

/-- Noetherian induction: if every nonempty closed subset has a nonempty relatively open subset
with the property `A`, and `A` passes to subsets, then every closed subset is a finite disjoint
union of images of smooth pieces with the property `A`. -/
private lemma exists_smPieces (X : ComplexScheme) [IsComplexVariety X] (A : Set X.left → Prop)
    (hmono : ∀ R R', A R → R' ⊆ R → A R')
    (hA : ∀ C : Set X.left, C.Nonempty → ∃ O : X.left.Opens, (C ∩ O).Nonempty ∧ A (C ∩ O))
    (Z : Closeds X.left) :
    ∃ (n : ℕ) (p : Fin n → SmPiece X), (∀ a, A (Set.range (p a).ι.left)) ∧
      Pairwise (fun a b ↦ Disjoint (Set.range (p a).ι.left) (Set.range (p b).ι.left)) ∧
        (⋃ a, Set.range (p a).ι.left) = (Z : Set X.left) := by
  have := isNoetherian_left' X
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  rcases (Z : Set X.left).eq_empty_or_nonempty with hZ | hZ
  · exact ⟨0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, by simp [hZ]⟩
  obtain ⟨V, hV, hAV⟩ := hA Z hZ
  obtain ⟨P, hPne, hPV, O, hO, hPO⟩ := exists_smPiece X Z V hV
  have hAP : A (Set.range P.ι.left) :=
    hmono _ _ hAV (Set.subset_inter (hPO.subset.trans Set.inter_subset_left) hPV)
  let Z' : Closeds X.left := ⟨(Z : Set X.left) ∩ Oᶜ, Z.isClosed.inter hO.isClosed_compl⟩
  have hlt : Z' < Z := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ ?_
    obtain ⟨x, hx⟩ := hPne
    rw [hPO] at hx
    have hx' : x ∈ (Z' : Set X.left) := by rw [he]; exact hx.1
    exact hx'.2 hx.2
  obtain ⟨n, p, hAp, hp, hU⟩ := ih Z' hlt
  have hsub (j : Fin n) : Set.range (p j).ι.left ⊆ (Z : Set X.left) ∩ Oᶜ :=
    (Set.subset_iUnion (fun a ↦ Set.range (p a).ι.left) j).trans hU.le
  have hdisj (j : Fin n) : Disjoint (Set.range P.ι.left) (Set.range (p j).ι.left) :=
    Set.disjoint_left.mpr fun _ hx hx' ↦ (hsub j hx').2 (hPO.subset hx).2
  refine ⟨n + 1, Fin.cons P p, Fin.cases hAP hAp, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact hdisj j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (hdisj i).symm
      | succ j =>
        exact hp fun h ↦ hab (congrArg Fin.succ h)
  · ext x
    have hU' := Set.ext_iff.mp hU x
    simp only [Set.mem_iUnion] at hU'
    simp only [Set.mem_iUnion, Fin.exists_fin_succ]
    change (x ∈ Set.range P.ι.left ∨ ∃ i, x ∈ Set.range (p i).ι.left) ↔ _
    rw [hU', hPO]
    change x ∈ (Z : Set X.left) ∩ O ∨ x ∈ (Z : Set X.left) ∩ Oᶜ ↔ x ∈ (Z : Set X.left)
    constructor
    · rintro (h | h)
      exacts [h.1, h.1]
    · intro h
      by_cases hxO : x ∈ O
      exacts [Or.inl ⟨h, hxO⟩, Or.inr ⟨h, hxO⟩]

/-- The scheme point of the image of a complex point lies in the range of the morphism. -/
private lemma schemePoint_spaceMap_mem {X Y : ComplexScheme} (f : X ⟶ Y) (t : space X) :
    schemePoint (spaceMap f t) ∈ Set.range f.left :=
  ⟨schemePoint t, rfl⟩

/-- The value of a regular function at a complex point of its domain vanishes exactly when the
scheme point lies outside its basic open set. -/
private lemma evalExtend_eq_zero_iff {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U : Y.Opens}
    (f : Γ(Y, U)) {p : ComplexPoints y} (hp : p.Mem U) :
    evalExtend U f p = 0 ↔ p.schemePoint ∉ Y.basicOpen f := by
  rw [evalExtend_of_mem f hp, schemePoint_mem_iff, mem_basicOpen_iff f hp, not_not]

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves

namespace NearbyCyclesConstructibility

/-- A smooth stratification on each stratum of which finitely many given regular functions are
either identically zero or nowhere zero. -/
private theorem exists_adapted_stratification (Z : ComplexScheme) [IsComplexVariety Z] {ι : Type}
    (U : ι → Z.left.Opens) (hU : ⨆ a, U a = ⊤) (F : ∀ a, Finset Γ(Z.left, U a)) :
    ∃ S : AlgebraicStratification Z, ∀ b, ∃ a,
      (∀ t, ComplexPoints.Mem (spaceMap (S.inclusion b) t) (U a)) ∧
      ∀ f ∈ F a, ∀ t t', evalExtend (U a) f (spaceMap (S.inclusion b) t) = 0 →
        evalExtend (U a) f (spaceMap (S.inclusion b) t') = 0 := by
  obtain ⟨n, p, hA, hp, hcov⟩ := exists_smPieces Z (AdaptedSet U F) (fun _ _ h hR ↦ h.mono hR)
    (exists_adaptedSet U hU F) ⊤
  let S : AlgebraicStratification Z :=
    { count := n
      stratum a := (p a).T
      variety a := (p a).variety
      inclusion a := (p a).ι
      immersion a := (p a).immersion
      smooth a := (p a).smooth
      disjoint := hp
      cover := hcov.trans Closeds.coe_top }
  refine ⟨S, fun b ↦ ?_⟩
  obtain ⟨a, ha, hF⟩ := hA b
  have hm (t) : ComplexPoints.Mem (spaceMap (S.inclusion b) t) (U a) :=
    (schemePoint_mem_iff _ _).mp (ha (schemePoint_spaceMap_mem (S.inclusion b) t))
  refine ⟨a, hm, fun f hf t t' ht ↦ ?_⟩
  rw [evalExtend_eq_zero_iff f (hm _)] at ht ⊢
  rcases hF f hf with h | h
  · exact Set.disjoint_left.mp h (schemePoint_spaceMap_mem (S.inclusion b) t')
  · exact absurd (h (schemePoint_spaceMap_mem (S.inclusion b) t)) ht

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Set
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

private lemma StLC.mono {Z : TopCat.{0}} {F : QSheaf Z} {l l' : Filter Z} {x₀ : Z} (h : StLC F l x₀)
    (h' : l' ≤ l) : StLC F l' x₀ := by
  obtain ⟨U, hU, M, hM, hl⟩ := h
  exact ⟨U, hU, M, hM, h' hl⟩

namespace SC

variable {Y : Type} [TopologicalSpace Y] {I : SC Y}

private lemma LC.congr {X : Type} {l : Filter X} {n : ℕ} {F G : X → Filter Y} (h : I.LC n l F)
    (h' : ∀ᶠ x in l, F x = G x) : I.LC n l G :=
  h.iso (h'.mono fun x hx ↦ by rw [← hx]; exact Iso.refl n (F x))

private lemma LC.comap' {X X' : Type} {l : Filter X} {l' : Filter X'} {n : ℕ} {F : X → Filter Y}
    (h : I.LC n l F) {f : X' → X} (hf : Tendsto f l' l) : I.LC n l' (fun x ↦ F (f x)) :=
  LCF.comap h hf

private lemma Z_bot (n : ℕ) : I.Z n ⊥ = ⊤ := by
  ext s; simp [Z, V]

private lemma B_bot (n : ℕ) : I.B n ⊥ = ⊤ :=
  eq_top_iff.2 fun s _ ↦ V_le_B n ⊥ (by simp [V])

private lemma LC_bot {X : Type} {l : Filter X} {n : ℕ} {F : X → Filter Y} (h : ∀ᶠ x in l, F x = ⊥) :
    I.LC n l F :=
  ⟨⊥, inferInstance, h.mono fun x hx ↦ by
    change ⊥ ⊓ I.B n (F x) = ⊥ ∧ ⊥ ⊔ I.B n (F x) = I.Z n (F x)
    rw [hx, Z_bot, B_bot]; simp⟩

end SC

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Set
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

private lemma comap_eq_bot {A B : Type} [TopologicalSpace B] {f : A → B} {O : Set A} {y : B}
    (hc : IsClosed (f '' O)) (hy : y ∉ f '' O) : (𝓝 y).comap f ⊓ 𝓟 O = ⊥ := by
  rw [inf_principal_eq_bot]
  exact ⟨_, hc.isOpen_compl.mem_nhds hy, fun e he he' ↦ he ⟨e, he', rfl⟩⟩

/-- The per-chart part of the proof. -/
private theorem chart_main (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤))
    (S : AlgebraicStratification X) (K : QDerived (space X)) (bK : ℤ)
    (hbK : ∀ j, bK < j → IsZero ((DerivedCategory.homologyFunctor _ j).obj K))
    (hS : ∀ a j, IsFiniteRankLocalSystem ℚ (space (S.stratum a))
      ((pullback ℚ (spaceMap (S.inclusion a))).obj
        ((DerivedCategory.homologyFunctor _ j).obj K)))
    (C : QCochain (exponentialCover X s)) (m : ℤ) [∀ i, (C.X i).IsFlasque]
    (hm : IsZero (C.X m))
    (hC : ∀ j, Nonempty (C.homology j ≅ (pullback ℚ (coverProjection X s)).obj
        ((DerivedCategory.homologyFunctor _ j).obj K)))
    (U : X.left.Opens) (hU : IsAffineOpen U) :
    ∃ (N : ℕ) (c : Fin N → Γ(X.left, U)) (Q R : Finset (MvPolynomial (Fin N) ℂ)),
      (∀ x x' : space X, ComplexPoints.Mem x U → ComplexPoints.Mem x' U →
        crd c x' ∈ At' R (crd c x) →
        ∀ b, x ∈ Set.range (spaceMap (S.inclusion b)) →
          x' ∈ Set.range (spaceMap (S.inclusion b))) ∧
      (∀ x : space X, ComplexPoints.Mem x U → regularValue X s x = 0 → ∀ n : ℕ,
        StLC (((cochainPushforward (coverProjection X s)).obj C).homology
            (m + ((n + 1 : ℕ) : ℤ)))
          (𝓝[{x' | ComplexPoints.Mem x' U ∧ regularValue X s x' = 0 ∧
            crd c x' ∈ At' Q (crd c x)}] x) x) ∧
      (∀ x : space X, ComplexPoints.Mem x U → regularValue X s x = 0 → ∀ n : ℕ,
        (bK - m).toNat + N ≤ n →
        Subsingleton ((((cochainPushforward (coverProjection X s)).obj C).homology
          (m + ((n + 1 : ℕ) : ℤ))).presheaf.stalk x)) := by
  obtain ⟨N, c, P, R, hP0, hov, hcont, hcl, hind, hfil, hin, hout, hstr, hR⟩ :=
    exists_chart X s S U hU
  obtain ⟨Q, hQ⟩ := core N P hP0
  set I := Sh.toSC C m hm with hI
  set J := I.push (ovr s U) hov (chart s c) hcont with hJ
  have hzero : ∀ j : ℤ, bK < j → IsZero (C.homology j) := fun j hj ↦
    (Functor.map_isZero _ (hbK j hj)).of_iso (hC j).some
  have hLC : ∀ y k, J.LC k (𝓝[At P y] y) 𝓝 := by
    intro y k
    rw [SC.push_LC _ _ _ fun y ↦ OpenB.nhds y]
    by_cases hy : y ∈ chart s c '' ovr s U
    · obtain ⟨e, he, rfl⟩ := hy
      have : Nonempty (exponentialCover X s) := ⟨e⟩
      set φ := Function.invFunOn (chart s c) (ovr s U) with hφ
      have hφ' : ∀ y' ∈ chart s c '' ovr s U, φ y' ∈ ovr s U ∧ chart s c (φ y') = y' :=
        fun y' hy' ↦ Function.invFunOn_pos (by obtain ⟨a, ha, rfl⟩ := hy'; exact ⟨a, ha, rfl⟩)
      have hA : At P (chart s c e) ∈ 𝓝[At P (chart s c e)] chart s c e := self_mem_nhdsWithin
      have hA' : ∀ᶠ y' in 𝓝[At P (chart s c e)] chart s c e, y' ∈ chart s c '' ovr s U :=
        Filter.mem_of_superset hA (hin _ ⟨e, he, rfl⟩)
      set T := {e' | e' ∈ ovr s U ∧ chart s c e' ∈ At P (chart s c e)} with hT
      have hφt : Tendsto φ (𝓝[At P (chart s c e)] chart s c e) (𝓝[T] e) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · rw [← hind e he, tendsto_inf, tendsto_comap_iff, tendsto_principal]
          refine ⟨?_, hA'.mono fun y' hy' ↦ (hφ' y' hy').1⟩
          refine (tendsto_nhdsWithin_iff.1 (tendsto_id (x := 𝓝[At P (chart s c e)]
            chart s c e))).1.congr' ?_
          filter_upwards [hA'] with y' hy'
          exact (hφ' y' hy').2.symm
        · filter_upwards [hA', hA] with y' hy' hy''
          exact ⟨(hφ' y' hy').1, by rw [(hφ' y' hy').2]; exact hy''⟩
      obtain ⟨b, t, ht⟩ := exists_stratum S (coverProjection X s e)
      have hb := stLC_of_localSystem (spaceMap (S.inclusion b))
        (isInducing_spaceMap (S.inclusion b)) _ (hS b (m + ((k + 1 : ℕ) : ℤ))) t
      rw [(isInducing_spaceMap (S.inclusion b)).map_nhds_eq, ht] at hb
      have hq : Tendsto (coverProjection X s) (𝓝[T] e)
          (𝓝[Set.range (spaceMap (S.inclusion b))] coverProjection X s e) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(coverProjection X s).hom.continuous.tendsto e |>.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with e' he'
        exact hstr e he e' he'.1 he'.2 b ⟨t, ht⟩
      have h1 := StLC.of_iso (hC _).some.symm (StLC.pullback _ hq hb)
      have h2 := (LC_of_stLC C m hm nhdsWithin_le_nhds k h1).comap' hφt
      refine h2.congr ?_
      filter_upwards [hA'] with y' hy'
      have := hind (φ y') (hφ' y' hy').1
      rw [(hφ' y' hy').2] at this
      exact this.symm
    · refine SC.LC_bot ?_
      filter_upwards [self_mem_nhdsWithin] with y' hy'
      exact comap_eq_bot hcl fun h ↦ Set.disjoint_left.1 (hout y hy) hy' h
  refine ⟨N, c, Q, R, hR, ?_, ?_⟩
  · intro x hx hx0 n
    set T0 := {x' | ComplexPoints.Mem x' U ∧ regularValue X s x' = 0 ∧
      crd c x' ∈ At' Q (crd c x)} with hT0
    obtain ⟨h1, -⟩ := hQ J (crd c x) (Eventually.of_forall fun y k ↦ hLC y k)
    have h2 := h1 n
    rw [SC.push_LC _ _ _ fun y ↦ SC.psi_openB y] at h2
    have hT : Tendsto (crd c) (𝓝[T0] x) (𝓝[At' Q (crd c x)] crd c x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((continuousOn_crd c).continuousAt
        ((isOpen_setOf_mem U).mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x' hx'
      exact hx'.2.2
    refine stLC_of_LC C m hm (coverProjection X s)
      (pure_le_nhdsWithin (show x ∈ T0 from ⟨hx, hx0, fun _ _ ↦ Iff.rfl⟩)) nhdsWithin_le_nhds n ?_
    refine (h2.comap' hT).congr ?_
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact hfil x' hx'.1 hx'.2.1
  · intro x hx hx0 n hn
    obtain ⟨-, h1⟩ := hQ J (crd c x) (Eventually.of_forall fun y k ↦ hLC y k)
    have h2 := h1 (bK - m).toNat (Eventually.of_forall fun y k hk ↦ by
      rw [SC.push_bound _ _ _ (OpenB.nhds y)]
      by_cases hy : y ∈ chart s c '' ovr s U
      · obtain ⟨e, he, rfl⟩ := hy
        rw [hind e he]
        refine Z_le_B_of_isZero C m hm k (hzero _ ?_) e
        have := Int.self_le_toNat (bK - m)
        omega
      · rw [comap_eq_bot hcl hy, SC.Z_bot, SC.B_bot]) n hn
    rw [SC.push_bound _ _ _ (SC.psi_openB _), hfil x hx hx0] at h2
    exact subsingleton_stalk C m hm (coverProjection X s) x n h2

end NearbyCyclesConstructibility

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Set
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification.ComplexPoints
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.BettiKunneth

attribute [local instance] HasDerivedCategory.standard

namespace NearbyCyclesConstructibility

private lemma stLC_of_isZero {Z : TopCat.{0}} {F : QSheaf Z} (h : IsZero F) (l : Filter Z) (x₀ : Z)
    :
    StLC F l x₀ := by
  refine ⟨⊤, trivial, ⊥, inferInstance, Eventually.of_forall fun x ↦ ⟨trivial, ?_⟩⟩
  have := ModuleCat.subsingleton_of_isZero ((st x).map_isZero h)
  exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, @Subsingleton.elim _ this _ _⟩⟩

private lemma isZero_homology_push {E W : TopCat.{0}} (C : QCochain E) (q : E ⟶ W) (j : ℤ)
    (h : IsZero (C.X j)) : IsZero (((cochainPushforward q).obj C).homology j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) q).map_isZero h)

private lemma evalExtend_spaceMap {T X : ComplexScheme} (f : T ⟶ X) (U : X.left.Opens)
    (g : Γ(X.left, U)) (z : space T) (h : ComplexPoints.Mem (spaceMap f z) U) :
    evalExtend U g (spaceMap f z) = evalExtend (f.left ⁻¹ᵁ U) (f.left.app U g) z := by
  rw [evalExtend_of_mem _ h, evalExtend_of_mem _ ((map_mem_iff f.left f.w z U).1 h)]
  exact eval_map_point f.left f.w g z h

private theorem final (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤)) (A : ZeroFiber X
    s)
    (R : FunctorialResolution (exponentialCover X s))
    (K : QDerived (space X)) (hK : boundedConstructible X K) :
    boundedConstructible A.Z ((nearbyFunctor A R).obj K) ∧
      boundedConstructible A.Z ((vanishingFunctor A R).obj K) := by
  classical
  obtain ⟨⟨aK, bK, hab⟩, S, hS⟩ := hK
  obtain ⟨C, m, hfl, hCz, hC, hψ⟩ :=
    exists_flasque_model A R K ⟨aK, fun j hj ↦ hab j (Or.inl hj)⟩
  have : ∀ i, (C.X i).IsFlasque := hfl
  have hm : IsZero (C.X m) := hCz m le_rfl
  have hbK : ∀ j, bK < j → IsZero ((DerivedCategory.homologyFunctor _ j).obj K) :=
    fun j hj ↦ hab j (Or.inr hj)
  choose N c Q Rr hRr hst hbd using fun a : X.left.affineOpens ↦
    chart_main X s S K bK hbK hS C m hm hC a.1 a.2
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun a : X.left.affineOpens ↦ ((a : X.left.Opens) : Set X.left)) (fun a ↦ a.1.isOpen)
    (fun x _ ↦ by
      have hx : x ∈ (⊤ : X.left.Opens) := trivial
      rw [← iSup_affineOpens_eq_top X.left] at hx
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
      exact Set.mem_iUnion.2 ⟨a, ha⟩)
  set i := spaceMap A.i with hi
  have hz0 : ∀ z, regularValue X s (i z) = 0 := fun z ↦ by
    rw [hi, ← A.inclusion_eq z]; exact (A.comparison z).2
  set T' : X.left.affineOpens → space A.Z → Set (space A.Z) := fun a z₀ ↦
    {z | ComplexPoints.Mem (i z) (a : X.left.Opens) ∧
      crd (c a) (i z) ∈ At' (Q a ∪ Rr a) (crd (c a) (i z₀))} with hT'
  have hmemT : ∀ (a : X.left.affineOpens) z₀,
        ComplexPoints.Mem (i z₀) (a : X.left.Opens) → z₀ ∈ T' a z₀ :=
    fun a z₀ h ↦ ⟨h, fun _ _ ↦ Iff.rfl⟩
  have hψSt : ∀ (a : X.left.affineOpens) z₀,
        ComplexPoints.Mem (i z₀) (a : X.left.Opens) → ∀ j,
      StLC ((DerivedCategory.homologyFunctor _ j).obj ((nearbyFunctor A R).obj K))
        (𝓝[T' a z₀] z₀) z₀ := by
    intro a z₀ h j
    by_cases hj : j ≤ m
    · exact stLC_of_isZero ((Functor.map_isZero _
        (isZero_homology_push C _ j (hCz j hj))).of_iso (hψ j).some) _ _
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = m + ((n + 1 : ℕ) : ℤ) := by
      refine ⟨(j - m - 1).toNat, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
      omega
    have h1 := hst a (i z₀) h (hz0 z₀) n
    have ht : Tendsto i (𝓝[T' a z₀] z₀)
        (𝓝[{x' | ComplexPoints.Mem x' (a : X.left.Opens) ∧ regularValue X s x' = 0 ∧
          crd (c a) x' ∈ At' (Q a) (crd (c a) (i z₀))}] (i z₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨i.hom.continuous.tendsto z₀ |>.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨hz.1, hz0 z, fun r hr ↦ hz.2 r (Finset.mem_union_left _ hr)⟩
    exact StLC.of_iso (hψ _).some.symm (StLC.pullback i ht h1)
  have hKSt : ∀ (a : X.left.affineOpens) z₀,
        ComplexPoints.Mem (i z₀) (a : X.left.Opens) → ∀ j,
      StLC ((pullback ℚ i).obj ((DerivedCategory.homologyFunctor _ j).obj K))
        (𝓝[T' a z₀] z₀) z₀ := by
    intro a z₀ h j
    obtain ⟨b, t, ht⟩ := exists_stratum S (i z₀)
    have hb := stLC_of_localSystem (spaceMap (S.inclusion b))
      (isInducing_spaceMap (S.inclusion b)) _ (hS b j) t
    rw [(isInducing_spaceMap (S.inclusion b)).map_nhds_eq, ht] at hb
    have hti : Tendsto i (𝓝[T' a z₀] z₀)
        (𝓝[Set.range (spaceMap (S.inclusion b))] (i z₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨i.hom.continuous.tendsto z₀ |>.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hRr a (i z₀) (i z) h hz.1 (fun r hr ↦ hz.2 r (Finset.mem_union_right _ hr)) b
        ⟨t, ht⟩
    exact StLC.pullback i hti hb
  have hφSt : ∀ (a : X.left.affineOpens) z₀,
        ComplexPoints.Mem (i z₀) (a : X.left.Opens) → ∀ j,
      StLC ((DerivedCategory.homologyFunctor _ j).obj ((vanishingFunctor A R).obj K))
        (𝓝[T' a z₀] z₀) z₀ := by
    intro a z₀ h j
    obtain ⟨Sq, hSq, e0, e1, e2, e3, e4⟩ := vanishing_exact A R K j
    exact StLC.of_iso e2.some (StLC.five Sq hSq (pure_le_nhdsWithin (hmemT a z₀ h))
      nhdsWithin_le_nhds (StLC.of_iso e0.some.symm (hKSt a z₀ h j))
      (StLC.of_iso e1.some.symm (hψSt a z₀ h j)) (StLC.of_iso e3.some.symm (hKSt a z₀ h _))
      (StLC.of_iso e4.some.symm (hψSt a z₀ h _)))
  let ι := {a // a ∈ F}
  let U' : ι → A.Z.left.Opens := fun a ↦ A.i.left ⁻¹ᵁ (a.1 : X.left.Opens)
  have hU' : ⨆ a : ι, U' a = ⊤ := by
    refine eq_top_iff.2 fun p _ ↦ ?_
    obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ (A.i.left.base p)))
    exact Opens.mem_iSup.2 ⟨⟨a, ha⟩, hp⟩
  let F' : ∀ a : ι, Finset Γ(A.Z.left, U' a) := fun a ↦
    (Q a.1 ∪ Rr a.1).image fun r ↦ A.i.left.app (a.1 : X.left.Opens) (pfun (c a.1) r)
  obtain ⟨S', hS'⟩ := exists_adapted_stratification A.Z U' hU' F'
  have hstr : ∀ b', ∃ a : X.left.affineOpens, ∀ t t',
      ComplexPoints.Mem (i (spaceMap (S'.inclusion b') t)) (a : X.left.Opens) ∧
        spaceMap (S'.inclusion b') t' ∈ T' a (spaceMap (S'.inclusion b') t) := by
    intro b'
    obtain ⟨a, hmem, hzero⟩ := hS' b'
    have hm' : ∀ t, ComplexPoints.Mem (i (spaceMap (S'.inclusion b') t))
        (a.1 : X.left.Opens) := fun t ↦ (map_mem_iff A.i.left A.i.w _ _).2 (hmem t)
    have key : ∀ t t', ∀ r ∈ Q a.1 ∪ Rr a.1,
        MvPolynomial.eval (crd (c a.1) (i (spaceMap (S'.inclusion b') t))) r = 0 →
        MvPolynomial.eval (crd (c a.1) (i (spaceMap (S'.inclusion b') t'))) r = 0 := by
      intro t t' r hr h0
      rw [← eval_pfun _ _ _ (hm' t), evalExtend_spaceMap _ _ _ _ (hm' t)] at h0
      rw [← eval_pfun _ _ _ (hm' t'), evalExtend_spaceMap _ _ _ _ (hm' t')]
      exact hzero _ (Finset.mem_image_of_mem _ hr) t t' h0
    exact ⟨a.1, fun t t' ↦ ⟨hm' t, hm' t', fun r hr ↦ ⟨key t' t r hr, key t t' r hr⟩⟩⟩
  have hloc : ∀ H : QSheaf (space A.Z),
      (∀ (a : X.left.affineOpens) z₀,
        ComplexPoints.Mem (i z₀) (a : X.left.Opens) → StLC H (𝓝[T' a z₀] z₀) z₀) →
      ∀ b', IsFiniteRankLocalSystem ℚ (space (S'.stratum b'))
        ((pullback ℚ (spaceMap (S'.inclusion b'))).obj H) := by
    intro H hH b'
    obtain ⟨a, ha⟩ := hstr b'
    refine localSystem_of_stLC _ H fun t ↦ (hH a _ (ha t t).1).mono ?_
    exact tendsto_nhdsWithin_iff.2 ⟨(spaceMap (S'.inclusion b')).hom.continuous.tendsto t,
      Eventually.of_forall fun t' ↦ (ha t t').2⟩
  set Nm := F.sup N with hNm
  have hψ0 : ∀ j, j < m + 1 ∨ m + 1 + (bK - m).toNat + Nm < j →
      IsZero ((DerivedCategory.homologyFunctor _ j).obj ((nearbyFunctor A R).obj K)) := by
    rintro j (hj | hj)
    · exact (Functor.map_isZero _ (isZero_homology_push C _ j (hCz j (by omega)))).of_iso
        (hψ j).some
    refine IsZero.of_iso (isZero_of_st fun z ↦ ?_) (hψ j).some
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ (schemePoint (i z))))
    have hz' : ComplexPoints.Mem (i z) (a : X.left.Opens) := (schemePoint_mem_iff _ _).1 hz
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = m + ((n + 1 : ℕ) : ℤ) := by
      refine ⟨(j - m - 1).toNat, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
      omega
    have hNa : N a ≤ Nm := Finset.le_sup ha
    have h1 := hbd a (i z) hz' (hz0 z) n (by omega)
    exact (@ModuleCat.isZero_of_subsingleton _ _ _ h1).of_iso ((stPull i z).app _).symm
  refine ⟨⟨⟨m + 1, m + 1 + (bK - m).toNat + Nm, hψ0⟩, S',
    fun b' j ↦ hloc _ (fun a z₀ h ↦ hψSt a z₀ h j) b'⟩,
    ⟨⟨min (m + 1) (aK - 1), max (m + 1 + (bK - m).toNat + Nm) bK, fun j hj ↦ ?_⟩, S',
    fun b' j ↦ hloc _ (fun a z₀ h ↦ hφSt a z₀ h j) b'⟩⟩
  obtain ⟨Sq, hSq, e0, e1, e2, e3, e4⟩ := vanishing_exact A R K j
  have h1 : IsZero (Sq.obj 1) := (hψ0 j (by omega)).of_iso e1.some
  have h3 : IsZero (Sq.obj 3) := by
    refine (Functor.map_isZero _ (hab (j + 1) ?_)).of_iso e3.some
    omega
  exact ((hSq.exact 1).isZero_X₂ (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)).of_iso e2.some.symm

end NearbyCyclesConstructibility

end

end

namespace WantedExt.AlgebraicGeometry.NearbyCycles

open CategoryTheory CategoryTheory.Functor
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleProperMaps

attribute [local instance] HasDerivedCategory.standard

/-- Algebraic constructibility and boundedness of the actual global
nearby and vanishing functors. -/
public theorem boundedConstructibleCycles
    (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤)) (A : ZeroFiber X s)
    (R : FunctorialResolution (exponentialCover X s))
    (K : QDerived (space X)) (hK : boundedConstructible X K) :
    boundedConstructible A.Z ((nearbyFunctor A R).obj K) ∧
      boundedConstructible A.Z ((vanishingFunctor A R).obj K) :=
  NearbyCyclesConstructibility.final X s A R K hK

end WantedExt.AlgebraicGeometry.NearbyCycles
