/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Residual null sets and countable patterns

A dense countable intersection of open sets can be null even for a measure with atoms at
a dense set of points. What obstructs such a set is an atom at an *isolated* point. A single
set can work for countably many measures. In positive-dimensional real coordinate space a
null set of this kind contains translates of every countable pattern, with a dense set of
translation parameters for each pattern.
-/

public section

open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Topology

namespace ResidualNullPatterns

variable {X : Type*} [TopologicalSpace X]

private theorem null_hull [MeasurableSpace X] (μ : Measure X) [μ.OuterRegular]
    {s : Set X} (hs : μ s = 0) : ∃ t ⊇ s, IsGδ t ∧ μ t = 0 := by
  obtain ⟨r, -, hr, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  choose U hU ho hm using fun n => s.exists_isOpen_lt_of_lt (μ := μ) (r n) (hs ▸ (hr n).1)
  refine ⟨⋂ n, U n, subset_iInter hU, IsGδ.iInter_of_isOpen ho, le_zero_iff.mp ?_⟩
  exact ge_of_tendsto hlim (.of_forall fun n => (measure_mono (iInter_subset U n)).trans (hm n).le)

private theorem one_measure [T1Space X] [SecondCountableTopology X] [BaireSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [SFinite μ] [μ.OuterRegular]
    (h : ∀ x : X, IsOpen ({x} : Set X) → μ {x} = 0) : ∃ t : Set X, IsGδ t ∧ Dense t ∧ μ t = 0 := by
  let A := {x : X | 0 < μ {x}}
  have hA : A.Countable := countable_meas_pos_of_disjoint_iUnion measurableSet_singleton
    (fun _ _ he => disjoint_singleton.mpr he)
  let _ := hA.to_subtype
  have hd : Dense (⋂ x : A, ({x.val} : Set X)ᶜ) := dense_iInter_of_isOpen
    (fun _ => isOpen_compl_singleton) (fun x => dense_compl_singleton_iff_not_open.mpr
      (fun ho => x.property.ne' (h x.val ho)))
  obtain ⟨D, hsub, hcount, hdense⟩ := hd.exists_countable_dense_subset
  have hnull : μ D = 0 := by
    rw [← biUnion_of_singleton D, measure_biUnion_null_iff hcount]
    intro x hx; by_contra hn
    exact (mem_iInter.mp (hsub hx) (⟨x, pos_iff_ne_zero.mpr hn⟩ : A)) rfl
  obtain ⟨t, ht, hG, h0⟩ := null_hull μ hnull
  exact ⟨t, hG, hdense.mono ht, h0⟩

/-- **Common dense null sets exist exactly when isolated points have zero mass.**
Let $X$ be a second-countable $T_1$ Baire space equipped with a measurable structure in
which singletons are measurable. Let $(\mu_i)$ be a countable family of outer regular
s-finite measures on $X$. There is a dense $G_\delta$ subset null for every $\mu_i$ if and
only if every isolated point has zero mass for every $\mu_i$.

Source: proved here. -/
theorem common_iff [T1Space X] [SecondCountableTopology X] [BaireSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} [Countable ι] (μ : ι → Measure X)
    [∀ i, SFinite (μ i)] [∀ i, (μ i).OuterRegular] :
    (∃ t : Set X, IsGδ t ∧ Dense t ∧ ∀ i, μ i t = 0) ↔
      ∀ i x, IsOpen ({x} : Set X) → μ i {x} = 0 := by
  constructor
  · rintro ⟨t, -, hd, hm⟩ i x hx
    obtain ⟨y, hy, hyt⟩ := hd.inter_open_nonempty {x} hx (singleton_nonempty x)
    exact measure_mono_null (singleton_subset_iff.mpr (mem_singleton_iff.mp hy ▸ hyt)) (hm i)
  · intro h; choose U hG hd hm using fun i => one_measure (μ i) (h i)
    exact ⟨⋂ i, U i, IsGδ.iInter hG, dense_iInter_of_Gδ hG hd,
      fun i => measure_mono_null (iInter_subset U i) (hm i)⟩

/-- **The largest invariant subset of a dense $G_\delta$ under a countable group.**
Let a countable group $G$ act by continuous translations on a Baire space $X$, and let
$T\subseteq X$ be dense and $G_\delta$. The set of points whose whole $G$-orbit lies in $T$
is dense and $G_\delta$. It is the largest subset of $T$ closed under this action.

Source: proved here. -/
theorem invariant_core [BaireSpace X] {G : Type*} [Group G] [Countable G] [MulAction G X]
    [ContinuousConstSMul G X] {T : Set X} (hT : IsGδ T) (hd : Dense T) :
    let K := {x : X | ∀ g : G, g • x ∈ T}
    IsGδ K ∧ Dense K ∧ IsGreatest {S : Set X | S ⊆ T ∧ ∀ g : G, ∀ x ∈ S, g • x ∈ S} K := by
  intro K
  have he : K = ⋂ g : G, (g • ·) ⁻¹' T := by ext x; simp [K]
  refine ⟨he ▸ IsGδ.iInter (fun g => hT.preimage (continuous_const_smul g)),
    he ▸ dense_iInter_of_Gδ (fun g => hT.preimage (continuous_const_smul g))
      (fun g => hd.preimage (isOpenMap_smul g)), ⟨fun x hx => by simpa using hx 1, ?_⟩, ?_⟩
  · intro g x hx a; simpa only [mul_smul] using hx (a * g)
  · intro S hS x hx g; exact hS.1 (hS.2 g x hx)

/-- **A dense null set containing translates of every countable Euclidean pattern.**
In $\mathbb R^n$ with $n>0$, there is a dense $G_\delta$ set $T$ of Lebesgue measure zero
such that for every countable $P\subseteq\mathbb R^n$, the set of translations $u$ with
$u+P\subseteq T$ is dense and $G_\delta$. The same $T$ works for all the patterns.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.5, p. 115, asks for a null set with closure equal to the full coordinate space. The
$G_\delta$ property and the assertion about translated patterns are proved here. -/
theorem euclidean_patterns (n : ℕ) [NeZero n] :
    ∃ T : Set (Fin n → ℝ), IsGδ T ∧ Dense T ∧ volume T = 0 ∧
      ∀ P : Set (Fin n → ℝ), P.Countable →
        IsGδ {u | ∀ p ∈ P, u + p ∈ T} ∧ Dense {u | ∀ p ∈ P, u + p ∈ T} := by
  obtain ⟨T, hG, hd, h0⟩ := one_measure (volume : Measure (Fin n → ℝ))
    (fun x _ => measure_singleton x)
  refine ⟨T, hG, hd, h0, fun P hP => ?_⟩
  let _ := hP.to_subtype
  have he : {u | ∀ p ∈ P, u + p ∈ T} = ⋂ p : P, (· + p.val) ⁻¹' T := by ext; simp
  rw [he]
  exact ⟨IsGδ.iInter (fun p => hG.preimage (continuous_add_const _)),
    dense_iInter_of_Gδ (fun p => hG.preimage (continuous_add_const _))
      (fun p => hd.preimage (isOpenMap_add_right _))⟩

end ResidualNullPatterns
