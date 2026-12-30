/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Order.Disjointed
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.CantorScheme

@[expose] public section

section
/-!
# Baire space characterization
-/

noncomputable section

open Set Topology

namespace MathlibExt.Topology.DescriptiveSetTheory.BaireSpaceCharacterizationWanted

open Filter Metric EMetric

/-- **Zero-dimensional space.** A topological space $X$ is zero-dimensional if for every point
$x \in X$ and every open set $U \subseteq X$ containing $x$ there is a clopen set $V$ with
$x \in V \subseteq U$. -/
def IsZeroDimensionalSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U

/--
**Alexandrov–Urysohn theorem on Baire space.** Let $X$ be a nonempty Polish space that
is zero-dimensional (for every point $x$ and every open set $U$ containing $x$ there is a clopen
set $V$ with $x \in V \subseteq U$) and in which every compact subset has empty interior. Then $X$
is homeomorphic to the Baire space $\mathbb{N}^{\mathbb{N}}$ of all sequences of natural numbers,
with the product of the discrete topologies.

Proves `Wanted` entry `baire_space_characterization`.

Source: Alexandrov–Urysohn characterization; A. S. Kechris, Classical Descriptive Set Theory
(1995), Theorem 7.7.
-/
theorem baire_space_characterization
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (hZero : IsZeroDimensionalSpace X)
    (hCompact : ∀ (K : Set X), IsCompact K → interior K = ∅) :
    Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  -- Work with a compatible complete metric.
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  -- Partition each nonempty clopen set into a countably infinite family of small clopen sets.
  have hpart : ∀ (U : Set X) (ε : ℝ), U.Nonempty → IsClopen U → 0 < ε →
      ∃ C : ℕ → Set X, (∀ n, IsClopen (C n)) ∧ (∀ n, (C n).Nonempty) ∧
        Pairwise (fun m n => Disjoint (C m) (C n)) ∧
        (∀ n, Metric.ediam (C n) ≤ 2 * ENNReal.ofReal ε) ∧ ⋃ n, C n = U := by
    intro U ε hUne hU hε
    -- Choose a second radius for which no finite collection of balls covers U.
    have hntb : ¬ TotallyBounded U := by
      intro htb
      have hc := isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hU.isClosed.isComplete⟩
      exact hUne.ne_empty (hU.isOpen.interior_eq.symm.trans (hCompact U hc))
    rw [Metric.totallyBounded_iff] at hntb
    push Not at hntb
    obtain ⟨r, hr, hno⟩ := hntb
    -- The r-balls force infinitely many pieces, while the ε-balls control diameter.
    have : Nonempty U := hUne.to_subtype
    choose W hcl hmem hsub using fun x : U =>
      hZero x (U ∩ Metric.ball x r ∩ Metric.eball x (ENNReal.ofReal ε))
        ((hU.isOpen.inter isOpen_ball).inter isOpen_eball)
        ⟨⟨x.property, mem_ball_self hr⟩, mem_eball_self (ENNReal.ofReal_pos.mpr hε)⟩
    obtain ⟨f, hf⟩ := hU.isClosed.isLindelof.indexed_countable_subcover W
      (fun x => (hcl x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩)
    -- Disjointification keeps the cover, but may leave empty pieces.
    let V := W ∘ f
    let I := {n | (disjointed V n).Nonempty}
    have hcov : ∀ x ∈ U, ∃ i : I, x ∈ disjointed V i.val := by
      intro x hx
      have hx' : x ∈ ⋃ n, disjointed V n := by rw [iUnion_disjointed]; exact hf hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
      exact ⟨⟨n, x, hn⟩, hn⟩
    have hpiece (n : ℕ) := (disjointed_subset V n).trans (hsub (f n))
    have : Infinite I := by
      refine ⟨fun hfin => ?_⟩
      apply hno _ (finite_range fun i : I => (f i.val).val)
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      exact mem_biUnion (mem_range_self i) (hpiece i.val hi).1.2
    let e := Nat.Subtype.orderIsoOfNat I
    refine ⟨fun n => disjointed V (e n).val, ?_, fun n => (e n).property, ?_, ?_, ?_⟩
    · intro n
      exact disjointedRec (p := IsClopen) (f := V) (fun _ i ht => ht.diff (hcl (f i)))
        (hcl (f (e n).val))
    · exact fun _ _ h => disjoint_disjointed V (Subtype.val_injective.ne (e.injective.ne h))
    · exact fun n => (Metric.ediam_mono ((hpiece (e n).val).trans inter_subset_right)).trans
        Metric.ediam_eball_le
    · refine Subset.antisymm (iUnion_subset fun n => (hpiece (e n).val).trans
        (inter_subset_left.trans inter_subset_left)) ?_
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      obtain ⟨n, rfl⟩ := e.surjective i
      exact mem_iUnion.mpr ⟨n, hi⟩
  choose! C hcl hnonempty hdisj hdiam hcover using hpart
  -- The Lusin scheme: at each node apply the partition with a shrinking radius.
  let r (l : List ℕ) := (1 / 2 : ℝ) ^ (l.length + 1)
  have hr (l : List ℕ) : 0 < r l := pow_pos (by norm_num) _
  let A : List ℕ → Set X := List.rec univ (fun a t V => C V (r t) a)
  have hAgood (l : List ℕ) : (A l).Nonempty ∧ IsClopen (A l) := by
    induction l with
    | nil => exact ⟨univ_nonempty, isClopen_univ⟩
    | cons a t ih => exact ⟨hnonempty _ _ ih.1 ih.2 (hr t) a, hcl _ _ ih.1 ih.2 (hr t) a⟩
  have hAunion (l : List ℕ) : ⋃ a, A (a :: l) = A l :=
    hcover _ _ (hAgood l).1 (hAgood l).2 (hr l)
  have hAsub : CantorScheme.Antitone A := fun l a =>
    (subset_iUnion (fun a => A (a :: l)) a).trans (hAunion l).subset
  have hAanti : CantorScheme.ClosureAntitone A :=
    hAsub.closureAntitone fun l => (hAgood l).2.isClosed
  have hAdisj : CantorScheme.Disjoint A := fun l =>
    hdisj _ _ (hAgood l).1 (hAgood l).2 (hr l)
  have hAdiam (l : List ℕ) (a : ℕ) : Metric.ediam (A (a :: l)) ≤ 2 * ENNReal.ofReal (r l) :=
    hdiam _ _ (hAgood l).1 (hAgood l).2 (hr l) a
  have hVdiam : CantorScheme.VanishingDiam A := by
    intro x
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hbound : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal hpow
      simpa [two_mul] using h.add h
    -- The diameter estimate applies from the first level onwards.
    rw [← tendsto_add_atTop_iff_nat 1]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 1).mpr hbound) (fun _ => zero_le)
    intro n
    simpa only [r, PiNat.res_succ, PiNat.res_length] using hAdiam (PiNat.res x n) (x n)
  have hdom : (CantorScheme.inducedMap A).1 = Set.univ :=
    hAanti.map_of_vanishingDiam hVdiam (fun l => (hAgood l).1)
  -- The induced map is defined on every branch.
  have hFdef : ∀ x : ℕ → ℕ, x ∈ (CantorScheme.inducedMap A).1 := eq_univ_iff_forall.mp hdom
  let F : (ℕ → ℕ) → X := fun x => (CantorScheme.inducedMap A).2 ⟨x, hFdef x⟩
  have hFmem (x : ℕ → ℕ) (n : ℕ) : F x ∈ A (PiNat.res x n) :=
    CantorScheme.map_mem (A := A) ⟨x, hFdef x⟩ n
  have hFcont : Continuous F := hVdiam.map_continuous.comp (continuous_id.subtype_mk hFdef)
  have hFinj : Function.Injective F := by
    intro x y hxy
    have h : (⟨x, hFdef x⟩ : (CantorScheme.inducedMap A).1) = ⟨y, hFdef y⟩ :=
      hAdisj.map_injective hxy
    exact congrArg Subtype.val h
  have hFsurj : Function.Surjective F := by
    intro y
    -- Follow the child containing y at each level.
    have hstep (t : List ℕ) (hy : y ∈ A t) : ∃ a, y ∈ A (a :: t) :=
      mem_iUnion.mp ((hAunion t).superset hy)
    choose! g hg using hstep
    let L : ℕ → List ℕ := Nat.rec [] (fun _ t => g t :: t)
    let w : ℕ → ℕ := fun n => g (L n)
    have hpath (n : ℕ) : PiNat.res w n = L n ∧ y ∈ A (L n) := by
      induction n with
      | zero => exact ⟨rfl, mem_univ _⟩
      | succ n ih =>
        refine ⟨?_, hg _ ih.2⟩
        rw [PiNat.res_succ, ih.1]
    refine ⟨w, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hVdiam.dist_lt _ (dist_pos.mpr hne) w
    have hy : y ∈ A (PiNat.res w n) := by rw [(hpath n).1]; exact (hpath n).2
    exact lt_irrefl _ (hn _ (hFmem w n) _ hy)
  let e := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  have he (y : X) (n : ℕ) : y ∈ A (PiNat.res (e.symm y) n) := by
    have hy : e (e.symm y) ∈ A (PiNat.res (e.symm y) n) := hFmem _ _
    rwa [e.apply_symm_apply] at hy
  -- Siblings are disjoint, so membership in a node determines the entire prefix.
  have hpre (x : ℕ → ℕ) (n : ℕ) :
      e.symm ⁻¹' PiNat.cylinder x n = A (PiNat.res x n) := by
    rw [PiNat.cylinder_eq_res]
    ext y
    change PiNat.res (e.symm y) n = PiNat.res x n ↔ y ∈ A (PiNat.res x n)
    refine ⟨fun h => h ▸ he y n, ?_⟩
    intro hy
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PiNat.res_succ] at hy
      have ht := ih (hAsub _ _ hy)
      have hz := he y (n + 1)
      rw [PiNat.res_succ, ht] at hz
      have hhead : e.symm y n = x n := by
        by_contra hne
        exact Set.disjoint_left.mp (hAdisj _ hne) hz hy
      rw [PiNat.res_succ, PiNat.res_succ, ht, hhead]
  have hsymm_cont : Continuous e.symm := by
    apply (PiNat.isTopologicalBasis_cylinders fun _ => ℕ).continuous_iff.mpr
    rintro _ ⟨x, n, rfl⟩
    rw [hpre]
    exact (hAgood _).2.isOpen
  exact ⟨Homeomorph.mk e.symm hsymm_cont hFcont⟩

end MathlibExt.Topology.DescriptiveSetTheory.BaireSpaceCharacterizationWanted
