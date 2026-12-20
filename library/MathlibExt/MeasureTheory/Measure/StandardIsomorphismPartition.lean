/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Measure.StandardIsomorphism

/-!
# Rearranging partitions of a standard probability space

On a standard Borel space with a finite measure under which every singleton is null, two
partitions into finitely many measurable cells of matching positive measures are carried to each
other by a measure-preserving measurable bijection.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.StandardProbabilitySpace

variable {X : Type*} [MeasurableSpace X]

-- Two measurable sets of the same positive finite measure in a standard Borel space with null
-- singletons carry isomorphic restricted measures.
private lemma exists_cell_equiv [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : μ s = μ t) (hpos : 0 < μ s) :
    ∃ φ : s ≃ᵐ t, Measure.map φ (μ.comap Subtype.val) = μ.comap Subtype.val := by
  have := hs.standardBorel
  have := ht.standardBorel
  set c := (μ s)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ s)
  have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.2 hpos.ne'
  have hprob : ∀ {u : Set X}, MeasurableSet u → μ u = μ s →
      IsProbabilityMeasure (c • μ.comap (Subtype.val : u → X)) := by
    intro u hu hus
    constructor
    rw [smul_apply, comap_subtype_coe_apply hu, image_univ, Subtype.range_coe, hus,
      smul_eq_mul, hc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ s)]
  have hnull : ∀ {u : Set X}, MeasurableSet u →
      NullSingletonClass (c • μ.comap (Subtype.val : u → X)) := by
    intro u hu
    constructor
    intro x
    rw [smul_apply, comap_subtype_coe_apply hu, image_singleton, measure_singleton,
      smul_zero]
  have := hprob hs rfl
  have := hprob ht hst.symm
  have := hnull hs
  have := hnull ht
  obtain ⟨φ, hφ⟩ := exists_measurableEquiv (c • μ.comap (Subtype.val : s → X))
    (c • μ.comap (Subtype.val : t → X))
  refine ⟨φ, ?_⟩
  have h := hφ.map_eq
  rw [Measure.map_smul] at h
  on_goal 2 => exact φ.measurable.aemeasurable
  have h' := congrArg (fun m => c⁻¹ • m) h
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul] using h'

-- A map is measurable once its restriction to each cell of a countable measurable cover is.
private lemma measurable_of_cover {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hAu : ⋃ i, A i = univ) {h : X → X}
    (hh : ∀ i, Measurable fun x : A i => h x) : Measurable h := by
  intro B hB
  have e : h ⁻¹' B = ⋃ i, Subtype.val '' ((fun x : A i => h x) ⁻¹' B) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hAu.symm ▸ mem_univ x)
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, _, hx⟩
      exact hx
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.subtype_coe (hA i)).measurableSet_image.2 (hh i hB)

-- The measure of a measurable set is the sum of its measures on the cells of a partition.
private lemma measure_eq_tsum_inter {ι : Type*} [Countable ι] (μ : Measure X) {P : ι → Set X}
    (hP : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Function.onFun Disjoint P))
    (hPu : ⋃ i, P i = univ) {s : Set X} (hs : MeasurableSet s) :
    μ s = ∑' i, μ (s ∩ P i) := by
  conv_lhs => rw [← inter_univ s, ← hPu, inter_iUnion]
  exact measure_iUnion (fun i j hij => Disjoint.mono inter_subset_right inter_subset_right
    (hPd hij : Disjoint (P i) (P j))) fun i => hs.inter (hP i)

/-- **Rearranging a partition by a measure-preserving bijection.** Let $X$ be a standard Borel
space and $\mu$ a finite measure on $X$ under which every singleton has measure $0$. Let
$(P_i)_{i \in \iota}$ and $(Q_i)_{i \in \iota}$ be partitions of $X$ into finitely many
measurable sets with $\mu(P_i) = \mu(Q_i) > 0$ for every $i$. Then there is a measurable
bijection $R \colon X \to X$ with measurable inverse that preserves $\mu$ and maps each $P_i$
onto $Q_i$. -/
theorem exists_measurableEquiv_of_partition [StandardBorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NullSingletonClass μ] {ι : Type*} [Finite ι] (P Q : ι → Set X)
    (hP : ∀ i, MeasurableSet (P i)) (hQ : ∀ i, MeasurableSet (Q i))
    (hPd : Pairwise (Function.onFun Disjoint P)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (hPu : ⋃ i, P i = univ) (hQu : ⋃ i, Q i = univ)
    (hμ : ∀ i, μ (P i) = μ (Q i)) (hpos : ∀ i, 0 < μ (P i)) :
    ∃ R : X ≃ᵐ X, MeasurePreserving R μ μ ∧ ∀ i, R '' P i = Q i := by
  classical
  choose φ hφ using fun i => exists_cell_equiv μ (hP i) (hQ i) (hμ i) (hpos i)
  choose a ha using fun x => mem_iUnion.1 (hPu.symm ▸ mem_univ x : x ∈ ⋃ i, P i)
  choose b hb using fun y => mem_iUnion.1 (hQu.symm ▸ mem_univ y : y ∈ ⋃ i, Q i)
  have haeq : ∀ {x i}, x ∈ P i → a x = i := fun {x i} hx => by
    by_contra h
    exact Set.disjoint_left.1 (hPd h : Disjoint (P (a x)) (P i)) (ha x) hx
  have hbeq : ∀ {y i}, y ∈ Q i → b y = i := fun {y i} hy => by
    by_contra h
    exact Set.disjoint_left.1 (hQd h : Disjoint (Q (b y)) (Q i)) (hb y) hy
  let f : X → X := fun x => (φ (a x) ⟨x, ha x⟩ : X)
  let g : X → X := fun y => ((φ (b y)).symm ⟨y, hb y⟩ : X)
  have hf : ∀ i x (hx : x ∈ P i), f x = φ i ⟨x, hx⟩ := by
    intro i x hx
    have key : ∀ j (h : j = i) (hx' : x ∈ P j), ((φ j ⟨x, hx'⟩ : Q j) : X) = φ i ⟨x, hx⟩ := by
      intro j h hx'
      subst h
      rfl
    exact key _ (haeq hx) _
  have hg : ∀ i y (hy : y ∈ Q i), g y = (φ i).symm ⟨y, hy⟩ := by
    intro i y hy
    have key : ∀ j (h : j = i) (hy' : y ∈ Q j),
        (((φ j).symm ⟨y, hy'⟩ : P j) : X) = (φ i).symm ⟨y, hy⟩ := by
      intro j h hy'
      subst h
      rfl
    exact key _ (hbeq hy) _
  have hgf : ∀ x, g (f x) = x := by
    intro x
    rw [hf (a x) x (ha x), hg (a x) _ (φ (a x) ⟨x, ha x⟩).2]
    simp
  have hfg : ∀ y, f (g y) = y := by
    intro y
    rw [hg (b y) y (hb y), hf (b y) _ ((φ (b y)).symm ⟨y, hb y⟩).2]
    simp
  have hfm : Measurable f := measurable_of_cover hP hPu fun i => by
    have e : (fun x : P i => f x) = fun x => ((φ i x : Q i) : X) := by
      funext x
      exact hf i x x.2
    rw [e]
    exact measurable_subtype_coe.comp (φ i).measurable
  have hgm : Measurable g := measurable_of_cover hQ hQu fun i => by
    have e : (fun y : Q i => g y) = fun y => (((φ i).symm y : P i) : X) := by
      funext y
      exact hg i y y.2
    rw [e]
    exact measurable_subtype_coe.comp (φ i).symm.measurable
  let R : X ≃ᵐ X :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      measurable_toFun := hfm, measurable_invFun := hgm }
  refine ⟨R, ⟨R.measurable, ?_⟩, ?_⟩
  · ext B hB
    rw [R.map_apply, measure_eq_tsum_inter μ hP hPd hPu (R.measurable hB),
      measure_eq_tsum_inter μ hQ hQd hQu hB]
    congr 1
    funext i
    have e1 : R ⁻¹' B ∩ P i = Subtype.val '' (φ i ⁻¹' (Subtype.val ⁻¹' B)) := by
      ext x
      constructor
      · rintro ⟨hxB, hx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        change ((φ i ⟨x, hx⟩ : Q i) : X) ∈ B
        rw [← hf i x hx]
        exact hxB
      · rintro ⟨⟨x, hx⟩, h, rfl⟩
        refine ⟨?_, hx⟩
        change f x ∈ B
        rw [hf i x hx]
        exact h
    have e2 : B ∩ Q i = Subtype.val '' (Subtype.val ⁻¹' B : Set (Q i)) := by
      rw [Subtype.image_preimage_coe, inter_comm]
    rw [e1, e2, ← comap_subtype_coe_apply (hP i), ← comap_subtype_coe_apply (hQ i), ← hφ i,
      Measure.map_apply (φ i).measurable (measurable_subtype_coe hB)]
  · intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change f x ∈ Q i
      rw [hf i x hx]
      exact (φ i ⟨x, hx⟩).2
    · intro hy
      refine ⟨g y, ?_, hfg y⟩
      rw [hg i y hy]
      exact Subtype.property _

end MathlibExt.StandardProbabilitySpace
