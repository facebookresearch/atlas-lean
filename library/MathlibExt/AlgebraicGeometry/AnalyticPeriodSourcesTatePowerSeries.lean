/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProperSmoothSources
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Restricted power series over a complete Tate pair

The coefficients tend to zero along the cofinite filter on multi-indices.
The topology on the series uses a single zero neighborhood for all coefficients. The coefficient
functions form a closed subgroup for uniform convergence. Series over the ring of definition form
an open bounded subring: a power of a topologically nilpotent unit gives a principal ideal of
definition there.

For the plus ring, a series differs from a polynomial by an element of any prescribed zero
neighborhood. After this truncation, a monic relation over the plus ring can be approximated by a
polynomial relation whose error still has plus coefficients. Integral closedness of the original
plus ring then applies coefficient by coefficient.

Sources: Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Sections 5–7.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticPeriodSources

open Filter Topology MvPowerSeries
open scoped UniformConvergence
open MathlibExt.AlgebraicGeometry AnalyticTateAdicModels AnalyticProperSmoothSources
open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} (P : TatePair p) {n : ℕ}

private abbrev Deg (n : ℕ) := Fin n →₀ ℕ

private def terms (k : ℕ) : AddSubgroup P.ring :=
  (P.definition.ideal ^ k).toAddSubgroup.map P.definition.ring.subtype.toAddMonoidHom

private theorem baseBasis : (𝓝 (0 : P.ring)).HasBasis (fun _ : ℕ => True)
    (fun k => (terms P k : Set P.ring)) := by
  have he : map (Subtype.val : P.definition.ring → P.ring) (𝓝 0) = 𝓝 0 :=
    P.definition.open_ring.isOpenEmbedding_subtypeVal.map_nhds_eq 0
  rw [← he]
  exact P.definition.adic.hasBasis_nhds_zero.map Subtype.val

private def decays (f : MvPowerSeries (Fin n) P.ring) : Prop :=
  Tendsto (fun d => coeff d f) cofinite (𝓝 0)

private theorem decays_mul {f g : MvPowerSeries (Fin n) P.ring}
    (hf : decays P f) (hg : decays P g) : decays P (f * g) := by
  classical
  apply (baseBasis P).tendsto_right_iff.mpr
  intro k _
  let U := terms P k
  have hU : (U : Set P.ring) ∈ 𝓝 0 := (baseBasis P).mem_of_mem (i := k) trivial
  have hfg := tendsto_mul_cofinite_nhds_zero hf hg
  let bad := {ij : Deg n × Deg n | coeff ij.1 f * coeff ij.2 g ∉ U}
  have hbad : bad.Finite := eventually_cofinite.mp (hfg.eventually_mem hU)
  filter_upwards [(hbad.image (fun ij => ij.1 + ij.2)).eventually_cofinite_notMem] with d hd
  change coeff d (f * g) ∈ U
  rw [coeff_mul]
  apply U.sum_mem
  intro ij hij
  by_contra h
  exact hd ⟨ij, h, Finset.mem_antidiagonal.mp hij⟩

private theorem decays_C (a : P.ring) : decays (n := n) P (C a) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_cofinite_ne (0 : Deg n)] with d hd
  simp [coeff_C, hd]

private def seriesRing (n : ℕ) : Subring (MvPowerSeries (Fin n) P.ring) where
  carrier := {f | decays P f}
  zero_mem' := by
    simpa [decays] using (tendsto_const_nhds (x := (0 : P.ring)) (f := (cofinite : Filter (Deg n))))
  one_mem' := by simpa using decays_C (n := n) P 1
  add_mem' := by
    intro f g hf hg
    simpa [decays] using (show decays P f from hf).add (show decays P g from hg)
  neg_mem' := by
    intro f hf
    simpa [decays] using (show decays P f from hf).neg
  mul_mem' := fun hf hg => decays_mul P hf hg

private abbrev S (P : TatePair p) (n : ℕ) := ↥(seriesRing P n)

private def constHom : P.ring →+* S P n :=
  C.codRestrict _ (decays_C P)

private def coord : S P n →+ (Deg n →ᵤ P.ring) where
  toFun f := UniformFun.ofFun (fun d => coeff d f.val)
  map_zero' := funext fun d => (coeff d).map_zero
  map_add' f g := funext fun d => (coeff d).map_add f.val g.val

private instance seriesUniform : UniformSpace (S P n) :=
  UniformSpace.comap (coord (n := n) P) inferInstance

private theorem coord_injective : Function.Injective (coord (n := n) P) := by
  intro f g h
  apply Subtype.ext
  exact MvPowerSeries.ext fun d => congrArg (fun u : Deg n →ᵤ P.ring => UniformFun.toFun u d) h

private theorem coord_uniformEmbedding : IsUniformEmbedding (coord (n := n) P) :=
  ⟨⟨rfl⟩, coord_injective P⟩

private instance seriesUniformAdd : IsUniformAddGroup (S P n) :=
  IsUniformInducing.isUniformAddGroup (coord P) (coord_uniformEmbedding P).isUniformInducing

private instance seriesT2 : T2Space (S P n) := (coord_uniformEmbedding P).isEmbedding.t2Space

private theorem seriesBasis {ι : Type*} {q : ι → Prop} {U : ι → Set P.ring}
    (h : (𝓝 (0 : P.ring)).HasBasis q U) : (𝓝 (0 : S P n)).HasBasis q
      (fun i => {f | ∀ d, coeff d f.val ∈ U i}) := by
  rw [(coord_uniformEmbedding P).isEmbedding.nhds_eq_comap, map_zero]
  exact (UniformFun.hasBasis_nhds_zero_of_basis h).comap _

private instance seriesComplete : CompleteSpace (S P n) := by
  apply (coord_uniformEmbedding P).isUniformInducing.completeSpace
  apply IsClosed.isComplete
  have hr : Set.range (coord (n := n) P) = {u | Tendsto (UniformFun.toFun u) cofinite (𝓝 0)} := by
    ext u
    exact ⟨fun ⟨f, e⟩ => e ▸ f.property, fun h => ⟨⟨UniformFun.toFun u, h⟩, rfl⟩⟩
  rw [hr]
  have he : Equicontinuous (fun d (u : Deg n →ᵤ P.ring) => UniformFun.toFun u d) :=
    equicontinuous_iff_continuous.mpr continuous_id
  exact he.isClosed_setOfPred_tendsto continuous_const

private theorem convolution_mem (U : AddSubgroup P.ring) (f g : S P n)
    (h : ∀ i j, coeff i f.val * coeff j g.val ∈ U) (d : Deg n) : coeff d (f * g).val ∈ U := by
  classical
  change coeff d (f.val * g.val) ∈ U
  rw [coeff_mul]
  exact U.sum_mem fun ij _ => h ij.1 ij.2

private theorem all_mem {V : Set P.ring} (hV : V ∈ 𝓝 0) :
    {f : S P n | ∀ d, coeff d f.val ∈ V} ∈ 𝓝 0 :=
  (seriesBasis P (𝓝 (0 : P.ring)).basis_sets).mem_of_mem hV

private theorem tendsto_mul_left (f : S P n) : Tendsto (fun g => f * g) (𝓝 0) (𝓝 0) := by
  apply (seriesBasis P (baseBasis P)).tendsto_right_iff.mpr
  intro k _
  let U := terms P k
  have hU : (U : Set P.ring) ∈ 𝓝 0 := (baseBasis P).mem_of_mem (i := k) trivial
  let K := insert (0 : P.ring) (Set.range (fun d => coeff d f.val))
  have hK : IsCompact K := (show decays P f.val from f.property).isCompact_insert_range_of_cofinite
  have hprod := hK.mem_nhdsSet_prod_of_forall (l := 𝓝 (0 : P.ring))
    (s := {xy | xy.1 * xy.2 ∈ U}) (fun x _ => by
      rw [← nhds_prod_eq]
      exact (continuous_mul.tendsto (x, 0)).eventually_mem (by simpa using hU))
  obtain ⟨W, hW, V, hV, h⟩ := mem_prod_iff.mp hprod
  filter_upwards [all_mem (n := n) P hV] with g hg
  exact convolution_mem P U f g fun i j => @h (coeff i f.val, coeff j g.val)
    ⟨subset_of_mem_nhdsSet hW (Set.mem_insert_of_mem _ ⟨i, rfl⟩), hg j⟩

private instance seriesTopRing : IsTopologicalRing (S P n) := by
  apply IsTopologicalRing.of_addGroup_of_nhds_zero _ (tendsto_mul_left P)
    (fun f => by simpa only [mul_comm _ f] using tendsto_mul_left P f)
  apply (seriesBasis P (baseBasis P)).tendsto_right_iff.mpr
  intro k _
  let U := terms P k
  have hU : (U : Set P.ring) ∈ 𝓝 0 := (baseBasis P).mem_of_mem (i := k) trivial
  have hprod : {xy : P.ring × P.ring | xy.1 * xy.2 ∈ U} ∈ 𝓝 0 ×ˢ 𝓝 0 := by
    rw [← nhds_prod_eq]
    exact (continuous_mul.tendsto (0, 0)).eventually_mem (by simpa using hU)
  obtain ⟨V, hV, W, hW, h⟩ := mem_prod_iff.mp hprod
  apply mem_of_superset (prod_mem_prod (all_mem (n := n) P hV) (all_mem (n := n) P hW))
  intro fg hfg
  exact convolution_mem P U fg.1 fg.2 fun i j =>
    @h (coeff i fg.1.val, coeff j fg.2.val) ⟨hfg.1 i, hfg.2 j⟩

private theorem constant_continuous : Continuous (constHom (n := n) P) := by
  apply continuous_of_tendsto_nhds_zero (constHom (n := n) P).toAddMonoidHom
  apply (seriesBasis P (baseBasis P)).tendsto_right_iff.mpr
  intro k _
  filter_upwards [(baseBasis P).mem_of_mem (i := k) trivial] with a ha d
  change coeff d (C a) ∈ terms P k
  classical
  rw [coeff_C]
  split <;> first | exact ha | exact (terms P k).zero_mem

private def coeffRing (D : Subring P.ring) : Subring (S P n) where
  carrier := {f | ∀ d, coeff d f.val ∈ D}
  zero_mem' d := by simp
  one_mem' d := by
    classical
    change coeff d (1 : MvPowerSeries (Fin n) P.ring) ∈ D
    rw [← map_one C, coeff_C]
    split <;> simp
  add_mem' {f g} hf hg d := by
    change coeff d (f.val + g.val) ∈ D
    rw [map_add]
    exact D.add_mem (hf d) (hg d)
  neg_mem' {f} hf d := by
    change coeff d (-f.val) ∈ D
    rw [map_neg]
    exact D.neg_mem (hf d)
  mul_mem' {f g} hf hg := convolution_mem P D.toAddSubgroup f g (fun i j => D.mul_mem (hf i) (hg j))

private theorem coeffRing_open (D : Subring P.ring) (h : IsOpen (D : Set P.ring)) :
    IsOpen (coeffRing (n := n) P D : Set (S P n)) :=
  (coeffRing P D).toAddSubgroup.isOpen_of_mem_nhds (all_mem P (h.mem_nhds D.zero_mem))

private theorem base_bounded : IsBoundedSet P.ring (P.definition.ring : Set P.ring) := by
  intro U hU
  obtain ⟨k, _, h⟩ := (baseBasis P).mem_iff.mp hU
  refine ⟨terms P k, (baseBasis P).mem_of_mem trivial, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ s hs
  exact h ⟨v * ⟨s, hs⟩, Ideal.mul_mem_right _ _ hv, rfl⟩

private theorem coeffRing_bounded (D : Subring P.ring) (hD : IsBoundedSet P.ring (D : Set P.ring)) :
    IsBoundedSet (S P n) (coeffRing (n := n) P D : Set (S P n)) := by
  intro U hU
  obtain ⟨k, _, h⟩ := (seriesBasis P (baseBasis P)).mem_iff.mp hU
  obtain ⟨V, hV, hmul⟩ := hD (terms P k) ((baseBasis P).mem_of_mem trivial)
  exact ⟨_, all_mem P hV, fun f hf g hg => h <|
    convolution_mem P _ f g (fun i j => hmul _ (hf i) _ (hg j))⟩

section BoundedRing

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

private theorem bounded_iff (D : Subring A) (hD : IsOpen (D : Set A))
    (hb : IsBoundedSet A (D : Set A)) (t : Aˣ) (ht : IsTopologicallyNilpotent (t : A))
    (E : Set A) : IsBoundedSet A E ↔ ∃ u : Aˣ, ∀ x ∈ E, (u : A) * x ∈ D := by
  constructor
  · intro h
    obtain ⟨V, hV, hv⟩ := h D (hD.mem_nhds D.zero_mem)
    obtain ⟨k, hk⟩ := (ht.eventually_mem hV).exists
    exact ⟨t ^ k, hv _ hk⟩
  · rintro ⟨u, hu⟩ U hU
    obtain ⟨V, hV, hv⟩ := hb U hU
    have hc : Continuous (fun x : A => x * (↑u⁻¹ : A)) := continuous_id.mul continuous_const
    refine ⟨_, (hc.tendsto 0).eventually_mem (by simpa using hV), fun v h x hx => ?_⟩
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using hv _ h _ (hu x hx)

private def pbRing (D : Subring A) : Subring A where
  carrier := {x | ∃ u : Aˣ, ∀ k : ℕ, (u : A) * x ^ k ∈ D}
  zero_mem' := ⟨1, fun k => by simpa using D.pow_mem D.zero_mem k⟩
  one_mem' := ⟨1, fun k => by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, fun k => ?_⟩
    rw [add_pow, Finset.mul_sum]
    apply D.sum_mem
    intro i _
    simpa only [Units.val_mul, mul_assoc, mul_left_comm, mul_comm] using
      D.mul_mem (D.mul_mem (hu i) (hv (k - i))) (natCast_mem D (k.choose i))
  neg_mem' := by
    rintro x ⟨u, hu⟩
    refine ⟨u, fun k => ?_⟩
    simpa only [← mul_pow, mul_neg_one, neg_one_mul, mul_assoc, mul_comm, mul_left_comm] using
      D.mul_mem (hu k) (D.pow_mem (D.neg_mem D.one_mem) k)
  mul_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, fun k => ?_⟩
    simpa only [Units.val_mul, mul_pow, mul_mul_mul_comm] using D.mul_mem (hu k) (hv k)

private theorem pbRing_iff (D : Subring A) (hD : IsOpen (D : Set A))
    (hb : IsBoundedSet A (D : Set A)) (t : Aˣ) (ht : IsTopologicallyNilpotent (t : A)) (a : A) :
    a ∈ pbRing D ↔ IsPowerBounded A a := by
  rw [IsPowerBounded, bounded_iff D hD hb t ht]
  simp only [Set.forall_mem_range]
  rfl

omit [TopologicalSpace A] [IsTopologicalRing A] in
private theorem subring_le_pb (D : Subring A) : D ≤ pbRing D := fun x hx =>
  ⟨1, fun k => by simpa using D.pow_mem hx k⟩

private noncomputable def adicPair (D : Subring A) (hD : IsOpen (D : Set A))
    (hb : IsBoundedSet A (D : Set A)) (t : Aˣ) (ht : IsTopologicallyNilpotent (t : A)) :
    PairOfDefinition A := by
  classical
  apply Classical.choice
  have hev := ht.eventually_mem (hD.mem_nhds D.zero_mem)
  obtain ⟨j, hj, hmem⟩ := ((eventually_ge_atTop 1).and hev).exists
  let u : Aˣ := t ^ j
  let a : D := ⟨(u : A), hmem⟩
  have hu : IsTopologicallyNilpotent (u : A) := by
    have htop : Tendsto (fun k : ℕ => j * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hj) tendsto_id
    simpa only [IsTopologicallyNilpotent, u, Units.val_pow_eq_pow_val, ← pow_mul,
      Function.comp_def] using ht.comp htop
  refine ⟨⟨D, hD, Ideal.span {a}, Submodule.fg_span_singleton a, isAdic_iff.mpr ⟨?_, ?_⟩⟩⟩
  · intro k
    rw [Ideal.span_singleton_pow]
    let F : D → A := fun x => (↑((u ^ k)⁻¹) : A) * (x : A)
    have he : (↑(Ideal.span {a ^ k}) : Set D) = F ⁻¹' (D : Set A) := by
      ext x
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        change (↑((u ^ k)⁻¹) : A) * ((u : A) ^ k * (y : A)) ∈ D
        simpa only [← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left] using y.property
      · intro hx
        refine ⟨⟨F x, hx⟩, Subtype.ext ?_⟩
        change (x : A) = (u : A) ^ k * ((↑((u ^ k)⁻¹) : A) * x)
        rw [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
    rw [he]
    exact hD.preimage (continuous_const.mul continuous_subtype_val)
  · intro V hV
    have hzero : (Subtype.val '' V : Set A) ∈ 𝓝 0 := by
      have he : map (Subtype.val : D → A) (𝓝 0) = 𝓝 0 :=
        hD.isOpenEmbedding_subtypeVal.map_nhds_eq 0
      rw [← he]
      exact image_mem_map hV
    obtain ⟨W, hW, hmul⟩ := hb _ hzero
    obtain ⟨k, hk⟩ := (hu.eventually_mem hW).exists
    refine ⟨k, ?_⟩
    rw [Ideal.span_singleton_pow]
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨z, hz, he⟩ := hmul _ hk _ y.property
    have heq : z = a ^ k * y := Subtype.ext he
    exact heq ▸ hz

end BoundedRing

private abbrev Poly (P : TatePair p) (n : ℕ) := MvPolynomial (Fin n) P.ring

private def polyHom : Poly P n →+* S P n :=
  MvPolynomial.coeToMvPowerSeries.ringHom.codRestrict _ fun a => by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [a.support.eventually_cofinite_notMem] with d hd
    exact MvPolynomial.notMem_support_iff.mp hd

private theorem approx (f : S P n) (V : Set (S P n)) (hV : V ∈ 𝓝 0) :
    ∃ g : Poly P n, f - polyHom P g ∈ V ∧ ∀ d, g.coeff d = coeff d f.val ∨ g.coeff d = 0 := by
  classical
  obtain ⟨k, _, hk⟩ := (seriesBasis P (baseBasis P)).mem_iff.mp hV
  have hb : {d | coeff d f.val ∉ terms P k}.Finite := eventually_cofinite.mp
    ((show decays P f.val from f.property).eventually_mem ((baseBasis P).mem_of_mem trivial))
  refine ⟨truncFinset P.ring hb.toFinset f.val, hk ?_, ?_⟩
  · intro d
    change coeff d (f.val - (↑(truncFinset P.ring hb.toFinset f.val) : MvPowerSeries _ _)) ∈ _
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset]
    by_cases hd : d ∈ hb.toFinset
    · simp [hd]
    · simpa [hd] using (show coeff d f.val ∈ terms P k by simpa using hd)
  · intro d
    rw [coeff_truncFinset]
    split <;> simp

private theorem const_mem (D : Subring P.ring) {a : P.ring} (ha : a ∈ D) :
    constHom (n := n) P a ∈ coeffRing P D := by
  classical
  intro d
  change coeff d (C a) ∈ D
  rw [coeff_C]
  split <;> first | exact ha | exact D.zero_mem

private def seriesParameter : (S P n)ˣ := Units.map (constHom P).toMonoidHom P.parameter

private theorem parameter_nil : IsTopologicallyNilpotent (seriesParameter (n := n) P : S P n) :=
  P.parameter_nilpotent.map (φ := constHom P) (constant_continuous P)

private abbrev L (P : TatePair p) (n : ℕ) := coeffRing (n := n) P P.definition.ring

private theorem const_pb {a : P.ring} (ha : a ∈ P.powerbounded) :
    constHom P a ∈ pbRing (L P n) := by
  obtain ⟨u, hu⟩ := (bounded_iff P.definition.ring P.definition.open_ring (base_bounded P)
    P.parameter P.parameter_nilpotent _).mp ((P.powerbounded_mem a).mp ha)
  refine ⟨Units.map (constHom P).toMonoidHom u, fun k => ?_⟩
  change constHom P (u : P.ring) * (constHom P a) ^ k ∈ L P n
  rw [← map_pow, ← map_mul]
  exact const_mem P _ (hu _ ⟨k, rfl⟩)

private theorem poly_pb (g : Poly P n) (hg : ∀ d, g.coeff d ∈ P.plus) :
    polyHom P g ∈ pbRing (L P n) := by
  classical
  rw [MvPolynomial.as_sum g]
  simp only [map_sum]
  apply (pbRing (L P n)).sum_mem
  intro d _
  have hm : polyHom P (MvPolynomial.monomial d (1 : P.ring)) ∈ L P n := by
    intro i
    change (MvPolynomial.monomial d (1 : P.ring)).coeff i ∈ P.definition.ring
    rw [MvPolynomial.coeff_monomial]
    split <;> simp
  have he : polyHom P (MvPolynomial.monomial d (g.coeff d)) =
      constHom P (g.coeff d) * polyHom P (MvPolynomial.monomial d 1) := by
    have hc (a : P.ring) : polyHom (n := n) P (MvPolynomial.C a) = constHom P a :=
      Subtype.ext (MvPolynomial.coe_C a)
    rw [← hc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [he]
  exact (pbRing (L P n)).mul_mem (const_pb P (P.plus_bound (hg d))) (subring_le_pb _ hm)

private theorem plus_le_pb : coeffRing (n := n) P P.plus ≤ pbRing (L P n) := by
  intro f hf
  obtain ⟨g, h, hg⟩ := approx P f (L P n)
    ((coeffRing_open P _ P.definition.open_ring).mem_nhds (L P n).zero_mem)
  have hpol := poly_pb P g fun d => (hg d).elim (fun e => e ▸ hf d) (fun e => e ▸ P.plus.zero_mem)
  simpa only [sub_add_cancel] using (pbRing (L P n)).add_mem (subring_le_pb _ h) hpol

private theorem integral_pullback {R A B : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra R A]
    (i : A →+* B) (T : Subring B) (hT : IsOpen (T : Set B))
    (approxT : ∀ (c : T) (V : Set B), V ∈ 𝓝 0 → ∃ r : R, i (algebraMap R A r) - c ∈ V)
    (liftT : ∀ a, i a ∈ T → ∃ r : R, algebraMap R A r = a)
    (y : A) (hy : IsIntegral T (i y)) : IsIntegral R y := by
  classical
  obtain ⟨p, hp, hz⟩ := hy
  let m := p.natDegree
  have alg (c : T) : algebraMap T B c = (c : B) := rfl
  have rel : (i y) ^ m + ∑ k ∈ Finset.range m, (p.coeff k : B) * (i y) ^ k = 0 := by
    have e := congrArg (Polynomial.aeval (i y) : Polynomial T → B) hp.as_sum
    simpa only [m, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      alg] using e.symm.trans hz
  have near (k : ℕ) : ∃ r : R, (i (algebraMap R A r) - (p.coeff k : B)) *
      (i y) ^ k * i y ∈ T := by
    let F := fun b : B => b * (i y) ^ k * i y
    have hF : Continuous F := (continuous_id.mul continuous_const).mul continuous_const
    have h0 : (T : Set B) ∈ 𝓝 (F 0) := by simpa [F] using hT.mem_nhds T.zero_mem
    exact approxT _ (F ⁻¹' (T : Set B)) ((hF.tendsto 0).eventually_mem h0)
  choose b hb using near
  let q : Polynomial R := Polynomial.X ^ m +
    ∑ k ∈ Finset.range m, Polynomial.C (b k) * Polynomial.X ^ k
  have hq : q.Monic := Polynomial.monic_X_pow_add (by
    simp_rw [← Fin.sum_univ_eq_sum_range, Polynomial.degree_sum_fin_lt])
  apply IsIntegral.of_aeval_monic (hq.mul Polynomial.monic_X) (by simp [hq.ne_zero])
  obtain ⟨r, hr⟩ := liftT (Polynomial.aeval y (q * Polynomial.X)) (by
    have hsum := T.sum_mem (fun k (_ : k ∈ Finset.range m) => hb k)
    change (∑ k ∈ Finset.range m,
      (i (algebraMap R A (b k)) - (p.coeff k : B)) * (i y) ^ k * i y) ∈ T at hsum
    simp only [q, map_mul, map_sum, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [← Finset.sum_mul, sub_mul, Finset.sum_sub_distrib] at hsum
    rw [← neg_eq_of_add_eq_zero_right rel] at hsum
    simpa only [neg_mul, sub_neg_eq_add, add_mul, add_comm] using hsum)
  exact hr ▸ isIntegral_algebraMap

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem liftPoly {g : Poly P n} (hg : ∀ d, g.coeff d ∈ P.plus) :
    ∃ b : MvPolynomial (Fin n) P.plus, algebraMap _ (Poly P n) b = g := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨d, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
  exact ⟨⟨_, hg d⟩, rfl⟩

private theorem plus_integral : IsIntegrallyClosedIn (coeffRing (n := n) P P.plus) (S P n) := by
  classical
  apply Subring.isIntegrallyClosedIn_iff.mpr
  intro f hf
  rcases subsingleton_or_nontrivial P.ring with h | h
  · intro d
    rw [Subsingleton.elim (coeff d f.val) 0]
    exact P.plus.zero_mem
  let T := coeffRing (n := n) P P.plus
  have hop := coeffRing_open (n := n) P _ P.plus_open
  obtain ⟨g, hsub, _⟩ := approx P f T (hop.mem_nhds T.zero_mem)
  have hdiff : IsIntegral T (f - polyHom P g) :=
    isIntegral_algebraMap (x := (⟨_, hsub⟩ : T))
  have hpol : IsIntegral T (polyHom P g) := by simpa using hf.sub hdiff
  have hd : IsIntegral (MvPolynomial (Fin n) P.plus) g := by
    apply integral_pullback (polyHom P) T hop _ (fun a ha => liftPoly P ha) g hpol
    intro c V hV
    have hneg : {z : S P n | -z ∈ V} ∈ 𝓝 0 := (continuous_neg.tendsto 0).eventually_mem
      (by simpa using hV)
    obtain ⟨a, hnear, ha⟩ := approx P c.val _ hneg
    obtain ⟨b, rfl⟩ := liftPoly P (g := a) fun d =>
      (ha d).elim (fun e => e ▸ c.property d) (fun e => e ▸ P.plus.zero_mem)
    exact ⟨b, by simpa only [Set.mem_ofPred_eq, neg_sub] using hnear⟩
  have hg : polyHom P g ∈ T := fun d => Subring.isIntegrallyClosedIn_iff.mp P.plus_integral
    ((MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hd) d)
  simpa only [sub_add_cancel] using T.add_mem hsub hg

private def powerSeriesPair (n : ℕ) : TatePair p where
  ring := CommRingCat.of (S P n)
  definition := adicPair (L P n) (coeffRing_open P _ P.definition.open_ring)
    (coeffRing_bounded P _ (base_bounded P)) (seriesParameter P) (parameter_nil P)
  powerbounded := pbRing (L P n)
  powerbounded_mem := pbRing_iff (L P n) (coeffRing_open P _ P.definition.open_ring)
    (coeffRing_bounded P _ (base_bounded P)) (seriesParameter P) (parameter_nil P)
  plus := coeffRing P P.plus
  plus_open := coeffRing_open P _ P.plus_open
  plus_integral := plus_integral P
  plus_bound := plus_le_pb P
  parameter := seriesParameter P
  parameter_nilpotent := parameter_nil P
  p_nilpotent := by
    change IsTopologicallyNilpotent (p : S P n)
    simpa only [map_natCast] using
      P.p_nilpotent.map (φ := constHom (n := n) P) (constant_continuous P)

/-- The actual finite restricted-series Tate algebra and its coefficient-uniform topology. -/
public def tatePowerSeries (p : ℕ) (P : TatePair p) (n : ℕ) : TatePowerSeries p P n where
  series := seriesRing P n
  restricted _ := Iff.rfl
  pair := powerSeriesPair P n
  coordinates := RingEquiv.refl (S P n)
  scalar := ⟨constHom P, constant_continuous P, fun _ ha => const_mem P _ ha⟩
  scalar_coefficients a d := coeff_C d a
  coefficient_neighborhoods _ := (seriesBasis P (𝓝 (0 : P.ring)).basis_sets).mem_iff
  plus_coefficients _ := Iff.rfl

end WantedExt.AlgebraicGeometry.AnalyticPeriodSources
