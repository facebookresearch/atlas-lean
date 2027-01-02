/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import MathlibExt.GroupTheory.CompactGroupSemisimple
import MathlibExt.Topology.Algebra.PeterWeyl

/-!
# Ergodicity of free group automorphisms on tuples in a compact connected Lie group

`goldmanErgodicity_holds` proves that every measurable subset of `Gⁿ` invariant under
`Aut(F_n)` is null or conull for product Haar measure when `n ≥ 3` and `G` is a compact
connected Lie group.

The proof shows that almost every pair generates a dense subgroup. In a finite-dimensional
representation, a generic pair has the same fixed vectors as the whole group. Peter–Weyl
separation and uniform approximation then distinguish the generated subgroup from any disjoint
coset. Words in two of the generators can therefore translate a third coordinate by a dense
subgroup. Applying Fubini to these coordinate sections gives the null-or-conull conclusion.


## Attribution
Source: B. Farb (ed.), Problems on Mapping Class Groups and Related Topics (2006), Ch. 13 (W.
Goldman), Conjecture 2.3. UnsolvedMath record UM-11000190 (`AMR-109-0190`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190Wanted

open scoped ContDiff Manifold

/-- The action of `φ ∈ Aut(F_n)` on `Hom(F_n, G) = Gⁿ` by precomposition: the homomorphism sending
the basis element `eᵢ` to `gᵢ` is sent to the one sending `eᵢ` to its value at `φ(eᵢ)`. -/
def autAction {n : ℕ} {G : Type*} [Group G] (φ : MulAut (FreeGroup (Fin n))) (g : Fin n → G) :
    Fin n → G :=
  fun i => FreeGroup.lift g (φ (FreeGroup.of i))

/-- Goldman's conjecture (Farb (ed.), Problems on Mapping Class Groups, Ch. 13, Conjecture 2.3),
in the form proved by Gelander: for `n ≥ 3` and every compact connected Lie group `G`, the action
of `Aut(F_n)` on `Hom(F_n, G) = Gⁿ` is ergodic for Haar measure: an invariant measurable set is
null or conull. -/
def goldmanErgodicity : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (A : Set (Fin n → G)), MeasurableSet A →
    (∀ φ : MulAut (FreeGroup (Fin n)), autAction φ ⁻¹' A = A) →
    MeasureTheory.Measure.pi (fun _ => μ) A = 0 ∨ MeasureTheory.Measure.pi (fun _ => μ) Aᶜ = 0

open MeasureTheory Filter

private def shear {n : ℕ} (i : Fin (n + 1)) (w : FreeGroup (Fin n)) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (i.insertNth (FreeGroup.map i.succAbove w * FreeGroup.of i)
    (FreeGroup.of ∘ i.succAbove))

private lemma shear_comp_map {n : ℕ} (i : Fin (n + 1)) (v w : FreeGroup (Fin n)) :
    shear i v (FreeGroup.map i.succAbove w) = FreeGroup.map i.succAbove w := by
  apply FreeGroup.map.unique ((shear i v).comp (FreeGroup.map i.succAbove))
  intro j
  simp [shear]

private lemma shear_inverse {n : ℕ} (i : Fin (n + 1)) (w : FreeGroup (Fin n)) :
    (shear i w⁻¹).comp (shear i w) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  refine i.forall_iff_succAbove.2 ⟨?_, ?_⟩
  · change shear i w⁻¹ (FreeGroup.lift _ (FreeGroup.of i)) = FreeGroup.of i
    rw [FreeGroup.lift_apply_of, Fin.insertNth_apply_same, map_mul, shear_comp_map]
    simp [shear, ← mul_assoc]
  · intro j
    simp [shear]

private def shearAut {n : ℕ} (i : Fin (n + 1)) (w : FreeGroup (Fin n)) :
    MulAut (FreeGroup (Fin (n + 1))) :=
  (shear i w).toMulEquiv (shear i w⁻¹) (shear_inverse i w) (by simpa using shear_inverse i w⁻¹)

private lemma shear_action {n : ℕ} {G : Type*} [Group G] (i : Fin (n + 1))
    (w : FreeGroup (Fin n)) (x : Fin n → G) (t : G) :
    autAction (shearAut i w) (i.insertNth t x) = i.insertNth (FreeGroup.lift x w * t) x := by
  have h : FreeGroup.lift (i.insertNth t x) (FreeGroup.map i.succAbove w) = FreeGroup.lift x w :=
    FreeGroup.lift_unique ((FreeGroup.lift (i.insertNth t x)).comp (FreeGroup.map i.succAbove))
      (by intro j; simp)
  apply funext
  change ∀ k, FreeGroup.lift _ (shear i w (FreeGroup.of k)) = _
  refine i.forall_iff_succAbove.2 ⟨?_, ?_⟩
  · simp [shear, h]
  · intro j
    simp [shear]

/-- A measurable invariant set has a null or conull section at every densely generating tuple. -/
private theorem section_aeconst_of_dense {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] [μ.InnerRegular] [μ.IsMulLeftInvariant]
    {A : Set (Fin (n + 1) → G)} (hA : MeasurableSet A)
    (hinv : ∀ φ : MulAut (FreeGroup (Fin (n + 1))), autAction φ ⁻¹' A = A)
    (i : Fin (n + 1)) (x : Fin n → G) (hd : DenseRange (FreeGroup.lift x)) :
    EventuallyEmptyOrUniv ((fun t => i.insertNth t x) ⁻¹' A) (ae μ) := by
  have hm : Measurable (fun t : G => i.insertNth (α := fun _ => G) t x) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => G) i).symm.measurable.comp
      (measurable_id.prodMk measurable_const)
  apply aeconst_of_dense_setOfPred_preimage_smul_eq (M := G) (hA.preimage hm).nullMeasurableSet
  apply hd.mono
  rintro _ ⟨w, rfl⟩
  ext t
  simpa only [Set.mem_preimage, shear_action, smul_eq_mul] using
    Set.ext_iff.mp (hinv (shearAut i w)) (i.insertNth t x)

section Product

open scoped Pointwise
open Set MeasureTheory.Measure

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasure μ] [μ.InnerRegular] [μ.IsMulLeftInvariant]
  {A : Set (Fin (n + 1) → G)}

/-- Multiplication in one coordinate preserves the invariant set up to a null set. -/
private lemma single_preimage_ae (hA : MeasurableSet A)
    (hinv : ∀ φ : MulAut (FreeGroup (Fin (n + 1))), autAction φ ⁻¹' A = A)
    (hd : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), DenseRange (FreeGroup.lift x))
    (i : Fin (n + 1)) (b : G) :
    (fun y => Pi.mulSingle i b * y) ⁻¹' A =ᵐ[Measure.pi (fun _ => μ)] A := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) i
  have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hm (a : G) : Measurable (fun p : (Fin n → G) × G =>
      i.insertNth (α := fun _ => G) (a * p.2) p.1) :=
    e.symm.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)
  have hpair : ∀ᵐ p ∂(Measure.pi (fun _ : Fin n => μ)).prod μ,
      i.insertNth (b * p.2) p.1 ∈ A ↔ i.insertNth p.2 p.1 ∈ A := by
    apply (ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hd] with x hx
      have hc := section_aeconst_of_dense μ hA hinv i x hx
      rcases eventuallyEmptyOrUniv_iff.mp hc with h | h
      · filter_upwards [h, (measurePreserving_mul_left μ b).quasiMeasurePreserving.ae h]
          with t ht hbt using iff_of_true hbt ht
      · filter_upwards [h, (measurePreserving_mul_left μ b).quasiMeasurePreserving.ae h]
          with t ht hbt using iff_of_false hbt ht
    · have hm' : Measurable (fun p : (Fin n → G) × G =>
          i.insertNth (α := fun _ => G) p.2 p.1) := e.symm.measurable.comp measurable_swap
      exact ((hA.preimage (hm b)).mem.iff (hA.preimage hm').mem).setOf
  have hp := (measurePreserving_swap.comp hsplit).quasiMeasurePreserving.ae hpair
  filter_upwards [hp] with y hy
  change i.insertNth (b * y i) (i.removeNth y) ∈ A ↔ i.insertNth (y i) (i.removeNth y) ∈ A at hy
  rw [Fin.insertNth_self_removeNth] at hy
  have heq : Pi.mulSingle i b * y = i.insertNth (b * y i) (i.removeNth y) := by
    apply funext
    refine i.forall_iff_succAbove.2 ⟨by simp, fun j => ?_⟩
    simp [Fin.removeNth]
  change Pi.mulSingle i b * y ∈ A ↔ y ∈ A
  rw [heq]
  exact hy

/-- Almost-sure dense generation by the remaining entries implies the null-or-conull conclusion
for the action on tuples. -/
private theorem measure_zero_or_compl_of_ae_dense
    (hd : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), DenseRange (FreeGroup.lift x))
    (hA : MeasurableSet A)
    (hinv : ∀ φ : MulAut (FreeGroup (Fin (n + 1))), autAction φ ⁻¹' A = A) :
    Measure.pi (fun _ => μ) A = 0 ∨ Measure.pi (fun _ => μ) Aᶜ = 0 := by
  let ν := Measure.pi (fun _ : Fin (n + 1) => μ)
  have hall (g : Fin (n + 1) → G) : g ∈ MulAction.aestabilizer _ ν A := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have h := single_preimage_ae hA hinv hd i (g i)⁻¹
    simpa only [MulAction.mem_aestabilizer, ← smul_eq_mul, Set.preimage_smul,
      ← Pi.mulSingle_inv, inv_inv] using h
  have hc := aeconst_of_forall_preimage_smul_ae_eq (Fin (n + 1) → G) (μ := ν)
    hA.nullMeasurableSet (fun g => by
      simpa only [Set.preimage_smul] using MulAction.mem_aestabilizer.mp (hall g⁻¹))
  change ν A = 0 ∨ ν Aᶜ = 0
  simpa using eventuallyEmptyOrUniv_iff'.mp hc

omit [IsTopologicalGroup G] [T2Space G] [BorelSpace G] [μ.InnerRegular] [μ.IsMulLeftInvariant] in
private lemma ae_dense_succ
    (hd : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), DenseRange (FreeGroup.lift x)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => μ), DenseRange (FreeGroup.lift x) := by
  let i := Fin.last n
  have hp := (Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).quasiMeasurePreserving).ae hd
  filter_upwards [hp] with x hx
  change DenseRange (FreeGroup.lift (fun j => x (i.succAbove j))) at hx
  apply hx.mono
  rintro _ ⟨w, rfl⟩
  refine ⟨FreeGroup.map i.succAbove w, ?_⟩
  exact FreeGroup.lift_unique ((FreeGroup.lift x).comp (FreeGroup.map i.succAbove))
    (by intro j; simp)

/-- For ranks at least three, almost-sure dense generation by a pair suffices. -/
private theorem measure_zero_or_compl_of_ae_dense_pairs
    (hd : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => μ), DenseRange (FreeGroup.lift x))
    {r : ℕ} (hr : 3 ≤ r) {B : Set (Fin r → G)} (hB : MeasurableSet B)
    (hinv : ∀ φ : MulAut (FreeGroup (Fin r)), autAction φ ⁻¹' B = B) :
    Measure.pi (fun _ => μ) B = 0 ∨ Measure.pi (fun _ => μ) Bᶜ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply measure_zero_or_compl_of_ae_dense (n := k + 2) _ hB hinv
  clear hr B hB hinv
  induction k with
  | zero => exact hd
  | succ k ih => exact ae_dense_succ ih

end Product

section Representations

open Set
open scoped Pointwise _root_.Topology

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompactSpace G] [T2Space G] in
private theorem all_of_subgroup_mem_nhds (S : Subgroup G) (hn : (S : Set G) ∈ 𝓝 1) :
    ∀ g, g ∈ S := by
  have ho := S.isOpen_of_mem_nhds hn
  have hu := IsClopen.eq_univ ⟨S.isClosed_of_isOpen ho, ho⟩ ⟨1, S.one_mem⟩
  intro g
  change g ∈ (S : Set G)
  rw [hu]
  exact mem_univ g

omit [T2Space G] in
/-- An orbit in a finite-dimensional representation meets a linear subspace on a set of
positive Haar measure only if the whole orbit lies in the subspace. -/
private theorem orbit_mem_of_pos [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.InnerRegular] (ρ : Representation ℝ G V) (v : V)
    (hc : Continuous fun g => ρ g v) (U : Submodule ℝ V)
    (hu : 0 < μ {g | ρ g v ∈ U}) : ∀ g, ρ g v ∈ U := by
  classical
  let S (W : Submodule ℝ V) := {g | ρ g v ∈ W}
  obtain ⟨W, hWU, hwmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun W : Submodule ℝ V => 0 < μ (S W)) U hu
  -- Small translates overlap in positive measure. Minimality forces them to preserve W.
  have hw := hwmin.1
  have hcW : IsClosed (S W) := W.isClosed_of_finiteDimensional.preimage hc
  have hn : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ W, ρ g⁻¹ x ∈ W := by
    filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt (μ := μ) hcW.isCompact hcW hw.ne']
      with g hg
    have hp : 0 < μ (g • S W ∩ S W) := by
      by_contra! h
      have he := measure_inter_add_sdiff (μ := μ) (g • S W) hcW.measurableSet
      rw [nonpos_iff_eq_zero.mp h, zero_add, measure_smul] at he
      exact hg.ne he
    have hsub : g • S W ∩ S W ⊆ S (W ⊓ W.comap (ρ g⁻¹)) := by
      rintro _ ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨hz, ?_⟩
      change ρ g⁻¹ (ρ (g * y) v) ∈ W
      simpa only [map_mul, mul_apply_eq_comp, ρ.inv_self_apply] using! hy
    have hle := hwmin.2 (hp.trans_le (measure_mono hsub)) (inf_le_left (b := W.comap (ρ g⁻¹)))
    exact fun x hx => (hle hx).2
  let K : Subgroup G :=
    { carrier := {g | ∀ x, ρ g x ∈ W ↔ x ∈ W}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        simpa only [map_mul, mul_apply_eq_comp] using (ha (ρ b x)).trans (hb x)
      inv_mem' := by
        intro a ha x
        simpa only [ρ.self_inv_apply] using (ha (ρ a⁻¹ x)).symm }
  have hi : Tendsto (Inv.inv : G → G) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : G)
  have hall := all_of_subgroup_mem_nhds K (by
    filter_upwards [hn, hi.eventually hn] with g hg hgi
    intro x
    exact ⟨fun hx => by simpa only [ρ.inv_self_apply] using hg (ρ g x) hx,
      fun hx => by simpa only [inv_inv] using hgi x hx⟩)
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hw.ne'
  have hv : v ∈ W := (hall y v).mp hy
  exact fun g => hWU ((hall g v).mpr hv)

/-- At a limit of maximal rank, every limit of vectors in the images belongs to the image. -/
private theorem mem_range_of_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (L : ℕ → V →ₗ[ℝ] F) (D : V →ₗ[ℝ] F)
    (hL : ∀ v, Tendsto (fun n => L n v) atTop (𝓝 (D v)))
    (hd : ∀ n, Module.finrank ℝ (L n).range ≤ Module.finrank ℝ D.range)
    {z : ℕ → F} {u : F} (hz : Tendsto z atTop (𝓝 u)) (hm : ∀ n, z n ∈ (L n).range) :
    u ∈ D.range := by
  classical
  by_contra h
  let b := Module.finBasis ℝ D.range
  choose v hv using fun i => (b i).property
  have hb := b.linearIndependent.map' D.range.subtype D.range.ker_subtype
  have hu : u ∉ Submodule.span ℝ (Set.range fun i => (b i : F)) :=
    fun hu => h ((Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => (b i).property)) hu)
  have ht' : Tendsto (fun n i => L n (v i)) atTop (𝓝 (fun i => (b i : F))) :=
    tendsto_pi_nhds.mpr fun i => hv i ▸ hL (v i)
  have ht := hz.finCons (A := fun _ => F) ht'
  obtain ⟨n, hn⟩ := (ht.eventually ((hb.finCons hu).eventually)).exists
  have hm' : ∀ i, Fin.cons (α := fun _ => F) (z n) (fun i => L n (v i)) i ∈ (L n).range :=
    Fin.forall_fin_succ.mpr ⟨hm n, fun i => ⟨_, rfl⟩⟩
  have hli : LinearIndependent ℝ (fun i => (⟨_, hm' i⟩ : (L n).range)) :=
    LinearIndependent.of_comp (L n).range.subtype hn
  have hdim := hli.fintype_card_le_finrank
  have hh : Module.finrank ℝ D.range + 1 ≤ Module.finrank ℝ (L n).range := by simpa using hdim
  exact (Nat.not_succ_le_self _) (hh.trans (hd n))

/-- Limits of rescaled orbit displacements along sequences tending to the identity. -/
private def orbitDirections (ρ : Representation ℝ G V) (v : V) : Set V :=
  {u | ∃ (k : ℕ → G) (c : ℕ → ℝ), Tendsto k atTop (𝓝 1) ∧
    Tendsto (fun n => c n • (ρ (k n) v - v)) atTop (𝓝 u)}

omit [T2Space G] [CompactSpace G] in
private theorem exists_direction [FirstCountableTopology G] (ρ : Representation ℝ G V) (v : V)
    (hn : ¬ ∀ g, ρ g v = v) : ∃ u ∈ orbitDirections ρ v, u ≠ 0 := by
  classical
  have hf : ∃ᶠ g in 𝓝 (1 : G), ρ g v ≠ v := by
    contrapose! hn
    exact all_of_subgroup_mem_nhds (ρ.stabilizer v) hn
  obtain ⟨k, hk, hne⟩ := exists_seq_forall_of_frequently hf
  let d (n : ℕ) := ρ (k n) v - v
  let s (n : ℕ) := ‖d n‖⁻¹ • d n
  have hs (n) : s n ∈ Metric.sphere 0 1 := by
    have hd : ‖d n‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne n))
    simp [s, norm_smul, hd]
  obtain ⟨u, hu, φ, hm, ht⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hs
  refine ⟨u, ⟨k ∘ φ, fun n => ‖d (φ n)‖⁻¹, hk.comp hm.tendsto_atTop, ht⟩, ?_⟩
  rintro rfl
  simp at hu

private def pairDifference (ρ : Representation ℝ G V) (a b : G) : V →ₗ[ℝ] V × V :=
  (ρ a - 1).prod (ρ b - 1)

omit [CompactSpace G] [T2Space G] [ConnectedSpace G] in
private theorem directions_in_range (ρ : Representation ℝ G V)
    (hc : Continuous fun p : G × V => ρ p.1 p.2) (a b : G)
    (hr : ∀ x y, Module.finrank ℝ (pairDifference ρ x y).range ≤
      Module.finrank ℝ (pairDifference ρ a b).range)
    {v : V} (ha : ρ a v = v) (hb : ρ b v = v) {u : V} (hu : u ∈ orbitDirections ρ v) :
    (u, 0) ∈ (pairDifference ρ a b).range ∧ (0, u) ∈ (pairDifference ρ a b).range := by
  obtain ⟨k, c, hk, ht⟩ := hu
  have hlim (g : G) (x : V) :
      Tendsto (fun n => ρ (k n * g) x - x) atTop (𝓝 (ρ g x - x)) := by
    have hk' : Tendsto (fun n => k n * g) atTop (𝓝 g) := by simpa using hk.mul_const g
    exact ((hc.tendsto (g, x)).comp (hk'.prodMk_nhds tendsto_const_nhds)).sub_const x
  constructor
  · apply mem_range_of_limit (fun n => pairDifference ρ (k n * a) b) _
      (fun x => (hlim a x).prodMk_nhds tendsto_const_nhds) (fun n => hr _ _) <|
      ht.prodMk_nhds (tendsto_const_nhds (x := (0 : V)))
    exact fun n => ⟨c n • v, by simp [pairDifference, map_mul, ha, hb, smul_sub]⟩
  · apply mem_range_of_limit (fun n => pairDifference ρ a (k n * b)) _
      (fun x => tendsto_const_nhds.prodMk_nhds (hlim b x)) (fun n => hr _ _) <|
      (tendsto_const_nhds (x := (0 : V))).prodMk_nhds ht
    exact fun n => ⟨c n • v, by simp [pairDifference, map_mul, ha, hb, smul_sub]⟩

omit [CompactSpace G] [T2Space G] [ConnectedSpace G] in
private theorem map_direction (ρ : Representation ℝ G V) {v u : V} {g : G}
    (hg : ρ g v = v) (hu : u ∈ orbitDirections ρ v) : ρ g u ∈ orbitDirections ρ v := by
  obtain ⟨k, c, hk, ht⟩ := hu
  refine ⟨fun n => g * k n * g⁻¹, c, by simpa using (hk.const_mul g).mul_const g⁻¹, ?_⟩
  have hi : ρ g⁻¹ v = v := (congrArg (ρ g⁻¹) hg).symm.trans (ρ.inv_self_apply g v)
  convert ((ρ g).continuous_of_finiteDimensional.tendsto u).comp ht using 1
  ext n
  simp [map_mul, hi, hg]

omit [T2Space G] in
open _root_.MathlibExt.GroupTheory.CompactGroupSemisimpleWanted.RepresentationTheory in
private theorem fixed_of_max_rank [FirstCountableTopology G] (ρ : Representation ℝ G V)
    (hc : Continuous fun p : G × V => ρ p.1 p.2) (a b : G)
    (hr : ∀ x y, Module.finrank ℝ (pairDifference ρ x y).range ≤
      Module.finrank ℝ (pairDifference ρ a b).range)
    {v : V} (ha : ρ a v = v) (hb : ρ b v = v) : ∀ g, ρ g v = v := by
  classical
  by_contra hn
  obtain ⟨u, hu, hne⟩ := exists_direction ρ v hn
  let H := ρ.stabilizer v
  have hclosed : IsClosed (H : Set G) :=
    isClosed_eq (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
  have instCompact : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  let σ := ρ.comp H.subtype
  let T := Submodule.span ℝ (orbitDirections ρ v)
  let W : Subrepresentation σ :=
    { toSubmodule := T
      apply_mem_toSubmodule := by
        intro g
        change T ≤ T.comap (ρ g.val)
        exact Submodule.span_le.mpr fun _ h =>
          Submodule.subset_span (map_direction ρ g.property h) }
  have hσ : Continuous fun p : H × V => σ p.1 p.2 :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have instCompl := CompactGroupSemisimple.compact_group_semisimple σ hσ
  obtain ⟨K, hK⟩ := exists_isCompl W
  have hd : Disjoint T K.toSubmodule := disjoint_iff_inf_le.mpr hK.disjoint.le_bot
  have hs : T ⊔ K.toSubmodule = ⊤ := top_unique hK.codisjoint.top_le
  -- Perturbing the two entries separately puts both coordinate copies of T in the image.
  let D := pairDifference ρ a b
  have h₁ : T ≤ D.range.comap (LinearMap.inl ℝ V V) :=
    Submodule.span_le.mpr fun _ h => (directions_in_range ρ hc a b hr ha hb h).1
  have h₂ : T ≤ D.range.comap (LinearMap.inr ℝ V V) :=
    Submodule.span_le.mpr fun _ h => (directions_in_range ρ hc a b hr ha hb h).2
  let L (S : Subrepresentation σ) : S.toSubmodule →ₗ[ℝ] S.toSubmodule × S.toSubmodule :=
    pairDifference S.toRepresentation (⟨a, ha⟩ : H) ⟨b, hb⟩
  have he {S : Subrepresentation σ} (x : S.toSubmodule) :
      (((L S x).1 : V), ((L S x).2 : V)) = D x := rfl
  -- The invariant complement lets us realize every element of T × T with input in T.
  have hsurj : Function.Surjective (L W) := by
    rintro ⟨x, y⟩
    have hp : (x.val, y.val) ∈ D.range := by
      simpa using D.range.add_mem (h₁ x.property) (h₂ y.property)
    obtain ⟨z, hz⟩ := hp
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (hs.ge (Submodule.mem_top (x := z)))
    let t := L W ⟨p, hp⟩
    let s := L K ⟨q, hq⟩
    have hadd : (t.1.val, t.2.val) + (s.1.val, s.2.val) = (x.val, y.val) := by
      rw [he, he, ← map_add]
      exact hz
    have sep (x p : W.toSubmodule) (q : K.toSubmodule) (e : p.val + q.val = x.val) : p = x := by
      have hzero : q.val = 0 := Submodule.disjoint_def.mp hd _ (by
        rw [show q.val = x.val - p.val by rw [← e, add_sub_cancel_left]]
        exact T.sub_mem x.property p.property) q.property
      exact Subtype.ext (by simpa only [hzero, add_zero] using e)
    exact ⟨⟨p, hp⟩, Prod.ext (sep x t.1 s.1 (congrArg Prod.fst hadd))
      (sep y t.2 s.2 (congrArg Prod.snd hadd))⟩
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod] at hdim
  have hpos : 0 < Module.finrank ℝ W.toSubmodule := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨u, Submodule.subset_span hu⟩, fun h => hne (congrArg Subtype.val h)⟩
  omega

end Representations

section Coefficients

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def rightShift (g : G) : C(G, ℝ) →ₐ[ℝ] C(G, ℝ) :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨(· * g), continuous_mul_const g⟩

private def rightTranslation : Representation ℝ G C(G, ℝ) where
  toFun g := (rightShift g).toLinearMap
  map_one' := by ext f x; change f (x * 1) = f x; rw [mul_one]
  map_mul' g h := by ext f x; change f (x * (g * h)) = f ((x * g) * h); rw [mul_assoc]

private def representativeAlgebra (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Subalgebra ℝ C(G, ℝ) where
  carrier := {f | ∃ W : Submodule ℝ C(G, ℝ), W.FG ∧ ∀ g, rightShift g f ∈ W}
  add_mem' := by
    rintro f h ⟨P, hp, hf⟩ ⟨Q, hq, hh⟩
    exact ⟨P ⊔ Q, hp.sup hq, fun g => (map_add (rightShift g) f h).symm ▸
      Submodule.add_mem_sup (hf g) (hh g)⟩
  mul_mem' := by
    rintro f h ⟨P, hp, hf⟩ ⟨Q, hq, hh⟩
    exact ⟨P * Q, hp.mul hq, fun g => (map_mul (rightShift g) f h).symm ▸
      Submodule.mul_mem_mul (hf g) (hh g)⟩
  algebraMap_mem' r := by
    refine ⟨Submodule.span ℝ {(algebraMap ℝ C(G, ℝ)) r}, Submodule.fg_span_singleton _, fun g => ?_⟩
    rw [AlgHom.commutes]
    exact Submodule.subset_span (mem_singleton _)

private def translateSpan (f : C(G, ℝ)) : Subrepresentation (rightTranslation (G := G)) where
  toSubmodule := Submodule.span ℝ (range fun g => rightShift g f)
  apply_mem_toSubmodule g := by
    let P := Submodule.span ℝ (range fun h => rightShift h f)
    change P ≤ P.comap (rightTranslation g)
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, DFunLike.congr_fun (rightTranslation.map_mul g h) f⟩

private theorem finite_translateSpan {f : C(G, ℝ)} (hf : f ∈ representativeAlgebra G) :
    FiniteDimensional ℝ (translateSpan f).toSubmodule := by
  obtain ⟨W, hw, h⟩ := hf
  have instW := W.fg_iff_finiteDimensional.mp hw
  exact Submodule.finiteDimensional_of_le (Submodule.span_le.mpr (range_subset_iff.mpr h))

private def vectorOfFunction (f : C(G, ℝ)) : (translateSpan f).toSubmodule :=
  ⟨f, by
    apply Submodule.subset_span
    exact ⟨1, DFunLike.congr_fun rightTranslation.map_one f⟩⟩

variable [CompactSpace G]

private theorem continuous_translation (f : C(G, ℝ)) :
    Continuous fun p : G × (translateSpan f).toSubmodule =>
      (translateSpan f).toRepresentation p.1 p.2 := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (G × (translateSpan f).toSubmodule) × G =>
    p.1.2.val (p.2 * p.1.1))
  exact continuous_eval.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))

private theorem coefficient_ae_ne_zero [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] (f : C(G, ℝ))
    (hf : f ∈ representativeAlgebra G) {g : G} (hg : f g ≠ 0) : ∀ᵐ a ∂μ, f a ≠ 0 := by
  have instFin := finite_translateSpan hf
  let W := translateSpan f
  let v := vectorOfFunction f
  let e : W.toSubmodule →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM (M := ℝ) ℝ (1 : G)).toLinearMap.comp
    W.toSubmodule.subtype
  have he (x : G) : e (W.toRepresentation x v) = f x := by
    change f (1 * x) = f x
    rw [one_mul]
  rw [ae_iff]
  by_contra hn
  have hp : 0 < μ {x | W.toRepresentation x v ∈ e.ker} := by
    simpa only [LinearMap.mem_ker, he, not_not, pos_iff_ne_zero] using hn
  have hall := orbit_mem_of_pos μ W.toRepresentation v
    ((continuous_translation f).comp (continuous_id.prodMk continuous_const)) e.ker hp
  exact hg ((he g).symm.trans (hall g))

end Coefficients

section GenericPairs

open Set
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def matrixCoefficient (ρ : Representation ℝ G V)
    (hc : ∀ v, Continuous fun g => ρ g v) (ℓ : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] C(G, ℝ) where
  toFun v := ⟨fun g => ℓ (ρ g v), ℓ.continuous_of_finiteDimensional.comp (hc v)⟩
  map_add' _ _ := ContinuousMap.ext fun _ => by simp
  map_smul' _ _ := ContinuousMap.ext fun _ => by simp

private theorem matrixCoefficient_mem (ρ : Representation ℝ G V)
    (hc : ∀ v, Continuous fun g => ρ g v) (ℓ : V →ₗ[ℝ] ℝ) (v : V) :
    matrixCoefficient ρ hc ℓ v ∈ representativeAlgebra G := by
  let F := matrixCoefficient ρ hc ℓ
  refine ⟨F.range, F.range.fg_iff_finiteDimensional.mpr inferInstance, fun g => ⟨ρ g v, ?_⟩⟩
  ext x
  change ℓ (ρ x (ρ g v)) = ℓ (ρ (x * g) v)
  rw [map_mul, mul_apply_eq_comp]

private def pairRepresentation (ρ : Representation ℝ G V) : Representation ℝ (G × G) (V × V) where
  toFun p := (ρ p.1).prodMap (ρ p.2)
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp [mul_apply_eq_comp]

private theorem pair_rank_ae_ge [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℝ G V) (hc : Continuous fun p : G × V => ρ p.1 p.2) (a b : G) :
    ∀ᵐ p ∂μ.prod μ, Module.finrank ℝ (pairDifference ρ a b).range ≤
      Module.finrank ℝ (pairDifference ρ p.1 p.2).range := by
  classical
  let D := pairDifference ρ a b
  let B := Module.finBasis ℝ D.range
  choose v hv using fun j => (B j).property
  obtain ⟨Q, hQ⟩ := exists_isCompl D.range
  let P := D.range.projectionOnto Q hQ
  let ℓ := fun i => (B.coord i).comp P
  let σ := pairRepresentation ρ
  have hσ (w : V × V) : Continuous fun p => σ p w :=
    (hc.comp (continuous_fst.prodMk continuous_const)).prodMk
      (hc.comp (continuous_snd.prodMk continuous_const))
  -- This minor is the identity at (a, b). Its determinant is a representative function.
  let A := representativeAlgebra (G × G)
  let M : Matrix (Fin (Module.finrank ℝ D.range)) (Fin (Module.finrank ℝ D.range)) A :=
    fun i j => ⟨matrixCoefficient σ hσ (ℓ i) (v j, v j) -
      algebraMap ℝ C(G × G, ℝ) (ℓ i (v j, v j)), A.sub_mem (matrixCoefficient_mem ..)
        (A.algebraMap_mem _)⟩
  let ev (p : G × G) : A →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ p).toRingHom.comp A.val.toRingHom
  have he (p : G × G) (i j) : ev p (M i j) = ℓ i (pairDifference ρ p.1 p.2 (v j)) :=
    (map_sub (ℓ i) _ _).symm
  have hm : M.map (ev (a, b)) = 1 := by
    ext i j
    change ev (a, b) (M i j) = _
    rw [he]
    change B.coord i (P (D (v j))) = _
    rw [hv j, Submodule.projectionOnto_apply_left]
    simp [Module.Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hne : ev (a, b) M.det ≠ 0 := by
    rw [RingHom.map_det]
    change (M.map (ev (a, b))).det ≠ 0
    simp [hm]
  filter_upwards [coefficient_ae_ne_zero (μ.prod μ) M.det.val M.det.property hne] with p hp
  change ev p M.det ≠ 0 at hp
  rw [RingHom.map_det] at hp
  let L := pairDifference ρ p.1 p.2
  have hi : LinearIndependent ℝ (fun j => L (v j)) := by
    apply LinearIndependent.of_comp (LinearMap.pi ℓ)
    convert Matrix.linearIndependent_cols_of_det_ne_zero hp using 1
    ext j i
    exact (he p i j).symm
  have hi' : LinearIndependent ℝ (fun j => L.rangeRestrict (v j)) :=
    LinearIndependent.of_comp L.range.subtype hi
  simpa using hi'.fintype_card_le_finrank

private theorem fixed_ae_pairs [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℝ G V) (hc : Continuous fun p : G × V => ρ p.1 p.2) :
    ∀ᵐ p ∂μ.prod μ, ∀ v, ρ p.1 v = v → ρ p.2 v = v → ∀ g, ρ g v = v := by
  classical
  let r (p : G × G) := Module.finrank ℝ (pairDifference ρ p.1 p.2).range
  have hb : BddAbove (range r) :=
    ⟨Module.finrank ℝ V, by rintro _ ⟨p, rfl⟩; exact LinearMap.finrank_range_le _⟩
  obtain ⟨⟨a, b⟩, hab⟩ := Nat.sSup_mem (range_nonempty r) hb
  filter_upwards [pair_rank_ae_ge μ ρ hc a b] with p hp
  apply fixed_of_max_rank ρ hc p.1 p.2
  intro x y
  exact (le_csSup hb (mem_range_self (x, y))).trans (hab ▸ hp : sSup (range r) ≤ r p)

end GenericPairs

section DenseGeneration

open Set
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

open scoped Matrix.Norms.Elementwise in
private theorem dense_representativeAlgebra : Dense (representativeAlgebra G : Set C(G, ℝ)) := by
  apply dense_iff_closure_eq.mpr
  change ((representativeAlgebra G).topologicalClosure : Set C(G, ℝ)) = univ
  apply congrArg SetLike.coe
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_)
  intro x y hxy
  obtain ⟨n, _, R, hcont, hone, hmul, _, hne⟩ :=
    MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation hxy
  let M := Matrix (Fin n) (Fin n) ℂ
  let r : G →* M := { toFun := R, map_one' := hone, map_mul' := hmul }
  let σ : Representation ℝ G M := (Algebra.lmul ℝ M).toMonoidHom.comp r
  have hc (w : M) : Continuous fun g => σ g w := by
    change Continuous fun g => R g * w
    exact hcont.mul continuous_const
  obtain ⟨e, he⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hne)
  let f := matrixCoefficient σ hc e (1 : M)
  refine ⟨f, ⟨f, matrixCoefficient_mem .., rfl⟩, ?_⟩
  change e (R x * 1) ≠ e (R y * 1)
  simpa only [map_sub, sub_ne_zero, mul_one] using he

omit [T2Space G] in
set_option backward.isDefEq.respectTransparency false in
private theorem mean_eq_on_cosets (H : Subgroup G) [CompactSpace H]
    {f : C(G, ℝ)} (hf : f ∈ representativeAlgebra G) (a b : H)
    (hinv : ∀ w, (translateSpan f).toRepresentation a.val w = w →
      (translateSpan f).toRepresentation b.val w = w →
      ∀ g, (translateSpan f).toRepresentation g w = w)
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] (z : G) :
    (∫ h : H, f (z * h) ∂ν) = ∫ h : H, f h ∂ν := by
  let W := (translateSpan f).toSubmodule
  have instFin : FiniteDimensional ℝ W := finite_translateSpan hf
  have instComplete : CompleteSpace W := FiniteDimensional.completeSpace ℝ _
  let σ := (translateSpan f).toRepresentation
  let F (h : H) : W := σ h.val (vectorOfFunction f)
  have hF : Continuous F := (continuous_translation f).comp
    (continuous_subtype_val.prodMk continuous_const)
  have hi : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let w := ∫ h : H, F h ∂ν
  have hw (g : H) : σ g.val w = w := by
    calc
      σ g.val w = ∫ h : H, σ g.val (F h) ∂ν :=
        (by
          let L : W →L[ℝ] W := (σ g.val).toContinuousLinearMap
          have hh := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := W) L hi
          exact hh.symm)
      _ = ∫ h : H, F (g * h) ∂ν := by
        congr 1
        funext h
        exact (DFunLike.congr_fun (σ.map_mul g.val h.val) (vectorOfFunction f)).symm
      _ = w := integral_mul_left_eq_self F g
  let e (y : G) : W →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ y).comp W.subtypeL
  have he (y : G) : (∫ h : H, f (y * h) ∂ν) = w.val y := by
    have hh := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) (e y) hi
    exact hh
  have hz := congrArg (e 1) (hinv w (hw a) (hw b) z)
  change w.val (1 * z) = w.val 1 at hz
  rw [one_mul] at hz
  simpa only [one_mul] using (he z).trans (hz.trans (he 1).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem dense_pairs [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => μ), DenseRange (FreeGroup.lift x) := by
  classical
  obtain ⟨S, hS, hcount, hd⟩ := (dense_representativeAlgebra (G := G)).exists_countable_dense_subset
  have hall (f : S) :
      ∀ᵐ p ∂μ.prod μ, ∀ w, (translateSpan f.val).toRepresentation p.1 w = w →
        (translateSpan f.val).toRepresentation p.2 w = w →
        ∀ g, (translateSpan f.val).toRepresentation g w = w := by
    have instFin := finite_translateSpan (hS f.property)
    exact fixed_ae_pairs (V := (translateSpan f.val).toSubmodule) μ
      (translateSpan f.val).toRepresentation (continuous_translation f.val)
  have instCount := hcount.to_subtype
  have hp := (measurePreserving_finTwoArrow μ).quasiMeasurePreserving.ae (ae_all_iff.mpr hall)
  filter_upwards [hp] with x hx
  intro z
  let H := (FreeGroup.lift x).range.topologicalClosure
  change z ∈ H
  by_contra hnot
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have instCompact : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hmem (i : Fin 2) : x i ∈ H := (FreeGroup.lift x).range.le_topologicalClosure
    ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  have hdisj : Disjoint (H : Set G) (z • (H : Set G)) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨y, hy, rfl⟩
    exact hnot (by simpa using H.mul_mem h (H.inv_mem hy))
  obtain ⟨t, ht₀, ht₁, _⟩ := exists_continuous_zero_one_of_isClosed hH (hH.smul z) hdisj
  obtain ⟨f, hf, hfclose⟩ := Metric.mem_closure_iff.mp (hd t) (1 / 4) (by norm_num)
  have close (g : G) := (ContinuousMap.dist_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp hfclose g
  -- The subgroup average of f is constant, yet uniform approximation separates the cosets.
  let K : TopologicalSpace.PositiveCompacts H := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν : Measure H := Measure.haarMeasure K
  have instProb : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have eqm := mean_eq_on_cosets H (hS hf) ⟨x 0, hmem 0⟩ ⟨x 1, hmem 1⟩ (hx ⟨f, hf⟩) ν z
  have hlow (h : H) : f h ≤ 1 / 4 := by
    have hh := close h
    rw [ht₀ h.property, Pi.zero_apply, Real.dist_eq] at hh
    grind [abs_lt]
  have hhigh (h : H) : 3 / 4 ≤ f (z * h) := by
    have hh := close (z * h)
    have ht : t (z * h.val) = 1 := ht₁ ⟨h.val, h.property, rfl⟩
    rw [ht, Real.dist_eq] at hh
    grind [abs_lt]
  have hi₀ : Integrable (fun h : H => f h) ν :=
    (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc₁ : Continuous (fun h : H => f (z * h)) :=
    f.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hi₁ : Integrable (fun h : H => f (z * h)) ν :=
    hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono hi₀ (integrable_const _) hlow
  have hi := integral_mono (integrable_const _) hi₁ hhigh
  simp only [integral_const, probReal_univ, one_smul] at lo hi
  linarith

end DenseGeneration

/--
Resolved true: Gelander proved Goldman's conjecture: for `n ≥ 3` and every compact connected Lie
group `G`, `Aut(F_n)` acts ergodically on `Hom(F_n, G) = Gⁿ` with Haar measure (Theorems 1.6–1.7 for
semisimple `G`, and the general case by Goldman's reduction, as Gelander states). Source: B. Farb
(ed.), Problems on Mapping Class Groups and Related Topics (2006), Ch. 13 (W. Goldman), Conjecture
2.3; resolution: T. Gelander, On deformations of F_n in compact Lie groups, Israel J. Math. 167
(2008), arXiv:math/0611830, Theorems 1.6 and 1.7 (and the remark following Theorem 1.7, p. 5),
establishing ergodicity of Aut(F_n) on Gⁿ and Out(F_n) on Hom(F_n, G)/G for n ≥ 3 and every
compact connected semisimple Lie group G, and noting that the semisimplicity hypothesis can be
dropped to obtain the result for all compact connected Lie groups.
-/
public theorem goldmanErgodicity_holds : goldmanErgodicity
    := by
  intro n hn E _ _ _ G _ _ _ _ _ _ _ _ μ _ A hA hinv
  have instGroupTopology : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have instT1 : T1Space G := ChartedSpace.t1Space E G
  have instCountable : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  exact measure_zero_or_compl_of_ae_dense_pairs (dense_pairs μ) hn hA hinv

end MathlibExt.GroupTheory.GoldmanAutFreeGroupErgodicAMR109Problem0190Wanted
