/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.Analysis.InnerProductSpace.LpShiftOperator
import Mathlib.Tactic

/-!
# Contractible covers of infinite projective and lens spaces

Real and complex finite-support unit vectors form the weak union of the finite coordinate
spheres. The contraction uses the unilateral shift. Continuity of the two homotopies is
checked on products of the interval with each stage, using the compact-open exponential law.
The finite scalar actions give universal covers without assuming that this weak union is
locally compact.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  pp. 5–7, §1.3, Proposition 1.40, p. 72, §1.B, pp. 87–88, Examples 1B.3–1B.4.
  Page numbers here are those of that edition.
-/

open Set Topology Function unitInterval NormedSpace
open MathlibExt.Analysis.InnerProductSpace.LpShiftOperator

noncomputable section

/-- **The infinite coordinate sphere.**
A point of $S^\infty$ is a unit vector with finitely many nonzero real or complex coordinates.
The topology is the weak topology of the finite-dimensional spheres, not the topology induced
from the Hilbert space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, pp. 5, 7, for the weak topology and the union of real spheres;
§1.B, Examples 1B.3–1B.4, p. 88, for the real and complex coordinate models. -/
@[ext] public structure InfiniteCoordinateSphere (K : Type) [RCLike K] where
  /-- The sequence of coordinates. -/
  val : lp (fun _ : ℕ ↦ K) 2
  /-- The sequence has Euclidean norm one. -/
  unit_norm : ‖val‖ = 1
  /-- All coordinates after some finite stage vanish. -/
  finite_support : ∃ n : ℕ, ∀ j, n ≤ j → val j = 0

namespace InfiniteCoordinateSphere

variable {K : Type} [RCLike K]

private abbrev V (K : Type) [RCLike K] := lp (fun _ : ℕ ↦ K) 2

private abbrev Cut (a : V K) (n : ℕ) := ∀ i, n ≤ i → a i = 0

private abbrev Stage (K : Type) [RCLike K] (n : ℕ) := {a : V K // ‖a‖ = 1 ∧ Cut a n}

private def inc (n : ℕ) (a : Stage K n) : InfiniteCoordinateSphere K := ⟨a.val, a.2.1, ⟨n, a.2.2⟩⟩

/-- **Weak topology on the infinite coordinate sphere.**
The topology is final for the inclusions of the finite unit spheres, each with its usual
Euclidean topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=14),
online edition, Chapter 0, pp. 5, 7, for the weak topology and the real sphere filtration;
§1.B, Example 1B.4, p. 88, for the complex coordinate model. -/
@[no_expose] public instance instTopologicalSpace : TopologicalSpace (InfiniteCoordinateSphere K) :=
  ⨆ n, TopologicalSpace.coinduced (inc (K := K) n) inferInstance

private lemma continuous_inc (n : ℕ) : Continuous (inc (K := K) n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

private lemma cont_iff {Y : Type*} [TopologicalSpace Y] (f : InfiniteCoordinateSphere K → Y) :
    Continuous f ↔ ∀ n, Continuous (f ∘ inc n) := by
  change Continuous[⨆ n, TopologicalSpace.coinduced (inc (K := K) n) _, _] f ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

private lemma cont_val : Continuous (InfiniteCoordinateSphere.val (K := K)) :=
  (cont_iff _).2 fun _ ↦ continuous_subtype_val

/-- **The weak infinite sphere is Hausdorff.**
Distinct unit vectors have disjoint neighbourhoods in the weak union of the finite spheres.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, p. 7, for the cell structure of the real sphere model; Appendix,
Proposition A.3, p. 522 (not read; unverified), for the Hausdorff property of cell complexes;
§1.B, Example 1B.4, p. 88, for the complex coordinate model. -/
public instance instT2Space : T2Space (InfiniteCoordinateSphere K) :=
  T2Space.of_injective_continuous (fun _ _ ↦ InfiniteCoordinateSphere.ext) cont_val

private lemma cont_time {Y : Type*} [TopologicalSpace Y] (f : I → InfiniteCoordinateSphere K → Y)
    (h : ∀ n, Continuous (fun v : I × Stage K n ↦ f v.1 (inc n v.2))) :
    Continuous (fun v : I × InfiniteCoordinateSphere K ↦ f v.1 v.2) := by
  have hx (x : InfiniteCoordinateSphere K) : Continuous (fun t ↦ f t x) := by
    obtain ⟨n, hn⟩ := x.finite_support
    let a : Stage K n := ⟨x.val, x.unit_norm, hn⟩
    exact (h n).comp (continuous_id.prodMk (continuous_const (y := a)))
  let F (x : InfiniteCoordinateSphere K) : C(I, Y) := ⟨_, hx x⟩
  have hF : Continuous F := (cont_iff _).2 fun n ↦
    ContinuousMap.continuous_of_continuous_uncurry _ ((h n).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap

private def pole : V K := lp.single 2 0 1

private lemma pole_norm : ‖(pole : V K)‖ = 1 := by rw [pole, lp.norm_single (by norm_num), norm_one]

private def v₁ (t : I) (x : V K) := (1 - (t : ℝ)) • x + (t : ℝ) • shiftCLM x

private def v₂ (t : I) (x : V K) := (1 - (t : ℝ)) • shiftCLM x + (t : ℝ) • pole (K := K)

private lemma v₁_ne (t : I) (x : V K) (hx : ‖x‖ = 1) : v₁ t x ≠ 0 := by
  intro h
  have hc (j : ℕ) := congrArg (fun v : V K ↦ v j) h
  have hz : x = 0 := by
    by_cases ht : (t : ℝ) = 1
    · ext j
      change x j = 0
      have hj := hc (j + 1)
      change (1 - (t : ℝ)) • x (j + 1) + (t : ℝ) • x j = 0 at hj
      simpa only [ht, sub_self, zero_smul, one_smul, zero_add] using hj
    · have hu : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      ext j
      induction j with
      | zero =>
        have hj := hc 0
        change (1 - (t : ℝ)) • x 0 + (t : ℝ) • (0 : K) = 0 at hj
        simpa [hu] using hj
      | succ j ih =>
        have hj := hc (j + 1)
        change (1 - (t : ℝ)) • x (j + 1) + (t : ℝ) • x j = 0 at hj
        change x j = 0 at ih
        simpa [ih, hu] using hj
  simp [hz] at hx

private lemma v₂_ne (t : I) (x : V K) (hx : ‖x‖ = 1) : v₂ t x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : V K ↦ v 0) h
  change (1 - (t : ℝ)) • (0 : K) + (t : ℝ) • (1 : K) = 0 at h0
  have ht : (t : ℝ) = 0 := by simpa using h0
  have hz : shiftCLM x = 0 := by simpa [v₂, ht] using h
  have hn := norm_shiftCLM_apply x
  simp [hz, hx] at hn

private def move (v : I → V K → V K) (hn : ∀ t a, ‖a‖ = 1 → v t a ≠ 0)
    (hs : ∀ t a n, Cut a n → Cut (v t a) (n + 1)) (t : I) (x : InfiniteCoordinateSphere K) :
    InfiniteCoordinateSphere K where
  val := normalize (v t x.val)
  unit_norm := norm_normalize_eq_one_iff.mpr (hn _ _ x.unit_norm)
  finite_support := by
    obtain ⟨n, h⟩ := x.finite_support
    refine ⟨n + 1, fun i hi ↦ ?_⟩
    change ‖v t x.val‖⁻¹ • v t x.val i = 0
    rw [hs t _ _ h i hi, smul_zero]

private lemma move_cont (v : I → V K → V K) (hn : ∀ t a, ‖a‖ = 1 → v t a ≠ 0)
    (hs : ∀ t a n, Cut a n → Cut (v t a) (n + 1)) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun z : I × InfiniteCoordinateSphere K ↦ move v hn hs z.1 z.2) := by
  apply cont_time
  intro n
  let F (z : I × Stage K n) := v z.1 z.2.val
  have hc : Continuous F :=
    hv.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let G (z : I × Stage K n) : Stage K (n + 1) := ⟨normalize (F z),
    norm_normalize_eq_one_iff.mpr (hn _ _ z.2.2.1), by
    intro i hi
    change ‖F z‖⁻¹ • v z.1 z.2.val i = 0
    rw [hs z.1 _ n z.2.2.2 i hi, smul_zero]⟩
  exact (continuous_inc (n + 1)).comp (show Continuous G from Continuous.subtype_mk
    ((hc.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (hn _ _ z.2.2.1))).smul hc) _)

private lemma cut₁ (t : I) (a : V K) (n : ℕ) (h : Cut a n) : Cut (v₁ t a) (n + 1) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    change (1 - (t : ℝ)) • a (j + 1) + (t : ℝ) • a j = 0
    rw [h _ (by omega), h _ (by omega), smul_zero, smul_zero, zero_add]

private lemma cut₂ (t : I) (a : V K) (n : ℕ) (h : Cut a n) : Cut (v₂ t a) (n + 1) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    change (1 - (t : ℝ)) • a j + (t : ℝ) • (lp.single 2 0 (1 : K) : V K) (j + 1) = 0
    rw [h _ (by omega), lp.single_apply_ne _ _ _ (by omega), smul_zero, smul_zero, zero_add]

private lemma cont₁ : Continuous (uncurry (v₁ (K := K))) := by
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul (shiftCLM.continuous.comp continuous_snd))

private lemma cont₂ : Continuous (uncurry (v₂ (K := K))) := by
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (shiftCLM.continuous.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)

private def north : InfiniteCoordinateSphere K :=
  ⟨pole, pole_norm, 1, fun j hj ↦ lp.single_apply_ne 2 0 1 (by omega)⟩

private def shifted (x : InfiniteCoordinateSphere K) : InfiniteCoordinateSphere K :=
  ⟨shiftCLM x.val, (norm_shiftCLM_apply _).trans x.unit_norm, by
    obtain ⟨n, h⟩ := x.finite_support
    refine ⟨n + 1, fun j hj ↦ ?_⟩
    cases j with
    | zero => omega
    | succ j => exact h j (by omega)⟩

private lemma first_end (x : InfiniteCoordinateSphere K) : move v₁ v₁_ne cut₁ 1 x = shifted x := by
  apply InfiniteCoordinateSphere.ext
  change normalize (v₁ 1 x.val) = shiftCLM x.val
  simp [v₁, normalize_eq_self_of_norm_eq_one ((norm_shiftCLM_apply _).trans x.unit_norm)]

private def shiftMap : C(InfiniteCoordinateSphere K, InfiniteCoordinateSphere K) := ⟨shifted, by
  have h := (move_cont v₁ v₁_ne cut₁ (cont₁ (K := K))).comp
    ((continuous_const (y := (1 : I))).prodMk continuous_id)
  exact h.congr (fun x ↦ first_end x)⟩

/-- **Contractibility of the infinite sphere.**
The identity map of the weak union of the finite-dimensional unit spheres is homotopic
to a constant map. This holds for both real and complex coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.3, p. 88, for the real sphere contraction, and Example 1B.4,
on the same page, for the complex coordinate sphere as a contractible covering space. -/
@[instance] public theorem contractibleSpace : ContractibleSpace (InfiniteCoordinateSphere K) := by
  -- The two radial deformations meet at the unilateral shift.
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨north, ContinuousMap.Homotopic.trans (g := shiftMap) ?_ ?_⟩
  · refine ⟨⟨⟨_, move_cont v₁ v₁_ne cut₁ cont₁⟩, ?_, fun x ↦ first_end x⟩⟩
    intro x
    apply InfiniteCoordinateSphere.ext
    change normalize (v₁ 0 x.val) = x.val
    simp [v₁, normalize_eq_self_of_norm_eq_one x.unit_norm]
  · refine ⟨⟨⟨_, move_cont v₂ v₂_ne cut₂ cont₂⟩, ?_, ?_⟩⟩ <;>
      intro x <;> apply InfiniteCoordinateSphere.ext
    · change normalize (v₂ 0 x.val) = shiftCLM x.val
      simp [v₂, normalize_eq_self_of_norm_eq_one ((norm_shiftCLM_apply _).trans x.unit_norm)]
    · change normalize (v₂ 1 x.val) = pole
      simp [v₂, normalize_eq_self_of_norm_eq_one (pole_norm (K := K))]

private def trunc (n : ℕ) (a : V K) : EuclideanSpace K (Fin n) := WithLp.toLp 2 fun i ↦ a i

private def pack (n : ℕ) (v : EuclideanSpace K (Fin n)) : V K :=
  ∑ i : Fin n, lp.single 2 (i : ℕ) (v i)

private lemma pack_inside (n : ℕ) (v : EuclideanSpace K (Fin n)) (i : Fin n) :
    pack n v i = v i := by
  classical
  simp only [pack, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact lp.single_apply_self ..
  · intro j _ hji
    exact lp.single_apply_ne _ _ _ (fun h ↦ hji (Fin.ext h.symm))
  · simp

private lemma pack_outside (n : ℕ) (v : EuclideanSpace K (Fin n)) : Cut (pack n v) n := by
  intro i hi
  simp only [pack, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ lp.single_apply_ne _ _ _ (by omega)

private lemma trunc_norm (n : ℕ) (v : V K) (h : Cut v n) : ‖trunc n v‖ = ‖v‖ := by
  have hl := lp.norm_rpow_eq_tsum (show 0 < (2 : ENNReal).toReal by norm_num) v
  norm_num at hl
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi ↦ by rw [h i (by simpa using hi)]; simp),
    ← Fin.sum_univ_eq_sum_range] at hl
  have hr := EuclideanSpace.norm_sq_eq (trunc n v)
  change ‖trunc n v‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 at hr
  nlinarith [norm_nonneg (trunc n v), norm_nonneg v]

private def stageHomeo (n : ℕ) : Metric.sphere (0 : EuclideanSpace K (Fin n)) 1 ≃ₜ Stage K n := by
  have ht (x : EuclideanSpace K (Fin n)) : trunc n (pack n x) = x := PiLp.ext (pack_inside n x)
  refine { toFun := fun x ↦ ⟨pack n x.val, ?_, pack_outside n x.val⟩
           invFun := fun y ↦ ⟨trunc n y.val, ?_⟩
           left_inv := fun x ↦ Subtype.ext (ht x.val)
           right_inv := fun y ↦ ?_
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · rw [← trunc_norm n _ (pack_outside n x.val), ht]
    exact mem_sphere_zero_iff_norm.mp x.2
  · exact mem_sphere_zero_iff_norm.mpr ((trunc_norm n _ y.2.2).trans y.2.1)
  · apply Subtype.ext
    ext i
    by_cases hi : i < n
    · exact pack_inside n _ ⟨i, hi⟩
    · exact (pack_outside n _ i (by omega)).trans (y.2.2 i (by omega)).symm
  · apply Continuous.subtype_mk
    apply continuous_finsetSum
    intro i _
    exact (lp.singleContinuousLinearMap K (fun _ : ℕ ↦ K) 2 (i : ℕ)).continuous.comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (lp.evalCLM K (fun _ : ℕ ↦ K) 2 (i : ℕ)).continuous.comp continuous_subtype_val)

/-- **Finite sphere inclusions into the infinite sphere.**
The unit sphere in the first $n$ coordinates maps continuously to the infinite sphere by
extending each vector by zeros.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, p. 7, for the nested real spheres; §1.B, Examples 1B.3–1B.4,
p. 88, for the real and complex coordinate models. -/
public def stage (n : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace K (Fin n)) 1, InfiniteCoordinateSphere K) :=
  ⟨_, (continuous_inc n).comp (stageHomeo n).continuous⟩

/-- **Continuity on the infinite sphere is tested on finite spheres.**
A map from the infinite sphere into any topological space is continuous exactly when its
restriction to each finite-dimensional coordinate sphere is continuous.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=14),
online edition, Chapter 0, p. 5, for the weak topology, and p. 7, for the real sphere
filtration; §1.B, Example 1B.4, p. 88, for the complex model. The mapping criterion is the
universal property of that topology. -/
public theorem continuous_iff_stages {Y : Type*} [TopologicalSpace Y]
    (f : InfiniteCoordinateSphere K → Y) :
    Continuous f ↔ ∀ n, Continuous (f ∘ stage (K := K) n) := by
  refine ⟨fun h n ↦ h.comp (stage n).continuous, fun h ↦ (cont_iff f).mpr fun n ↦ ?_⟩
  exact ((h n).comp (stageHomeo n).symm.continuous).congr
    (fun x ↦ congrArg (f ∘ inc n) ((stageHomeo n).apply_symm_apply x))

/-- **Closed stages of the infinite coordinate sphere.**
The unit sphere in the first $n$ coordinates embeds as a closed subspace. Its image consists
exactly of the unit vectors whose coordinates with indices $j\ge n$ are zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, Example 0.5, p. 6, for $\mathbb R^\infty=\bigcup_n\mathbb R^n$, and
p. 7, for the exhaustion by equatorial spheres as closed subcomplexes, which together give the
coordinate description of the image; §1.B, Example 1B.3, p. 88, for points of the sphere as
coordinate sequences, and Example 1B.4, p. 88, which regards the same sphere as the unit
sphere in $\mathbb C^\infty$, for the complex model of the closed stages. -/
public theorem stage_closedEmbedding_and_range (n : ℕ) : IsClosedEmbedding (stage (K := K) n) ∧
    ∀ x : InfiniteCoordinateSphere K, x ∈ range (stage n) ↔ ∀ i, n ≤ i → x.val i = 0 := by
  constructor
  · apply (stage n).continuous.isClosedEmbedding
    intro x y h
    apply (stageHomeo n).injective
    exact Subtype.ext (congrArg InfiniteCoordinateSphere.val h)
  · intro x
    constructor
    · rintro ⟨u, rfl⟩
      exact ((stageHomeo n) u).2.2
    · intro h
      let z : Stage K n := ⟨x.val, x.unit_norm, h⟩
      refine ⟨(stageHomeo n).symm z, ?_⟩
      exact congrArg (inc n) ((stageHomeo n).apply_symm_apply z)

/-- **Coordinates of a finite-stage inclusion.**
The image of a finite unit vector has the original coordinates for $j<n$ and zero in every
coordinate $j\ge n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Examples 1B.3–1B.4, p. 88, for the finite-support coordinate models;
Chapter 0, p. 7, for the nested real coordinate spheres. -/
public theorem stage_apply (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace K (Fin n)) 1) (j : ℕ) :
    (stage n u).val j = if hj : j < n then u.val ⟨j, hj⟩ else 0 := by
  split_ifs with hj
  · exact pack_inside n _ ⟨j, hj⟩
  · exact pack_outside n _ j (by omega)

open Metric Filter FundamentalGroup
local macro "unitScalars" : term => `(fun (K : Type) [RCLike K] ↦ Metric.sphere (0 : K) 1)

/-- **Action of unit scalars on the infinite sphere.**
A scalar of norm one acts by multiplying every coordinate by that same scalar.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Examples 1B.3–1B.4, p. 88, for real signs and for the finite groups
of complex roots of unity. The action of all unit scalars is the common construction used here. -/
public instance instMulAction : MulAction (unitScalars K) (InfiniteCoordinateSphere K) where
  smul r x := ⟨r.val • x.val, by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp r.2, x.unit_norm, mul_one], by
    obtain ⟨n, h⟩ := x.finite_support
    refine ⟨n, fun i hi ↦ ?_⟩
    change r.val * x.val i = 0
    rw [h i hi, mul_zero]⟩
  one_smul x := InfiniteCoordinateSphere.ext (one_smul K x.val)
  mul_smul a b x := InfiniteCoordinateSphere.ext (mul_smul a.val b.val x.val)

private abbrev rot (r : unitScalars K) (x : InfiniteCoordinateSphere K) := r • x

private lemma cont_rot (r : unitScalars K) : Continuous (rot r) := by
  apply (cont_iff _).mpr
  intro n
  let g (a : Stage K n) : Stage K n := ⟨r.val • a.val, by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp r.2, a.2.1, mul_one], fun i hi ↦ by
    change r.val * a.val i = 0
    rw [a.2.2 i hi, mul_zero]⟩
  exact (continuous_inc n).comp (show Continuous g from
    (continuous_subtype_val.const_smul r.val).subtype_mk _)

private lemma rot_free (r : unitScalars K) (x : InfiniteCoordinateSphere K) (h : rot r x = x) :
    r = 1 := by
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [x.unit_norm]; norm_num)
  have hsm := congrArg InfiniteCoordinateSphere.val h
  change r.val • x.val = x.val at hsm
  apply Subtype.ext
  exact (smul_left_injective K hx) (hsm.trans (one_smul K x.val).symm)

variable {G : Type} [CommGroup G]

private abbrev Action (χ : G →* unitScalars K) := MulAction.compHom (InfiniteCoordinateSphere K) χ

private abbrev ScalarOrbit (χ : G →* unitScalars K) :=
  @MulAction.orbitRel.Quotient G (InfiniteCoordinateSphere K) _ (Action χ)

private abbrev proj (χ : G →* unitScalars K) : InfiniteCoordinateSphere K → ScalarOrbit χ :=
  Quotient.mk _

private lemma cover (χ : G →* unitScalars K) (hχ : Injective χ) [Finite G] : letI := Action χ;
    IsQuotientCoveringMap (proj χ) G := by
  let := Action χ
  refine { toIsQuotientMap := isQuotientMap_quotient_mk'
           continuous_const_smul := fun g ↦ cont_rot (χ g)
           apply_eq_iff_mem_orbit := Quotient.eq''
           disjoint := ?_ }
  intro x
  -- The group is finite, so one can separate every nonidentity translate at once.
  have sep (g : {g : G // g ≠ 1}) : ∃ V ∈ 𝓝 x, Disjoint ((g.val • ·) '' V) V := by
    have hne : x ≠ g.val • x := fun h ↦ g.2 (hχ ((rot_free (χ g) x h.symm).trans χ.map_one.symm))
    obtain ⟨u, v, hu, hv, hxu, hxv, hd⟩ := t2_separation hne
    refine ⟨u ∩ (g.val • ·) ⁻¹' v, inter_mem (hu.mem_nhds hxu)
      ((hv.preimage (cont_rot (χ g))).mem_nhds hxv), ?_⟩
    exact hd.symm.mono (image_subset_iff.mpr inter_subset_right) inter_subset_left
  choose V hV hd using sep
  refine ⟨⋂ g, V g, Filter.iInter_mem.mpr hV, fun g h ↦ ?_⟩
  by_contra hg
  have hsub := iInter_subset V (⟨g, hg⟩ : {g : G // g ≠ 1})
  exact h.ne_empty (Set.disjoint_iff_inter_eq_empty.mp ((hd ⟨g, hg⟩).mono (image_mono hsub) hsub))

private lemma classify (χ : G →* unitScalars K) (hχ : Injective χ) [Finite G] :
    ∀ x : ScalarOrbit χ,
      Nat.card ((proj χ) ⁻¹' {x}) = Nat.card G ∧ Nonempty (FundamentalGroup _ x ≃* G) := by
  let := Action χ
  let hp := cover χ hχ
  intro x
  obtain ⟨z, hz⟩ := hp.surjective x
  let e : proj χ ⁻¹' {x} := ⟨z, hz⟩
  exact ⟨Nat.card_congr (hp.fiberEquivGroup e),
    ⟨(hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm⟩⟩

private abbrev character (m : ℕ) [NeZero m] : Multiplicative (ZMod m) →* unitScalars ℂ :=
  ZMod.toCircle.toMonoidHom

/-- **Cyclic rotation of the infinite complex sphere.**
For $m>0$, the residue $k$ acts on every complex coordinate by multiplication by
$\exp(2\pi i k/m)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.4, p. 88, for the cyclic scalar action generated by
rotation through $2\pi/m$. -/
public instance instCyclicAction (m : ℕ) [NeZero m] :
    MulAction (Multiplicative (ZMod m)) (InfiniteCoordinateSphere ℂ) :=
  MulAction.compHom _ (show Multiplicative (ZMod m) →* sphere (0 : ℂ) 1 from
    ZMod.toCircle.toMonoidHom)

/-- **The infinite lens space.**
The infinite lens space of modulus $m>0$ is the orbit space of the weak infinite complex
sphere under scalar multiplication by the $m$th roots of unity, with the quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.4, p. 88. -/
public abbrev Lens (m : ℕ) [NeZero m] :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) (InfiniteCoordinateSphere ℂ)

/-- **Projection onto the infinite lens space.**
For a positive integer $m$, the continuous projection from the weak infinite complex sphere
to the infinite lens space sends a vector to its orbit under the $m$th roots of unity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.4, p. 88. -/
@[expose] public def lensProjection (m : ℕ) [NeZero m] : C(InfiniteCoordinateSphere ℂ, Lens m) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- **The cyclic cover of an infinite lens space.**
For $m>0$, the orbit projection from the infinite complex sphere is a covering
map for the cyclic scalar action. Each fibre has $m$ points and at every basepoint the
fundamental group is isomorphic to $\mathbb Z/m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.4, p. 88, for the covering-space model and the cyclic
fundamental group; §1.3, Proposition 1.40, p. 72, for the covering action. The fibre count
records the order of the acting group. -/
public theorem lens_cover (m : ℕ) [NeZero m] :
    IsQuotientCoveringMap (lensProjection m) (Multiplicative (ZMod m)) ∧ ∀ x : Lens m,
      Nat.card (lensProjection m ⁻¹' {x}) = m ∧
      Nonempty (FundamentalGroup _ x ≃* Multiplicative (ZMod m)) := by
  have hi : Injective (character m) := ZMod.injective_toCircle
  refine ⟨cover (character m) hi, fun x ↦ ?_⟩
  obtain ⟨hc, he⟩ := classify (character m) hi x
  exact ⟨hc.trans (Nat.card_zmod m), he⟩

private abbrev signs := MonoidHom.id (unitScalars ℝ)

/-- **Infinite real projective space.**
The quotient of the weak infinite real sphere by scalar multiplication by the signs
identifies each finite-support unit vector with its antipode.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, Examples 0.4–0.5, pp. 6–7, and the discussion of the sphere
filtration on p. 7; §1.B, Example 1B.3, p. 88. -/
public abbrev RealProjective :=
  MulAction.orbitRel.Quotient (sphere (0 : ℝ) 1) (InfiniteCoordinateSphere ℝ)

/-- **Antipodal projection onto infinite real projective space.**
The continuous projection from the weak infinite real sphere to infinite real projective
space sends a unit vector $x$ to its sign orbit $\{x,-x\}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=16),
online edition, Chapter 0, p. 7, for the quotient map onto infinite real projective space. -/
@[expose] public def realProjection : C(InfiniteCoordinateSphere ℝ, RealProjective) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

private lemma card_signs : Nat.card (unitScalars ℝ) = 2 := by
  change (sphere (0 : ℝ) 1).ncard = 2
  rw [Real.sphere_eq_pair _ zero_le_one, Set.ncard_pair (by norm_num)]

/-- **The double cover of infinite real projective space.**
The orbit projection from the infinite real sphere is a covering map for the
sign action. Its fibres have exactly two points, and at every basepoint the fundamental
group is isomorphic to $\mathbb Z/2$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=97),
online edition, §1.B, Example 1B.3, p. 88, for the universal covering and the fundamental
group; Chapter 0, p. 7, for the two-to-one antipodal projection. -/
public theorem realProjective_cover : IsQuotientCoveringMap realProjection (sphere (0 : ℝ) 1) ∧
    ∀ x : RealProjective, Nat.card (realProjection ⁻¹' {x}) = 2 ∧
      Nonempty (FundamentalGroup _ x ≃* Multiplicative (ZMod 2)) := by
  have : Finite (unitScalars ℝ) := (Nat.card_pos_iff.mp (card_signs.symm ▸ (by decide : 0 < 2))).2
  refine ⟨cover signs injective_id, fun x ↦ ?_⟩
  obtain ⟨hc, he⟩ := classify signs injective_id x
  let e : unitScalars ℝ ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq card_signs (Nat.card_zmod 2)
  exact ⟨hc.trans card_signs, he.map fun f ↦ f.trans e⟩

end InfiniteCoordinateSphere

end
