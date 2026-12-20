/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.LpShiftOperator
public import MathlibExt.Topology.Homotopy.FrameNormalization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.DirectLimit
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Tactic

/-! # The weak union of finite real Stiefel spaces -/
noncomputable section
open Topology Set Function ContinuousMap TopologicalSpace.DirectLimit
open scoped lp

namespace StableStiefel
local notation "H" => ℓ²(ℕ, ℝ)
local notation "E" q:arg => EuclideanSpace ℝ (Fin q)

public def bounded (k q : ℕ) : Set (Fin k → H) :=
  {v | Orthonormal ℝ v ∧ ∀ i j, q ≤ j → v i j = 0}

public theorem bounded_iff {k q : ℕ} (v : Fin k → H) : v ∈ bounded k q ↔
    Orthonormal ℝ v ∧ ∀ i j, q ≤ j → v i j = 0 := by rfl

private def axis (i : ℕ) : H := lp.single 2 i 1

private lemma axes (q : ℕ) : Orthonormal ℝ (fun i : Fin q ↦ axis i.val) := by
  let b : HilbertBasis ℕ ℝ H := ⟨LinearIsometryEquiv.refl ℝ H⟩
  have read (i : ℕ) : axis i = b i := b.repr_symm_single i
  simpa only [read, Function.comp_def] using
    b.orthonormal.comp (Fin.val : Fin q → ℕ) Fin.val_injective

public def standardStage (k : ℕ) : bounded k k :=
  ⟨fun i ↦ axis i.val, axes k, fun i j h ↦ by
    simp [axis, lp.single_apply, show j ≠ i.val by omega]⟩

public theorem standardStage_apply (k : ℕ) (i : Fin k) :
    (standardStage k).val i = lp.single 2 i.val 1 := by rfl

private def embed (q : ℕ) : E q →ₗᵢ[ℝ] H := by
  let b := EuclideanSpace.basisFun (Fin q) ℝ
  let L := b.toBasis.constr ℝ (fun i ↦ axis i.val)
  apply L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
  simpa [L, Function.comp_def] using axes q

private lemma embed_basis (q : ℕ) (i : Fin q) : embed q (EuclideanSpace.basisFun
    (Fin q) ℝ i) = axis i.val := by
  let b := EuclideanSpace.basisFun (Fin q) ℝ
  change (b.toBasis.constr ℝ (fun i ↦ axis i.val)) (b.toBasis i) = _
  rw [Module.Basis.constr_basis]

private lemma embed_coord (q : ℕ) (x : E q) (j : ℕ) : embed q x j = if h : j < q then x
    ⟨j, h⟩ else 0 := by
  let b := EuclideanSpace.basisFun (Fin q) ℝ
  have eq := congrArg (embed q) (b.sum_repr x); simp only [map_sum, map_smul, b, embed_basis] at eq
  change (∑ i : Fin q, (b.repr x i) • axis i.val) = embed q x at eq
  rw [← eq]; simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, axis, lp.single_apply, Pi.single_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin q)]
    · simp [b]
    · intro i _ hi; have hne : i.val ≠ j := fun h ↦ hi (Fin.ext h); simp [hne.symm]
    · simp
  · apply Finset.sum_eq_zero; intro i _; have hn : i.val ≠ j := by omega
    simp [hn.symm]

private def head (q : ℕ) (x : H) : E q := WithLp.toLp 2 (fun j : Fin q ↦ x j.val)

private lemma chead (q : ℕ) : Continuous (head q) := (PiLp.continuous_toLp ..).comp
  (continuous_pi (fun i ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i.val).continuous))

private lemma embed_head (q : ℕ) (x : H) (hx : ∀ j, q ≤ j → x j = 0) : embed q (head q x) = x := by
  apply lp.ext; funext j; rw [embed_coord]; split_ifs with h
  · rfl
  · exact (hx _ (by omega)).symm

/-- **The bounded frame stage is the ordinary finite-dimensional Stiefel space.**
Zero padding is a homeomorphism from ordered orthonormal $k$-frames in Euclidean $q$-space
to the frames supported in the first $q$ real square-summable coordinates. Its inverse
truncates each frame vector after those coordinates.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def finite_stage (k q : ℕ) : {v : Fin k → E q // Orthonormal ℝ v} ≃ₜ bounded k q := by
  let pad (v : {v : Fin k → E q // Orthonormal ℝ v}) : bounded k q :=
    ⟨embed q ∘ v.val, v.2.comp_linearIsometry _, fun i j hj ↦ by change embed q _ j = 0; rw
      [embed_coord, dite_eq_right (by omega)]⟩
  have restore (v : bounded k q) : embed q ∘ (head q ∘ v.val) = v.val :=
    funext (fun i ↦ embed_head _ _ (v.2.2 i))
  have normHead (v : bounded k q) : Orthonormal ℝ (head q ∘ v.val) := by
    apply (embed q).orthonormal_comp_iff.mp; rw [restore]; exact v.2.1
  refine { toFun := pad
           invFun := fun v ↦ ⟨head q ∘ v.val, normHead v⟩
           left_inv := ?_
           right_inv := fun v ↦ Subtype.ext (restore v)
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · intro v; apply Subtype.ext; funext i; apply (embed q).injective
    exact congrFun (restore (pad v)) i
  · apply Continuous.subtype_mk
    exact continuous_pi (fun i ↦ (embed q).continuous.comp
      ((continuous_apply i).comp continuous_subtype_val))
  · apply Continuous.subtype_mk
    exact continuous_pi (fun i ↦ (chead q).comp ((continuous_apply i).comp continuous_subtype_val))

public theorem finite_stage_apply (k q : ℕ) (v : {v : Fin k → E q // Orthonormal ℝ v}) (i : Fin k)
    (j : ℕ) :
    (finite_stage k q v).val i j = if h : j < q then v.val i ⟨j, h⟩ else 0 := embed_coord ..

private def pad {k : ℕ} (a b : ℕ) (h : a ≤ b) (x : bounded k a) : bounded k b :=
  ⟨x.val, x.2.1, fun i j hj ↦ x.2.2 i j (h.trans hj)⟩

private instance sys (k : ℕ) : DirectedSystem (fun q ↦ bounded k q) (fun ⦃a b⦄ h ↦ pad a b h) where
  map_self := by intros; rfl
  map_map := by intros; rfl

private lemma cpad (k a b : ℕ) (h : a ≤ b) : Continuous (pad (k :=
  k) a b h) := continuous_subtype_val.subtype_mk _

public def space (k : ℕ) : TopCat := TopCat.of (Space (fun q ↦ bounded k q) pad (cpad k))

public def stage (k q : ℕ) : C(bounded k q, space k) := ⟨_, of_continuous _ _ (cpad k) q⟩

public def coords (k : ℕ) : C(space k, Fin k → H) :=
  ⟨_, lift_continuous _ _ (cpad k) (fun _ ↦ Subtype.val) (fun _ ↦ continuous_subtype_val)
    (fun _ _ _ _ ↦ rfl)⟩

public theorem coords_stage (k q : ℕ) (v : bounded k q) : coords k (stage k q v) = v.val := by rfl

public theorem covered {k : ℕ} (z : space k) : ∃ q v, stage k q v = z := by
  obtain ⟨⟨q, v⟩, rfl⟩ := Quotient.mk_surjective z; exact ⟨q, v, rfl⟩

public theorem coords_injective (k : ℕ) : Injective (coords k) := by
  intro z w h; obtain ⟨a, u, rfl⟩ := covered z; obtain ⟨b, v, rfl⟩ := covered w
  let q := max a b; let i := le_max_left a b; let j := le_max_right a b
  have e : pad a q i u = pad b q j v := Subtype.ext h
  exact ((of_comp _ _ (cpad k) i u).symm.trans (congrArg (stage k q) e)).trans (of_comp _ _
    (cpad k) j v)

public theorem stage_range (k q : ℕ) (z : space k) : z ∈ range (stage k q) ↔
    ∀ i j, q ≤ j → coords k z i j = 0 := by
  constructor
  · rintro ⟨v, rfl⟩; rw [coords_stage]; exact ((bounded_iff _).mp v.property).2
  · obtain ⟨m, v, rfl⟩ := covered z; rw [coords_stage]; intro h
    let w : bounded k q := ⟨v.val, (bounded_iff _).mpr ⟨((bounded_iff _).mp v.2).1, h⟩⟩
    exact ⟨w, coords_injective k ((coords_stage k q w).trans (coords_stage k m v).symm)⟩

/-- **The finite coordinate stages are closed embedded Stiefel spaces.**
In the weak union of ordered real frames, the inclusion of each finite coordinate stage
is a closed embedding.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem stage_closedEmbedding (k q : ℕ) : IsClosedEmbedding (stage k q) := by
  have emb := IsEmbedding.of_comp (stage k q).continuous (coords k).continuous
    (show IsEmbedding (coords k ∘ stage k q) from IsEmbedding.subtypeVal)
  refine ⟨emb, ?_⟩
  have eq : range (stage k q) = ⋂ (i : Fin k) (j : {j : ℕ // q ≤ j}),
      {z | coords k z i j.val = 0} := by
        ext z; simp only [stage_range, mem_iInter, mem_ofPred_eq, Subtype.forall]
  rw [eq]; apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
  exact isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j.val).continuous.comp
    ((continuous_apply i).comp (coords k).continuous)) continuous_const

/-- **The weak topology of the stable Stiefel space.**
A map out of the stable space of ordered real frames is continuous precisely when its
restriction to every finite coordinate stage is continuous.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem continuous_from {k : ℕ} {Y : Type*} [TopologicalSpace Y] (g : space k → Y) :
    Continuous g ↔ ∀ q, Continuous (g ∘ stage k q) := by
  refine ⟨fun h q ↦ h.comp (stage k q).continuous, fun h ↦ ?_⟩
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr; exact continuous_sigma h

-- The final-topology universal property, with agreement tested on ambient frame coordinates.
public def liftStages {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : ∀ q, C(bounded k q, Y))
    (h : ∀ a b (v : bounded k a) (w : bounded k b), v.val = w.val → f a v = f b w) :
    C(space k, Y) :=
  ⟨lift _ _ (cpad k) (fun q => f q) (fun a b hab v => h b a (pad a b hab v) v rfl),
    lift_continuous _ _ (cpad k) (fun q => f q) (fun q => (f q).continuous) _⟩

public theorem liftStages_stage {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : ∀ q, C(bounded k q, Y))
    (h : ∀ a b (v : bounded k a) (w : bounded k b), v.val = w.val → f a v = f b w)
    (q : ℕ) (v : bounded k q) : liftStages f h (stage k q v) = f q v := by rfl

end StableStiefel
end
