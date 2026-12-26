/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Affine bounded-rank spaces with a common image constraint

For an affine matrix space, consider those translation directions that vanish on a prescribed
hyperplane. Sufficiently many such directions at every hyperplane force the space to consist
of all matrices with image in one fixed subspace. The affine space is then linear.
-/

open Module LinearMap Submodule Matrix

/-- **Translation directions vanishing on a subspace.** For an affine matrix space $S$ with
translation space $T$ and a subspace $H$ of the domain, this is the vector space of those
$B\in T$ such that $Bx=0$ for every $x\in H$.

Source: C. de Seguins Pazzis, *The Flanders theorem over division rings*, Linear Algebra Appl.
493 (2016), 313–322 ([DOI](https://doi.org/10.1016/j.laa.2015.11.022)), read in
[arXiv:1504.01986v1, §2.3, Notation 2, p. 6](https://arxiv.org/pdf/1504.01986v1#page=6), for
hyperplanes. Allowing any subspace in this definition is derived here. -/
@[expose] public def Matrix.directionsVanishingOn {K : Type*} [Field K] {n p : ℕ}
    (S : AffineSubspace K (Matrix (Fin n) (Fin p) K)) (H : Submodule K (Fin p → K)) :
    Submodule K (Matrix (Fin n) (Fin p) K) where
  carrier := {B | B ∈ S.direction ∧ H ≤ LinearMap.ker B.mulVecLin}
  zero_mem' := ⟨S.direction.zero_mem, fun x _ ↦ Matrix.zero_mulVec x⟩
  add_mem' := fun {A B} hA hB ↦ ⟨S.direction.add_mem hA.1 hB.1, fun x hx ↦ by
    change (A + B) *ᵥ x = 0
    rw [add_mulVec, show A *ᵥ x = 0 from hA.2 hx, show B *ᵥ x = 0 from hB.2 hx, add_zero]⟩
  smul_mem' := fun c B hB ↦ ⟨S.direction.smul_mem c hB.1, fun x hx ↦ by
    change (c • B) *ᵥ x = 0
    rw [smul_mulVec, show B *ᵥ x = 0 from hB.2 hx, smul_zero]⟩

namespace HyperplaneRigidity

private abbrev Vec (K : Type*) (p : ℕ) := Fin p → K
private abbrev Op (K : Type*) [Field K] (n p : ℕ) := Vec K p →ₗ[K] Vec K n
private abbrev Form (K : Type*) [Field K] (p : ℕ) := Vec K p →ₗ[K] K

variable {K : Type*} [Field K] {n p : ℕ}

private noncomputable abbrev rk (A : Op K n p) : ℕ := Module.finrank K (LinearMap.range A)

private abbrev Good (A : Op K n p) (φ : Form K p) := ∃ x, A x = 0 ∧ φ x = 1

private abbrev slice (T : Submodule K (Op K n p)) (H : Submodule K (Vec K p)) :
    Submodule K (Op K n p) where
  carrier := {f | f ∈ T ∧ H ≤ LinearMap.ker f}
  zero_mem' := ⟨T.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun {f g} hf hg ↦ ⟨T.add_mem hf.1 hg.1, fun x hx ↦ by
    change f x + g x = 0
    rw [LinearMap.mem_ker.mp (hf.2 hx), LinearMap.mem_ker.mp (hg.2 hx), add_zero]⟩
  smul_mem' := fun a f hf ↦ ⟨T.smul_mem a hf.1, fun x hx ↦ by
    change a • f x = 0
    rw [LinearMap.mem_ker.mp (hf.2 hx), smul_zero]⟩

private noncomputable abbrev fiber (T : Submodule K (Op K n p)) (φ : Form K p) :
    Submodule K (Vec K n) := T.comap (LinearMap.smulRightₗ φ)

private abbrev Into (T : Submodule K (Op K n p)) (W : Submodule K (Vec K n)) :=
  ∀ f : Op K n p, LinearMap.range f ≤ W → f ∈ T

variable {r : ℕ}

/- Evaluation at a vector normalized by `φ` identifies the slice with the fiber. -/
private theorem finrank_slice_fiber (T : Submodule K (Op K n p)) (φ : Form K p) (x : Vec K p)
    (h : φ x = 1) : Module.finrank K (slice T (LinearMap.ker φ)) =
      Module.finrank K (fiber T φ) := by
  have reconstruct (f : slice T (LinearMap.ker φ)) : φ.smulRight (f.val x) = f.val := by
    apply LinearMap.ext
    intro z
    have hz : z - φ z • x ∈ LinearMap.ker φ := by
      apply LinearMap.mem_ker.mpr
      simp [h]
    have hf := LinearMap.mem_ker.mp (f.property.2 hz)
    rw [map_sub, map_smul] at hf
    exact (sub_eq_zero.mp hf).symm
  let e : slice T (LinearMap.ker φ) ≃ₗ[K] fiber T φ :=
    { toFun := fun f ↦ ⟨f.val x, by
        change φ.smulRight (f.val x) ∈ T
        rw [reconstruct f]
        exact f.property.1⟩
      invFun := fun w ↦ ⟨φ.smulRight w.val, w.property, fun z hz ↦ by
        change φ z • w.val = 0
        rw [LinearMap.mem_ker.mp hz, zero_smul]⟩
      left_inv := fun f ↦ Subtype.ext (reconstruct f)
      right_inv := fun w ↦ Subtype.ext (by change φ x • w.val = w.val; rw [h, one_smul])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/- A form taking the value one has a kernel of codimension one. -/
private theorem ker_hyperplane (φ : Form K p) (x : Vec K p) (h : φ x = 1) :
    Module.finrank K (LinearMap.ker φ) + 1 = p := by
  have hr : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun a ↦
    ⟨a • x, by simp [h]⟩
  have hd := φ.finrank_range_add_finrank_ker
  rw [hr] at hd
  simpa [Nat.add_comm] using hd

private lemma fiber_le_range (S : AffineSubspace K (Op K n p)) (A : Op K n p) (ha : A ∈ S)
    (hm : ∀ B ∈ S, rk B ≤ rk A) (φ : Form K p) (hg : Good A φ) :
    fiber S.direction φ ≤ LinearMap.range A := by
  obtain ⟨x, hAx, hφx⟩ := hg
  intro w hw
  let B := φ.smulRight w + A
  have hB : B ∈ S := AffineSubspace.vadd_mem_of_mem_direction (v := φ.smulRight w) hw ha
  have hle : LinearMap.range A ≤ LinearMap.range B := by
    rintro _ ⟨z, rfl⟩
    refine ⟨z - φ z • x, ?_⟩
    simp [B, hAx, hφx]
  rw [Submodule.eq_of_le_of_finrank_le hle (hm B hB)]
  exact ⟨x, by simp [B, hAx, hφx]⟩

/- If every good form has fiber containing the range of `A`, then `T` contains
all operators with image in that range, provided a good form exists. -/
private theorem all_into (A : Op K n p) (T : Submodule K (Op K n p)) (x : Vec K p)
    (hx : A x = 0) (ψ : Form K p) (hψ : ψ x = 1)
    (hgood : ∀ φ : Form K p, Good A φ → LinearMap.range A ≤ fiber T φ) :
    Into T (LinearMap.range A) := by
  classical
  have hrank (φ : Form K p) (w : Vec K n) (hw : w ∈ LinearMap.range A) :
      φ.smulRight w ∈ T := by
    by_cases h : φ x = 0
    · have hsum : Good A (φ + ψ) := ⟨x, hx, by simp [h, hψ]⟩
      have hsub := T.sub_mem (hgood (φ + ψ) hsum hw) (hgood ψ ⟨x, hx, hψ⟩ hw)
      convert hsub using 1
      apply LinearMap.ext
      intro z
      simp
    · apply hgood φ _ hw
      exact ⟨(φ x)⁻¹ • x, by simp [hx], by simp [smul_eq_mul, h]⟩
  intro f hf
  have hdecomp :
      (∑ i : Fin p, (LinearMap.proj i : Form K p).smulRight (f (Pi.single i 1))) = f := by
    apply LinearMap.ext
    intro z
    simpa only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply] using
      congrArg f ((Pi.basisFun K (Fin p)).sum_repr z)
  rw [← hdecomp]
  exact T.sum_mem fun i _ ↦ hrank _ _ (hf ⟨Pi.single i 1, rfl⟩)

private lemma exists_good (A : Op K n p) (hk : rk A < p) :
    ∃ (x : Vec K p) (φ : Form K p), A x = 0 ∧ φ x = 1 := by
  have hn : A.ker ≠ ⊥ := by
    intro h
    have ht := A.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht
    exact hk.ne ht
  obtain ⟨x, hx, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨x, (x i)⁻¹ • (LinearMap.proj i : Form K p), LinearMap.mem_ker.mp hx, ?_⟩
  exact inv_mul_cancel₀ hi

private lemma maximal_map (S : AffineSubspace K (Op K n p)) (hne : ∃ A, A ∈ S)
    (hb : ∀ A ∈ S, rk A ≤ r) : ∃ A ∈ S, ∀ B ∈ S, rk B ≤ rk A := by
  classical
  let P (s : ℕ) := ∃ A ∈ S, rk A = s
  obtain ⟨B, hB⟩ := hne
  obtain ⟨A, ha, hh⟩ := Nat.findGreatest_spec (hb B hB) (show P (rk B) from ⟨B, hB, rfl⟩)
  refine ⟨A, ha, fun C hC ↦ ?_⟩
  rw [hh]
  exact Nat.le_findGreatest (hb C hC) (show P (rk C) from ⟨C, hC, rfl⟩)

private lemma affine_eq_into (S : AffineSubspace K (Op K n p)) (A : Op K n p) (ha : A ∈ S)
    (hm : ∀ B ∈ S, rk B ≤ rk A) (hu : Into S.direction (range A))
    (hmax : ∀ B ∈ S, rk B = rk A → range B = range A) :
    ∀ N : Op K n p, N ∈ S ↔ range N ≤ range A := by
  classical
  let W := range A
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  let P := W.projection Q hQ
  have hP (z : Vec K n) : P z ∈ W := Submodule.projection_apply_mem hQ z
  have hfix {z : Vec K n} (hz : z ∈ W) : P z = z := Submodule.projection_apply_of_mem_left hQ hz
  intro N
  constructor
  · intro hN
    let L := A - P.comp N
    have hL (x : Vec K p) : L x ∈ W := W.sub_mem ⟨x, rfl⟩ (hP (N x))
    have hd : L ∈ S.direction := hu L (by rintro _ ⟨x, rfl⟩; exact hL x)
    let B := L + N
    have hB : B ∈ S := AffineSubspace.vadd_mem_of_mem_direction hd hN
    have hpB : P.comp B = A := by
      apply LinearMap.ext
      intro x
      change P ((A x - P (N x)) + N x) = A x
      rw [map_add, map_sub, hfix (show A x ∈ W from ⟨x, rfl⟩), hfix (hP _), sub_add_cancel]
    have hrB : rk B = rk A := le_antisymm (hm B hB) (by
      change finrank K (range A) ≤ finrank K (range B)
      rw [← hpB, LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _)
    have he := hmax B hB hrB
    rintro _ ⟨x, rfl⟩
    have hx : B x ∈ W := he.le ⟨x, rfl⟩
    have h := W.sub_mem hx (hL x)
    simpa only [B, LinearMap.add_apply, add_sub_cancel_left] using h
  · intro hN
    have hd : N - A ∈ S.direction := hu _ (by
      rintro _ ⟨x, rfl⟩
      exact W.sub_mem (hN ⟨x, rfl⟩) ⟨x, rfl⟩)
    have h : (N - A) + A ∈ S := AffineSubspace.vadd_mem_of_mem_direction hd ha
    rwa [sub_add_cancel] at h

private lemma common_range (hrp : r < p) (S : AffineSubspace K (Op K n p))
    (hne : ∃ f, f ∈ S) (hb : ∀ f ∈ S, rk f ≤ r)
    (hd : ∀ H : Submodule K (Vec K p), Module.finrank K H + 1 = p →
      r ≤ Module.finrank K (slice S.direction H)) :
    ∃ W : Submodule K (Vec K n), finrank K W = r ∧ ∀ f : Op K n p, f ∈ S ↔ range f ≤ W := by
  classical
  obtain ⟨A, ha, hm⟩ := maximal_map S hne hb
  obtain ⟨x, ψ, hx, hψ⟩ := exists_good A ((hb A ha).trans_lt hrp)
  have hrf (φ : Form K p) (v : Vec K p) (hv : φ v = 1) : r ≤ finrank K (fiber S.direction φ) :=
    (hd _ (ker_hyperplane φ v hv)).trans_eq (finrank_slice_fiber S.direction φ v hv)
  have hgood (φ : Form K p) (hφ : Good A φ) : range A ≤ fiber S.direction φ := by
    obtain ⟨v, hv, hh⟩ := hφ
    exact (Submodule.eq_of_le_of_finrank_le (fiber_le_range S A ha hm φ ⟨v, hv, hh⟩)
      ((hb A ha).trans (hrf φ v hh))).ge
  have hdimA : rk A = r := le_antisymm (hb A ha) ((hrf ψ x hψ).trans
    (Submodule.finrank_mono (fiber_le_range S A ha hm ψ ⟨x, hx, hψ⟩)))
  have hints := all_into A S.direction x hx ψ hψ hgood
  refine ⟨range A, hdimA, affine_eq_into S A ha hm hints ?_⟩
  intro B hB he
  obtain ⟨v, φ, hv, hφ⟩ := exists_good B ((hb B hB).trans_lt hrp)
  have hAB : range A ≤ fiber S.direction φ := by
    intro w hw
    apply hints (φ.smulRight w)
    rintro _ ⟨z, rfl⟩
    exact (range A).smul_mem (φ z) hw
  have hbmax (C : Op K n p) (hC : C ∈ S) : rk C ≤ rk B := (hm C hC).trans_eq he.symm
  exact (Submodule.eq_of_le_of_finrank_le (hAB.trans (fiber_le_range S B hB hbmax φ ⟨v, hv, hφ⟩))
    he.le).symm

end HyperplaneRigidity

open HyperplaneRigidity in
/-- **Common-image rigidity from hyperplane directions.** Let $S$ be a nonempty affine space of
$n$-by-$p$ matrices over a field $K$, all of rank at most $r$, with $0<r<p$. For each
hyperplane $H\subset K^p$, consider the subspace of translation directions $B$ of $S$ satisfying
$H\subseteq\ker B$. If each of these subspaces has dimension at least $r$, there is an
$r$-dimensional $W\subseteq K^n$ such that $S$ consists of all matrices with image in $W$.

Source: C. de Seguins Pazzis, *The Flanders theorem over division rings*, Linear Algebra Appl.
493 (2016), 313–322 ([DOI](https://doi.org/10.1016/j.laa.2015.11.022)), read in
[arXiv:1504.01986v1, §2.3, Lemma 6, p. 7](https://arxiv.org/pdf/1504.01986v1#page=7).
This is the field case $D=F=K$; the fixed-image description is equivalence to the compression
space $\mathcal R(r,0)$ in the paper's notation. -/
public theorem Matrix.exists_common_image_of_hyperplane_directions {K : Type*} [Field K]
    {n p r : ℕ}
    (hr : 0 < r ∧ r < p)
    (S : AffineSubspace K (Matrix (Fin n) (Fin p) K)) (hne : ∃ A, A ∈ S)
    (hbound : ∀ A ∈ S, A.rank ≤ r)
    (hdir : ∀ H : Submodule K (Fin p → K), Module.finrank K H + 1 = p →
      r ≤ Module.finrank K (Matrix.directionsVanishingOn S H)) :
    ∃ W : Submodule K (Fin n → K), Module.finrank K W = r ∧
      ∀ A : Matrix (Fin n) (Fin p) K, A ∈ S ↔ LinearMap.range A.mulVecLin ≤ W := by
  let e : Matrix (Fin n) (Fin p) K ≃ₗ[K] Op K n p := Matrix.toLin'
  let U := S.map e.toAffineEquiv.toAffineMap
  have hmem (A : Matrix (Fin n) (Fin p) K) : e A ∈ U ↔ A ∈ S :=
    AffineSubspace.mem_map_iff_mem_of_injective (f := e.toAffineEquiv.toAffineMap) e.injective
  have hd : U.direction = S.direction.map e.toLinearMap :=
    AffineSubspace.map_direction _ _
  have hslice (H : Submodule K (Vec K p)) :
      slice U.direction H = (Matrix.directionsVanishingOn S H).map e.toLinearMap := by
    ext f
    constructor
    · rintro ⟨hf, hker⟩
      rw [hd] at hf
      obtain ⟨A, hA, rfl⟩ := hf
      exact ⟨A, ⟨hA, hker⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hker⟩, rfl⟩
      exact ⟨hd.symm ▸ Submodule.mem_map_of_mem hA, hker⟩
  obtain ⟨A, hA⟩ := hne
  obtain ⟨W, hdim, hW⟩ := common_range hr.2 U ⟨e A, (hmem A).2 hA⟩ (by
    rintro _ ⟨B, hB, rfl⟩
    change Module.finrank K (LinearMap.range B.mulVecLin) ≤ r
    simpa only [Matrix.finrank_range_mulVecLin] using hbound B hB) (by
    intro H hH
    rw [hslice, e.finrank_map_eq]
    exact hdir H hH)
  exact ⟨W, hdim, fun B ↦ (hmem B).symm.trans (hW (e B))⟩
