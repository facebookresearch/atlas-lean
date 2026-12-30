/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ResidualNecessity
public import MathlibExt.GroupTheory.Endotrivial.RelativeTrace

/-!
# The representation cut out by the matrix

Let a group act on a finite set. Take subgroups `S` and `H` with `H` finite
and `[H : S ∩ H]` nonzero in the ground field. In the range of an invariant
idempotent, split off an `H`-character line using a column and row as in
`matrix_complement`. If their outer product agrees with the idempotent on the
blocks fixed by nontrivial subgroups of `S`, the complement is projective over
`H`. Projection and inclusion carry the norm on the function space to the range.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

variable {G X k : Type} [Group G] [MulAction G X] [Field k] [Fintype X] {H : Subgroup G}

omit [Fintype X] in
private theorem outer_invariant (χ : H →* kˣ) (u v : X → k)
    (hu : ∀ n : H, ∀ i, u ((n : G) • i) = ↑(χ n⁻¹) * u i)
    (hv : ∀ n : H, ∀ i, v ((n : G) • i) = ↑(χ n) * v i) :
    Endotrivial.Invariant H (Matrix.vecMulVec u v) := by
  intro n i j
  change u ((n : G) • i) * v ((n : G) • j) = u i * v j
  rw [hu, hv, mul_mul_mul_comm, map_inv, Units.inv_mul, one_mul]

/-- Suppose a group acts on a finite set, `H` is a finite subgroup, and the
index of `S ∩ H` in `H` is nonzero in a field. Let a group-invariant idempotent
matrix fix a column, paired to one with a row, transforming under `H` by
inverse and direct values of a character respectively. If their outer product
agrees with the matrix on each block fixed by a nontrivial subgroup of `S`,
a finite-dimensional representation of the group restricts to the character
plus a projective representation of `H`. -/
theorem matrix_complement {S : Subgroup G} [Finite H] (hr : (S.relIndex H : k) ≠ 0)
    (χ : H →* kˣ) (B : Matrix X X k) (hi : Endotrivial.Invariant G B) (hb : B * B = B)
    (u v : X → k) (he : B.mulVec u = u) (hp : v ⬝ᵥ u = 1)
    (hu : ∀ n : H, ∀ i, u ((n : G) • i) = ↑(χ n⁻¹) * u i)
    (hv : ∀ n : H, ∀ i, v ((n : G) • i) = ↑(χ n) * v i)
    (hf : ∀ D ≤ S, D ≠ ⊥ → ∀ i j : X, i ∈ MulAction.fixedPoints D X →
      j ∈ MulAction.fixedPoints D X → B i j = u i * v j) :
    ∃ M : Rep.{0} k G, FiniteDimensional k M ∧ ∃ P : Rep.{0} k H, CategoryTheory.Projective P ∧
      Nonempty (Rep.res H.subtype M ≅ CategoryTheory.Limits.biprod (characterRep χ) P) := by
  classical
  let := Fintype.ofFinite H
  let V := Rep.of (Endotrivial.translate k G X k)
  let W := LinearMap.range B.mulVecLin
  have hw (g : G) : W ≤ W.comap (V.ρ g) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨V.ρ g f, hi.commutes g f⟩
  let M := V.subrepresentation W hw
  let L := Rep.res H.subtype M
  let ρ := Endotrivial.translate k H X k
  let p : (X → k) →ₗ[k] W := B.mulVecLin.rangeRestrict
  have proj (x : W) : B.mulVecLin x.val = x.val := by
    obtain ⟨f, hf⟩ := x.2
    rw [← hf, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hb]
  let a : W := ⟨u, u, he⟩
  let b : W →ₗ[k] k := (dotProductEquiv k X v).comp W.subtype
  refine ⟨M, inferInstanceAs (FiniteDimensional k W), (Endotrivial.complement_iff _ _).mpr ?_⟩
  refine ⟨(LinearMap.id : k →ₗ[k] k).smulRight a, b, ?_, ?_, ?_, ?_⟩
  · change ∀ n : H, ∀ z : k, ((χ n : k) * z) • a = L.ρ n (z • a)
    intro n z
    rw [map_smul, mul_comm, mul_smul]
    congr 1
    apply Subtype.ext
    funext i
    change (χ n : k) * u i = u (((n⁻¹ : H) : G) • i)
    rw [hu, inv_inv]
  · intro n x
    change v ⬝ᵥ (ρ n (x : W).val) = (χ n : k) * (v ⬝ᵥ (x : W).val)
    rw [dotProduct, dotProduct, ← Equiv.sum_comp (MulAction.toPerm (n : G)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change v ((n : G) • i) * (x : W).val ((n : G)⁻¹ • (n : G) • i) = _
    rw [hv, inv_smul_smul, mul_assoc]
  · change ∀ z : k, b (z • a) = z
    intro z
    rw [map_smul, show b a = 1 from hp, smul_eq_mul, mul_one]
  · let A := B - Matrix.vecMulVec u v
    have ha : Endotrivial.Invariant H A := fun n i j =>
      congrArg₂ (· - ·) (hi n.val i j) (outer_invariant χ u v hu hv n i j)
    have hn := Endotrivial.relative_norm hr A ha fun D hd h i j fi fj =>
      sub_eq_zero.mpr (hf D hd h i j fi fj)
    have h := Endotrivial.norm_sandwich ρ L.ρ W.subtype p (fun _ _ => rfl)
      (fun g f => Subtype.ext (hi.commutes g.val f)) hn
    have e : p ∘ₗ A.mulVecLin ∘ₗ W.subtype =
        LinearMap.id - (LinearMap.id.smulRight a) ∘ₗ b := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change B.mulVecLin ((B - Matrix.vecMulVec u v).mulVec x.val) = x.val - (v ⬝ᵥ x.val) • u
      have ht : (Matrix.vecMulVec u v).mulVec x.val = (v ⬝ᵥ x.val) • u := by
        rw [Matrix.vecMulVec_mulVec]
        funext i
        exact mul_comm _ _
      rw [Matrix.sub_mulVec, ht, ← Matrix.mulVecLin_apply, proj x, map_sub, proj x,
        map_smul, Matrix.mulVecLin_apply, he]
    rw [e] at h
    exact h

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
