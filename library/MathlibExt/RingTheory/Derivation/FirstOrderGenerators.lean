/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Derivation.ConormalCoordinates

/-!
# Lifting a basis from a square-zero extension

In a Noetherian local ring, generators of a proper ideal modulo its square
generate the ideal by Nakayama. For a quotient between formally smooth
algebras over a characteristic-zero field with Noetherian local source and
nontrivial target, a finite basis of a free module on the first neighborhood
that reduces to a basis of the conormal module thus yields weakly regular
generators.
-/

@[expose] public noncomputable section

open Function

namespace Derivation

variable {A B D L ι : Type*} [CommRing A] [CommRing B] [CommRing D]
  [AddCommGroup L] [Module D L]

/-- For composable ring maps with first map surjective and its
kernel equal to the square of the composite kernel, the second
kernel has square zero. Use `Ideal.map_comap_of_surjective` and
`RingHom.map_ker`. -/
theorem _root_.RingHom.ker_sq_of_ker_eq_sq (p : A →+* D) (q : D →+* B) (hp : Surjective p)
    (hs : RingHom.ker p = RingHom.ker (q.comp p) ^ 2) : RingHom.ker q ^ 2 = ⊥ := by
  have hm : Ideal.map p (RingHom.ker (q.comp p)) = RingHom.ker q :=
    Ideal.map_comap_of_surjective p hp (RingHom.ker q)
  rw [← hm, ← Ideal.map_pow, ← hs, RingHom.map_ker]

/-- Suppose a surjection from a Noetherian local ring kills exactly
the square of a proper ideal. If the image of a family generates the
image ideal, the original family generates the ideal, provided it
lies in the ideal. Use `Submodule.le_of_le_smul_of_le_jacobson`. -/
theorem span_eq_of_map_sq [IsNoetherianRing A] [IsLocalRing A] (f : A →+* D)
    (hf : Surjective f) (I : Ideal A) (hp : I ≠ ⊤) (hs : RingHom.ker f = I ^ 2)
    (v : ι → A) (hv : ∀ i, v i ∈ I)
    (hm : Ideal.map f I ≤ Ideal.span (Set.range fun i => f (v i))) :
    Ideal.span (Set.range v) = I := by
  refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr hv)) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian I)
    (show I ≤ Ring.jacobson A by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact IsLocalRing.le_maximalIdeal hp)
  rw [smul_eq_mul, ← sq, ← hs, ← Ideal.comap_map_of_surjective' f hf,
    ← Ideal.map_le_iff_le_comap, Ideal.map_span, ← Set.range_comp]
  exact hm

variable (g : D →+* B) (l : L →ₗ[D] RingHom.ker g) (b : Module.Basis ι D L)

/-- A surjection to an ideal maps a basis to ideal generators.
This is `Submodule.map_span` for the composite with the inclusion. -/
theorem span_basis_image (hl : Surjective l) :
    Ideal.span (Set.range fun i => (l (b i) : D)) = RingHom.ker g := by
  let q := (RingHom.ker g).subtype.comp l
  change Submodule.span D (Set.range (q ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  unfold q
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hl,
    Submodule.map_top, Submodule.range_subtype]

/-- If a surjection from a free module to a quotient kernel has
kernel contained in the multiples by that ideal, the basis coordinates
descend to quotient-valued coordinates on the ideal. -/
theorem dual_of_basis [DecidableEq ι] (hl : Surjective l)
    (hk : LinearMap.ker l ≤ RingHom.ker g • (⊤ : Submodule D L)) :
    ∃ c : ι → RingHom.ker g →+ B, (∀ i (d : D) z, c i (d • z) = g d * c i z) ∧
      ∀ i j, c i (l (b j)) = if i = j then 1 else 0 := by
  let := g.toAlgebra
  let w (i : ι) := (Algebra.linearMap D B).comp (b.coord i)
  have hw (i : ι) : LinearMap.ker l ≤ LinearMap.ker (w i) := by
    refine hk.trans (Submodule.smul_le.mpr ?_)
    intro a ha x _
    rw [LinearMap.mem_ker, _root_.map_smul]
    change g a * _ = 0
    rw [RingHom.mem_ker.mp ha, zero_mul]
  let c (i : ι) : RingHom.ker g →ₗ[D] B := LinearMap.liftOfSurjective hl ⟨w i, hw i⟩
  refine ⟨fun i => (c i).toAddMonoidHom, fun i d z => _root_.map_smul (c i) d z, ?_⟩
  intro i j
  change c i (l (b j)) = _
  dsimp [c]
  rw [LinearMap.equivOfSurjective_apply]
  change g (b.coord i (b j)) = _
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

/-- Let a quotient of formally smooth algebras over a field of
characteristic zero have Noetherian local source and nontrivial
target. On its first neighborhood, let a finite free module map
onto the reduction ideal with kernel contained in its multiples
by that ideal. Lifts of the images of a basis generate the original
kernel and are weakly regular in every injective order. -/
theorem regular_lifts {k : Type*} [Field k] [CharZero k] [Algebra k A] [Algebra k D]
    [Algebra k B] [IsLocalRing A] [IsNoetherianRing A] [Nontrivial B]
    [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]
    (p : A →ₐ[k] D) (q : D →ₐ[k] B) (hp : Surjective p) (hq : Surjective q)
    (hs : RingHom.ker p = RingHom.ker (q.comp p) ^ 2)
    [Finite ι] (l : L →ₗ[D] RingHom.ker q) (b : Module.Basis ι D L)
    (hl : Surjective l) (hk : LinearMap.ker l ≤ RingHom.ker q • (⊤ : Submodule D L))
    (v : ι → A) (hv : ∀ i, p (v i) = l (b i)) :
    Ideal.span (Set.range v) = RingHom.ker (q.comp p) ∧
    ∀ {n : ℕ} (e : Fin n → ι), Injective e →
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn fun j => v (e j)) := by
  classical
  let I := RingHom.ker (q.comp p)
  have hv' (i : ι) : q (p (v i)) = 0 := by
    rw [hv]
    exact (l (b i)).property
  have hm : Ideal.map p.toRingHom I = RingHom.ker q := by
    change Ideal.map p.toRingHom (Ideal.comap p.toRingHom (RingHom.ker q)) = _
    exact Ideal.map_comap_of_surjective p.toRingHom hp _
  constructor
  · refine span_eq_of_map_sq p.toRingHom hp I (RingHom.ker_ne_top _) hs v hv' ?_
    change Ideal.map p.toRingHom I ≤ Ideal.span (Set.range fun i => p (v i))
    simp_rw [hv]
    rw [hm]
    exact (span_basis_image q.toRingHom l b hl).ge
  · have hn : IsNilpotent (RingHom.ker q) :=
      ⟨2, RingHom.ker_sq_of_ker_eq_sq p.toRingHom q.toRingHom hp hs⟩
    obtain ⟨c, hc, hd⟩ := dual_of_basis q.toRingHom l b hl hk
    intro n e he
    refine isWeaklyRegular_of_coordinates p q v hp hq hn hv' c hc (fun i j => ?_) e he
    exact (congrArg (c i) (Subtype.ext (hv j))).trans (hd i j)

end Derivation
