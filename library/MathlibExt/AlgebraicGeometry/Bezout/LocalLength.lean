/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic

/-!
# Dimension of a finite-dimensional quotient as a sum of local lengths

Let `K` be an algebraically closed field and `J` an ideal of `S = K[X_0, ..., X_{m-1}]` such that
`S ⧸ J` is finite-dimensional over `K`. We show that the zero set `V(J) ⊆ K^m` is finite and that
`dim_K (S ⧸ J)` is the sum over `v ∈ V(J)` of the lengths of `O_v ⧸ J O_v` over the local ring
`O_v` of affine space at `v`.
-/

@[expose] public section

open MvPolynomial RingTheory.Sequence IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MathlibExt.AlgebraicGeometry.Bezout

/-! ### Helper lemmas -/

namespace LocalLength

variable {K : Type*} [Field K] {m : ℕ}

/-- A point is determined by its maximal ideal. -/
private theorem eq_of_pointIdeal_eq {v w : Fin m → K} (h : pointIdeal v = pointIdeal w) :
    v = w := by
  funext i
  have hv : X i - C (v i) ∈ pointIdeal v := by simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker] at hv
  simpa [sub_eq_zero, eq_comm] using hv

/-- The residue field of the local ring at a point is `K`: the map from the residue field of `K`
is surjective. -/
private theorem algebraMap_residueField_surjective (x : Fin m → K) :
    Function.Surjective (algebraMap (ResidueField K) (ResidueField (localRingAt x))) := by
  intro y
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pointIdeal x).primeCompl z
  have hs : eval x (s : MvPolynomial (Fin m) K) ≠ 0 := s.2
  refine ⟨residue K (eval x f / eval x s), ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue, eq_comm, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K) (localRingAt x),
    MvPolynomial.algebraMap_eq]
  have : IsLocalization.mk' (localRingAt x) f s -
      algebraMap (MvPolynomial (Fin m) K) (localRingAt x) (C (eval x f / eval x s)) =
      IsLocalization.mk' (localRingAt x)
        (f - C (eval x f / eval x s) * (s : MvPolynomial (Fin m) K)) s := by
    rw [IsLocalization.eq_mk'_iff_mul_eq, sub_mul, IsLocalization.mk'_spec, map_sub, map_mul]
  rw [this, IsLocalization.AtPrime.mk'_mem_maximal_iff (localRingAt x) (pointIdeal x),
    RingHom.mem_ker]
  simp only [map_sub, map_mul, eval_C]
  field_simp
  ring

/-- The residue field of the local ring at a point has length one over the residue field
of `K`. -/
private theorem length_residueField (x : Fin m → K) :
    Module.length (ResidueField K) (ResidueField (localRingAt x)) = 1 := by
  let e : ResidueField K ≃ₗ[ResidueField K] ResidueField (localRingAt x) :=
    LinearEquiv.ofBijective (Algebra.linearMap _ _)
      ⟨(algebraMap (ResidueField K) (ResidueField (localRingAt x))).injective,
        algebraMap_residueField_surjective x⟩
  rw [← e.length_eq, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

variable (J : Ideal (MvPolynomial (Fin m) K))

/-- The length of `O_x ⧸ J O_x` over `O_x` is its dimension over `K`. -/
private theorem length_eq_finrank (x : Fin m → K)
    [Module.Finite K
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x)))] :
    Module.length (localRingAt x)
        (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) =
      Module.finrank K
        (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) := by
  have h := IsLocalRing.length_restrictScalars K (localRingAt x)
    (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x)))
  rw [length_residueField, mul_one, Module.length_eq_finrank] at h
  exact h.symm

/-- The scalar tower `K → S ⧸ J → O_x ⧸ J O_x`. -/
private instance isScalarTower_quotient (x : Fin m → K) :
    IsScalarTower K (MvPolynomial (Fin m) K ⧸ J)
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := MvPolynomial (Fin m) K ⧸ J)
    (A := localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x)))
    fun _ => rfl

/-- If the prime `𝔪` of `S ⧸ J` pulls back to the ideal of the point `x`, then `O_x ⧸ J O_x` is
the localization of `S ⧸ J` at `𝔪`. -/
private theorem isLocalization_quotient (x : Fin m → K) (𝔪 : Ideal (MvPolynomial (Fin m) K ⧸ J))
    [𝔪.IsPrime] (h : 𝔪.comap (Ideal.Quotient.mk J) = pointIdeal x) :
    IsLocalization 𝔪.primeCompl
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) := by
  have e : Algebra.algebraMapSubmonoid (MvPolynomial (Fin m) K ⧸ J)
      (pointIdeal x).primeCompl = 𝔪.primeCompl := by
    ext a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · rintro ⟨t, ht, hts⟩
      change Ideal.Quotient.mk J s ∉ 𝔪
      rw [← hts]
      intro hmem
      exact ht (h ▸ hmem)
    · intro hs
      exact ⟨s, fun hs' => hs (by rw [← h] at hs'; exact hs'), rfl⟩
  rw [← e]
  infer_instance

/-- If the prime `𝔪` of the Artinian ring `S ⧸ J` pulls back to the ideal of the point `x`, then
`O_x ⧸ J O_x` is finite-dimensional and has the same dimension as `(S ⧸ J)_𝔪`. -/
private theorem finrank_localization_eq [Module.Finite K (MvPolynomial (Fin m) K ⧸ J)]
    [IsArtinianRing (MvPolynomial (Fin m) K ⧸ J)]
    (x : Fin m → K) (𝔪 : Ideal (MvPolynomial (Fin m) K ⧸ J))
    [𝔪.IsPrime] (h : 𝔪.comap (Ideal.Quotient.mk J) = pointIdeal x) :
    Module.Finite K
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) ∧
    Module.finrank K (Localization.AtPrime 𝔪) = Module.finrank K
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) := by
  have := isLocalization_quotient J x 𝔪 h
  have : Module.Finite (MvPolynomial (Fin m) K ⧸ J)
      (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _)
      (IsArtinianRing.localization_surjective 𝔪.primeCompl
        (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x))))
  refine ⟨Module.Finite.trans (MvPolynomial (Fin m) K ⧸ J) _, ?_⟩
  exact ((IsLocalization.algEquiv 𝔪.primeCompl (Localization.AtPrime 𝔪)
    (localRingAt x ⧸ J.map (algebraMap (MvPolynomial (Fin m) K) (localRingAt x)))).restrictScalars
      K).toLinearEquiv.finrank_eq

/-- The dimension of a finite-dimensional commutative algebra is the sum of the dimensions of its
localizations at its maximal ideals. -/
private theorem finrank_eq_sum_finrank_localization (A : Type*) [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsArtinianRing A] [Fintype (MaximalSpectrum A)] :
    Module.finrank K A =
      ∑ 𝔪 : MaximalSpectrum A, Module.finrank K (Localization.AtPrime 𝔪.asIdeal) := by
  have hfin (𝔪 : MaximalSpectrum A) : Module.Finite K (Localization.AtPrime 𝔪.asIdeal) :=
    have : Module.Finite A (Localization.AtPrime 𝔪.asIdeal) :=
      Module.Finite.of_surjective (Algebra.linearMap A _)
        (IsArtinianRing.localization_surjective 𝔪.asIdeal.primeCompl _)
    Module.Finite.trans A _
  rw [← Module.finrank_pi_fintype K]
  exact ((MaximalSpectrum.toPiLocalizationEquiv A).restrictScalars K).toLinearEquiv.finrank_eq

end LocalLength

/-- **Dimension of a zero-dimensional quotient as a sum of local lengths.** Let $K$ be an
algebraically closed field and $J$ an ideal of $S = K[X_0, \dots, X_{m-1}]$ such that $S / J$ is
finite-dimensional over $K$. Then the zero set $V(J) \subseteq K^m$ is finite and
$\dim_K S / J = \sum_{v \in V(J)} \ell_{\mathcal{O}_v}(\mathcal{O}_v / J \mathcal{O}_v)$, where
$\mathcal{O}_v$ is the local ring of $K^m$ at $v$ and $\ell$ denotes length. -/
theorem finrank_eq_finsum_length {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) K))
    [FiniteDimensional K (MvPolynomial (Fin m) K ⧸ J)] :
    {v : Fin m → K | ∀ g ∈ J, eval v g = 0}.Finite ∧
    ((Module.finrank K (MvPolynomial (Fin m) K ⧸ J) : ℕ) : ℕ∞) =
      ∑ᶠ v ∈ {v : Fin m → K | ∀ g ∈ J, eval v g = 0},
        Module.length (localRingAt v)
          (localRingAt v ⧸
            J.map (algebraMap (MvPolynomial (Fin m) K)
              (localRingAt v))) := by
  classical
  set V := {v : Fin m → K | ∀ g ∈ J, eval v g = 0}
  have : IsArtinianRing (MvPolynomial (Fin m) K ⧸ J) := IsArtinianRing.of_finite K _
  have hle : ∀ v ∈ V, J ≤ pointIdeal v := fun v hv g hg => (RingHom.mem_ker).mpr (hv g hg)
  let φ : V → MaximalSpectrum (MvPolynomial (Fin m) K ⧸ J) := fun v =>
    ⟨(pointIdeal v.1).map (Ideal.Quotient.mk J),
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hle v.1 v.2)⟩
  have hφc (v : V) : (φ v).asIdeal.comap (Ideal.Quotient.mk J) = pointIdeal v.1 := by
    change ((pointIdeal v.1).map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = _
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_of_le_left (hle v.1 v.2)]
  have hφ : Function.Bijective φ := by
    refine ⟨fun v w hvw => Subtype.ext (LocalLength.eq_of_pointIdeal_eq ?_), fun 𝔪 => ?_⟩
    · rw [← hφc v, ← hφc w, hvw]
    · have hmax : (𝔪.asIdeal.comap (Ideal.Quotient.mk J)).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hmax
      have hx' : 𝔪.asIdeal.comap (Ideal.Quotient.mk J) = pointIdeal x := by
        rw [hx]
        ext p
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, ← coe_aeval_eq_eval]
        rfl
      have hxV : x ∈ V := fun g hg => by
        have hg' : g ∈ 𝔪.asIdeal.comap (Ideal.Quotient.mk J) := by
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hg]
          exact zero_mem _
        rw [hx'] at hg'
        exact hg'
      refine ⟨⟨x, hxV⟩, MaximalSpectrum.ext ?_⟩
      change (pointIdeal x).map (Ideal.Quotient.mk J) = 𝔪.asIdeal
      rw [← hx', Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hfinV : V.Finite := Set.finite_coe_iff.mp (Finite.of_injective φ hφ.1)
  refine ⟨hfinV, ?_⟩
  let := Fintype.ofFinite (MaximalSpectrum (MvPolynomial (Fin m) K ⧸ J))
  let := hfinV.fintype
  rw [LocalLength.finrank_eq_sum_finrank_localization (K := K), ← hφ.sum_comp,
    ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (φ v).isMaximal.isPrime
  obtain ⟨_, heq⟩ := LocalLength.finrank_localization_eq J v.1 (φ v).asIdeal (hφc v)
  rw [heq, LocalLength.length_eq_finrank]

end MathlibExt.AlgebraicGeometry.Bezout
