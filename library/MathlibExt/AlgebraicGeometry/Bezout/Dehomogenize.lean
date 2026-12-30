/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic

/-!
# Dehomogenizing along a linear nonzerodivisor

Let `S = K[X_0, …, X_n]`, let `I` be a homogeneous ideal of `S` and let `ℓ` be a linear form
which is a nonzerodivisor on `S ⧸ I`. If the Hilbert function of `I` is eventually equal to `N`,
then `S ⧸ (I + (ℓ - 1))` is a finite-dimensional `K`-vector space of dimension `N`.
-/

@[expose] public section

open MvPolynomial RingTheory.Sequence IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MathlibExt.AlgebraicGeometry.Bezout

namespace Dehomogenize

variable {K : Type*} [Field K] {σ : Type*}

private theorem homogeneousComponent_eq_decompose (φ : MvPolynomial σ K) (i : ℕ) :
    homogeneousComponent i φ = (DirectSum.decompose (homogeneousSubmodule σ K) φ i : _) :=
  (decomposition.decompose'_apply φ i).symm

/-- Multiplying by a form of degree one shifts homogeneous components by one. -/
private theorem homogeneousComponent_succ_mul {ℓ : MvPolynomial σ K} (hℓ : ℓ.IsHomogeneous 1)
    (b : MvPolynomial σ K) (j : ℕ) :
    homogeneousComponent (j + 1) (ℓ * b) = ℓ * homogeneousComponent j b := by
  rw [homogeneousComponent_eq_decompose, homogeneousComponent_eq_decompose]
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule σ K)
    (b := b) (n := j + 1) hℓ (by omega)
  rwa [Nat.add_sub_cancel] at h

/-- The constant term of a multiple of a form of degree one vanishes. -/
private theorem homogeneousComponent_zero_mul {ℓ : MvPolynomial σ K} (hℓ : ℓ.IsHomogeneous 1)
    (b : MvPolynomial σ K) : homogeneousComponent 0 (ℓ * b) = 0 := by
  rw [homogeneousComponent_eq_decompose]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (𝒜 := homogeneousSubmodule σ K) hℓ
    (by omega)

/-- If `ℓ` is a form of degree one which is a nonzerodivisor modulo a homogeneous ideal `I`,
then a form lying in `I + (ℓ - 1)` already lies in `I`. -/
private theorem mem_of_isHomogeneous_of_mem_sup {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) {ℓ : MvPolynomial σ K}
    (hℓ : ℓ.IsHomogeneous 1) (hreg : IsSMulRegular (MvPolynomial σ K ⧸ I) ℓ)
    {g : MvPolynomial σ K} {t : ℕ} (hg : g.IsHomogeneous t)
    (hmem : g ∈ I ⊔ Ideal.span {ℓ - 1}) : g ∈ I := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hc : ∀ j, homogeneousComponent j y ∈ I := homogeneousComponent_mem_of_mem hI hy
  -- the homogeneous components of `y + b * (ℓ - 1)`
  have h0 : homogeneousComponent 0 (y + b * (ℓ - 1)) =
      homogeneousComponent 0 y - homogeneousComponent 0 b := by
    rw [map_add, mul_sub, mul_one, map_sub, mul_comm, homogeneousComponent_zero_mul hℓ]
    ring
  have hs : ∀ j, homogeneousComponent (j + 1) (y + b * (ℓ - 1)) =
      homogeneousComponent (j + 1) y + ℓ * homogeneousComponent j b -
        homogeneousComponent (j + 1) b := by
    intro j
    rw [map_add, mul_sub, mul_one, map_sub, mul_comm, homogeneousComponent_succ_mul hℓ]
    ring
  have hne : ∀ j, j ≠ t → homogeneousComponent j (y + b * (ℓ - 1)) = 0 := fun j hj => by
    rw [homogeneousComponent_of_mem hg, ite_eq_right hj]
  -- below degree `t` the components of `b` lie in `I`
  have hA : ∀ j, j < t → homogeneousComponent j b ∈ I := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := hne 0 (by omega)
      rw [h0, sub_eq_zero] at this
      exact this ▸ hc 0
    | succ j ih =>
      intro hj
      have := hne (j + 1) (by omega)
      rw [hs, sub_eq_zero] at this
      exact this ▸ I.add_mem (hc _) (I.mul_mem_left ℓ (ih (by omega)))
  -- above degree `t` the components of `b` are congruent to `ℓ ^ k` times the degree-`t` one
  have hB : ∀ k, homogeneousComponent (t + k) b - ℓ ^ k * homogeneousComponent t b ∈ I := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hne (t + k + 1) (by omega)
      rw [hs, sub_eq_zero] at this
      have e : homogeneousComponent (t + (k + 1)) b - ℓ ^ (k + 1) * homogeneousComponent t b =
          homogeneousComponent (t + k + 1) y +
            ℓ * (homogeneousComponent (t + k) b - ℓ ^ k * homogeneousComponent t b) := by
        rw [← add_assoc, ← this]
        ring
      rw [e]
      exact I.add_mem (hc _) (I.mul_mem_left ℓ ih)
  have hbt : homogeneousComponent t b ∈ I := by
    set k := b.totalDegree + 1
    have hk := hB k
    rw [homogeneousComponent_eq_zero (t + k) b (by omega), zero_sub, neg_mem_iff] at hk
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e : ℓ ^ k • Ideal.Quotient.mk I (homogeneousComponent t b) = 0 := by
      rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        Ideal.Quotient.mk_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hk
    exact hreg.pow k (e.trans (smul_zero _).symm)
  rw [← homogeneousComponent_eq_self hg]
  cases t with
  | zero =>
    rw [h0]
    exact I.sub_mem (hc 0) hbt
  | succ s =>
    rw [hs]
    exact I.sub_mem (I.add_mem (hc _) (I.mul_mem_left ℓ (hA s (by omega)))) hbt

end Dehomogenize

/-- **Dehomogenization along a linear nonzerodivisor.** Let $K$ be a field, $I$ a homogeneous ideal
of $S = K[X_0, \dots, X_n]$ and $\ell = a_0 X_0 + \dots + a_n X_n$ a linear form that is a
nonzerodivisor on $S / I$. If the Hilbert function of $I$ equals $N$ in all degrees $t \ge T$, then
$S / (I + (\ell - 1))$ is a finite-dimensional $K$-vector space of dimension $N$. -/
theorem finrank_quotient_sub_one {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (a : Fin (n + 1) → K)
    (hreg : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ I) (linearForm a))
    (N T : ℕ) (hN : ∀ t ≥ T, hilbertFn I t = N) :
    FiniteDimensional K (MvPolynomial (Fin (n + 1)) K ⧸ (I ⊔ Ideal.span {linearForm a - 1})) ∧
    Module.finrank K
      (MvPolynomial (Fin (n + 1)) K ⧸ (I ⊔ Ideal.span {linearForm a - 1})) = N := by
  set ℓ := linearForm a
  have hℓ : ℓ.IsHomogeneous 1 := linearForm_isHomogeneous a
  set J := I ⊔ Ideal.span {ℓ - 1}
  have hIJ : I ≤ J := le_sup_left
  have hℓJ : ℓ - 1 ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hmk : ∀ x, Ideal.Quotient.mk J (ℓ * x) = Ideal.Quotient.mk J x := fun x => by
    rw [Ideal.Quotient.eq, show ℓ * x - x = (ℓ - 1) * x by ring]
    exact J.mul_mem_right x hℓJ
  -- the maps from forms of degree `t` to the quotient
  let Φ : ∀ t : ℕ, homogeneousSubmodule (Fin (n + 1)) K t →ₗ[K] MvPolynomial (Fin (n + 1)) K ⧸ J :=
    fun t => (Ideal.Quotient.mkₐ K J).toLinearMap ∘ₗ (homogeneousSubmodule _ K t).subtype
  have hΦ : ∀ t g, Φ t g = Ideal.Quotient.mk J (g : MvPolynomial (Fin (n + 1)) K) :=
    fun _ _ => rfl
  have hfin : ∀ t, FiniteDimensional K (homogeneousSubmodule (Fin (n + 1)) K t) :=
    fun t => Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ t)
  have hker : ∀ t, LinearMap.ker (Φ t) =
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) K t).subtype (I.restrictScalars K) := by
    intro t
    ext ⟨g, hg⟩
    simp only [LinearMap.mem_ker, hΦ, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem]
    exact ⟨Dehomogenize.mem_of_isHomogeneous_of_mem_sup hI hℓ hreg hg, fun h => hIJ h⟩
  have hrank : ∀ t, Module.finrank K (LinearMap.range (Φ t)) = hilbertFn I t := fun t =>
    ((LinearMap.quotKerEquivRange (Φ t)).symm.trans
      (Submodule.quotEquivOfEq _ _ (hker t))).finrank_eq
  -- the images increase with the degree
  have hmono : Monotone fun t => LinearMap.range (Φ t) := by
    refine monotone_nat_of_le_succ fun t => ?_
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    refine ⟨⟨ℓ * g, ?_⟩, ?_⟩
    · have := hℓ.mul hg
      rwa [add_comm 1 t] at this
    · simp only [hΦ, hmk]
  -- every element is the image of a form of large degree
  have hall : ∀ f : MvPolynomial (Fin (n + 1)) K, ∀ t, f.totalDegree ≤ t →
      Ideal.Quotient.mk J f ∈ LinearMap.range (Φ t) := by
    intro f t ht
    rw [← sum_homogeneousComponent f, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjt : j ≤ t := by
      rw [Finset.mem_range] at hj
      omega
    exact hmono hjt ⟨⟨_, homogeneousComponent_mem j f⟩, rfl⟩
  -- the images stabilize from degree `T` on
  have hstab : ∀ t, T ≤ t → LinearMap.range (Φ t) = LinearMap.range (Φ T) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      symm
      refine Submodule.eq_of_le_of_finrank_eq (hmono (Nat.le_succ t)) ?_
      rw [hrank, hrank, hN t ht, hN (t + 1) (by omega)]
  have hsurj : Function.Surjective (Φ T) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro x -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hstab (max T f.totalDegree) (le_max_left _ _)]
    exact hall f _ (le_max_right _ _)
  refine ⟨Module.Finite.of_surjective (Φ T) hsurj, ?_⟩
  rw [← (LinearMap.quotKerEquivOfSurjective (Φ T) hsurj).finrank_eq,
    (Submodule.quotEquivOfEq _ _ (hker T)).finrank_eq]
  exact hN T le_rfl

end MathlibExt.AlgebraicGeometry.Bezout
