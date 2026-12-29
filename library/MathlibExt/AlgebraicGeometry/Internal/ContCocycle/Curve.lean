/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Filtration
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.FieldExtension

/-!
# Cocycles on families of curves

Let `K` be a field containing a primitive `n`-th root of unity, with `n` invertible in `K`, and `Z`
a scheme over a noetherian local `K`-algebra `A` that is covered by two affine charts, with
finiteness conditions that hold for constant families of proper curves, and has only the functions
coming from `A`. A cocycle with values in `ℤ/n` on `Z` that is a coboundary on the closed fibre and
along a section is a coboundary (`isCoboundary_of_twoCharts`).
-/

section Lift

namespace AlgebraicGeometry.ContCocycle

-- An invertible module `L` over `R` inside an `R`-algebra `D`, with its dual `M`: the products of
-- `L` and `M` and the `n`-th powers of the elements of `L` lie in `R`, and `1` is a sum of products
-- of elements of `L` and `M`. Moreover, every ideal of `R` is the inverse image of the ideal it
-- generates in `D`.
private structure TwistedLine (n : ℕ) (R D : Type*) [CommRing R] [CommRing D] [Algebra R D] where
  -- The module.
  L : Submodule R D
  -- The dual module.
  M : Submodule R D
  mul_mem : ∀ f ∈ L, ∀ g ∈ M, ∃ r, algebraMap R D r = f * g
  pow_mem : ∀ f ∈ L, ∃ r, algebraMap R D r = f ^ n
  exists_family : ∃ (m : ℕ) (f g : Fin m → D), (∀ i, f i ∈ L) ∧ (∀ i, g i ∈ M) ∧
    ∑ i, f i * g i = 1
  comap_map : ∀ J : Ideal R, (J.map (algebraMap R D)).comap (algebraMap R D) = J

namespace TwistedLine

section Root

variable {R : Type*} [CommRing R]

-- Newton approximation for `n`-th roots of elements congruent to `1`, `n` invertible.
private lemma exists_pow_mul_sub_mem (J : Ideal R) {n : ℕ} (hn : IsUnit (n : R)) {a v : R}
    (hv : IsUnit v) (hav : a - v ∈ J) (k : ℕ) :
    ∃ w : R, w - 1 ∈ J ∧ w ^ n * a - v ∈ J ^ (k + 1) := by
  induction k with
  | zero => exact ⟨1, by simp, by simpa using hav⟩
  | succ k ih =>
    obtain ⟨w, hw, hwk⟩ := ih
    obtain ⟨c, hc⟩ := (hn.mul hv).exists_left_inv
    set e := w ^ n * a - v with he
    refine ⟨w - c * e, ?_, ?_⟩
    · have : c * e ∈ J := Ideal.mul_mem_left _ _ (Ideal.pow_le_self (Nat.succ_ne_zero k) hwk)
      rw [show w - c * e - 1 = (w - 1) - c * e by ring]
      exact J.sub_mem hw this
    · obtain ⟨K, hK⟩ := Polynomial.powAddExpansion w (-(c * e)) n
      have h1 : (w - c * e) ^ n * a - v =
          e * (1 - n * w ^ (n - 1) * a * c) + e * e * (K * c ^ 2 * a) := by
        rw [sub_eq_add_neg w, hK, he]
        ring
      have h2 : (w : R) ^ (n - 1) - 1 ∈ J := by
        have := (Ideal.Quotient.eq (I := J)).2 hw
        rw [← Ideal.Quotient.eq, map_pow, this, map_one, one_pow]
      have h3 : 1 - n * w ^ (n - 1) * a * c ∈ J := by
        rw [← Ideal.Quotient.eq, map_one, map_mul, map_mul, map_mul, (Ideal.Quotient.eq).2 h2,
          (Ideal.Quotient.eq).2 hav, ← map_mul, ← map_mul, ← map_mul,
          ← map_one (Ideal.Quotient.mk J)]
        congr 1
        linear_combination -hc
      rw [h1, pow_succ]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul hwk h3) (Ideal.mul_mem_right _ _ ?_)
      exact Ideal.mul_mem_mul hwk (Ideal.pow_le_self (Nat.succ_ne_zero k) hwk)

-- Two elements that agree modulo `J` and whose `n`-th powers agree with a unit modulo a power of
-- `J` agree modulo that power.
private lemma sub_mem_pow_of_pow_sub_mem (J : Ideal R) {n : ℕ} (hn : IsUnit (n : R)) {y z v : R}
    (hv : IsUnit v) (hyz : y - z ∈ J) (k : ℕ) (hy : y ^ n - v ∈ J ^ (k + 1))
    (hz : z ^ n - v ∈ J ^ (k + 1)) : y - z ∈ J ^ (k + 1) := by
  obtain rfl | hn0 := Nat.eq_zero_or_pos n
  · have : Subsingleton R := by
      rw [Nat.cast_zero, isUnit_zero_iff] at hn
      exact subsingleton_of_zero_eq_one hn
    rw [Subsingleton.elim (y - z) 0]
    exact Ideal.zero_mem _
  suffices H : ∀ j ≤ k, y - z ∈ J ^ (j + 1) from H k le_rfl
  intro j
  induction j with
  | zero => intro _; simpa using hyz
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have h1 : (y - z) * (n * v) ∈ J ^ (j + 1 + 1) := by
      have e1 : (y - z) * ∑ i ∈ Finset.range n, y ^ i * z ^ (n - 1 - i) = y ^ n - z ^ n := by
        rw [mul_comm]; exact (Commute.all y z).geom_sum₂_mul n
      have e2 : ∑ i ∈ Finset.range n, y ^ i * z ^ (n - 1 - i) - n * z ^ (n - 1) ∈ J := by
        rw [← Ideal.Quotient.eq, map_sum]
        have : ∀ i ∈ Finset.range n, Ideal.Quotient.mk J (y ^ i * z ^ (n - 1 - i)) =
            Ideal.Quotient.mk J (z ^ (n - 1)) := by
          intro i hi
          rw [map_mul, map_pow, (Ideal.Quotient.eq).2 hyz, ← map_pow, ← map_mul, ← pow_add]
          congr 2
          have := Finset.mem_range.1 hi
          omega
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, map_mul, map_natCast,
          nsmul_eq_mul]
      have e3 : (y - z) * (n * z ^ (n - 1)) ∈ J ^ (j + 1 + 1) := by
        have : (y - z) * (n * z ^ (n - 1)) = (y ^ n - v) - (z ^ n - v) -
            (y - z) * (∑ i ∈ Finset.range n, y ^ i * z ^ (n - 1 - i) - n * z ^ (n - 1)) := by
          linear_combination e1
        rw [this]
        refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) hy)
          (Ideal.pow_le_pow_right (by omega) hz)) ?_
        rw [pow_succ]
        exact Ideal.mul_mem_mul h e2
      have e4 : (y - z) * (n * v) =
          (y - z) * (n * z ^ (n - 1)) * z - n * (y - z) * (z ^ n - v) := by
        have : z ^ n = z ^ (n - 1) * z := (pow_sub_one_mul hn0.ne' z).symm
        rw [this]; ring
      rw [e4]
      refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ e3) (Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (by omega) hz))
    obtain ⟨c, hc⟩ := (hn.mul hv).exists_right_inv
    have : y - z = (y - z) * (n * v) * c := by rw [mul_assoc, hc, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ h1

end Root

section ArtinRees

variable {A E : Type*} [CommRing A] [IsNoetherianRing A] [AddCommGroup E] [Module A E]

-- Artin–Rees for a submodule whose cokernel is finitely generated.
private lemma exists_smul_sup_inf_le (I : Ideal A) (N M : Submodule A E) (hM : M.FG) :
    ∃ c : ℕ, ∀ k, I ^ (k + c) • (N ⊔ M) ⊓ N ≤ I ^ k • N := by
  have : Module.Finite A M := Module.Finite.iff_fg.2 hM
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (N.comap M.subtype)
  refine ⟨c, fun k z hz ↦ ?_⟩
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
  rw [Submodule.smul_sup] at hz1
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz1
  have haN : a ∈ N := Submodule.smul_le_right ha
  have hbN : b ∈ N := by simpa using N.sub_mem hz2 haN
  have hbM : b ∈ M := Submodule.smul_le_right hb
  have hb' : (⟨b, hbM⟩ : M) ∈ I ^ (k + c) • (⊤ : Submodule A M) ⊓ N.comap M.subtype := by
    refine Submodule.mem_inf.2 ⟨?_, hbN⟩
    have : Submodule.map M.subtype (I ^ (k + c) • (⊤ : Submodule A M)) = I ^ (k + c) • M := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rw [← this] at hb
    obtain ⟨y, hy, hyb⟩ := hb
    rwa [show (⟨b, hbM⟩ : M) = y from Subtype.ext hyb.symm]
  rw [hc _ (Nat.le_add_left _ _), Nat.add_sub_cancel] at hb'
  refine Submodule.add_mem _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) ha) ?_
  have := Submodule.mem_map_of_mem (f := M.subtype) (Submodule.smul_mono le_rfl inf_le_right hb')
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl (Submodule.map_comap_le _ _) this

end ArtinRees

section TwoCharts

variable {A R₁ R₂ R₃ D₁ D₂ D₃ : Type*} [CommRing A] [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [CommRing D₁] [CommRing D₂] [CommRing D₃] [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
  [Algebra A D₁] [Algebra A D₂] [Algebra A D₃] [Algebra R₁ D₁] [Algebra R₂ D₂] [Algebra R₃ D₃]
  [IsScalarTower A R₁ D₁] [IsScalarTower A R₂ D₂] [IsScalarTower A R₃ D₃]
  {ρ₁ : R₁ →ₐ[A] R₃} {ρ₂ : R₂ →ₐ[A] R₃} {σ₁ : D₁ →ₐ[A] D₃} {σ₂ : D₂ →ₐ[A] D₃}
  {n : ℕ} {T₁ : TwistedLine n R₁ D₁} {T₂ : TwistedLine n R₂ D₂} {T₃ : TwistedLine n R₃ D₃}

omit [IsScalarTower A R₁ D₁] [IsScalarTower A R₃ D₃] in
-- An element of the overlap line, multiplied by a power of the coordinate, comes from the chart.
private lemma exists_pow_mul_eq {x₁ : R₁}
    (hσ : ∀ r, σ₁ (algebraMap R₁ D₁ r) = algebraMap R₃ D₃ (ρ₁ r)) (hM : ∀ g ∈ T₁.M, σ₁ g ∈ T₃.M)
    (hloc : ∀ r : R₃, ∃ (m : ℕ) (a : R₁), ρ₁ a = ρ₁ x₁ ^ m * r) {e : D₃} (he : e ∈ T₃.L) :
    ∃ (m : ℕ), ∃ f ∈ T₁.L, σ₁ f = algebraMap R₃ D₃ (ρ₁ x₁) ^ m * e := by
  obtain ⟨N, f, g, hf, hg, hfg⟩ := T₁.exists_family
  have h1 : ∀ i, ∃ r : R₃, algebraMap R₃ D₃ r = e * σ₁ (g i) :=
    fun i ↦ T₃.mul_mem _ he _ (hM _ (hg i))
  choose r hr using h1
  choose m a ha using fun i ↦ hloc (r i)
  refine ⟨∑ i, m i, ∑ i, (x₁ ^ (∑ j ∈ Finset.univ.erase i, m j) * a i) • f i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hf i), ?_⟩
  have h2 : e = ∑ i, algebraMap R₃ D₃ (r i) * σ₁ (f i) := by
    calc e = e * σ₁ (∑ i, f i * g i) := by rw [hfg, map_one, mul_one]
      _ = _ := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hr, map_mul]
        ring
  rw [map_sum]
  conv_rhs => rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, hσ, map_mul, ha, map_pow,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), pow_add]
  simp only [map_mul, map_pow]
  ring

variable (σ₁ σ₂ T₁ T₂) in
-- The `A`-module generated by the two chart lines in the overlap.
private def chartSum : Submodule A D₃ :=
  (T₁.L.restrictScalars A).map σ₁.toLinearMap ⊔ (T₂.L.restrictScalars A).map σ₂.toLinearMap

private lemma left_mem_chartSum {f : D₁} (hf : f ∈ T₁.L) : σ₁ f ∈ chartSum σ₁ σ₂ T₁ T₂ :=
  Submodule.mem_sup_left ⟨f, hf, rfl⟩

private lemma right_mem_chartSum {f : D₂} (hf : f ∈ T₂.L) : σ₂ f ∈ chartSum σ₁ σ₂ T₁ T₂ :=
  Submodule.mem_sup_right ⟨f, hf, rfl⟩

-- The first cohomology of the line glued from two charts, each finite over a polynomial ring in the
-- coordinate or its inverse, is finitely generated.
private lemma exists_fg_sup {x₁ : R₁} {x₂ : R₂} (hx : ρ₁ x₁ * ρ₂ x₂ = 1)
    (hσ₁ : ∀ r, σ₁ (algebraMap R₁ D₁ r) = algebraMap R₃ D₃ (ρ₁ r))
    (hσ₂ : ∀ r, σ₂ (algebraMap R₂ D₂ r) = algebraMap R₃ D₃ (ρ₂ r))
    (hL₁ : ∀ f ∈ T₁.L, σ₁ f ∈ T₃.L) (hM₁ : ∀ g ∈ T₁.M, σ₁ g ∈ T₃.M)
    (hM₂ : ∀ g ∈ T₂.M, σ₂ g ∈ T₃.M)
    (hloc₁ : ∀ r : R₃, ∃ (m : ℕ) (a : R₁), ρ₁ a = ρ₁ x₁ ^ m * r)
    (hloc₂ : ∀ r : R₃, ∃ (m : ℕ) (a : R₂), ρ₂ a = ρ₂ x₂ ^ m * r)
    (S : Finset R₁)
    (hS : ∀ r : R₁, r ∈ Submodule.span A {y | ∃ i : ℕ, ∃ s ∈ S, y = x₁ ^ i * s}) :
    ∃ M : Submodule A D₃, M.FG ∧ T₃.L.restrictScalars A ≤ chartSum σ₁ σ₂ T₁ T₂ ⊔ M := by
  classical
  set ξ := algebraMap R₃ D₃ (ρ₁ x₁) with hξ
  set η := algebraMap R₃ D₃ (ρ₂ x₂) with hη
  have hξη : ξ * η = 1 := by rw [hξ, hη, ← map_mul, hx, map_one]
  obtain ⟨N, f, g, hf, hg, hfg⟩ := T₁.exists_family
  let p : S × Fin N → D₁ := fun y ↦ (y.1 : R₁) • f y.2
  have hp : ∀ y, p y ∈ T₁.L := fun y ↦ T₁.L.smul_mem _ (hf _)
  choose M q hq hqp using fun y ↦ exists_pow_mul_eq (T₁ := T₂) hσ₂ hM₂ hloc₂ (hL₁ _ (hp y))
  let G : Finset D₃ := Finset.univ.biUnion fun y : S × Fin N ↦
    (Finset.range (M y)).image fun l ↦ η ^ l * σ₁ (p y)
  refine ⟨Submodule.span A G, ⟨G, rfl⟩, fun e he ↦ ?_⟩
  have key : ∀ (m j : ℕ) (y : S × Fin N), η ^ m * (ξ ^ j * σ₁ (p y)) ∈
      chartSum σ₁ σ₂ T₁ T₂ ⊔ Submodule.span A (G : Set D₃) := by
    intro m j y
    rcases le_or_gt m j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have : η ^ m * (ξ ^ (m + d) * σ₁ (p y)) = σ₁ (x₁ ^ d • p y) := by
        rw [Algebra.smul_def, map_mul, hσ₁, map_pow, map_pow, pow_add]
        calc η ^ m * (ξ ^ m * ξ ^ d * σ₁ (p y)) = (ξ * η) ^ m * (ξ ^ d * σ₁ (p y)) := by ring
          _ = _ := by rw [hξη, one_pow, one_mul]
      rw [this]
      exact Submodule.mem_sup_left (left_mem_chartSum (T₁.L.smul_mem _ (hp y)))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h1 : η ^ (j + d + 1) * (ξ ^ j * σ₁ (p y)) = η ^ (d + 1) * σ₁ (p y) := by
        calc η ^ (j + d + 1) * (ξ ^ j * σ₁ (p y))
            = (ξ * η) ^ j * (η ^ (d + 1) * σ₁ (p y)) := by ring
          _ = _ := by rw [hξη, one_pow, one_mul]
      rw [h1]
      rcases lt_or_ge (d + 1) (M y) with h2 | h2
      · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _,
          Finset.mem_image.2 ⟨d + 1, Finset.mem_range.2 h2, rfl⟩⟩)
      · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h2
        have : η ^ (d + 1) * σ₁ (p y) = σ₂ (x₂ ^ l • q y) := by
          rw [Algebra.smul_def, map_mul, hσ₂, map_pow, map_pow, hqp, hl, pow_add]
          ring
        rw [this]
        exact Submodule.mem_sup_left (right_mem_chartSum (T₂.L.smul_mem _ (hq y)))
  obtain ⟨m, a, ha, hae⟩ := exists_pow_mul_eq (T₁ := T₁) hσ₁ hM₁ hloc₁ he
  have he' : e = η ^ m * σ₁ a := by
    rw [hae, ← mul_assoc, ← mul_pow, mul_comm η, hξη, one_pow, one_mul]
  have ha' : a ∈ Submodule.span A {z | ∃ (j : ℕ) (y : S × Fin N), z = x₁ ^ j • p y} := by
    have h1 : ∀ i, ∃ r : R₁, algebraMap R₁ D₁ r = a * g i := fun i ↦ T₁.mul_mem _ ha _ (hg i)
    choose r hr using h1
    have h2 : a = ∑ i, r i • f i := by
      calc a = a * ∑ i, f i * g i := by rw [hfg, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, hr]
          ring
    rw [h2]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h3 : r i ∈ Submodule.comap
        (((LinearMap.toSpanSingleton R₁ D₁ (f i)).restrictScalars A))
        (Submodule.span A {z | ∃ (j : ℕ) (y : S × Fin N), z = x₁ ^ j • p y}) := by
      refine (Submodule.span_le.2 ?_) (hS (r i))
      rintro _ ⟨j, s, hs, rfl⟩
      refine Submodule.subset_span ⟨j, (⟨s, hs⟩, i), ?_⟩
      simp [p, mul_smul]
    simpa using h3
  rw [he']
  have h4 : a ∈ Submodule.comap ((LinearMap.mulLeft A (η ^ m)) ∘ₗ σ₁.toLinearMap)
      (chartSum σ₁ σ₂ T₁ T₂ ⊔ Submodule.span A (G : Set D₃)) := by
    refine (Submodule.span_le.2 ?_) ha'
    rintro _ ⟨j, y, rfl⟩
    have := key m j y
    simpa [Algebra.smul_def, hσ₁] using this
  simpa using h4

-- An element of the line that is small in `D` is small in the line.
private lemma mem_smul_of_mem_map {A R D : Type*} [CommRing A] [CommRing R] [CommRing D]
    [Algebra A R] [Algebra A D] [Algebra R D] [IsScalarTower A R D] {n : ℕ} (T : TwistedLine n R D)
    (I : Ideal A) {e : D} (he : e ∈ T.L) (heI : e ∈ I.map (algebraMap A D)) :
    e ∈ (I • (T.L.restrictScalars A) : Submodule A D) := by
  obtain ⟨N, f, g, hf, hg, hfg⟩ := T.exists_family
  choose r hr using fun i ↦ T.mul_mem _ he _ (hg i)
  have h2 : e = ∑ i, r i • f i := by
    calc e = e * ∑ i, f i * g i := by rw [hfg, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, hr]
        ring
  rw [h2]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h3 : r i ∈ I.map (algebraMap A R) := by
    rw [← T.comap_map (I.map (algebraMap A R)), Ideal.mem_comap, hr, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    exact Ideal.mul_mem_right _ _ heI
  have h4 : r i • f i ∈ I.map (algebraMap A R) • T.L := Submodule.smul_mem_smul h3 (hf i)
  have h5 := (Submodule.restrictScalars_mem A (I.map (algebraMap A R) • T.L) (r i • f i)).2 h4
  rw [Ideal.smul_restrictScalars] at h5
  exact h5

private lemma mem_map_of_mem_smul {A R D : Type*} [CommRing A] [CommRing R] [CommRing D]
    [Algebra A R] [Algebra A D] [Algebra R D] [IsScalarTower A R D] (L : Submodule R D)
    (I : Ideal A) {e : D} (he : e ∈ (I • (L.restrictScalars A) : Submodule A D)) :
    e ∈ I.map (algebraMap A D) := by
  refine Submodule.smul_induction_on he (fun a ha x _ ↦ ?_) (fun x y hx hy ↦ Ideal.add_mem _ hx hy)
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

-- In a chart, a section whose `n`-th power is close to the unit `v` can be corrected so that its
-- `n`-th power is as close to `v` as we like.
private lemma exists_smul_pow_sub_mem {A R D : Type*} [CommRing A] [CommRing R] [CommRing D]
    [Algebra A R] [Algebra A D] [Algebra R D] [IsScalarTower A R D] {n : ℕ} (T : TwistedLine n R D)
    (I : Ideal A) (hn : IsUnit (n : A)) {v : A} (hv : IsUnit v) {t : D} (ht : t ∈ T.L)
    (h : t ^ n - algebraMap A D v ∈ I.map (algebraMap A D)) (k : ℕ) :
    ∃ s ∈ T.L, s - t ∈ I.map (algebraMap A D) ∧
      s ^ n - algebraMap A D v ∈ I.map (algebraMap A D) ^ (k + 1) := by
  obtain ⟨a, ha⟩ := T.pow_mem _ ht
  have h1 : a - algebraMap A R v ∈ I.map (algebraMap A R) := by
    rw [← T.comap_map (I.map (algebraMap A R)), Ideal.mem_comap, map_sub, ha, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact h
  have hn' : IsUnit (n : R) := by simpa using hn.map (algebraMap A R)
  obtain ⟨w, hw, hwk⟩ := exists_pow_mul_sub_mem _ hn' (hv.map (algebraMap A R)) h1 k
  refine ⟨w • t, T.L.smul_mem _ ht, ?_, ?_⟩
  · have : w • t - t = algebraMap R D (w - 1) * t := by
      rw [map_sub, map_one, Algebra.smul_def]; ring
    rw [this, IsScalarTower.algebraMap_eq A R D, ← Ideal.map_map]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hw)
  · have : (w • t) ^ n - algebraMap A D v = algebraMap R D (w ^ n * a - algebraMap A R v) := by
      rw [map_sub, map_mul, map_pow, ha, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]; ring
    rw [this, IsScalarTower.algebraMap_eq A R D, ← Ideal.map_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hwk

-- Compatible sections in two charts. Let `R₁`, `R₂` and `R₃` be the rings of two charts of a family
-- of curves over a noetherian ring `A` and of their overlap: `x₁ ∈ R₁` and `x₂ ∈ R₂` are inverse to
-- each other in `R₃`, the product of any element of `R₃` with some power of `x₁` comes from `R₁`
-- and with some power of `x₂` from `R₂`, and the products of the powers of `x₁` with the elements
-- of a finite set generate the `A`-module `R₁`. Let `T₁`, `T₂` and `T₃` be twisted lines over these
-- rings (`TwistedLine`), with compatible restriction maps from the first two to the third, `I` an
-- ideal of `A`, and `n` and `v` units of `A`. Sections `t₁` of `T₁` and `t₂` of `T₂` that agree
-- modulo `I` on the overlap and whose `n`-th powers are congruent to `v` modulo `I` are congruent
-- modulo `I` to sections `s₁` and `s₂` that agree on the overlap.
private theorem exists_lift [IsNoetherianRing A] (I : Ideal A) (hn : IsUnit (n : A)) {v : A}
    (hv : IsUnit v) {x₁ : R₁} {x₂ : R₂} (hx : ρ₁ x₁ * ρ₂ x₂ = 1)
    (hσ₁ : ∀ r, σ₁ (algebraMap R₁ D₁ r) = algebraMap R₃ D₃ (ρ₁ r))
    (hσ₂ : ∀ r, σ₂ (algebraMap R₂ D₂ r) = algebraMap R₃ D₃ (ρ₂ r))
    (hL₁ : ∀ f ∈ T₁.L, σ₁ f ∈ T₃.L) (hM₁ : ∀ g ∈ T₁.M, σ₁ g ∈ T₃.M)
    (hL₂ : ∀ f ∈ T₂.L, σ₂ f ∈ T₃.L) (hM₂ : ∀ g ∈ T₂.M, σ₂ g ∈ T₃.M)
    (hloc₁ : ∀ r : R₃, ∃ (m : ℕ) (a : R₁), ρ₁ a = ρ₁ x₁ ^ m * r)
    (hloc₂ : ∀ r : R₃, ∃ (m : ℕ) (a : R₂), ρ₂ a = ρ₂ x₂ ^ m * r)
    (S : Finset R₁)
    (hS : ∀ r : R₁, r ∈ Submodule.span A {y | ∃ i : ℕ, ∃ s ∈ S, y = x₁ ^ i * s})
    {t₁ : D₁} (ht₁ : t₁ ∈ T₁.L) {t₂ : D₂} (ht₂ : t₂ ∈ T₂.L)
    (h₁ : t₁ ^ n - algebraMap A D₁ v ∈ I.map (algebraMap A D₁))
    (h₂ : t₂ ^ n - algebraMap A D₂ v ∈ I.map (algebraMap A D₂))
    (h₃ : σ₁ t₁ - σ₂ t₂ ∈ I.map (algebraMap A D₃)) :
    ∃ s₁ ∈ T₁.L, ∃ s₂ ∈ T₂.L, σ₁ s₁ = σ₂ s₂ ∧ s₁ - t₁ ∈ I.map (algebraMap A D₁) ∧
      s₂ - t₂ ∈ I.map (algebraMap A D₂) := by
  obtain ⟨M, hM, hLM⟩ := exists_fg_sup hx hσ₁ hσ₂ hL₁ hM₁ hM₂ hloc₁ hloc₂ S hS
  obtain ⟨c, hc⟩ := exists_smul_sup_inf_le I (chartSum σ₁ σ₂ T₁ T₂) M hM
  obtain ⟨y, hy, hyt, hyv⟩ := exists_smul_pow_sub_mem T₁ I hn hv ht₁ h₁ c
  obtain ⟨z, hz, hzt, hzv⟩ := exists_smul_pow_sub_mem T₂ I hn hv ht₂ h₂ c
  have hmap₁ : (I.map (algebraMap A D₁)).map σ₁.toRingHom = I.map (algebraMap A D₃) := by
    rw [Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  have hmap₂ : (I.map (algebraMap A D₂)).map σ₂.toRingHom = I.map (algebraMap A D₃) := by
    rw [Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  have e1 : σ₁ y - σ₂ z ∈ I.map (algebraMap A D₃) := by
    have a1 := Ideal.mem_map_of_mem σ₁.toRingHom hyt
    have a2 := Ideal.mem_map_of_mem σ₂.toRingHom hzt
    rw [hmap₁] at a1
    rw [hmap₂] at a2
    have : σ₁ y - σ₂ z = σ₁.toRingHom (y - t₁) - σ₂.toRingHom (z - t₂) + (σ₁ t₁ - σ₂ t₂) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.sub_mem _ a1 a2) h₃
  have e2 : σ₁ y ^ n - algebraMap A D₃ v ∈ I.map (algebraMap A D₃) ^ (c + 1) := by
    have a1 := Ideal.mem_map_of_mem σ₁.toRingHom hyv
    rw [Ideal.map_pow, hmap₁] at a1
    simpa using a1
  have e3 : σ₂ z ^ n - algebraMap A D₃ v ∈ I.map (algebraMap A D₃) ^ (c + 1) := by
    have a1 := Ideal.mem_map_of_mem σ₂.toRingHom hzv
    rw [Ideal.map_pow, hmap₂] at a1
    simpa using a1
  have hn' : IsUnit (n : D₃) := by simpa using hn.map (algebraMap A D₃)
  have e4 := sub_mem_pow_of_pow_sub_mem _ hn' (hv.map (algebraMap A D₃)) e1 c e2 e3
  rw [← Ideal.map_pow] at e4
  have e5 := mem_smul_of_mem_map T₃ (I ^ (c + 1)) (T₃.L.sub_mem (hL₁ _ hy) (hL₂ _ hz)) e4
  have e6 : σ₁ y - σ₂ z ∈ I ^ 1 • chartSum σ₁ σ₂ T₁ T₂ := by
    refine hc 1 (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ (left_mem_chartSum hy)
      (right_mem_chartSum hz)⟩)
    rw [add_comm 1 c]
    exact Submodule.smul_mono le_rfl hLM e5
  rw [pow_one, chartSum, Submodule.smul_sup, ← Submodule.map_smul'', ← Submodule.map_smul''] at e6
  obtain ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hb⟩ := Submodule.mem_sup.1 e6
  have hb₁' : b₁ ∈ T₁.L.restrictScalars A := Submodule.smul_le_right hb₁
  have hb₂' : b₂ ∈ T₂.L.restrictScalars A := Submodule.smul_le_right hb₂
  refine ⟨y - b₁, T₁.L.sub_mem hy hb₁', z + b₂,
    T₂.L.add_mem hz hb₂', ?_, ?_, ?_⟩
  · have : σ₁ b₁ + σ₂ b₂ = σ₁ y - σ₂ z := hb
    rw [map_sub, map_add]
    linear_combination -this
  · rw [show y - b₁ - t₁ = (y - t₁) - b₁ by ring]
    exact Ideal.sub_mem _ hyt (mem_map_of_mem_smul _ _ hb₁)
  · rw [show z + b₂ - t₂ = (z - t₂) + b₂ by ring]
    exact Ideal.add_mem _ hzt (mem_map_of_mem_smul _ _ hb₂)

end TwoCharts

end TwistedLine

end AlgebraicGeometry.ContCocycle

end Lift

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ContCocycle

-- `Scheme.Hom.comp_appTop` and `Scheme.ΓSpecIso_inv_naturality`, in terms of `constFn`.
private lemma constFn_comp_specMap {T : Scheme.{u}} {R E : Type u} [CommRing R] [CommRing E]
    (g : R →+* E) (t : T ⟶ Spec (.of E)) (x : R) :
    constFn (t ≫ Spec.map (CommRingCat.ofHom g)) x = constFn t (g x) := by
  rw [constFn_comp, constFn_specMap]
  rfl

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : K}

section TwistedLine

variable {R : Type u} [CommRing R] {W : Scheme.{u}} {p : W ⟶ Spec (.of R)}

omit [NeZero n] in
private lemma exists_constFn_eq [Flat p] [Surjective p] [QuasiCompact p] (s : Γ(W, ⊤))
    (h : ∀ ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ W), a ≫ p = b ≫ p →
      a.appTop.hom s = b.appTop.hom s) : ∃ r : R, constFn p r = s := by
  obtain ⟨r, rfl⟩ := exists_appTop_eq p s h
  refine ⟨(Scheme.ΓSpecIso (.of R)).hom.hom r, ?_⟩
  exact congrArg p.appTop.hom
    (congrArg (fun φ ↦ φ.hom r) (Scheme.ΓSpecIso (.of R)).hom_inv_id)

private lemma constFn_faithfullyFlat [Flat p] [Surjective p] [IsAffine W] :
    (constFn p).FaithfullyFlat := by
  have h := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := p)).1
    ⟨inferInstance, inferInstance⟩
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ (RingHom.FaithfullyFlat.of_bijective
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.bijective) h

omit [NeZero n] in
private lemma IsSection.constFn_mul {c : ContCocycle p (ZMod n)} {t : Spec (.of R) ⟶ Spec (.of K)}
    {s : Γ(W, ⊤)} (hs : IsSection ζ c t s) (r : R) : IsSection ζ c t (constFn p r * s) :=
  hs.appTop_mul _

-- The line twisted by a cocycle over an affine base.
private noncomputable def twistedLine [IsAffine W] [Flat p] [Surjective p] (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (c : ContCocycle p (ZMod n)) (t : Spec (.of R) ⟶ Spec (.of K)) :
    letI := (constFn p).toAlgebra
    TwistedLine n R Γ(W, ⊤) :=
  letI := (constFn p).toAlgebra
  { L :=
      { carrier := {s | IsSection ζ c t s}
        add_mem' := fun hs hs' ↦ hs.add hs'
        zero_mem' := IsSection.zero
        smul_mem' := fun r _ hs ↦ hs.constFn_mul r }
    M :=
      { carrier := {s | IsSection ζ c.neg t s}
        add_mem' := fun hs hs' ↦ hs.add hs'
        zero_mem' := IsSection.zero
        smul_mem' := fun r _ hs ↦ hs.constFn_mul r }
    mul_mem := fun f hf g hg ↦ exists_constFn_eq _ (IsSection.mul_neg hn hζ hf hg)
    pow_mem := fun f hf ↦ exists_constFn_eq _ (IsSection.pow hζ hf)
    exists_family := exists_isSection_family hn hζ c t
    comap_map := fun J ↦ by
      have : Module.FaithfullyFlat R Γ(W, ⊤) := constFn_faithfullyFlat (p := p)
      exact Ideal.comap_map_eq_self_of_faithfullyFlat J }

end TwistedLine

-- A section over a closed subscheme of an affine scheme lifts.
private lemma exists_isSection_lift {W T T' : Scheme.{u}} [IsAffine W] [IsAffine T]
    {p : W ⟶ T} [Flat p] [Surjective p] (c : ContCocycle p (ZMod n)) (t : T ⟶ Spec (.of K))
    (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) (g : T' ⟶ T)
    (hg : Function.Surjective g.appTop.hom) {s' : Γ(pullback g p, ⊤)}
    (hs' : IsSection ζ (c.pull g) (g ≫ t) s') :
    ∃ s : Γ(W, ⊤), IsSection ζ c t s ∧ (pullback.snd g p).appTop.hom s = s' := by
  obtain ⟨m, f, f', hf, hf', hff⟩ := exists_isSection_family hn hζ c t
  have hw (r : Γ(T, ⊤)) : (pullback.fst g p).appTop.hom (g.appTop.hom r) =
      (pullback.snd g p).appTop.hom (p.appTop.hom r) := by
    have : (pullback.fst g p ≫ g).appTop.hom r = (pullback.snd g p ≫ p).appTop.hom r := by
      rw [pullback.condition]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    exact this
  have h1 (i : Fin m) : ∃ r, (pullback.fst g p).appTop.hom (g.appTop.hom r) =
      s' * (pullback.snd g p).appTop.hom (f' i) := by
    obtain ⟨φ, hφ⟩ := exists_appTop_eq (pullback.fst g p)
      (s' * (pullback.snd g p).appTop.hom (f' i))
      (hs'.mul_neg hn hζ ((hf' i).comap (pullback.snd g p) g pullback.condition))
    obtain ⟨r, rfl⟩ := hg φ
    exact ⟨r, hφ⟩
  choose r hr using h1
  refine ⟨∑ i, p.appTop.hom (r i) * f i, IsSection.sum fun i _ ↦ (hf i).appTop_mul (r i), ?_⟩
  calc (pullback.snd g p).appTop.hom (∑ i, p.appTop.hom (r i) * f i)
      = ∑ i, s' * (pullback.snd g p).appTop.hom (f i * f' i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, ← hw, hr, map_mul]
        ring
    _ = s' := by rw [← Finset.mul_sum, ← map_sum, hff, map_one, mul_one]

-- Lifting in a chart. Let `b` be a trivialisation of a cocycle on the closed subscheme `I = 0`.
-- Over an affine chart there is a section which on this subscheme is the exponential of `b`.
private lemma exists_isSection_chart {A R : Type u} [CommRing A] [CommRing R] {Z : Scheme.{u}}
    {z : Z ⟶ Spec (.of A)} (j : Spec (.of R) ⟶ Z) {W : Scheme.{u}} {p : W ⟶ Z} [Flat p]
    [Surjective p] [IsAffineHom p] {c : ContCocycle p (ZMod n)} (k₀ : Spec (.of A) ⟶ Spec (.of K))
    (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) (I : Ideal A)
    {b : C((pullback (pullback.fst z (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) p :
      Scheme.{u}), ZMod n)}
    (hb : (c.pull (pullback.fst z (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk I))))).HasPrimitive b) :
    ∃ s : Γ(pullback j p, ⊤), IsSection ζ (c.pull j) (j ≫ z ≫ k₀) s ∧
      ∀ {V : Scheme.{u}} (α : V ⟶ pullback j p) (β : V ⟶ Spec (.of (A ⧸ I)))
        (h : ((α ≫ pullback.snd j p) ≫ p) ≫ z =
          β ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),
        IsRootFn ζ (((α ≫ pullback.snd j p) ≫ p) ≫ z ≫ k₀)
          (pairVal b (α ≫ pullback.snd j p) β h) (α.appTop.hom s) := by
  have hφ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  generalize Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = φ at *
  have : IsAffine (pullback j p) := isAffine_of_isAffineHom (pullback.fst j p)
  let g : pullback (j ≫ z) φ ⟶ Spec (.of R) := pullback.fst _ _
  have hg : Function.Surjective g.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine g).2
  let α' : pullback g (pullback.fst j p) ⟶ W := pullback.snd _ _ ≫ pullback.snd _ _
  let β' : pullback g (pullback.fst j p) ⟶ Spec (.of (A ⧸ I)) := pullback.fst _ _ ≫ pullback.snd _ _
  have h' : (α' ≫ p) ≫ z = β' ≫ φ := by
    rw [Category.assoc, Category.assoc, ← pullback.condition_assoc, ← pullback.condition_assoc,
      Category.assoc, pullback.condition]
  have hb' : ((c.pull j).pull g).HasPrimitive (pairVal b α' β' h') := by
    intro V a₁ a₂ ha
    have hα' : α' ≫ p = pullback.fst _ _ ≫ g ≫ j := by
      rw [Category.assoc, ← pullback.condition, ← pullback.condition_assoc]
    have h₁ : (a₁ ≫ α') ≫ p = (a₂ ≫ α') ≫ p := by
      rw [Category.assoc a₁ α' p, Category.assoc a₂ α' p, hα', reassoc_of% ha]
    have h₃ : ((a₁ ≫ α') ≫ p) ≫ z = (a₁ ≫ β') ≫ φ := by
      rw [Category.assoc a₁ α' p, Category.assoc a₁ (α' ≫ p) z, h']
      exact (Category.assoc _ _ _).symm
    have h₂ := hb.pairVal_sub (a₁ ≫ α') (a₂ ≫ α') (a₁ ≫ β') h₁ h₃ (h₁ ▸ h₃)
    rw [← pairVal_comp b α' β' h' a₁ rfl rfl, ← pairVal_comp b α' β' h' a₂ rfl (by
      change a₂ ≫ pullback.fst _ _ ≫ _ = a₁ ≫ pullback.fst _ _ ≫ _
      rw [reassoc_of% ha])] at h₂
    refine Eq.trans (c.val_congr ?_ ?_ _ _) h₂
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _
  obtain ⟨s', hs'⟩ := exists_isRootFn hζ (pullback.fst g (pullback.fst j p) ≫ g ≫ j ≫ z ≫ k₀)
    (pairVal b α' β' h')
  obtain ⟨s, hs, hss'⟩ := exists_isSection_lift (c.pull j) (j ≫ z ≫ k₀) hn hζ g hg
    (hb'.isSection hn hζ hs')
  refine ⟨s, hs, fun {V} α β h ↦ ?_⟩
  let γ : V ⟶ pullback g (pullback.fst j p) :=
    pullback.lift (pullback.lift (α ≫ pullback.fst j p) β (by
      rw [← h, Category.assoc, Category.assoc, Category.assoc, pullback.condition_assoc])) α
      (pullback.lift_fst _ _ _)
  have h₁ := hs'.comp γ
  have hγ₁ : γ ≫ α' = α ≫ pullback.snd j p := pullback.lift_snd_assoc _ _ _ _
  have hγ₂ : γ ≫ β' = β := by
    change γ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = β
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  rw [pairVal_comp b α' β' h' γ hγ₁ hγ₂ h] at h₁
  have h₂ : γ.appTop.hom s' = α.appTop.hom s := by
    rw [← hss']
    have : (γ ≫ pullback.snd g (pullback.fst j p)).appTop.hom s = α.appTop.hom s := by
      rw [pullback.lift_snd]
    rw [Scheme.Hom.comp_appTop] at this
    exact this
  rw [h₂] at h₁
  refine cast ?_ h₁
  congr 1
  rw [← hγ₁]
  simp only [Category.assoc, α', g]
  rw [pullback.condition_assoc, pullback.condition_assoc]

-- A function on an affine scheme over `Spec A` that vanishes on the closed subscheme `I = 0` lies
-- in the ideal generated by `I`.
private lemma mem_map_constFn {A : Type u} [CommRing A] (I : Ideal A) {W : Scheme.{u}} [IsAffine W]
    (w : W ⟶ Spec (.of A)) {x : Γ(W, ⊤)}
    (h : ∀ {V : Scheme.{u}} (α : V ⟶ W) (β : V ⟶ Spec (.of (A ⧸ I))),
      α ≫ w = β ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) → α.appTop.hom x = 0) :
    x ∈ I.map (constFn w) := by
  have h₀ : ∀ a ∈ I, ((Ideal.Quotient.mk (I.map (constFn w))).comp (constFn w)) a = 0 := fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  have h₁ := h (affinePoint (Ideal.Quotient.mk (I.map (constFn w))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I _ h₀))) (by
      apply eq_of_constFn_eq
      intro a
      rw [constFn_comp, appTop_affinePoint, constFn_comp_specMap, constFn_specMap,
        Ideal.Quotient.lift_mk]
      rfl)
  rw [appTop_affinePoint] at h₁
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of _)).inv).injective (h₁.trans (map_zero _).symm))

section TwoCharts

variable {A R₁ R₂ R₃ : Type u} [CommRing A] [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [Algebra A R₁] [Algebra A R₂] [Algebra A R₃] {ρ₁ : R₁ →ₐ[A] R₃} {ρ₂ : R₂ →ₐ[A] R₃}
  {Z : Scheme.{u}} {z : Z ⟶ Spec (.of A)} {j₁ : Spec (.of R₁) ⟶ Z} {j₂ : Spec (.of R₂) ⟶ Z}
  {W : Scheme.{u}} {p : W ⟶ Z} {c : ContCocycle p (ZMod n)}

-- The function on the covering of a chart coming from a function on the chart.
private lemma appTop_constFn_chart {R R' : Type u} [CommRing R] [CommRing R'] {g : R →+* R'}
    {j : Spec (.of R) ⟶ Z} {j' : Spec (.of R') ⟶ Z}
    (v : pullback j' p ⟶ pullback j p)
    (hv : v ≫ pullback.fst j p = pullback.fst j' p ≫ Spec.map (CommRingCat.ofHom g)) (r : R) :
    v.appTop.hom (constFn (pullback.fst j p) r) = constFn (pullback.fst j' p) (g r) := by
  rw [← constFn_comp, hv, constFn_comp_specMap]

omit [NeZero n] in
-- Restriction of sections from one chart to another.
private lemma IsSection.chart {R R' : Type u} [CommRing R] [CommRing R'] {g : R →+* R'}
    {j : Spec (.of R) ⟶ Z} {j' : Spec (.of R') ⟶ Z} (hj : Spec.map (CommRingCat.ofHom g) ≫ j = j')
    (v : pullback j' p ⟶ pullback j p)
    (hv : v ≫ pullback.fst j p = pullback.fst j' p ≫ Spec.map (CommRingCat.ofHom g))
    (hv' : v ≫ pullback.snd j p = pullback.snd j' p) {t : Z ⟶ Spec (.of K)}
    {s : Γ(pullback j p, ⊤)} (hs : IsSection ζ (c.pull j) (j ≫ t) s) :
    IsSection ζ (c.pull j') (j' ≫ t) (v.appTop.hom s) := by
  have := hs.comap v (Spec.map (CommRingCat.ofHom g)) hv.symm
  rw [pull, comap_comap _ _ _ _ _ _ _ (f := j') (g := pullback.snd j' p) pullback.condition hv',
    ← Category.assoc, hj] at this
  exact this

omit [NeZero n] in
-- The `n`-th power of a section over a chart that is the exponential of a primitive on the closed
-- subscheme `I = 0` is congruent to `1` modulo `I`.
private lemma chart_pow_sub_one_mem {R : Type u} [CommRing R] {j : Spec (.of R) ⟶ Z}
    [IsAffine (pullback j p)] {k₀ : Spec (.of A) ⟶ Spec (.of K)} {I : Ideal A}
    {b : C((pullback (pullback.fst z (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) p :
      Scheme.{u}), ZMod n)} {t : Γ(pullback j p, ⊤)}
    (ht : ∀ {V : Scheme.{u}} (α : V ⟶ pullback j p) (β : V ⟶ Spec (.of (A ⧸ I)))
        (h : ((α ≫ pullback.snd j p) ≫ p) ≫ z =
          β ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),
        IsRootFn ζ (((α ≫ pullback.snd j p) ≫ p) ≫ z ≫ k₀)
          (pairVal b (α ≫ pullback.snd j p) β h) (α.appTop.hom t)) :
    t ^ n - 1 ∈ I.map (constFn (pullback.fst j p ≫ j ≫ z)) := by
  refine mem_map_constFn I _ fun {V} α β h ↦ ?_
  have := (ht α β (by
    rw [← h, Category.assoc, Category.assoc, ← pullback.condition_assoc])).1
  rw [map_sub, map_pow, this, map_one, sub_self]

-- Compatible sections in the two charts, close to a trivialisation on the closed fibre.
private theorem exists_isSection_charts [IsNoetherianRing A] [Flat p] [Surjective p] [IsAffineHom p]
    (hn : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) (k₀ : Spec (.of A) ⟶ Spec (.of K))
    (hj₁ : j₁ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A R₁)))
    (hj₂ : j₂ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A R₂)))
    {j₃ : Spec (.of R₃) ⟶ Z}
    (H₁ : Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ j₁ = j₃)
    (H₂ : Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ j₂ = j₃)
    {x₁ : R₁} {x₂ : R₂} (hx : ρ₁ x₁ * ρ₂ x₂ = 1)
    (hloc₁ : ∀ r : R₃, ∃ (m : ℕ) (a : R₁), ρ₁ a = ρ₁ x₁ ^ m * r)
    (hloc₂ : ∀ r : R₃, ∃ (m : ℕ) (a : R₂), ρ₂ a = ρ₂ x₂ ^ m * r)
    (S : Finset R₁)
    (hS : ∀ r : R₁, r ∈ Submodule.span A {y | ∃ i : ℕ, ∃ s ∈ S, y = x₁ ^ i * s})
    (I : Ideal A) (h : c.TrivialOn (pullback.fst z (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk I)))))
    (v₁ : pullback j₃ p ⟶ pullback j₁ p) (hv₁ : v₁ ≫ pullback.fst j₁ p = pullback.fst j₃ p ≫
      Spec.map (CommRingCat.ofHom ρ₁.toRingHom)) (hv₁' : v₁ ≫ pullback.snd j₁ p = pullback.snd j₃ p)
    (v₂ : pullback j₃ p ⟶ pullback j₂ p) (hv₂ : v₂ ≫ pullback.fst j₂ p = pullback.fst j₃ p ≫
      Spec.map (CommRingCat.ofHom ρ₂.toRingHom))
    (hv₂' : v₂ ≫ pullback.snd j₂ p = pullback.snd j₃ p) :
    ∃ (s₁ : Γ(pullback j₁ p, ⊤)) (s₂ : Γ(pullback j₂ p, ⊤)),
      IsSection ζ (c.pull j₁) (j₁ ≫ z ≫ k₀) s₁ ∧ IsSection ζ (c.pull j₂) (j₂ ≫ z ≫ k₀) s₂ ∧
      v₁.appTop.hom s₁ = v₂.appTop.hom s₂ ∧
      s₁ ^ n - 1 ∈ I.map (constFn (pullback.fst j₁ p ≫ j₁ ≫ z)) := by
  obtain ⟨b, hb⟩ := h
  have : IsAffine (pullback j₁ p) := isAffine_of_isAffineHom (pullback.fst j₁ p)
  have : IsAffine (pullback j₂ p) := isAffine_of_isAffineHom (pullback.fst j₂ p)
  have : IsAffine (pullback j₃ p) := isAffine_of_isAffineHom (pullback.fst j₃ p)
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_isSection_chart j₁ k₀ hn hζ I hb
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_isSection_chart j₂ k₀ hn hζ I hb
  have hj₃ : j₃ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A R₃)) := by
    rw [← H₁, Category.assoc, hj₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ρ₁.comp_algebraMap
  have hnA : IsUnit (n : A) := by
    have := (isUnit_iff_ne_zero.2 hn).map
      ((Scheme.ΓSpecIso (.of A)).hom.hom.comp (constFn k₀))
    rwa [map_natCast] at this
  let : Algebra R₁ Γ((pullback j₁ p : Scheme.{u}), ⊤) := (constFn (pullback.fst j₁ p)).toAlgebra
  let : Algebra R₂ Γ((pullback j₂ p : Scheme.{u}), ⊤) := (constFn (pullback.fst j₂ p)).toAlgebra
  let : Algebra R₃ Γ((pullback j₃ p : Scheme.{u}), ⊤) := (constFn (pullback.fst j₃ p)).toAlgebra
  let : Algebra A Γ((pullback j₁ p : Scheme.{u}), ⊤) :=
    ((constFn (pullback.fst j₁ p)).comp (algebraMap A R₁)).toAlgebra
  let : Algebra A Γ((pullback j₂ p : Scheme.{u}), ⊤) :=
    ((constFn (pullback.fst j₂ p)).comp (algebraMap A R₂)).toAlgebra
  let : Algebra A Γ((pullback j₃ p : Scheme.{u}), ⊤) :=
    ((constFn (pullback.fst j₃ p)).comp (algebraMap A R₃)).toAlgebra
  have : IsScalarTower A R₁ Γ((pullback j₁ p : Scheme.{u}), ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A R₂ Γ((pullback j₂ p : Scheme.{u}), ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A R₃ Γ((pullback j₃ p : Scheme.{u}), ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have hw₁ : algebraMap A Γ((pullback j₁ p : Scheme.{u}), ⊤) =
      constFn (pullback.fst j₁ p ≫ j₁ ≫ z) := by
    ext a
    rw [hj₁, constFn_comp_specMap]
    rfl
  have hw₂ : algebraMap A Γ((pullback j₂ p : Scheme.{u}), ⊤) =
      constFn (pullback.fst j₂ p ≫ j₂ ≫ z) := by
    ext a
    rw [hj₂, constFn_comp_specMap]
    rfl
  have hw₃ : algebraMap A Γ((pullback j₃ p : Scheme.{u}), ⊤) =
      constFn (pullback.fst j₃ p ≫ j₃ ≫ z) := by
    ext a
    rw [hj₃, constFn_comp_specMap]
    rfl
  let σ₁ : (Γ((pullback j₁ p : Scheme.{u}), ⊤) : Type u) →ₐ[A]
      (Γ((pullback j₃ p : Scheme.{u}), ⊤) : Type u) :=
    { v₁.appTop.hom with
      commutes' := fun a ↦ (appTop_constFn_chart v₁ hv₁ _).trans (congrArg _ (ρ₁.commutes a)) }
  let σ₂ : (Γ((pullback j₂ p : Scheme.{u}), ⊤) : Type u) →ₐ[A]
      (Γ((pullback j₃ p : Scheme.{u}), ⊤) : Type u) :=
    { v₂.appTop.hom with
      commutes' := fun a ↦ (appTop_constFn_chart v₂ hv₂ _).trans (congrArg _ (ρ₂.commutes a)) }
  have h₁ : t₁ ^ n - algebraMap A Γ((pullback j₁ p : Scheme.{u}), ⊤) 1 ∈
      I.map (algebraMap A _) := by
    rw [map_one, hw₁]
    exact chart_pow_sub_one_mem ht₁'
  have h₂ : t₂ ^ n - algebraMap A Γ((pullback j₂ p : Scheme.{u}), ⊤) 1 ∈
      I.map (algebraMap A _) := by
    rw [map_one, hw₂]
    exact chart_pow_sub_one_mem ht₂'
  have h₃ : σ₁ t₁ - σ₂ t₂ ∈ I.map (algebraMap A Γ((pullback j₃ p : Scheme.{u}), ⊤)) := by
    rw [hw₃]
    refine mem_map_constFn I _ fun {V} α β hαβ ↦ ?_
    have e₁ : (α ≫ v₁) ≫ pullback.snd j₁ p = α ≫ pullback.snd j₃ p := by rw [Category.assoc, hv₁']
    have e₂ : (α ≫ v₂) ≫ pullback.snd j₂ p = α ≫ pullback.snd j₃ p := by rw [Category.assoc, hv₂']
    have e₃ : ((α ≫ pullback.snd j₃ p) ≫ p) ≫ z =
        β ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      rw [← hαβ, Category.assoc, Category.assoc, ← pullback.condition_assoc]
    have f₁ := ht₁' (α ≫ v₁) β (by rw [e₁, e₃])
    have f₂ := ht₂' (α ≫ v₂) β (by rw [e₂, e₃])
    simp only [e₁] at f₁
    simp only [e₂] at f₂
    have := f₁.unique hn f₂
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    rw [map_sub, sub_eq_zero]
    exact this
  obtain ⟨s₁, hs₁, s₂, hs₂, hs, hst, -⟩ := TwistedLine.exists_lift
    (T₁ := twistedLine hn hζ (c.pull j₁) (j₁ ≫ z ≫ k₀))
    (T₂ := twistedLine hn hζ (c.pull j₂) (j₂ ≫ z ≫ k₀))
    (T₃ := twistedLine hn hζ (c.pull j₃) (j₃ ≫ z ≫ k₀)) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (σ₁ := σ₁) (σ₂ := σ₂) I hnA (v := 1) isUnit_one hx
    (fun r ↦ appTop_constFn_chart v₁ hv₁ r) (fun r ↦ appTop_constFn_chart v₂ hv₂ r)
    (fun f hf ↦ IsSection.chart H₁ v₁ hv₁ hv₁' hf)
    (fun f hf ↦ IsSection.chart (c := c.neg) H₁ v₁ hv₁ hv₁' hf)
    (fun f hf ↦ IsSection.chart H₂ v₂ hv₂ hv₂' hf)
    (fun f hf ↦ IsSection.chart (c := c.neg) H₂ v₂ hv₂ hv₂' hf)
    hloc₁ hloc₂ S hS ht₁ ht₂ h₁ h₂ h₃
  refine ⟨s₁, s₂, hs₁, hs₂, hs, ?_⟩
  rw [← hw₁]
  rw [map_one] at h₁
  have : s₁ ^ n - 1 = (s₁ ^ n - t₁ ^ n) + (t₁ ^ n - 1) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) hst) h₁

-- Families of curves. Let `K` be a field containing a primitive `n`-th root of unity, with `n`
-- invertible in `K`, `A` a noetherian local ring over `K`, and `Z` a scheme over `A` covered by two
-- affine open subschemes `Spec R₁` and `Spec R₂` with affine intersection `Spec R₃`. Assume that
-- elements `x₁` of `R₁` and `x₂` of `R₂` are inverse to each other in `R₃`, that the product of any
-- element of `R₃` with some power of `x₁` comes from `R₁` and with some power of `x₂` from `R₂`,
-- that the products of the powers of `x₁` with the elements of a finite set generate the `A`-module
-- `R₁`, and that the only functions on `Z` are those coming from `A`. A cocycle with values in
-- `ℤ/n` for an affine, flat and surjective morphism to `Z` that is a coboundary on the closed fibre
-- and along a section of `Z` with image in `Spec R₁` is a coboundary.
theorem isCoboundary_of_twoCharts [IsNoetherianRing A] [IsLocalRing A] [Flat p] [Surjective p]
    [IsAffineHom p] [IsOpenImmersion j₁] [IsOpenImmersion j₂] (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (k₀ : Spec (.of A) ⟶ Spec (.of K))
    (hj₁ : j₁ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A R₁)))
    (hj₂ : j₂ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A R₂)))
    (hcov : ∀ x : Z, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)
    (H : IsPullback (Spec.map (CommRingCat.ofHom ρ₁.toRingHom))
      (Spec.map (CommRingCat.ofHom ρ₂.toRingHom)) j₁ j₂)
    {x₁ : R₁} {x₂ : R₂} (hx : ρ₁ x₁ * ρ₂ x₂ = 1)
    (hloc₁ : ∀ r : R₃, ∃ (m : ℕ) (a : R₁), ρ₁ a = ρ₁ x₁ ^ m * r)
    (hloc₂ : ∀ r : R₃, ∃ (m : ℕ) (a : R₂), ρ₂ a = ρ₂ x₂ ^ m * r)
    (S : Finset R₁)
    (hS : ∀ r : R₁, r ∈ Submodule.span A {y | ∃ i : ℕ, ∃ s ∈ S, y = x₁ ^ i * s})
    (H0 : ∀ r₁ r₂, ρ₁ r₁ = ρ₂ r₂ → ∃ a : A, algebraMap A R₁ a = r₁ ∧ algebraMap A R₂ a = r₂)
    (y₀ : R₁ →ₐ[A] A) (h₀ : c.TrivialOn (Spec.map (CommRingCat.ofHom y₀.toRingHom) ≫ j₁))
    (h : c.TrivialOn (pullback.fst z (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))))) :
    c.IsCoboundary := by
  obtain ⟨j₃, H₁⟩ : ∃ j₃, Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ j₁ = j₃ := ⟨_, rfl⟩
  have H₂ : Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ j₂ = j₃ := H.w.symm.trans H₁
  have : IsAffine (pullback j₁ p) := isAffine_of_isAffineHom (pullback.fst j₁ p)
  have : IsAffine (pullback j₂ p) := isAffine_of_isAffineHom (pullback.fst j₂ p)
  have : IsAffine (pullback j₃ p) := isAffine_of_isAffineHom (pullback.fst j₃ p)
  obtain ⟨v₁, hv₁, hv₁'⟩ : ∃ v₁ : pullback j₃ p ⟶ pullback j₁ p,
      v₁ ≫ pullback.fst j₁ p = pullback.fst j₃ p ≫ Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ∧
      v₁ ≫ pullback.snd j₁ p = pullback.snd j₃ p :=
    ⟨pullback.lift (pullback.fst j₃ p ≫ Spec.map (CommRingCat.ofHom ρ₁.toRingHom))
      (pullback.snd j₃ p) (by rw [Category.assoc, H₁, pullback.condition]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨v₂, hv₂, hv₂'⟩ : ∃ v₂ : pullback j₃ p ⟶ pullback j₂ p,
      v₂ ≫ pullback.fst j₂ p = pullback.fst j₃ p ≫ Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ∧
      v₂ ≫ pullback.snd j₂ p = pullback.snd j₃ p :=
    ⟨pullback.lift (pullback.fst j₃ p ≫ Spec.map (CommRingCat.ofHom ρ₂.toRingHom))
      (pullback.snd j₃ p) (by rw [Category.assoc, H₂, pullback.condition]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨s₁, s₂, hs₁, hs₂, hs, hs1⟩ := exists_isSection_charts hn hζ k₀ hj₁ hj₂ H₁ H₂ hx hloc₁
    hloc₂ S hS _ h v₁ hv₁ hv₁' v₂ hv₂ hv₂'
  obtain ⟨r₁, hr₁⟩ := exists_constFn_eq _ (hs₁.pow hζ)
  obtain ⟨r₂, hr₂⟩ := exists_constFn_eq _ (hs₂.pow hζ)
  have hr : ρ₁ r₁ = ρ₂ r₂ := by
    apply (constFn_faithfullyFlat (p := pullback.fst j₃ p)).injective
    refine (appTop_constFn_chart v₁ hv₁ r₁).symm.trans
      (Eq.trans ?_ (appTop_constFn_chart v₂ hv₂ r₂))
    rw [hr₁, hr₂, map_pow, map_pow, hs]
  obtain ⟨a, rfl, rfl⟩ := H0 r₁ r₂ hr
  -- the `n`-th root of `a` given by the section
  obtain ⟨ε, hε, hεu⟩ : ∃ ε : A, ε ^ n = a ∧ IsUnit ε := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, Spec.map (CommRingCat.ofHom y₀.toRingHom) ≫ j₁ = j₀ := ⟨_, rfl⟩
    rw [hj₀] at h₀
    obtain ⟨b₀, hb₀⟩ := h₀
    have hj₀' : j₀ ≫ z = 𝟙 _ := by
      rw [← hj₀, Category.assoc, hj₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : y₀.toRingHom.comp (algebraMap A R₁) = RingHom.id A := y₀.comp_algebraMap
      rw [this, CommRingCat.ofHom_id, Spec.map_id]
    have : IsAffine (pullback j₀ p) := isAffine_of_isAffineHom (pullback.fst j₀ p)
    obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v₀ : pullback j₀ p ⟶ pullback j₁ p,
        v₀ ≫ pullback.fst j₁ p = pullback.fst j₀ p ≫ Spec.map (CommRingCat.ofHom y₀.toRingHom) ∧
        v₀ ≫ pullback.snd j₁ p = pullback.snd j₀ p :=
      ⟨pullback.lift (pullback.fst j₀ p ≫ Spec.map (CommRingCat.ofHom y₀.toRingHom))
        (pullback.snd j₀ p) (by rw [Category.assoc, hj₀, pullback.condition]),
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    obtain ⟨s₀, hs₀⟩ := exists_isRootFn hζ (pullback.fst j₀ p ≫ j₀ ≫ z ≫ k₀) (-b₀)
    have hs₀' : IsSection ζ (c.pull j₀).neg (j₀ ≫ z ≫ k₀) s₀ :=
      (HasPrimitive.neg_val (fun _ _ _ ↦ rfl) hb₀).isSection hn hζ hs₀
    obtain ⟨ε, hε⟩ := exists_constFn_eq _ ((IsSection.chart hj₀ v₀ hv₀ hv₀' hs₁).mul_neg hn hζ hs₀')
    have hinj := (constFn_faithfullyFlat (p := pullback.fst j₀ p)).injective
    have ha : v₀.appTop.hom (s₁ ^ n) = constFn (pullback.fst j₀ p) a := by
      rw [← hr₁, appTop_constFn_chart v₀ hv₀]
      exact congrArg _ (y₀.commutes a)
    have hεa : ε ^ n = a := by
      apply hinj
      rw [map_pow, hε, mul_pow, hs₀.1, mul_one, ← map_pow, ha]
    refine ⟨ε, hεa, ?_⟩
    rw [← isUnit_pow_iff (NeZero.ne n), hεa]
    have h1 := Ideal.mem_map_of_mem v₀.appTop.hom hs1
    have h2 : v₀.appTop.hom.comp (constFn (pullback.fst j₁ p ≫ j₁ ≫ z)) =
        constFn (pullback.fst j₀ p) := by
      ext x
      refine (constFn_comp _ _ _).symm.trans ?_
      rw [reassoc_of% hv₀, reassoc_of% hj₀, hj₀', Category.comp_id]
    rw [Ideal.map_map, h2, map_sub, ha, map_one, ← map_one (constFn (pullback.fst j₀ p)),
      ← map_sub] at h1
    have h3 : a - 1 ∈ IsLocalRing.maximalIdeal A := by
      let := (constFn (pullback.fst j₀ p)).toAlgebra
      have : Module.FaithfullyFlat A Γ((pullback j₀ p : Scheme.{u}), ⊤) :=
        constFn_faithfullyFlat (p := pullback.fst j₀ p)
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Γ((pullback j₀ p : Scheme.{u}), ⊤))
        (IsLocalRing.maximalIdeal A)]
      exact h1
    by_contra ha'
    refine (IsLocalRing.maximalIdeal A).ne_top_iff_one.1
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top ?_
    have : (1 : A) = a - (a - 1) := by ring
    rw [this]
    exact Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal a).2 ha') h3
  obtain ⟨u, rfl⟩ := hεu
  subst hε
  -- the corrected sections
  have h1 : (constFn (pullback.fst j₁ p) (algebraMap A R₁ ↑u⁻¹) * s₁) ^ n = 1 := by
    rw [mul_pow, ← hr₁, ← map_pow, ← map_mul, ← map_pow, ← map_mul, ← mul_pow, Units.inv_mul,
      one_pow, map_one, map_one]
  have h2 : (constFn (pullback.fst j₂ p) (algebraMap A R₂ ↑u⁻¹) * s₂) ^ n = 1 := by
    rw [mul_pow, ← hr₂, ← map_pow, ← map_mul, ← map_pow, ← map_mul, ← mul_pow, Units.inv_mul,
      one_pow, map_one, map_one]
  obtain ⟨b₁, hb₁⟩ := exists_isRootFn_of_pow_eq_one hζ (pullback.fst j₁ p ≫ j₁ ≫ z ≫ k₀) h1
  obtain ⟨b₂, hb₂⟩ := exists_isRootFn_of_pow_eq_one hζ (pullback.fst j₂ p ≫ j₂ ≫ z ≫ k₀) h2
  refine isCoboundary_of_two_cover j₁ j₂ hcov ((hs₁.constFn_mul _).hasPrimitive hζ hb₁)
    ((hs₂.constFn_mul _).hasPrimitive hζ hb₂) fun y₁ y₂ hy ↦ ?_
  have h3 : b₁.comp v₁.base.hom = b₂.comp v₂.base.hom := by
    have f₁ := hb₁.comp v₁
    have f₂ := hb₂.comp v₂
    have e : v₁.appTop.hom (constFn (pullback.fst j₁ p) (algebraMap A R₁ ↑u⁻¹) * s₁) =
        v₂.appTop.hom (constFn (pullback.fst j₂ p) (algebraMap A R₂ ↑u⁻¹) * s₂) := by
      rw [map_mul, map_mul, hs, appTop_constFn_chart v₁ hv₁, appTop_constFn_chart v₂ hv₂]
      congr 2
      exact (ρ₁.commutes _).trans (ρ₂.commutes _).symm
    rw [reassoc_of% hv₁, reassoc_of% H₁, e] at f₁
    rw [reassoc_of% hv₂, reassoc_of% H₂] at f₂
    exact f₁.injective hζ f₂
  obtain ⟨y, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ hy
  let q₁ := pullback.fst (pullback.snd j₁ p) (pullback.snd j₂ p)
  let q₂ := pullback.snd (pullback.snd j₁ p) (pullback.snd j₂ p)
  have hq : q₁ ≫ pullback.snd j₁ p = q₂ ≫ pullback.snd j₂ p := pullback.condition
  have hq' : (q₁ ≫ pullback.fst j₁ p) ≫ j₁ = (q₂ ≫ pullback.fst j₂ p) ≫ j₂ := by
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, reassoc_of% hq]
  let θ : pullback (pullback.snd j₁ p) (pullback.snd j₂ p) ⟶ pullback j₃ p :=
    pullback.lift (H.lift _ _ hq') (q₁ ≫ pullback.snd j₁ p) (by
      rw [← H₁, H.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition])
  have hθ₁ : θ ≫ v₁ = q₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₁, pullback.lift_fst_assoc, H.lift_fst]
    · rw [Category.assoc, hv₁', pullback.lift_snd]
  have hθ₂ : θ ≫ v₂ = q₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₂, pullback.lift_fst_assoc, H.lift_snd]
    · rw [Category.assoc, hv₂', pullback.lift_snd, hq]
  have h4 := congrArg (fun f : C(_, ZMod n) ↦ f (θ y)) h3
  have h5 : v₁ (θ y) = q₁ y := congrArg (fun f : _ ⟶ pullback j₁ p ↦ f y) hθ₁
  have h6 : v₂ (θ y) = q₂ y := congrArg (fun f : _ ⟶ pullback j₂ p ↦ f y) hθ₂
  refine Eq.trans (congrArg b₁ h5).symm (Eq.trans h4 (congrArg b₂ h6))

end TwoCharts

end AlgebraicGeometry.ContCocycle
