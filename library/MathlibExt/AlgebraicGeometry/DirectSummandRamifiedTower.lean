/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
import MathlibExt.AlgebraicGeometry.DirectSummandFlatOfModP
public import MathlibExt.AlgebraicGeometry.DirectSummandCompleteFlat
public import MathlibExt.AlgebraicGeometry.DirectSummandFrobenius
public import MathlibExt.AlgebraicGeometry.DirectSummandRootNormal

/-!
# Flat root towers over ramified regular local rings

A complete regular local ring of characteristic zero whose residue field is perfect of
characteristic `p` has a faithfully flat perfectoid algebra, also when `p` lies in the square of
the maximal ideal.

If `p` lies in the maximal ideal of a Noetherian local ring, the `p`-adic completion of a
faithfully flat algebra is faithfully flat.

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Proposition 5.2, ramified case).

Source: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4,
2022, Remark 3.11 and Theorem 7.14).
-/

open IsLocalRing

namespace DirectSummandAux.Internal

universe u

/-- The `p`-adic completion of a faithfully flat algebra stays faithfully flat, for `p ∈ 𝔪`. -/
public theorem complete_faithfullyFlat (R B : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    (p : ℕ) (hm : (p : R) ∈ maximalIdeal R) :
    Module.FaithfullyFlat R (AdicCompletion (Ideal.span {(p : B)}) B) := by
  let I := Ideal.span {(p : B)}
  let P := AdicCompletion I B
  let M := (maximalIdeal R).map (algebraMap R B)
  have hI : I ≤ M := (Ideal.span_singleton_le_iff_mem _).mpr (by
    simpa using (Ideal.mem_map_of_mem (algebraMap R B) hm))
  have hM : (1 : B) ∉ M := by
    intro h
    have h1 : (1 : R) ∈ M.comap (algebraMap R B) := Ideal.mem_comap.mpr (by simpa using h)
    rw [show M = (maximalIdeal R).map (algebraMap R B) from rfl,
      Ideal.comap_map_eq_self_of_faithfullyFlat] at h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have : Module.Flat R P := complete_flat R B p
  constructor
  intro m hmax htop
  rw [eq_maximalIdeal hmax, Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff,
    IsScalarTower.algebraMap_eq R B P, ← Ideal.map_map] at htop
  let e := AdicCompletion.evalOneₐ I
  have hle : M.map (algebraMap B P) ≤ (M.map (Ideal.Quotient.mk I)).comap e := by
    refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
    apply Ideal.mem_comap.mpr
    apply Ideal.mem_comap.mpr
    rw [e.commutes, Ideal.Quotient.algebraMap_eq]
    exact Ideal.mem_map_of_mem _ hb
  have h : (1 : P) ∈ M.map (algebraMap B P) := (Ideal.eq_top_iff_one _).mp htop
  have h' := Ideal.mem_comap.mp (hle h)
  rw [map_one] at h'
  exact hM ((Ideal.mem_quotient_iff_mem hI).mp (by simpa using h'))

/-- The perfectoid conditions up to a unit pass to the `p`-adic completion. -/
public theorem complete_frobenius (R B : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [IsNoetherianRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    (p : ℕ) (hp : p.Prime) (π : B) (hπ : Associated (π ^ p) (p : B))
    (hs : ∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p)
    (hk : ∀ x : B, (p : B) ∣ x ^ p → π ∣ x) :
    let P := AdicCompletion (Ideal.span {(p : B)}) B
    IsRegular (p : P) ∧ IsAdicComplete (Ideal.span {(p : P)}) P ∧
    (∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p) ∧
    ∀ x : P, (p : P) ∣ x ^ p → algebraMap B P π ∣ x := by
  let P := AdicCompletion (Ideal.span {(p : B)}) B
  have : Module.Flat R P := complete_flat R B p
  refine ⟨?_, completion_surj_ker p π ((dvd_pow_self π hp.ne_zero).trans hπ.dvd) hs hk⟩
  apply isLeftRegular_iff_isRegular.mp
  rw [← map_natCast (algebraMap R P)]
  exact IsSMulRegular.of_flat (IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero))

private theorem exists_uniformizer (R B : Type*) [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Algebra.IsIntegral R B] (p : ℕ) (hp : p.Prime)
    (hm : (p : R) ∈ maximalIdeal R) (xs : List R) (hgen : Ideal.ofList xs = maximalIdeal R)
    (hroot : ∀ z ∈ xs, ∃ t : B, t ^ p = algebraMap R B z)
    (hs : ∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p) :
    ∃ π : B, Associated (π ^ p) (p : B) := by
  let J := Ring.jacobson B
  let f := algebraMap R B
  have approx (a : R) (ha : a ∈ Ideal.ofList xs) :
      ∃ y ∈ J, ∃ d ∈ J, f a = y ^ p + (p : B) * d := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht⟩ := hroot z hz
      have htJ : t ∈ J := by
        rw [show J = _ from Ring.jacobson_eq_sInf_isMaximal B]
        refine Ideal.mem_sInf.mpr fun M hM => ?_
        have : M.IsMaximal := hM
        apply this.isPrime.mem_of_pow_mem p
        rw [ht]
        change z ∈ M.under R
        rw [eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)]
        exact hgen.le (Ideal.subset_span hz)
      exact ⟨t, htJ, 0, J.zero_mem, by simp [ht, f]⟩
    | zero => exact ⟨0, J.zero_mem, 0, J.zero_mem, by simp [hp.ne_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, d, hd, he⟩ := ha
      obtain ⟨y, hy, c, hc, hf⟩ := hb
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x y
      refine ⟨x + y, J.add_mem hx hy, d + c - x * y * r,
        J.sub_mem (J.add_mem hd hc) (J.mul_mem_right _ (J.mul_mem_right _ hx)), ?_⟩
      rw [map_add, he, hf, hr]
      ring
    | smul a b _ hb =>
      obtain ⟨y, hy, d, hd, he⟩ := hb
      obtain ⟨x, c, hc⟩ := hs (f a)
      refine ⟨x * y, J.mul_mem_left _ hy, f a * d + c * y ^ p,
        J.add_mem (J.mul_mem_left _ hd) (J.mul_mem_left _
          (Ideal.pow_mem_of_mem _ hy _ hp.pos)), ?_⟩
      rw [smul_eq_mul, map_mul, he, mul_pow]
      linear_combination y ^ p * hc
  obtain ⟨π, _, d, hd, he⟩ := approx (p : R) (hgen.ge hm)
  rw [map_natCast] at he
  have hu : IsUnit (d * (-1) + 1) := Ring.mem_jacobson_iff.mp hd (-1)
  refine ⟨π, ?_⟩
  have hπ : π ^ p = (p : B) * (d * (-1) + 1) := by linear_combination -he
  rw [hπ]
  exact associated_mul_unit_left _ _ hu

/-- A complete regular local ring of mixed characteristic with perfect residue field admits
an algebra satisfying the generalized perfectoid Frobenius criterion, faithfully flat over it. -/
private theorem generalized_tower (R : Type u) [CommRing R] [IsRegularLocalRing R] [CharZero R]
    [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] (p : ℕ) (hp : p.Prime)
    (hm : (p : R) ∈ maximalIdeal R) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra R P) (π : P),
      Module.FaithfullyFlat R P ∧ Associated (π ^ p) (p : P) ∧ IsRegular (p : P) ∧
      IsAdicComplete (Ideal.span {(p : P)}) P ∧ (∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p) ∧
      ∀ x : P, (p : P) ∣ x ^ p → π ∣ x := by
  classical
  have := IsRegularLocalRing.isDomain R
  obtain ⟨s, hlen, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal R))
  let xs := s.toList
  have hgen : Ideal.ofList xs = maximalIdeal R := by
    have he : {x | x ∈ xs} = (s : Set R) := by ext; simp [xs]
    rw [Ideal.ofList, he]
    exact hspan
  let B := RootTower.chain p xs
  have : Module.FaithfullyFlat R B := RootTower.chain_flat p hp.pos xs
  obtain ⟨hint, hdvd⟩ := RootTower.integral_and_pow_dvd p hp xs hgen (by simp [xs, hlen])
  have hs : ∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p := by
    apply RootTower.surj_mod_of_generators R p hp hm xs xs (fun _ h => h)
    let q := Ideal.Quotient.mk (Ideal.span {(p : R)})
    have he : Set.range (fun i : Fin xs.length => q (xs.get i)) = q '' {z | z ∈ xs} := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, xs.get_mem i, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
        exact ⟨i, rfl⟩
    rw [he, ← Ideal.map_span, ← hgen]
  have hr (z : R) (hz : z ∈ xs) : ∃ t : B, t ^ p = algebraMap R B z := by
    obtain ⟨a, h₀, h₁⟩ := RootTower.chain_roots p xs z hz
    exact ⟨a 1, (h₁ 0).trans h₀⟩
  obtain ⟨π, hπ⟩ := exists_uniformizer R B p hp hm xs hgen hr hs
  let P := AdicCompletion (Ideal.span {(p : B)}) B
  refine ⟨P, inferInstance, inferInstance, algebraMap B P π, complete_faithfullyFlat R B p hm,
    ?_, complete_frobenius R B p hp π hπ hs (fun x h => hdvd π x (hπ.dvd.trans h))⟩
  simpa only [map_pow, map_natCast] using hπ.map (algebraMap B P)

/-- A perfectoid cover of a mixed-characteristic complete regular `R` with perfect residue field. -/
public theorem ramified_tower (R : Type u) [CommRing R] [IsRegularLocalRing R] [CharZero R]
    [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] (p : ℕ) (hp : p.Prime)
    (hm : (p : R) ∈ maximalIdeal R) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (a : ℕ → A),
      Perfectoid p a ∧ Module.FaithfullyFlat R A := by
  obtain ⟨P, _, _, π, _, hπ, hreg, hc, hs, hk⟩ := generalized_tower R p hp hm
  exact exists_perfectoid_cover R P p hp π hπ hreg hc hs hk

end DirectSummandAux.Internal
