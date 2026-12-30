/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandTower
public import MathlibExt.RingTheory.AdicCompletion.ModuleFinite

/-!
# Frobenius on the root tower modulo a prime

Let `R` be a complete Noetherian local ring with perfect residue field, and let `p` be a prime in
its maximal ideal. If the list `ys` contains elements generating the maximal ideal modulo `p`, then
every element of the iterated root tower on `ys` is a `p`-th power modulo `p`
(`surj_mod_of_generators`).

Source: B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, proof of Proposition 5.2, unramified case).
-/

open IsLocalRing Polynomial

namespace DirectSummandAux.Internal.RootTower

universe u

private theorem generate_mod (R Q : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)]
    [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q] (p : ℕ) (hp : p.Prime) [CharP Q p]
    (hm : (p : R) ∈ maximalIdeal R) (q : R →+* Q) (hq : Function.Surjective q)
    (xs : List R) (hgen : Ideal.span (Set.range fun i : Fin xs.length => q (xs.get i)) =
      (maximalIdeal R).map q) (T : Subring Q) (hpow : ∀ x : Q, x ^ p ∈ T)
    (hxs : ∀ z ∈ xs, q z ∈ T) : ∀ x : Q, x ∈ T := by
  have : ExpChar Q p := .prime hp
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (residue R), residue_eq_zero_iff]
    exact hm)
  have : ExpChar (ResidueField R) p := .prime hp
  let f := (frobenius Q p).comp q
  let : Algebra R Q := f.toAlgebra
  let z := fun i : Fin xs.length => q (xs.get i)
  let M := maximalIdeal Q
  let A := Algebra.adjoin R (Set.range z)
  have he : Ideal.span (Set.range z) = M := hgen.trans (map_maximalIdeal_of_surjective q hq)
  have hf (r : R) : algebraMap R Q r = (q r) ^ p := rfl
  have hint (y : Q) : IsIntegral R y := by
    obtain ⟨r, rfl⟩ := hq y
    apply IsIntegral.of_pow hp.pos
    rw [← hf]
    exact isIntegral_algebraMap
  have : Module.Finite R A := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range z) (fun y _ => hint y)
  have : IsAdicComplete (maximalIdeal R) A := IsAdicComplete.of_module_finite _
  let J := (maximalIdeal R).map (algebraMap R Q)
  have hJ : J ≤ M := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr => Ideal.mem_comap.mpr ?_
    rw [hf]
    have hr' : q r ∈ M := by
      rw [show M = (maximalIdeal R).map q from (map_maximalIdeal_of_surjective q hq).symm]
      exact Ideal.mem_map_of_mem q hr
    exact Ideal.pow_mem_of_mem _ hr' _ hp.pos
  have : IsHausdorff (maximalIdeal R) Q := IsHausdorff.map_algebraMap_iff.mp
    (IsHausdorff.of_le_jacobson J Q (by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact hJ))
  have hrad : M ≤ J.radical := by
    rw [← he, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨p, ?_⟩
    have hi : z i ∈ (maximalIdeal R).map q := hgen.le (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨r, hr, hr'⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hi
    rw [← hr', ← hf]
    exact Ideal.mem_map_of_mem _ hr
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have approx (k : ℕ) (y : Q) : ∃ b ∈ A, y - b ∈ M ^ k := by
    induction k generalizing y with
    | zero => exact ⟨0, A.zero_mem, by simp⟩
    | succ k ih =>
      obtain ⟨r, rfl⟩ := hq y
      obtain ⟨u, hu⟩ := surjective_frobenius (ResidueField R) p (residue R r)
      obtain ⟨s, rfl⟩ := residue_surjective u
      have hs : r - s ^ p ∈ maximalIdeal R := by
        rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
        exact hu.symm
      have ht : q r - algebraMap R Q s ∈ Ideal.span (Set.range z) := by
        rw [hf, ← map_pow, ← map_sub, hgen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
      choose b hb hbk using fun i => ih (c i)
      have hz (i) : z i ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
      refine ⟨algebraMap R Q s + ∑ i, b i * z i,
        A.add_mem (A.algebraMap_mem _) (A.sum_mem fun i _ => A.mul_mem (hb i) (hz i)), ?_⟩
      rw [← sub_sub, ← hc, ← Finset.sum_sub_distrib, pow_succ]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [← sub_mul]
      exact Ideal.mul_mem_mul (hbk i) (he.le (Ideal.subset_span ⟨i, rfl⟩))
  have hsurj : Function.Surjective A.val.toLinearMap := by
    apply surjective_of_mkQ_comp_surjective (I := maximalIdeal R)
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, hby⟩ := approx n y
    refine ⟨⟨b, hb⟩, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    rw [Ideal.smul_top_eq_map]
    exact hn hby
  intro x
  obtain ⟨b, rfl⟩ := hsurj x
  change b.val ∈ T
  refine Algebra.adjoin_induction (p := fun y _ => y ∈ T) ?_ ?_ ?_ ?_ b.property
  · rintro _ ⟨i, rfl⟩
    exact hxs _ (xs.get_mem i)
  · exact fun r => hpow (q r)
  · exact fun _ _ _ _ h₁ h₂ => T.add_mem h₁ h₂
  · exact fun _ _ _ _ h₁ h₂ => T.mul_mem h₁ h₂

private theorem all_roots_mem {R : Type u} [CommRing R] (p : ℕ) (xs : List R)
    {D : Type*} [CommRing D] [ExpChar D p] (f : chain p xs →+* D) (h : ∀ r : R,
      f (algebraMap R (chain p xs) r) ∈ (frobenius D p).range) :
    ∀ x, f x ∈ (frobenius D p).range := by
  induction xs with
  | nil => exact fun x => h x
  | cons w ws ih =>
    let B := chain p ws
    let y := algebraMap R B w
    let E := Carrier p y
    let g : E →+* D := f
    have hB : ∀ b : B, g (algebraMap B E b) ∈ (frobenius D p).range :=
      ih (g.comp (algebraMap B E)) h
    intro x
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk (transition p y) x
    let v := g.comp (incl p y n).toRingHom
    change v a ∈ (frobenius D p).range
    have ha : a ∈ Algebra.adjoin B {AdjoinRoot.root (poly p y n)} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]
      exact Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun t _ => v t ∈ (frobenius D p).range) ?_ ?_ ?_ ?_ ha
    · rintro _ (rfl : _ = _)
      refine ⟨g (root p y (n + 1)), ?_⟩
      change (g (root p y (n + 1))) ^ p = g (root p y n)
      rw [← map_pow, root_succ]
    · intro r
      change g (incl p y n (algebraMap B (Stage p y n) r)) ∈ _
      rw [AlgHom.commutes]
      exact hB r
    · intro t u _ _ h₁ h₂
      rw [map_add]
      exact (frobenius D p).range.add_mem h₁ h₂
    · intro t u _ _ h₁ h₂
      rw [map_mul]
      exact (frobenius D p).range.mul_mem h₁ h₂

/-- Frobenius is onto mod `p` on the tower for `𝔪` if `R` is complete with perfect residue field. -/
public theorem surj_mod_of_generators (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)]
    (p : ℕ) (hp : p.Prime) (hm : (p : R) ∈ maximalIdeal R) (xs ys : List R)
    (hsub : ∀ z ∈ xs, z ∈ ys)
    (hgen : Ideal.span (Set.range fun i : Fin xs.length =>
        Ideal.Quotient.mk (Ideal.span {(p : R)}) (xs.get i)) =
      (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    let B := chain p ys
    ∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p := by
  intro B
  let I := Ideal.span {(p : R)}
  let Q := R ⧸ I
  let J := Ideal.span {(p : B)}
  let D := B ⧸ J
  let f := Ideal.Quotient.mk J
  have : Fact p.Prime := ⟨hp⟩
  have : Module.FaithfullyFlat R B := chain_flat p hp.pos _
  have : CharP Q p := CharP.quotient R p hm
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hm)
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have hpB : (p : B) ∈ nonunits B := by
    intro hu
    have h1 : (1 : R) ∈ ((maximalIdeal R).map (algebraMap R B)).comap (algebraMap R B) := by
      apply Ideal.mem_comap.mpr
      have hu' : IsUnit (algebraMap R B (p : R)) := by rw [map_natCast]; exact hu
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap R B) hm) hu']
      exact Submodule.mem_top
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have : CharP D p := CharP.quotient B p hpB
  let g := f.comp (algebraMap R B)
  have hI : I ≤ RingHom.ker g := (Ideal.span_singleton_le_iff_mem _).mpr (by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero D p])
  let j : Q →+* D := Ideal.Quotient.lift I g (fun r hr => RingHom.mem_ker.mp (hI hr))
  let T := (frobenius D p).range.comap j
  have base (r : R) : f (algebraMap R B r) ∈ (frobenius D p).range := by
    change Ideal.Quotient.mk I r ∈ T
    apply generate_mod R Q p hp hm (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective xs hgen T
    · intro x
      exact ⟨j x, (map_pow j x p).symm⟩
    · intro z hz
      obtain ⟨a, ha, hs⟩ := chain_roots p ys z (hsub z hz)
      refine ⟨f (a 1), ?_⟩
      change f (a 1) ^ p = f (algebraMap R B z)
      rw [← map_pow, hs 0, ha]
  intro x
  obtain ⟨y, hy⟩ := all_roots_mem p ys f base x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨b, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]
  exact hy.symm

end DirectSummandAux.Internal.RootTower
