/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Frobenius on the equal-characteristic period annulus

The coefficient Frobenius fixes the series variable and raises the other generator of the
period ideal to its residue-field power. Thus the ideal and its image define the same adic
topology and have the same vanishing locus for each generator.

Sources: Fargues and Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459v4, Definition I.2.2 and §II.1.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels

-- A power of the image of the period ideal lies in the original ideal. Taking further
-- powers gives continuity for the full adic topology, including for the inverse Frobenius.
private theorem continuous_periodHom {R : Type*} [CommRing R] [TopologicalSpace R]
    (t v : R) (hI : IsAdic (Ideal.span {t, v})) (f : R →+* R) (ht : f t = t)
    {m n : ℕ} (hn : 0 < n) (hv : f v ^ m = v ^ n) : Continuous f := by
  let I : Ideal R := Ideal.span {t, v}
  have hfg : I.FG := Submodule.fg_span ((Set.finite_singleton v).insert t)
  have hmap : I.map f ≤ I.radical := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      change f t ∈ I.radical
      rw [ht]
      exact Ideal.le_radical (Ideal.subset_span (by simp))
    · have hxv : x = v := Set.mem_singleton_iff.mp h
      subst x
      change f v ∈ I.radical
      refine ⟨m, ?_⟩
      rw [hv]
      exact I.pow_mem_of_mem (Ideal.subset_span (by simp)) n hn
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmap (Ideal.FG.map hfg f)
  rw [continuous_iff_continuousAt]
  intro a
  apply ((hI.hasBasis_nhds a).tendsto_iff (hI.hasBasis_nhds (f a))).mpr
  intro i _
  have hpow : (I ^ (N * i)).map f ≤ I ^ i := by
    rw [Ideal.map_pow, pow_mul]
    exact Ideal.pow_right_mono hN i
  refine ⟨N * i, trivial, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨f z, Ideal.map_le_iff_le_comap.mp hpow hz, (map_add f a z).symm⟩

private def spaHomeomorph {R : Type*} [CommRing R] [TopologicalSpace R] (e : R ≃+* R)
    (he : Continuous e) (hi : Continuous e.symm) : Spa (⊤ : Subring R) ≃ₜ Spa (⊤ : Subring R) where
  toFun := spaComap e.toRingHom he (fun _ _ ↦ trivial)
  invFun := spaComap e.symm.toRingHom hi (fun _ _ ↦ trivial)
  left_inv x := by
    apply Subtype.ext
    change comap e.symm.toRingHom (comap e.toRingHom x.val) = x.val
    rw [← comap_comp, e.toRingHom_comp_symm_toRingHom, comap_id]
  right_inv x := by
    apply Subtype.ext
    change comap e.toRingHom (comap e.symm.toRingHom x.val) = x.val
    rw [← comap_comp, e.symm_toRingHom_comp_toRingHom, comap_id]
  continuous_toFun := continuous_spaComap _ he _
  continuous_invFun := continuous_spaComap _ hi _

/-- Frobenius on the points of the annulus: for a prime $p$, a finite field $k$ of characteristic
$p$ with $\#k = p^f$ (`C`) and a perfectoid base `S` (a characteristic-$p$ perfectoid pair
$(R, R^+)$ with $R^+$ a perfect $k$-algebra and a pseudo-uniformizer $\varpi \in R^+$), a
self-homeomorphism of the annulus $Y_S$ (the points of $\operatorname{Spa} R^+[[t]]$ at which $t$
and $\varpi$ do not vanish) that sends each point to its pullback along the Frobenius of $R^+[[t]]$
(the coefficientwise $\#k$-th power, fixing $t$). -/
public noncomputable def annularFrobeniusPoints
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
    (C : ResidueData p k) (S : Base p k C) : FrobeniusPoints p k C S := by
  let e := frobenius p k C S
  let t := prime p k C S
  let v := baseCoefficient p k C S S.varpi
  have hadic : IsAdic (Ideal.span {t, v}) := rfl
  have ht : e t = t := frobenius_prime p k C S
  have hv : e v = v ^ Nat.card k :=
    (frobenius_baseCoefficient p k C S S.varpi).trans (map_pow PowerSeries.C _ _)
  have hq : 0 < Nat.card k := Finite.card_pos
  have he : Continuous e := continuous_periodHom t v hadic e.toRingHom ht hq (m := 1) (by
    change e v ^ 1 = v ^ Nat.card k
    rwa [pow_one])
  have hi : Continuous e.symm := continuous_periodHom t v hadic e.symm.toRingHom
    (e.symm_apply_eq.mpr ht.symm) (n := 1) Nat.zero_lt_one (m := Nat.card k) (by
      change e.symm v ^ Nat.card k = v ^ 1
      rw [pow_one, ← map_pow, ← hv, e.symm_apply_apply])
  refine ⟨(spaHomeomorph e he hi).subtype (fun x ↦ ?_), fun _ ↦ rfl⟩
  change (¬ x.val.relation.vle t 0 ∧ ¬ x.val.relation.vle v 0) ↔
    (¬ x.val.relation.vle (e t) (e 0) ∧ ¬ x.val.relation.vle (e v) (e 0))
  rw [map_zero, ht, hv]
  let _ := x.val.relation
  have h := (inferInstance : (ValuativeRel.supp (Ring p k C S)).IsPrime).pow_mem_iff_mem
    (r := v) (Nat.card k) hq
  exact and_congr Iff.rfl h.not.symm

end WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels
