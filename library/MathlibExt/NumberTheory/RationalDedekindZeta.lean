/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

/-!
# The rational field's ideal counting series

Transport ideals through the integral-closure equivalence with the integers. The norm
fiber at each positive integer is a singleton; hence the ideal series is Riemann's on its
half-plane of convergence. Its meromorphic continuation is not the totalized Dirichlet
sum evaluated away from that half-plane.
-/

namespace MathlibExt.NumberTheory
open NumberField NumberField.Units NumberField.InfinitePlace Filter
open scoped NumberField Topology

/-- **Rational ideal counts identify the Dedekind zeta series and its residue one.**
There is exactly one ideal for each positive norm. The regulator in rank zero is one,
there are two torsion units, and the continuation by Riemann zeta has residue one.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 19,
Example 19.2, p. 2, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes19.pdf>. -/
public theorem rational_dedekind_zeta_coefficients_and_residue_one :
    (∀ n : ℕ, 0 < n → ∃! J : Ideal (𝓞 ℚ), J.absNorm = n) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta ℚ s = riemannZeta s) ∧
      regulator ℚ = 1 ∧ torsionOrder ℚ = 2 ∧ dedekindZeta_residue ℚ = 1 ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  classical
  let e := Rat.ringOfIntegersEquiv
  have norm (I : Ideal (𝓞 ℚ)) : (I.map e.toRingHom).absNorm = I.absNorm := by
    rw [Ideal.absNorm_apply,Ideal.absNorm_apply,Submodule.cardQuot_apply,Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I _ e rfl).symm.toEquiv
  have ex (n : ℕ) : ∃! J : Ideal (𝓞 ℚ), J.absNorm = n := by
    let J := Ideal.span {(n:𝓞 ℚ)}
    have mJ : J.map e.toRingHom = Ideal.span {(n:ℤ)} := by simp [J,Ideal.map_span,Set.image_singleton]
    have N : J.absNorm=n := by rw [← norm,mJ,Ideal.absNorm_span_natCast]; simp
    refine ⟨J,N,fun I hI ↦ ?_⟩
    have eq : I.map e.toRingHom = J.map e.toRingHom := by
      rw [mJ,← hI,← norm I]; exact (Int.ideal_span_absNorm_eq_self _).symm
    have hj := congrArg (Ideal.comap e.toRingHom) eq
    change Ideal.comap e.toRingHom (Ideal.map e.toRingHom I) =
      Ideal.comap e.toRingHom (Ideal.map e.toRingHom J) at hj
    have bij : Function.Bijective e.toRingHom := e.bijective
    rwa [I.comap_map_of_bijective e.toRingHom bij, J.comap_map_of_bijective e.toRingHom bij] at hj
  have zeta (s : ℂ) (hs : 1 < s.re) : dedekindZeta ℚ s=riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]; apply LSeries_congr; intro n _
    have unique : Unique {I : Ideal (𝓞 ℚ) // I.absNorm=n} := {
      default := ⟨(ex n).choose, (ex n).choose_spec.1⟩,
      uniq := fun a ↦ Subtype.ext ((ex n).choose_spec.2 a a.2)}
    simp
  have emptyI : IsEmpty {w : InfinitePlace ℚ // w ≠ dirichletUnitTheorem.w₀} := by
    exact ⟨fun w ↦ w.2 (Subsingleton.elim _ _)⟩
  have reg : regulator ℚ=1 := by
    simpa [Matrix.det_isEmpty] using regulator_eq_det' (K := ℚ)
  have T := torsionOrder_eq_two_of_odd_finrank (K := ℚ) (by simp)
  refine ⟨fun n _ ↦ ex n,zeta,reg,T,?_,riemannZeta_residue_one⟩
  have limit := tendsto_sub_one_mul_dedekindZeta_nhdsGT ℚ
  have rr : Tendsto (fun s : ℝ ↦ ((s:ℂ)-1)*riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
    apply riemannZeta_residue_one.comp
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_,?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1:ℝ))] with x hx
      change (x:ℂ) ≠ 1; exact_mod_cast (ne_of_gt (show 1<x from hx))
  have eq := tendsto_nhds_unique limit (rr.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; rw [zeta _ (by simpa using hx)]))
  exact_mod_cast eq

end MathlibExt.NumberTheory
