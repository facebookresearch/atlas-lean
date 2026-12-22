/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Idele
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# A sequence distinguishing the adele and idele topologies

A prime inserted at just its own finite coordinate is integral everywhere. Thus coordinatewise
convergence in the product of the integer rings gives convergence in the adele ring. Inverting
the prime at that coordinate takes it outside the open product of the integer rings.

## References

* A. Sutherland, MIT 18.785, Fall 2021, Lecture 26, Examples 26.1 and 26.4, pp. 1–2,
  <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec26.pdf>.
-/

namespace NumberField

open Filter IsDedekindDomain Rat.HeightOneSpectrum
open scoped Topology RestrictedProduct

private abbrev V := HeightOneSpectrum ℤ
private abbrev K (w : V) := w.adicCompletion ℚ
private noncomputable abbrev O (w : V) := w.adicCompletionIntegers ℚ
private abbrev A := AdeleRing ℤ ℚ
private abbrev I := TopologicalIdeleGroup ℤ ℚ
private noncomputable abbrev E := TopologicalIdeleGroup.unitsEquiv ℤ ℚ
private instance rasInst1 (w : V) : CharZero (K w) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (K w)).injective
private instance rasInst2 (w : V) : Fact (primesEquiv w).val.Prime := ⟨(primesEquiv w).property⟩
private noncomputable def primeUnit (w : V) : (K w)ˣ :=
  Units.mk0 (natGenerator w : K w) (Nat.cast_ne_zero.mpr (prime_natGenerator w).ne_zero)
private noncomputable def spike (w : V) : I := by
  classical exact (1,RestrictedProduct.mulSingle (localIntegralUnitSubgroup ℤ ℚ) w (primeUnit w))
private noncomputable abbrev unit (w : V) : Aˣ := E.symm (spike w)
open scoped Classical in
private lemma coord (v w : V) : ((unit v).val.2 w) = if w=v then (natGenerator w : K w) else 1 := by
  classical
  change (Pi.mulSingle (M := fun w : V ↦ (K w)ˣ) v (primeUnit v) w).val = _
  split <;> rename_i h
  · subst v; simp [primeUnit]
  · simp [Pi.mulSingle_eq_of_ne h]
private lemma inv_bad (w : V) : ((natGenerator w : K w)⁻¹) ∉ O w := by
  intro h; have H := (adicCompletion.padicEquiv_bijOn w).mapsTo h
  change ‖adicCompletion.padicEquiv w (natGenerator w : K w)⁻¹‖ ≤ 1 at H
  rw [map_inv₀,map_natCast,norm_inv] at H
  change ‖((primesEquiv w : Nat.Primes) : ℚ_[primesEquiv w])‖⁻¹ ≤ 1 at H
  rw [Padic.norm_p,inv_inv] at H
  exact (not_le_of_gt (by exact_mod_cast (prime_natGenerator w).one_lt)) H
private lemma inO (v w : V) : (unit v).val.2 w ∈ O w := by
  classical rw [coord]; split <;> simp
private lemma integral_limit : Tendsto (fun v : V ↦ (unit v).val.2) cofinite (𝓝 1) := by
  classical
  let lift (v : V) : ∀ w, O w := fun w ↦ ⟨_,inO v w⟩
  have ht : Tendsto lift cofinite (𝓝 1) := by
    apply tendsto_pi_nhds.mpr; intro w
    apply tendsto_const_nhds.congr'; filter_upwards [show ∀ᶠ v : V in cofinite, v ≠ w from
      eventually_cofinite_ne w] with v hv
    exact Subtype.ext (by change (1 : K w) = (unit v).val.2 w; simp [coord,hv.symm])
  exact (RestrictedProduct.isEmbedding_structureMap (R := K) (A := fun w ↦ (O w : Set (K w)))
    (𝓕 := cofinite)).continuous.continuousAt.tendsto.comp ht

/-- **Prime spikes distinguish the rational adele and idele topologies.**
For each nonzero prime ideal $v$ of the integers, write $p$ for its positive prime generator.
There are adelic units $a_v$ with infinite component one and finite components one except for
$p$ at $v$. As $v$ leaves every finite set of primes, $a_v$ converges to one in the adele
ring but $a_v^{-1}$ does not. In the restricted-product idele topology, $a_v$ does not
converge to one either.

Source: A. Sutherland, MIT 18.785, Fall 2021, Lecture 26, Examples 26.1 and 26.4, pp. 1–2,
<https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec26.pdf>.
The coordinate and convergence assertions use the actual rational adele ring and idele group. -/
public theorem rational_adele_prime_spikes :
    ∃ a : HeightOneSpectrum ℤ → (AdeleRing ℤ ℚ)ˣ,
      (∀ v, (a v).val.1 = 1 ∧ (a v).val.2 v = Rat.HeightOneSpectrum.natGenerator v ∧
        ∀ w, w ≠ v → (a v).val.2 w = 1) ∧
      Tendsto (fun v ↦ (a v).val) cofinite (𝓝 1) ∧
      ¬Tendsto (fun v ↦ ((a v)⁻¹).val) cofinite (𝓝 1) ∧
      ¬Tendsto (fun v ↦ TopologicalIdeleGroup.unitsEquiv ℤ ℚ (a v)) cofinite (𝓝 1) := by
  classical
  have : Infinite V := (primesEquiv (R := ℤ)).infinite_iff.mpr inferInstance
  refine ⟨unit,fun v ↦ ⟨rfl,by simp [coord],fun w h ↦ by simp [coord,h]⟩,?_,?_,?_⟩
  · exact tendsto_const_nhds.prodMk_nhds integral_limit
  · intro H
    have op := RestrictedProduct.isOpen_forall_mem (R := K) (A := fun w ↦ (O w : Set (K w)))
      (fun _ ↦ Valued.isOpen_valuationSubring _)
    have hh := (continuous_snd.tendsto (1:A)).comp H
    have he := hh.eventually (op.mem_nhds (x := (1 : FiniteAdeleRing ℤ ℚ)) (fun w ↦ (O w).one_mem))
    obtain ⟨v,hv⟩ := he.exists; apply inv_bad v
    have hv' := hv v
    change ((Pi.mulSingle (M := fun w : V ↦ (K w)ˣ) v (primeUnit v) v)⁻¹ : (K v)ˣ).val ∈ O v at hv'
    simpa [primeUnit] using hv'
  · intro H
    have op := RestrictedProduct.isOpen_forall_mem (R := fun w : V ↦ (K w)ˣ)
      (A := fun w ↦ (localIntegralUnitSubgroup ℤ ℚ w : Set (K w)ˣ))
      (FiniteIdeleGroup.isOpen_localIntegralUnitSubgroup ℤ ℚ)
    have hh := (continuous_snd.tendsto (1:I)).comp H
    have he := hh.eventually (op.mem_nhds (x := (1 : FiniteIdeleGroup ℤ ℚ))
      (fun w ↦ (localIntegralUnitSubgroup ℤ ℚ w).one_mem))
    obtain ⟨v,hv⟩ := he.exists; apply inv_bad v
    have hsp : E (unit v) = spike v := E.apply_symm_apply _
    change ∀ w, (E (unit v)).2 w ∈ localIntegralUnitSubgroup ℤ ℚ w at hv
    rw [hsp] at hv; have hv' := ((mem_localIntegralUnitSubgroup ℤ ℚ).mp (hv v)).2
    change ((Pi.mulSingle (M := fun w : V ↦ (K w)ˣ) v (primeUnit v) v)⁻¹ : (K v)ˣ).val ∈ O v at hv'
    simpa [primeUnit] using hv'

end NumberField
