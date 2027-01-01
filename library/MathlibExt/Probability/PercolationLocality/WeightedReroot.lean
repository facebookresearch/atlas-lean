/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BondTransport

/-! # Rerooting in a finite cluster with probabilities proportional to modular weight -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation
open scoped NNReal ENNReal

private noncomputable def share {V : Type*} (D : V → V → ℝ) (K : Finset V) (x y : V) : ℝ≥0∞ := by
  classical
  exact if y ∈ K then ENNReal.ofReal (D x y / ∑ z ∈ K, D x z) else 0

private theorem share_sum {V : Type*} {D : V → V → ℝ} (hD : ∀ x y, 0 < D x y)
    {K : Finset V} (hK : K.Nonempty) (x : V) : ∑' y, share D K x y = 1 := by
  classical
  rw [tsum_eq_sum (s := K) (fun y hy => show share D K x y = 0 from ite_eq_right hy)]
  have hs : 0 < ∑ z ∈ K, D x z := Finset.sum_pos (fun z _ => hD x z) hK
  calc _ = ∑ y ∈ K, ENNReal.ofReal (D x y / ∑ z ∈ K, D x z) :=
         Finset.sum_congr rfl fun y hy => ite_eq_left hy
       _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => div_nonneg (hD x z).le hs.le),
                       ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one]

private theorem share_shift {V : Type*} {D : V → V → ℝ} (hD : ∀ x y, 0 < D x y)
    (hm : ∀ x y z, D x y * D y z = D x z) (K : Finset V) {o : V} (ho : o ∈ K) (x : V) :
    share D K x o * ENNReal.ofReal (D o x) = ENNReal.ofReal (D o x / ∑ z ∈ K, D o z) := by
  have hsum : ∑ z ∈ K, D x z = D x o * ∑ z ∈ K, D o z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => (hm x o z).symm
  have hs : 0 < ∑ z ∈ K, D o z := Finset.sum_pos (fun z _ => hD o z) ⟨o,ho⟩
  rw [show share D K x o = ENNReal.ofReal (D x o / ∑ z ∈ K, D x z) from ite_eq_left ho, hsum,
    ← ENNReal.ofReal_mul (div_nonneg (hD x o).le (mul_nonneg (hD x o).le hs.le))]
  congr 1; field_simp [(hD x o).ne', hs.ne']

/-- **Weighted finite-cluster rerooting bound.** Suppose every cluster is almost surely finite
at the specified density, and $U$ is an equivariant measurable vertex event. If in the root
cluster the modular mass of vertices satisfying $U$ is at most $c$ times the total mass,
then the probability that the root satisfies $U$ is at most $c$.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem finite_weighted_reroot {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V) (p : ℝ≥0) (hp : p ≤ 1)
    (U : V → Set (Sym2 V → Bool)) (hU : ∀ x, MeasurableSet (U x))
    (hi : ∀ (g : markedAut G m) ω x, ω ∈ U (g • x) ↔
      (fun i => ω (i.map (markedAutIso G m g))) ∈ U x)
    {c : ℝ} (hc₀ : 0 ≤ c) (hf : ∀ᵐ ω ∂bernoulliProductMeasure p hp, (gcluster G ω o).Finite)
    (hb : ∀ ω : Sym2 V → Bool, (gcluster G ω o).Finite → let K := finiteCarrier G o ω
      let D := modularRatio (markedAut G m)
      (∑ z ∈ K, (U z).indicator (fun _ => D o z) ω) ≤ c * ∑ z ∈ K, D o z) :
    (bernoulliProductMeasure p hp).real (U o) ≤ c := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let F (ω : Sym2 V → Bool) (x y : V) := (U x).indicator
    (fun η => share D (finiteCarrier G x η) x y) ω
  have hD (x y : V) : 0 < D x y := by
    have hz (a b : V) : 0 < ((suborbit Γ a b).ncard : ℝ) := Nat.cast_pos.mpr
      ((Set.ncard_pos (finite_markedAut_suborbit G m hc a b)).mpr ⟨b, MulAction.mem_orbit_self _⟩)
    exact div_pos (hz y x) (hz x y)
  have hm (x y : V) : Measurable (fun ω => F ω x y) :=
    (measurable_on_carrier G x (fun K _ => share D K x y) (fun _ => measurable_const)).indicator
      (hU x)
  have H := bond_mass_transport G m hc ht o p hp F hm (by
    intro g ω x y
    let e := markedAutIso G m g
    let π (i : Sym2 V) := ω (i.map e)
    let K := finiteCarrier G x π
    have hk : finiteCarrier G (e x) ω = K.map e.toEquiv.toEmbedding := (mapped_carrier e ω x).symm
    have hd (u v : V) : D (e u) (e v) = D u v := modularRatio_smul Γ g u v
    have hy : e y ∈ K.map e.toEquiv.toEmbedding ↔ y ∈ K := Finset.mem_map' e.toEquiv.toEmbedding
    change (U (e x)).indicator _ ω = (U x).indicator _ π
    by_cases h : ω ∈ U (e x)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hi g ω x).mp h)]
      change share D (finiteCarrier G (e x) ω) (e x) (e y) = share D K x y
      have hden : (∑ z ∈ K.map e.toEquiv.toEmbedding, D (e x) z) = ∑ z ∈ K, D x z := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun z _ => hd x z
      simp only [share, hk, hy, hd, hden]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hi g ω x).mpr h)])
  have row : (∫⁻ ω, ∑' y, F ω o y ∂μ) = μ (U o) := by
    rw [← lintegral_indicator_one (hU o)]
    apply lintegral_congr_ae
    filter_upwards [hf] with ω hfin
    by_cases hu : ω ∈ U o
    · have ho := mem_finiteCarrier.mpr ⟨hfin, self_mem_gcluster G ω o⟩
      simp only [F, Set.indicator_of_mem hu, share_sum hD ⟨o,ho⟩, Pi.one_apply]
    · simp [F,hu]
  have col : ∀ᵐ ω ∂μ, ∑' x, F ω x o * ENNReal.ofReal (D o x) ≤ ENNReal.ofReal c := by
    filter_upwards [hf] with ω hfin
    let K := finiteCarrier G o ω
    have ho : o ∈ K := mem_finiteCarrier.mpr ⟨hfin,self_mem_gcluster G ω o⟩
    have hs : 0 < ∑ z ∈ K, D o z := Finset.sum_pos (fun z _ => hD o z) ⟨o,ho⟩
    have hz (x : V) (hx : x ∉ K) : F ω x o * ENNReal.ofReal (D o x) = 0 := by
      have hout : o ∉ finiteCarrier G x ω := fun hin => hx
        (mem_finiteCarrier.mpr ⟨hfin, (mem_finiteCarrier.mp hin).2.symm⟩)
      by_cases hu : ω ∈ U x <;> simp [F,share,hout,hu]
    calc _ = _ := tsum_eq_sum (s := K) hz
         _ = ∑ x ∈ K, ENNReal.ofReal ((U x).indicator (fun _ => D o x) ω / ∑ z ∈ K, D o z) := by
           apply Finset.sum_congr rfl
           intro x hx
           have heq : finiteCarrier G x ω = K :=
             (carrier_eq_of_connected G ω (mem_finiteCarrier.mp hx).2).symm
           by_cases hu : ω ∈ U x
           · simp only [F,Set.indicator_of_mem hu,heq]
             exact share_shift hD (modularRatio_mul Γ (finite_markedAut_suborbit G m hc)) K ho x
           · simp [F,hu]
         _ ≤ _ := by
           rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => div_nonneg
             (Set.indicator_nonneg (fun _ _ => (hD o z).le) ω) hs.le), ← Finset.sum_div]
           exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hs).mpr (hb ω hfin))
  have hbound := lintegral_mono_ae col
  rw [lintegral_const, show μ Set.univ = 1 from measure_univ, mul_one] at hbound
  change (∫⁻ ω, ∑' y, F ω o y ∂μ) = ∫⁻ ω, ∑' x, F ω x o * ENNReal.ofReal (D o x) ∂μ at H
  rw [row] at H
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.trans_le hbound)
  rwa [ENNReal.toReal_ofReal hc₀] at h

end MathlibExt.Probability.PercolationLocality
