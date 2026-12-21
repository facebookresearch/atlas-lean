/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.InputOutput.Causal

/-!
# Small-gain inverse for prefix-causal operators

On a Banach space over a nontrivially normed field, a linearly indexed family of
bounded truncations satisfying the minimum law gives a norm-closed unital subalgebra
of prefix-causal endomorphisms. If two such operators have norm product less than one,
the Neumann series gives a causal inverse and norm bound. For a causal additive
perturbation `Δ`, the analogous bound holds if `(‖G‖ + ‖Δ‖) * ‖K‖ < 1`. Under the
unperturbed small-gain condition the error and output maps are causal for negative
feedback, where the error map uses the reversed product.

## References

* Karl Johan Åström and Richard M. Murray, *Feedback Systems: An Introduction for
  Scientists and Engineers*, 2nd ed., Princeton University Press, 2021, §10.5,
  Theorem 10.4 (p. 10-24 of the electronic edition, https://fbsbook.org) for the
  small-gain feedback principle. The Neumann-series inverse and perturbation
  estimate here are the bounded-linear-operator formulation, not the book's
  input/output stability theorem for general systems.
-/

public section

namespace ControlTheory

variable {𝕜 X ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

private theorem causal_neumann_series (P : ι → X →L[𝕜] X)
    (hP : ∀ t, (P t).comp (P t) = P t) {T : X →L[𝕜] X}
    (hT : T ∈ prefixCausalSubalgebra P hP) {q : ℝ} (hTq : ‖T‖ ≤ q) (hq : q < 1) :
    let S := Ring.inverse (1 + T)
    HasSum (fun n : ℕ => (-T) ^ n) S ∧ S ∈ prefixCausalSubalgebra P hP ∧
      (1 + T) * S = 1 ∧ S * (1 + T) = 1 ∧ ‖S‖ ≤ (1 - q)⁻¹ := by
  have hneg : -T ∈ prefixCausalSubalgebra P hP := (prefixCausalSubalgebra P hP).neg_mem hT
  have hle : ‖-T‖ ≤ q := by simpa only [norm_neg] using hTq
  have hlt := hle.trans_lt hq
  have hs : HasSum (fun n : ℕ => (-T) ^ n) (Ring.inverse (1 + T)) := by
    simpa only [sub_neg_eq_add] using hasSum_geom_series_inverse (-T) hlt
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [← hs.tsum_eq]
    exact IsPrefixCausal.tsum_pow P hP hneg hlt
  · simpa only [sub_neg_eq_add, hs.tsum_eq] using mul_neg_geom_series (-T) hlt
  · simpa only [sub_neg_eq_add, hs.tsum_eq] using geom_series_mul_neg (-T) hlt
  · have hOne : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [← hs.tsum_eq]
    calc
      ‖∑' n : ℕ, (-T) ^ n‖ ≤ ‖(1 : X →L[𝕜] X)‖ - 1 + (1 - ‖-T‖)⁻¹ :=
        tsum_geometric_le_of_norm_lt_one (-T) hlt
      _ ≤ 0 + (1 - q)⁻¹ := add_le_add (sub_nonpos.mpr hOne)
        (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hle 1))
      _ = (1 - q)⁻¹ := zero_add _

/-- **Small-gain inverse for causal bounded operators.** Let `X` be a Banach space over a
nontrivially normed field, with bounded truncations `P t` indexed by a linear order and satisfying
`P s ∘ P t = P (min s t)`. The unital subalgebra of prefix-causal endomorphisms is norm-closed.
Products of operators denote composition, with the right factor acting first.

For causal `G` and `K` with `‖G‖ * ‖K‖ < 1`, the series `∑' n, (-(G * K)) ^ n`
converges in norm to the causal two-sided inverse of `1 + G * K`, whose norm is at most
`(1 - ‖G‖ * ‖K‖)⁻¹`. If `Δ` is causal and `(‖G‖ + ‖Δ‖) * ‖K‖ < 1`, the same holds
with `G + Δ` in the series and inverse, and the bound is `(1 - (‖G‖ + ‖Δ‖) * ‖K‖)⁻¹`.
Under the unperturbed small-gain condition, `E = (1 + K * G)⁻¹` and `G * E` are causal
bounded operators, and `e = r - K y`, `y = G e` holds exactly when `e = E r`,
`y = (G * E) r`. Inverses are `Ring.inverse`; the gain hypotheses ensure invertibility.

See Åström and Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
2nd ed., §10.5, Theorem 10.4 (p. 10-24 of the electronic edition, https://fbsbook.org)
for the small-gain feedback principle. -/
theorem small_gain_inverse [LinearOrder ι] (P : ι → X →L[𝕜] X)
    (hP : ∀ s t, (P s).comp (P t) = P (min s t)) :
    let A := prefixCausalSubalgebra P (fun t => by simpa only [min_self] using hP t t)
    IsClosed (A : Set (X →L[𝕜] X)) ∧
      (∀ G K, G ∈ A → K ∈ A → ‖G‖ * ‖K‖ < 1 →
        let S := Ring.inverse (1 + G * K)
        HasSum (fun n : ℕ => (-(G * K)) ^ n) S ∧ S ∈ A ∧
          (1 + G * K) * S = 1 ∧ S * (1 + G * K) = 1 ∧ ‖S‖ ≤ (1 - ‖G‖ * ‖K‖)⁻¹) ∧
      (∀ G K Δ, G ∈ A → K ∈ A → Δ ∈ A → (‖G‖ + ‖Δ‖) * ‖K‖ < 1 →
        let S := Ring.inverse (1 + (G + Δ) * K)
        HasSum (fun n : ℕ => (-((G + Δ) * K)) ^ n) S ∧ S ∈ A ∧
          (1 + (G + Δ) * K) * S = 1 ∧ S * (1 + (G + Δ) * K) = 1 ∧
          ‖S‖ ≤ (1 - (‖G‖ + ‖Δ‖) * ‖K‖)⁻¹) ∧
      (∀ G K, G ∈ A → K ∈ A → ‖G‖ * ‖K‖ < 1 →
        let E := Ring.inverse (1 + K * G)
        E ∈ A ∧ G * E ∈ A ∧ ∀ r e y : X,
          (e = r - K y ∧ y = G e) ↔ (e = E r ∧ y = (G * E) r)) := by
  let hIdem t : (P t).comp (P t) = P t := by simpa only [min_self] using hP t t
  let A := prefixCausalSubalgebra P hIdem
  refine ⟨isClosed_prefixCausalCarrier P hIdem, ?_, ?_, ?_⟩
  · intro G K hG hK hsmall
    exact causal_neumann_series P hIdem (A.mul_mem hG hK) (norm_mul_le G K) hsmall
  · intro G K Δ hG hK hΔ hsmall
    have hbound := (norm_mul_le (G + Δ) K).trans
      (mul_le_mul_of_nonneg_right (norm_add_le G Δ) (norm_nonneg K))
    exact causal_neumann_series P hIdem (A.mul_mem (A.add_mem hG hΔ) hK) hbound hsmall
  · intro G K hG hK hsmall
    have hsmall' : ‖K‖ * ‖G‖ < 1 := by rwa [mul_comm]
    obtain ⟨_, hE, hright, hleft, _⟩ :=
      causal_neumann_series P hIdem (A.mul_mem hK hG) (norm_mul_le K G) hsmall'
    refine ⟨hE, A.mul_mem hG hE, ?_⟩
    let E := Ring.inverse (1 + K * G)
    have hl (x : X) : E (x + K (G x)) = x := by
      simpa only [mul_apply_eq_comp, add_apply, one_apply_eq_self] using DFunLike.congr_fun hleft x
    have hr (x : X) : E x + K (G (E x)) = x := by
      simpa only [mul_apply_eq_comp, add_apply, one_apply_eq_self] using DFunLike.congr_fun hright x
    intro r e y
    constructor
    · rintro ⟨herr, rfl⟩
      have h : E r = e := (congrArg E (eq_sub_iff_add_eq.mp herr)).symm.trans (hl e)
      exact ⟨h.symm, by simpa only [mul_apply_eq_comp] using congrArg G h.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨eq_sub_iff_add_eq.mpr (hr r), rfl⟩

end ControlTheory
