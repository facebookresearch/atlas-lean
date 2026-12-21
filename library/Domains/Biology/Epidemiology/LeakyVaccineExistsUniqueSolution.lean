/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Forward well-posedness of the leaky-vaccine model

Take a population floor equal to the smaller of `N(x₀)` and `Λ / (μ + 2δ + δ₁)`.
The nonnegative states with total population between this floor and `Λ / μ` form an
invariant polyhedron. The population balance gives the inward inequalities on its two
population faces. The field is smooth near this polyhedron, even though its formula divides
by the population. Local uniqueness there also rules out other forward solutions, without
assuming that they stay in the polyhedron.
-/

namespace WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
open MathlibExt.Analysis.ODE Set
open scoped Topology

local notation "ι" => Fin 4 ⊕ Fin 4
local notation "State" => ι → ℝ

-- Division by the total population is smooth wherever the population is positive.
private theorem field_smooth (P : Params) {x : State} (hx : 0 < totalPopulation x) :
    ContDiffAt ℝ 1 (field P) x := by
  have hN : ContDiffAt ℝ 1 totalPopulation x := by unfold totalPopulation; fun_prop
  have hforce : ContDiffAt ℝ 1 (forceOfInfection P) x := by
    unfold forceOfInfection infectiousLoad
    fun_prop (disch := exact hx.ne')
  apply contDiffAt_pi.mpr
  rintro (i | i) <;> fin_cases i <;>
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

-- At an empty compartment, the outflow vanishes and every remaining inflow is nonnegative.
private theorem field_face_nonneg {P : Params} (hP : P.Valid) {x : State}
    (hx : ∀ i, 0 ≤ x i) (i : ι) (hi : x i = 0) : 0 ≤ field P x i := by
  have hA := hx (.inl 0)
  have hI := hx (.inl 1)
  have hA₁ := hx (.inl 2)
  have hI₁ := hx (.inl 3)
  have hS := hx (.inr 0)
  have hV := hx (.inr 1)
  have hQ := hx (.inr 2)
  have hR := hx (.inr 3)
  have hN : 0 ≤ totalPopulation x := Finset.sum_nonneg fun j _ => hx j
  have hforce : 0 ≤ forceOfInfection P x := by
    unfold forceOfInfection infectiousLoad
    exact div_nonneg (mul_nonneg hP.β_nonneg (by positivity [hP.ν_nonneg, hP.ν₁_nonneg,
      hP.κ_nonneg])) hN
  have hη := sub_nonneg.mpr hP.η_le_one
  have hϕ := sub_nonneg.mpr hP.ϕ_le_one
  have hρ := sub_nonneg.mpr hP.ρ_le_one
  have hω := sub_nonneg.mpr hP.φ_le_ω
  rcases i with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi <;>
    simp only [field, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hi, mul_zero, sub_zero] <;>
    positivity [hP.η_nonneg, hP.ϕ_nonneg, hP.Λ_pos, hP.φ_nonneg, hP.σ_nonneg,
      hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg,
      hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]

-- Besides the coordinate faces, impose an upper and a lower bound on their sum.
private noncomputable def mass : State →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

-- Evaluation of the population functional recovers the model's finite sum.
private theorem mass_apply (x : State) : mass x = totalPopulation x := by
  simp [mass, totalPopulation]

private noncomputable def face : Bool ⊕ ι → State →L[ℝ] ℝ
  | .inl true => mass
  | .inl false => -mass
  | .inr i => -ContinuousLinearMap.proj i

private def bound (lo hi : ℝ) : Bool ⊕ ι → ℝ
  | .inl true => hi
  | .inl false => -lo
  | .inr _ => 0

-- Membership separates into the eight coordinate signs and the two population bounds.
private theorem mem_region {x : State} {lo hi : ℝ} :
    x ∈ polyhedron face (bound lo hi) ↔
      (∀ i, 0 ≤ x i) ∧ lo ≤ totalPopulation x ∧ totalPopulation x ≤ hi := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [face, bound] using h (.inr i),
      by simpa [face, bound, mass_apply] using h (.inl false),
      by simpa [face, bound, mass_apply] using h (.inl true)⟩
  · rintro ⟨hx, hlo, hhi⟩ (b | i)
    · cases b <;> simp [face, bound, mass_apply, hlo, hhi]
    · simpa [face, bound] using hx i

-- Each compartment is bounded by the total, since all the other terms are nonnegative.
private theorem coord_le_population {x : State} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    x i ≤ totalPopulation x := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)

-- Recruitment dominates losses at the lower face, and natural mortality alone balances
-- recruitment at the upper face. The lower estimate need not be sharp.
private theorem inward {P : Params} (hP : P.Valid) {lo : ℝ}
    (hlo : lo * (P.μ + 2 * P.δ + P.δ₁) ≤ P.Λ)
    {x : State} (hx : x ∈ polyhedron face (bound lo (P.Λ / P.μ)))
    (k : Bool ⊕ ι) (hk : face k x = bound lo (P.Λ / P.μ) k) :
    face k (field P x) ≤ 0 := by
  have hn := (mem_region.mp hx).1
  rcases k with (_ | _) | i
  · simp only [face, bound, neg_apply, mass_apply, neg_inj, neg_nonpos] at hk ⊢
    change 0 ≤ ∑ i, field P x i
    rw [sum_field]
    have hIQ := add_le_add (coord_le_population hn (.inl 1)) (coord_le_population hn (.inr 2))
    have h₁ := mul_le_mul_of_nonneg_left hIQ hP.δ_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (coord_le_population hn (.inl 3)) hP.δ₁_nonneg
    rw [← hk] at hlo
    linarith
  · simp only [face, bound, mass_apply] at hk ⊢
    change (∑ i, field P x i) ≤ 0
    rw [sum_field]
    have heq := (eq_div_iff hP.μ_pos.ne').mp hk
    linarith [mul_nonneg hP.δ_nonneg (add_nonneg (hn (.inl 1)) (hn (.inr 2))),
      mul_nonneg hP.δ₁_nonneg (hn (.inl 3))]
  · simp only [face, bound, neg_apply, ContinuousLinearMap.proj_apply, neg_eq_zero,
      neg_nonpos] at hk ⊢
    exact field_face_nonneg hP hn i hk

-- Equality propagates from each meeting point where the reference solution has positive
-- population. The competing solution need not satisfy any sign or population bound.
private theorem forward_unique {P : Params} {x y : ℝ → State}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (field P (y t)) t)
    (hpos : ∀ t, 0 ≤ t → 0 < totalPopulation (x t)) (h₀ : y 0 = x 0)
    {T : ℝ} (hT : 0 ≤ T) : y T = x T := by
  let S := {s | y s = x s}
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (fun s hs => (hy s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hx s hs.1).continuousAt.continuousWithinAt)
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin h₀ _ (right_mem_Icc.mpr hT)
  rintro a ⟨ha : y a = x a, ha₀, -⟩
  obtain ⟨K, U, hU, hLip⟩ := (field_smooth P (hpos a ha₀)).exists_lipschitzOnWith
  have hnear : y ⁻¹' U ∩ x ⁻¹' U ∈ 𝓝 a := Filter.inter_mem
    ((hy a ha₀).continuousAt.preimage_mem_nhds (ha ▸ hU))
    ((hx a ha₀).continuousAt.preimage_mem_nhds hU)
  obtain ⟨b, hb, hab⟩ := exists_Ico_subset_of_mem_nhds hnear (exists_gt a)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field P) (s := fun _ => U)
    (a := a) (b := b) (fun _ _ => hLip)
    (fun s hs => (hy s (ha₀.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hy s (ha₀.trans hs.1)).hasDerivWithinAt) (fun _ hs => (hab hs).1)
    (fun s hs => (hx s (ha₀.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hx s (ha₀.trans hs.1)).hasDerivWithinAt) (fun _ hs => (hab hs).2) ha
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hb) fun _ ht => heq (Ioo_subset_Icc_self ht)

-- Extend the field from the compact strip, not from the entire nonnegative orthant:
-- the latter would include the zero of the denominator. Invariance keeps the extension
-- equal to the original field along the solution.
private theorem exists_in_region {P : Params} (hP : P.Valid) {lo : ℝ} (hlo : 0 < lo)
    (hfloor : lo * (P.μ + 2 * P.δ + P.δ₁) ≤ P.Λ) {x₀ : State}
    (h₀ : x₀ ∈ polyhedron face (bound lo (P.Λ / P.μ))) :
    ∃ x : ℝ → State, x 0 = x₀ ∧ ∀ t, 0 ≤ t →
      x t ∈ polyhedron face (bound lo (P.Λ / P.μ)) ∧ HasDerivAt x (field P (x t)) t := by
  let R := polyhedron face (bound lo (P.Λ / P.μ))
  have hbounded : Bornology.IsBounded R := by
    refine (Metric.isBounded_Icc (0 : State) (fun _ => P.Λ / P.μ)).subset fun x hx => ?_
    obtain ⟨hn, -, hhi⟩ := mem_region.mp hx
    exact ⟨hn, fun i => (coord_le_population hn i).trans hhi⟩
  have hsmooth : ContDiffOn ℝ 1 (field P) R := fun _ hx =>
    (field_smooth P (hlo.trans_le (mem_region.mp hx).2.1)).contDiffWithinAt
  obtain ⟨K, hK⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero (convex_polyhedron ..)
    (Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron ..) hbounded)
  obtain ⟨g, hg, hagree⟩ := hK.extend_pi
  obtain ⟨x, hinit, hsol⟩ := exists_forward_solution_polyhedron hg.locallyLipschitz hbounded
    (fun z hz k hk => by rw [← hagree hz]; exact inward hP hfloor hz k hk) 0 h₀
  exact ⟨x, hinit, fun t ht => ⟨(hsol t ht).1, hagree (hsol t ht).1 ▸ (hsol t ht).2⟩⟩

/-- **Positive invariance and well-posedness.** For admissible parameters and an initial state
`x₀` with nonnegative entries and `0 < N(x₀) ≤ Λ / μ`, there is a solution `x` on `[0, ∞)` with
`x 0 = x₀` whose entries stay nonnegative and whose total population stays at most `Λ / μ`, and
every solution `y` on `[0, ∞)` with `y 0 = x₀` equals `x` on `[0, ∞)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.1, and Appendix A. -/
public theorem exists_unique_solution {P : Params} (hP : P.Valid)
    {x₀ : Fin 4 ⊕ Fin 4 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hN₀ : 0 < totalPopulation x₀)
    (hN₀' : totalPopulation x₀ ≤ P.Λ / P.μ) :
    ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) ∧
      (∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ totalPopulation (x t) ≤ P.Λ / P.μ) ∧
      ∀ y : ℝ → Fin 4 ⊕ Fin 4 → ℝ, y 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt y (field P (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t := by
  let d := P.μ + 2 * P.δ + P.δ₁
  have hd : 0 < d := by dsimp [d]; positivity [hP.μ_pos, hP.δ_nonneg, hP.δ₁_nonneg]
  let lo := min (totalPopulation x₀) (P.Λ / d)
  have hlo : 0 < lo := lt_min hN₀ (div_pos hP.Λ_pos hd)
  obtain ⟨x, hinit, hx⟩ := exists_in_region hP hlo ((le_div_iff₀ hd).mp (min_le_right ..))
    (mem_region.mpr ⟨hx₀, min_le_left .., hN₀'⟩)
  have hsol t ht := (hx t ht).2
  have hmem t ht := mem_region.mp (hx t ht).1
  refine ⟨x, hinit, hsol, fun t ht => ⟨(hmem t ht).1, (hmem t ht).2.2⟩, ?_⟩
  intro y hy₀ hy t ht
  exact forward_unique hsol hy (fun s hs => hlo.trans_le (hmem s hs).2.1) (hy₀.trans hinit.symm) ht

end WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted
