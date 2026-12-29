/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.ScalarLinearForcing

/-!
# Reduced profiles of the proliferating–quiescent glioma model

The reduced equations describe proliferating density $p$ and free space $w$ in the coordinate
$z=-\xi/c$. The remaining fraction $1-p-w$ is quiescent. We prove forward positivity and
bounds on intervals of solution, and characterise the speeds allowed by the leading-edge
quadratic. The quadratic criterion concerns decay rates, not existence of travelling waves.

The equations are from the ATLAS roadmap, *Travelling waves of the proliferating–quiescent
glioma model*, sections *Minimal speed* and *Reduced profile and its existence*.
-/

public section

open Set

namespace Domains.Biology.Dynamics.GliomaProfile

/-- A reduced profile with rescaled birth parameter $ρ$, birth response $g$ and quiescence
response $δ$ on a set $S$ of real coordinates. At every $z ∈ S$, including any endpoints,
the real functions $p,w$ have two-sided derivatives $p'=p(ρg(w)-δ(w))$ and $w'=-pρg(w)$.
No range conditions are imposed.

Source: ATLAS roadmap, *Travelling waves of the proliferating–quiescent glioma model*,
section *Reduced profile and its existence*. -/
structure IsReducedProfileOn (ρ : ℝ) (g δ p w : ℝ → ℝ) (S : Set ℝ) : Prop where
  /-- The proliferating density changes by birth minus transfer to quiescence. -/
  proliferating : ∀ z ∈ S, HasDerivAt p (p z * (ρ * g (w z) - δ (w z))) z
  /-- Birth consumes free space. -/
  freeSpace : ∀ z ∈ S, HasDerivAt w (-(p z * ρ * g (w z))) z

variable {ρ K a b : ℝ} {g δ p w : ℝ → ℝ} {S : Set ℝ}

/-- For arbitrary real $ρ$, responses $g,δ$ and constant $u$, the pair $(0,u)$ is a stationary
reduced profile on the whole real line. -/
theorem equilibrium (ρ : ℝ) (g δ : ℝ → ℝ) (u : ℝ) :
    IsReducedProfileOn ρ g δ (fun _ => 0) (fun _ => u) univ := by
  constructor <;> intro z _ <;> simp only [zero_mul, neg_zero] <;> exact hasDerivAt_const z _

/-- On a reduced profile, the sum of proliferating density and free space has derivative
$-p(z)δ(w(z))$ at every point $z$ of the profile domain. -/
theorem IsReducedProfileOn.hasDerivAt_sum (h : IsReducedProfileOn ρ g δ p w S) {z : ℝ}
    (hz : z ∈ S) : HasDerivAt (fun t => p t + w t) (-(p z * δ (w z))) z := by
  convert (h.proliferating z hz).add (h.freeSpace z hz) using 1
  ring

/-- The total tumour density $1-w$ on a reduced profile has derivative $p(z)ρg(w(z))$
at each point $z$ of the profile domain. -/
theorem IsReducedProfileOn.hasDerivAt_totalDensity (h : IsReducedProfileOn ρ g δ p w S)
    {z : ℝ} (hz : z ∈ S) : HasDerivAt (fun t => 1 - w t) (p z * ρ * g (w z)) z := by
  simpa only [neg_neg] using (h.freeSpace z hz).const_sub 1

/-- On a convex profile domain, if proliferating density and the quiescence response along
the profile are nonnegative, the sum of proliferating density and free space is nonincreasing. -/
theorem IsReducedProfileOn.antitoneOn_sum (h : IsReducedProfileOn ρ g δ p w S)
    (hS : Convex ℝ S) (hp : ∀ z ∈ S, 0 ≤ p z) (hδ : ∀ z ∈ S, 0 ≤ δ (w z)) :
    AntitoneOn (fun z => p z + w z) S := by
  apply antitoneOn_of_deriv_nonpos hS
  · exact fun _ hz => (h.hasDerivAt_sum hz).continuousAt.continuousWithinAt
  · exact fun _ hz =>
      (h.hasDerivAt_sum (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz' := interior_subset hz
    rw [(h.hasDerivAt_sum hz').deriv]
    exact neg_nonpos.mpr (mul_nonneg (hp z hz') (hδ z hz'))

open MathlibExt.Analysis.ODE.ScalarLinearForcing

-- Bootstrap on the closed strip 0 ≤ w ≤ 1. Both densities have linear lower bounds
-- on their derivatives there, with the bound for w using the estimate for p + w first.
private theorem bounds_in_strip (h : IsReducedProfileOn ρ g δ p w (Icc a b)) (hab : a ≤ b)
    (hρ : 0 ≤ ρ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u ∧ g u ≤ K * u)
    (hδ : MapsTo δ (Icc 0 1) (Icc 0 1)) (hp : 0 < p a) (hw : 0 < w a)
    (hs : p a + w a ≤ 1) (strip : MapsTo w (Icc a b) (Icc 0 1)) :
    0 < p b ∧ 0 < w b ∧ p b + w b ≤ p a + w a := by
  have hp' : ∀ z ∈ Icc a b, 0 < p z := by
    intro z hz
    refine pos_of_hasDerivAt_eq_mul_add_of_nonneg (g := fun t => ρ * g (w t) - δ (w t))
      (h := fun _ => 0) (K := 1) hz.1 ?_ (fun _ _ _ => le_rfl) ?_ hp
    · intro t ht
      rw [add_zero, mul_comm]
      exact h.proliferating t ⟨ht.1, ht.2.trans hz.2⟩
    · intro t ht _
      have ht' := strip (show t ∈ Icc a b from ⟨ht.1, ht.2.trans hz.2⟩)
      linarith [(hδ ht').2, mul_nonneg hρ (hg _ ht').1]
  have hsum := h.antitoneOn_sum (convex_Icc a b) (fun t ht => (hp' t ht).le)
    (fun _ ht => (hδ (strip ht)).1)
  have hbound : ∀ t ∈ Icc a b, p t + w t ≤ p a + w a :=
    fun _ ht => hsum (left_mem_Icc.mpr hab) ht ht.1
  have hb := right_mem_Icc.mpr hab
  refine ⟨hp' b hb, ?_, hbound b hb⟩
  refine pos_of_hasDerivAt_eq_mul_add_of_nonneg (g := fun _ => -(ρ * K))
    (h := fun t => ρ * K * w t - p t * ρ * g (w t)) (K := ρ * K) hab ?_ ?_
    (fun _ _ _ => le_rfl) hw
  · intro t ht
    convert h.freeSpace t ht using 1
    ring
  · intro t ht _
    have hpt : p t ≤ 1 := (le_add_of_nonneg_right (strip ht).1).trans ((hbound t ht).trans hs)
    have hgt := hg _ (strip ht)
    apply sub_nonneg.mpr
    calc
      p t * ρ * g (w t) ≤ 1 * ρ * g (w t) := by gcongr; exact hgt.1
      _ ≤ ρ * K * w t := by rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hgt.2 hρ

/-- Suppose $ρ ≥ 0$ and on $[0,1]$ the responses satisfy $0 ≤ g(u) ≤ Ku$ for a fixed real $K$
and $0 ≤ δ(u) ≤ 1$. For a reduced profile on $[a,b]$ with $p(a),w(a)>0$ and $p(a)+w(a) ≤ 1$,
both components stay positive and their sum never exceeds its initial value on that interval. -/
theorem IsReducedProfileOn.pos_and_bounded (h : IsReducedProfileOn ρ g δ p w (Icc a b))
    (hρ : 0 ≤ ρ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u ∧ g u ≤ K * u)
    (hδ : MapsTo δ (Icc 0 1) (Icc 0 1)) (hp : 0 < p a) (hw : 0 < w a)
    (hs : p a + w a ≤ 1) : ∀ z ∈ Icc a b, 0 < p z ∧ 0 < w z ∧ p z + w z ≤ p a + w a := by
  have step : ∀ z ∈ Icc a b, Icc a z ⊆ w ⁻¹' Icc 0 1 →
      0 < p z ∧ 0 < w z ∧ p z + w z ≤ p a + w a := by
    intro z hz strip
    have sub : Icc a z ⊆ Icc a b := Icc_subset_Icc_right hz.2
    exact bounds_in_strip ⟨fun t ht => h.proliferating t (sub ht),
      fun t ht => h.freeSpace t (sub ht)⟩ hz.1 hρ hg hδ hp hw hs strip
  have hc : ContinuousOn w (Icc a b) := HasDerivAt.continuousOn h.freeSpace
  have closed : IsClosed ((w ⁻¹' Icc 0 1) ∩ Icc a b) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  have strip : Icc a b ⊆ w ⁻¹' Icc 0 1 := by
    refine closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ⟨hw.le, by linarith⟩ ?_
    intro t ht prev
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    obtain ⟨hpt, hwt, hst⟩ := step t ht' prev
    exact mem_nhdsWithin_of_mem_nhds ((h.freeSpace t ht').continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hwt (by linarith)))
  exact fun z hz => step z hz ((Icc_subset_Icc_right hz.2).trans strip)

/-- For a positive rescaled birth parameter $ρ$ and any real speed $c$, the leading-edge
quadratic $r^2-cr+ρ=0$ has a positive real root exactly when $2\sqrt{ρ} ≤ c$.

Source: ATLAS roadmap, *Travelling waves of the proliferating–quiescent glioma model*,
section *Minimal speed* (quadratic); equivalence derived here. -/
theorem exists_pos_decay_rate_iff {c : ℝ} (hρ : 0 < ρ) :
    (∃ r : ℝ, 0 < r ∧ r ^ 2 - c * r + ρ = 0) ↔ 2 * Real.sqrt ρ ≤ c := by
  have hs := Real.sq_sqrt hρ.le
  constructor
  · rintro ⟨r, hr, he⟩
    apply le_of_mul_le_mul_right _ hr
    nlinarith [sq_nonneg (r - Real.sqrt ρ)]
  · intro hc
    have hpos := Real.sqrt_pos.2 hρ
    have hd : 0 ≤ c ^ 2 - 4 * ρ := by
      nlinarith [sq_le_sq' (by linarith : -c ≤ 2 * Real.sqrt ρ) hc]
    refine ⟨(c + Real.sqrt (c ^ 2 - 4 * ρ)) / 2, by linarith [Real.sqrt_nonneg (c ^ 2 - 4 * ρ)], ?_⟩
    nlinarith [Real.sq_sqrt hd]

end Domains.Biology.Dynamics.GliomaProfile
