/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Conductance-based synaptic current and effective membrane time constant

This module defines outward-positive synaptic currents, reversal classifications, total
conductance, the effective time constant, the membrane field, and the reversal interval.

## Main results

- `WantedExt.Biology.ConductanceBasedSynapseWanted.synapticCurrent`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.Excitatory`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.HyperpolarizingInhibitory`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.ShuntingInhibitory`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.totalConductance`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.effectiveTimeConstant`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.membraneField`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.reversalInterval`
- `WantedExt.Biology.ConductanceBasedSynapseWanted.conductanceBasedSynapse` proves the
  classification, conductance and time-constant bounds, current signs, passive reduction,
  capacitance-scaled derivative, and forward invariance with zero applied current.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press (2001),
Ch. 5, §5.8, Eqs. (5.33)–(5.35).
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/
W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*,
Cambridge University Press (2014), Ch. 3, §3.1. https://doi.org/10.1017/CBO9781107447615
-/

@[expose] public section

namespace WantedExt.Biology.ConductanceBasedSynapseWanted

open scoped BigOperators

/-- The synaptic current through a conductance `g` at membrane potential `V` with reversal potential
`E`: `I = g (V - E)`, counted positive when outward. -/
def synapticCurrent (g V E : ℝ) : ℝ := g * (V - E)

/-- A synapse with reversal potential `E` is excitatory relative to the leak (passive resting)
potential `E_L` when `E_L < E`. -/
def Excitatory (E_L E : ℝ) : Prop := E_L < E

/-- A synapse with reversal potential `E` is hyperpolarizing inhibitory relative to the leak
(passive resting) potential `E_L` when `E < E_L`. -/
def HyperpolarizingInhibitory (E_L E : ℝ) : Prop := E < E_L

/-- A synapse with reversal potential `E` is shunting inhibitory relative to the leak (passive
resting) potential `E_L` when `E = E_L`. -/
def ShuntingInhibitory (E_L E : ℝ) : Prop := E = E_L

/-- The total membrane conductance at time `t`: the leak conductance `g_L` plus the sum of the
`M` synaptic conductances, `g_L + ∑_k g_k(t)`. -/
noncomputable def totalConductance (M : ℕ) (g_L : ℝ)
    (g : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  g_L + ∑ k, g k t

/-- The instantaneous effective membrane time constant at time `t`: the membrane capacitance `C_m`
divided by the total conductance, `C_m / (g_L + ∑_k g_k(t))` (taken to be `0` when the total
conductance is `0`). -/
noncomputable def effectiveTimeConstant (M : ℕ) (C_m g_L : ℝ)
    (g : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  C_m / totalConductance M g_L g t

/-- The right-hand side of the subthreshold membrane equation, `(-g_L (V - E_L) - ∑_k g_k(t) (V -
E_k) + I_app(t)) / C_m`, at time `t` and voltage `V`, with leak conductance `g_L`, leak reversal
potential `E_L`, synaptic conductances `g_k` with reversal potentials `E_k`, capacitance `C_m` and
applied current `I_app` counted positive inward. -/
noncomputable def membraneField (M : ℕ) (C_m g_L E_L : ℝ)
    (g : Fin M → ℝ → ℝ) (E : Fin M → ℝ) (I_app : ℝ → ℝ)
    (t V : ℝ) : ℝ :=
  (-g_L * (V - E_L) - ∑ k, synapticCurrent (g k t) V (E k) + I_app t) / C_m

/-- Closed interval from the least to the greatest leak or synaptic reversal potential. -/
noncomputable def reversalInterval (M : ℕ) (E_L : ℝ) (E : Fin M → ℝ) : Set ℝ := by
  classical
  let reversals := insert E_L (Finset.univ.image E)
  exact Set.Icc (reversals.min' (Finset.insert_nonempty E_L (Finset.univ.image E)))
    (reversals.max' (Finset.insert_nonempty E_L (Finset.univ.image E)))

/-- **Conductance-based synaptic current and effective membrane time constant.**
For a positive membrane capacitance and leak conductance, and a nonempty finite family
of nonnegative time-varying synaptic conductances, the outward-positive current is
`g_k(t) (V - E_k)` and the subthreshold voltage follows `membraneField`.
The passive resting potential is `E_L`; `Excitatory`, `HyperpolarizingInhibitory`, and
`ShuntingInhibitory` classify reversals above, below, and equal to this potential.
Total conductance is positive and the effective time constant is at most `C_m / g_L`.
The driving force reverses sign across each reversal potential; current can vanish
because conductance is zero. Zero synaptic conductances give the passive RC field
and time constant.

Integral curves have derivatives within the closed time interval, including one-sided
endpoint derivatives. Multiplying voltage by the constant capacitance expresses
`C_m V' = -g_L (V - E_L) - ∑ k, g_k(t) (V - E_k) + I_app(t)`.
With applied current zero on this interval, a solution initially in `reversalInterval`
stays there. No regularity of the conductances or global existence is assumed.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press (2001),
Ch. 5, §5.8, Eqs. (5.33)–(5.35).
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/
W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*,
Cambridge University Press (2014), Ch. 3, §3.1. https://doi.org/10.1017/CBO9781107447615
The sources do not prove the time-constant bound `C_m / (g_L + ∑_k g_k(t)) ≤ C_m / g_L` or the
forward invariance of `reversalInterval`. -/
public theorem conductanceBasedSynapse (M : ℕ) (hM : 0 < M)
    (C_m g_L E_L : ℝ) (hC : 0 < C_m) (hL : 0 < g_L)
    (g : Fin M → ℝ → ℝ) (E : Fin M → ℝ) (hg : ∀ k t, 0 ≤ g k t) :
    (∀ k : Fin M,
      (Excitatory E_L (E k) ↔ E_L < E k) ∧
      (HyperpolarizingInhibitory E_L (E k) ↔ E k < E_L) ∧
      (ShuntingInhibitory E_L (E k) ↔ E k = E_L)) ∧
    (∀ t : ℝ,
      g_L ≤ totalConductance M g_L g t ∧
      0 < totalConductance M g_L g t ∧
      0 < effectiveTimeConstant M C_m g_L g t ∧
      effectiveTimeConstant M C_m g_L g t ≤ C_m / g_L) ∧
    (∀ (k : Fin M) (t V : ℝ),
      (V < E k → V - E k < 0 ∧ synapticCurrent (g k t) V (E k) ≤ 0) ∧
      (E k < V → 0 < V - E k ∧ 0 ≤ synapticCurrent (g k t) V (E k)) ∧
      (synapticCurrent (g k t) V (E k) = 0 ↔ g k t = 0 ∨ V = E k)) ∧
    (∀ (t : ℝ), (∀ k : Fin M, g k t = 0) →
      effectiveTimeConstant M C_m g_L g t = C_m / g_L ∧
      ∀ (V I : ℝ), membraneField M C_m g_L E_L g E (fun _ => I) t V =
        (-g_L * (V - E_L) + I) / C_m) ∧
    (∀ (a b : ℝ) (hab : a ≤ b) (I_app V : ℝ → ℝ),
      IsIntegralCurveOn V (membraneField M C_m g_L E_L g E I_app) (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s => C_m * V s)
          (-g_L * (V t - E_L) - ∑ k, g k t * (V t - E k) + I_app t)
          (Set.Icc a b) t) ∧
      ((∀ t ∈ Set.Icc a b, I_app t = 0) →
        V a ∈ reversalInterval M E_L E →
        Set.MapsTo V (Set.Icc a b) (reversalInterval M E_L E)))
    := by
  classical
  have _ := hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro t
    have hG : g_L ≤ totalConductance M g_L g t :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hg k t)
    have hpos := hL.trans_le hG
    exact ⟨hG, hpos, div_pos hC hpos, div_le_div_of_nonneg_left hC.le hL hG⟩
  · intro k t V
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact ⟨sub_neg.mpr h, mul_nonpos_of_nonneg_of_nonpos (hg k t) (sub_neg.mpr h).le⟩
    · intro h
      exact ⟨sub_pos.mpr h, mul_nonneg (hg k t) (sub_pos.mpr h).le⟩
    · simp only [synapticCurrent, mul_eq_zero, sub_eq_zero]
  · intro t hzero
    constructor
    · simp [effectiveTimeConstant, totalConductance, hzero]
    · intro V I
      simp [membraneField, synapticCurrent, hzero]
  · intro a b hab I_app V hV
    constructor
    · intro t ht
      simpa only [membraneField, synapticCurrent, mul_div_cancel₀ _ hC.ne']
        using (hV t ht).const_mul C_m
    · intro hI hinit
      let R := insert E_L (Finset.univ.image E)
      have hR : R.Nonempty := Finset.insert_nonempty E_L (Finset.univ.image E)
      let L := R.min' hR
      let U := R.max' hR
      change V a ∈ Set.Icc L U at hinit
      have hEL : L ≤ E_L ∧ E_L ≤ U :=
        ⟨R.min'_le E_L (Finset.mem_insert_self _ _),
          R.le_max' E_L (Finset.mem_insert_self _ _)⟩
      have hE : ∀ k, L ≤ E k ∧ E k ≤ U := by
        intro k
        have hk : E k ∈ R := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        exact ⟨R.min'_le _ hk, R.le_max' _ hk⟩
      have hright : ∀ t ∈ Set.Ico a b,
          HasDerivWithinAt V (membraneField M C_m g_L E_L g E I_app t (V t))
            (Set.Ici t) t := by
        intro t ht
        exact (hV t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht)
      intro t ht
      change L ≤ V t ∧ V t ≤ U
      constructor
      · have hneg : -V t ≤ -L := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          refine image_le_of_deriv_right_lt_deriv_boundary
            (f := fun s => -V s)
            (f' := fun s => -membraneField M C_m g_L E_L g E I_app s (V s))
            hV.continuousOn.neg (fun s hs => (hright s hs).neg)
            (B := fun _ => -L + ε) (B' := fun _ => 0)
            (by linarith [hinit.1]) (fun s => hasDerivAt_const s _) ?_ ht
          intro s hs heq
          have hsum : (∑ k, g k s * (V s - E k)) ≤ 0 :=
            Finset.sum_nonpos fun k _ =>
              mul_nonpos_of_nonneg_of_nonpos (hg k s) (by linarith [(hE k).1])
          have hleak : 0 < g_L * (E_L - V s) :=
            mul_pos hL (by linarith [hEL.1])
          have hfield : 0 < membraneField M C_m g_L E_L g E I_app s (V s) := by
            unfold membraneField synapticCurrent
            rw [hI s ⟨hs.1, hs.2.le⟩]
            exact div_pos (by linarith) hC
          exact neg_neg_of_pos hfield
        linarith
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        refine image_le_of_deriv_right_lt_deriv_boundary hV.continuousOn hright
          (B := fun _ => U + ε) (B' := fun _ => 0)
          (by linarith [hinit.2]) (fun s => hasDerivAt_const s _) ?_ ht
        intro s hs heq
        have hsum : 0 ≤ ∑ k, g k s * (V s - E k) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hg k s) (by linarith [(hE k).2])
        have hleak : 0 < g_L * (V s - E_L) := mul_pos hL (by linarith [hEL.2])
        unfold membraneField synapticCurrent
        rw [hI s ⟨hs.1, hs.2.le⟩]
        exact div_neg_of_neg_of_pos (by linarith) hC

end WantedExt.Biology.ConductanceBasedSynapseWanted
