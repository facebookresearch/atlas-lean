/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import PhyslibExt.Chemistry.Thermodynamics.Entropy
import Mathlib.Tactic.Linarith

/-!
# Equivalence of the Kelvin–Planck and Clausius statements

## i. Overview

This module proves `kelvinPlanck_iff_clausius`: for cyclic macroscopic devices obeying the first
law, closure under additive composition, positive reservoir temperatures with at least two
distinct temperatures, and availability of reversible Carnot cycles matching any positive
cold-side rejection $Q_c$ or work output $W$, the Kelvin–Planck statement is equivalent to the
Clausius statement (Clausius 1854; Fermi 1937, Ch. 3; Callen 1985, Ch. 4). The general theorem
`kelvinPlanck_iff_clausius_of_carnot` drops the first-law hypothesis, which the equivalence proof
does not use.

## ii. Proof overview

1. **$\text{KP} \Rightarrow \text{Clausius}$ (contrapositive)**: compose a Clausius-violating
   cycle transferring heat $Q > 0$ from $T_{\mathrm{cold}}$ to $T_{\mathrm{hot}}$ at zero work
   with a forward Carnot engine rejecting $Q_c = Q$ to $T_{\mathrm{cold}}$ and absorbing
   $Q_h > Q$ from $T_{\mathrm{hot}}$; the composite cycle absorbs net heat $Q_h - Q > 0$ solely
   from $T_{\mathrm{hot}}$ and converts it entirely into work $W = Q_h - Q$.
2. **$\text{Clausius} \Rightarrow \text{KP}$ (contrapositive)**: given a Kelvin–Planck
   violation extracting $Q > 0$ from reservoir $r$ and delivering work $W = Q$, pick a second
   reservoir $r'$ with $T(r') \ne T(r)$ (using the two-temperature pair hypothesis). Drive a
   reversed Carnot refrigerator between $r$ and $r'$ using the delivered work $W = Q$:
   - if $T(r') < T(r)$, the composite transfers $Q_c > 0$ from $r'$ to $r$ at zero net work;
   - if $T(r) < T(r')$, the composite transfers $Q_h = Q + Q_c > 0$ from $r$ to $r'$ at zero
     net work.

## iii. References

* R. Clausius, "Über eine veränderte Form des zweiten Hauptsatzes der mechanischen
  Wärmetheorie", *Annalen der Physik* 169 (1854), pp. 481–506.
  https://doi.org/10.1002/andp.18541691202
* E. Fermi, *Thermodynamics* (1937; Dover, 1956), Chapter 3, pp. 30–34.
* H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd edition (1985),
  Chapter 4.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Physics

/-- No cycle converts positive heat from one reservoir entirely into delivered work.
Equality with a single supported exchange specifies that every other exchange vanishes. -/
def KelvinPlanckStatement {Reservoir Cycle : Type*}
    (heat : Cycle → Reservoir →₀ ℝ) (work : Cycle → ℝ) : Prop :=
  ¬ ∃ (d : Cycle) (r : Reservoir) (Q : ℝ),
    0 < Q ∧ heat d = Finsupp.single r Q ∧ work d = Q

/-- For reservoirs with 0 < T_cold < T_hot, no cycle transfers equal positive heat from cold
to hot with zero delivered work.
The two supported exchanges specify the cycle's sole effect. -/
def ClausiusStatement {Reservoir Cycle : Type*}
    (temperature : Reservoir → ℝ) (heat : Cycle → Reservoir →₀ ℝ)
    (work : Cycle → ℝ) : Prop :=
  ¬ ∃ (d : Cycle) (cold hot : Reservoir) (Q : ℝ),
    0 < temperature cold ∧ temperature cold < temperature hot ∧ 0 < Q ∧
    heat d = Finsupp.single cold Q - Finsupp.single hot Q ∧ work d = 0

/-- For a prescribed cold-side rejection Qc there exist Qh > Qc > 0 and a reverse cycle.
The forward heat vector is +Qh at hot minus Qc at cold, with no other exchanges. The forward
work is W = Qh - Qc > 0 and W/Qh = 1 - Tcold/Thot. The reverse has the negated heat vector
and the negated work. -/
def IsReversibleCarnotCycle {Reservoir Cycle : Type*}
    (temperature : Reservoir → ℝ) (heat : Cycle → Reservoir →₀ ℝ)
    (work : Cycle → ℝ) (cold hot : Reservoir) (d : Cycle) (Qc : ℝ) : Prop :=
  ∃ (Qh : ℝ) (reverse : Cycle),
    0 < Qc ∧ Qc < Qh ∧
    heat d = Finsupp.single hot Qh - Finsupp.single cold Qc ∧
    work d = Qh - Qc ∧ 0 < work d ∧
    work d / Qh = Chemistry.Thermodynamics.carnotEfficiency
      (temperature cold) (temperature hot) ∧
    heat reverse = -heat d ∧ work reverse = -work d

/-- **Equivalence of the Kelvin–Planck and Clausius statements without the first law.** For a
family of cyclic devices over a set of reservoirs with positive temperatures, at least two
reservoirs of distinct temperatures, additive closure under composition, and, for every pair of
reservoirs with $0 < T_{\mathrm{cold}} < T_{\mathrm{hot}}$, reversible Carnot cycles between them
matching any positive cold-side rejection $Q_c$ and any positive work output $W$, the
Kelvin–Planck statement holds if and only if the Clausius statement holds.

Source: the composition argument of E. Fermi, *Thermodynamics* (1937; Dover, 1956), Chapter 3,
pp. 30–34 (not read; unverified); derived here without the first-law hypothesis, which that
argument does not use. -/
theorem kelvinPlanck_iff_clausius_of_carnot
    (Reservoir Cycle : Type*) (temperature : Reservoir → ℝ)
    (heat : Cycle → Reservoir →₀ ℝ) (work : Cycle → ℝ)
    (hPositive : ∀ r, 0 < temperature r)
    (hReservoirPair : ∃ cold hot, temperature cold < temperature hot)
    (hCompose : ∀ d₁ d₂, ∃ d,
      heat d = heat d₁ + heat d₂ ∧ work d = work d₁ + work d₂)
    (hCarnotHeat : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ Qc : ℝ, 0 < Qc → ∃ d,
        IsReversibleCarnotCycle temperature heat work cold hot d Qc)
    (hCarnotWork : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ W : ℝ, 0 < W → ∃ (d : Cycle) (Qc : ℝ),
        IsReversibleCarnotCycle temperature heat work cold hot d Qc ∧ work d = W) :
    KelvinPlanckStatement heat work ↔ ClausiusStatement temperature heat work := by
  constructor
  · -- KP ⇒ Clausius (contrapositive): compose Clausius violation with a forward Carnot engine.
    intro hKP ⟨d₁, cold, hot, Q, hTc, hTch, hQ, hd₁_heat, hd₁_work⟩
    obtain ⟨d₂, Qh, _, _, hQlt, hd₂_heat, hd₂_work, _, _, _, _⟩ :=
      hCarnotHeat cold hot hTc hTch Q hQ
    obtain ⟨d, hd_heat, hd_work⟩ := hCompose d₁ d₂
    apply hKP
    refine ⟨d, hot, Qh - Q, sub_pos.mpr hQlt, ?_, ?_⟩
    · rw [hd_heat, hd₁_heat, hd₂_heat, Finsupp.single_sub]
      abel
    · rw [hd_work, hd₁_work, hd₂_work, zero_add]
  · -- Clausius ⇒ KP (contrapositive): use KP violation to drive a reversed Carnot refrigerator.
    intro hCl ⟨d₁, r, Q, hQ, hd₁_heat, hd₁_work⟩
    obtain ⟨c₀, h₀, hT₀⟩ := hReservoirPair
    have hother : ∃ r' : Reservoir, temperature r' < temperature r ∨
        temperature r < temperature r' := by
      rcases lt_trichotomy (temperature c₀) (temperature r) with hlt | heq | hgt
      · exact ⟨c₀, Or.inl hlt⟩
      · exact ⟨h₀, Or.inr (heq ▸ hT₀)⟩
      · exact ⟨c₀, Or.inr hgt⟩
    obtain ⟨r', hlt | hgt⟩ := hother
    · -- Subcase `T r' < T r`: drive reversed Carnot between `cold = r'` and `hot = r`.
      obtain ⟨d_fwd, Qc, ⟨Qh, d_rev, hQc, hQlt, hfwd_heat, hfwd_work, _, _, hrev_heat, hrev_work⟩,
        hW⟩ := hCarnotWork r' r (hPositive r') hlt Q hQ
      obtain ⟨d, hd_heat, hd_work⟩ := hCompose d₁ d_rev
      apply hCl
      refine ⟨d, r', r, Qc, hPositive r', hlt, hQc, ?_, ?_⟩
      · have hQeq : Q = Qh - Qc := hW.symm.trans hfwd_work
        rw [hd_heat, hd₁_heat, hrev_heat, hfwd_heat, hQeq, Finsupp.single_sub]
        abel
      · rw [hd_work, hd₁_work, hrev_work, hW, add_neg_cancel]
    · -- Subcase `T r < T r'`: drive reversed Carnot between `cold = r` and `hot = r'`.
      obtain ⟨d_fwd, Qc, ⟨Qh, d_rev, hQc, hQlt, hfwd_heat, hfwd_work, _, _, hrev_heat, hrev_work⟩,
        hW⟩ := hCarnotWork r r' (hPositive r) hgt Q hQ
      obtain ⟨d, hd_heat, hd_work⟩ := hCompose d₁ d_rev
      apply hCl
      refine ⟨d, r, r', Qh, hPositive r, hgt, lt_trans hQc hQlt, ?_, ?_⟩
      · have hQheq : Qh = Q + Qc := by linarith
        rw [hd_heat, hd₁_heat, hrev_heat, hfwd_heat, hQheq]
        simp only [Finsupp.single_add]
        abel
      · rw [hd_work, hd₁_work, hrev_work, hW, add_neg_cancel]

/-- For cyclic macroscopic devices obeying the first law, the Kelvin–Planck statement
holds if and only if the Clausius statement holds, provided reversible Carnot engines
exist for every positive-temperature pair and can match any positive cold-side heat
or reverse-cycle work input.

Every reservoir has positive absolute temperature, and at least two have different
temperatures. Any two admissible cycles can be composed into an admissible cycle whose
heat exchange at each reservoir and whose delivered work are the respective sums.
`Cycle` represents devices returning to their initial state; their only net effects are
reservoir heat exchanges and mechanical work. Finitely supported exchanges make each
first-law sum finite without restricting the number of available reservoirs. The positive
reservoir pair ensures that a second temperature is available even for a single-reservoir
KP violation. Closure under composition, with additive heat and work, makes explicit the
combined-device construction in Fermi's equivalence argument: the sources run the two
devices together as one physical step, while the formal statement records this as an
explicit composition hypothesis (the first law alone does not provide it). Only Carnot
cycles are required to operate in reverse; negative delivered work is refrigerator work
input.

Sources: R. Clausius, “Über eine veränderte Form des zweiten Hauptsatzes der mechanischen
Wärmetheorie”, Annalen der Physik 169 (1854), pp. 481–506,
https://doi.org/10.1002/andp.18541691202; E. Fermi, Thermodynamics (1937; Dover, 1956),
Chapter 3, pp. 30–34; H. B. Callen, Thermodynamics and an Introduction to Thermostatistics,
2nd edition (1985), Chapter 4. -/
theorem kelvinPlanck_iff_clausius
    (Reservoir Cycle : Type*) (temperature : Reservoir → ℝ)
    (heat : Cycle → Reservoir →₀ ℝ) (work : Cycle → ℝ)
    (hPositive : ∀ r, 0 < temperature r)
    (hReservoirPair : ∃ cold hot, temperature cold < temperature hot)
    (_hFirstLaw : ∀ d, work d = (heat d).sum (fun _ Q => Q))
    (hCompose : ∀ d₁ d₂, ∃ d,
      heat d = heat d₁ + heat d₂ ∧ work d = work d₁ + work d₂)
    (hCarnotHeat : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ Qc : ℝ, 0 < Qc → ∃ d,
        IsReversibleCarnotCycle temperature heat work cold hot d Qc)
    (hCarnotWork : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ W : ℝ, 0 < W → ∃ (d : Cycle) (Qc : ℝ),
        IsReversibleCarnotCycle temperature heat work cold hot d Qc ∧ work d = W) :
    KelvinPlanckStatement heat work ↔ ClausiusStatement temperature heat work :=
  kelvinPlanck_iff_clausius_of_carnot Reservoir Cycle temperature heat work
    hPositive hReservoirPair hCompose hCarnotHeat hCarnotWork

end WantedExt.Physics
