/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gravity model of commuting flows

The gravity commuting flow `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ` and the destination-choice
probability `Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ`, with the proof that for resident populations `Nᵢ > 0`
and pairwise distances `dᵢⱼ > 0` for `j ≠ i`, with `θ > 0`, `τt ≥ 0`, and real `τf, ρ`,
the flows satisfy, for `j ≠ i`, the log-linear form and the `θ`- and `τf`-free
destination-choice ratio, as well as the factored total outflow from `i`, and the symmetry
criterion (`Tᵢⱼ = Tⱼᵢ` for all pairs `i ≠ j` if and only if `τf = τt`, when distances are
symmetric and at least two populations differ).

Sources: M. Ajelli, B. Gonçalves, D. Balcan, V. Colizza, H. Hu, J. J. Ramasco, S. Merler and
A. Vespignani, "Comparing large-scale computational approaches to epidemic modeling:
agent-based versus structured metapopulation models", BMC Infect. Dis. 10 (2010) 190,
doi:10.1186/1471-2334-10-190, Eq. (1); D. Balcan, V. Colizza, B. Gonçalves, H. Hu,
J. J. Ramasco and A. Vespignani, "Multiscale mobility networks and the spatial spreading of
infectious diseases", Proc. Natl. Acad. Sci. USA 106 (2009) 21484–21489,
doi:10.1073/pnas.0906910106.
-/

@[expose] public section

namespace WantedExt.Biology.GravityCommutingFlowWanted

/-- **Gravity commuting flow.** The expected commuting flow `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ`
from spatial unit `i` to spatial unit `j`, with resident populations `N`, pairwise distances
`d`, proportionality constant `θ`, donor and recipient size exponents `τf`, `τt`, and distance
exponent `ρ`. Defined for all real inputs: `xʸ` is the real power (`exp(y log x)` for `x > 0`,
`0ʸ = 0` for `y ≠ 0` and `0⁰ = 1`, `exp(y log |x|) cos(πy)` for `x < 0`), and a quotient by `0`
is `0`. Ajelli et al. (2010), Eq. (1), use this form for two municipalities `i ≠ j` with `Nᵢ`,
`Nⱼ` residents at distance `dᵢⱼ`, a proportionality constant `θ` and fitted `τf = 0.28`,
`τt = 0.66`, `ρ = 2.95`. -/
noncomputable def gravityFlow {ι : Type*} (N : ι → ℝ) (d : ι → ι → ℝ) (θ τf τt ρ : ℝ)
    (i j : ι) : ℝ :=
  θ * (N i ^ τf) * (N j ^ τt) / ((d i j) ^ ρ)

/-- **Destination-choice probability.** The quotient `Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ` of the gravity flow
from `i` to `j` by the total outflow from `i` over all other units of a finite set of units. It
is read as the probability that a commuter resident in `i` works or studies in `j` for distinct
units with positive populations and distances (the setting of Ajelli et al. (2010), Eq. (1));
for `j = i`, other inputs, or a zero total outflow it is only the quotient, with `x / 0 = 0`. -/
noncomputable def destChoiceProb {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℝ)
    (d : ι → ι → ℝ) (θ τf τt ρ : ℝ) (i j : ι) : ℝ :=
  gravityFlow N d θ τf τt ρ i j /
    ∑ l ∈ Finset.univ.filter (· ≠ i), gravityFlow N d θ τf τt ρ i l

private theorem gravityFlow_factor {ι : Type*} (N : ι → ℝ) (d : ι → ι → ℝ)
    (θ τf τt ρ : ℝ) (i l : ι) (hdl : 0 < d i l) :
    gravityFlow N d θ τf τt ρ i l
      = (θ * (N i ^ τf)) * ((N l ^ τt) * ((d i l) ^ (-ρ))) := by
  unfold gravityFlow
  have h : (d i l ^ (-ρ)) = ((d i l ^ ρ))⁻¹ :=
    Real.rpow_neg (le_of_lt hdl) ρ
  rw [h, div_eq_mul_inv]
  ring

private theorem gravityFlow_log {ι : Type*} (N : ι → ℝ) (d : ι → ι → ℝ)
    (θ τf τt ρ : ℝ) (i j : ι) (hNi : 0 < N i) (hNj : 0 < N j)
    (hdij : 0 < d i j) (hθ : 0 < θ) :
    Real.log (gravityFlow N d θ τf τt ρ i j)
      = Real.log θ + τf * Real.log (N i) + τt * Real.log (N j)
        - ρ * Real.log (d i j) := by
  have hNi_rpow_pos : 0 < (N i ^ τf) := Real.rpow_pos_of_pos hNi τf
  have hNj_rpow_pos : 0 < (N j ^ τt) := Real.rpow_pos_of_pos hNj τt
  have hd_rpow_pos : 0 < ((d i j) ^ ρ) := Real.rpow_pos_of_pos hdij ρ
  have hnum_ne : θ * (N i ^ τf) * (N j ^ τt) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos hθ hNi_rpow_pos) hNj_rpow_pos)
  have hden_ne : ((d i j) ^ ρ) ≠ 0 := ne_of_gt hd_rpow_pos
  have hθA_ne : θ * (N i ^ τf) ≠ 0 := ne_of_gt (mul_pos hθ hNi_rpow_pos)
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hNi_ne : (N i ^ τf) ≠ 0 := ne_of_gt hNi_rpow_pos
  have hNj_ne : (N j ^ τt) ≠ 0 := ne_of_gt hNj_rpow_pos
  unfold gravityFlow
  rw [Real.log_div hnum_ne hden_ne, Real.log_mul hθA_ne hNj_ne,
    Real.log_mul hθ_ne hNi_ne, Real.log_rpow hNi τf, Real.log_rpow hNj τt,
    Real.log_rpow hdij ρ]

private theorem totalOutflow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℝ) (d : ι → ι → ℝ) (θ τf τt ρ : ℝ) (i : ι)
    (hd : ∀ l, l ≠ i → 0 < d i l) :
    (∑ l ∈ Finset.univ.filter (· ≠ i), gravityFlow N d θ τf τt ρ i l)
      = θ * (N i ^ τf)
        * (∑ l ∈ Finset.univ.filter (· ≠ i),
          (N l ^ τt) * ((d i l) ^ (-ρ))) := by
  have hfactor : ∀ l ∈ Finset.univ.filter (· ≠ i),
      gravityFlow N d θ τf τt ρ i l
        = (θ * (N i ^ τf)) * ((N l ^ τt) * ((d i l) ^ (-ρ))) := by
    intro l hl
    have hli : l ≠ i := (Finset.mem_filter.mp hl).2
    exact gravityFlow_factor N d θ τf τt ρ i l (hd l hli)
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]

/-- **Gravity model of commuting flows.** Let spatial units have resident populations `Nᵢ > 0`
and pairwise distances `dᵢⱼ > 0` for `j ≠ i`, with `θ > 0`, `τt ≥ 0`, and real `τf, ρ`. Then
the
gravity flows `Tᵢⱼ = θ Nᵢ^τf Nⱼ^τt / dᵢⱼ^ρ` satisfy: (1) the log-linear form
`log Tᵢⱼ = log θ + τf log Nᵢ + τt log Nⱼ - ρ log dᵢⱼ` for `j ≠ i` (as background, not part of
the statement: this lets the parameters be estimated by regression of log flows on log
populations and log distances); (2) for `j ≠ i`, the destination-choice probabilities
`Tᵢⱼ / ∑_{l ≠ i} Tᵢₗ` equal the `θ`- and `τf`-free ratio
`(Nⱼ^τt dᵢⱼ^{-ρ}) / ∑_{l ≠ i} Nₗ^τt dᵢₗ^{-ρ}`, while the total outflow from `i` is
`θ Nᵢ^τf ∑_{l ≠ i} Nₗ^τt dᵢₗ^{-ρ}`; (3) flows are symmetric (`Tᵢⱼ = Tⱼᵢ` for all pairs
`i ≠ j`) if and only if `τf = τt`, under the additional premises, scoped to this conclusion
only, that distances are symmetric and at least two populations differ.

Sources: Ajelli et al. (2010), Eq. (1); Balcan et al. (2009).
Ajelli et al. (2010), Eq. (1), fit the power-law commuting model with `τf ≥ 0` and `ρ > 0`; the
algebraic conclusions for arbitrary real exponents `τf, ρ` are derived here. -/
public theorem gravityCommutingFlow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℝ) (d : ι → ι → ℝ) (θ τf τt ρ : ℝ)
    (hN : ∀ i, 0 < N i) (hd : ∀ i j, i ≠ j → 0 < d i j)
    (hθ : 0 < θ) (hτt : 0 ≤ τt) :
    (∀ i j, i ≠ j → Real.log (gravityFlow N d θ τf τt ρ i j)
      = Real.log θ + τf * Real.log (N i) + τt * Real.log (N j) - ρ * Real.log (d i j))
    ∧ (∀ i j, i ≠ j → destChoiceProb N d θ τf τt ρ i j
        = ((N j ^ τt) * ((d i j) ^ (-ρ)))
          / (∑ l ∈ Finset.univ.filter (· ≠ i), (N l ^ τt) * ((d i l) ^ (-ρ))))
    ∧ (∀ i, (∑ l ∈ Finset.univ.filter (· ≠ i), gravityFlow N d θ τf τt ρ i l)
        = θ * (N i ^ τf)
          * (∑ l ∈ Finset.univ.filter (· ≠ i), (N l ^ τt) * ((d i l) ^ (-ρ))))
    ∧ ((∀ i j, d i j = d j i) → (∃ a b, N a ≠ N b) →
        ((∀ i j, i ≠ j → gravityFlow N d θ τf τt ρ i j = gravityFlow N d θ τf τt ρ j i)
          ↔ τf = τt)) := by
  have _ : 0 ≤ τt := hτt
  have hlog : ∀ i j, i ≠ j → Real.log (gravityFlow N d θ τf τt ρ i j)
      = Real.log θ + τf * Real.log (N i) + τt * Real.log (N j)
        - ρ * Real.log (d i j) := by
    intro i j hij
    exact gravityFlow_log N d θ τf τt ρ i j (hN i) (hN j) (hd i j hij) hθ
  have htotal : ∀ i, (∑ l ∈ Finset.univ.filter (· ≠ i),
        gravityFlow N d θ τf τt ρ i l)
      = θ * (N i ^ τf)
        * (∑ l ∈ Finset.univ.filter (· ≠ i),
          (N l ^ τt) * ((d i l) ^ (-ρ))) := by
    intro i
    exact totalOutflow_eq N d θ τf τt ρ i (fun l hl => hd i l (Ne.symm hl))
  refine ⟨hlog, ?hdest, htotal, ?hsymm⟩
  · intro i j hij
    unfold destChoiceProb
    have hC_ne : θ * (N i ^ τf) ≠ 0 :=
      ne_of_gt (mul_pos hθ (Real.rpow_pos_of_pos (hN i) τf))
    have hnum := gravityFlow_factor N d θ τf τt ρ i j (hd i j hij)
    have hden := htotal i
    rw [hnum, hden]
    exact mul_div_mul_left _ _ hC_ne
  · intro hdsymm hex
    constructor
    · intro hsymm
      obtain ⟨a, b, hab⟩ := hex
      have hab_ne : a ≠ b := fun h => hab (congrArg N h)
      have heq : gravityFlow N d θ τf τt ρ a b
          = gravityFlow N d θ τf τt ρ b a := hsymm a b hab_ne
      have hlog_ab := hlog a b hab_ne
      have hlog_ba := hlog b a (Ne.symm hab_ne)
      have h : Real.log θ + τf * Real.log (N a) + τt * Real.log (N b)
          - ρ * Real.log (d a b)
          = Real.log θ + τf * Real.log (N b) + τt * Real.log (N a)
          - ρ * Real.log (d b a) := by
        rw [← hlog_ab, ← hlog_ba, heq]
      rw [hdsymm a b] at h
      have h3 : (τf - τt) * (Real.log (N a) - Real.log (N b)) = 0 := by
        linear_combination h
      have hlog_ne : Real.log (N a) ≠ Real.log (N b) := by
        intro heq2
        apply hab
        have h1 := congrArg Real.exp heq2
        rw [Real.exp_log (hN a), Real.exp_log (hN b)] at h1
        exact h1
      rcases mul_eq_zero.mp h3 with hzero | hzero
      · exact sub_eq_zero.mp hzero
      · exact absurd (sub_eq_zero.mp hzero) hlog_ne
    · intro heq
      subst heq
      intro i j _
      unfold gravityFlow
      rw [hdsymm i j]
      ring

end WantedExt.Biology.GravityCommutingFlowWanted
