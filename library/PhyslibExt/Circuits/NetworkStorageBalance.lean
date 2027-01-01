/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import PhyslibExt.Circuits.TellegenPowerBalance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Network storage balance

## i. Overview

The sole lumped R/L/C/source branch-partition carrier for ECE
network energy accounting. Branches are partitioned exactly once
into resistor, inductor, capacitor and source classes; branch
voltages come from node potentials through the (head-positive)
incidence transpose `v = Bᵀ *ᵥ phi` and branch currents satisfy
KCL `B *ᵥ iB = j` with independently supplied node injections `j`.
Stored energy is diagonal only:
`∑_C C_e * v_e^2 / 2 + ∑_L L_e * i_e^2 / 2`, no mutual inductance.
Source branches and injections are separate binders and are each
counted once. Real model only; no complex AC or SPD argument is
used.

## ii. Key results

- `branch_power_eq_node_power`: Tellegen's identity
  `v ⬝ᵥ iB = phi ⬝ᵥ j` from KVL and KCL, the `Fin`-indexed
  specialization of
  `PhyslibExt.Circuits.TellegenPowerBalance.branchPower_eq_nodePower`.
- `storedEnergy_nonneg`: stored energy is nonnegative for
  nonnegative capacitance and inductance values.
- `hasDerivAt_storedEnergy`: the stored-energy derivative is the
  sum of capacitor and inductor branch powers.
- `network_storage_deriv_eq_supplied_minus_losses`: the headline
  balance `dE/dt = phi ⬝ᵥ j - sourceAbsorbedPower - resistiveLoss`.
- `network_energy_sub_le_integral_supplied`: the finite-horizon
  FTC corollary bounding the stored-energy increase by the
  integral of supplied power under nonnegative losses.

## iii. Table of contents

- A. The branch-partition storage carrier

## iv. References

- J. W. Nilsson and S. A. Riedel, *Electric Circuits*, eleventh
  edition, Pearson, 2019: branch power balance (Tellegen's
  theorem), capacitor and inductor stored energy, and absorbed
  power sign conventions.

## A. The branch-partition storage carrier
-/

@[expose] public section

namespace PhyslibExt.Circuits.NetworkStorageBalance

/-- Branch partition carrier: `Rset`, `Lset`, `Cset`, `Sset` are
pairwise disjoint and cover every branch exactly once. This is the
sole lumped R/L/C/source partition owned by this leaf. -/
def IsBranchPartition (nB : ℕ) (Rset Lset Cset Sset : Finset (Fin nB)) :
    Prop :=
  Disjoint Rset Lset ∧ Disjoint Rset Cset ∧ Disjoint Rset Sset ∧
    Disjoint Lset Cset ∧ Disjoint Lset Sset ∧ Disjoint Cset Sset ∧
    Rset ∪ Lset ∪ Cset ∪ Sset = Finset.univ

/-- Stored energy: capacitor energy plus inductor energy,
`sum_C C_e * (v_e)^2 / 2 + sum_L L_e * (i_e)^2 / 2`. Diagonal only;
no mutual inductance. -/
noncomputable def storedEnergy (nB : ℕ) (Cset Lset : Finset (Fin nB))
    (Cval Lval : Fin nB → ℝ) (v iB : Fin nB → ℝ) : ℝ :=
  (∑ e ∈ Cset, Cval e * (v e) ^ 2 / 2) +
    ∑ e ∈ Lset, Lval e * (iB e) ^ 2 / 2

/-- Resistive absorbed power: `sum_R R_e * (i_e)^2`, a loss (nonnegative) for nonnegative
resistances. -/
def resistiveLoss (nB : ℕ) (Rset : Finset (Fin nB))
    (Rval : Fin nB → ℝ) (iB : Fin nB → ℝ) : ℝ :=
  ∑ e ∈ Rset, Rval e * (iB e) ^ 2

/-- Source absorbed power: `sum_source v_e * i_e`. Delivered source
power is minus this quantity. -/
def sourceAbsorbedPower (nB : ℕ) (Sset : Finset (Fin nB))
    (v iB : Fin nB → ℝ) : ℝ :=
  ∑ e ∈ Sset, v e * iB e

/-- Tellegen / matrix power balance: under KVL `v = B^T phi` and
KCL `B i = j`, total branch absorbed power `v ⬝ᵥ i` equals supplied
node power `phi ⬝ᵥ j`. This is the `Fin`-indexed specialization of
`PhyslibExt.Circuits.TellegenPowerBalance.branchPower_eq_nodePower`. -/
lemma branch_power_eq_node_power (nN nB : ℕ)
    (B : Matrix (Fin nN) (Fin nB) ℝ) (phi : Fin nN → ℝ)
    (j : Fin nN → ℝ) (v iB : Fin nB → ℝ)
    (hKVL : v = Matrix.mulVec (Matrix.transpose B) phi)
    (hKCL : Matrix.mulVec B iB = j) :
    dotProduct v iB = dotProduct phi j :=
  PhyslibExt.Circuits.TellegenPowerBalance.branchPower_eq_nodePower B phi j v iB hKVL hKCL

/-- Total branch absorbed power splits over the four partition
classes exactly once. -/
lemma total_branch_power_eq_sum_classes (nB : ℕ)
    (Rset Lset Cset Sset : Finset (Fin nB))
    (hpart : IsBranchPartition nB Rset Lset Cset Sset)
    (v iB : Fin nB → ℝ) :
    (∑ e : Fin nB, v e * iB e) =
      (∑ e ∈ Rset, v e * iB e) + (∑ e ∈ Lset, v e * iB e) +
        (∑ e ∈ Cset, v e * iB e) + (∑ e ∈ Sset, v e * iB e) := by
  obtain ⟨hRL, hRC, hRS, hLC, hLS, hCS, hunion⟩ := hpart
  have hRL_disj_C : Disjoint (Rset ∪ Lset) Cset :=
    Finset.disjoint_union_left.mpr ⟨hRC, hLC⟩
  have hRL_disj_S : Disjoint (Rset ∪ Lset) Sset :=
    Finset.disjoint_union_left.mpr ⟨hRS, hLS⟩
  have hRLC_disj_S : Disjoint (Rset ∪ Lset ∪ Cset) Sset :=
    Finset.disjoint_union_left.mpr ⟨hRL_disj_S, hCS⟩
  have huniv : (∑ e : Fin nB, v e * iB e)
      = ∑ e ∈ Rset ∪ Lset ∪ Cset ∪ Sset, v e * iB e := by
    rw [hunion]
  rw [huniv, Finset.sum_union hRLC_disj_S, Finset.sum_union hRL_disj_C,
    Finset.sum_union hRL]

/-- Stored energy is nonnegative when capacitance and inductance
values are nonnegative on their classes. -/
lemma storedEnergy_nonneg (nB : ℕ) (Cset Lset : Finset (Fin nB))
    (Cval Lval : Fin nB → ℝ) (v iB : Fin nB → ℝ)
    (hC : ∀ e ∈ Cset, 0 ≤ Cval e) (hL : ∀ e ∈ Lset, 0 ≤ Lval e) :
    0 ≤ storedEnergy nB Cset Lset Cval Lval v iB := by
  exact add_nonneg
    (Finset.sum_nonneg fun e he => div_nonneg (mul_nonneg (hC e he) (sq_nonneg _)) two_pos.le)
    (Finset.sum_nonneg fun e he => div_nonneg (mul_nonneg (hL e he) (sq_nonneg _)) two_pos.le)

/-- If `f` has derivative `f'` at `t`, then `s ↦ c * (f s) ^ 2 / 2` has derivative
`c * f t * f'` at `t`. -/
private lemma hasDerivAt_const_mul_sq_div_two (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => c * (f s) ^ 2 / 2) (c * f t * f') t := by
  convert ((hf.pow 2).const_mul c).div_const 2 using 1
  push_cast
  ring

/-- Derivative of stored energy is the absorbed power of the
capacitor and inductor branches, under their constitutive laws and
differentiability of the storage coordinates at `t`. -/
lemma hasDerivAt_storedEnergy (nB : ℕ)
    (Cset Lset : Finset (Fin nB)) (Cval Lval : Fin nB → ℝ)
    (v iB : ℝ → Fin nB → ℝ) (t : ℝ)
    (hClaw : ∀ e ∈ Cset, iB t e = Cval e * deriv (fun s => v s e) t)
    (hLlaw : ∀ e ∈ Lset, v t e = Lval e * deriv (fun s => iB s e) t)
    (hCdiff : ∀ e ∈ Cset, DifferentiableAt ℝ (fun s => v s e) t)
    (hLdiff : ∀ e ∈ Lset, DifferentiableAt ℝ (fun s => iB s e) t) :
    HasDerivAt (fun s => storedEnergy nB Cset Lset Cval Lval (v s) (iB s))
      ((∑ e ∈ Cset, v t e * iB t e) + ∑ e ∈ Lset, v t e * iB t e) t := by
  refine (HasDerivAt.fun_sum fun e he => ?_).fun_add (HasDerivAt.fun_sum fun e he => ?_)
  · refine (hasDerivAt_const_mul_sq_div_two (Cval e) (hCdiff e he).hasDerivAt).congr_deriv ?_
    rw [hClaw e he]
    ring
  · refine (hasDerivAt_const_mul_sq_div_two (Lval e) (hLdiff e he).hasDerivAt).congr_deriv ?_
    rw [hLlaw e he]
    ring

/-- **Network storage balance.** At a time `t`, under KVL, KCL, the branch partition, the R/C/L
branch laws (for arbitrary real resistances, inductances, and capacitances), and
differentiability of the capacitor voltages and inductor currents at `t`, the derivative of stored
energy equals supplied node power minus source absorbed power minus resistive loss:
`dE/dt = phi ⬝ᵥ j - sum_source (v_e * i_e) - sum_R R_e * (i_e)^2`. -/
lemma network_storage_deriv_eq_supplied_minus_losses (nN nB : ℕ)
    (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB))
    (hpart : IsBranchPartition nB Rset Lset Cset Sset)
    (Rval Lval Cval : Fin nB → ℝ)
    (phi j : ℝ → Fin nN → ℝ) (v iB : ℝ → Fin nB → ℝ) (t : ℝ)
    (hKVL : v t = Matrix.mulVec (Matrix.transpose B) (phi t))
    (hKCL : Matrix.mulVec B (iB t) = j t)
    (hRlaw : ∀ e ∈ Rset, v t e = Rval e * iB t e)
    (hClaw : ∀ e ∈ Cset, iB t e = Cval e * deriv (fun s => v s e) t)
    (hLlaw : ∀ e ∈ Lset, v t e = Lval e * deriv (fun s => iB s e) t)
    (hCdiff : ∀ e ∈ Cset, DifferentiableAt ℝ (fun s => v s e) t)
    (hLdiff : ∀ e ∈ Lset, DifferentiableAt ℝ (fun s => iB s e) t) :
    deriv (fun s => storedEnergy nB Cset Lset Cval Lval (v s) (iB s)) t =
      dotProduct (phi t) (j t) -
        sourceAbsorbedPower nB Sset (v t) (iB t) -
        resistiveLoss nB Rset Rval (iB t) := by
  have hRsum : (∑ e ∈ Rset, v t e * iB t e) = resistiveLoss nB Rset Rval (iB t) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hRlaw e he, sq, mul_assoc]
  rw [(hasDerivAt_storedEnergy nB Cset Lset Cval Lval v iB t hClaw hLlaw hCdiff hLdiff).deriv,
    ← branch_power_eq_node_power nN nB B (phi t) (j t) (v t) (iB t) hKVL hKCL, dotProduct,
    total_branch_power_eq_sum_classes nB Rset Lset Cset Sset hpart, hRsum, sourceAbsorbedPower]
  ring

/-- **Finite-horizon energy inequality (FTC / nonnegative loss).**
For `a ≤ b` and a branch partition, if the circuit laws (KVL, KCL, and the resistor, capacitor and
inductor branch laws) hold at every `s ∈ [a, b]`, so that the
storage-balance identity is derived from the network model there
rather than assumed, with nonnegative resistances (and arbitrary real inductances and
capacitances), the capacitor voltages and inductor currents differentiable at every point of
`[a, b]` (two-sided at the
endpoints), the supplied power
`phi ⬝ᵥ j - sum_source v_e * i_e` continuous on `[a, b]` and the supplied power minus the
resistive loss interval integrable, then
`E(b) - E(a) <= ∫ s in a..b, (phi ⬝ᵥ j - sum_source v_e * i_e)`. -/
lemma network_energy_sub_le_integral_supplied (nN nB : ℕ)
    (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB))
    (hpart : IsBranchPartition nB Rset Lset Cset Sset)
    (Rval Lval Cval : Fin nB → ℝ)
    (hR : ∀ e ∈ Rset, 0 ≤ Rval e)
    (phi j : ℝ → Fin nN → ℝ) (v iB : ℝ → Fin nB → ℝ)
    (a b : ℝ) (hab : a ≤ b)
    (hKVL : ∀ s ∈ Set.Icc a b,
      v s = Matrix.mulVec (Matrix.transpose B) (phi s))
    (hKCL : ∀ s ∈ Set.Icc a b, Matrix.mulVec B (iB s) = j s)
    (hRlaw : ∀ s ∈ Set.Icc a b, ∀ e ∈ Rset, v s e = Rval e * iB s e)
    (hClaw : ∀ s ∈ Set.Icc a b, ∀ e ∈ Cset,
      iB s e = Cval e * deriv (fun τ => v τ e) s)
    (hLlaw : ∀ s ∈ Set.Icc a b, ∀ e ∈ Lset,
      v s e = Lval e * deriv (fun τ => iB τ e) s)
    (hCdiff : ∀ s ∈ Set.Icc a b, ∀ e ∈ Cset,
      DifferentiableAt ℝ (fun τ => v τ e) s)
    (hLdiff : ∀ s ∈ Set.Icc a b, ∀ e ∈ Lset,
      DifferentiableAt ℝ (fun τ => iB τ e) s)
    (hsupplied_cont : ContinuousOn
      (fun s => dotProduct (phi s) (j s) -
        sourceAbsorbedPower nB Sset (v s) (iB s)) (Set.Icc a b))
    (hderiv_int : IntervalIntegrable
      (fun s => dotProduct (phi s) (j s) -
        sourceAbsorbedPower nB Sset (v s) (iB s) -
        resistiveLoss nB Rset Rval (iB s))
      MeasureTheory.volume a b) :
    storedEnergy nB Cset Lset Cval Lval (v b) (iB b) -
        storedEnergy nB Cset Lset Cval Lval (v a) (iB a) ≤
      ∫ s in a..b, (dotProduct (phi s) (j s) -
        sourceAbsorbedPower nB Sset (v s) (iB s)) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun τ => storedEnergy nB Cset Lset Cval Lval (v τ) (iB τ))
        (dotProduct (phi s) (j s) -
          sourceAbsorbedPower nB Sset (v s) (iB s) -
          resistiveLoss nB Rset Rval (iB s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hE := hasDerivAt_storedEnergy nB Cset Lset Cval Lval v iB s
      (hClaw s hs) (hLlaw s hs) (hCdiff s hs) (hLdiff s hs)
    have hbal := network_storage_deriv_eq_supplied_minus_losses nN nB B
      Rset Lset Cset Sset hpart Rval Lval Cval phi j v iB s
      (hKVL s hs) (hKCL s hs) (hRlaw s hs) (hClaw s hs) (hLlaw s hs)
      (hCdiff s hs) (hLdiff s hs)
    exact hE.congr_deriv (hE.deriv.symm.trans hbal)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hderiv_int]
  exact intervalIntegral.integral_mono_on hab hderiv_int
    (hsupplied_cont.intervalIntegrable_of_Icc hab) fun _ _ =>
      sub_le_self _ (Finset.sum_nonneg fun e he => mul_nonneg (hR e he) (sq_nonneg _))

end PhyslibExt.Circuits.NetworkStorageBalance
