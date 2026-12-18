/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalProductWindowModuleTermAssembly
public import MathlibExtTest.Algebra.Homology.ProductTotalUnboundedZModSix
import Mathlib.Tactic

/-!
# Original finite-window assembly retains a nonzero signed residue differential

Use the original integer-unbounded bicomplex of integer-linear $\mathbb Z/6$
modules with alternating resolution maps $3$ and $2$. Its given product total,
original cutoff-one tail, and original coordinate-one input are unchanged. The
original differential has signed coordinate $-2=4$, distinguished from $0$ and
from the unsigned value $2$.

The actual finite-window projections of that input are compatible and assemble
back to the same original tail term. The original windows detect its nonzero
differential, so some projected input is not a cycle. Thus actual term assembly
does not turn an arbitrary compatible term family into a cycle: the native cycle
condition is retained in the cycle-lifting statement.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open MathlibExtTest.ProductTotalUnboundedZModSix

namespace MathlibExtTest.OriginalProductWindowTermAssemblyZModSix

local instance originalCoordinateProducts (n : ℤ) : HasProduct (productTotalNatFamily grid n) :=
  productTotalNatHasProduct grid grid_negative_second n

local notation "X" => productTotalNatFamily grid
local notation "χ" => productTotalNatTermIso grid grid_negative_second
local notation "b" => productTotalNatDiagonal grid
local notation "a" => productTotalNatEarlier grid
local notation "hrow" => productTotalNatDifferential_rows grid grid_negative_second
local notation "pr" => countableProductPrefixProjection originalTotal X χ b a hrow 1
local notation "T" => kernel pr
local notation "W" => originalProductWindowSystem originalTotal X χ b a hrow 1
local notation "q" => originalProductWindowCut originalTotal X χ b a hrow 1
local notation "bond" => originalProductWindowBond originalTotal X χ b a hrow 1

/-- **The same original coordinate-one tail input.** The native kernel lift is
unchanged; it is a term of the actual original cutoff-one tail.

Source: derived here. -/
abbrev input : T.X 0 := tailInput

/-- **The same original signed tail differential.** Apply the actual tail
cochain differential $d^0$ to that original input.

Source: derived here. -/
def output : T.X 1 := T.d 0 1 input

/-- **The original signed output is four.** Original tail inclusion and the
original total coordinate reader retain $-2=4\pmod6$.

Source: derived here. -/
lemma output_readout : outputReader ((kernel.ι pr).f 1 output) = (4 : R) :=
  tail_signed_output

/-- **The original signed output is nonzero.** Its actual readout is
$4\ne0\pmod6$, so the same original differential term cannot vanish.

Source: derived here. -/
lemma output_ne_zero : output ≠ 0 := by
  intro h
  have hh := output_readout
  rw [h, map_zero, map_zero] at hh
  exact (by decide : (0 : R) ≠ 4) hh

/-- **The original phase differs from the unsigned coefficient.** The computed
readout $4$ differs from $2$ in the original residue module.

Source: derived here. -/
lemma output_distinguishes_unsigned : outputReader ((kernel.ι pr).f 1 output) ≠ (2 : R) := by
  rw [output_readout]
  decide

/-- **The original input is not a cycle.** Its actual original tail
$d^0$-differential is the nonzero term above.

Source: derived here. -/
lemma input_not_cycle : input ∉ originalModuleCycles T 0 := by
  intro h
  rw [originalModuleCycles, LinearMap.mem_ker] at h
  rw [HomologicalComplex.dFrom,
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl)] at h
  change output = 0 at h
  exact output_ne_zero h

/-- **The actual original finite-window input family.** Every term is the
original cochain cut $q_r$ applied to the same original input.

Source: derived here. -/
def windowInput (r : ℕ) : (W r).X 0 := (q r).f 0 input

/-- **Original finite-window inputs are compatible.** The actual original band
restriction after the deeper cut is the original smaller cut.

Source: derived here. -/
lemma windowInput_compatible : CompatibleWindowTermValues W bond 0 windowInput := by
  intro r
  have h := congrArg (fun f : T ⟶ W r => f.f 0 input)
    (countableProductBandProjection_restriction originalTotal X χ b a hrow
      1 (1 + r + 1) (1 + (r + 1) + 1) (by omega))
  exact h

/-- **The computed term assembly retains every original finite window.** The
actual original-coordinate assembly theorem applies to this compatible family.

Source: derived here. -/
lemma windowInput_reconstruction_exists :
    ∃ z : T.X 0, ∀ r, (q r).f 0 z = windowInput r :=
  originalProductWindowTerms_assemble originalTotal X χ b a hrow 1 0
    windowInput windowInput_compatible

/-- **Every reconstruction is the same original input.** Joint detection by the
actual original windows kills the difference of any reconstructed term and the
original input.

Source: derived here. -/
lemma windowInput_reconstruction_unique (z : T.X 0)
    (hz : ∀ r, (q r).f 0 z = windowInput r) : z = input := by
  apply sub_eq_zero.mp
  apply originalProductWindowTerms_jointly_zero originalTotal X χ b a hrow 1 0 (z - input)
  intro r
  rw [map_sub, hz r]
  exact sub_self _

/-- **An actual finite window detects the original nonzero differential.** If
every original degree-one window projection vanished, joint detection would
contradict the actual signed output.

Source: derived here. -/
lemma someWindowOutput_nonzero : ∃ r, (q r).f 1 output ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  exact output_ne_zero
    (originalProductWindowTerms_jointly_zero originalTotal X χ b a hrow 1 1 output h)

/-- **Some actual projected input is not a cycle.** Otherwise actual window
cycle detection would make the original noncycle input a cycle.

Source: derived here. -/
lemma someWindowInput_not_cycle : ∃ r, (W r).dFrom 0 (windowInput r) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  exact input_not_cycle (assembledOriginalTerm_isCycle T W q 0
    (originalProductWindowTerms_jointly_zero originalTotal X χ b a hrow 1
      ((ComplexShape.up ℤ).next 0)) input h)

end MathlibExtTest.OriginalProductWindowTermAssemblyZModSix
