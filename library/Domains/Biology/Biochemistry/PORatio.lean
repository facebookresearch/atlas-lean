/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Mitochondrial P/O ratio

For a fixed preparation, donor and set of conditions, `poRatio` measures ATP output per
oxygen atom. `poRatio_spec` relates this yield to those per electron pair, per oxygen
molecule and per donor oxidized when the donor supplies two electrons.

## References

The ATLAS roadmap page *P/O ratio*, Definition and Properties 1–3, credits:

* I. N. Watt, M. G. Montgomery, M. J. Runswick, A. G. W. Leslie and J. E. Walker,
  *Bioenergetic cost of making an adenosine triphosphate molecule in animal mitochondria*,
  PNAS 107 (2010), 16823–16827, Bioenergetic Implications (not read; unverified).
* K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University,
  LibreTexts edition, §5.2, complex IV subsection (not read; unverified).
-/

namespace Domains.Biology.Biochemistry

open scoped NNReal

/-- **P/O ratio.** Fix an interval in which mitochondria oxidize a single donor with O₂ as
terminal acceptor. Let `p ≥ 0` count moles of external ADP converted by oxidative
phosphorylation to ATP available outside the matrix. Let `o > 0` count moles of oxygen
atoms reduced to water, not moles of O₂. The dimensionless yield `p / o` is real-valued
and need not be integral. -/
@[expose] public noncomputable def poRatio (p : ℝ≥0) (o : {x : ℝ // 0 < x}) : ℝ :=
  (p : ℝ) / o.val

/-- For `p` moles of external ADP phosphorylated and `o` moles of oxygen atoms reduced as
in `poRatio`, let `m` be the moles of O₂ consumed and `e` the moles of electrons accepted.
With two atoms and four electrons per O₂, the amount of electron pairs equals `o`. The
nonnegative P/O ratio is the ATP yield per pair, and the yield per O₂ is twice that ratio.
For a donor supplying two electrons per molecule, such as NADH or succinate oxidized to
fumarate, the yield per mole of donor `d` is also the P/O ratio. -/
public theorem poRatio_spec (p : ℝ≥0) (o : {x : ℝ // 0 < x}) {m e : ℝ}
    (hAtoms : o.val = 2 * m) (hElectrons : e = 4 * m) :
    0 ≤ poRatio p o ∧ e / 2 = o.val ∧ (p : ℝ) / (e / 2) = poRatio p o ∧
      (p : ℝ) / m = 2 * poRatio p o ∧
      ∀ d : ℝ, 2 * d = e → (p : ℝ) / d = poRatio p o := by
  have pairs : e / 2 = o.val := by linarith
  unfold poRatio
  refine ⟨div_nonneg p.property o.property.le, pairs, by rw [pairs], ?_, ?_⟩
  · have hm : m = o.val / 2 := by linarith
    rw [hm, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  · intro d hd
    rw [show d = o.val by linarith]

end Domains.Biology.Biochemistry
