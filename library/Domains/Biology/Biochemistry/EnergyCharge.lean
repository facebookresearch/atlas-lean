/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adenylate energy charge

The adenylate energy charge of a sample is a ratio of the concentrations of its three adenine
nucleotides, ATP, ADP and AMP, that weights ADP by one half.

## Main definitions

* `Domains.Biology.Biochemistry.EnergyCharge.energyCharge a d m`: the adenylate energy charge
  `(a + d / 2) / (a + d + m)`.

## Conventions

* `a`, `d` and `m` are the concentrations of ATP, ADP and AMP, as reals in one common unit.
* `energyCharge a d m` is defined for all reals and is `0` when `a + d + m = 0`; the page's
  conditions are not part of the definition, and each theorem states the hypotheses it uses.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.EnergyCharge

/-- **Adenylate energy charge.** Fix a sample or a compartment, and let $a, d, m \ge 0$ be the
concentrations of ATP, ADP and AMP in it, in one common unit, each the total over the hydrogen-ion
and magnesium species of that nucleotide, with $a + d + m > 0$. The adenylate energy charge is the
dimensionless ratio

$$E(a, d, m) = \frac{a + \tfrac12 d}{a + d + m}.$$

It satisfies $0 \le E \le 1$, and it equals $0$ when the pool is AMP alone ($a = d = 0$),
$\tfrac12$ when it is ADP alone ($a = m = 0$) and $1$ when it is ATP alone ($d = m = 0$).

The encoding of the energy charge as a real-valued function of three real concentrations is
introduced here.

Source: as defined on the repository page [Adenylate energy charge](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Biology/biochemistry/metabolism-and-bioenergetics/adenylate-energy-charge.md),
which credits A. G. Chapman, L. Fall and D. E. Atkinson, *Adenylate energy charge in Escherichia
coli during growth and starvation* (Abstract) and I. M. De la Fuente et al., *On the dynamics of
the adenylate energy system: homeorhesis vs homeostasis* (Introduction) (not read; unverified). -/
noncomputable def energyCharge (a d m : ℝ) : ℝ :=
  (a + d / 2) / (a + d + m)

-- The energy charge of nonnegative concentrations is nonnegative.
theorem energyCharge_nonneg {a d m : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ m) :
    0 ≤ energyCharge a d m := by
  unfold energyCharge
  positivity

-- The energy charge of nonnegative concentrations is at most one.
theorem energyCharge_le_one {a d m : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ m) :
    energyCharge a d m ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by linarith)

-- A pool of AMP alone has energy charge zero.
theorem energyCharge_amp (m : ℝ) : energyCharge 0 0 m = 0 := by
  simp [energyCharge]

-- A pool of ADP alone has energy charge one half.
theorem energyCharge_adp {d : ℝ} (hd : d ≠ 0) : energyCharge 0 d 0 = 1 / 2 := by
  simp only [energyCharge, zero_add, add_zero]
  rw [div_right_comm, div_self hd]

-- A pool of ATP alone has energy charge one.
theorem energyCharge_atp {a : ℝ} (ha : a ≠ 0) : energyCharge a 0 0 = 1 := by
  simp [energyCharge, ha]

end Domains.Biology.Biochemistry.EnergyCharge
