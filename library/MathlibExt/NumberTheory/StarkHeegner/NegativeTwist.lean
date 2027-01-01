/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.NegativeClassLimit
import Mathlib.Data.Nat.Squarefree

/-!
# Class numbers of the negative twists as limits of Dirichlet series

Both twists are fundamental discriminants. In particular, neither the formula nor the proof
requires their class groups to be trivial.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Real
open scoped Topology

/-- **The negative factor at conductors 21 and 33.** Let $k\in\{21,33\}$, and let $p>33$ be a
prime congruent to $19$ modulo $24$. The right-hand limit at one of the Dirichlet series for the
Kronecker character of $-kp$ is $\pi h(-kp)/(\sqrt{k}\sqrt{p})$, where $h$ is the primitive
reduced-form class number.

Source: [OpenMaths, *Class numbers II: class number one (and two)* (§§1–2,
(18.2)–(18.4))][openmaths2026classnumbersii]. -/
public theorem negative_twist_limit {k p : ℕ} (hk : k = 21 ∨ k = 33) (hp : p.Prime)
    (hl : 33 < p) (hr : p % 24 = 19) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (kroneckerSym (-((k * p : ℕ) : ℤ)) n : ℂ)) t)
      (𝓝[>] 1) (𝓝 ((π * gaussClassNumber (-((k * p : ℕ) : ℤ)) / (sqrt k * sqrt p) : ℝ) : ℂ)) := by
  have hc : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    rcases hk with rfl | rfl <;> have hn := Nat.le_of_dvd (by decide) h <;> omega
  have hks : Squarefree k := by rcases hk with rfl | rfl <;> decide +kernel
  have hsp := (Nat.squarefree_mul hc.symm).mpr ⟨hks, hp.squarefree⟩
  have hmod : k * p % 4 = 3 := by rcases hk with rfl | rfl <;> omega
  have hbig : 4 < k * p := by rcases hk with rfl | rfl <;> omega
  have h := negative_quadratic_class_limit hbig hsp hmod
  simpa only [Nat.cast_mul, sqrt_mul (Nat.cast_nonneg k)] using h

end MetaMathlibExt.StarkHeegner
