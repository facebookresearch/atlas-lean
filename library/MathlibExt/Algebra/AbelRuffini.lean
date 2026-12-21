/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Abel–Ruffini theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the `abel_ruffini` statement below is taken verbatim from
leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e,
module `LeanEval.Algebra.AbelRuffini` (manifest
`manifests/problems/abel_ruffini.toml`, statement revision 1, submitter
Kim Morrison), which is distributed under the Apache License, Version 2.0.
The original statement had no per-file copyright header and lean-eval
ships no `NOTICE` file. ATLAS replaced the benchmark imports with
narrow imports, placed the declaration in the
`MathlibExt.Algebra.AbelRuffiniWanted` namespace, and corrected the
source docstring's reversed forward/reverse direction descriptions.
This module proves the resulting frozen declaration.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import MathlibExt.FieldTheory.SolvableByRadicals
import MathlibExt.NumberTheory.QuinticTenFourthPowerSymmetricGalois

/-!
# Abel–Ruffini theorem

* `MathlibExt.Algebra.AbelRuffiniWanted.abel_ruffini`: Every complex root of every rational
  polynomial of a given positive degree is solvable by radicals exactly when that degree is
  at most four.
-/

@[expose] public section

namespace MathlibExt.Algebra.AbelRuffiniWanted

open Polynomial

section Helpers

private theorem exists_nonradical_root (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : ℚ[X], p.natDegree = n ∧ ∃ x : ℂ, aeval x p = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  classical
  let q : ℚ[X] := X ^ 5 - C 10 * X ^ 4 + C 2
  have hq := MetaMathlibExt.quintic_ten_fourth_power_symmetric_galois
  have hdeg : q.natDegree = 5 :=
    (card_rootSet_eq_natDegree (K := ℂ) hq.1.separable (IsAlgClosed.splits _)).symm.trans
      hq.2.1
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hq.1.degree_pos.ne'
  -- Multiplication by a power of X preserves the chosen root and raises the degree.
  refine ⟨q * X ^ (n - 5), ?_, x, ?_, hq.2.2.2.2 x hx⟩
  · rw [natDegree_mul hq.1.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow, hdeg]
    omega
  · rw [map_mul, hx, zero_mul]

private theorem root_solvableByRad_of_natDegree_le_four {p : ℚ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 4) {x : ℂ} (hx : aeval x p = 0) : x ∈ solvableByRad ℚ ℂ := by
  have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Group.IsSolvable (Equiv.Perm (p.rootSet ℂ)) :=
    Equiv.Perm.isSolvable ((p.ncard_rootSet_le ℂ).trans hdeg)
  have hsol : Group.IsSolvable p.Gal :=
    Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective p ℂ)
  let f : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  have hx' := (mem_rootSet_of_ne hp).mpr hx
  rw [← hsplit.image_rootSet f] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have hyrad : y ∈ solvableByRad ℚ (AlgebraicClosure ℚ) :=
    (MathlibExt.Algebra.SolvableByRadicalsWanted.Algebra.solvable_iff_solvableByRad ℚ p hp).mpr
      hsol y ((mem_rootSet_of_ne hp).mp hy)
  -- The preimage of the radical field is closed under taking roots.
  have hle : solvableByRad ℚ (AlgebraicClosure ℚ) ≤ (solvableByRad ℚ ℂ).comap f :=
    solvableByRad_le fun z k hk hz => show f z ∈ solvableByRad ℚ ℂ from
      solvableByRad.rad_mem hk (by rw [← map_pow]; exact hz)
  exact hle hyrad

end Helpers

/--
**Abel–Ruffini theorem.** Let $n \ge 1$ be a natural number. Every complex root of every
polynomial with rational coefficients of degree exactly $n$ is expressible by radicals over
$\mathbb{Q}$ if and only if $n \le 4$. Here a complex number is expressible by radicals over
$\mathbb{Q}$ when it lies in the smallest subfield $S$ of $\mathbb{C}$ such that $z \in S$
whenever $z \in \mathbb{C}$ and $z^k \in S$ for some integer $k \ge 1$.

The direction from radical solvability to $n \le 4$ is the classical insolvability of the
general quintic, extended to higher degrees; the converse follows from the explicit formulas
of Cardano and Ferrari for degrees at most four.

Source: P. Ruffini (1799), N. H. Abel (1824), É. Galois (1832). Listed as §57
in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf);
the general-quintic insolvability is #16 on Freek Wiedijk's *Formalizing 100
Theorems* list (https://www.cs.ru.nl/~freek/100/). Taken verbatim, with no
Lean variant, from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, manifest
`manifests/problems/abel_ruffini.toml` (statement revision 1), module
`LeanEval.Algebra.AbelRuffini`, hole `abel_ruffini`.
-/
public theorem abel_ruffini (n : ℕ) (_hn : 1 ≤ n) :
    (∀ p : ℚ[X], p.natDegree = n → ∀ x : ℂ, aeval x p = 0 →
        x ∈ solvableByRad ℚ ℂ) ↔ n ≤ 4
    := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨p, hp, x, hx, hrad⟩ := exists_nonradical_root n (by omega)
    exact hrad (h p hp x hx)
  · intro hn p hp x hx
    have hp₀ : p ≠ 0 := by
      intro h
      simp [h] at hp
      omega
    exact root_solvableByRad_of_natDegree_le_four hp₀ (hp.symm ▸ hn) hx

end MathlibExt.Algebra.AbelRuffiniWanted
