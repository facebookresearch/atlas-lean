/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Coordinates on a quotient of a $p$-adic lattice

Taking basis coordinates carries $p^r L$ onto the product of the kernels of reduction
modulo $p^r$. Passing to the quotient therefore reduces each coordinate separately.
-/

namespace Module.Basis

open scoped Pointwise

private theorem smulTop_eq_pi_reductionKer (p d r : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ^ r • (⊤ : Submodule ℤ_[p] (Fin d → ℤ_[p])) =
      Submodule.pi Set.univ (fun _ ↦ RingHom.ker (PadicInt.toZModPow (p := p) r)) := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    Submodule.mem_pi, Set.mem_univ, forall_const, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, funext_iff, Pi.smul_apply, smul_eq_mul]
  simp only [dvd_def, Classical.skolem, eq_comm]

variable {p d : ℕ} [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]

/-- **Coordinates on a quotient of a $p$-adic lattice.** For a prime $p$ and a lattice $L$
with a fixed $\mathbb Z_p$-basis of size $d$, reduction of basis coordinates gives an additive
isomorphism $L/p^r L \simeq (\mathbb Z/p^r\mathbb Z)^d$. Only the based module is needed,
not its embedding in a vector space. The case $r=0$ is included here.

Source: The ATLAS roadmap credits [J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois
Representations* (§2.1.1, Remark 2.8, p. 49; §1.4.1, proof of Proposition 1.91, last map in
(1.65), p. 35)][fontaineOuyang2022padic] (not read; unverified). -/
public noncomputable def padicQuotientCoordinates (e : Basis (Fin d) ℤ_[p] L) (r : ℕ) :
    QuotSMulTop ((p : ℤ_[p]) ^ r) L ≃+ (Fin d → ZMod (p ^ r)) :=
  let f := PadicInt.toZModPow (p := p) r
  let residue := RingHom.quotientKerEquivOfRightInverse (f := f) (g := fun z ↦ (z.val : ℤ_[p]))
    (fun z ↦ by simp [f])
  let coords := QuotSMulTop.congr ((p : ℤ_[p]) ^ r) e.equivFun
  let split := (Submodule.quotEquivOfEq _ _ (smulTop_eq_pi_reductionKer p d r)).trans
    (Submodule.quotientPi fun _ ↦ RingHom.ker f)
  (coords.trans split).toAddEquiv.trans (AddEquiv.piCongrRight fun _ ↦ residue.toAddEquiv)

/-- **Coordinates on a quotient of a $p$-adic lattice.** For coefficients $a_i\in\mathbb Z_p$
and basis vectors $e_i$, the class of $\sum_i a_i e_i$ maps to $(\overline{a_i})_i$. Each
residue has the unique representative $0\le b_i<p^r$ with $a_i-b_i\in p^r\mathbb Z_p$.

Source: The ATLAS roadmap credits [J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois
Representations* (§2.1.1, Remark 2.8, p. 49; §1.4.1, proof of Proposition 1.91, last map in
(1.65), p. 35)][fontaineOuyang2022padic] (not read; unverified). -/
public theorem padicQuotientCoordinates_mk_sum (e : Basis (Fin d) ℤ_[p] L) (r : ℕ)
    (a : Fin d → ℤ_[p]) :
    e.padicQuotientCoordinates r (Submodule.Quotient.mk (∑ i, a i • e i)) =
      fun i ↦ PadicInt.toZModPow r (a i) := by
  change (fun i ↦ PadicInt.toZModPow r (e.equivFun (∑ j, a j • e j) i)) = _
  rw [← e.equivFun_symm_apply, e.equivFun.apply_symm_apply]

end Module.Basis
