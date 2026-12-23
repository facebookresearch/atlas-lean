/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ResidualModularity
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0

/-! # Hecke operators at primes dividing the level of a weight-two newform -/

open CongruenceSubgroup ModularFormClass

namespace CuspForm

/-- **The $U_p$ action on weight-two newforms.** Let $N \ge 1$ and let $f = \sum a_n q^n$ be
in the new subspace of weight-two cusp forms on $\Gamma_0(N)$, with $a_1 = 1$ and
$T_\ell f = a_\ell f$ for every prime $\ell \nmid N$. Then $U_p f = a_p f$ for every prime
$p \mid N$, so $f$ is a normalized eigenform on $\Gamma_0(N)$.

Source: ATLAS, `af_7a7e5bd8cba1290224b33a67` (statement), citing W. Stein,
*Newforms and Euler Products*, Math 252 lecture notes (2003),
Theorem 11.1.10(1), p. 96 (not read; unverified). -/
public theorem_wanted IsGamma0Newform.heckeULin_eq_and_isNormalizedEigenform
    {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f) :
    (∀ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N), heckeULin 2 hpN f = qCoeff f p • f) ∧
      f.IsNormalizedEigenform

end CuspForm
