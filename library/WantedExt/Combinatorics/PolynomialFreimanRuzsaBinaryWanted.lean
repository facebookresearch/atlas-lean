/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polynomial Freiman–Ruzsa conjecture over binary vector spaces

`OWR-12177-008`: a doubling set in `𝔽₂ⁿ` contains a large subset with
polynomially bounded span.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinary

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

open scoped Pointwise

/-! ## Optimization Problems constant 18a -/



/-- **Statement of Liao's simplified exponent-11 coset-cover bound.** The proposition that $11$
is an admissible asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$
such that for every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{11 + \varepsilon}$ translates of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.2 and the implication `C ≤ C' + 1`. -/
def liao2024SimplifiedUpperBound11 : Prop :=
  IsAsymptoticCosetCoverExponent 11



/-- **Liao's simplified coset-cover bound with exponent 11.** The number $11$ is an admissible
asymptotic coset-cover exponent: for every $\varepsilon > 0$ there is $K_0 \ge 1$ such that for
every real $K \ge K_0$, every $n \in \mathbb{N}$ and every nonempty finite set
$A \subseteq \mathbb{F}_2^n$ with $|A + A| \le K|A|$, there is a subspace $H$ of $\mathbb{F}_2^n$
with $|H| \le |A|$ such that $A$ is covered by at most $K^{11 + \varepsilon}$ translates
of $H$.

Source: J.-J. Liao, arXiv:2404.09639, Theorem 1.2 and the implication `C ≤ C' + 1`. -/
public theorem_wanted liao2024SimplifiedUpperBound11_holds :
  liao2024SimplifiedUpperBound11

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
