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

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-12177-008`, dataset id 30002239), CC BY 4.0. Source: Complexity Theory (2013), Oberwolfach
Reports, DOI 10.4171/owr/2012/54, pp. 3267--3304. -/

/-- **Polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2$.** There are real polynomials $P$
and $Q$, with $P(K) > 0$ and $Q(K) > 0$ for every real $K \ge 1$, such that for every
$n \in \mathbb{N}$, every nonempty finite set $A \subseteq \mathbb{F}_2^n$ and every real $K \ge 1$
with $|A + A| \le K|A|$, there is a subset $A' \subseteq A$ with $|A| / P(K) \le |A'|$ and
$|\operatorname{span}(A')| \le Q(K)\,|A'|$, where $\operatorname{span}(A')$ is the
$\mathbb{F}_2$-linear span of $A'$.

The problem is recorded as OWR-12177-008. It was proved by Gowers, Green, Manners and Tao
(arXiv:2311.05762). -/
def conjecture : Prop :=
  ∃ P Q : Polynomial ℝ,
    (∀ K : ℝ, 1 ≤ K → 0 < P.eval K ∧ 0 < Q.eval K) ∧
    ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)) (K : ℝ),
      1 ≤ K →
      A.Nonempty →
      ((((A.product A).image (fun p => p.1 + p.2)).card : ℝ)) ≤ K * (A.card : ℝ) →
      ∃ A' : Finset (Fin n → ZMod 2), A' ⊆ A ∧
        (A.card : ℝ) / P.eval K ≤ (A'.card : ℝ) ∧
        (Nat.card ↥(Submodule.span (ZMod 2) (↑A' : Set (Fin n → ZMod 2))) : ℝ) ≤
          Q.eval K * (A'.card : ℝ)

/--
**Gowers–Green–Manners–Tao theorem (polynomial Freiman–Ruzsa over $\mathbb{F}_2$).** The
polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2$ holds: there are real polynomials $P$ and
$Q$, with $P(K) > 0$ and $Q(K) > 0$ for every real $K \ge 1$, such that for every
$n \in \mathbb{N}$, every nonempty finite set $A \subseteq \mathbb{F}_2^n$ and every real $K \ge 1$
with $|A + A| \le K|A|$, there is a subset $A' \subseteq A$ with $|A| / P(K) \le |A'|$ and
$|\operatorname{span}(A')| \le Q(K)\,|A'|$, where $\operatorname{span}(A')$ is the
$\mathbb{F}_2$-linear span of $A'$.

Gowers, Green, Manners and Tao prove that such a set $A$ is covered by polynomially many (in $K$)
cosets of a subspace of size at most $|A|$; the densest of these cosets gives the subset $A'$.

Source: W. T. Gowers, B. Green, F. Manners, T. Tao, On a conjecture of
Marton, arXiv:2311.05762 (November 2023), https://arxiv.org/abs/2311.05762. Moved from
`OpenConjectures/Combinatorics/PolynomialFreimanRuzsaBinary`.
-/
public theorem_wanted conjecture_holds : conjecture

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
