# Hilbert's tenth problem is undecidable for rings of lacunary entire functions of finite order

Let $\mathcal{A}$ be a ring of complex entire functions of finite order that contains $\mathbb{C}[z]$ and consists of lacunary functions. Then the integers are positive existentially definable in $\mathcal{A}$ over the language of rings with a constant for $z$, so the analogue of Hilbert's tenth problem for $\mathcal{A}$ is undecidable.

An entire function $f$ of one complex variable has [finite order](../../../Analysis/complex-analysis/entire-functions/asymptotic-paths-of-entire-functions/has-finite-order.md) when there is $A > 0$ with $\log \max(1, \max\{|f(z)| : |z| \le r\}) = O_f(r^A)$ as $r \to \infty$, that is, when there are real constants $A \ge 0$ and $C > 0$ with $|f(z)| \le \exp(C r^A)$ for every real $r > 1$ and every $z$ with $|z| \le r$; these functions form a ring $\mathcal{H}_{\mathrm{fin}}$. A power series $\sum_{n \ge 0} a_n z^n$ is *lacunary* when for every $M \ge 1$ there is $N$ with $a_{N+1} = \cdots = a_{N+M} = 0$, and *holonomic* when it satisfies a linear differential equation $P_k F^{(k)} + \cdots + P_1 F' + P_0 F = 0$ with polynomial coefficients, $P_k \ne 0$; an entire function is lacunary or holonomic when its Taylor series at $0$ is. Polynomials are lacunary, holonomic and of finite order. A ring of entire functions containing $\mathbb{C}[z]$ is a structure for the language $\mathcal{L}_z = \{0, 1, z, +, \times, =\}$.

**Theorem (Garcia-Fritz–Pasten).**

1. Let $\mathcal{A} \subseteq \mathcal{H}_{\mathrm{fin}}$ be a ring containing $\mathbb{C}[z]$ whose holonomic elements are exactly the polynomials. Then $\mathbb{Z}$ is positive existentially definable in $\mathcal{A}$ over $\mathcal{L}_z$, and the positive existential theory of $\mathcal{A}$ over $\mathcal{L}_z$ is undecidable.
2. The same conclusion holds for every ring $\mathcal{A} \subseteq \mathcal{H}_{\mathrm{fin}}$ containing $\mathbb{C}[z]$ such that every element of $\mathcal{A}$ is lacunary: the analogue of Hilbert's tenth problem for $\mathcal{A}$, with coefficients in $\mathbb{Z}[z]$, is unsolvable.

Conventions: clause 1 with $\mathcal{A} = \mathbb{C}[z]$ is Denef's theorem; an example for clause 2 is the ring of $f \in \mathcal{H}_{\mathrm{fin}}$ whose number of nonzero Taylor coefficients of index at most $x$ is $O_{f,\varepsilon}(x^{\varepsilon})$ for every $\varepsilon > 0$, which contains transcendental functions such as $\sum_{n \ge 1} z^{n^n} / (n^n)!$. The source records that the case of the full ring of complex entire functions of one variable over $\mathcal{L}_z$ remains open.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Entire functions](../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Entire functions of finite order](../../../Analysis/complex-analysis/entire-functions/asymptotic-paths-of-entire-functions/has-finite-order.md)
- [Holonomic formal power series](holonomic-power-series.md)
- [Lacunary formal power series](lacunary-power-series.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Lacunary holonomic entire functions are polynomials](lacunary-holonomic-entire-polynomial.md)

## Expansion

The lacunary case uses Corollary 2.2 to show that the holonomic elements are exactly the polynomials. The corollary uses the equivalence between holonomicity of a series and a polynomial-coefficient recurrence for its coefficients (Lemma 2.1).

The Pell holonomicity step is Theorem 1.3: for finite-order entire $f$ and $g$ satisfying $f^2-(z^2-1)g^2=1$, it uses the parametrization of entire Pell solutions in Lemma 3.2 and the holonomic closure properties in Lemma 2.3. Once holonomicity confines solutions in $\mathcal A$ to $\mathbb C[z]$, Lemma 3.1 supplies both the classification of polynomial Pell solutions and the identity $y_n(1)=n$ for their second coordinates, indexed by $n\in\mathbb Z$.

Denef’s polynomial-ring theorem is the case $\mathcal A=\mathbb C[z]$. For the transfer to $\mathcal A$, the positive existential definition in §4 uses the constant test $\exists u\,(u^2=t^5-1)$, justified by Picard’s theorem, and the equality test $\exists q\,((z-1)q=y-t)$ for $y(1)=t$ when $y$ is a polynomial and $t$ is constant. Together with the Pell classification these tests define exactly the integer values of the second coordinates at $1$. Restricting quantified variables to that definable copy of $\mathbb Z$ reduces its positive existential theory to that of $\mathcal A$; the linked Davis–Putnam–Robinson–Matiyasevich theorem supplies undecidability.

## Sources

- Natalia Garcia-Fritz and Hector Pasten, *Hilbert's tenth problem for lacunary entire functions of finite order*, Math. Log. Q. 70 (2024), no. 2, 205–209, https://doi.org/10.1002/malq.202300046, read in the copy arXiv:2308.05714v1: clause 1 is Theorem 1.1 and clause 2 Theorem 1.2 there, and the statement about Pell solutions is Theorem 1.3; finite order is defined in §1.2, pp. 1–2.
