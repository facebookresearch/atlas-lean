# The Lubin–Tate law for the unramified logarithm

Let $p$ be prime, $h\ge 1$ an integer, $q=p^h$, $A=W(\mathbb F_q)$ and $E=A[1/p]$. Use the power series

$$
\ell(X)=\sum_{n\ge 0}\frac{X^{q^n}}{p^n},\qquad
\Gamma(X,Y)=\ell^{-1}(\ell(X)+\ell(Y)),\qquad
[a]_\Gamma(X)=\ell^{-1}(a\ell(X))\quad(a\in A),
$$

where the inverses are for substitution over $E$. Then $\Gamma$ is a one-dimensional commutative formal group law over $A$. The series $[a]_\Gamma$ belong to $A[[X]]$ and give it a formal $A$-module structure: the action is a ring homomorphism into its endomorphisms and $[a]_\Gamma$ has linear term $aX$. This is a Lubin–Tate law for the uniformizer $p$: $[p]_\Gamma(X)\equiv X^q\pmod{pA[[X]]}$.

## Depends on

- [One-dimensional formal group laws](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md)
- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [Integrality from a Frobenius functional equation](integrality-by-the-functional-equation.md), with $s=1/p$, $I=pA$ and $u=a\ell$

## Sources

- M. Hazewinkel, [*On formal groups. The functional equation lemma and some of its applications*](https://www.numdam.org/article/AST_1979__63__73_0.pdf#page=6), Astérisque 63 (1979), §5, (5.1)–(5.4) and the conclusion below (5.4), p. 77, with $g(X)=X$ and $\pi=p$, for the action, linear terms and reduction of $[p]_\Gamma$.
- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=14), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §4.2, p. 14, for this logarithm, its law and the scalar series.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=183), book draft of 26 May 2022, (7.31)–(7.32), p. 173, for the notation.
