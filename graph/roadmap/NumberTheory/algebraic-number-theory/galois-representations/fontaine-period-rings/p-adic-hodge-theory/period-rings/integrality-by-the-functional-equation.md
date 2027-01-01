# Integrality from a Frobenius functional equation

Let $p$ be prime, $q=p^h$ with $h\ge 1$ an integer, and let $A$ be a subring of a characteristic-zero field $L$. Suppose $I$ is an ideal of $A$, $p\in I$, $b^q-b\in I$ for every $b\in A$, and $s\in L$ satisfies $sI\subseteq A$. Let $f,u\in XL[[X]]$ with $f'(0)=1$ satisfy

$$
f(X)-s f(X^q)\in A[[X]],\qquad u(X)-s u(X^q)\in A[[X]].
$$

With $f^{-1}$ denoting the inverse for substitution, the commutative formal group law $f^{-1}(f(X)+f(Y))$ belongs to $A[[X,Y]]$ and $f^{-1}(u(X))$ belongs to $A[[X]]$. Moreover, if $\alpha\in XA[[X]]$, $\beta\in XL[[X]]$ and $r\ge1$ is an integer, then

$$
\alpha\equiv\beta\pmod{I^r}\quad\Longleftrightarrow\quad
f(\alpha)\equiv f(\beta)\pmod{I^r},
$$

where the congruences mean coefficientwise membership of the difference in $I^r$.

## Depends on

- [One-dimensional formal group laws](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md)
- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)

## Proof depends on

- [A unit derivative gives a unique implicit formal series](../../../../../../RingTheory/formal-power-series/lagrange-inversion-theorem/finite-coefficient-formulas-for-implicit-formal/a-unique-solution-with-zero-constant-term.md), for the inverse under substitution, applied to $f(Z)-X$ over $L$
- The coefficient induction for substitution modulo $I^r$, including the Frobenius congruence on coefficients and the use of $sI\subseteq A$ to control denominators.

## Expansion

- Prove the integrality of the group law and of $f^{-1}(u(X))$, and the congruence criterion, by the degree induction of the functional-equation lemma, tracking the hypothesis $b^q\equiv b\pmod I$ and the inverse for substitution of a series with linear term $X$.
- The cited paper refers its proof to Hazewinkel, *Formal Groups and Applications*, §§2 and 10 (not read; unverified).

## Sources

- M. Hazewinkel, [*On formal groups. The functional equation lemma and some of its applications*](https://www.numdam.org/article/AST_1979__63__73_0.pdf#page=3), Astérisque 63 (1979), §2, Lemma 2.3, (2.1)–(2.6), p. 74, for both integrality assertions with one variable, the identity on coefficients, $s_1=s$ and $s_i=0$ for $i>1$; (2.8), p. 75, for the congruence; §1, p. 73, for the formal group convention.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=182), book draft of 26 May 2022, Lemma 7.34, pp. 172–173, for the motivation. The residue congruence here is from Hazewinkel's (2.2).
