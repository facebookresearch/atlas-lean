# The bilateral Lubin–Tate period series

Let $p$ be prime, $h\ge 1$ an integer, $q=p^h$, $A=W(\mathbb F_q)$ and $E=A[1/p]$. Let $F$ be an algebraically closed complete nonarchimedean field of characteristic $p$ with nontrivial absolute value and a fixed inclusion $\mathbb F_q\subset F$. Write $B$ and $B^+$ for its analytic period rings and $\varphi$ for the $p$-power Witt Frobenius. Use $\Gamma(\mathcal O_F)$ for the maximal ideal $\mathfrak m_F$ of $\mathcal O_F$ with the addition and scalar action of the reduction of the Lubin–Tate law $\Gamma$ for $\ell(X)=\sum_{n\ge0}p^{-n}X^{q^n}$. Multiplication by $p$ for this action is bijective, so the action extends to $E$.

For $x\in\mathfrak m_F$, the following series converges in $B$ and defines an isomorphism of $E$-vector spaces:

$$
L:\Gamma(\mathcal O_F)\longrightarrow B^{\varphi^h=p},\qquad
L(x)=\sum_{n\in\mathbb Z}p^{-n}[x^{q^n}].
$$

Here $[\cdot]$ is the Teichmüller lift, a negative exponent index $n$ specifies the unique $q^{-n}$-th root, and the target is the set of $b$ with $\varphi^h(b)=pb$. This eigenspace equals $(B^+)^{\varphi^h=p}$.

## Depends on

- [The Lubin–Tate law for the unramified logarithm](lubin-tate-law-for-the-unramified-logarithm.md)
- [Analytic period rings in Witt coordinates](analytic-period-rings-in-witt-coordinates.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)

## Proof depends on

- [The Frobenius of a Teichmüller representative](../../../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/frobenius-and-verschiebung-on-witt-vectors/frobenius-teichmuller-eq.md), for reindexing the terms after applying $\varphi^h$
- Convergence of both tails for each radius and comparison of the sum with the logarithm of the Lubin–Tate lift, including linearity and bijectivity (Fargues and Fontaine, Theorem 4.6 and the formulas after Remark 4.7).
- The Newton polygon criterion for membership in $B^+$ and its application to the positive eigenvalue slope (Fargues and Fontaine, Corollary 1.15(2)).

## Expansion

- Treat the two tails separately in each radius norm. Identify the resulting map with the logarithm of the Lubin–Tate lift of a point of the special fiber.
- Establish compatibility with addition and scalar multiplication and recover a unique point of the maximal ideal from each eigenvector.
- Use the Newton polygon description of $B^+$ to compare the two analytic eigenspaces.

## Sources

- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=14), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §4.2, pp. 14–15, including Proposition 4.2.1, for division by $p$, convergence, the formula and the isomorphism.
- L. Fargues and J.-M. Fontaine, [*Vector bundles on curves and p-adic Hodge theory*](https://webusers.imj-prg.fr/~laurent.fargues/Durham.pdf#page=25), London Mathematical Society Lecture Note Series 415 (2014), author PDF, §4.3, Theorem 4.6 and the formulas following Remark 4.7, p. 25, for the isomorphism and series with the index reversed; §5.4, p. 31, for the Frobenius iterate; Corollary 1.15(2), p. 10, for the equality of eigenspaces.
