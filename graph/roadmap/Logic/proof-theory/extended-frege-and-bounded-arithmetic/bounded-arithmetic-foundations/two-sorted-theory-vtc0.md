# Cook–Nguyen two-sorted theory VTC^0

$VTC^0$ is the two-sorted bounded arithmetic theory extending $V^0$ by the counting axiom $\mathrm{NUMONES}$, asserting that every finite binary string $X$ admits a number-array encoding $Y$ recording the prefix sums of the number of ones in $X$.

Work in the two-sorted language $\mathcal{L}^2_A = \{0, 1, +, \cdot, \le, |\cdot|, =_1, =_2, \in\}$ of Cook and Nguyen with number variables $x, y, z, \dots$ and finite-set (string) variables $X, Y, Z, \dots$, over the base theory $V^0$ (axiomatized by the basic arithmetic and string-length axioms together with $\Sigma^B_0\text{-}\mathrm{COMP}$).

Using Cook and Nguyen's standard two-sorted pairing function $\langle z, u \rangle = (z+u)(z+u+1)/2 + u$ to code a finite sequence of numbers by a string $Y$ (where the $z$-th number entry $(Y)^z$ is defined as the least $u < |Y|$ such that $\langle z, u \rangle \in Y$, so $(Y)^z$ is a number-sort value), let $\delta_{\mathrm{NUM}}(n, X, Y)$ be the $\Sigma^B_0$-formula expressing that $(Y)^0 = 0$ and for every $z < n$:

$$
\bigl(X(z) \to (Y)^{z+1} = (Y)^z + 1\bigr) \;\wedge\; \bigl(\neg X(z) \to (Y)^{z+1} = (Y)^z\bigr).
$$

The counting axiom $\mathrm{NUMONES}$ is the $\Sigma^B_1$-sentence

$$
\mathrm{NUMONES}:\quad \forall n\, \forall X\, \exists Y \le 1 + \langle n, n \rangle\, \delta_{\mathrm{NUM}}(n, X, Y).
$$

**Definition (Nguyen–Cook).** The two-sorted bounded arithmetic theory $VTC^0$ is defined as

$$
VTC^0 := V^0 + \mathrm{NUMONES}.
$$

Over $VTC^0$, the counting function $\mathrm{numones}(n, X) = |\{u < n : u \in X\}|$ is $\Sigma^B_1$-definable and provably total, enabling formalization of iterated integer addition, binary string multiplication, and the pigeonhole principle.

## Depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)

## Proof depends on

- [The two-sorted theories V^0 and VNC^1](../bounded-arithmetic-correspondences/two-sorted-theories-v0-and-vnc1.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Perspectives in Logic, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter IX, Section IX.3.2, pp. 283–286: definition of $\mathrm{NUMONES}$ using $(Y)^z$ and $VTC^0$).
- P. Nguyen and S. Cook, "Theories for $TC^0$ and other small complexity classes", *Logical Methods in Computer Science* 2(1:3):1–39, 2006, [doi:10.2168/LMCS-2(1:3)2006](https://doi.org/10.2168/LMCS-2(1:3)2006) (Section 3: definition of $VTC^0$).
