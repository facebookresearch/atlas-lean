# Mod-2 Steenrod detection of the Hopf invariant

For $n \ge 2$ and $f \colon S^{2n-1} \to S^n$, the Hopf invariant $H(f)$ is odd if and only if $\operatorname{Sq}^n \colon H^n(C_f; \mathbb{F}_2) \to H^{2n}(C_f; \mathbb{F}_2)$ is nonzero. Consequently, by the mod-$2$ Adem relations, a map $S^{2n-1} \to S^n$ of odd Hopf invariant can exist only when $n = 2^j$ is a power of two.

Let $n \ge 2$ and let $f \colon S^{2n-1} \to S^n$ have mapping cone $C_f = S^n \cup_f e^{2n}$. Reducing the integral cup-square relation $x \smile x = H(f)\, y$ modulo $2$ gives $\bar{x} \smile \bar{x} = (H(f) \bmod 2)\, \bar{y}$ for the mod-$2$ generators $\bar{x} \in H^n(C_f; \mathbb{F}_2)$ and $\bar{y} \in H^{2n}(C_f; \mathbb{F}_2)$. By the top-square axiom of the Steenrod squares,

$$
\operatorname{Sq}^n(\bar{x}) = \bar{x} \smile \bar{x} = (H(f) \bmod 2)\, \bar{y}.
$$

Thus $H(f) \equiv 1 \pmod 2$ if and only if $\operatorname{Sq}^n$ acts nontrivially on $H^*(C_f; \mathbb{F}_2)$. If $n$ is not a power of $2$, write $n = 2^k + m$ with $0 < m < 2^k$; the mod-$2$ Adem relation expresses $\operatorname{Sq}^n$ as a sum of composites $\operatorname{Sq}^a \operatorname{Sq}^b$ with $0 < a, b < n$. Since $\widetilde{H}^q(C_f; \mathbb{F}_2) = 0$ for all $n < q < 2n$, every such composite vanishes on $\bar{x}$, forcing $\operatorname{Sq}^n(\bar{x}) = 0$ and therefore $H(f) \equiv 0 \pmod 2$.

## Depends on

- [Integral Hopf invariant](hopf-invariant.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)

## Proof depends on

- [Integral Hopf invariant](hopf-invariant.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)
- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)

## Sources

- J. Adem, [“The iteration of the Steenrod squares in algebraic topology”](https://doi.org/10.1073/pnas.38.8.720), *Proceedings of the National Academy of Sciences* **38** (1952), 720–726, Theorem 3.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.L, Corollary 4L.6, p. 499.
