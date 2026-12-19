# Superlogarithmic Circuit Depth Lower Bounds for Explicit Functions in NP

It is open whether some language in $\mathsf{NP}$ requires fan-in-two Boolean circuits of depth growing faster than every constant multiple of $\log n$, equivalently De Morgan formulas of superpolynomial size; the best explicit formula lower bounds are $n^{3-o(1)}$, which give depth $(3-o(1))\log_2 n$.

A De Morgan circuit on $x_1, \dots, x_n$ has gates $\wedge$ and $\vee$ of fan-in two and $\neg$ of fan-in one; its depth is the largest number of $\wedge$ and $\vee$ gates on an input-output path. A De Morgan formula is such a circuit whose underlying graph is a tree, and its size is its number of leaves. For $L \subseteq \{0, 1\}^*$ let $L_n$ be the indicator of $L \cap \{0, 1\}^n$, $D(L_n)$ its least circuit depth and $\mathrm{Lf}(L_n)$ its least formula size.

**Question.** Is there a language $L \in \mathsf{NP}$ with

$$\limsup_{n \to \infty} \frac{D(L_n)}{\log_2 n} = \infty\,?$$

By Spira's theorem $D(f) = \Theta(\log \mathrm{Lf}(f))$ for every non-constant $f$, so the question is equivalent to asking for $L \in \mathsf{NP}$ such that for every constant $c$ there are infinitely many $n$ with $\mathrm{Lf}(L_n) > n^{c}$. The condition says exactly that $L$ has no fan-in-two circuit family of depth $O(\log n)$, so the question is whether $\mathsf{NP} \not\subseteq \mathsf{NC}^1$ for nonuniform $\mathsf{NC}^1$, the class of languages with polynomial-size, $O(\log n)$-depth fan-in-two circuit families; the [uniform classes $\mathsf{NC}^k$](../../../complexity-classes/time-and-space-complexity-classes/nck.md) add log-space uniformity. The stronger almost-everywhere version, with $\lim$ in place of $\limsup$, is also open, and so is the question for $\mathsf{P}$ in place of $\mathsf{NP}$.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

A positive answer is an explicit $L \in \mathsf{NP}$ with a proof that $D(L_n)/\log n$ is unbounded, for example by a formula lower bound $n^{\omega(1)}$. The Karchmer-Raz-Wigderson conjecture on depth of block composition is a proposed route: it would give $\mathsf{P} \not\subseteq \mathsf{NC}^1$, and by Cook and Mertz even $\mathsf{L} \not\subseteq \mathsf{NC}^1$ ([page](../../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/cook-mertz-krw-implies-l-not-in-nc1.md)). A negative answer is a proof that $\mathsf{NP} \subseteq \mathsf{NC}^1$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Håstad proved that the shrinkage exponent of De Morgan formulas under random restrictions is $2$, which gives Andreev's function formula size $n^{3-o(1)}$, and Tal sharpened the lower-order terms; these are the strongest bounds for an explicit function. Karchmer and Wigderson characterize depth by the communication complexity of a search problem and prove superlogarithmic depth for monotone circuits computing connectivity, which does not extend to general circuits. For MCSP the cited graph pages record nearly quadratic formula bounds ([page](../../meta-complexity-and-circuit-minimization/unconditional-lower-bounds-for-mcsp/mcsp-requires-nearly-quadratic-formulas.md)).

## Sources

- M. Karchmer, A. Wigderson, "Monotone circuits for connectivity require super-logarithmic depth", *SIAM Journal on Discrete Mathematics* 3(2) (1990) 255-265, [doi:10.1137/0403021](https://doi.org/10.1137/0403021).
- M. Karchmer, R. Raz, A. Wigderson, "Super-logarithmic depth lower bounds via the direct sum in communication complexity", *Computational Complexity* 5 (1995) 191-204, [doi:10.1007/BF01206317](https://doi.org/10.1007/BF01206317).
- J. Håstad, "The shrinkage exponent of de Morgan formulas is 2", *SIAM Journal on Computing* 27(1) (1998) 48-64, [doi:10.1137/S0097539794261556](https://doi.org/10.1137/S0097539794261556).
- A. Tal, "Shrinkage of De Morgan formulae by spectral techniques", *FOCS 2014*, 551-560, [doi:10.1109/FOCS.2014.65](https://doi.org/10.1109/FOCS.2014.65).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer (2012), [doi:10.1007/978-3-642-24508-4](https://doi.org/10.1007/978-3-642-24508-4). Spira's depth-size relation and the open problem.
