# A Diophantine zero as a non-strict cut-point

Let $H(x_0,x_1,\ldots,x_t)$ be a nonzero homogeneous integer polynomial of degree $d$ taking nonnegative values on natural-number tuples. Write $g$ for the sum of the absolute values of its coefficients and $g'$ for the sum of the absolute values of its negative coefficients. In Bell’s reduction, $H$ is obtained by homogenizing the input polynomial and squaring; the homogenizing variable is set to $x_0=1$.

Bell constructs a rational probabilistic finite automaton $\mathcal P$ over the letters $0,1,\ldots,t$ with commuting upper-triangular transition matrices. For all $x_1,\ldots,x_t\in\{0,1,2,\ldots\}$ its acceptance probability satisfies

$$
f_{\mathcal P}(0\,1^{x_1}\cdots t^{x_t})
=\frac{g'}{g}+\frac{H(1,x_1,\ldots,x_t)}{g\,2^{d(1+x_1+\cdots+x_t)}}.
$$

Thus the probability is at most $g'/g$ exactly when $H(1,x_1,\ldots,x_t)=0$. The initial letter $0$ occurs **once**. The automaton is polynomially ambiguous.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)

## Proof depends on

- [Constructing the matrices for a Diophantine cut-point](diophantine-matrix-construction.md)
- [Upper-triangular probabilistic automata are polynomially ambiguous](upper-triangular-polynomial-ambiguity.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §3.1, proof of Theorem 1, equation (12) and the paragraph following it in the [author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf); §2.3, Lemma 6.
