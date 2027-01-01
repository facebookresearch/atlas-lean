# Finite-dimensional laws after stopping a compact Feller process

Let $X$ be the coordinate process under the càdlàg law $Q_\nu$ of a Feller semigroup on a compact
metric space $E$, with Borel probability initial law $\nu$. Its transition kernels $K_t$ act by
$K_t f(x)=\int_E f(y)\,K_t(x,dy)$ on bounded Borel functions. On $C(E,\mathbb R)$ these operators
form a strongly continuous semigroup of positive unital contractions with $K_0=I$.

Let $\tau$ be an almost surely finite stopping time for
$\mathcal F_s^+=\bigcap_{v>s}\sigma(X_u:0\le u\le v)$, with stopping-time σ-field $\mathcal F_\tau^+$.
Use any fixed state for evaluations on $\{\tau=\infty\}$. Fix an integer $k\ge 1$, times
$0\le t_1\le\cdots\le t_k$ and bounded Borel functions $f_i:E\to\mathbb R$ for $1\le i\le k$.
Set $g_k=f_k$ and, working backwards, put

$$
g_i(x)=f_i(x)\,(K_{t_{i+1}-t_i}g_{i+1})(x)\qquad (1\le i<k).
$$

Then

$$
\mathbb E_{Q_\nu}\left[\prod_{i=1}^k f_i(X_{\tau+t_i})\,\middle|\,\mathcal F_\tau^+\right]
=(K_{t_1}g_1)(X_\tau)\qquad Q_\nu\text{-almost surely}.
$$

With indicators this gives the conditional probabilities of rectangles for the vector of
observations: the finite-dimensional law starts at $X_\tau$ and uses the successive time gaps,
with a zero gap retaining the same state.

## Depends on

- [Markov kernel of a positive unital operator](markov-kernel-of-positive-operator.md)
- [Càdlàg path law of a compact Feller semigroup](cadlag-path-law-of-a-compact-feller-semigroup.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Finite-dimensional law of a Markov semigroup from a starting point](finite-chain-law.md)

## Proof depends on

- [Strong Markov identity for a compact Feller process](compact-feller-strong-markov-identity.md)
- [A stopping time shifted by a constant is a stopping time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/is-stopping-time-add-const.md)
- [Filtration after a stopping time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/post-filtration.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Identity operator kernel is pointwise Dirac](markov-kernel-of-positive-operator-id-ap.md)

## Proof

Condition successively at $\tau+t_{k-1},\ldots,\tau+t_1$. At $\tau+t_i$ the first $i$ factors
are measurable for the conditioning σ-field. The one-time identity replaces
$g_{i+1}(X_{\tau+t_{i+1}})$ by $(K_{t_{i+1}-t_i}g_{i+1})(X_{\tau+t_i})$. Multiplication by the
$i$th factor gives $g_i(X_{\tau+t_i})$. The tower property and one last application of the
identity at $\tau$ give the formula, with only this last step needed for $k=1$.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), pp. 1, 3 and 6–7, Definitions 27.3 and 27.12 and Theorem 27.13 applied to a bounded product of coordinate functions. The proof displays the iterated operators for continuous tests at strictly increasing times.
- Andreas Eberle, [*Introduction to Stochastic Analysis*](https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay/download?path=%2F&files=IntroStochAnalysis2025.pdf), University of Bonn, July 14, 2025, §A.2, Theorem A.6(v)–(vi), p. 147, for the two rules of conditional expectation.
