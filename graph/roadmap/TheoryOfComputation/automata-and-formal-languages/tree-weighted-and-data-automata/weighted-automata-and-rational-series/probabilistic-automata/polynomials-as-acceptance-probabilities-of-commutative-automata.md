# Polynomials as acceptance probabilities of commutative probabilistic automata

Let $Q \in \mathbb Z[n_1, \dots, n_k]$, let $\Sigma = \{a_1, \dots, a_k\}$, and for a word $w$ over $\Sigma$ let $|w|$ be its length and $|w|_i$ the number of its letters $a_i$. There are an integer $T \ge 1$ and a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) over $\Sigma$ with rational transition probabilities, with an initial distribution that is uniform on a set of states, and with the acceptance probabilities

$$
f(w) = \frac12 + \frac{2^{-|w|}}T\, Q\bigl(|w|_1, \dots, |w|_k\bigr)
$$

for all words $w$. It can be chosen such that its transition matrices commute with each other and that the number of its accepting paths on words of length $m$ is bounded by a polynomial in $m$. Both $T$ and the automaton can be computed from the coefficients of $Q$.

So $f(w) \ge \frac12$ if and only if $Q(|w|_1, \dots, |w|_k) \ge 0$, and the same holds for $>$ in place of $\ge$.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Expansion

First compare the construction with Lemma 6 of the paper of P. C. Bell on polynomially ambiguous probabilistic automata (*Journal of Computer and System Sciences* 127, 2022). A good expansion begins with one automaton that counts the letters $a_i$ up to $d$ in the $i$th coordinate of its state. The probability that it is in the state $(j_1, \dots, j_k)$ after a word $w$ is $2^{-|w|}\prod_i \binom{|w|_i}{j_i}$, and the remaining probability is divided equally between an accepting and a rejecting state.

## Related topics

- [Emptiness of polynomially ambiguous commutative probabilistic automata is undecidable](emptiness-of-polynomially-ambiguous-commutative.md)

## Sources

- The statement is derived here.
