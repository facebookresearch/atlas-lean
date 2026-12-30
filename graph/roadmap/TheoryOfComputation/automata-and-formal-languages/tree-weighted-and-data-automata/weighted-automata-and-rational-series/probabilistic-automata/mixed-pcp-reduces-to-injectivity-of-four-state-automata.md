# Mixed Post correspondence reduces to injectivity of four-state probabilistic automata

There is an algorithm that, given a finite alphabet $\Sigma$ and two morphisms $h, g \colon \Sigma^* \to \{a, b\}^*$,
computes a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md)
$\mathcal{A}$ with four states, an initial probability distribution on the states and rational entries, such that:

1. on every word of length $m$, the underlying nondeterministic automaton of $\mathcal{A}$, whose transitions are those of
   positive probability, has at most $2m$ accepting paths; so $\mathcal{A}$ is linearly ambiguous;
2. the acceptance probability of $\mathcal{A}$ is injective on words if and only if the mixed modification of the Post
   correspondence problem has no solution for $h$ and $g$: there are no $k \ge 1$, letters $x_1, \dots, x_k$ and
   choices $h_i, g_i \in \{h, g\}$, with $h_j \ne g_j$ for at least one $j$, such that
   $h_1(x_1) \cdots h_k(x_k) = g_1(x_1) \cdots g_k(x_k)$.

The automaton has one accepting and one rejecting absorbing state, and its matrices are upper triangular in a suitable
order of the states.

## Expansion

A good expansion adds a page for the probabilistic automaton with an absorbing accepting state that computes a radix
expansion.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [The mixed modification of the Post correspondence problem is undecidable](../../../regular-languages-and-finite-automata/quantum-finite-automata/mixed-pcp-undecidability.md),
  for the mixed modification of the Post correspondence problem

## Proof depends on

- [Encoding pairs of words by radix expansions in coprime bases](radix-encoding-of-pairs-of-words.md)

## Sources

- The result is derived here from the definitions on the linked pages.
