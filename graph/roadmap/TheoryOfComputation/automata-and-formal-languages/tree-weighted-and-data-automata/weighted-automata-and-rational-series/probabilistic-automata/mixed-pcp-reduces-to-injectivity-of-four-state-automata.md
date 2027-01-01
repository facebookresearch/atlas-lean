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

## Proof sketch

The alphabet of $\mathcal{A}$ has one symbol for each pair of a letter $x \in \Sigma$ and a morphism $f \in \{h, g\}$, so a
word over it is an input word $x_1 \cdots x_k$ together with a choice of morphisms $f_1, \dots, f_k$. The automaton starts in
one of two states, each with probability $1/2$. From the first it accepts with probability equal to the value of
$x_1 \cdots x_k$ as a [radix expansion](radix-encoding-of-pairs-of-words.md) with the letters as digits, from the second with
probability equal to the value of the image $f_1(x_1) \cdots f_k(x_k)$ as a radix expansion in another base, coprime to the first.
The sum of the two values determines the input word and its image separately. So two different words over the alphabet of
$\mathcal{A}$ have the same acceptance probability exactly when they choose the morphisms differently on the same input word and
get the same image, that is, when they give a solution of the mixed modification.

An accepting path loops in its initial state until it enters the accepting state, and then stays there. Its initial state and
the position at which it enters the accepting state determine it, so a word of length $m$ has at most $2m$ accepting paths.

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

- The result is derived here from the definitions on the linked pages. The reduction goes back to P. C. Bell, "Polynomially ambiguous probabilistic automata on restricted languages", *Journal of Computer and System Sciences* 127 (2022), 53–65, doi:[10.1016/j.jcss.2022.02.002](https://doi.org/10.1016/j.jcss.2022.02.002), proof of Theorem 2 in Section 4.1 of arXiv:1902.09407v3, where one base with separate digits for the two words takes the place of two coprime bases.
