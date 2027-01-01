# The isolation problem is undecidable for linearly ambiguous probabilistic automata

No algorithm decides, given a probabilistic automaton whose number of accepting runs grows at most linearly with the word length and a threshold $c$, whether the acceptance probabilities of all words stay a fixed positive distance away from $c$.

**Definitions.** Let $\mathcal{P}$ be a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) with transition probabilities $\Delta(q, a)(q')$. A *run* of $\mathcal{P}$ on $w = a_1 \cdots a_n$ is a sequence of states $q_0, q_1, \dots, q_n$, with probability $\prod_{\ell=1}^n \Delta(q_{\ell-1}, a_\ell)(q_\ell)$; it is *accepting* if its probability is positive, it starts in the initial state and it ends in an accepting state, and $\mathcal{P}(w)$ is the sum of the probabilities of the accepting runs on $w$. Write $\mathrm{Run}_{\mathcal{P}}(w)$ for the set of accepting runs on $w$. Then $\mathcal{P}$ is [*linearly ambiguous*](linear-ambiguity.md) if there is a polynomial $p$ of degree at most one with $|\mathrm{Run}_{\mathcal{P}}(w)| \le p(|w|)$ for every word $w$. A threshold $c$ is *isolated* for $\mathcal{P}$ if there is $\varepsilon > 0$ such that $|\mathcal{P}(w) - c| > \varepsilon$ for all words $w$; the *isolation problem* asks, given $\mathcal{P}$ and $c$, whether $c$ is isolated.

**Theorem.** The isolation problem is undecidable for linearly ambiguous probabilistic automata with rational transition probabilities and a rational threshold, already for the threshold $c = \tfrac12$: the proof reduces the infinite Post correspondence problem to whether $\tfrac12$ is not isolated.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Linear ambiguity of a probabilistic automaton](linear-ambiguity.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The infinite Post correspondence problem is Π⁰₁-complete](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-is-pi01-complete.md), for the
  undecidability of the infinite Post correspondence problem for morphisms without erased letters
- [Infinite solutions of the Post correspondence problem and distances of radix values](../../../../undecidable-problems/post-correspondence-problem/infinite-solutions-and-radix-values.md)
- [A linearly ambiguous probabilistic automaton for a difference of radix values](linearly-ambiguous-automaton-for-a-difference-of-radix-values.md)

## Remarks

The source's claims beyond the statement above.

- Whether an automaton is unambiguous, finitely ambiguous or polynomially ambiguous can be decided in polynomial time (Weber and Seidl), so the restriction is effective. The isolation problem for general probabilistic automata was shown undecidable by Bertoni with automata of exponential ambiguity; the emptiness problem is also undecidable for linearly ambiguous probabilistic automata, by two independent results of 2018 quoted in the source, while for finitely ambiguous automata emptiness is decidable. Isolation matters because an isolated cut-point defines a regular language, by [Rabin's reduction theorem](../part-01/rabin-s-reduction-theorem-for-isolated-cut-points.md).

## Sources

- N. Fijalkow, C. Riveros and J. Worrell, "Probabilistic automata of bounded ambiguity", *Information and Computation* 282:104648, 2022, doi:[10.1016/j.ic.2020.104648](https://doi.org/10.1016/j.ic.2020.104648); numbering of arXiv:2205.08175v2: the definitions of runs and ambiguity in Section 2, and Theorem 2 (isolation for linearly ambiguous automata) with its proof in Section 3, after Theorem 1 (emptiness, quoted from earlier work).
