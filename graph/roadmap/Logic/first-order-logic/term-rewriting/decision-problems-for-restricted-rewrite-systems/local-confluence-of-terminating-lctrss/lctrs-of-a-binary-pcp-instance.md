# The LCTRS of a binary Post correspondence instance

Let $N \ge 1$ and let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of $N$ [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over the alphabet $\{0, 1\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), $\alpha_i, \beta_i \in \{0, 1\}^+$, such that $\alpha_i \neq \beta_i$ for at least one $i \in \{1, \ldots, N\}$. The [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) $\mathcal R_P$ is defined over the following many-sorted signature.

- The theory part has the sorts $\mathsf{Int}$ and $\mathsf{Bool}$ and the theory symbols $\mathcal F_{th} = \{>, +, \cdot, =, \wedge\} \cup \mathcal{V}\!al$, where the values $\mathcal{V}\!al = \mathbb B \cup \mathbb Z$ are the truth values $\mathsf{true}$ and $\mathsf{false}$ of sort $\mathsf{Bool}$ and one constant of sort $\mathsf{Int}$ for each integer. The symbols $> : \mathsf{Int} \times \mathsf{Int} \to \mathsf{Bool}$, $+ , \cdot : \mathsf{Int} \times \mathsf{Int} \to \mathsf{Int}$ and $\wedge : \mathsf{Bool} \times \mathsf{Bool} \to \mathsf{Bool}$, and equality $=$ at each of the two sorts, $\mathsf{Int} \times \mathsf{Int} \to \mathsf{Bool}$ and $\mathsf{Bool} \times \mathsf{Bool} \to \mathsf{Bool}$ (two symbols, both written $=$), have their usual meaning on the integers and the truth values.
- The term part adds the sorts $\mathsf{PCP}$ and $\mathsf{String}$ and the symbols $\mathsf e : \mathsf{String}$, $\mathsf 0, \mathsf 1 : \mathsf{String} \to \mathsf{String}$, $\mathsf{start}, \top, \bot : \mathsf{PCP}$, $\mathsf{test} : \mathsf{String} \times \mathsf{String} \to \mathsf{PCP}$ and $\mathsf{alpha}, \mathsf{beta} : \mathsf{Int} \to \mathsf{String}$. The unary symbols $\mathsf 0$ and $\mathsf 1$ are distinct from the integer values $0$ and $1$, and the constants $\top$ and $\bot$ of sort $\mathsf{PCP}$ are distinct from the truth values $\mathsf{true}$ and $\mathsf{false}$.

For a word $\gamma \in \{0, 1\}^*$ and a term $t$ of sort $\mathsf{String}$, the term $\gamma(t)$ of sort $\mathsf{String}$ is defined by $\epsilon(t) = t$ for the empty word, $(0\gamma')(t) = \mathsf 0(\gamma'(t))$ and $(1\gamma')(t) = \mathsf 1(\gamma'(t))$. With variables $n$ and $m$ of sort $\mathsf{Int}$ and $x$ and $y$ of sort $\mathsf{String}$, the rules of $\mathcal R_P$ are

$$
\mathsf{start} \to \mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))\ [n > 0], \qquad \mathsf{test}(\mathsf e, \mathsf e) \to \top,
$$

$$
\mathsf{test}(\mathsf 0(x), \mathsf 0(y)) \to \mathsf{test}(x, y), \qquad \mathsf{test}(\mathsf 1(x), \mathsf 1(y)) \to \mathsf{test}(x, y),
$$

$$
\mathsf{test}(\mathsf 0(x), \mathsf 1(y)) \to \bot, \qquad \mathsf{test}(\mathsf 1(x), \mathsf 0(y)) \to \bot, \qquad \mathsf{test}(\mathsf 0(x), \mathsf e) \to \bot,
$$

$$
\mathsf{test}(\mathsf 1(x), \mathsf e) \to \bot, \qquad \mathsf{test}(\mathsf e, \mathsf 0(y)) \to \bot, \qquad \mathsf{test}(\mathsf e, \mathsf 1(y)) \to \bot,
$$

$$
\mathsf{alpha}(0) \to \mathsf e, \qquad \mathsf{beta}(0) \to \mathsf e,
$$

and, for every $i \in \{1, \ldots, N\}$, the two rules

$$
\mathsf{alpha}(n) \to \alpha_i(\mathsf{alpha}(m))\ [N \cdot m + i = n \wedge n > 0], \qquad \mathsf{beta}(n) \to \beta_i(\mathsf{beta}(m))\ [N \cdot m + i = n \wedge n > 0],
$$

in whose constraints $N$ and $i$ are integer values. A rule written without a constraint has the constraint $\mathsf{true}$.

## Remarks

The source builds this system in the proof of its Theorem 1: the instance $P$ with words in $\{0, 1\}^+$ and some $\alpha_i \neq \beta_i$, the theory $\mathsf{Ints}$ with its theory symbols and values, the further sorts $\mathsf{PCP}$ and $\mathsf{String}$ with the term signature, the rules, and the definition of $\gamma(t)$ (pp. 301–302). The page reads the indexed set $P$ as a list of dominoes and gives the sorts of the theory symbols, which the source leaves to the theory $\mathsf{Ints}$, with $=$ at both sorts, as the calculation rules $f(x_1, \ldots, x_n) \to y\ [y = f(x_1, \ldots, x_n)]$ of the symbols of sort $\mathsf{Bool}$ need.

The source's claims beyond the statement above. The source observes that $N$ and $i$ stand for values in the constraints, while $n$ and $m$ are variables there, so that every constraint is a formula of linear integer arithmetic, whose validity is decidable, and $\to_{\mathcal R_P}$ is a computable relation (p. 302).

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, pp. 301–302. Section 3 of [arXiv:2402.13552v5](https://arxiv.org/abs/2402.13552v5), the extended version that the paper cites, has the same text.
