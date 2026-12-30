# Resolution length for perfect matching on random unbalanced bipartite graphs

Let $m=m(n)$ be an integer sequence with $n^3<m(n)$ for all sufficiently large $n$ and $\log m=o((\log n)^2)$ as $n\to\infty$. Sample a bipartite graph $G$ with $m$ left vertices and $n$ right vertices: each left vertex chooses, independently of the others, a uniformly random subset of $\lceil 8(\log m)^2\rceil$ right vertices. The degree uses binary logarithms and is rounded up to an integer.

The perfect matching CNF $\mathrm{PM}(G)$ has one Boolean variable per edge. At **every** vertex on either side it has a clause requiring at least one selected incident edge and, for each pair of distinct incident edges, a clause forbidding their simultaneous selection. It thus requires that every right vertex be covered as well as every left vertex.

There is a function $\delta(n)\to 0$ such that, with probability tending to one over $G$ as $n\to\infty$, every resolution refutation of $\mathrm{PM}(G)$ has length at least $\exp(n^{1-\delta(n)})$, where length counts all clause lines, including inputs. A line is an input clause or is inferred by binary resolution from earlier lines; the last line is the empty clause. Allowing the optional weakening rule does not shorten the minimum (journal §2.1). In the source's notation, resolution requires length $\exp(\Omega(n^{1-o(1)}))$ to refute $\mathrm{PM}(G)$ asymptotically almost surely.

## Depends on

- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md) and its line-count convention (journal §2.1).
- [Perfect matching formula of a bipartite graph](perfect-matching-formula.md): one incident edge at each left **and** each right vertex, encoded by clauses (1.1a)–(1.1d).
- The law of independent uniform left neighborhoods of the indicated size (journal §2.3), the uniform law on [Graph Choices](graph-choices.md), and the meaning of asymptotically almost surely for this sequence of finite laws.

## Proof depends on

- The deterministic lower bound for perfect matching on a bipartite boundary expander with the required minimum right degree (journal Theorem 5.4).
- The random boundary-expansion estimate (Lemma 2.2), and the multiplicative Chernoff bound (Theorem 2.1) applied to each right degree, followed by a union bound.
- The parameter substitution in the proof of Corollary 5.6, with the hypotheses and rounding checked below. Corollary 5.5 is not invoked below its stated lower bound on the left-side size.

## Remarks

Corollary 26 of the source is stated for every $m\le n^{o(\log n)}$. Its proof applies Corollary 25, which assumes $n^3<m\le n^{(\varepsilon/128)^2\log n}$ and $n\ge\Delta\ge\log(m+n)\,\bigl(128\log(m+n)/(\varepsilon\log n)\bigr)^2$ for monotone functions $\varepsilon(n)\in[0,1]$ and $\Delta(n)$ of $n$, and gives length $\exp(\Omega(n^{1-\varepsilon}))$. The statement above is restricted to the range $n^3<m$ that this derivation covers. For $m\le n^3$ this derivation does not apply; that is a limit of the printed proof, not a claim that the statement fails there.

Writing $m=n^{f(n)}$, the proof takes $\varepsilon=128\sqrt{f(n)/\log n}$, which tends to $0$ because $f(n)=o(\log n)$ and is at most $1$ for large $n$. Then $n^{(\varepsilon/128)^2\log n}=m$, so $m$ is the upper end of the range in Corollary 25, and the degree bound of Corollary 25 equals $\log^3(m+n)/\log m\le(\log m+1)^3/\log m\le 8(\log m)^2$, because $\log(m+n)\le\log m+1$ and $\log m\ge 1$. The source writes the degree as $8\log^2 m$; the random graph model needs an integer, and $\lceil 8(\log m)^2\rceil$ still meets this bound and is at most $n$ for large $n$, since $(\log m)^2=o((\log n)^4)$. With $\alpha=n^{\varepsilon/4}$, as in the proof of Corollary 25, the degree condition of Theorem 24 reads $\Delta\ge 4\log^3(m+n)/\log m$, four times the bound printed in Corollary 25; $\lceil 8(\log m)^2\rceil$ meets it once $\log m\ge 4$, so Theorem 24 applies at this degree itself, with Lemma 4 taken at the $\xi=\log\alpha/(64\log(m+n))$ of Theorem 24, and the reduction in that proof to the smallest admissible degree is not needed. Corollary 25 assumes $\varepsilon(n)$ and $\Delta(n)$ monotone, which need not hold here, and the proof of Corollary 26 does not discuss this. The full proof of Corollary 25 (Corollary 5.5 of the journal version; the conference version prints a sketch) does not use it: its random steps, Lemma 4, whose failure probability is at most $1/(m-1)$, and a Chernoff bound with a union bound over the $n$ right vertices, are bounded for each $n$ separately, and Theorem 24 is deterministic. The informal Theorem 1 of the conference version gives the degree as $\Theta(\log^3 m)$; the formal corollary uses $8\log^2 m$ in both versions.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 26 and its proof, §5.1, pp. 28:20–21; Corollary 25 and Theorem 24, §5.1, p. 28:20; Lemma 4, p. 28:9; clauses (1a)–(1d), p. 28:2; the distribution $\mathcal{G}(m,n,\Delta)$, p. 28:9, and length, p. 28:8, in §2.
- The same authors and title, journal version, *TheoretiCS* 4 (2025), Article 9, [doi:10.46298/theoretics.25.9](https://doi.org/10.46298/theoretics.25.9); arXiv:1912.00534v2. Corollary 5.6 and its proof, p. 29; Corollary 5.5 and its proof, pp. 28–29; Theorem 5.4, p. 28; Lemma 2.2 and its proof, pp. 11–12; Theorem 2.1 (Chernoff bounds), p. 10; clauses (1.1a)–(1.1d), p. 2; length and binary logarithms, §2, p. 9; the distribution $\mathcal{G}(m,n,\Delta)$, p. 11.
