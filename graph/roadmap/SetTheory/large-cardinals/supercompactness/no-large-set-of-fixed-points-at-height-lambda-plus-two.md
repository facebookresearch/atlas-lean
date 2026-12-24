# No large set of fixed points for an embedding of models of height λ+2

Let $\lambda$ be an infinite ordinal. Write $[\lambda]^\omega$ for the set of subsets of $\lambda$ of order type $\omega$, and let $\mathrm{ZFC}_{+2}$ be the theory consisting of the sentences that ZFC proves to hold in $V_{\lambda'+2}$ for every limit ordinal $\lambda'$. Let $M$ and $N$ be transitive models of $\mathrm{ZFC}_{+2}$, both of height $\lambda + 2$, and let $j \colon M \to N$ be an elementary embedding such that $([\lambda]^\omega)^N \subseteq M$ and $\kappa < j(\kappa)$ for some $\kappa < \lambda$. Then there is no set $T \subseteq \lambda$ with $T \in N$ that has cardinality $\lambda$ in $N$ (that is, $N$ contains a bijection between $T$ and $\lambda$) and $j(\beta) = \beta$ for every $\beta \in T$.

Here elementarity is the preservation of first-order formulas of set theory with parameters, for the set structures $(M, \in)$ and $(N, \in)$.

**Proof.** Let $\kappa$ be the least ordinal moved by $j$, so $\kappa$ is not in the range of $j$. Since $\lambda$ is the second largest ordinal of both models, $j(\lambda) = \lambda$. Suppose such a $T$ exists. Take an $\omega$-Jónsson function $f \colon [\lambda]^\omega \to \lambda$ in $M$, that is, one such that $M$ satisfies: $f(s)$, $s \in [A]^\omega$, ranges over all of $\lambda$ for every $A \subseteq \lambda$ of cardinality $\lambda$. By elementarity $N$ satisfies the same of $j(f) \colon [\lambda]^\omega \to \lambda$; applied in $N$ to $A = T$, which has cardinality $\lambda$ in $N$, it gives some $s \in [T]^\omega$ in $N$ with $j(f)(s) = \kappa$. Then $s \in M$, and since $s$ has order type $\omega$ and consists of fixed points, $j(s) = \{j(\beta) : \beta \in s\} = s$. Hence $\kappa = j(f)(j(s)) = j(f(s))$ lies in the range of $j$, a contradiction.

## Depends on

- [The cumulative hierarchy](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Satisfaction for coded formulas in a set structure](../../axiomatic-set-theory/transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)
- [ZFC as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)

## Proof depends on

None on this graph; the cited input is listed under `## Expansion`.

## Expansion

- Missing proof input: the Erdős–Hajnal theorem that for every infinite ordinal $\lambda$ there is an $\omega$-Jónsson function $f \colon [\lambda]^\omega \to \lambda$ (for a finite $\lambda \ge 1$ there is none, since $[A]^\omega$ is then empty), used in the source as cited from Kanamori, *The Higher Infinite* (not read). The source notes that such a function exists in $V_{\lambda+2}$, so its existence is one of the sentences of $\mathrm{ZFC}_{+2}$ (§6, the paragraph before Lemma 36, p. 38).

## Sources

- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, [*Generalizations of the Kunen inconsistency*](https://doi.org/10.1016/j.apal.2012.06.001), Annals of Pure and Applied Logic 163 (2012), 1872–1890; read in the [author version, arXiv:1106.1951v2](https://arxiv.org/abs/1106.1951v2), §6, the paragraph before Lemma 36 (the Erdős–Hajnal theorem in the form used, and the theory $\mathrm{ZFC}_{+2}$) and Lemma 36 with its proof, p. 38 (v2 numbering).
