# The tree interpretation of a Post correspondence instance is a witnessed model of its ontology

Let $q \in (0, 1]$ be rational, let $\otimes$ be a t-norm that $q$-starts with the product t-norm, interpreting $*$-ALE with its residuum, and let $\mathcal{P} = ((v_1, w_1), \ldots, (v_m, w_m))$ be an instance of the Post correspondence problem over $\Sigma = \{1, \ldots, s\}$, $s > 1$, in which no pair has both words empty, with the ontology $\mathcal{O}_{\mathcal{P}}$, the reading of words as numbers in base $s + 1$ and the words $v_\mu$, $w_\mu$ of [its page](pcp-ontology.md). Let $\mathcal{I}_{\mathcal{P}}$ be the interpretation with domain $\Delta^{\mathcal{I}_{\mathcal{P}}} = \{1, \ldots, m\}^*$, $a^{\mathcal{I}_{\mathcal{P}}} = \varepsilon$, and, for every $\mu \in \{1, \ldots, m\}^*$ and every $j$ with $1 \le j \le m$,

$$
A^{\mathcal{I}_{\mathcal{P}}}(\mu) = q \cdot 2^{-v_\mu}, \quad B^{\mathcal{I}_{\mathcal{P}}}(\mu) = q \cdot 2^{-w_\mu}, \quad H^{\mathcal{I}_{\mathcal{P}}}(\mu) = q/2, \quad V_j^{\mathcal{I}_{\mathcal{P}}}(\mu) = q \cdot 2^{-v_j}, \quad W_j^{\mathcal{I}_{\mathcal{P}}}(\mu) = q \cdot 2^{-w_j},
$$

$r_j^{\mathcal{I}_{\mathcal{P}}}(\mu, \mu j) = 1$ and $r_j^{\mathcal{I}_{\mathcal{P}}}(\mu, \mu') = 0$ for $\mu' \neq \mu j$, with value $0$ for every other concept name and role name, and with $b^{\mathcal{I}_{\mathcal{P}}} = \varepsilon$ for every other individual name $b$. Then $\mathcal{I}_{\mathcal{P}}$ is a witnessed model of $\mathcal{O}_{\mathcal{P}}$.

The page assumes that $\mathcal{I}_{\mathcal{P}}$ gives every concept name and role name that does not occur in $\mathcal{O}_{\mathcal{P}}$ the value $0$ and maps every other individual name to $\varepsilon$.

## Remarks

The source defines $\mathcal{I}_{\mathcal{P}}$ by the clauses above, without values for other names, and states: "It is easy to see that $\mathcal{I}_{\mathcal{P}}$ is in fact a model of $\mathcal{O}_{\mathcal{P}}$. This model is trivially witnessed since, for every $i, 1 \le i \le m$, every node has only one $r_i$ successor with degree greater than 0." (p. 10). The page adds the values of the other names.

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [The ontology and the extended ontology of a Post correspondence instance](pcp-ontology.md)

## Proof depends on

- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)
- [A t-norm that q-starts with the product t-norm is rescaled multiplication on the interval from 0 to q](product-start-on-initial-segment.md)

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 4, the computation of $(V_i \sqcap A^{(s+1)^{|v_i|}})^{\mathcal{I}}$ (p. 9) and the definition of $\mathcal{I}_{\mathcal{P}}$ with the paragraph after it (p. 10).
