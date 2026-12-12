# Every witnessed model of the ontology of a Post correspondence instance contains its tree interpretation

Let $q \in (0, 1]$ be rational, let $\otimes$ be a t-norm that $q$-starts with the product t-norm, interpreting $*$-ALE with its residuum, and let $\mathcal{P} = ((v_1, w_1), \ldots, (v_m, w_m))$ be an instance of the Post correspondence problem over $\Sigma = \{1, \ldots, s\}$, $s > 1$, with the ontology $\mathcal{O}_{\mathcal{P}}$ and the tree interpretation $\mathcal{I}_{\mathcal{P}}$. Let $\mathcal{I}$ be a witnessed model of $\mathcal{O}_{\mathcal{P}}$. Then there is a function $f \colon \Delta^{\mathcal{I}_{\mathcal{P}}} \to \Delta^{\mathcal{I}}$ such that, for every $\mu \in \Delta^{\mathcal{I}_{\mathcal{P}}}$, $C^{\mathcal{I}_{\mathcal{P}}}(\mu) = C^{\mathcal{I}}(f(\mu))$ for every concept name $C$ that occurs in $\mathcal{O}_{\mathcal{P}}$, and $r_i^{\mathcal{I}}(f(\mu), f(\mu i)) = 1$ for every $i$ with $1 \le i \le m$.

The page assumes that only the concept names that occur in $\mathcal{O}_{\mathcal{P}}$, the names to which the source's $\mathcal{I}_{\mathcal{P}}$ gives values, are compared.

## Remarks

The source states: "Lemma 5. Let $\mathcal{I}$ be a witnessed model of $\mathcal{O}_{\mathcal{P}}$. Then there exists a function $f \colon \Delta^{\mathcal{I}_{\mathcal{P}}} \to \Delta^{\mathcal{I}}$ such that, for every $\mu \in \Delta^{\mathcal{I}_{\mathcal{P}}}$, $C^{\mathcal{I}_{\mathcal{P}}}(\mu) = C^{\mathcal{I}}(f(\mu))$ holds for every concept name $C$ and $r_i^{\mathcal{I}}(f(\mu), f(\mu i)) = 1$ holds for every $i$, $1 \le i \le m$." (p. 11). Its proof notes that "$\mathcal{A}_{\mathcal{P}}$ fixes the interpretation of all concept names on $\delta$" and continues: "By induction, we can assume that $A^{\mathcal{I}}(f(\mu)) = q \cdot 2^{-v_\mu}, B^{\mathcal{I}}(f(\mu)) = q \cdot 2^{-w_\mu}, H^{\mathcal{I}}(f(\mu)) = q/2$, and for every $j$, $1 \le j \le m$, $V_j^{\mathcal{I}}(f(\mu)) = q \cdot 2^{-v_j}, W_j^{\mathcal{I}}(f(\mu)) = q \cdot 2^{-w_j}$." (p. 11). The page adds the restriction to the concept names of $\mathcal{O}_{\mathcal{P}}$.

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [The ontology and the extended ontology of a Post correspondence instance](pcp-ontology.md)
- [The tree interpretation of a Post correspondence instance is a witnessed model of its ontology](pcp-tree-model.md)

## Proof depends on

- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)
- [A t-norm that q-starts with the product t-norm is rescaled multiplication on the interval from 0 to q](product-start-on-initial-segment.md)

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 4, Lemma 5 and its proof (p. 11).
