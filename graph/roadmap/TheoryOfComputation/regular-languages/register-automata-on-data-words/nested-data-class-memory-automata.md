# Nested data class memory automata

Fix a [nested data set](nested-data-sets.md) $\langle D,\operatorname{pred}\rangle$ of level $l$ and a finite alphabet
$\Sigma$. A *nested data class memory automaton* (NDCMA) $A$ of level $l$ is a tuple
$\langle Q,\Sigma,\delta,q_0,F_L,F_G\rangle$, where $Q$ is a finite set of states, $q_0 \in Q$ is the initial state,
$F_G \subseteq F_L \subseteq Q$, and $\delta=\bigcup_{1\le i\le l}\delta_i$ with

$$
\delta_i:Q\times\Sigma\times\bigl(\{i\}\times Q_\bot^{\,i}\bigr)\longrightarrow\mathcal P(Q),
\qquad Q_\bot=Q\cup\{\bot\}.
$$

A configuration is $(q,f)$, where $f:D\to Q_\bot$ is a class memory function, so $f(d)\ne\bot$ at only finitely
many $d$. The initial memory is constantly $\bot$. On reading $(a,d)$ with $d$ at level $i$, a transition from
$(q,f)$ to $(q',f')$ is allowed exactly when

$$
q'\in\delta_i\bigl(q,a,(i,f(\operatorname{pred}^{i-1}(d)),\ldots,f(\operatorname{pred}(d)),f(d))\bigr),
$$

and, following Definition 7 of the source, the memory is updated with the state *before* the transition:

$$
f'=f[d\mapsto q,\operatorname{pred}(d)\mapsto q,\ldots,\operatorname{pred}^{i-1}(d)\mapsto q].
$$

A run accepts when its final configuration $(q,f)$ has $q\in F_G$ and $f(d)\in F_L\cup\{\bot\}$ for every
$d\in D$. The language $L(A)\subseteq(\Sigma\times D)^*$ is the set of data words on which $A$ has an accepting
run. The NDCMA is *weak* when $F_L=Q$.

## Depends on

- [Class memory automata](class-memory-automata.md)
- [Nested data sets](nested-data-sets.md)

## Proof depends on

None.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Definition 7.
