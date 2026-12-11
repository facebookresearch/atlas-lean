# The ontology and the extended ontology of a Post correspondence instance

Let $q \in (0, 1]$ be rational, and let $\mathcal{P} = ((v_1, w_1), \ldots, (v_m, w_m))$ be an instance of the Post correspondence problem: a list of pairs of words over the alphabet $\Sigma = \{1, \ldots, s\}$ with $s > 1$. Read each word over $\Sigma$ as the natural number that it writes in base $s + 1$, the empty word as $0$, and write $|u|$ for the length of a word $u$. For $\mu = i_1 i_2 \cdots i_k \in \{1, \ldots, m\}^*$ let $v_\mu := v_{i_1} \cdots v_{i_k}$ and $w_\mu := w_{i_1} \cdots w_{i_k}$. With concept names $A$, $B$, $H$, $V_i$, $W_i$ and role names $r_i$ for $1 \le i \le m$, an individual name $a$, conjunction powers $C^n$ and propagation axioms $\langle C \overset{r}{\rightsquigarrow} D \rangle$, let

$$
\mathcal{T}^i_{\mathcal{P}} := \{\langle \top \sqsubseteq \exists r_i.\top \geq 1 \rangle,\ \langle (V_i \sqcap A^{(s+1)^{|v_i|}}) \overset{r_i}{\rightsquigarrow} A \rangle,\ \langle (W_i \sqcap B^{(s+1)^{|w_i|}}) \overset{r_i}{\rightsquigarrow} B \rangle\} \quad (1 \le i \le m),
$$

$$
\mathcal{T}^0_{\mathcal{P}} := \{\langle V_j \overset{r_i}{\rightsquigarrow} V_j \rangle, \langle W_j \overset{r_i}{\rightsquigarrow} W_j \rangle \mid 1 \le i, j \le m\}, \qquad \mathcal{T}_0 := \{\langle H \overset{r_i}{\rightsquigarrow} H \rangle \mid 1 \le i \le m\},
$$

$$
\mathcal{A}^0_{\mathcal{P}} := \{\langle a : A = q \rangle, \langle a : B = q \rangle\} \cup \{\langle a : V_i = q \cdot 2^{-v_i} \rangle, \langle a : W_i = q \cdot 2^{-w_i} \rangle \mid 1 \le i \le m\}, \qquad \mathcal{A}_0 := \{\langle a : H = q/2 \rangle\}.
$$

The *ontology* of $\mathcal{P}$ is the $*$-ALE ontology $\mathcal{O}_{\mathcal{P}} := (\mathcal{A}_{\mathcal{P}}, \mathcal{T}_{\mathcal{P}})$, with $\mathcal{A}_{\mathcal{P}} := \mathcal{A}^0_{\mathcal{P}} \cup \mathcal{A}_0$ and $\mathcal{T}_{\mathcal{P}} := \mathcal{T}_0 \cup \bigcup_{i=0}^{m} \mathcal{T}^i_{\mathcal{P}}$, and its *extended ontology* is the $*$-ALE ontology $\mathcal{O}'_{\mathcal{P}} := (\mathcal{A}_{\mathcal{P}}, \mathcal{T}'_{\mathcal{P}})$, with

$$
\mathcal{T}'_{\mathcal{P}} := \mathcal{T}_{\mathcal{P}} \cup \{\langle \top \sqsubseteq \forall r_i.(((A \to B) \sqcap (B \to A)) \to H) \geq 1 \rangle \mid 1 \le i \le m\}.
$$

## Remarks

The source calls $\mathcal{O}'_{\mathcal{P}}$ "the extended ontology": "This ensures that the extended ontology has a model iff $\mathcal{P}$ has *no* solution." (p. 11).

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)

## Proof depends on

None.

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 4, Definition 4, the encoding of words and $\mathcal{T}^i_{\mathcal{P}}$ (p. 9), $\mathcal{T}^0_{\mathcal{P}}$, $\mathcal{A}^0_{\mathcal{P}}$, $\mathcal{A}_0$, $\mathcal{T}_0$ and $\mathcal{O}_{\mathcal{P}}$ (p. 10), and $\mathcal{O}'_{\mathcal{P}}$ (p. 11).
