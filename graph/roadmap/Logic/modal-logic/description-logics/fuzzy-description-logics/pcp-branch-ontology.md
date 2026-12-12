# The branch ontology of a Post correspondence instance

Let $q \in (0, 1]$ be rational, let $\otimes$ be a continuous t-norm interpreting $*$-ALE with its residuum $\Rightarrow$, and let $\mathcal{P} = ((v_1, w_1), \ldots, (v_m, w_m))$ be an instance of the Post correspondence problem over $\Sigma = \{1, \ldots, s\}$, $s > 1$, with the reading of words as numbers in base $s + 1$, the concept names $A$, $B$, $V_i$, $W_i$, the role names $r_i$, the individual name $a$, the ABox $\mathcal{A}^0_{\mathcal{P}}$ and the TBox $\mathcal{T}^0_{\mathcal{P}}$ of [the ontology of a Post correspondence instance](pcp-ontology.md). For $*$-ALE concepts $C$, $D$ let $E := (C \to D) \to D$, $F := (D \to C) \to C$ and $\max(C, D) := E \sqcap (E \to F)$, and let $\max(C_1) := C_1$ and $\max(C_1, \ldots, C_{k+1}) := \max(\max(C_1, \ldots, C_k), C_{k+1})$, so that $\max(C_1, \ldots, C_k)^{\mathcal{I}}(\delta) = \max_j C_j^{\mathcal{I}}(\delta)$ in every interpretation $\mathcal{I}$. With further concept names $C_1, \ldots, C_m$, let, for $1 \le i \le m$,

$$
\mathcal{T}^{s\,i}_{\mathcal{P}} := \{\langle C_i \sqsubseteq \exists r_i.\top \geq 1 \rangle,\ \langle (V_i \sqcap A^{(s+1)^{|v_i|}}) \overset{r_i}{\rightsquigarrow} A \rangle,\ \langle (W_i \sqcap B^{(s+1)^{|w_i|}}) \overset{r_i}{\rightsquigarrow} B \rangle\}.
$$

The *branch ontology* of $\mathcal{P}$ is the $*$-ALE ontology $\mathcal{O}^s_{\mathcal{P}} := (\mathcal{A}^s_{\mathcal{P}}, \mathcal{T}^s_{\mathcal{P}})$, with $\mathcal{A}^s_{\mathcal{P}} := \mathcal{A}^0_{\mathcal{P}} \cup \{\langle a : \max(C_1, \ldots, C_m) = 1 \rangle\}$ and

$$
\mathcal{T}^s_{\mathcal{P}} := \mathcal{T}^0_{\mathcal{P}} \cup \bigcup_{i=1}^{m} \mathcal{T}^{s\,i}_{\mathcal{P}} \cup \{\langle (A \sqcap B) \to \bot \sqsubseteq \bot \geq 1 \rangle\} \cup \{\langle \top \sqsubseteq \forall r_i.\max((A \to B) \sqcap (B \to A), C_1, \ldots, C_m) \geq 1 \rangle \mid 1 \le i \le m\}.
$$

The page assumes that $\max(C, D)$ is the concept $E \sqcap (E \to F)$ above, nested to the left for more arguments.

## Remarks

The source writes: "We can thus introduce w.l.o.g. the $*$-$\mathcal{ALE}$ concept constructor max with the obvious semantics." (p. 13), after the identities $\min(x, y) = x \otimes (x \Rightarrow y)$ and $\max(x, y) = \min(((x \Rightarrow y) \Rightarrow y), ((y \Rightarrow x) \Rightarrow x))$ (p. 13). Of the models of the ontology it writes: "rather than building the whole search tree, models will describe only individual branches of this tree." (p. 13). The page adds the expression of max as a $*$-ALE concept.

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [The ontology and the extended ontology of a Post correspondence instance](pcp-ontology.md)
- [Propagation axioms copy a concept's value along role edges of degree 1](propagation-axioms.md)
- [Conjunction powers under a t-norm that q-starts with the product t-norm](conjunction-powers.md)
- [Minimum and maximum from a continuous t-norm and its residuum](min-max-from-t-norm.md)

## Proof depends on

None.

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 5, the constructor max, $\mathcal{T}^{s\,i}_{\mathcal{P}}$ and $\mathcal{O}^s_{\mathcal{P}}$ (p. 13).
