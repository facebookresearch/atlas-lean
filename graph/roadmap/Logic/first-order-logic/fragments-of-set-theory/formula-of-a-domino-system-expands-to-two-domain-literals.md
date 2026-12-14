# The formula of a domino system expands into a formula with two domain literals

For every domino system $\mathbb D$ there is a formula $\psi_{\mathbb D}$ of the class [$\forall^{\pi+2\mathrm{dom}}_{0,2}$](two-domain-literal-conjunctions.md), computable from $\mathbb D$, that is satisfiable if and only if the [formula of $\mathbb D$](formula-of-a-domino-system.md), $\varphi_{\mathbb D}$, is satisfiable.

Here a domino system $\mathbb D = (D, H, V)$ has a finite nonempty set $D = \{d_1, \ldots, d_\ell\}$ of distinct domino types and maps $H, V$ assigning to each $d \in D$ subsets $H(d), V(d) \subseteq D$. The page assumes that the set variables are $s_0, s_1, s_2, \ldots$ and the map variables are $m_0, m_1, m_2, \ldots$, and that domino systems and the formulas of $\forall^{\pi+2\mathrm{dom}}_{0,2}$ are coded by natural numbers through codings computable in both directions; computable from $\mathbb D$ means that the code of $\psi_{\mathbb D}$ is a computable function of the code of $\mathbb D$.

## Remarks

The source states: "Observe that $\varphi_{\mathbb D}$ can be expanded so as to involve only two literals of the form $x \subseteq \mathrm{dom}(f)$." (p. 235), after "We will show how to construct in polynomial time a formula $\varphi_{\mathbb D}$ of $\forall^{\pi+2\mathrm{dom}}_{0,2}$ which is satisfiable if and only if there exists a partitioning of the integer plane which satisfies conditions (D1) and (D2)" (p. 234) and "Notice that $\mathrm{range}(\mathsf S) = (\mathsf N \setminus \{\mathsf Z\})$ is equivalent to $\mathrm{dom}(\mathsf S^{-1}) = (\mathsf N \setminus \{\mathsf Z\})$. In addition, a literal of the form $x = \mathrm{dom}(f)$ can obviously be expressed by the conjunction $(\forall [x', y'] \in f)(x' \in x) \wedge x \subseteq \mathrm{dom}(f)$." (p. 234). The source prints no expansion. The page states the expansion as a formula of the class that is satisfiable exactly when $\varphi_{\mathbb D}$ is, which is how the proof of Theorem 2 uses it, and states computability where the source says "in polynomial time". It adds the variables $s_0, s_1, \ldots$ and $m_0, m_1, \ldots$ and the codings, which the source does not fix.

## Depends on

- [The formula of a domino system](formula-of-a-domino-system.md)
- [Normalized $\forall^{\pi}_{0,2}$-conjunctions with two domain literals](two-domain-literal-conjunctions.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, pp. 234–235.
