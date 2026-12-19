# Infixes of the pushdown witness language

Every word over the alphabet is an infix of the witness language exactly when every word shaped like a halting computation of the fixed machine has a wrong step.

**Lemma.** Let $T$ and $L_{na}$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), and let the letters $\%$, $e$ and $\triangleright$, the alphabet $\Sigma_1$ and the language $L'$ be as in [the pushdown witness language for infix-density](the-pushdown-witness-language.md). Then $\mathrm{inf}(L') = \Sigma_1^*$, that is, $L'$ is [infix-dense](prefix-suffix-and-infix-dense-languages.md), if and only if $T \subseteq L_{na}$.

Suppose $T \subseteq L_{na}$, and let $w$ be a word over $\Sigma_1$. Cutting off from the left, as long as one exists, the shortest prefix that ends with a word of $T$ writes $w = u_0 y_1 u_1 \cdots y_m u_m$ with every $y_j$ in $T$ and no $u_i$ having an infix in $T$. Each $y_j$ then lies in $L_{na}$, hence in $L_{na}(p_j)$ for some $p_j$, and with $q_j = |u_{j-1}|$ the word $\%^{p_m} e^{q_m} \cdots \%^{p_1} e^{q_1} \triangleright w$ lies in $L'$, so $w$ is an infix of a word of $L'$.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [The pushdown witness language for infix-density](the-pushdown-witness-language.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

- [A faulty step shows in a window of five letters](faulty-steps-are-locally-visible.md)

## Expansion

The other direction needs an argument the source does not give. Its proof takes a word $w$ of $T$ that is an infix of some $z$ of $L'$, writes $z = r_m \cdots r_1 \triangleright u_0 y_1 u_1 \cdots y_m u_m$, and concludes that the occurrence of $w$ is one of the blocks $y_j$, which puts $w$ in $L_{na}$. That step uses that the initial and the final state occur in a word of $T$ only in its first and its last configuration, which the definition of $T$ does not give, since the configurations between those two are arbitrary. A good expansion gives the direction an argument that holds for $T$ as defined, with another word whose being an infix of a word of $L'$ forces a whole block to be $w$, or replaces $L'$ by a witness language that also carries [a deterministic pushdown automaton for the infix-density witness](pushdown-witness-for-infix-density.md). [Issue 52813](https://github.com/facebookresearch/atlas-lean/issues/52813) of this repository records the question, with a counterexample to the step and one lead.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3, the equivalence claimed for $L'$ and the direction of its proof that assumes $T \subseteq L_{na}$.
