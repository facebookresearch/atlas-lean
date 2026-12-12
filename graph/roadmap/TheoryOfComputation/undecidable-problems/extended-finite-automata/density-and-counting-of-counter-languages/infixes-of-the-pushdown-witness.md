# Infixes of the pushdown witness language

Every word over the alphabet is an infix of the witness language exactly when every computation history of the fixed machine has a wrong step.

**Lemma.** Let $T$ and $L_{na}$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), and let the letters $\%$, $e$ and $\triangleright$, the alphabet $\Sigma_1$ and the language $L'$ be as in [a deterministic pushdown automaton for the infix-density witness](pushdown-witness-for-infix-density.md). Then $\mathrm{inf}(L') = \Sigma_1^*$, that is, $L'$ is [infix-dense](prefix-suffix-and-infix-dense-languages.md), if and only if $T \subseteq L_{na}$.

Suppose $T \subseteq L_{na}$, and let $w$ be a word over $\Sigma_1$. Cutting off from the left, as long as one exists, the shortest prefix that ends with a word of $T$ writes $w = u_0 y_1 u_1 \cdots y_m u_m$ with every $y_j$ in $T$ and no $u_i$ having an infix in $T$. Each $y_j$ then lies in $L_{na}$, hence in $L_{na}(p_j)$ for some $p_j$, and with $q_j = |u_{j-1}|$ the word $\%^{p_m} e^{q_m} \cdots \%^{p_1} e^{q_1} \triangleright w$ lies in $L'$, so $w$ is an infix of a word of $L'$.

Suppose conversely that $\mathrm{inf}(L') = \Sigma_1^*$, and let $w \in T$. Some word $z$ of $L'$ has $w$ as an infix; write $z = r_m \cdots r_1 \triangleright u_0 y_1 u_1 \cdots y_m u_m$ as above. All letters of $w$ lie in $\Sigma$, so the occurrence of $w$ avoids $r_m \cdots r_1 \triangleright$, and it is an infix of no $u_i$, since no $u_i$ has an infix in $T$. It therefore meets some $y_j$. The first letter of a word of $T$ is the initial state $q_0$, which occurs nowhere else in it, so the occurrence of $w$ begins where $y_j$ begins; and the final state $q_f$ occurs in a word of $T$ exactly once, in its last configuration, which is one fixed word, so the occurrence covers that single $q_f$ of $y_j$ and ends where $y_j$ ends. So $w = y_j$ lies in $L_{na}(p_j)$, hence in $L_{na}$.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [A deterministic pushdown automaton for the infix-density witness](pushdown-witness-for-infix-density.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3, the equivalence claimed for $L'$ and the two directions in the second half of its proof, together with the argument for the corresponding language of Proposition 8, which gives the reason why an occurrence can meet no $u_i$ and can be no part of a $y_j$.
