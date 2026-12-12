# A cellular automaton closing on its limit set has a mixing shift of finite type as limit set

Closingness of the map a cellular automaton induces on its limit set already forces that limit set to be a mixing shift of finite type.

Let $(A^{\mathbb{Z}}, F)$ be a one-dimensional [cellular automaton](limit-sets-and-attractors-of-cellular-automata.md), with the metric $d(x, y) = 2^{-\min\{|i| \,:\, x_i \ne y_i\}}$ on $A^{\mathbb{Z}}$, and let $\Omega_F$ be its limit set, which $F$ maps onto itself. The *language* $\mathcal{L}(\Sigma)$ of a subshift $\Sigma$ is the set of finite words that occur in some configuration of $\Sigma$; the subshift is determined by its complement, the set of *forbidden words*, and $\Sigma$ is a *shift of finite type* if some finite set of forbidden words defines it. The subshift $\Sigma$ is *mixing* if for every pair of nonempty open sets $U, V \subseteq \Sigma$ there is $N \in \mathbb{N}$ with $\sigma^{n}(U) \cap V \ne \emptyset$ for every $n \ge N$.

**Theorem.** Call $F : \Omega_F \to \Omega_F$ *closing* if $x = y$ holds whenever $x, y \in \Omega_F$ satisfy $x_{(-\infty,\, i]} = y_{(-\infty,\, i]}$ for some $i \in \mathbb{Z}$ and $F(x) = F(y)$; by a compactness argument this asks the same as the existence of an $n > 0$ such that, for all $x, y \in \Omega_F$ and all $i \in \mathbb{Z}$, $x_{[i,\, i+n)} = y_{[i,\, i+n)}$ and $F(x)_{[i,\, i+2n]} = F(y)_{[i,\, i+2n]}$ imply $x_{i+n} = y_{i+n}$. If $F : \Omega_F \to \Omega_F$ is closing, then $\Omega_F$ is a mixing shift of finite type.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the results the source's proof of Theorem 3.6 uses. Proposition 1.4, which the source proves: for every attractor $Y$ of a cellular automaton $(A^{\mathbb{Z}}, F)$ and every $\varepsilon > 0$ there is an $F$-invariant clopen set $U$ inside the $\varepsilon$-neighbourhood of $Y$ with $\omega_F(U) = Y$. Propositions 1.7 and 1.8, which the source cites from Formenti and Kůrka: calling a clopen $F$-invariant set $U$ *spreading* when $F^{k}(U) \subseteq \sigma^{-1}(U) \cap U \cap \sigma(U)$ for some $k > 0$ (Definition 1.6), $\omega_F(U)$ is a subshift attractor if and only if $U$ is spreading, and a spreading $U$ contains a mixing shift of finite type $\Sigma$ with $F(\Sigma) \subseteq \Sigma$, with $W = \{[w] \mid w \in \mathcal{L}_{k}(\Sigma), k \text{ the order of } \Sigma\}$ clopen and $F$-invariant, and with $\omega_F(\Sigma) = \omega_F(W) = \omega_F(U)$. And the fact the source states in Section 1.1, that a continuous, $\sigma$-commuting, closing self-map of a mixing shift of finite type is onto.

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Theorem 3.6 with its proof, and Section 1.1 for languages, forbidden words, shifts of finite type and the two closing conditions, where the condition on a left-infinite ray is the source's right-closing condition and the source defines left-closing symmetrically.
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University Press, Cambridge, 1995, the source's reference for symbolic dynamics: the standard mixing condition for shift spaces, which this page states in full above, in its open-set form; the book was not consulted directly, so no locator is given.
- E. Formenti and P. Kůrka, "Subshift attractors of cellular automata", *Nonlinearity* 20, no. 1:105–117, 2007, as the source's bibliography gives it: the source's reference for its Propositions 1.7 and 1.8, which the expansion above names.
