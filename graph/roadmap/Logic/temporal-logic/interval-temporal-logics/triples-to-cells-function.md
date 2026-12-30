# The triples-to-cells function of a Turing machine

Let $\mathcal A = (Q, \Sigma, q_0, q_f, \delta_{\mathcal A})$ be a [Turing machine with a left-end marker](turing-machines-with-a-left-end-marker.md), with marker $\triangleright$ and move symbols $\mathsf l$ and $\mathsf r$, let $Q^- = Q \setminus \{q_f\}$, and let

$$
\Gamma_{\mathcal A} = \Sigma \cup \{\triangleright\} \cup Q \times (\Sigma \cup \{\triangleright\})
$$

be the set of possible cell contents. The *triples-to-cells function* $\tau_{\mathcal A} : \Gamma_{\mathcal A} \times \Gamma_{\mathcal A} \times \Gamma_{\mathcal A} \to \Gamma_{\mathcal A}$ sends a triple $(x, y, z)$ to the value given by the first of the following cases that applies:

1. $(q', y)$, if $y \in \Sigma \cup \{\triangleright\}$, $x \in Q^- \times (\Sigma \cup \{\triangleright\})$ and $\delta_{\mathcal A}(x) = (q', \mathsf r)$;
2. $(q', y)$, if $y \in \Sigma \cup \{\triangleright\}$, $z \in Q^- \times \Sigma$ and $\delta_{\mathcal A}(z) = (q', \mathsf l)$;
3. $(q', s')$, if $y \in Q^- \times \Sigma$ and $\delta_{\mathcal A}(y) = (q', s')$ with $s' \in \Sigma$;
4. $s$, if $y = (q, s)$ with $q \in Q^-$ and $\delta_{\mathcal A}(y) = (q', \mathsf l)$ or $\delta_{\mathcal A}(y) = (q', \mathsf r)$ for some $q' \in Q$;
5. $y$, otherwise.

Read on three neighbouring cells, the cases say how the middle cell changes in one step: the head enters it from the left or from the right, writes in it, leaves it, or it stays as it is.

The source defines $\tau_{\mathcal A}$ by these cases, the first two forming one case, on the triples that may appear as three consecutive cells when the configurations of the computation are listed one after another. The page adds to the first two cases the condition $y \in \Sigma \cup \{\triangleright\}$, which holds on those triples whenever one of these cases applies, and applies the cases in the order listed, which defines $\tau_{\mathcal A}$ on all triples.

## Depends on

- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)

## Proof depends on

None.

## Expansion

A good expansion links a source that defines the next-cell function of such a machine on all triples, or adds a page showing that this extension agrees with the source's definition on the triples that occur in a computation.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used. The source supplies the definition, the set $\Gamma_{\mathcal A}$ and the function $\tau_{\mathcal A}$ of (26) in §4.4 (p. 21); the extension to all triples is derived here.
