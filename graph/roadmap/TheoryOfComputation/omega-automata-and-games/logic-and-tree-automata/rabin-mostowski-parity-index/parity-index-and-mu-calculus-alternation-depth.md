# Correspondence between alternating parity index and modal μ-calculus alternation depth

Identify each [infinite binary tree](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md) $t : \{0, 1\}^* \to \Sigma$ over a finite nonempty alphabet $\Sigma$ with a rooted transition system with two directional actions (left and right successor) and atomic propositions encoding the node labels in $\Sigma$. The language of infinite binary trees defined by a closed formula $\varphi$ of the modal $\mu$-calculus is the set of trees in $\mathrm{Tr}_\Sigma$ satisfying $\varphi$ at the root.

**Theorem.** Under the min-parity convention for [alternating parity tree automata](alternating-and-weak-parity-tree-automata.md) and Niwiński's [alternation hierarchy of the modal $\mu$-calculus](modal-mu-calculus-alternation-hierarchy.md), for every integer $n \ge 1$ and every language $L \subseteq \mathrm{Tr}_\Sigma$ of infinite binary trees:

1. $L$ is definable by a $\Sigma^{N\mu}_n$ formula of the modal $\mu$-calculus if and only if $L$ is recognized by an alternating parity tree automaton of Mostowski index $(1, n)$;
2. $L$ is definable by a $\Pi^{N\mu}_n$ formula of the modal $\mu$-calculus if and only if $L$ is recognized by an alternating parity tree automaton of Mostowski index $(0, n - 1)$.

## Depends on

- [Tree](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md)
- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)
- [Alternation hierarchy of the modal μ-calculus](modal-mu-calculus-alternation-hierarchy.md)

## Proof depends on

- [μ-automata have the expressive power of the modal μ-calculus](../../../../Logic/modal-logic/modal-calculus/disjunctive-modal-automata/mu-automata-are-equivalent-to-the-mu-calculus.md)

## Expansion

This page becomes ready once multimodal (action-indexed) syntax and satisfaction pages for the modal $\mu$-calculus, with one modality pair $\langle a \rangle$ and $[a]$ per action $a$ over transition systems carrying an accessibility relation per action (Bradfield and Stirling, authors' preprint dated 15 November 2005, Sections 3.3–3.4, pp. 7–9), are added and linked so that [Alternation hierarchy of the modal μ-calculus](modal-mu-calculus-alternation-hierarchy.md) is ready.

## Sources

- I. Walukiewicz, "Deciding low levels of tree-automata hierarchy", *Electronic Notes in Theoretical Computer Science* 67 (2002), pp. 61–75, doi:10.1016/S1571-0661(04)80541-3 (not read; unverified); read as the author's preliminary copy (<https://www.labri.fr/perso/igw/Papers/igw-wollic.pdf>), whose page numbers are used: Section 2, Theorem 2.1, p. 6 (correspondence between $\Sigma^\mu_n$ and alternating index $(1, n)$, and between $\Pi^\mu_n$ and alternating index $(0, n - 1)$ under the min-parity convention; the paper writes $\Sigma^\mu_n, \Pi^\mu_n$ referring to Niwiński's alternation hierarchy and cites A. Arnold and D. Niwiński, *Rudiments of $\mu$-Calculus*, Studies in Logic 146, North-Holland, 2001 (not read; unverified), and D. Niwiński, *Fixed point characterization of infinite behaviour of finite state systems*, Theoretical Computer Science 189 (1997), pp. 1–69 (not read; unverified)).
