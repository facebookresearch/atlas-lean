# Solution models of a Post correspondence instance

Let $\mathbb P = ((g_1, g'_1), \dots, (g_\mu, g'_\mu))$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), with the names that the [SHOIF knowledge base of $\mathbb P$](pcp-knowledge-base.md) assumes: the individual names $\mathit{start}$ and $\mathit{end}$, the concept names $L_a$, $L_b$, $\mathit{New}$, $\mathit{New}'$, $\mathit{New}_1, \dots, \mathit{New}_\mu$, $\mathit{New}'_1, \dots, \mathit{New}'_\mu$ and the role names $\mathit{next}$ and $\mathit{corr}$. A *solution sequence* of $\mathbb P$ is a nonempty finite sequence $i_1, \dots, i_n$ of numbers from $\{1, \dots, \mu\}$ with $g_{i_1} \cdots g_{i_n} = g'_{i_1} \cdots g'_{i_n}$, so that $(g_{i_1}, g'_{i_1}), \dots, (g_{i_n}, g'_{i_n})$ is a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $\mathbb P$.

A [SHOIF interpretation](shoif-interpretations.md) $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ is a *solution model* for $\mathbb P$ if there is a solution sequence $i_1, \dots, i_n$ of $\mathbb P$ such that, for $w = g_{i_1} \cdots g_{i_n} = g'_{i_1} \cdots g'_{i_n}$ and with $\epsilon$ the empty word:

- $\Delta^{\mathcal I}$ is the set $\mathrm{Prefixes}(w) = \{v \mid w = v v' \text{ for some } v' \in \{a, b\}^*\}$ of the prefixes of $w$;
- $\mathit{start}^{\mathcal I} = \epsilon$ and $\mathit{end}^{\mathcal I} = w$;
- $L_a^{\mathcal I} = \{v \mid va \in \Delta^{\mathcal I}\}$ and $L_b^{\mathcal I} = \{v \mid vb \in \Delta^{\mathcal I}\}$;
- $\mathit{New}^{\mathcal I} = \{\epsilon\} \cup \{g_{i_1} \cdots g_{i_\ell} \mid 1 \leq \ell \leq n\}$ and $\mathit{New}'^{\mathcal I} = \{\epsilon\} \cup \{g'_{i_1} \cdots g'_{i_\ell} \mid 1 \leq \ell \leq n\}$;
- $\mathit{New}_k^{\mathcal I} = \{g_{i_1} \cdots g_{i_{\ell - 1}} \mid i_\ell = k, 1 \leq \ell \leq n\}$ and $\mathit{New}'^{\mathcal I}_k = \{g'_{i_1} \cdots g'_{i_{\ell - 1}} \mid i_\ell = k, 1 \leq \ell \leq n\}$ for $1 \leq k \leq \mu$;
- $\mathit{next}^{\mathcal I} = \{(v, vc) \mid c \in \{a, b\} \text{ and } v, vc \in \Delta^{\mathcal I}\}$;
- $\mathit{corr}^{\mathcal I} = \{(\epsilon, \epsilon)\} \cup \{(g_{i_1} \cdots g_{i_\ell}, g'_{i_1} \cdots g'_{i_\ell}) \mid 1 \leq \ell \leq n\}$.

The definition fixes only the names it lists: the page assumes that a solution model interprets every other concept name, role name and individual name arbitrarily.

## Remarks

Definition 6 of the source reads: "Given a PCP instance $\mathbb P = \{(g_1, g'_1), \dots, (g_\mu, g'_\mu)\}$, an interpretation $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ is called a solution model for $\mathbb P$ if there is a solution sequence $i_1, \dots, i_n$ of $\mathbb P$ such that for $w = g_{i_1} \cdots g_{i_n} = g'_{i_1} \cdots g'_{i_n}$, the following hold:" (p. 250), followed by the clauses above, and "Thereby, $\mathit{start}$ and $\mathit{end}$ are two individual names, $L_a$, $L_b$, $\mathit{New}$, $\mathit{New}'$, $\mathit{New}_1$, $\mathit{New}'_1$, ... $\mathit{New}_\mu$, $\mathit{New}'_\mu$, are concept names and $\mathit{next}$ and $\mathit{corr}$ are role names." (p. 250). Definition 3 reads: "A nonempty finite sequence $i_1, \dots, i_n$ of natural numbers from $\{1, \dots, \mu\}$ is called a solution sequence of $\mathbb P$ if $g_{i_1} \cdots g_{i_n} = g'_{i_1} \cdots g'_{i_n}$." (p. 250). The source says nothing about the names that Definition 6 does not list; the page adds that they are interpreted arbitrarily.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The SHOIF knowledge base and the two queries of a Post correspondence instance](pcp-knowledge-base.md)
- [Interpretations of SHOIF roles and concepts](shoif-interpretations.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definitions 3 and 6, p. 250.
