# The SHOIF knowledge base and the two queries of a Post correspondence instance

Let $\mathbb P = ((g_1, g'_1), \dots, (g_\mu, g'_\mu))$, with $\mu \geq 0$, be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over a two-letter alphabet $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md): every $g_k$ and every $g'_k$ is a nonempty word over $\{a, b\}$. The page assumes the following names of [SHOIF](shoif-concepts.md): two distinct individual names $\mathit{start}$ and $\mathit{end}$; pairwise distinct concept names $L_a$, $L_b$, $\mathit{New}$, $\mathit{New}'$, $\mathit{New}_1, \dots, \mathit{New}_\mu$ and $\mathit{New}'_1, \dots, \mathit{New}'_\mu$; two distinct simple role names $\mathit{next}$ and $\mathit{corr}$; and a non-simple role name $\mathit{word}$.

For a nonempty word $g = c_1 \cdots c_\ell$ over $\{a, b\}$, let $I_g = J_1$, where $J_\ell = L_{c_\ell} \sqcap \exists \mathit{next}.\mathit{New}$ and $J_j = L_{c_j} \sqcap \exists \mathit{next}.(\neg \mathit{New} \sqcap J_{j+1})$ for $1 \leq j < \ell$, so that

$$
I_g = L_{c_1} \sqcap \exists \mathit{next}.\bigl(\neg \mathit{New} \sqcap L_{c_2} \sqcap \exists \mathit{next}.(\neg \mathit{New} \sqcap \cdots \sqcap L_{c_\ell} \sqcap \exists \mathit{next}.\mathit{New} \cdots)\bigr),
$$

and let $I'_g$ be defined in the same way with $\mathit{New}'$ in place of $\mathit{New}$.

The knowledge base $\mathcal K_{\mathbb P}$ consists of the following [SHOIF axioms](shoif-knowledge-bases.md), numbered as in the source, where $i$, $j$ and $k$ range over $1 \leq i < j \leq \mu$ and $1 \leq k \leq \mu$:

- (1) $\{\mathit{start}\} \sqcap \{\mathit{end}\} \sqsubseteq \bot$;
- (2) $\neg\{\mathit{end}\} \equiv \exists \mathit{next}.\top$ and (3) $\neg\{\mathit{start}\} \equiv \exists \mathit{next}^-.\top$;
- (4) $\mathrm{Fun}(\mathit{next})$ and (5) $\mathrm{Fun}(\mathit{next}^-)$;
- (6) $\neg\{\mathit{end}\} \equiv L_a \sqcup L_b$ and (7) $L_a \sqcap L_b \sqsubseteq \bot$;
- (8) $\{\mathit{start}\} \sqsubseteq \mathit{New} \sqcap \mathit{New}'$;
- (9) $\mathit{New} \sqcap \neg\{\mathit{end}\} \equiv \mathit{New}_1 \sqcup \cdots \sqcup \mathit{New}_\mu$ and (10) $\mathit{New}_i \sqcap \mathit{New}_j \sqsubseteq \bot$;
- (11) $\mathit{New}' \sqcap \neg\{\mathit{end}\} \equiv \mathit{New}'_1 \sqcup \cdots \sqcup \mathit{New}'_\mu$ and (12) $\mathit{New}'_i \sqcap \mathit{New}'_j \sqsubseteq \bot$;
- (13) $\mathit{New}_k \sqsubseteq I_{g_k}$ and (14) $\mathit{New}'_k \sqsubseteq I'_{g'_k}$;
- (15) $\mathit{New} \equiv \exists \mathit{corr}.\top$ and (16) $\mathit{New}' \equiv \exists \mathit{corr}^-.\top$;
- (17) $\mathrm{Fun}(\mathit{corr})$ and (18) $\mathrm{Fun}(\mathit{corr}^-)$;
- (19) $\mathit{New}_k \sqsubseteq \exists \mathit{corr}.\mathit{New}'_k$ and (20) $\mathit{New}'_k \sqsubseteq \exists \mathit{corr}^-.\mathit{New}_k$;
- (21) $\mathit{next} \sqsubseteq \mathit{word}$ and (22) $\mathrm{Trans}(\mathit{word})$.

For $\mu = 0$ the page reads the empty unions in (9) and (11) as $\bot$. The two queries of $\mathbb P$ are the [conjunctive queries](conjunctive-queries.md)

$$
q_1 = \{\mathit{word}(x, x)\}, \qquad q_2 = \{\mathit{corr}(x_1, x_2), \mathit{word}(x_2, x_3), \mathit{corr}(x_4, x_3), \mathit{word}(x_4, x_1)\}
$$

for distinct variables $x, x_1, x_2, x_3, x_4$.

## Remarks

The source writes a PCP instance as "$\mathbb P = \{(g_1, g'_1), \dots, (g_\mu, g'_\mu)\}$ be an arbitrary finite set of pairs of non-empty strings over the alphabet $\{a, b\}$" (Definition 3, p. 250); the page reads it as the list of its indexed pairs. It names the symbols as "Thereby, $\mathit{start}$ and $\mathit{end}$ are two individual names, $L_a$, $L_b$, $\mathit{New}$, $\mathit{New}'$, $\mathit{New}_1$, $\mathit{New}'_1$, ... $\mathit{New}_\mu$, $\mathit{New}'_\mu$, are concept names and $\mathit{next}$ and $\mathit{corr}$ are role names." (Definition 6, p. 250), and uses $\mathit{word}$ in "$\mathit{next} \sqsubseteq \mathit{word}$" and "$\mathsf{Trans}(\mathit{word})$" (Axioms (21) and (22), p. 251). It defines the concepts $I_g$ by "for a word $g = c_1 \cdots c_\ell$ we let $I_g := L_{c_1} \sqcap \exists \mathit{next}.(\neg \mathit{New} \sqcap L_{c_2} \sqcap \exists \mathit{next}.(\neg \mathit{New} \sqcap \ldots L_{c_\ell} \sqcap \exists \mathit{next}.\mathit{New} \ldots))$ and $I'_g := L_{c_1} \sqcap \exists \mathit{next}.(\neg \mathit{New}' \sqcap L_{c_2} \sqcap \exists \mathit{next}.(\neg \mathit{New}' \sqcap \ldots L_{c_\ell} \sqcap \exists \mathit{next}.\mathit{New}' \ldots))$" (p. 251), and gives no range for $k$ in Axioms (19) and (20) (p. 251). The page adds that the names are pairwise distinct, that $\mathit{next}$ and $\mathit{corr}$ are simple and $\mathit{word}$ non-simple, which Axioms (4), (5), (17), (18) and (22) require of [SHOIF axioms](shoif-knowledge-bases.md), the range $1 \leq k \leq \mu$ in Axioms (19) and (20), and the empty unions for $\mu = 0$.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [SHOIF roles and concepts](shoif-concepts.md)
- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](conjunctive-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definitions 3 and 6 and Axioms (1)–(3), p. 250, and Axioms (4)–(22), the concepts $I_g$ and $I'_g$ and the queries $q_1$ and $q_2$, p. 251.
