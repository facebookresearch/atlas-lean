# The MS₁ tiling formula of a set of tile types

Let $T = \{T_1, \dots, T_l\}$ be a finite set of tile types, given with a listing $T_1, \dots, T_l$ of its distinct elements, where each tile type $T_k$ is a [Wang tile](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with colors $\mathrm{left}(T_k)$, $\mathrm{right}(T_k)$, $\mathrm{up}(T_k)$ and $\mathrm{down}(T_k)$ on its west, east, north and south edges. The page takes the variables $X_i = p_{i+1}$ and $Y_i = p_{i+6}$ for $0 \leq i \leq 4$, and $Z_k = p_{10+k}$ for $1 \leq k \leq l$, of the [fragment MS₁ with natural-number parameters](ms1-terms.md), $\mathcal{MS}_1[\mathbb{N}]$, with its operators $\sqcup$ and $\exists^{\le b}_{> 0}$, and writes, for $\mathcal{MS}_1[\mathbb{N}]$ terms $s$ and natural numbers $b \geq 1$,

$$
\begin{aligned}
\bot &= p_1 \sqcap \neg p_1, & \exists^{\le b} s &= s \sqcup \exists^{\le b}_{> 0} s, \\
\forall^{\le b} s &= \neg \exists^{\le b} \neg s, & \forall^{\le b}_{> 0} s &= \neg \exists^{\le b}_{> 0} \neg s.
\end{aligned}
$$

A disjunction $\bigsqcup$ over a set of indices is taken in increasing order of the index and bracketed to the right, and an empty one is $\bot$. For $i, j \in \{0, \dots, 4\}$ let $\chi_{i,j} = \forall^{\le 9}(X_i \sqcap Y_j)$, and let $\oplus$ be addition modulo $5$. Let $\Gamma$ consist of the following formulas, for $i, j, m', n' \in \{0, \dots, 4\}$ and $k, m, n \in \{1, \dots, l\}$, numbered as in the source:

$$
\begin{aligned}
&(4) && X_i \sqcap Y_j \sqsubseteq \exists^{\le 9} \chi_{i,j}, \qquad \chi_{i,j} \sqsubseteq \forall^{\le 80}_{> 0} \neg \chi_{i,j}, \qquad \chi_{i,j} \sqsubseteq \neg \chi_{m',n'} \quad \text{for } (m', n') \neq (i, j), \\
&(5) && \chi_{i,j} \sqsubseteq \textstyle\bigsqcup_{1 \le k' \le l} \forall^{\le 9} Z_{k'}, \qquad Z_m \sqsubseteq \neg Z_n \quad \text{for } m \neq n, \\
&(6) && \chi_{i,j} \sqcap Z_k \sqsubseteq \exists^{\le 20} \bigl( \exists^{\le 20} \chi_{i,j} \sqcap ( \chi_{i \oplus 1, j} \sqcap \textstyle\bigsqcup_{\mathrm{right}(T_k) = \mathrm{left}(T_{k'})} Z_{k'} ) \bigr), \\
&(7) && \chi_{i,j} \sqcap Z_k \sqsubseteq \exists^{\le 20} \bigl( \exists^{\le 20} \chi_{i,j} \sqcap ( \chi_{i, j \oplus 1} \sqcap \textstyle\bigsqcup_{\mathrm{up}(T_k) = \mathrm{down}(T_{k'})} Z_{k'} ) \bigr),
\end{aligned}
$$

where the disjunctions in (6) and (7) run over the indices $k' \in \{1, \dots, l\}$ with the stated equality of colors. The *tiling formula* $\varphi_T$ of $T$ is the conjunction, bracketed to the right, of $\neg(\chi_{0,0} \sqsubseteq \bot)$ followed by the formulas of $\Gamma$: the instances of the seven schemes above in the order in which they are written, and the instances of each scheme in lexicographic order of their indices, $(i, j)$, $(i, j, m', n')$, $(m, n)$ or $(i, j, k)$. It is an $\mathcal{MS}_1[\mathbb{N}]$ formula.

## Remarks

The source takes a finite set $T = \{T_1, \dots, T_l\}$ of tile types, squares $T_i$ with a color on each edge, $\mathrm{left}(T_i)$ on the west, $\mathrm{right}(T_i)$ on the east, $\mathrm{up}(T_i)$ on the north and $\mathrm{down}(T_i)$ on the south (p. 272). It observes that $\mathcal{MS}_1[\mathbb{N}]$ defines $E^{\le b} t$ by $t \sqcup E^{>0}_{\le b} t$, and hence also $A^{\le b}$; it then takes the variables $X_0, \dots, X_4$, the variables $Y_0, \dots, Y_4$ and the variables $Z_1, \dots, Z_l$, defines $\chi_{i,j}$, for $i, j \le 4$, as $A^{\le 9}(X_i \sqcap Y_j)$, and lets $\Gamma$ consist of the formulas (4) to (7) for $i, j \le 4$ and each $k \le l$, with $+_5$ for addition modulo $5$ (p. 272). The formula whose satisfiability it studies is the conjunction of $\neg(\chi_{0,0} \sqsubseteq \bot)$ with the members of $\Gamma$ (p. 273). Its letter $A$ marks the duals of the distance operators $E$ of the full language; for instance $A^{>0} t$ is $\neg E^{>0} \neg t$ (p. 267). The page writes $\exists$ and $\forall$ for the source's $E$ and $A$, and $\oplus$ for $+_5$. The source names the variables without fixing them, and $\bot$ is a set constant of its full language $\mathcal{MS}[M]$ (p. 267) but not a term of $\mathcal{MS}_1[\mathbb{N}]$; the page adds the choice of variables, the reading of $\bot$ as $p_1 \sqcap \neg p_1$ and of $A^{\le b}$ and $A^{>0}_{\le b}$ as the duals $\neg E^{\le b} \neg$ and $\neg E^{>0}_{\le b} \neg$, the order and bracketing of the conjunctions and disjunctions, and the reading of an empty disjunction as $\bot$. It also renames the indices $m, n$ of the third formula of (4) to $m', n'$ and the index $m$ of the disjunctions in (6) and (7) to $k'$, and takes $k \geq 1$, as the source's variables $Z_1, \dots, Z_l$ require.

## Depends on

- [Terms of the fragment MS₁ of MS with natural-number parameters](ms1-terms.md)
- [Formulas of the fragment MS₁ of MS with natural-number parameters](ms1-formulas.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 2.2, p. 267 (the duals $A$ and the set constant $\bot$), and Section 3, proof of Theorem 3.1, pp. 272–273 (tile types, the formulas $\chi_{i,j}$ and $\Gamma$, and the conjunction with $\neg(\chi_{0,0} \sqsubseteq \bot)$).
