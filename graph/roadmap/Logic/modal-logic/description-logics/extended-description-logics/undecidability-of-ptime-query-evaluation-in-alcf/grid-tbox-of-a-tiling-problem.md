# The grid TBox of a finite rectangle tiling problem

Let $\mathfrak P = (\mathfrak T, H, V)$ be an instance of the [finite rectangle tiling problem](finite-rectangle-tiling-problem.md) with $\mathfrak T = \{T_1, \dots, T_p\}$. Regard the tile types as concept names, let $x$, $y$, $\hat x$ and $\hat y$ be role names, and let $\Sigma_g = \{T_1, \dots, T_p, x, y, \hat x, \hat y\}$. Let $A$, $C$, $D$, $I_x$, $I_y$, $L$, $R$, $U$, $Y$ and $Z_{e,i}$, for $e \in \{c, x, y\}$ and $i \in \{1, 2\}$, be further concept names, distinct from each other and from the tile types, and for $e \in \{c, x, y\}$ let $B_e$ range over the four concepts $L_1 \sqcap L_2$ with $L_i \in \{Z_{e,i}, \neg Z_{e,i}\}$. The *grid TBox* $\mathcal T_{\mathfrak P}$ is the [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) that consists of the functionality assertions $\mathrm{func}(x)$, $\mathrm{func}(y)$, $\mathrm{func}(\hat x)$ and $\mathrm{func}(\hat y)$ and of the following CIs: the second for all $(T_i, T_j) \in H$, the third for all $(T_i, T_\ell) \in V$, and the fourth for all tile types $T_i, T_j, T_\ell$ with $(T_i, T_j) \in H$ and $(T_i, T_\ell) \in V$.

$$
\begin{aligned}
T_{\mathsf{final}} &\sqsubseteq Y \sqcap U \sqcap R \\
\exists x.(U \sqcap Y \sqcap T_j) \sqcap I_x \sqcap T_i &\sqsubseteq U \sqcap Y \\
\exists y.(R \sqcap Y \sqcap T_\ell) \sqcap I_y \sqcap T_i &\sqsubseteq R \sqcap Y \\
\exists x.(T_j \sqcap Y \sqcap \exists y.Y) \sqcap \exists y.(T_\ell \sqcap Y \sqcap \exists x.Y) \sqcap I_x \sqcap I_y \sqcap C \sqcap T_i &\sqsubseteq Y \\
Y \sqcap T_{\mathsf{init}} &\sqsubseteq A \\
B_x \sqcap \exists x.\exists \hat x.B_x &\sqsubseteq I_x \\
B_y \sqcap \exists y.\exists \hat y.B_y &\sqsubseteq I_y \\
\exists x.\exists y.B_c \sqcap \exists y.\exists x.B_c &\sqsubseteq C \\
\textstyle\bigsqcup_{1 \le s < t \le p} (T_s \sqcap T_t) &\sqsubseteq \bot
\end{aligned}
$$

$$
U \sqsubseteq \forall y.\bot \qquad R \sqsubseteq \forall x.\bot \qquad U \sqsubseteq \forall x.U \qquad R \sqsubseteq \forall y.R
$$

$$
Y \sqcap T_{\mathsf{init}} \sqsubseteq D \sqcap L \qquad D \sqsubseteq \forall \hat y.\bot \qquad L \sqsubseteq \forall \hat x.\bot \qquad D \sqsubseteq \forall x.D \sqcap \forall \hat x.D \qquad L \sqsubseteq \forall y.L \sqcap \forall \hat y.L
$$

For $p = 1$ the disjunction in the last CI of the first display is empty, that is, $\bot$.

## Remarks

The source states: "Now let $\mathfrak P = (\mathfrak T, H, V)$ be a finite rectangle tiling problem with $\mathfrak T = \{T_1, \dots, T_p\}$. We regard the tile types in $\mathfrak T$ as concept names and set $\Sigma_g = \{T_1, \dots, T_p, x, y, \hat x, \hat y\}$, where $x$, $y$, $\hat x$, and $\hat y$ are functional role names. The TBox $\mathcal T_{\mathfrak P}$ is defined as the following set of CIs, where $(T_i, T_j, T_\ell)$ range over all triples from $\mathfrak T$ such that $(T_i, T_j) \in H$ and $(T_i, T_\ell) \in V$ and where for $e \in \{c, x, y\}$ the concept $B_e$ ranges over all conjunctions $L_1 \sqcap L_2$ with $L_i \in \{Z_{e,i}, \neg Z_{e,i}\}$, for concept names $Z_{e,i}$ ($i = 1, 2$)" (p. 37), followed by the CIs above, and "With the exception of the CIs in the last line, the TBox $\mathcal T_{\mathfrak P}$ has been defined and analyzed in [BBLW16]." (p. 37). The page reads "functional role names" as the four functionality assertions. It instantiates the second CI for every pair $(T_i, T_j) \in H$ and the third for every pair $(T_i, T_\ell) \in V$, where the source lets all three range over the triples with both pairs.

The source's claims beyond the statement above. "The role names $x$ and $y$ are used to represent horizontal and vertical adjacency of points in a rectangle. The role names $\hat x$ and $\hat y$ are used to simulate the inverses of $x$ and $y$." (p. 37), and "Because of the use of the concepts $B_e$, CQ evaluation w.r.t. $\mathcal T_{\mathfrak P}$ is coNP-hard: we leave it as an exercise to the reader to verify that $\mathcal T_{\mathfrak P}$ does not have the ABox disjunction property. $\mathcal T_{\mathfrak P}$ without the three CIs involving the concepts $B_e$, however, is (equivalent to) a Horn-$\mathcal{ALCF}$ TBox and thus enjoys PTime CQ-evaluation." (p. 38).

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, pp. 37–38 (the TBox $\mathcal T_{\mathfrak P}$ and its intended reading).
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866: Section 4, p. 19, the TBox of the proof of Theorem 19, with role names $x^-$ and $y^-$ for $\hat x$ and $\hat y$ and without the CIs of the last line.
