# The reduction formula of a domino system

Let $\mathcal{D} = (T, H, V)$ be a domino system, an instance of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a finite set $T$ of tile types with horizontal and vertical matching relations $H, V \subseteq T \times T$. The page assumes that $T$ is given with a listing $t_1, \dots, t_k$ of its elements, and takes the variables $a = p_1$, $b = p_2$, $c = p_3$, $\mathrm{wall} = p_4$, $\mathrm{floor} = p_5$ and $p_{t_i} = p_{5+i}$ for $1 \leq i \leq k$ of the language $\mathcal{L}_{\mathrm{RCC8}}$ of the [modal logics of topological relations](../modal-logics-of-topological-relations.md). The conjunctions and disjunctions over pairs of tile types below are taken in the lexicographic order of this listing; an empty conjunction is $\top$ and an empty disjunction is $\bot$.

Write $\langle \mathrm{r} \rangle \psi$ for $\neg [\mathrm{r}] \neg \psi$, use $\vee$, $\rightarrow$, $\top$ and $\bot$ as the usual abbreviations, and let $\Box_u \psi$ be $\psi \wedge \bigwedge_{\mathrm{r} \neq \mathrm{eq}} [\mathrm{r}] \psi$, with the conjunction over the seven relations other than $\mathrm{eq}$ in the order $\mathrm{dc}$, $\mathrm{ec}$, $\mathrm{po}$, $\mathrm{tpp}$, $\mathrm{ntpp}$, $\mathrm{tppi}$, $\mathrm{ntppi}$. Let

$$
\begin{aligned}
\Diamond^{+} \psi &= \langle \mathrm{tpp} \rangle (a \wedge \neg b \wedge \langle \mathrm{tpp} \rangle (a \wedge b \wedge \psi)), &
\Diamond^{-} \psi &= \langle \mathrm{tppi} \rangle (a \wedge \neg b \wedge \langle \mathrm{tppi} \rangle (a \wedge b \wedge \psi)), \\
\Diamond^{R} \psi &= \langle \mathrm{tpp} \rangle (c \wedge \langle \mathrm{tpp} \rangle (a \wedge b \wedge \psi)), &
\Diamond^{L} \psi &= \langle \mathrm{tppi} \rangle (c \wedge \langle \mathrm{tppi} \rangle (a \wedge b \wedge \psi)), \\
\Diamond^{U} \psi &= \Diamond^{R} \Diamond^{+} \psi, &
\Diamond^{D} \psi &= \Diamond^{-} \Diamond^{L} \psi.
\end{aligned}
$$

The *reduction formula* of $\mathcal{D}$ is

$$
\varphi_{\mathcal{D}} = a \wedge b \wedge \mathrm{wall} \wedge \mathrm{floor} \wedge [\mathrm{ntppi}] \neg a \wedge \Box_u \chi,
$$

where $\chi$ is the conjunction, in this order, of the following seventeen formulas, numbered as in the source:

$$
\begin{aligned}
&(5.1) && a \rightarrow ([\mathrm{dc}] \neg a \wedge [\mathrm{ec}] \neg a \wedge [\mathrm{po}] \neg a), \\
&(5.2) && a \wedge b \rightarrow \langle \mathrm{tpp} \rangle (a \wedge \neg b), \\
&(5.3) && a \wedge \neg b \rightarrow \langle \mathrm{tpp} \rangle (a \wedge b), \\
&(5.4) && a \wedge \neg b \rightarrow [\mathrm{tpp}] (a \rightarrow b), \\
&(5.5) && a \wedge b \rightarrow [\mathrm{tpp}] (a \rightarrow \neg b), \\
&(5.6) && a \wedge b \rightarrow \langle \mathrm{tpp} \rangle c, \\
&(5.7) && c \rightarrow \langle \mathrm{tpp} \rangle (a \wedge b), \\
&(5.8) && c \rightarrow ([\mathrm{dc}] \neg c \wedge [\mathrm{ec}] \neg c \wedge [\mathrm{po}] \neg c \wedge [\mathrm{tpp}] \neg c \wedge [\mathrm{tppi}] \neg c), \\
&(5.9) && (\mathrm{floor} \wedge \mathrm{wall}) \rightarrow [\mathrm{ntppi}] \neg a, \\
&(5.10) && \mathrm{wall} \rightarrow \Diamond^{+} \mathrm{floor}, \\
&(5.11) && \mathrm{wall} \rightarrow \Diamond^{U} \mathrm{wall}, \\
&(5.12) && [\mathrm{ntppi}] \neg a \vee (\mathrm{wall} \rightarrow \Diamond^{D} \mathrm{wall}), \\
&(5.13) && a \wedge b \rightarrow \Diamond^{R} \neg \mathrm{wall}, \\
&(5.14) && (a \wedge b \wedge \neg \mathrm{wall}) \rightarrow \Diamond^{L} \top, \\
&(5.15) && \textstyle\bigwedge_{t, t' \in T,\ t \neq t'} \neg (p_t \wedge p_{t'}), \\
&(5.16) && a \wedge b \rightarrow \textstyle\bigvee_{(t, t') \in H} (p_t \wedge \Diamond^{R} p_{t'}), \\
&(5.17) && a \wedge b \rightarrow \textstyle\bigvee_{(t, t') \in V} (p_t \wedge \Diamond^{U} p_{t'}).
\end{aligned}
$$

## Remarks

The source defines: "Now let $\mathcal{D} = (T, H, V)$ be a domino system. For constructing $\varphi_{\mathcal{D}}$, we use the following variables: for each tile type $t \in T$, a variable $p_t$; variables $a$, $b$, and $c$ that are used to mark important regions; variables $\mathsf{wall}$ and $\mathsf{floor}$ that are used to identify regions corresponding to positions from the sets $\{0\} \times \mathbb{N}$ (the wall) and $\mathbb{N} \times \{0\}$ (the floor), respectively. The reduction formula $\varphi_{\mathcal{D}}$ is defined as $a \wedge b \wedge \mathsf{wall} \wedge \mathsf{floor} \wedge [\mathsf{ntppi}] \neg a \wedge \Box_u \chi$, where $\chi$ is the conjunction of a number of formulas." (p. 14), lists (5.1) to (5.17) on pp. 14–15, and defines $\Diamond^{+}$, $\Diamond^{-}$, $\Diamond^{R}$, $\Diamond^{U}$ and $\Diamond^{L}$ as above (p. 15). For the universal box it notes that the difference modality "can be expressed as $\bigwedge_{\mathsf{r} \in \mathsf{RCC8} - \{\mathsf{eq}\}} [\mathsf{r}] \varphi$ since the relations are jointly exhaustive and mutually exclusive" and that "the useful universal box $\Box_u \varphi$ ... can be expressed as $\varphi \wedge \Box_d \varphi$." (p. 7), and it uses "the usual abbreviations: $\varphi \rightarrow \psi$ for $\neg \varphi \vee \psi$ and $\langle \mathsf{r} \rangle \varphi$ for $\neg [\mathsf{r}] \neg \varphi$." (p. 7). The source names the variables without fixing them; the page adds the choice of variables, the order of the conjunctions and disjunctions, and the reading of empty ones.

The page departs from the printed "$\Diamond^{D} \varphi = \Diamond^{L} \Diamond^{-} \varphi$." (p. 15) and writes $\Diamond^{D} \psi = \Diamond^{-} \Diamond^{L} \psi$, the order in which the source's proof of Lemma 8 goes down from the region of position $j$ through that of position $j - 1$: "Thus, the IH (Point 3) yields $r_{i-1} \uparrow r_j$. Hence, we can use $\mathfrak{M}, r_j \models \Diamond^{D} \mathsf{wall}$ to derive $\mathfrak{M}, r_{i-1} \models \mathsf{wall}$." (p. 18), where "we write $r_i \rightarrow r_j$ if $u_i = r_j$. Similarly, we write $r_i \uparrow r_j$ if $r_i \rightarrow r_{j-1}$." (p. 17).

The source writes (5.15) as a conjunction over "$t, t' \in T$" (p. 15) and uses it for "the unique $t \in T$ such that $\mathfrak{M}, r_n \models p_t$, where $\lambda(n) = (i, j)$. This is well-defined due to Formulas (5.15) and (5.16)." (p. 19); the page takes the conjunction over distinct $t$ and $t'$.

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 3, p. 7 (abbreviations and the universal box), Section 5, Definition 7, p. 13 (domino systems), and pp. 14–15 (the variables, the formula $\varphi_{\mathcal{D}}$, formulas (5.1) to (5.17) and the operators $\Diamond^{+}$, $\Diamond^{-}$, $\Diamond^{R}$, $\Diamond^{U}$, $\Diamond^{L}$ and $\Diamond^{D}$), with pp. 17–19 for the two readings above.
