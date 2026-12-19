# The grid TBox without lower- and left-border axioms, and ABox defects

Let $\mathfrak P$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](../grid-tbox-of-a-tiling-problem.md) and $\Sigma_g$ the signature defined there.

- Let $\mathcal T_{\mathfrak P}^-$ be the [$\mathcal{ALCF}$-TBox](../tboxes-of-alc-alci-alcf-and-alcfi.md) obtained from $\mathcal T_{\mathfrak P}$ by removing the five concept inclusions mentioning $D$ and $L$, namely $Y \sqcap T_{\mathsf{init}} \sqsubseteq D \sqcap L$, $D \sqsubseteq \forall \hat y.\bot$, $L \sqsubseteq \forall \hat x.\bot$, $D \sqsubseteq \forall x.D \sqcap \forall \hat x.D$ and $L \sqsubseteq \forall y.L \sqcap \forall \hat y.L$.
- Let $\mathcal A$ be a $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md). Write $\hat r$ for $\hat x$ when $r = x$ and for $\hat y$ when $r = y$.
  - For $r \in \{x, y\}$, an individual $a \in \mathsf{Ind}(\mathcal A)$ is an *$r$-defect* if there exists $b \in \mathsf{Ind}(\mathcal A)$ such that $r(a, b) \in \mathcal A$ and $\hat r(b, a) \notin \mathcal A$.
  - An individual $a \in \mathsf{Ind}(\mathcal A)$ is an *inv-defect* if it is an $x$-defect or a $y$-defect.
  - An individual $a \in \mathsf{Ind}(\mathcal A)$ is a *cl-defect* if there exist $b, c, d, e \in \mathsf{Ind}(\mathcal A)$ with $x(a, b), y(a, c), y(b, d), x(c, e) \in \mathcal A$ and $d \neq e$ such that $a$ is not an inv-defect, $b$ is not a $y$-defect and $c$ is not an $x$-defect.

## Remarks

The source's claims beyond the statement above. The printed TBox of Baader, Bienvenu, Lutz and Wolter (Section 4, p. 19) and Lutz and Wolter (Section 7, p. 37) differs from the adapted [grid TBox](../grid-tbox-of-a-tiling-problem.md) $\mathcal T_{\mathfrak P}$ (and hence from $\mathcal T_{\mathfrak P}^-$ defined above) in two respects: Baader, Bienvenu, Lutz and Wolter use role names $x^-$ and $y^-$ in place of $\hat x$ and $\hat y$, and both printed sources instantiate all three grid-propagation CIs (upper border, right border, and interior) over triples $(T_i, T_j, T_\ell)$ satisfying both $(T_i, T_j) \in H$ and $(T_i, T_\ell) \in V$, whereas the adapted TBox instantiates the upper-border CI $\exists x.(U \sqcap Y \sqcap T_j) \sqcap I_x \sqcap T_i \sqsubseteq U \sqcap Y$ for every horizontal pair $(T_i, T_j) \in H$ and the right-border CI $\exists y.(R \sqcap Y \sqcap T_\ell) \sqcap I_y \sqcap T_i \sqsubseteq R \sqcap Y$ for every vertical pair $(T_i, T_\ell) \in V$ (keeping the triple range only for the interior CI). Baader, Bienvenu, Lutz and Wolter prove that $\mathfrak P$ admits a tiling if and only if there is a $\Sigma_g$-ABox $\mathcal A$ consistent w.r.t. their TBox such that it entails $\exists v\, A(v)$ (Lemma 20, Section 4, p. 20, proved in Appendix B, pp. 44–48), concluding that CQ-predicate emptiness is undecidable in $\mathcal{ALCF}$ (Theorem 19, Section 4, p. 18).

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)

## Proof depends on

None.

## Sources

- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Section 4, pp. 18–20 (Theorem 19, the TBox without $D$ and $L$, and Lemma 20) and Appendix B, p. 45 ($r$-defects, inv-defects and cl-defects in the proof of Lemma 20).
- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 37 (identifying $\mathcal T_{\mathfrak P}$ without the last line of CIs with the TBox of Baader, Bienvenu, Lutz and Wolter, with $\hat x$ and $\hat y$ for $x^-$ and $y^-$).
