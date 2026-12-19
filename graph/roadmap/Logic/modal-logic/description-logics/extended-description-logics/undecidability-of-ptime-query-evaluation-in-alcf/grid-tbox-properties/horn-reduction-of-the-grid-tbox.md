# The Horn reduction of the grid TBox and its ABox closure

Let $\mathfrak P$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance, $\mathcal T_{\mathfrak P}$ its [grid TBox](../grid-tbox-of-a-tiling-problem.md) and $\Sigma_g$ the signature defined there.

- For a $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) $\mathcal A$, let $\mathcal A^\dagger$ be the ABox obtained from $\mathcal A$ by exhaustively applying the following three rules:
  1. add $I_x(a)$ whenever there exists $b \in \mathsf{Ind}(\mathcal A)$ with $x(a, b) \in \mathcal A$ and $\hat x(b, a) \in \mathcal A$;
  2. add $I_y(a)$ whenever there exists $b \in \mathsf{Ind}(\mathcal A)$ with $y(a, b) \in \mathcal A$ and $\hat y(b, a) \in \mathcal A$;
  3. add $C(a)$ whenever there exist $a_1, a_2, b \in \mathsf{Ind}(\mathcal A)$ with $x(a, a_1), y(a, a_2), y(a_1, b), x(a_2, b) \in \mathcal A$.
- Let $\mathcal T_{\mathfrak P}^\dagger$ be the [$\mathcal{ALCF}$-TBox](../tboxes-of-alc-alci-alcf-and-alcfi.md) obtained from $\mathcal T_{\mathfrak P}$ by removing all concept inclusions of the three schemas involving the concepts $B_x$, $B_y$ and $B_c$, namely $B_x \sqcap \exists x.\exists \hat x.B_x \sqsubseteq I_x$, $B_y \sqcap \exists y.\exists \hat y.B_y \sqsubseteq I_y$ and $\exists x.\exists y.B_c \sqcap \exists y.\exists x.B_c \sqsubseteq C$.

## Remarks

The source's claims beyond the statement above. The source states that $\mathcal T_{\mathfrak P}^\dagger$ is (equivalent to) a Horn-$\mathcal{ALCF}$ TBox and observes that $\mathcal T_{\mathfrak P}$ without these three schemas of CIs enjoys PTime CQ-evaluation (Section 7, p. 38).

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)

## Proof depends on

None.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (rules (a)–(c), $\mathcal A^\dagger$ and $\mathcal T_{\mathfrak P}^\dagger$ in the proof of Lemma 7.1 (2)).
