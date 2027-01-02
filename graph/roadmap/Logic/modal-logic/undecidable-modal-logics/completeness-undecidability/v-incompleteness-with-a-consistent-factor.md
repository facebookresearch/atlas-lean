# Fusion with a consistent factor preserves 𝒱-incompleteness

Fix an integer $m\ge 3$. Put $S=\{1,\ldots,m-1\}$, $T=\{m\}$ and $I=S\cup T$. Let $\beta$ be a formula over $S$ and $\gamma$ a formula over $T$. Write $\mathbf K_J\oplus\Sigma$ for the least normal logic over $J$ containing the axioms in $\Sigma$.

Suppose $\mathbf K_S\oplus\{\beta\}$ is consistent (it does not contain $\bot$) and $\mathbf K_T\oplus\{\gamma\}$ is $\mathcal V$-incomplete. Then their fusion $\mathbf K_I\oplus\{\beta\land\gamma\}$ is $\mathcal V$-incomplete. Here $\mathcal V$ requires complete additivity of every operator of the signature in question, not lattice completeness of the Boolean algebra.

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Fusion of normal modal logics](fusion-of-normal-modal-logics.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)

## Proof depends on

- [A consistent logic adds no theorems in an independent signature](conservative-extension-by-fusion.md)
- [Modal validity in a Boolean algebra with operators](bao-validity.md)
- [Modal reduct of a Boolean algebra with operators](modal-reduct.md)
- [Complete additivity is preserved by modal reducts](v-bao-modal-reduct.md)

## Sources

- W. H. Holliday and T. Litak, [*Complete Additivity and Modal Incompleteness*](https://arxiv.org/abs/1809.07542v2), *The Review of Symbolic Logic* 12 (2019), 487–535, authors’ version of June 15, 2019, Definition 3.1, p. 11; condition (V) and Remark 3.4, p. 13; §6.2, pp. 26–27, especially the proofs of Corollaries 6.5–6.6. The statement uses only reflection of completeness to the $T$-factor when the $S$-factor is consistent.
- S. K. Thomason, [*Undecidability of the Completeness Problem of Modal Logic*](https://www.impan.pl/en/publishing-house/banach-center-publications/all/9/0/103528/undecidability-of-the-completeness-problem-of-modal-logic), *Banach Center Publications* 9 (1982), 341–345, Proposition, p. 342 (consistency hypothesis and conservativity), and proof of Theorem (b), p. 344 (signature split for Kripke completeness).
