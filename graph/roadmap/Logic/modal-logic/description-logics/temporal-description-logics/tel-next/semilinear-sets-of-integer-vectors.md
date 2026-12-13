# Linear and semilinear sets of integer vectors

A set $L \subseteq \mathbb Z^n$ is *linear* if

$$
L = \{ \vec b + k_1 \vec p_1 + \dots + k_l \vec p_l \mid k_1, \dots, k_l \in \mathbb N \}
$$

for some $l \ge 0$, some vector $\vec b \in \mathbb Z^n$, its *offset*, and some vectors $\vec p_1, \dots, \vec p_l \in \mathbb Z^n$, its *periods*. A set is *semilinear* if it is the union of finitely many linear sets.

## Remarks

The source states: "A set $\mathcal L \subseteq \mathbb Z^n$ is *linear* if $\mathcal L = \{\vec b + k_1\vec p_1 + \dots + k_l \vec p_l \mid k_1, \dots, k_l \in \mathbb N\}$ for some $\vec b \in \mathbb Z^n$, called *offset*, and $\vec p_1, \dots, \vec p_l \in \mathbb Z^n$, called *periods*. A *semilinear* set is a union of finitely many linear sets." (Section 2.1, p. 3). Its proof of Lemma A.4 counts the periods from zero: "The cases $l = 0$ or $l = 1$ are trivial." (Appendix A, p. 9).

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Query answering and ultimately periodic TBoxes", p. 3, and the proof of Lemma A.4, Appendix A, p. 9.
