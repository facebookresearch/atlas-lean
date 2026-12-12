# Universal dominance of Solomonoff's prior

**Theorem.** For every lower semicomputable semimeasure $\nu$ on $\mathcal X^*$ there is a constant $c > 0$ such that [Solomonoff's prior](solomonoff-s-prior-and-the-measure-mixture.md) satisfies $M(x) \ge c\,\nu(x)$ for all $x \in \mathcal X^*$.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)

## Sources

- J. Leike and M. Hutter, "On the computability of Solomonoff induction and knowledge-seeking", in *Algorithmic Learning Theory (ALT 2015)*, Lecture Notes in Computer Science 9355, pp. 364–378, Springer, 2015, doi:10.1007/978-3-319-24486-0_24; numbering of the version arXiv:1507.04124v1: Section 4 ("Equivalently to (2), the Solomonoff prior $M$ can be defined as a mixture over all lower semicomputable semimeasures using a lower semicomputable universal prior [21]."), from which dominance follows with $c$ the prior weight of $\nu$; Section 3 ("universal dominance") and the proof of Theorem 6 ("Since we assume $M(x_{<2k} \mid x_{<2k-1})$ to be lower semicomputable, $\nu$ is lower semicomputable. Therefore there is a constant $c > 0$ such that $M(x) \ge c\nu(x)$ for all $x \in \mathcal X^*$.").
- T. Lattimore, M. Hutter and V. Gavane, "Universal prediction of selected bits", in *Algorithmic Learning Theory (ALT 2011)*, Lecture Notes in Computer Science 6925, pp. 262–276, Springer, 2011; read in the version arXiv:1107.5531v1, <https://arxiv.org/abs/1107.5531v1>: Theorem 8 (5) ("If $\mu$ is an enumerable semi-measure, then $M(y) \overset{\times}{\ge} \mu(y)$", with "Proofs for all can be found in [LV08]."), and Theorem 6 ($M_{U_M}(y) > c_L M_L(y)$ for every monotone machine $L$) and the remark after Definition 5 that every enumerable semimeasure is $\lambda_L$ for some monotone machine $L$, both over the binary alphabet and referred to [LV08] for proofs.
- M. Li and P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*, 3rd edition, Springer (2008), Chapter 4.5; cited by Lattimore, Hutter and Gavane as [LV08] and by Leike and Hutter as [11]; not read.
