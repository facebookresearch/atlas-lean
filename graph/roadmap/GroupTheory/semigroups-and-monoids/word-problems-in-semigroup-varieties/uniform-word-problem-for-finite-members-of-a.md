# Which finitely based semigroup varieties have decidable uniform word problem for their finite members

For a semigroup variety defined by finitely many identities in n variables, the uniform word problem for its finite members is decidable exactly when the Zimin word with n+1 letters is not an isoterm for the identities and the variety is periodic or avoids three explicit small semigroups.

**Theorem (Sapir).** Let $\Sigma$ be a finite set of identities in $n$ variables defining a variety $\mathcal V$ of semigroups, and let $\mathcal V_{\mathrm{fin}}$ be the class of finite semigroups in $\mathcal V$ (see [semigroup varieties, isoterms and Zimin words](semigroup-varieties-isoterms-and-zimin-words.md)). The following are equivalent:

1. the uniform word problem for $\mathcal V_{\mathrm{fin}}$ is decidable;
2. the Zimin word $Z_{n+1}$ is not an isoterm for $\Sigma$, and either $\mathcal V$ is periodic, or $\mathcal V$ contains none of the semigroups $T$, $\overrightarrow P^1 \times \overleftarrow P$ and $\overrightarrow P \times \overleftarrow P^1$.

In all other cases the uniform word problem for $\mathcal V_{\mathrm{fin}}$ is undecidable; for the variety of all semigroups this is [Gurevich's theorem](../algorithmic-problems-for-finite-semigroups/uniform-word-problem-for-finite-semigroups.md).

## Depends on

- [Semigroup varieties, isoterms and Zimin words](semigroup-varieties-isoterms-and-zimin-words.md)
- [Semigroup presentations and the word problem](../decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Word problems of semigroups finitely presented inside finitely based non-periodic varieties](word-problem-in-non-periodic-semigroup-varieties.md)
- [Effective enumeration of finite semigroups in the periodic case](effective-enumeration-in-the-periodic-case.md)
- [Finite-quotient test for semigroup quasi-identities](finite-quotient-test-for-semigroup-quasi-identities.md)

## Expansion

For decidability, the periodic case uses [effective enumeration of finite semigroups](effective-enumeration-in-the-periodic-case.md). The non-periodic case uses matrix representability and residual finiteness, then applies the [finite-quotient test for semigroup quasi-identities](finite-quotient-test-for-semigroup-quasi-identities.md) to reduce each query to a word equality in the relatively presented semigroup. The remaining steps are the machine simulations and recursive inseparability argument, including the construction of isoterm counter words; the restricted Burnside argument using Zelmanov's theorem and semigroup Burnside results; and Mal'cev's residual finiteness theorem for finitely generated linear semigroups.

## Sources

- Mark Sapir, "Minsky Machines and Algorithmic Problems", in *Fields of Logic and Computation II*, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, doi:[10.1007/978-3-319-23534-9_17](https://doi.org/10.1007/978-3-319-23534-9_17); read in arXiv:1504.07736v1 ([arXiv](https://arxiv.org/abs/1504.07736v1)), whose numbering is used: Theorem 5.1 and its proof in Section 5.
- Stuart W. Margolis, John C. Meakin and Mark V. Sapir, "Algorithmic problems in groups, semigroups and inverse semigroups", in *Semigroups, Formal Languages and Groups* (J. Fountain, ed.), NATO ASI Series C 466, Springer, 1995, pp. 147–214, doi:[10.1007/978-94-011-0149-3_6](https://doi.org/10.1007/978-94-011-0149-3_6); read in the authors' copy at <https://u.cs.biu.ac.il/~margolis/papers/york.pdf>: Theorem 4.4 (local finiteness of nil-semigroups and Zimin words).
- Mark V. Sapir, "The restricted Burnside problem for varieties of semigroups", *Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya* 55(3), 1991, pp. 670–679, translated in *Mathematics of the USSR-Izvestiya* 38(3), 1992, pp. 659–667 (cited in the survey's proof of Theorem 5.1; not read here).
- Mark V. Sapir, "Weak word problem for finite semigroups", in *Monoids and Semigroups with Applications* (Berkeley, 1989), World Scientific, 1991, pp. 206–219 (cited beside the survey read; not read here).
