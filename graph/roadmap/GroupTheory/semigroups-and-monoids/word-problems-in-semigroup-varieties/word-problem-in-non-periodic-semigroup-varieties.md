# Word problems of semigroups finitely presented inside finitely based non-periodic varieties

For a finitely based non-periodic semigroup variety, every semigroup finitely presented inside it has decidable word problem exactly when its nil-semigroups are locally finite and it contains none of three small semigroups; in Zimin-word terms, $Z_{n+1}$ is not an isoterm for its identities.

**Theorem (Sapir; as stated by Margolis, Meakin and Sapir).** Let $\mathcal V$ be a non-periodic variety of semigroups defined by finitely many identities $u_i = v_i$ (see [semigroup varieties, isoterms and Zimin words](semigroup-varieties-isoterms-and-zimin-words.md)). The following are equivalent (Theorem 5.4 of the chapter):

1. every semigroup finitely presented inside $\mathcal V$ has decidable word problem;
2. every semigroup finitely presented inside $\mathcal V$ has decidable elementary theory;
3. every semigroup finitely presented inside $\mathcal V$ is faithfully representable by matrices over a field;
4. every nil-semigroup in $\mathcal V$ is locally finite, and $\mathcal V$ contains none of the semigroups $\overleftarrow P \times \overrightarrow P^1$, $\overleftarrow P^1 \times \overrightarrow P$ and $T$.

The chapter also lists residual finiteness and the Hopf property of every semigroup finitely presented inside $\mathcal V$ among the equivalent conditions.

**Zimin-word form.** Let $n$ bound the number of variables in the identities $u_i = v_i$. All nil-semigroups in $\mathcal V$ are locally finite iff some identity $u_i = v_i$ has a value $\phi(u_i) \ne \phi(v_i)$ with $\phi(u_i)$ a subword of $Z_{n+1}$ (Theorem 4.4 of the chapter), that is, iff $Z_{n+1}$ is not an isoterm for the set of identities. Since $\mathcal V$ contains $\mathbb N$, it contains one of the three semigroups iff it contains the corresponding variety $\mathcal M_1$, $\overrightarrow{\mathcal M_2}$ or $\overleftarrow{\mathcal M_2}$. So condition 4 reads: $\mathcal V$ contains none of $\mathcal M_1$, $\overrightarrow{\mathcal M_2}$, $\overleftarrow{\mathcal M_2}$, and $Z_{n+1}$ is not an isoterm for $\{u_i = v_i\}$. Sapir's survey states the theorem in this form (Theorem 4.3) for identities in at most $n$ variables but prints the last clause as "$Z_{n+1}$ is an isoterm"; the chapter's form shows that "is not an isoterm" is meant, which also matches the survey's proof of its Theorem 5.1 and the variety of commutative semigroups ($xy = yx$, $n = 2$: it contains none of the three semigroups, $Z_3$ is not an isoterm for $xy = yx$, and its finitely presented members have decidable word problem by a theorem of Mal'cev). When $\mathcal V$ is given by finitely many identities, condition 4 can be checked algorithmically. In particular, a finitely based non-periodic variety failing condition 4 contains a semigroup finitely presented inside it with undecidable word problem.

## Depends on


- [Semigroup varieties, isoterms and Zimin words](semigroup-varieties-isoterms-and-zimin-words.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Semigroup presentations and the word problem](../decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on


- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Equivalence of two-counter machine configurations](two-counter-configuration-equivalence.md)
- [Residual finiteness gives a decidable word problem for a finite relative presentation](residual-finiteness-decides-word-problem.md)

## Expansion

**Obstruction varieties.** Give the presentations of $S_1(M)$, $\overrightarrow{S_2}(M)$, and $\overleftarrow{S_2}(M)$ and identify their generated varieties with $\mathcal M_1$, $\overrightarrow{\mathcal M_2}$, and $\overleftarrow{\mathcal M_2}$, respectively (Sapir, Theorem 4.2). Show that if $\mathcal V$ contains the corresponding obstruction variety, the simulator belongs to $\mathcal V$ and is finitely presented inside it. Take the stop generator $q_0$ to be zero. Prove that a configuration word represents zero exactly when its [configuration is equivalent](two-counter-configuration-equivalence.md) to a configuration at label $0$, and that two configuration words representing nonzero elements are equal in the semigroup exactly when their configurations are equivalent. Distinct terminal configurations need not be equivalent: their words all represent zero. For a deterministic two-counter machine with undecidable halting problem, show that the initial word equals zero exactly when the machine halts (Sapir, Theorem 4.1).

**Isoterm case.** When $Z_{n+1}$ is an isoterm for the defining identities, give the separate Minsky-machine simulation, its finite presentation inside $\mathcal V$, and its reduction from halting to the word problem.

**Positive direction.** Derive faithful matrix representations from condition 4 to obtain condition 3. Show how these representations give the residual finiteness needed to apply the [word-problem criterion](residual-finiteness-decides-word-problem.md) for condition 1, and justify the elementary-theory decision procedure for condition 2. For the proofs underlying this classification, see Sapir's 1988 paper.

## Sources

- Mark Sapir, "Minsky Machines and Algorithmic Problems", in *Fields of Logic and Computation II*, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, doi:[10.1007/978-3-319-23534-9_17](https://doi.org/10.1007/978-3-319-23534-9_17); read in arXiv:1504.07736v1 ([arXiv](https://arxiv.org/abs/1504.07736v1)), whose numbering is used: Theorems 4.1–4.3 and the surrounding text of Section 4.
- Mark V. Sapir, "Algorithmic problems in varieties of semigroups", *Algebra and Logic* 27(4), 1988, pp. 275–292, doi:[10.1007/BF01978400](https://doi.org/10.1007/BF01978400) (cited beside the survey read; not read here).
- Stuart W. Margolis, John C. Meakin and Mark V. Sapir, "Algorithmic problems in groups, semigroups and inverse semigroups", in *Semigroups, Formal Languages and Groups* (J. Fountain, ed.), NATO ASI Series C 466, Springer, 1995, pp. 147–214, doi:[10.1007/978-94-011-0149-3_6](https://doi.org/10.1007/978-94-011-0149-3_6); read in the authors' copy at <https://u.cs.biu.ac.il/~margolis/papers/york.pdf>: Theorems 4.4 and 5.4 and the definitions before Theorem 5.4 in Section 5.
