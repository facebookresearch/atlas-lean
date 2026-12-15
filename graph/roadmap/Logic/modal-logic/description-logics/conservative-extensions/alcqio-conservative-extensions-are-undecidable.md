# Conservative extensions in ALCQIO are undecidable

Given ALCQIO TBoxes $\mathcal T_1$ and $\mathcal T_2$ and a signature $\Gamma \subseteq \mathrm{sig}(\mathcal T_1)$, it is undecidable whether $\mathcal T_1 \cup \mathcal T_2$ is a [$\Gamma$-conservative extension](deductive-conservative-extensions.md) of $\mathcal T_1$. This holds even when $\Gamma = \mathrm{sig}(\mathcal T_1)$ and the only number restrictions allowed, besides the ordinary ALC constructors, inverse roles and nominals, are of the form $(\leq 1\;r\;\top)$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Deductive conservative extensions in ALCQIO](deductive-conservative-extensions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The bordered finite-rectangle domino problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md)
- [Finite-rectangle domino tiling reduces to ALCQIO non-conservativity](domino-tiling-reduces-to-nonconservativity.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2, Definition 1, p. 454 (instances and decision question); §4, Theorem 17 and the remark following it, p. 458 (undecidability and restricted case).
