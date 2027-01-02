# Containment of constant-free Datalog queries is undecidable on finite and on arbitrary structures

**Theorem.** Neither of the two [containment problems](constant-free-datalog-containment.md) for [constant-free Datalog queries](datalog-queries-on-arbitrary-structures.md) is decidable. An input gives a finite relational vocabulary $\sigma$ and two queries $q_1,q_2$ over $\sigma$ with the same output arity, possibly zero. The question is whether

$$
q_1(\mathcal A)\subseteq q_2(\mathcal A)
$$

for every $\sigma$-structure $\mathcal A$ in the chosen class. With the coding on the containment page, the set $C_{\mathrm{fin}}$ of yes-instance codes for finite structures is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is the set $C_{\mathrm{all}}$ for all structures.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 7.2 (p. 44), ten Cate and Segoufin distinguish the finite case cited there from the scope of its proof: they say the proof works on any class containing the representations of all finite strings under a suitable encoding.

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Containment of constant-free Datalog queries](constant-free-datalog-containment.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion of context-free languages is undecidable](../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-language-le.md)
- [From context-free grammar inclusion to constant-free Datalog containment](grammar-inclusion-to-datalog-containment.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. ten Cate and L. Segoufin, [*Unary negation*](https://arxiv.org/abs/1309.2069v2), Logical Methods in Computer Science 9(3:25), 2013, §2, p. 3 and proof of Theorem 7.2, p. 44. They use undecidability for both classes but do not specify Datalog syntax or an instance coding. The statement uses the variable-only syntax and the computation and coding conventions of the linked definitions.
- M. Y. Vardi, [*A Theory of Regular Queries*](https://www.cs.rice.edu/~vardi/papers/pods16.pdf), PODS 2016, §§2.2–2.3 (author PDF, p. 3): the variable-only formulation and the reduction from grammar containment.
