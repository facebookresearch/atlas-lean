# The Post correspondence problem reduces to realizability of HyperQPTL with a propositional ∀∃ prefix and one universal trace quantifier

**Lemma (Finkbeiner, Hahn, Hofmann and Tentrup).** Fix a finite alphabet $\Sigma$, and code the finite lists of dominoes over $\Sigma$ and the HyperQPTL formulas by natural numbers through codings computable in both directions. There is a function, computed by a [multi-stack machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) on these codes, that sends every instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) over $\Sigma$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), that is, two lists $\alpha_1, \ldots, \alpha_n$ and $\beta_1, \ldots, \beta_n$ of nonempty words over $\Sigma$, to a [HyperQPTL](hyperqptl.md) formula

$$
\forall q_i.\,\forall \vec q.\,\exists p_i.\,\exists \vec p.\,\forall \pi.\,\psi
$$

over a single input proposition $i$ and the outputs $O = (\Sigma \cup \dot\Sigma \cup \{\#\})^2$, such that the instance has a solution, an index sequence $i_1, \ldots, i_K$ with $K \ge 1$ and $\alpha_{i_1} \cdots \alpha_{i_K} = \beta_{i_1} \cdots \beta_{i_K}$, exactly when the formula is [realizable](realizability-of-hyperqptl-formulas.md). Here $\dot\Sigma$ holds a dotted copy $\dot a$ of each letter $a \in \Sigma$, and $\#$ is a new symbol in neither $\Sigma$ nor $\dot\Sigma$. The propositions $q_i$ and $p_i$ stand for the input $i$ on a universally and on an existentially chosen trace, and the sequences $\vec q$ and $\vec p$ contain one proposition for each output.

## Depends on

- [HyperQPTL](hyperqptl.md)
- [Realizability of HyperQPTL formulas](realizability-of-hyperqptl-formulas.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Deleting dominoes on successive input branches](deleting-dominoes-on-successive-input-branches.md)
- [Testing a pair of proposed strategy traces](testing-a-pair-of-proposed-strategy-traces.md)

## Expansion

Apply the proposed-trace test to the domino deletion relation. This construction keeps the dotted outputs in the alphabet but needs only undotted letters and padding on the compared suffixes. Check the timing and the use of dots in Figure 6 before identifying this variant with the published construction.

A good expansion adds pages for the parts of the formula built in the proof of Theorem 4 (Section 4.2, pp. 16–18, Figure 6): the conjuncts that make the quantified propositions describe traces of the strategy; the selection of the relevant traces and of the successor of a relevant trace; the requirement that the trace on which the input always holds spells a solution; the formula on encoded dominoes and their removal, which the source takes from Finkbeiner and Hahn's construction for [satisfiability of ∀∃ HyperLTL](../satisfiability-of-hyperltl-and-hyperctl-star/satisfiability-of-forall-exists-hyperltl.md); and the correctness of the whole encoding.

## Sources

- B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, *Realizing ω-regular hyperproperties*, in *Computer Aided Verification (CAV 2020)*, Lecture Notes in Computer Science 12225, Springer, 2020, pp. 40–63, doi:10.1007/978-3-030-53291-8_4 (not read; unverified); arXiv:2101.07161v1, §4.2, proof of Theorem 4, pp. 16–18, Figure 6 on p. 17.
