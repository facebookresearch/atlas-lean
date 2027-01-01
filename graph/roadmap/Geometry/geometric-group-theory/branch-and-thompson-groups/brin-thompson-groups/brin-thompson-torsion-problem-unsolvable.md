# The Brin–Thompson groups nV with n at least 2 have unsolvable torsion problem

For every $n \ge 2$ the finitely presented group $nV$, which has solvable word problem, has unsolvable torsion problem: no algorithm decides whether a given element has finite order.

For every integer $n \ge 2$ and every finite generating set of the Brin–Thompson group $nV$, there is no algorithm that decides, given a word in the generators and their inverses, whether it represents an element of finite order in $nV$ (Theorem 1.1 of the source). The groups $nV$ are finitely presented with solvable word problem, so they are concrete finitely presented groups with solvable word problem and unsolvable torsion problem; the existence of such groups was first shown, without an explicit example, by Arzhantseva, Lafont and Minasyan. Thompson's groups [$F$](../thompson-s-group-f/thompson-f.md), $T$ and $V = 1V$ have solvable torsion problem.

## Depends on

- [Brin–Thompson group nV](brin-thompson-group.md)
- [Solvable torsion problem](../../../../GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/order-and-power-problems/solvable-torsion-problem.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Solvable word problem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Complete reversible Turing machine](complete-reversible-turing-machine.md)
- [The successor map of a complete reversible machine is bijective](complete-reversible-transition-bijection.md)
- [The complete reversible machine encoding gives an element of 2V](machine-conjugacy-in-two-v.md)

## Expansion

The dimension reduction uses the embedding of $2V$ into $nV$ for every $n\ge 2$: replacing the generators of $2V$ by fixed words for their images transfers a hypothetical torsion algorithm in $nV$ to $2V$. For a complete reversible Turing machine $M$, the successor map $F$ is a bijection of its configuration space. Uniform periodicity means that $F^p$ is the identity on the entire space for some positive integer $p$. The undecidability of this property, with the finite machine (state set, tape alphabet and transition table) as input, is the Kari–Ollinger theorem, cited as Theorem 2.4 by Belk and Bleak.

With at least two tape symbols, the configuration encoding conjugates $F$ to an element $f_M$ of $2V$. With one tape symbol the configuration space is finite, so its bijective successor map is already uniformly periodic. To use the conjugacy in a decision procedure, one needs Proposition 4.3: from the same finite machine, construct two finite prefix-rectangle partitions and the matching between them that represent $f_M$, then compute a generator word using Proposition 3.4. Proposition 4.4 supplies the finite-order test equivalence: for every positive integer $p$, the power $f_M^p$ is the identity exactly when $F^p$ is the identity. Thus an algorithm for torsion in $2V$ would decide uniform periodicity.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), no. 5, 3157–3172, https://doi.org/10.1090/tran/6963; arXiv:1405.0982v1 (Theorem 1.1, with the Kari–Ollinger theorem as Theorem 2.4, of arXiv:1405.0982v1).
