# Goal-state reachability is undecidable for quantum observable MDPs

**Theorem (Barry, Barry and Aaronson).** No algorithm decides, for every finite description of
a goal QOMDP, whether some stationary policy reaches its goal with probability one within a finite
number of steps. In symbols, starting from $\rho_0$, the predicate on the input is

$$
\exists\,\pi\;\exists\,n\in\mathbb{Z}_{\ge 0}:\qquad \Pr_\pi(\rho_n=\rho_g)=1.
$$

The input specifies a finite-dimensional system, finitely many actions with their observation-indexed
Kraus matrices, the initial density matrix $\rho_0$ and an absorbing density matrix $\rho_g$.
The policy $\pi$ chooses an action from the current density matrix, tracked using the observed
history. The integer $n$ must work for all branches of positive probability; convergence of the
goal probability to one is not the criterion.

**Input convention.** The paper gives a reduction, not a bit encoding. Use exact matrix data,
including both states, in a representation that permits the construction in Definition 5 on
rational Kraus inputs. For concreteness take complex algebraic entries, each specified by its
minimal polynomial over $\mathbb Q$ and an approximation isolating the intended root. This is
an encoding convention, not a claim that the construction uses only rational entries.

## Depends on

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)
- [An impossible outcome sequence characterizes certain goal reachability](qmop-reduction.md)
- [Decidability transfers along mapping reductions](../../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), Definition 2, §IV.A, Theorem 2, Definition 5 and Theorem 10, especially pp. 6 and 10.
- J. Eisert, M. P. Müller and C. Gogolin, *Quantum measurement occurrence is undecidable*, Physical Review Letters **108**, 260501 (2012), [arXiv:1111.3965v3](https://arxiv.org/abs/1111.3965v3), p. 2, definition of QMOP and Theorem 1 (the rational input problem).
- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, *Solvability of Matrix-Exponential Equations*, LICS 2016, [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §2.1 (representation of algebraic numbers only).
