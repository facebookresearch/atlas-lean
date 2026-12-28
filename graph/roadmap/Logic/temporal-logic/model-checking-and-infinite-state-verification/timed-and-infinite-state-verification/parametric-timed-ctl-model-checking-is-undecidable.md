# Model checking parametric timed CTL over one-clock parametric timed automata is undecidable

When parameters may occur both in a discrete-time timed automaton with one parametric clock and in the timed CTL formula, and the formula may use equality constraints, no algorithm decides the model checking problem.

Parametric timed automata with one clock, their configurations, the PTCTL formulas and the model checking problem are those of
[Discrete-time parametric timed automata with one clock, and parametric timed CTL](parametric-timed-automata-with-one-clock-and-ptctl.md).

Presburger arithmetic with divisibility is the [complete theory](../../../first-order-logic/theory-of-structure.md) of the structure
$(\mathbb{N}; +, <, \mid)$, the set of the first-order sentences that are true in it.

**Theorem (Bruyère and Raskin).** For every sentence $\Phi$ of Presburger arithmetic with divisibility one can construct a parametric timed automaton $\mathsf A$ with one parametric clock, a configuration $(q,x_0)$ and a PTCTL formula $f$ such that $\Phi$ is true if and only if $(q,x_0)\models f$. Consequently, the model checking problem for PTCTL over discrete-time parametric timed automata with one parametric clock is undecidable.

## Depends on

- [Discrete-time parametric timed automata with one clock, and parametric timed CTL](parametric-timed-automata-with-one-clock-and-ptctl.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multiplication is definable from addition and divisibility](../../../model-theory/undecidable-theories/expansions-of-presburger-arithmetic/natural-numbers-with-addition-and-divisibility.md)
- [One-clock parametric timed automata express divisibility of parameters](divisibility-of-parameters-by-one-clock-reachability.md)

## Remarks

The source's claims beyond the statement above.

- The formulas produced use only the subscript $=$ in the timed until operators, and equality is what causes undecidability: for the fragment F-PTCTL, which forbids $=$ in the subscripts of both $\mathsf{EU}$ and $\mathsf{AU}$ and also forbids $>$ and $\ge$ in the subscripts of $\mathsf{AU}$ (Definition 3.1), the source shows that model checking and parameter synthesis are decidable (Corollaries 3.11 and 3.12). A footnote to Definition 3.1 records that the decidability proof given in the preliminary version for the larger fragment that also allows $\mathsf{AU}_{>\alpha}$ and $\mathsf{AU}_{\ge\alpha}$ contains a mistake.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", *Logical Methods in Computer Science* 3(1), paper 7, 2007, doi:[10.2168/LMCS-3(1:7)2007](https://doi.org/10.2168/LMCS-3(1:7)2007); read in arXiv:cs/0701138v2 ([arXiv](https://arxiv.org/abs/cs/0701138v2)): Definitions 2.2 to 2.5 (parametric timed automata and PTCTL) in Section 2, and the normal form (3.1), Theorem 3.2 with its proof, Corollary 3.3, Remark 3.4 (equality), Definition 3.1 (the fragment F-PTCTL) with its footnote, and Corollaries 3.11 (model checking) and 3.12 (parameter synthesis) in Section 3.
