# Recurrence reflection and analytic hardness for the saturated instruction set

Consider the two-counter programs and the [block compiler](a-block-compiler-from-partial-decrements-to-saturating-two-counter-code.md) $F$ from partial to saturating decrements. A run starts at label $1$ with both counters zero and follows the instructions of the program. It is *recurring* if it is infinite and visits label $1$ infinitely often. Only the label matters on a return, not the counter values.

Let $P$ and $S$ be the sets of valid natural-number codes admitting a recurring run in the source and target languages, respectively. In the source a decrement is disabled at zero. In the target it saturates at zero, and a halt has no successor.

For every valid source program, expanding each step into its compiled block takes every infinite source run to an infinite target run. Conversely, keeping just the configurations at original labels in any infinite run of the compiled program gives an infinite source run. In either direction the successive entry times $t_j$ in the target satisfy

$$
t_0=0,\qquad t_{j+1}-t_j\in\{1,2\}\qquad(j\in\mathbb N).
$$

The target visits label $1$ exactly at those $t_j$ for which the source visits label $1$ at step $j$. In particular, for every $e\in\mathbb N$,

$$
e\in P\quad\Longleftrightarrow\quad F(e)\in S.
$$

The set $S$ is $\Sigma^1_1$-hard: every $\Sigma^1_1$ set of natural numbers many-one reduces to $S$ by a total computable function.

For example, a source decrement at label $1$ with both destinations equal to $1$ is disabled at the initial configuration. Neither that program nor its compilation admits an infinite run. In contrast, in a two-instruction program let label $1$ increment the first counter and go to $2$, and let label $2$ decrement it and go to $1$, with both choices equal at each instruction. The recurring run has period two, and its compilation has period three with repeating labels $1,2,3$.

## Depends on

- [A block compiler from partial decrements to saturating two-counter code](a-block-compiler-from-partial-decrements-to-saturating-two-counter-code.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md): hardness for partial decrements.
- [Many-one reducibility is transitive](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)

## Sources

The correspondence of recurring runs and the hardness result for saturating decrements are derived here.

- For the target machine, run, and recurrence conventions only: R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann, and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, LICS 2022, Article 56, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 2.5, p. 4 (not read; unverified).
