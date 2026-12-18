# The bounded counter problem for nondeterministic counter machines is Σ⁰₁-complete

Whether the first counter of a nondeterministic machine with at least three counters exceeds a given bound in some computation is complete for the recursively enumerable sets.

An *$n$-counter machine* runs a program, a finite list of instructions with labels $\ell_0, \ell_1, \ldots$, on $n$ counters $v_0, \ldots, v_{n-1}$ over $\mathbb N$. An instruction is $\mathtt{halt}$, $\mathtt{inc}\ v_k$, $\mathtt{dec}\ v_k$, or the conditional branch $\mathtt{if}\ v_k > 0\ \mathtt{goto}\ \ell_i, \ell_j$, which jumps to $\ell_i$ or to $\ell_j$, nondeterministically, when $v_k$ is nonzero, and otherwise goes to the next instruction; decrementing a counter with value zero is undefined. Computations start at $\ell_0$ with all counters zero; the instruction $\mathtt{halt}$ occurs exactly once. For each fixed $n \ge 3$, the *bounded counter problem* asks, given such a machine and a nonnegative bound $\beta$, whether $v_0$ exceeds $\beta$ in some computation.

**Theorem (Furia and Spoletini).** The bounded counter problem is [$\Sigma^0_1$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)-complete under computable many-one reductions: it is [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), and the halting problem of counter machines reduces to it.

## Depends on

- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof sketch

For hardness, add to a machine $M$ a fresh counter $v_0$, not used by the renamed instructions, and replace the halting instruction by $\mathtt{inc}\ v_0$ followed by $\mathtt{halt}$: some computation of $M$ halts iff $v_0$ exceeds $0$ in some computation of the new machine. The starting halting instance can use two counters. With a third fresh one, the reduction therefore works for any fixed $n \ge 3$ (leave additional counters unused). To obtain hardness even at any fixed nonnegative $\beta$, perform $\beta+1$ increments rather than one. For membership, enumerate the finitely branching computation tree by increasing depth and accept when a configuration with $v_0>\beta$ is found.

## Sources

- C. A. Furia and P. Spoletini, “Bounded Variability of Metric Temporal Logic”, [authors’ technical report](https://bugcounting.net/pubs/BoundedVarMTL-TR13.pdf), Definition 3 and Theorem 4, bounded-counter clause and proof.
- C. A. Furia and P. Spoletini, “Bounded variability of metric temporal logic”, *Annals of Mathematics and Artificial Intelligence* 80 (2017), pp. 283–316, [doi:10.1007/s10472-016-9532-8](https://doi.org/10.1007/s10472-016-9532-8), Definition 17 and the bounded-counter clause of Theorem 18; the published proof states the $n\ge 3$ scope explicitly.
