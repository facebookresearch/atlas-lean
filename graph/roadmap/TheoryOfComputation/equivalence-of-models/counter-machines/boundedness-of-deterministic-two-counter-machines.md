# Boundedness of deterministic two-counter machines is Σ⁰₁-complete

A *deterministic two-counter machine* is a [two-register Minsky program](two-register-minsky-programs-and-reachability.md) $P$ with a start label $s_0$. Its run starts at the configuration $\langle s_0,0,0\rangle$ and goes on as long as the current label has an instruction; it *halts* if it reaches a label without an instruction. The machine is *bounded* if the values of the two registers in the run have a common upper bound. Machines are encoded by natural numbers in a fixed computable way.

1. A machine is bounded if and only if only finitely many configurations occur in its run, which holds if and only if the run halts or is eventually periodic.
2. The set of bounded machines is recursively enumerable, that is, in the class $\Sigma_1$, and every recursively enumerable predicate is many-one reducible to it. So boundedness is undecidable, and the set of unbounded machines is not recursively enumerable.
3. The second item remains true if only machines are considered whose runs never halt. Such a machine is bounded if and only if its run is eventually periodic.
4. There is a computable map which sends each $n\in\mathbb N$ to a machine whose run halts if the partial recursive function with code number $n$ halts on input $0$, and is unbounded if not.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Every partial recursive function is URM-computable](../partrec-to-urm.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../../turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Recognizability transfers down many-one reductions](../../degrees-and-hierarchies/completeness-of-the-halting-set/of-many-one-reducible.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)

## Expansion

First compare the definitions with Section 2.3 of the paper of Chodil and Kučera. A good expansion then gives a page for the translation of register programs into programs with increments and combined tests and decrements, and one for the extra counter that counts the simulated steps.

## Related topics

- [Two-counter machines are universal](two-counter-machines-are-universal.md): the halting problem in place of boundedness.

## Sources

- M. Chodil and A. Kučera, *The general and finite satisfiability problems for PCTL are undecidable*, <https://arxiv.org/abs/2404.10648v1>, Section 2.3 and Proposition 6.1, for the boundedness problem and its completeness (not read; unverified). The form given here and its proof are derived here.
