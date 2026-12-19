# Nonemptiness of Minsky counter automata is Σ⁰₁-complete over finite words and Σ¹₁-complete over infinite words

**Theorem (Demri and Lazić, Theorem 2.9(a)).** Under the standard effective coding of [Minsky counter automata](minsky-counter-automata.md) into $\mathbb N$:

1. Over finite words, the nonemptiness problem for Minsky counter automata is $\Sigma^0_1$-complete: it belongs to [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and every predicate in $\Sigma^0_1$ [many-one reduces](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to it.
2. Over infinite words, the nonemptiness problem for Minsky counter automata is [$\Sigma^1_1$-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it belongs to $\Sigma^1_1$, and every predicate in $\Sigma^1_1$ many-one reduces to it.
3. Both hardness results persist even when the input automaton uses a one-letter alphabet, has no $\varepsilon$-moves, and has only two counters. In the finite-word case, hardness further persists under a deterministic transition format in which every location has either exactly one outgoing edge performing an increment, or exactly two outgoing edges targeting the same counter, one performing a decrement and the other testing for zero.

## Remarks

The source's claims beyond the statement above. Theorem 2.9(b) treats the variant with spontaneous upward counter faults (incrementing counter automata, in which any counter can gain an arbitrary nonnegative error between steps): its finite-word nonemptiness problem is decidable yet beyond primitive recursive, whereas its infinite-word nonemptiness problem is $\Pi^0_1$-complete (Section 2.6, Theorem 2.9(b), pp. 12–14).

## Depends on

- [Minsky counter automata](minsky-counter-automata.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [A predicate is recognizable iff it many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.6, Theorem 2.9(a) and its proof (pp. 12–13).
- M. Minsky, *Computation, Finite and Infinite Machines*, Prentice Hall, 1967 (not read; unverified), cited by Demri and Lazić (p. 12) for the finitary part.
- R. Alur and T. A. Henzinger, "A really temporal logic", *Journal of the ACM* 41(1):181–204, 1994, Lemma 8 (not read; unverified), cited by Demri and Lazić (p. 12) for the infinitary part.
