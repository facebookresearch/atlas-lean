# Halting on input 2 for Fractran programs

Given a finite Fractran program $F$, consider its run starting at the integer $2$: at each step, multiply the current integer by the first fraction in $F$ that gives an integer. The set of programs for which this run is finite is $\Sigma^0_1$-complete under computable many-one reductions. The input to the decision problem is the program alone, not a pair consisting of a program and an initial integer.

## Expansion

The hardness proof requires the effective simulation of a halting computation by a Fractran program initialized at $2$. Conway's encoding represents registers by prime exponents and control states by distinct primes. The membership direction concerns a finite halting run of the given program, not halting on every starting value.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Many-one completeness for the recursively enumerable sets](../../../computability/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), §2, Definition 2.1 and Proposition 2.3; see also the register and state encoding preceding Definition 2.1.
- C. Grabmayer, J. Endrullis, D. Hendriks, J. W. Klop and L. S. Moss, [“Automatic sequences and zip-specifications”](https://doi.org/10.1109/LICS.2012.44), LICS 2012; [arXiv:1201.3251v2](https://arxiv.org/abs/1201.3251v2), Lemma 71, crediting J. H. Conway.
