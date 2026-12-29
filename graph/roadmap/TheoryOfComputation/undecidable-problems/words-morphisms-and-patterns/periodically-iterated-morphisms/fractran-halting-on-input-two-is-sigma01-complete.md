# Halting of a Fractran program started at 2 is Σ⁰₁-complete

Deciding whether a Fractran program halts when started at $2$ is complete for the class $\Sigma^0_1$ of the arithmetical hierarchy.

**Theorem (Conway).** The set of [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md) that halt on the starting value $2$ is [$\Sigma^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)-complete: it lies in $\Sigma^0_1$, and every set in $\Sigma^0_1$ reduces to it by a computable many-one reduction.

The input is a finite list of positive fractions in an effective coding; there is no bound on its length or on its fractions.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md): the one-step function and halting on a starting value.
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md): the class $\Sigma^0_1$.
- [The emptiness index set](../../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md): the definitions of many-one reduction and completeness.

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

A good expansion links a page for the simulation of Turing machines or counter machines by Fractran programs started at $2$, such as an adaptation of [Fractran simulation with halting from arbitrary starting values](../../../computability/generalized-collatz-problem/fractran-simulation-from-arbitrary-inputs.md) to a fixed starting value, and a page for the computability, uniformly in the program and in $t$, of halting on $2$ within $t$ steps.

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: Proposition 2.3 (p. 10), which credits it to Theorem 68 of the paper below.
- C. Grabmayer, J. Endrullis, D. Hendriks, J. W. Klop and L. S. Moss, "Automatic sequences and zip-specifications", in *Proceedings of the 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE Computer Society, 2012; read in arXiv:1201.3251v2: Lemma 71 (p. 22), which credits it to Conway's paper.
- J. H. Conway, "Fractran: a simple universal programming language for arithmetic", in *Open Problems in Communication and Computation*, Springer, 1987, pp. 4–26, as cited in the papers above (not read; unverified).
