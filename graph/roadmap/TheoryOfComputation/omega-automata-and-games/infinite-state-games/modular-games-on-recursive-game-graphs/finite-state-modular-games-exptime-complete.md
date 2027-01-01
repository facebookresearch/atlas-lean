# Modular games with deterministic or universal Büchi or co-Büchi winning conditions are EXPTIME-complete

**Theorem (Alur, La Torre and Madhusudan).** The [ω-modular game problem](visibly-pushdown-modular-game-problem.md), given a recursive game graph $G$ and a finite-state automaton $B$, is complete for the class [EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md) under [polynomial-time many-one reductions](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) when $B$ is restricted to deterministic Büchi automata, and likewise when it is restricted to deterministic co-Büchi, to universal Büchi or to universal co-Büchi automata: each of these four problems is in EXP, and every problem in EXP reduces to it in polynomial time.

## Remarks

The source's claims beyond the statement above. For a deterministic Büchi automaton $B$ with state set $Q$, the source constructs a nondeterministic Büchi tree automaton that accepts some tree if and only if some modular strategy of player 0 wins $\langle G, B \rangle$, of size $|G| \cdot 2^{O(|Q|^2 (k + \log |Q|) + \beta)}$, where $k$ is the number of exits of $G$ and $\beta$ the number of pairs of modules of $G$ with a call from the first to the second (Theorem 13, Section 6, pp. 269–273).

## Depends on

- [Visibly pushdown modular games](visibly-pushdown-modular-game-problem.md): the ω-modular game problem.
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The proof is in the work of Alur, La Torre and Madhusudan cited below (not read; unverified), to which the source attributes the result (Section 1, p. 261); it is not in any text read here, except that the source proves membership for deterministic Büchi automata by another route (Theorem 13, Section 6).

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 1 (the result, credited to Alur, La Torre and Madhusudan, p. 261) and Section 6 (Theorem 13, pp. 269–273).
- R. Alur, S. La Torre and P. Madhusudan, *Modular strategies for infinite games on recursive graphs*, in *Computer Aided Verification (CAV 2003)*, Lecture Notes in Computer Science 2725, Springer, 2003, pp. 67–79, doi:10.1007/978-3-540-45069-6_6 (not read; unverified).
