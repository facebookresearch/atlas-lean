# Emerson–Jutla: $\mathrm{CTL}^*$ satisfiability is 2EXPTIME-complete

Satisfiability of the branching-time logic CTL star is complete for doubly exponential time; the upper bound uses Rabin tree automata whose emptiness is decidable in time polynomial in the size of the automaton when the number of pairs is fixed.

**Theorem (Emerson and Jutla, 1999; Vardi and Stockmeyer, 1985).** (i) Nonemptiness of a Rabin tree automaton with $m$ states and $k$ pairs is decidable in time $(m k)^{O(k)}$, measured in the number of states and pairs, with the transition relation represented explicitly and contributing polynomially to the input size; in particular, for each fixed $k$ it is polynomial in the size of the automaton, transition relation included, while for $k$ part of the input the problem is $\mathrm{NP}$-complete. (ii) Satisfiability of $\mathrm{CTL}^*$, the branching-time temporal logic with path quantifiers $\mathbf A, \mathbf E$ and arbitrary nesting of the linear-time operators $\mathbf X, \mathbf U$, is decidable in deterministic time doubly exponential in the formula length (Emerson and Jutla) and is $\mathrm{2EXPTIME}$-hard (Vardi and Stockmeyer); hence it is $\mathrm{2EXPTIME}$-complete.

## Expansion

A $\mathrm{CTL}^*$ formula of length $n$ is translated into a Rabin tree automaton accepting its tree models with $m = 2^{2^{O(n)}}$ states but only $k = 2^{O(n)}$ pairs, by determinizing the path formulas into Rabin word automata. Applying the bound $(mk)^{O(k)}$ gives $2^{2^{O(n)} \cdot 2^{O(n)}}$, again doubly exponential; this is why the dependence on the number of pairs, not polynomiality in $m$ alone, matters. Emerson and Jutla's emptiness test solves the associated Rabin game using the fact that Rabin conditions admit memoryless winning strategies for the player with the Rabin objective. The lower bound encodes alternating exponential-space Turing machines.

Key unstated prerequisites needed before this node is ready for formalization:

- Rabin tree automata and Rabin games
- Determinization of Büchi word automata into Rabin automata with exponentially many pairs
- Memoryless strategies for Rabin winning conditions

## Depends on

- [CTL* model checking is PSPACE-complete](../model-checking-algorithms/ctl-star-model-checking-is-pspace-complete.md)

## Proof depends on

- [Safra–Piterman determinization of Büchi automata: state bound](../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- E. A. Emerson and C. S. Jutla, "The complexity of tree automata and logics of programs", SIAM Journal on Computing 29(1) (1999), 132–158, [doi:10.1137/S0097539793304741](https://doi.org/10.1137/S0097539793304741) (main theorems on Rabin tree automata and on $\mathrm{CTL}^*$).
- M. Y. Vardi and L. Stockmeyer, "Improved upper and lower bounds for modal logics of programs", in *Proceedings of the 17th Annual ACM Symposium on Theory of Computing* (1985), 240–251, [doi:10.1145/22145.22173](https://doi.org/10.1145/22145.22173) (lower bound for $\mathrm{CTL}^*$).
