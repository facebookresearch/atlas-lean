# Wolper: LTL cannot express regular properties such as "even"

Linear temporal logic cannot express that a proposition holds at every even position of an infinite word, and extending it with operators defined by right-linear grammars yields exactly the omega-regular properties.

**Theorem (Wolper, 1983).** Over infinite words over the alphabet $2^{\{p\}}$, the property $\mathrm{EVEN}(p)$, that $p$ holds at every even position $0, 2, 4, \dots$ (with no constraint at odd positions), is not expressible by any formula of propositional linear temporal logic with $\mathbf X$ and $\mathbf U$. Extended temporal logic ETL, in which every right-linear grammar (equivalently, every finite automaton) on infinite words yields a temporal operator, defines exactly the $\omega$-regular languages, and its satisfiability problem is $\mathrm{PSPACE}$-complete.

## Expansion

The inexpressibility proof shows by induction on formulas that an LTL formula with $n$ nested $\mathbf X$ operators cannot distinguish the words $p^k \neg p \, p^\omega$ for large enough $k$ of different parities: such formulas have the same truth value on all words $p^i \neg p \, p^\omega$ with $i > n$. ETL captures $\omega$-regularity because each grammar operator is an automaton, and Büchi automata compose; satisfiability reduces to Büchi automaton nonemptiness in polynomial space.

Key unstated prerequisites needed before this node is ready for formalization:

- Stuttering and counting arguments showing that LTL properties of words $p^i \neg p p^\omega$ stabilize in $i$
- Grammar operators of ETL and their translation into Büchi automata

## Depends on

None.

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/exists-buchi-card-le.md)

## Sources

- P. Wolper, "Temporal logic can be more expressive", Information and Control 56(1–2) (1983), 72–99, [doi:10.1016/S0019-9958(83)80051-5](https://doi.org/10.1016/S0019-9958%2883%2980051-5) (main theorems).
