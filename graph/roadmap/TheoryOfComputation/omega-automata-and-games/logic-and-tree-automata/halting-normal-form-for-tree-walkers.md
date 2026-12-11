# Halting normal form for deterministic tree walkers

For every deterministic tree-walking automaton $A$ on finite ranked trees there is an equivalent deterministic tree-walking automaton $B$ whose run on every input tree ends with an accept or reject command. Equivalence means that $B$ accepts exactly the trees accepted by $A$, including when $A$ has runs that never reach either command. Thus one may require a separator to halt and explicitly reject every tree of the second language.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), end of §2, for the accept/reject convention.
- A. Muscholl, M. Samuelides and L. Segoufin, [“Complementing deterministic tree-walking automata”](https://www.di.ens.fr/~segoufin/Papers/Mypapers/complement-TA.pdf), *Information Processing Letters* 99 (2006), 33–39, construction of the equivalent non-looping walker.
