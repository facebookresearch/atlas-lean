# Halting normal form for deterministic tree walkers

For every deterministic tree-walking automaton $A$ on finite ranked trees there is an equivalent deterministic tree-walking automaton $B$ whose run on every input tree ends with an accept or reject command. Equivalence means that $B$ accepts exactly the trees accepted by $A$, including when $A$ has runs that never reach either command. Thus one may require a separator to halt and explicitly reject every tree of the second language.

Muscholl, Samuelides and Segoufin's construction on binary trees first arranges that the only final configuration is at the root and has no successor. It then searches backwards from that configuration, accepting exactly if the search visits the initial configuration.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)

## Proof depends on

- [A single terminal accepting configuration for a tree walker](single-final-configuration.md)
- [The backward configuration tree of a deterministic walker](backward-configuration-tree.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), end of §2, for the accept/reject convention.
- A. Muscholl, M. Samuelides and L. Segoufin, [“Complementing deterministic tree-walking automata”](https://www.di.ens.fr/~segoufin/Papers/Mypapers/complement-TA.pdf), *Information Processing Letters* 99 (2006), 33–39, Proposition 1 (the non-looping walker).
