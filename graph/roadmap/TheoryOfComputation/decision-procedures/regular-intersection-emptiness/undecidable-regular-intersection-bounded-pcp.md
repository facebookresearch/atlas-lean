# Regular intersection emptiness for bounded Post correspondence is undecidable

No algorithm decides, given a deterministic finite automaton $A$, whether $A$ accepts a word in the bounded Post correspondence filter. Wolf reduces unrestricted Post correspondence to this problem by repeating the last entries of the two lists and allowing the regular language to range over solution bounds.

## Depends on

- [The bounded Post correspondence filter](bounded-pcp-filter.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [A regular family of bounds for a Post correspondence instance](regular-padding-of-a-pcp-instance.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Kleene's theorem](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §4, Theorem 3 and its proof (pp. 4–5).
