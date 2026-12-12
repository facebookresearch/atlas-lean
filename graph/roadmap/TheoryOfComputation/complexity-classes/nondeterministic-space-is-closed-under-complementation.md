# Nondeterministic space is closed under complementation

For every space bound $s(n) \ge \log n$, the complement of a language accepted in nondeterministic space $O(s)$ is again accepted in nondeterministic space $O(s)$.

**Theorem (Immerman; Szelepcsényi).** Let $T$ be a finite alphabet and $s : \mathbb{N} \to \mathbb{N}$ with $s(n) \ge \log_2 n$ for every $n \ge 1$. If $L \in$ [$\mathrm{NSPACE}_T(s)$](time-and-space-complexity-classes/nondeterministic-space-over-a-finite-alphabet.md), then $T^* \setminus L \in \mathrm{NSPACE}_T(s)$.

The bound $s$ need not be space constructible. The case $s(n) = \log n$ for languages of bitstrings is the theorem [NL = coNL](immerman-szelepcsenyi.md).

## Depends on

- [Nondeterministic space over a finite alphabet](time-and-space-complexity-classes/nondeterministic-space-over-a-finite-alphabet.md)

## Sources

- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988, doi:[10.1137/0217058](https://doi.org/10.1137/0217058); read in the author's version <https://people.cs.umass.edu/~immerman/pub/space.pdf>: Theorem 1 ($\mathrm{NSPACE}[s(n)] = \text{co-}\mathrm{NSPACE}[s(n)]$ for any $s(n) \ge \log n$) with Lemmas 1 and 2 and their proofs, and the remark after the proof that "the above proof works even if $s(n)$ is not space constructible".
- R. Szelepcsényi, "The method of forced enumeration for nondeterministic automata", *Acta Informatica* 26(3):279–284, 1988, doi:[10.1007/BF00299636](https://doi.org/10.1007/BF00299636) (the independent proof, of which the source cites the announcement in its reference [16]; not read here).
