# Savitch's theorem: NSPACE(s) is contained in DSPACE(s²)

Let $s : \mathbb{N} \to \mathbb{N}$ be [space-constructible](../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/quantum-interactive-proofs-in-polynomial-space/is-space-constructible.md) with $s(n) \ge \log_2 n$ for every $n \ge 1$. Then every language in the
[nondeterministic space class](../time-and-space-complexity-classes/nspace.md) $\mathrm{NSPACE}(s)$ belongs to the
[deterministic space class](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md) $\mathrm{DSPACE}(s^2)$, where $s^2(n) = s(n)^2$.

## Depends on

- [Space constructibility](../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/quantum-interactive-proofs-in-polynomial-space/is-space-constructible.md)
- [Nondeterministic space classes](../time-and-space-complexity-classes/nspace.md)
- [Deterministic space classes on multi-tape machines](../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)

## Proof depends on

- [The Savitch predicate decides bounded reachability](savitch-s-midpoint-recursion-for-bounded-reachab/reach-in-iff-relates-within-steps.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, Section 4.3.1, Theorem 4.12 (Savitch), p. 4.8, with the space classes of Definition 4.1 and the space-constructible bounds of Remark 4.2, p. 4.2.
- W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities", *Journal of Computer and System Sciences* 4 (1970), 177–192 (not read; unverified).
