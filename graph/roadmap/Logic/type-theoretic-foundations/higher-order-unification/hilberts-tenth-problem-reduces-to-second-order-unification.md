# Hilbert's tenth problem reduces to second-order unification

Solvability of Diophantine equations reduces to solvability of single second-order unification equations over the constants $a : \alpha$ and $g : \alpha \to \alpha \to \alpha$.

**Lemma (Goldfarb; Spies and Forster).** For every finite system $D$ of elementary Diophantine equations over the natural numbers, of the forms $x = 1$, $x + y = z$ and $x \cdot y = z$, one can compute an instance of [second-order unification](higher-order-unification-and-its-order.md) over the signature with constants $a : \alpha$ and $g : \alpha \to \alpha \to \alpha$, consisting of a single equation, that is solvable if and only if $D$ has a solution in $\mathbb N$.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Proof sketch

Goldfarb reduces Hilbert's tenth problem, the solvability of Diophantine equations, to second-order unification. Spies and Forster adapt his proof to their calculus and simplify it (Section 5): with $S := g\, a$ for the constants $g$ and $a$, a number $n$ is encoded by the Goldfarb numeral $\lambda x.\, S^n x$, and each equation of a system of elementary Diophantine equations ($x = 1$, $x + y = z$, $x \cdot y = z$) becomes a unification constraint on second-order variables, with an additional equation for each variable forcing its solutions to encode numbers. They encode multiplication by one equation, where Goldfarb's reduction uses two. This gives a reduction to systems of second-order equations (their Theorem 5.23) and then to single equations (Corollary 5.25).

## Sources

- W. D. Goldfarb, "The undecidability of the second-order unification problem", *Theoretical Computer Science* 13(2):225–230, 1981, doi:[10.1016/0304-3975(81)90040-2](https://doi.org/10.1016/0304-3975(81)90040-2) (original source, cited beside the copy read).
- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, doi:[10.1145/3372885.3373832](https://doi.org/10.1145/3372885.3373832), read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 5 (Goldfarb numerals, the equations encoding $x = 1$, $x + y = z$ and $x \cdot y = z$, Theorem 5.23, Lemma 5.24 and Corollary 5.25).
