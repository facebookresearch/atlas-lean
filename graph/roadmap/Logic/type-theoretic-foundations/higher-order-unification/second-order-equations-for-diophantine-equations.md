# Second-order equations for elementary Diophantine equations

The equations $x = 1$, $x + y = z$ and $x \cdot y = z$ between natural numbers are expressed by unification equations of order two between terms that behave as Goldfarb numerals.

Let $a : \alpha$, $g : \alpha \to \alpha \to \alpha$ and $S := g\, a$ be as for [Goldfarb numerals](goldfarb-numerals.md), and let $x, y, z$ be variables of type $\alpha \to \alpha$. There are a variable $G$ of type $\alpha \to \alpha \to \alpha \to \alpha$ and one unification equation $E$ of order two in $x, y, z, G$, depending only on these four variables, with the following property. Let $\sigma$ be a substitution with $\beta$-normal values that assigns to $x$, $y$ and $z$ terms behaving as the numerals of $m$, $n$ and $p$ in the sense of that page. Then:

1. $m = 1$ if and only if $\sigma$ solves $\lambda a' b.\, x\, a' = \lambda a' b.\, [\![1]\!]\, a'$;
2. $m + n = p$ if and only if $\sigma$ solves $\lambda a' b.\, x\, (y\, a') = \lambda a' b.\, z\, a'$;
3. $m \cdot n = p$ if and only if $\sigma$, extended by a suitable value for $G$, solves $E$.

The equation $E$ describes the list of pairs $(k \cdot n, k)$ for $k \le m$ by its head and its tail.

## Depends on

- [Goldfarb numerals and the equation that characterises them](goldfarb-numerals.md)
- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

- [Goldfarb numerals and the equation that characterises them](goldfarb-numerals.md)

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 5, the equations for constants, addition and multiplication before Theorem 5.23, Lemmas 5.5–5.20 for multiplication, and Lemma 5.22.
