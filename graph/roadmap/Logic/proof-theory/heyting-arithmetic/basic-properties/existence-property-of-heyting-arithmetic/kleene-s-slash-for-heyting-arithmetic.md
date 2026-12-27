# Kleene's slash for Heyting arithmetic

Let $\Gamma$ be a set of closed formulas of the language of [Heyting arithmetic](../../heyting-arithmetic.md) (possibly empty). Write $\Gamma \vdash A$ for derivability of $A$ in $\mathrm{HA} + \Gamma$, and write $\Gamma \mid\vdash A$ to abbreviate $\Gamma \mid A$ and $\Gamma \vdash A$. For every closed formula $C$ in the language of $\mathrm{HA}$, *Kleene's slash* $\Gamma \mid C$ is specified recursively over the structure of $C$ by the following six clauses:

1. for a closed prime formula $P$ (an equation $s = t$, or $\bot$), $\Gamma \mid P$ if and only if $\Gamma \vdash P$;
2. $\Gamma \mid (A \wedge B)$ if and only if $\Gamma \mid A$ and $\Gamma \mid B$;
3. $\Gamma \mid (A \vee B)$ if and only if $\Gamma \mid\vdash A$ or $\Gamma \mid\vdash B$;
4. $\Gamma \mid (A \to B)$ if and only if $\Gamma \mid\vdash A$ implies $\Gamma \mid B$;
5. $\Gamma \mid (\forall x\, A(x))$ if and only if $\Gamma \mid A(\underline{n})$ for every $n \in \mathbb{N}$;
6. $\Gamma \mid (\exists x\, A(x))$ if and only if $\Gamma \mid\vdash A(\underline{n})$ for some $n \in \mathbb{N}$,

where $\underline{n}$ is the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$ and $A(\underline{n})$ is $A$ with $\underline{n}$ substituted for the free occurrences of $x$.

For a formula $A(x_1, \dots, x_n)$ containing at most the distinct variables $x_1, \dots, x_n$ free (with $n \ge 0$), $\Gamma \mid A(x_1, \dots, x_n)$ is defined to mean $\Gamma \mid \forall x_1 \dots \forall x_n\, A(x_1, \dots, x_n)$.

## Depends on

- [Heyting arithmetic](../../heyting-arithmetic.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Proof depends on

None.

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter III, §1, Definition 3.1.2, pp. 175–176, and Chapter I, §3, 1.3.2, p. 18 (where $\bot$ may be identified with the prime formula $0 = 1$); credited in 3.1.1, p. 175, to S. C. Kleene (1962, 1963) (not read; unverified).
