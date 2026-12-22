# Invariance of derivability and Kleene's slash under replacing closed terms by numerals

Let $\Gamma$ be a set of closed formulas of the language of [Heyting arithmetic](../../heyting-arithmetic.md) (possibly empty), let $A(x_1, \dots, x_n)$ be a formula of the language of $\mathrm{HA}$ containing at most the distinct variables $x_1, \dots, x_n$ free (with $n \ge 0$), and let $t_1, \dots, t_n$ be closed terms of the language of $\mathrm{HA}$. For each $i \in \{1, \dots, n\}$, let $\underline{t_i}$ be the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of the value of $t_i$ under the standard interpretation on $\mathbb{N}$. Then:

1. $\Gamma \vdash A(t_1, \dots, t_n)$ if and only if $\Gamma \vdash A(\underline{t_1}, \dots, \underline{t_n})$;
2. $\Gamma \mid A(t_1, \dots, t_n)$ if and only if $\Gamma \mid A(\underline{t_1}, \dots, \underline{t_n})$,

where $\Gamma \vdash$ denotes derivability in $\mathrm{HA} + \Gamma$ and $\Gamma \mid$ denotes [Kleene's slash for Heyting arithmetic](kleene-s-slash-for-heyting-arithmetic.md).

## Depends on

- [Heyting arithmetic](../../heyting-arithmetic.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Kleene's slash for Heyting arithmetic](kleene-s-slash-for-heyting-arithmetic.md)

## Proof depends on

- [Evaluation of closed terms in Heyting arithmetic](evaluation-of-closed-terms-in-heyting-arithmetic.md)

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter III, §1, Lemma 3.1.3, p. 176.
