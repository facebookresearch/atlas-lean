# Evaluation of closed terms in Heyting arithmetic

Let $t$ be a closed term of the language of [Heyting arithmetic](../../heyting-arithmetic.md), and let $k \in \mathbb{N}$ be the value of $t$ under the standard interpretation on $\mathbb{N}$ (interpreting $0$ as $0$, $S$ as the successor function, $+$ and $\cdot$ as addition and multiplication, and each primitive recursive function symbol as the primitive recursive function given by its defining equations). Then

$$\mathrm{HA} \vdash t = \underline{k},$$

where $\underline{k}$ is the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $k$. In particular, every closed equation $s = t$ of the language of $\mathrm{HA}$ that holds under the standard interpretation on $\mathbb{N}$ is derivable in $\mathrm{HA}$.

## Depends on

- [Heyting arithmetic](../../heyting-arithmetic.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Proof depends on

None.

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter I, §5, 1.5.3, pp. 33–35 (evaluation of closed terms in HA to numerals), and Chapter III, §1, proof of Lemma 3.1.3, p. 176 (derivability of all true closed prime formulas in HA).
