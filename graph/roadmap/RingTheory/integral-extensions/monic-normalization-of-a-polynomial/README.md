# Monic normalization of a polynomial

Let $R$ be a unital semiring, not necessarily commutative. Write $X$ for the central indeterminate of $R[X]$. Define the **integral normalization** $N(p)$ of $p\in R[X]$ as follows. Set $N(0)=0$. For $p\ne0$ let $d=\deg p$, let $a_i$ be its coefficient at $X^i$, and put $c=a_d$. Then

$$ N(p)=X^d+\sum_{0\le i<d} a_i\,c^{d-1-i}X^i. $$

The power of $c$ multiplies $a_i$ on its right. When $d=0$, the sum has no terms.

## Idea

Normalizing the coefficients produces a monic polynomial from a nonzero polynomial without dividing by its leading coefficient. Multiplication by that coefficient connects the construction with rescaling roots.

## Statements

- [Monic normalization by the leading coefficient](coefficient-construction.md)
- [Integral normalization preserves the degree](degree.md)
- [Integral normalization of a nonzero polynomial is monic](monicity.md)
- [Normalization introduces no new coefficient positions](support.md)
- [Multiplying the normalization by its original leading coefficient](relation-to-root-scaling.md)
- [Evaluating the normalized polynomial at a scaled argument](evaluation.md)
- [Transferring a root to the normalized polynomial](transferring-a-root.md)
- [Monic normalization under a coefficient map](coefficient-maps.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 6.7, p. 27, the rescaled monic equation over a domain and its fraction field.
