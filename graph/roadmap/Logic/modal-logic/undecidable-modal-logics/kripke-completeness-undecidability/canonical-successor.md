# A diamond in a canonical world has a witnessing successor

Let $S$ be a nonempty finite set of positive integers and $L$ a [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in signature $S$. Let $X$ be a [canonical world](canonical-worlds.md) of $L$, let $i\in S$ and let $\varphi$ be a formula of this signature. If $\Diamond_i\varphi\in X$, where $\Diamond_i\varphi$ abbreviates $\neg\Box_i\neg\varphi$, then there exists a canonical world $Y$ such that

$$
X R_i Y\qquad\text{and}\qquad \varphi\in Y.
$$

Here $X R_i Y$ requires $\psi\in Y$ for every $\Box_i\psi\in X$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Canonical worlds and accessibility for a normal polymodal logic](canonical-worlds.md)

## Proof depends on

- [Every locally consistent set extends to a canonical world](canonical-world-extension.md)

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, p. 45 and §2.8, pp. 86–87, Lemmas 2.8.1–2.8.3 and Proposition 2.8.4.
