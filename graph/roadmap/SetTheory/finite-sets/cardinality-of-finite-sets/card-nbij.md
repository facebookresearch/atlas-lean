# Bijections between finite sets preserve cardinality

Let $s$ be a finite set of elements of a type $\alpha$, let $t$ be a finite set of elements of a type $\beta$, and let $f \colon \alpha \to \beta$ be a map such that $f(a) \in t$ for every $a \in s$, $f$ is injective on $s$, and every $b \in t$ equals $f(a)$ for some $a \in s$. Then

$$
|s| = |t|.
$$

This includes the empty case, where $s$ and $t$ are both empty and have cardinality $0$.

## Sources

- Mathlib, [`Finset.card_nbij`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean#L396 "Finset.card_nbij").
