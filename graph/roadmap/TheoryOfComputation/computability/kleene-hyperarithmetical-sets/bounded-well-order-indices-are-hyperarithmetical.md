# Bounded sets of computable well-order indices are hyperarithmetical

Let $a\in O$ be a Kleene notation. The set

$$
W_{\le |a|_O}=\{e\in W:\|e\|\le |a|_O\}
$$

is hyperarithmetical, where $W$ is the set of indices of computable
well-orders and $\|e\|$ is their order type. The decision concerns all
natural-number inputs: it rejects codes not in $W$, as well as well-orders
of larger order type. The oracle may be an iteration of the jump at a
different notation from $a$.

## Depends on

- [Indices of computable well-orders](computable-well-order-indices.md)
- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)
- [Hyperarithmetical sets of natural numbers](hyperarithmetical-sets-of-naturals.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Parametrized s-m-n theorem](../exists-computable-code.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, [9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Theorem 3B.2 and the outline of Theorem 3E.1 following equation (41): it identifies the bounded index set as effectively Borel, hence hyperarithmetical, by effective grounded recursion. Theorem 2A.1 supplies a computable well-order at each constructive ordinal.
