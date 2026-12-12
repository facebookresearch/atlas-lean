# Indices of computable well-orders

Use the acceptable numbering of partial computable functions fixed for
[Kleene's ordinal notations](kleene-ordinal-notations.md), and fix an effective
coding of pairs of natural numbers. For an index $e$ of a total computable
function on pairs, write $i\le_e j$ if that function takes the value $0$
on the code of $(i,j)$. Put $D_e=\{i\in\mathbb N:i\le_e i\}$.
Let $W$ consist of the indices of total functions for which $\le_e$ is false
outside $D_e\times D_e$ and is a non-strict well-ordering of $D_e$.
That includes the empty and finite fields. For $e\in W$ let $\|e\|$ denote
the order type of $(D_e,\le_e)$.

An index for a partial function or for an ill-founded order is not in $W$.

## Depends on

- [Acceptable numbering, as fixed for Kleene's ordinal notations](kleene-ordinal-notations.md)
- [Computable pairing function](../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Sources

- C. Spector, *Recursive Well-Orderings*, Journal of Symbolic Logic 20(2), 151–163 (1955), [publisher's extract](https://doi.org/10.2307/2266902), for the field-subset convention.
- Y. N. Moschovakis, *Hyperarithmetical Sets*, [9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §3E, the definitions of $\le_f$, $W$, and $\|f\|$ before Lemma 3E.2.
