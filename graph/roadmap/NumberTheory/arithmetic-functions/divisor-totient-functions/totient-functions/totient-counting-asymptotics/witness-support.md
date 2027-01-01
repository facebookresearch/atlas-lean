# Finite support of the tail witnesses

Fix a natural cutoff $H$ and a real phase $s\in[0,1)$. For each natural number $v$ let
$W_{H,s}(v)$ be the [admissible tail data](finite-coefficients.md) with totient value $v$.
Each datum consists of a padded tuple of $H$ entries and a positive integer cofactor.
Both sets

$$
\bigcup_{v\in\mathbb N} W_{H,s}(v)
\qquad\text{and}\qquad
\{v\in\mathbb N: W_{H,s}(v)\ne\varnothing\}
$$

are finite. This includes $H=0$, when the tuple is empty. Neither set is required to be
nonempty.

## Depends on

- [Arithmetic approximants for the totient-counting coefficient](finite-coefficients.md)

## Proof depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Expansion

Bound each active prime and the cofactor independently of $v$. Pass from the resulting
finite set of tuples and cofactors to its image under the totient map. Bounding one fibre
at a time would not justify the outer sum over values.

## Sources

- ATLAS, [Arithmetic approximants for the totient-counting coefficient](finite-coefficients.md), for the definition of the tail data. The finiteness result is derived here.
