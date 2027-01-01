# Two rational unit quaternions generate a free monoid

In the rational quaternion algebra with basis $1,i,j,k$ and relations
$i^2=j^2=-1$, $ij=-ji=k$, put

$$
q_a=\frac{3+4i}{5},\qquad q_b=\frac{3+4j}{5}.
$$

For each word $w=w_1\cdots w_n$ of length $n\ge 0$ over $\{a,b\}$, put
$q(w)=q_{w_1}\cdots q_{w_n}$, with $q(\varepsilon)=1$ for the empty word.
The map $w\mapsto q(w)$ is injective. The four coordinates of $q(w)$ have
sum of squares one and least common denominator $5^n$.

## Depends on

- [Free monoid of finite words](free-monoid-of-finite-words.md)
- [Reduced norm of a quaternion](../../../Algebra/not-yet-classified/class-set-hecke/nrd.md)

## Proof depends on

- [Multiplicativity of the quaternion norm](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/multiplicativity-of-the-symbol-algebra-norm.md)

## Expansion

Give disjoint sets of nonzero residue vectors modulo $5$ for the coordinates
of $5^n q(w)$ according as the first letter of a nonempty word is $a$ or $b$.

## Sources

- The injective encoding with this exact denominator is derived here. For the coordinate conventions: the mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Algebra/Quaternion.lean`, `Quaternion` (lines 684–685) and `Quaternion.equivTuple_apply` (lines 703–705).
