# Division agrees with transformation-monoid division

Let $(H_1,V_1)$ and $(H_2,V_2)$ be forest algebras, not assumed finite. Then $(H_1,V_1)$ divides $(H_2,V_2)$ if and only if there is a submonoid $K\subseteq H_2$ and a surjective monoid homomorphism $\Psi:K\to H_1$ such that for every $v\in V_1$ there is $\widehat v\in V_2$ satisfying

$$
\widehat v K\subseteq K,\qquad
\Psi(\widehat v k)=v\Psi(k)\quad\text{for all }k\in K.
$$

The condition on the right is *transformation-monoid division*. It asks for a lift for each vertical element, not a homomorphism choosing the lifts.

## Depends on

- [Division of forest algebras](forest-algebra-division.md)

## Proof depends on

- [Forest algebra](forest-algebra.md) (the free-algebra extension property, applied to an alphabet mapping onto $V_1$, and the orbit of the horizontal identity)

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.2, pp. 10–11 (transformation-monoid division and Lemma 4.1).
