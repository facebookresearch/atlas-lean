# Ultrafilter lemma: every proper filter in a Boolean algebra extends to an ultrafilter

Let $B$ be a Boolean algebra and let $F$ be a proper filter of $B$. Then there is an ultrafilter $U$ of $B$ with $F \subseteq U$.

## Proof sketch

Order the set of proper filters of $B$ containing $F$ by inclusion; it is nonempty since it contains $F$. The union of a nonempty chain is an up-set closed under meets, because any two of its elements lie in a common member. It omits $0$ because each member does, as a filter is an up-set and is proper exactly when it omits $0$, so the union is an upper bound in the family. Zorn's lemma gives a maximal member $U$. Any proper filter containing $U$ contains $F$, so $U$ is maximal among all proper filters, that is, an ultrafilter.

## Depends on

- [Boolean algebra](../lattices-boolean-algebras/boolean-algebra.md)
- [Filter of a lattice: a nonempty up-set closed under binary meets; it is proper if it is not the whole lattice](lattice-filter.md)
- [Ultrafilter in a Boolean algebra](ultrafilter.md)

## Proof depends on

- [Zorn's lemma](../ordered-sets/zorns-lemma.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
