# Leibniz equality in higher-order logic

Equality is definable in higher-order logic: two terms are equal when every property of the first is a property of the second.

**Definition.** Let $\Sigma$ be a [higher-order signature](higher-order-signatures-and-sentences.md) and $\alpha$ a type. The *Leibniz formula* $Q^\alpha$ is $\lambda X_\alpha Y_\alpha\, \forall P_{\alpha \to o}\, (P X \Rightarrow P Y)$. For formulae $A$ and $B$ of type $\alpha$, $A \doteq^\alpha B$ abbreviates $\forall P_{\alpha \to o}\, (P A \Rightarrow P B)$, the β-reduct of $Q^\alpha A B$, where $P$ is not free in $A$ or $B$. This *Leibniz equality* is a formula of type $o$.

## Depends on

- [Higher-order signatures and sentences](higher-order-signatures-and-sentences.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Section 2.2 (p. 1030, the Leibniz formula and the notation $A \doteq^\alpha B$).
