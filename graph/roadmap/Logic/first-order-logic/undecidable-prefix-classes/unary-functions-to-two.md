# Encoding finitely many unary functions by two

Let $\forall x\,B(x)$ be a sentence in $[\forall,(0),(\omega)]_=$ whose quantifier-free matrix uses only equality and a list of distinct unary function symbols $f_1,\ldots,f_m$, with $m\ge 0$. Take distinct fresh unary function symbols $g,h$. Translate terms by $\tau(x)=x$ and $\tau(f_i(t))=h(g^i(\tau(t)))$ for $1\le i\le m$, where $g^i$ is the $i$-fold iterate of $g$. Write $B^\tau(s)$ for the formula obtained by translating both terms in every equality of $B$, keeping the Boolean connectives, and then substituting $s$ for $x$.

The sentence $\forall x\,B^\tau(h(x))$ belongs to $[\forall,(0),(2)]_=$. It has a model if and only if the original sentence has a model, and it has a finite model if and only if the original has a finite model. Models have nonempty domains, total functions, and equality interpreted as identity.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)

## Proof depends on

None.

## Sources

- Y. Gurevich, "The decision problem for standard classes", The Journal of Symbolic Logic 41(2):460–464 (1976), doi:10.2307/2272244, Section 3, proof of Theorem 3.2, p. 463.
