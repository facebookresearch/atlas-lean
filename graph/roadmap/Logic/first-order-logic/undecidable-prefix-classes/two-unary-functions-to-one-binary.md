# Encoding two unary functions by one binary function

Let $\forall x\,B(x)$ be a sentence in $[\forall,(0),(2)]_=$ whose quantifier-free matrix uses only equality and the distinct unary function symbols $g,h$ (either may be absent). For a fresh binary function symbol $F$, write $u(s)=F(s,F(s,s))$ and $v(s)=F(F(s,s),s)$ as abbreviations for terms, not as new function symbols. Translate terms by $\tau(x)=x$, $\tau(g(t))=u(\tau(t))$, and $\tau(h(t))=v(\tau(t))$. Write $B^\tau(s)$ for the result of translating both terms in every equality of $B$, keeping the Boolean connectives, and then substituting $s$ for $x$.

The sentence $\forall x\,(B^\tau(u(x))\land B^\tau(v(x)))$ belongs to $[\forall,(0),(0,1)]_=$. It has a model if and only if the original sentence has a model, and it has a finite model if and only if the original has a finite model. Models have nonempty domains, total functions, and equality interpreted as identity.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)

## Proof depends on

None.

## Sources

- Y. Gurevich, "The decision problem for standard classes", The Journal of Symbolic Logic 41(2):460–464 (1976), doi:10.2307/2272244, Section 3, proof of Theorem 3.3, p. 463.
