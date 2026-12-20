# The standard binary encoding of finite structures

Let $\sigma=\{R_1,\ldots,R_p\}$ be a finite relational [vocabulary](first-order-logic-on-finite-structures.md); a constant is treated as a unary relation containing one element. Let $\mathfrak A$ be a finite $\sigma$-structure with universe $A=\{a_1,\ldots,a_n\}$, and fix a linear order $a_1<a_2<\cdots<a_n$ on $A$: either the order that is part of the vocabulary of $\mathfrak A$, or an arbitrarily chosen one.

For a $k$-ary relation $R^{\mathfrak A}\subseteq A^k$, enumerate the $n^k$ tuples of $A^k$ in lexicographic order, $\vec a_1,\vec a_2,\ldots$ (that is, $(a_1,\ldots,a_1)$, $(a_1,\ldots,a_1,a_2)$, and so on up to $(a_n,\ldots,a_n)$). The *encoding* $\mathrm{enc}(R^{\mathfrak A})$ is the string of $n^k$ bits whose $j$-th bit is $1$ if $\vec a_j\in R^{\mathfrak A}$ and $0$ otherwise. The *basic encoding* of $\mathfrak A$ is $\mathrm{enc}(R_1^{\mathfrak A})\cdots\mathrm{enc}(R_p^{\mathfrak A})$, and the *encoding* is the string

$$\mathrm{enc}(\mathfrak A)=0^n1\cdot\mathrm{enc}(R_1^{\mathfrak A})\cdots\mathrm{enc}(R_p^{\mathfrak A})$$

of length

$$\|\mathfrak A\|=(n+1)+\sum_{i=1}^pn^{\mathrm{arity}(R_i)}.$$

Thus the length of $\mathrm{enc}(\mathfrak A)$ is polynomial in $n=|A|$. A Boolean query $\mathcal C$ on $\sigma$-structures becomes the language $\{\mathrm{enc}(\mathfrak A)\mid\mathfrak A\in\mathcal C\}$, and the data complexity of a logic $\mathcal L$ is $K$ if, for every sentence $\Phi$ of $\mathcal L$, the language $\{\mathrm{enc}(\mathfrak A)\mid\mathfrak A\models\Phi\}$ is in the complexity class $K$.

## Depends on

- [First-order logic on finite relational structures](first-order-logic-on-finite-structures.md)

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author copy), <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>: Section 6.1 (pp. 87–88): the order on the universe, the encoding $\mathrm{enc}(R^{\mathfrak A})$ of a relation, the basic encoding, the encoding (6.1) and its length (6.2), and Definition 6.1 of data complexity.
