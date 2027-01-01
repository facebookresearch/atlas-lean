# Many-one reducibility is transitive

Let $A$, $B$ and $C$ be primitive recursively encodable types, possibly empty, and let $P$, $Q$ and $R$ be predicates on them, respectively. If $P$ many-one reduces to $Q$ and $Q$ many-one reduces to $R$, then $P$ many-one reduces to $R$.

Here each type has an encoding $e$ into $\mathbb N$ and a partial decoder $d$ with $d(e(x))=x$ for every element $x$. The function on $\mathbb N$ taking $n$ to $1+e(d(n))$ when $d(n)$ is defined and to $0$ otherwise must be primitive recursive.

A predicate $S$ on such a type $X$ *many-one reduces* to a predicate $T$ on such a type $Y$ if there is a total computable function $f:X\to Y$ with $S(x)\iff T(f(x))$ for every $x\in X$. Computability means that the partial function on natural numbers that decodes the input in $X$, applies $f$ and encodes the output in $Y$ is partial recursive, with undefined value whenever decoding fails.
