# Maximisers of a product of binomial coefficients

Let $A,B,K$ be natural numbers with
$K\le A$ and $K\le B$, and put $W(x)=\binom{A}{x}\binom{B}{K-x}$ for natural $x$. For $x\le K$,
$W(x)$ counts pairs consisting of an $x$-element subset of $\{i\in\mathbb N:i\lt A\}$ and a
$(K-x)$-element subset of $\{i\in\mathbb N:i\lt B\}$. For $x\lt K$, the counts satisfy
$W(x+1)(x+1)(B+1-(K-x))=W(x)(A-x)(K-x)$. A natural number $x\le K$ maximises $W$ over
$0,\ldots,K$ if and only if $(A+B+2)x\le(A+1)(K+1)\le(A+B+2)(x+1)$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §17.3, p. 347 (optimal decoding). Proved here: the subset-pair count, its recurrence and the criterion for a maximiser of $W$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
