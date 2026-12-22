# Cartesian point sets and nested coordinate fibers

**Theorem (Li–Zhang–Dong, §3.2, Theorem 7, pp. 7–8).** Let $F$ be a field of characteristic zero, let $d\ge 2$, and let $\Xi$ be a finite set of distinct points in $F^d$. For each coordinate $i=1,\ldots,d$, list its distinct values on $\Xi$ as $a_{i,0},\ldots,a_{i,r_i-1}$, where $r_i$ is the number of such values. Let $L_{i,j}$ be the set of points obtained by deleting coordinate $i$ from the points of $\Xi$ whose $i$th coordinate is $a_{i,j}$. Order the list for each $i$ so that the cardinalities of the $L_{i,j}$ are nonincreasing.

Then $\Xi$ is Cartesian if and only if, for every $i$, the sets in that list are nested by inclusion: $L_{i,k}\subseteq L_{i,j}$ whenever $0\le j\le k<r_i$. Here Cartesian means that there are injective maps $u_i:\mathbb N_0\to F$ and a finite set $A\subseteq\mathbb N_0^d$, closed under coordinatewise decrease, such that

$$\Xi=\{(u_1(\alpha_1),\ldots,u_d(\alpha_d)):\alpha=(\alpha_1,\ldots,\alpha_d)\in A\}.$$

The proof of Theorem 7 uses the lower-set condition to compare two fibers: decreasing the fixed coordinate index keeps the remaining indices unchanged and stays in $A$. Conversely, take $A$ to be the index tuples of points in $\Xi$ using the listed coordinate values. The inclusions allow any one coordinate index to be decreased while keeping the others fixed. Applying this in each coordinate shows that $A$ is lower.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, Definition 1 (p. 3), and §3.2, Theorem 7 and equations (7)–(10) (pp. 7–8). Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
