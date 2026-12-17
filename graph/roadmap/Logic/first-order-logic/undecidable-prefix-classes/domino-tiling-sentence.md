# The universal sentence associated with a domino set

Let $D=(D_1,\ldots,D_n)$ enumerate a finite set of pairwise distinct domino types, where $n\ge 0$ and $D_i=(L_i,T_i,R_i,B_i)$ lists the left, top, right and bottom colors in $\mathbb N=\{0,1,\ldots\}$. Use distinct unary function symbols $f,g,h_1,\ldots,h_n$ and no other nonlogical symbols. In a nonempty structure the functions are total and equality is identity. Write $A_i(t)$ for the equation $h_i(t)=t$ for $1\le i\le n$ and any term $t$ in this language.

The domino sentence $\Theta_D$ is the sentence in $[\forall,(0),(\omega)]_=$ obtained by universally quantifying $x$ over the conjunction of the following conditions:

- $f(g(x))=g(f(x))$.
- $\bigvee_{1\le i\le n} A_i(x)$, and $\neg(A_i(x)\land A_j(x))$ for every $1\le i<j\le n$.
- $\bigvee_{1\le i,j\le n,\,R_i=L_j}(A_i(x)\land A_j(f(x)))$.
- $\bigvee_{1\le i,j\le n,\,T_i=B_j}(A_i(x)\land A_j(g(x)))$.

An empty disjunction means $x\ne x$, and an empty conjunction means $x=x$.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)

## Proof depends on

None.

## Sources

- Y. Gurevich, "The decision problem for standard classes", The Journal of Symbolic Logic 41(2):460–464 (1976), doi:10.2307/2272244, Section 3, definition preceding Lemma 3.1, p. 462.
