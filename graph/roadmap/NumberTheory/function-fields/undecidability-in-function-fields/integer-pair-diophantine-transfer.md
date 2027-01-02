# A Diophantine model transfers integer-pair undecidability

Let $t_1,t_2$ be independent indeterminates, let $K=\mathbb C(t_1,t_2)$ be the field of rational functions in these indeterminates, and let $A=\mathbb Z[t_1,t_2]$. For an integer $k\ge 1$, a subset $Q\subseteq K^k$ is Diophantine with coefficients in $A$ if there exist a fixed integer $m\ge 0$ and a fixed polynomial $p\in A[x_1,\ldots,x_k,y_1,\ldots,y_m]$ such that, for every $\mathbf x\in K^k$, membership $\mathbf x\in Q$ holds exactly when there is a tuple $\mathbf y\in K^m$ satisfying $p(\mathbf x,\mathbf y)=0$. When $m=0$, the witness tuple is empty.

Suppose $S$ is an integer-pair structure whose positive existential theory with the named parameter $e=(0,1)$ is undecidable. Assume there is a bijection $\phi$ from $\mathbb Z^2$ to a subset $M\subseteq K^d$, with integer $d\ge 1$, such that $M$, the singleton $\{\phi(e)\}$, the transported graph of addition, and the transported predicates $D$, $\mathcal Z$, and $\mathcal W$ are all Diophantine with coefficients in $A$ in their ambient powers of $K$. Then there is no algorithm that, given an integer $n\ge 1$ and a polynomial $f\in A[x_1,\ldots,x_n]$, decides whether $f$ has a zero in $K^n$.

## Depends on

- [The integer-pair structure for the Kim–Roush reduction](integer-pair-structure.md)
- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)

## Proof depends on

- [Two equations over complex rational functions combine into one](complex-function-field-conjunction.md)

## Sources

- Kirsten Eisenträger, "Hilbert's tenth problem for function fields of characteristic zero", Model Theory with Applications to Algebra and Analysis, Cambridge University Press (2008), doi:10.1017/CBO9780511735219.008; arXiv:math/0610162v1, §4.1, pp. 8–9, and §2.2, p. 3.
