# Clegg–Edmonds–Impagliazzo: Gröbner-basis proof search

The Clegg–Edmonds–Impagliazzo theorem makes bounded-degree polynomial calculus automatable: a degree-d refutation can be found by linear algebra on polynomials of degree at most d, and tree-like resolution proofs translate into low-degree refutations.

**Theorem (Clegg–Edmonds–Impagliazzo, 1996).** Let $F$ be a field, and let polynomials be represented by their lists of monomials with coefficients in $F$, each arithmetic operation in $F$ counting as one step.

1. There is an algorithm that, given $n$, an integer $d \ge 2$ and a finite set $P \subseteq F[x_1, \ldots, x_n]$ of polynomials of degree at most $d$, decides whether $P \cup \{x_i^2 - x_i : i \le n\}$ has a polynomial calculus refutation in which every line has degree at most $d$ (polynomial calculus with the rules of $F$-linear combination and multiplication by a variable, applied to ordinary polynomials, the Boolean axioms $x_i^2 - x_i$ being among the input lines), and outputs one if it exists, using a number of field operations polynomial in $|P|$ and $N_d = \sum_{i=0}^{d}\binom{n+i-1}{i} = \binom{n+d}{d}$, the number of monomials of degree at most $d$ (so $(|P| + n)^{O(d)}$ operations).
2. Translate a clause $C$ with positive literals $x_i$ ($i \in C^+$) and negative literals $\neg x_j$ ($j \in C^-$) into the polynomial $\prod_{i \in C^+}(1 - x_i)\prod_{j \in C^-} x_j$. If a CNF formula all of whose clauses have at most $w$ literals has a tree-like resolution refutation with $S$ clauses, then the translated system has a polynomial calculus refutation of degree $O(w + \log S)$.

## Expansion

For part 1, let $U = F[x_1, \dots, x_n]_{\le d}$, a vector space of dimension $N_d$ with the monomials as basis, and let $V_d$ be the smallest subspace $W \subseteq U$ containing $P \cup \{x_i^2 - x_i\}$ such that $x_i f \in W$ for every $i$ and every $f \in W \cap F[x]_{\le d-1}$. By induction on derivations, the set of lines derivable by degree-$\le d$ polynomial calculus derivations from the input is exactly $V_d$: every rule application stays in $V_d$, and conversely every element of $V_d$ is reached by finitely many such applications. Hence a degree-$d$ refutation exists exactly when $1 \in V_d$. The algorithm computes $V_d$ as the limit of $W_0 = \operatorname{span}(P \cup \{x_i^2 - x_i\})$, $W_{t+1} = W_t + \sum_i x_i \cdot (W_t \cap F[x]_{\le d-1})$. The intersection $W_t \cap F[x]_{\le d-1}$ is computed exactly by Gaussian elimination on coefficient vectors indexed by monomials (it consists of the elements of $W_t$ whose homogeneous degree-$d$ part vanishes), and since multiplication by $x_i$ is linear it suffices to multiply a basis of this intersection by each variable. Multiplying only basis elements of $W_t$ of low degree would not suffice: for $W_t = \operatorname{span}\{x^2 + y,\ x^2\}$ both basis elements have degree two, but the difference $y$ lies in $W_t \cap F[x]_{\le 1}$ and must be multiplied. Each round either increases the dimension or stops, so at most $N_d$ rounds of polynomially many field operations suffice, and a refutation is read off by recording, for each new basis vector, the combination and multiplications that produced it. For part 2, process the tree-like refutation recursively, always descending first into the subtree with fewer clauses; the clause polynomials of the current branch are multiplied by at most $O(\log S)$ variables beyond the at most $w$ literals of an axiom, which bounds the degree.

Key unstated prerequisites needed before this node is ready for formalization:

- Polynomial calculus: its rules (linear combination, multiplication by a variable) on ordinary polynomials with the Boolean axioms as input lines, and the degree measure of a refutation.
- The invariant identifying degree-$\le d$ derivable lines with the truncated closure $V_d$.
- Gaussian elimination over $F$ for computing the intersections $W_t \cap F[x]_{\le d-1}$ and certifying $1 \in V_d$.
- Balanced recursive decomposition of tree-like resolution refutations (the heavier subtree argument).

## Depends on

- [Polynomial calculus](../polynomial-calculus.md)

## Proof depends on

- [Polynomial calculus](../polynomial-calculus.md)

## Sources

- M. Clegg, J. Edmonds and R. Impagliazzo, "Using the Groebner basis algorithm to find proofs of unsatisfiability", Proceedings of the 28th Annual ACM Symposium on Theory of Computing (STOC 1996), 174–183, [doi:10.1145/237814.237860](https://doi.org/10.1145/237814.237860) (the degree-bounded proof-search algorithm for polynomial calculus and the simulation of tree-like resolution, stated in Section 1 and proved in the body).
