# The right-flat term rewriting system of a Post correspondence instance

Let $\Gamma$ be a finite alphabet, let $P = ((u_1, v_1), \dots, (u_n, v_n))$ ($n \ge 1$) be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\Gamma$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), and let $X$ be a set of variables containing three distinct variables $x, y, z$.

Let $\Sigma_\Gamma$ be the finite signature consisting of:

- a constant $\epsilon$ of arity $0$,
- one unary function symbol $a$ of arity $1$ for each letter $a \in \Gamma$, together with a unary function symbol $f$ of arity $1$, and
- two ternary function symbols $g$ and $h$ of arity $3$,

all pairwise distinct (in particular, $\epsilon, f, g, h$ do not belong to $\Gamma$). For any word $w$ over $\Gamma$ and any term $t \in T(\Sigma_\Gamma, X)$, define the term $w(t) \in T(\Sigma_\Gamma, X)$ recursively by $\lambda(t) = t$ for the empty word $\lambda$ and $(a w')(t) = a(w'(t))$ for a letter $a \in \Gamma$ and word $w'$.

The *right-flat term rewriting system of $P$* is the finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) $R_P$ over $\Sigma_\Gamma$ and $X$ consisting of the rules

$$
R_P = \{\, f(x) \to g(x, x, x),\ h(x, \epsilon, \epsilon) \to f(x) \,\} \cup \{\, g(x, u_i(y), v_i(z)) \to h(x, y, z),\ h(x, u_i(y), v_i(z)) \to h(x, y, z) : 1 \le i \le n \,\}.
$$

## Remarks

In the proof of Theorem 8.3 (p. 19), given an instance $\langle u_1, v_1 \rangle, \dots, \langle u_n, v_n \rangle$ of the Post correspondence problem restricted to nonempty strings (defined at the opening of Section 8, p. 16), the source forms the system with these four rule shapes, using $\epsilon$ as a constant for the empty string and writing strings as iterated unary function applications (Section 2, p. 3; Section 8, p. 17). The source leaves the signature $\Sigma_\Gamma$ and variable set $X$ implicit; the page makes the signature $\Sigma_\Gamma$ and distinct variables $x, y, z \in X$ explicit and reads the $n$ pairs as a finite list of dominoes.

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1-20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF (identical to [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3), with the journal's page numbers): Section 2, p. 3 (unary symbol shorthand), Section 8, pp. 16-17 (Post correspondence problem restricted to nonempty strings and strings written as unary terms), and Section 8, proof of Theorem 8.3, p. 19 (definition of the system $R$).
