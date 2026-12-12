# True existential Presburger formulas have small witnesses

Use Presburger arithmetic over $\mathbb{N}$ in the signature with $0,1$, addition, $\le$, and the unary doubling function $D(x)=2x$. Variables are written with binary indices. Let

$$
F=\exists x_1\cdots\exists x_k\;L(x_1,\ldots,x_k)
$$

be a closed true formula, where $L$ is a quantifier-free Boolean combination of comparisons of terms in that signature. Let $N$ be the length of $F$ as written, including the variable indices. There is an absolute constant $C$ and a tuple $d_1,\ldots,d_k\in\mathbb{N}$ satisfying $L$ such that the binary representation of every $d_i$ has length at most $C(N+1)^3$.

This is a bound for some joint witness, not for every satisfying tuple. Doubling allows a binary coefficient to be expressed by a term with successive doublings and additions, rather than by writing that many copies of an addend.

## Depends on

- [Existential Presburger arithmetic instance](../../np-completeness/number-and-packing-problems/algebraic-and-number-theoretic-problems/existential-presburger-arithmetic/existential-presburger-arithmetic-instan.md) (the existential fragment's linear inequalities and Boolean matrix; the length above uses the source's term syntax).

## Proof depends on

The proof uses the bound on nonnegative integer solutions of finite systems of linear inequalities stated as (*) at the start of the cited Section 7(A). It applies that bound to a satisfied conjunction of inequalities from the Boolean matrix, not to an arbitrary existential theory.

## Sources

- B. Scarpellini, “Complexity of subcases of Presburger arithmetic,” *Transactions of the American Mathematical Society* 284(1), 203–218, 1984, [doi:10.1090/S0002-9947-1984-0742421-9](https://doi.org/10.1090/S0002-9947-1984-0742421-9), [published paper](https://www.mpi-inf.mpg.de/fileadmin/inf/rg1/Documents/ScarpelliniComplexityPresburger84.pdf), §§2 and 4(B) (syntax and coding), §7(A), pp. 213–214, Theorem 6(A) and proof, and Corollary 1 (explicit cubic bit-length bound used for its witness).
