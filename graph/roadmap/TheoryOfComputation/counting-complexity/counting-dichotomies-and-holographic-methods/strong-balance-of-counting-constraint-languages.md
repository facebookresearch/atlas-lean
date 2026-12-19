# Strong balance of a counting constraint language

**Definition (Dyer–Richerby, §1.1).** Let $\Gamma$ be a finite set of relations, including equality, on a finite domain $D$. A relation is primitive-positive definable over $\Gamma$ if it is the relation on the free variables of an existentially quantified conjunction of $\Gamma$-atoms.

For any such relation $R\subseteq D^n$ with $n\ge 3$, split its coordinates into three ordered nonempty groups of sizes $k,\ell,m$, respectively, so that $k+\ell+m=n$. View $R$ as a relation on $D^k\times D^\ell\times D^m$ in this order. Define the matrix with rows $x\in D^k$ and columns $y\in D^\ell$ by

$$
M_{x,y}=\bigl|\{z\in D^m:(x,y,z)\in R\}\bigr|.
$$

The language $\Gamma$ is *strongly balanced* if, for every such $R$ and every such split, $M$ can be put into block-diagonal form by permuting its rows and columns, with each nonzero block of rank one. The entries count distinct third-group tuples in $R$, not the witnesses for the existential variables in a formula defining $R$.

## Sources

- M. Dyer and D. Richerby, “An effective dichotomy for the counting constraint satisfaction problem,” *SIAM Journal on Computing* 42(3):1245–1274, 2013, [doi:10.1137/100811258](https://doi.org/10.1137/100811258). [arXiv:1003.3879v4](https://arxiv.org/pdf/1003.3879v4), §1.1, definition of strong balance, p. 4, and §§2.1–2.2, relations and primitive-positive definability, pp. 5–6.
