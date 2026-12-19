# Σ_k-schemes and Σ_k-elementary definability

Let $L_0$ and $L_1$ be finite relational first-order languages such that $L_0$ contains the binary equality symbol $=$, while $L_1$ may or may not contain equality, and let $k \ge 1$. Quantifier classes $\Sigma_k$ and $\Pi_k$ are as on [hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md).

A *$\Sigma_k$-scheme* $s$ (for defining $L_0$-structures in $L_1$-structures) with a finite (possibly empty) tuple of parameter variables $\bar p$ consists of $\Sigma_k$-formulas in $L_1$:

- a domain formula $\varphi_U(x; \bar p)$;
- for each $n$-ary relation symbol $R$ of $L_0$ ($n \ge 1$, including equality $=$), two formulas $\varphi_R(x_1, \dots, x_n; \bar p)$ and $\varphi_{\neg R}(x_1, \dots, x_n; \bar p)$.

The *correctness formula* $\alpha(\bar p)$ of $s$ is the $\Pi_{k+1}$-formula in $L_1$ asserting that:

1. $\{x : \varphi_U(x; \bar p)\} \neq \emptyset$;
2. on $\{x : \varphi_U(x; \bar p)\}$, the relations defined by $\varphi_R(\cdot; \bar p)$ and $\varphi_{\neg R}(\cdot; \bar p)$ are complements for every relation symbol $R$ of $L_0$ (including equality);
3. on $\{x : \varphi_U(x; \bar p)\}$, $\varphi_=(\cdot; \bar p)$ defines an equivalence relation that is compatible with every $\varphi_R(\cdot; \bar p)$ and $\varphi_{\neg R}(\cdot; \bar p)$.

Let $\mathbf{C}$ be a class of nonempty $L_0$-structures and $\mathbf{D}$ a class of nonempty $L_1$-structures. Then $\mathbf{C}$ is *$\Sigma_k$-elementarily definable with parameters* ($\Sigma_k$-e.d.p.) in $\mathbf{D}$ if there exists a $\Sigma_k$-scheme $s$ such that for every $A \in \mathbf{C}$ there exist $D \in \mathbf{D}$ and a tuple of parameters $\bar d$ in $D$ satisfying $D \models \alpha(\bar d)$ and

$$
A \cong (S, (\tilde R)_{R \in L_0}) / \{(x, y) \in S^2 : D \models \varphi_=(x, y; \bar d)\},
$$

where $S = \{x \in D : D \models \varphi_U(x; \bar d)\}$ and $\tilde R = S^n \cap \{(x_1, \dots, x_n) \in D^n : D \models \varphi_R(x_1, \dots, x_n; \bar d)\}$ for each $n$-ary relation symbol $R$ of $L_0$. When $\bar p$ is empty (a scheme without parameters), $\mathbf{C}$ is *$\Sigma_k$-elementarily definable* ($\Sigma_k$-e.d.) in $\mathbf{D}$.

## Remarks

The source's claims beyond the statement above. Nies notes that this notion of definability with parameters is derived from S. Burris and R. McKenzie, *Decidability and Boolean representation*, Memoirs of the American Mathematical Society 32, no. 246, 1981 (not read; unverified), tracking quantifier alternations (p. 10), and credits the idea of defining the complements of relations separately to M. Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified) (p. 16). Nies also gives a variant of $\Sigma_k$-e.d.p. when $L_0$ does not contain equality, using indiscernibility $A/\mathrm{eq}(A)$ (pp. 17–18).

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, p. 10, and Section 3, pp. 15–16 (including equation (3)) and pp. 17–18.
