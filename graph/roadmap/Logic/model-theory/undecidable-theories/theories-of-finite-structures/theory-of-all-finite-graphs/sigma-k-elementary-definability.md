# Σₖ-schemes and Σₖ-elementary definability

Let $L_0$ and $L_1$ be finite relational languages, with $L_0$ containing equality and $L_1$ with or without equality, and let $k \geq 1$.

**$\Sigma_k$-scheme.** A *$\Sigma_k$-scheme* $s$ for defining $L_0$-structures in $L_1$-structures with a tuple $\bar{\mathbf{p}} = (p_1, \dots, p_q)$ of parameters ($q \geq 0$; when $q = 0$ the scheme has no parameters) consists of $\Sigma_k$-formulas of $L_1$ (in the sense of [hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)):

- a domain formula $\varphi_U(x; \bar{\mathbf{p}})$;
- for every $n$-ary relation symbol $R$ of $L_0$, including the binary equality symbol $=$, a pair of formulas $\varphi_R(x_1, \dots, x_n; \bar{\mathbf{p}})$ and $\varphi_{\neg R}(x_1, \dots, x_n; \bar{\mathbf{p}})$.

**Correctness formula.** For a $\Sigma_k$-scheme $s$, the *correctness formula* $\alpha(\bar{\mathbf{p}})$ is the $L_1$-formula expressing the conjunction of the following three conditions on an $L_1$-structure $D$ and a parameter tuple $\bar{\mathbf{d}} \in D^q$:

1. the defined domain $S = \{x \in D : D \models \varphi_U(x; \bar{\mathbf{d}})\}$ is nonempty;
2. for every $n$-ary relation symbol $R$ of $L_0$ (including $=$), the relations defined by $\varphi_R(-; \bar{\mathbf{d}})$ and $\varphi_{\neg R}(-; \bar{\mathbf{d}})$ are complements on $S^n$;
3. $\varphi_=(x, y; \bar{\mathbf{d}})$ defines an equivalence relation $\sim$ on $S$ that is compatible with every $\varphi_R(-; \bar{\mathbf{d}})$ and $\varphi_{\neg R}(-; \bar{\mathbf{d}})$, meaning that membership in each depends only on the $\sim$-equivalence classes of its arguments in $S$.

Because each clause is a universally quantified Boolean combination of $\Sigma_k$-formulas (with $(\exists x)\,\varphi_U(x; \bar{\mathbf{p}})$ in $\Sigma_k \subseteq \Pi_{k+1}$), $\alpha(\bar{\mathbf{p}})$ is equivalent to a $\Pi_{k+1}$-formula of $L_1$.

**$\Sigma_k$-elementary definability.** Let $\mathbf{C}$ be a class of nonempty $L_0$-structures and $\mathbf{D}$ a class of nonempty $L_1$-structures. Then $\mathbf{C}$ is *$\Sigma_k$-elementarily definable with parameters* ($\Sigma_k$-e.d.p.) in $\mathbf{D}$ if there exists a $\Sigma_k$-scheme $s$ such that, for every $A \in \mathbf{C}$, there exist $D \in \mathbf{D}$ and a tuple $\bar{\mathbf{d}} \in D^q$ with $D \models \alpha(\bar{\mathbf{d}})$ such that, setting

$$
S = \{x \in D : D \models \varphi_U(x; \bar{\mathbf{d}})\}, \qquad
\tilde{R} = S^n \cap \{(x_1, \dots, x_n) \in D^n : D \models \varphi_R(x_1, \dots, x_n; \bar{\mathbf{d}})\}
$$

for each $n$-ary relation symbol $R$ of $L_0$, and $\sim \,= \{(x, y) \in S^2 : D \models \varphi_=(x, y; \bar{\mathbf{d}})\}$, the quotient $L_0$-structure satisfies

$$
A \cong (S, (\tilde{R})_{R \text{ non-equality relation symbol of } L_0}) / {\sim}.
$$

When $s$ has no parameters ($q = 0$), $\mathbf{C}$ is *$\Sigma_k$-elementarily definable* ($\Sigma_k$-e.d.) in $\mathbf{D}$.

## Remarks

The source's claims beyond the statement above. Nies notes (p. 10) that this notion is derived from Burris and McKenzie, *Decidability and Boolean representations*, Mem. Amer. Math. Soc. 32, no. 246, 1981 (not read; unverified), refined to track quantifier alternations, and credits the idea of defining the complements of relations separately (p. 16) to Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified). On pp. 17–18, Nies also defines a variant without equality in $L_0$ by factoring out the relation $\varphi_{\mathrm{eq}}(x, y)$ of indiscernibility with respect to all relation symbols of $L_0$.

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 1, p. 10; Section 3, pp. 15–16 (including equation (3)).
