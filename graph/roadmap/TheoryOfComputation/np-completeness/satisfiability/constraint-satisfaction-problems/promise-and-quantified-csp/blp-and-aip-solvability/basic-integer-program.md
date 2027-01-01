# The basic integer program for a homomorphism

Let $\mathbb I$ and $\mathbb A$ be finite relational data with domains $I$ and $A$, respectively. A domain of size $n$ is $\{v\in\mathbb N:v<n\}$, where $\mathbb N$ includes $0$. A solution of the basic integer program $\mathrm{IP}_{\mathbb A}(\mathbb I)$ assigns a value in $\{0,1\}$ to two kinds of variables: $x_{v,a}$ for $v\in I$ and $a\in A$, and $y^R_{s,t}$ for each relation symbol $R$ of the signature of $\mathbb I$, each tuple $s\in R^{\mathbb I}$ and each tuple $t\in R^{\mathbb A}$. The values satisfy the following equations over the integers:

- for every vertex $v$ of $\mathbb I$, $\sum_{a\in A}x_{v,a}=1$;
- for every relation symbol $R$ and every tuple $s\in R^{\mathbb I}$, $\sum_{t\in R^{\mathbb A}}y^R_{s,t}=1$;
- for every such $R$ and $s$, every coordinate $i$ with $1\le i\le\operatorname{ar}(R)$ and every $a\in A$, the marginal equation

    $$
    \sum_{t\in R^{\mathbb A}\, :\, t_i=a}y^R_{s,t}=x_{s_i,a}.
    $$

The signature of $\mathbb I$ lists the arities $\operatorname{ar}(R)$ in order. In both inputs, $R$ selects the relation at the corresponding position. Relations are lists of tuples, but the sums over $t$ count each distinct tuple just once.

This definition also applies to data that are not well formed. It treats a missing relation as empty and a missing tuple coordinate as $0$. The assignments are defined on all natural-number indices and all finite lists of natural numbers, with only the constraints above. In particular, $x_{s_i,a}$ is defined even if $s_i\notin I$. For well-formed structures over a common signature, see [Feasibility of the basic integer program](basic-integer-program-feasibility.md).

## Sources

- For the equations on structures over the same signature: Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070 (not read; unverified); arXiv:2504.04639v4, §2, equation (1), p. 6. The list representation and defaults are conventions of this definition.
