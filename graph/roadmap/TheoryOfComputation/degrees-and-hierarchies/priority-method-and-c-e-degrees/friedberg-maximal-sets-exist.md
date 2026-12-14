# Friedberg's existence theorem for maximal sets

There is a maximal computably enumerable set: a coinfinite c.e. set whose c.e. supersets are, up to finite difference, only itself and cofinite sets.

**Theorem (Friedberg, 1958).** Fix an acceptable numbering $(\varphi_e)_{e \in \mathbb{N}}$ of the partial computable functions and let $W_e = \operatorname{dom} \varphi_e$; a set $A \subseteq \mathbb{N}$ is c.e. if $A = W_e$ for some $e$, and $\le_T$, $\equiv_T$ denote Turing reducibility and equivalence. There is a c.e. set $M$ such that $\mathbb{N} \setminus M$ is infinite and for every $e$, either $W_e \setminus M$ is finite or $\mathbb{N} \setminus (M \cup W_e)$ is finite.

## Expansion

List the complement of $M$ in increasing order as markers $a^s_0 < a^s_1 < \cdots$ at each stage. The $e$-state of an element $x$ at stage $s$ is the binary string recording, for $i \le e$, whether $x \in W_{i,s}$. Whenever a marker $a_n$ can be moved to a later element of the complement with a strictly higher $e$-state for some $e \le n$ (higher in the lexicographic order), enumerate the elements in between into $M$ and move the marker. Each marker moves finitely often, so the complement is infinite, and in the limit the $e$-states of the elements of the complement are eventually constant for each $e$, which gives maximality.

Key unstated prerequisites needed before this node is ready for formalization:

- Uniform computable enumerations $W_{e,s}$ of the c.e. sets
- The $e$-state construction and its marker-moving argument
- Simple and immune sets

## Depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [Immune set](../productive-creative-simple-and-immune-sets/immune.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [Immune set](../productive-creative-simple-and-immune-sets/immune.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- R. M. Friedberg, "Three theorems on recursive enumeration. I. Decomposition. II. Maximal set. III. Enumeration without duplication", *Journal of Symbolic Logic* 23 (1958), 309–316, [https://doi.org/10.2307/2964290](https://doi.org/10.2307/2964290) (Theorem II).
