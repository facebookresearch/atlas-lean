# Resolution counterparts of finite logics

A *resolution proof system* on a finite signature $\Sigma$ is a pair $\mathrm{Rs} = (\mathcal{A}, \mathcal{F})$ of a finite $\Sigma$-algebra $\mathcal{A}$ of *verifiers* and an upward-closed family $\mathcal{F} \subseteq \mathcal{P}(|\mathcal{A}|)$ of inconsistent verifier sets. It is a *resolution counterpart* of a logic $\mathcal{L}$ when refutability in $\mathrm{Rs}$ captures finite entailment in $\mathcal{L}$.

Let $V = |\mathcal{A}|$ be the finite carrier of $\mathcal{A}$. Formulas of $\mathrm{Rs}$ are built over propositional variables together with constants naming the verifiers $v \in V$. The deduction mechanism of $\mathrm{Rs}$ consists of two families of rules:

- *Resolution rule*: from formulas $\alpha_0(p), \dots, \alpha_{n-1}(p)$ containing a variable $p$, infer $\alpha_0(v_0) \vee \dots \vee \alpha_{n-1}(v_{n-1})$ whenever $V = \{v_0, \dots, v_{n-1}\}$ (with $n = |V|$), together with any $k$-ary disjunctive form indexed by $V$.
- *Transformation rules*: for each $m$-ary connective $f \in \Sigma$ and verifiers $v_1, \dots, v_m \in V$, replace the subformula $f(v_1, \dots, v_m)$ by its value $f^{\mathcal{A}}(v_1, \dots, v_m) \in V$.

A finite set of formulas $X$ is *refutable* in $\mathrm{Rs}$ if a subset $F \in \mathcal{F}$ of verifier constants is derivable from $X$. The system $\mathrm{Rs}$ is a *resolution counterpart* of a propositional logic $\mathcal{L}$ if there exists a family of verifier sets encoding premises and conclusion such that for every finite set $X$ and formula $\varphi$,

$$X \vdash_{\mathcal{L}} \varphi \iff \text{the encoded refutation problem for } (X, \varphi) \text{ is refutable in } \mathrm{Rs}.$$

## Depends on

- [Strongly finite logics and logical matrices](strongly-finite-logics-and-logical-matrices.md)

## Proof depends on

None.

## Sources

- Z. Stachniak, *Resolution Proof Systems: An Algebraic Theory*, Kluwer Academic Publishers, 1996, [DOI 10.1007/978-94-015-8622-1](https://doi.org/10.1007/978-94-015-8622-1), Chapters 2 and 3.
