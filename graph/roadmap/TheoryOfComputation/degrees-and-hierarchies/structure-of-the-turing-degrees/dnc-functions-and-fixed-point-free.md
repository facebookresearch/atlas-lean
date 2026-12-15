# Diagonally noncomputable functions and fixed-point-free functions

A set computes a diagonally noncomputable function if and only if it computes a fixed-point-free function, so the two notions define the same class of Turing degrees.

**Theorem (Jockusch, Lerman, Soare and Solovay, 1989).** Fix an acceptable numbering $(\varphi_e)_{e \in \mathbb{N}}$ of the partial computable functions and let $W_e = \operatorname{dom} \varphi_e$; a set $A \subseteq \mathbb{N}$ is c.e. if $A = W_e$ for some $e$, and $\le_T$, $\equiv_T$ denote Turing reducibility and equivalence. A total function $g : \mathbb{N} \to \mathbb{N}$ is *diagonally noncomputable* (DNC) if $g(e) \ne \varphi_e(e)$ for every $e$ with $\varphi_e(e)$ defined, and a total $f$ is *fixed-point free* if $W_{f(e)} \ne W_e$ for every $e$. For every set $A \subseteq \mathbb{N}$, $A$ computes a DNC function if and only if $A$ computes a fixed-point-free function.

## Expansion

From a fixed-point-free $f \le_T A$: by the s-m-n theorem take a total computable $h$ with $W_{h(e)} = W_{\varphi_e(e)}$ when $\varphi_e(e)$ is defined and $W_{h(e)} = \emptyset$ otherwise, and put $g(e) = f(h(e))$. If $\varphi_e(e) = i$, then $W_{g(e)} = W_{f(h(e))} \ne W_{h(e)} = W_i$, so $g(e) \ne i$; thus $g \le_T A$ is DNC.

From a DNC function $g \le_T A$: take a total computable $j$ such that $\varphi_{j(e)}(x)$ is the first element enumerated into $W_e$ (undefined if $W_e = \emptyset$), and a total computable $c$ with $W_{c(m)} = \{m\}$, and put $f(e) = c(g(j(e)))$. If $W_{f(e)} = W_e$, then $W_e = \{g(j(e))\}$, so its first element is $g(j(e)) = \varphi_{j(e)}(j(e))$, contradicting that $g$ is DNC. Both reductions are uniform and relativize.

Key unstated prerequisites needed before this node is ready for formalization:

- The s-m-n theorem for acceptable numberings
- Uniform enumerations $W_{e,s}$ of the c.e. sets
- Turing reducibility of total functions

## Depends on

- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Sources

- C. G. Jockusch Jr., M. Lerman, R. I. Soare and R. M. Solovay, "Recursively enumerable sets modulo iterated jumps and extensions of Arslanov's completeness criterion", *Journal of Symbolic Logic* 54 (1989), 1288–1323, [https://doi.org/10.2307/2274816](https://doi.org/10.2307/2274816) (equivalence of DNC and fixed-point-free functions).
