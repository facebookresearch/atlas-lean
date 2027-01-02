# μ-expressions and their language model

Fix a finite alphabet $\Sigma$ and a countable supply of variables disjoint from it. A μ-expression is a finite term of the form

$$
e ::= 0 \mid 1 \mid a \mid x \mid (e+e) \mid (e\cdot e) \mid \mu x\,e,
$$

where $a\in\Sigma$, $x$ is a variable and $\mu x$ binds $x$ in its body. An expression is closed if it has no free variables. The identity-free syntax omits $1$.

An assignment $\rho$ sends variables to languages over $\Sigma$. Write $\mathcal L_\rho(e)$ for the language of $e$. Interpret $0$ as $\varnothing$, $1$ as $\{\epsilon\}$ with $\epsilon$ the empty word, $a$ as $\{a\}$ and $x$ as $\rho(x)$. Addition is union and multiplication is concatenation in the indicated order. The binder denotes the least fixed point under inclusion:

$$
\mathcal L_\rho(\mu x\,e) =
\bigcap\{A\subseteq\Sigma^* : \mathcal L_{\rho[x\mapsto A]}(e)\subseteq A\},
$$

where $\rho[x\mapsto A]$ changes only the value of $x$.

## Depends on

- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

None.

## Sources

Section 2:

- A. Das, A. De and S. L. Kuznetsov, "Undecidability for semirings with fixed points", in *11th International Conference on Formal Structures for Computation and Deduction (FSCD 2026)*, Leibniz International Proceedings in Informatics, Schloss Dagstuhl, 2026, article 15, doi:10.4230/LIPIcs.FSCD.2026.15; read as arXiv:2512.19401v1 ("Undecidability of theories of semirings with fixed points"), <https://arxiv.org/abs/2512.19401v1>: Section 2 (μ-expressions, the language model and the theories), Theorems 18, 20, 24 and 37, Corollaries 28 and 38 of arXiv:2512.19401v1.
