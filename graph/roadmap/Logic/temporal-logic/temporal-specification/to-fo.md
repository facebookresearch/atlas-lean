# First-order translation of LTL

Let $v$ be a valuation of atoms on the letters of a finite
alphabet $\Sigma$. The first-order translation $\varphi^*(x)$ of an LTL formula $\varphi$, a
formula of first-order logic of order over $\Sigma$ with one free variable $x$, is defined by
recursion on $\varphi$, at any term $t$ in place of $x$: an atom $p$ becomes the disjunction of
$P_a(t)$ over the letters $a$ at which $v$ makes $p$ true; $\top$, $\neg$ and $\wedge$ become
themselves; $(\mathsf{X}\,\varphi)^*(t)$ is
$\exists y\,(t < y \wedge \neg \exists z\,(t < z \wedge z < y) \wedge \varphi^*(y))$; and
$(\varphi \mathbin{\mathsf{U}} \psi)^*(t)$ is
$\exists y\,((t < y \vee t = y) \wedge \psi^*(y) \wedge
\forall z\,(((t < z \vee t = z) \wedge z < y) \to \varphi^*(z)))$, where each quantifier binds
a fresh variable.

## Sources

- A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science 10(1:14) (2014), numbering of arXiv:1401.2580v3 (the version read): §2.1 and Theorem 2.1(1); the clauses for atoms (through the letters), next and non-strict until are derived here.
