# Componentwise-minimal natural solution of an integer linear system

Let $r\ge 1$ and $m,p\ge 0$ be integers. Fix $A\in\mathbb{Z}^{m\times r}$, $C\in\mathbb{Z}^{p\times r}$, $b\in\mathbb{Z}^m$, and $d\in\mathbb{Z}^p$. A natural solution is a vector $x\in\mathbb{Z}_{\ge 0}^r$ satisfying $Ax=b$ and $Cx\ge d$, with the inequality interpreted coordinatewise. A block of constraints with zero rows imposes no condition.

For $x,y\in\mathbb{Z}_{\ge 0}^r$, write $y\preceq x$ if $y_j\le x_j$ for every $j\in\{1,\ldots,r\}$. A natural solution $x$ is componentwise minimal if every natural solution $y$ of the same system with $y\preceq x$ equals $x$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; Section 8, equations (5a)–(5b) and the definition immediately preceding Lemma 36; mixed-system notation in Claim 5.
