# The bounded Set Cover problem

Fix a positive integer $r$. An instance gives a positive integer $n$ in unary and a family $\mathcal S$ of nonempty subsets of $[n]=\{1,\ldots,n\}$. The sets together must cover $[n]$, and each $S\in\mathcal S$ must satisfy $|S|\le r$. The output $\operatorname{cover}([n],\mathcal S)$ is the least number of members of $\mathcal S$ whose union is $[n]$. The bound $r$ is on the size of a set, not on the number of sets containing a given element.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Definition 7 and the preceding paragraph, p. 22:14.
