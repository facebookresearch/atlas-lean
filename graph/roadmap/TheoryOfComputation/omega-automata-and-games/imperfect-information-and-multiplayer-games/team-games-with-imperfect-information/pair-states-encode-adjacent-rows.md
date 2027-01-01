# Pair states encode vertically compatible rows

Let $D$ be a finite set of domino types, and let $H,R\subseteq D\times D$ specify allowed neighbors from left to right and from bottom to top, respectively. Fix a width $\ell\ge 1$. A row $x\in D^\ell$ is horizontally consistent if $(x_j,x_{j+1})\in H$ for $1\le j<\ell$. Its singleton encoding is the word of symbols $\mathrm{s}(x_j)$, each of which gives both players observation $x_j$. A pair-state symbol $\mathrm{p}(a,b)$ is available for each $(a,b)\in R$ and gives observations $a$ and $b$ to players 1 and 2, respectively. A length-$\ell$ word of pair-state symbols is legal if each coordinate word is horizontally consistent. For horizontally consistent rows $x,y\in D^\ell$, the vertical matches for placing $x$ immediately below $y$ all hold, meaning $(x_j,y_j)\in R$ for $1\le j\le\ell$, if and only if a legal pair-state word gives player 1 the observation word of the singleton encoding of $x$ and player 2 that of $y$. This statement concerns the row interiors, without outer boundary conditions.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Berwanger and A. B. Mathew, "Infinite games with finite knowledge gaps", Information and Computation 254 (2017), pp. 217–237, doi:10.1016/j.ic.2016.10.009; arXiv:1411.5820v2, Section 4, proof of Proposition 4.2, p. 14.
