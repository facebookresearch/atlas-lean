# A stack of matching rows gives an indistinguishability chain

Let $D$ be a finite set of domino types and $H,R\subseteq D\times D$ the allowed neighbor relations from left to right and from bottom to top, respectively. Fix an integer $\ell\ge 1$. A row $x\in D^\ell$ is horizontally consistent if $(x_k,x_{k+1})\in H$ for each $1\le k<\ell$. Its singleton encoding is $\mathrm{s}(x_1)\cdots\mathrm{s}(x_\ell)$, where the symbol $\mathrm{s}(a)$ gives both players observation $a$. For each $(a,b)\in R$, the pair-state symbol $\mathrm{p}(a,b)$ gives players 1 and 2 observations $a$ and $b$, respectively. A length-$\ell$ word of pair-state symbols is legal if the sequence of first coordinates and the sequence of second coordinates are both horizontally consistent rows. A padded encoding places the same initial symbol before the word and the same terminal symbol after it; the two padding symbols are distinct from one another and from the encoding symbols, and each gives a fixed observation to each player. Player $i$'s observation word is the sequence of observations of all symbols in order, including the padding. For $i\in\{1,2\}$, write $u\sim_i v$ if the padded encodings $u$ and $v$ give player $i$ the same observation word. Let $x_1,\ldots,x_m\in D^\ell$, with $m\ge 1$, be horizontally consistent rows listed from bottom to top, and suppose $(x_{j,k},x_{j+1,k})\in R$ for every $1\le j<m$ and $1\le k\le\ell$, where $x_{j,k}$ is the entry of row $j$ in column $k$. If $\pi_j$ is the padded singleton encoding of row $x_j$, then there exist padded encodings $\rho_1,\ldots,\rho_{m-1}$ of legal pair-state words such that $\pi_j\sim_1\rho_j\sim_2\pi_{j+1}$ for every $1\le j<m$. These steps form a chain from $\pi_1$ to $\pi_m$, with no steps when $m=1$.

## Depends on

None.

## Proof depends on

- [Pair states encode vertically compatible rows](pair-states-encode-adjacent-rows.md)

## Sources

- D. Berwanger and A. B. Mathew, "Infinite games with finite knowledge gaps", Information and Computation 254 (2017), pp. 217–237, doi:10.1016/j.ic.2016.10.009; arXiv:1411.5820v2, Section 4, proof of Proposition 4.2, pp. 14–15.
