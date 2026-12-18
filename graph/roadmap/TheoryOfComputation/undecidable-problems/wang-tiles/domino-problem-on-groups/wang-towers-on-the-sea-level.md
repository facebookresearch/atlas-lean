# Wang towers on the sea-level subgroup

Let $D$ be a finite set of colors and $B\subseteq D^{\{N,E,S,W\}}$ a Wang tileset, with the four labels denoting north, east, south and west. A coloring $x:\mathcal S\to B$ is a Wang tower if there is a single bit sequence $b:\mathbb Z+\tfrac12\to\{0,1\}$ such that the following holds at every integer scale $n\ge 0$. Transport $x|_{\mathcal S_n}$ by the binary coordinate map $\eta_{b,n}\times\nu_{b,n}$ to a coloring $T_n$ of $\{0,\ldots,2^n-1\}^2$. For integer indices $0\le i<2^n-1$ and $0\le j<2^n$, require $T_n(i,j)_E=T_n(i+1,j)_W$. For $0\le i<2^n$ and $0\le j<2^n-1$, require $T_n(i,j)_N=T_n(i,j+1)_S$. The restrictions are compatible: $T_n$ is the quadrant of $T_{n+1}$ with lower-left corner $\bigl(2^n b(-n-\tfrac12),2^n b(n+\tfrac12)\bigr)$, read in coordinates relative to that corner.

## Depends on

- [Finite sea-level lamp subgroups](finite-sea-level-lamp-subgroups.md)
- [Binary coordinates on finite lamp squares](binary-coordinates-on-lamp-squares.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Equation (4) and Definition 5.1.
