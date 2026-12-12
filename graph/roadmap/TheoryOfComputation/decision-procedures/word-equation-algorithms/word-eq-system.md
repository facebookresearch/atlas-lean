# Diophantine system of a word equation over two letters

For a word equation $L = R$ over
the letters `0` and `1` of `Fin 2` with unknowns in $V$, let $\alpha_x$ be, for each unknown $x$,
the $2 \times 2$ matrix whose entries are the variables $\alpha_{x,i,j}$, for $i, j$ in `Fin 2`, and
let $P_L$ and $P_R$ be the products obtained from $L$ and $R$ by replacing `0` by
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, `1` by
$\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ and each unknown $x$ by $\alpha_x$. The system is
the family of integer polynomials in the variables $\alpha_{x,i,j}$ indexed by
$V \oplus (\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2)$: $\det \alpha_x - 1$ for each unknown $x$,
and $(P_L)_{ij} - (P_R)_{ij}$ for each position $(i, j)$.

## Sources

- V. Diekert, "Makanin's Algorithm", Chapter 12 of M. Lothaire, _Algebraic Combinatorics on Words_, Cambridge University Press (2002); numbering of the Stuttgart report 1998/02 (the version read): Section 6 (Notes), p. 37.
