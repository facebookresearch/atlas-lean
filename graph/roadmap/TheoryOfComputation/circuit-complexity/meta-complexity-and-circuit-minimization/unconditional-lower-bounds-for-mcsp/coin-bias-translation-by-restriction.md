# Translating coin biases by fixing inputs to zero

Let $N\ge 1$ be an integer, let $0<a\le b<1$ and $0<\eta<1$, and let $F:\{0,1\}^N\to\{0,1\}$. For $r\in[0,1]$, let $P_r$ be the law of $N$ independent bits, each equal to $1$ with probability $r$. For a Boolean function $G$ on these bits, write $\Delta_r(G)=\Pr_{X\sim P_{r(1-\eta)}}[G(X)=1]-\Pr_{X\sim P_r}[G(X)=1]$. There is a subset $J\subseteq\{1,\ldots,N\}$ such that, if $R_J(x)$ replaces $x_j$ by $0$ for $j\in J$ and leaves the other coordinates unchanged, then $\Delta_b(F\circ R_J)\ge\Delta_a(F)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, and Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", International Colloquium on Automata, Languages, and Programming (ICALP), 2019, doi:10.4230/LIPIcs.ICALP.2019.66, Section 2.3, Claim 2.4 and its proof, pp. 66:5–66:6.
