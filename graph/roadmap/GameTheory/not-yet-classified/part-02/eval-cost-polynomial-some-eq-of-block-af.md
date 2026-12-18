# Block-affine polynomials are realized as expected pure-strategy costs

Let finitely many
players have finite nonempty action sets $S_i$, and take a real variable $x_{j,b}$ for each player
$j$ and action $b \in S_j$. For each player $i$ and action $a \in S_i$ let $g_{i,a}$ be a real
polynomial in these variables that is affine in each block $(x_{j,b})_{b \in S_j}$ (each of its
monomials has total degree at most $1$ in the variables of each player $j$) and does not involve
player $i$'s variables. Let a game have the costs $c_i(s) = g_{i, s_i}(e_s)$ at pure profiles $s$,
where $e_s$ is the vertex with $x_{j,b} = 1$ if $b = s_j$ and $0$ otherwise. Then

1. for every vector $x$ of real weights, possibly negative, whose blocks each sum to $1$, the
   expected cost $\sum_{s : s_i = a} c_i(s) \prod_{j \ne i} x_{j, s_j}$ of the pure action $a$ to
   player $i$ (`costPolynomial`) equals $g_{i,a}(x)$;
2. a vector $x$ is the profile of weights of a totally mixed Nash equilibrium of the game
   (`IsTotallyMixedNash`) exactly when $x_{i,a} > 0$ for all $i$ and $a$, $\sum_a x_{i,a} = 1$ for
   every $i$, and $g_{i,a}(x) = g_{i,b}(x)$ for every player $i$ and all actions $a$, $b$ of $i$.

Source's version: Datta's Lemma 4 is stated for payoffs $u_i$ rather than costs. With
$s_{k0}, s_{k1}, \dots$ the pure strategies of player $k$, $\sigma_k(s_{kj})$ their weights and
$\sigma_{-i}$ the mixed profile of the players other than $i$, it prescribes the coefficients of
the differences $u_i(s_{ij}, \sigma_{-i}) - u_i(s_{i0}, \sigma_{-i})$, written in the weights
$\sigma_k(s_{kj})$, $j \ge 1$, after substituting
$\sigma_k(s_{k0}) = 1 - \sum_{j \ge 1} \sigma_k(s_{kj})$, and sets each player's payoff to $0$ at
her first pure strategy; its proof changes between the two bases of monomials. Here each pure
action's expected cost is prescribed, by the values at the vertices, and the proof, by
multilinear interpolation, is derived here.

## Sources

- Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research 28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §3, Lemma 4 and its proof.
