# Belief propagation with ordered-statistics decoding (BP+OSD) for quantum LDPC codes

Belief propagation with ordered-statistics post-processing (BP+OSD) is a decoder for CSS quantum LDPC codes: message-passing belief propagation on the Tanner graph of a parity-check matrix produces per-bit soft decisions, and whenever its hard decision does not reproduce the syndrome, ordered-statistics decoding uses those soft decisions to choose a set of linearly independent columns of the parity-check matrix on which it solves the syndrome equation.

Let $H \in \mathbb{F}_2^{m \times n}$ be a sparse parity-check matrix ($H_Z$ for $X$-errors or $H_X$ for $Z$-errors) of a CSS quantum LDPC code of blocklength $n$, let $p = (p_1, \dots, p_n) \in (0, 1/2)^n$ be prior bit-error probabilities, and let $\sigma \in \mathbb{F}_2^m$ be an observed syndrome. The matrix $H$ need not have full rank: its rank $r = \operatorname{rank}(H)$ may be smaller than $m$.

**(1) Belief propagation stage.** Run iterative sum-product (or min-sum) message passing for up to $T_{\max} \ge 1$ rounds on the Tanner graph of $H$ to estimate the posterior log-likelihood ratios $\ell_j = \ln\bigl((1 - \hat{p}_j)/\hat{p}_j\bigr)$ and hard-decision vector $\hat{e}^{\mathrm{BP}} \in \mathbb{F}_2^n$. If $H \hat{e}^{\mathrm{BP}} = \sigma$, return $\hat{e}^{\mathrm{BP}}$.

**(2) Ordered-statistics post-processing.** Otherwise, the posterior error probabilities $\hat{p}_j$ fix an order of the bit indices; the first $r$ linearly independent columns of $H$ in that order form a set $S$, with complement $T$, and the decoder solves $H e = \sigma$ after fixing $e_T$. The submatrix $H_S$ is an $m \times r$ matrix of full column rank, square only when $r = m$; for $\sigma$ in the column space of $H$, each choice of $e_T$ determines exactly one $e_S$ with $H_S e_S = \sigma + H_T e_T$. The two sources order and fix the bits differently:

- Roffe et al. (OSD-0 and OSD-CS) order the bits from most to least likely to have been flipped according to $\hat{p}_j$ and set $e_T = 0$. The combination sweep OSD-CS also tries every weight-one configuration of $e_T$ and every weight-two configuration within the first $\lambda$ bits of $e_T$, sorted by the soft decisions, and keeps the solution of lowest Hamming weight.
- Panteleev and Kalachev (OSD-$w$) take the hard decisions $\hat{e}_j$, equal to $1$ exactly when $\hat{p}_j > 1/2$, and order the bits by increasing reliability $\rho_j = \max(\hat{p}_j, 1 - \hat{p}_j)$, the probability that $\hat{e}_j$ is correct, so that $S$ is the least reliable basis of the column space of $H$ and its complement $I = T$ is the most reliable information set. Gaussian elimination reduces $H e = \sigma$ to $\tilde{H} e = \tilde{\sigma}$ with $\tilde{H}_S$ the $r \times r$ identity matrix, and OSD-$0$ returns the unique $e$ with $e_I = \hat{e}_I$ and $H e = \sigma$; OSD-$w$ tries all $2^w$ values of the $w$ least reliable positions of $I$ and keeps an error vector of minimum target weight.

Degeneracy motivates the post-processing: when the syndrome equation has two minimum-weight solutions $x_1$ and $x_2$, belief propagation can assign high probability to both (a split belief) and output $x_1 + x_2$, whose syndrome is $0 \ne \sigma$, so it does not converge (Roffe et al.). Each choice of $S$ gives a unique solution, which removes this ambiguity, and every OSD output satisfies $H e = \sigma$. The Gaussian elimination takes time $O(n^3)$, so OSD-$0$ costs $O(n^3)$ (Panteleev–Kalachev). Roffe et al. demonstrate BP+OSD on quantum LDPC codes obtained from the hypergraph product, including toric codes, and conjecture that it applies more generally to quantum LDPC codes constructed by other methods.

## Depends on

- [Quantum LDPC code families and asymptotically good quantum codes](../homological-quantum-ldpc-codes/quantum-ldpc-code-families-and-good-codes.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)

## Proof depends on

None.

## Sources

- P. Panteleev and G. Kalachev, *Degenerate quantum LDPC codes with good finite length performance*, Quantum 5 (2021), 585, Section 2.2 (parity-check matrices need not have full rank) and Section 3.1 (equations (8)–(11) and Algorithm 1: reliabilities, the least reliable basis and most reliable information set, OSD-$w$, the $O(n^3)$ elimination), read as arXiv:1904.02703v3. <https://doi.org/10.22331/q-2021-11-22-585>
- J. Roffe, D. R. White, S. Burton and E. Campbell, *Decoding across the quantum low-density parity-check code landscape*, Phys. Rev. Research 2 (2020), 043423, Section V (split beliefs; OSD-0; higher-order OSD, equation (8); the combination sweep) and Section VII (the conjecture on other code families), read as arXiv:2005.07016v2. <https://doi.org/10.1103/PhysRevResearch.2.043423>
