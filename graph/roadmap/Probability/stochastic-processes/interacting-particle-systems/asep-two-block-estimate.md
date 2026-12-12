# Two-block estimate for one-dimensional nearest-neighbour exclusion

Fix $p,q\ge0$ with $p+q=1$, let $\mathcal L$ be the generator of the [one-dimensional simple exclusion process](asymmetric-simple-exclusion-process-definition.md), and let $\mathbb P^N$ be the law of the process $(\eta_t)_{t\ge0}$ with generator $N\mathcal L$ and initial distribution $\mu^N$.

Let $\rho\in L^\infty(\mathbb R)$, and suppose that each $\mu^N$ is a product measure with $\mu^N(\eta(u)=1)=\rho_{u,N}$, where $\lim_{N\to\infty}\int_{|x|\le k}|\rho_{[xN],N}-\rho(x)|\,dx=0$ for every $k>0$. For $r\ge0$ and $u\in\mathbb Z$, let $M_r(u)(\eta)$ be the average of $\eta$ over the sites $v$ with $|v-u|\le r$. Then for every $k,t,\delta>0$, with $l$ running over the integers,

$$
\lim_{\varepsilon\to0}\limsup_{l\to\infty}\limsup_{N\to\infty}\frac1N\sum_{|u|\le kN}\mathbb P^N\bigl(|M_l(u)(\eta_t)-M_{N\varepsilon}(u)(\eta_t)|>\delta\bigr)=0 .
$$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Expansion

State the following, from §6 of the source:

- For a continuous density, the coupling of the product measure (6.2) with an equilibrium $\nu^c$ that orders the two configurations according to the sign of $\rho(u/N)-c$ (p. 439).
- Finite cross values and admissible densities (Definitions 6.3 and 6.4, p. 439).
- The number of sign changes of $\eta_t-\zeta_t$ does not increase under the coupled nearest-neighbour dynamics (Lemma 6.5, p. 440).
- The estimate for admissible densities, including (6.5) (Lemma 6.6, pp. 440–441).
- The extensions, first to integrable and then to bounded densities, by the couplings of §5 (p. 441).

## Sources

- F. Rezakhanlou, *Hydrodynamic limit for attractive particle systems on $\mathbb Z^d$*, Comm. Math. Phys. 140 (1991), 417–448, [DOI](https://doi.org/10.1007/BF02099130), read in the [Project Euclid copy](https://projecteuclid.org/euclid.cmp/1104248092), §6, Assumption 6.1 ($d=1$ and $p(1)+p(-1)=1$) and Lemma 6.2 with its proof, pp. 438–441. Here the sites $u$ with $|u|\le kN$ are the source's cube $T_{kN}$.
