# Microscopic entropy inequalities for block averages of one-dimensional ASEP

Fix $p,q\ge0$ with $p+q=1$, and let $\mathcal L$ be the generator of the [one-dimensional simple exclusion process](asymmetric-simple-exclusion-process-definition.md). For each positive integer $N$, let $\mu^N$ be a probability measure on $\{0,1\}^{\mathbb Z}$, and let $\mathbb P^N$ be the law of the process $(\eta_t)_{t\ge0}$ with generator $N\mathcal L$ and initial distribution $\mu^N$.

Notation:

- For $l\ge0$ and $u\in\mathbb Z$, let $M_l(u)(\eta)=(2l+1)^{-1}\sum_{|v-u|\le l}\eta(v)$.
- Write $\nu^\rho$ for the Bernoulli product measure with $\nu^\rho(\eta(v)=1)=\rho$.
- Write $\mu\le\mu'$ when some coupling of $\mu$ and $\mu'$ is concentrated on pairs $(\eta,\zeta)$ with $\eta(v)\le\zeta(v)$ for all $v$.

Suppose that $\mu^N\le\nu^{\rho_0}$ for all $N$, for some $\rho_0\in(0,1]$. Let $J\ge0$ be smooth with compact support in $(0,\infty)\times\mathbb R$, let $\varepsilon>0$ and $c\in\mathbb R$, and put $q(m;c)=\operatorname{sign}(m-c)\bigl(m(1-m)-c(1-c)\bigr)$. Then

$$
\lim_{l\to\infty}\liminf_{N\to\infty}\mathbb P^N\Bigl(\int_0^\infty\frac1N\sum_{u\in\mathbb Z}\Bigl[\partial_sJ\Bigl(s,\frac uN\Bigr)\bigl|M_l(u)(\eta_s)-c\bigr|+(p-q)\,\partial_xJ\Bigl(s,\frac uN\Bigr)\,q\bigl(M_l(u)(\eta_s);c\bigr)\Bigr]ds\ge-\varepsilon\Bigr)=1 .
$$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Expansion

State the attractiveness of the exclusion process. The coupled process of §2 (p. 422) moves both coordinates together and keeps $\eta\le\zeta$, so $\mu_1\le\mu_2$ implies $\mu_1S_t\le\mu_2S_t$. State also the invariance of the measures $\nu^c$ under the dynamics (Properties 2.1(a), p. 422, credited there to Liggett).

Then state the martingale computation in Step 1 of the proof, for the coupled process started from $\mu^N\times\nu^c$ (pp. 424–428), and the estimates of Lemmas 3.2 and 3.3 (pp. 428–429).

## Sources

- F. Rezakhanlou, *Hydrodynamic limit for attractive particle systems on $\mathbb Z^d$*, Comm. Math. Phys. 140 (1991), 417–448, [DOI](https://doi.org/10.1007/BF02099130), read in the [Project Euclid copy](https://projecteuclid.org/euclid.cmp/1104248092):
  - §2, p. 422, for the order on measures, the coupled process and Properties 2.1;
  - §3, Theorem 3.1 and its proof with Lemmas 3.2 and 3.3, pp. 423–429. The theorem is stated on $\mathbb Z^d$ for attractive systems including finite-range exclusion; this page takes $d=1$ and nearest-neighbour jumps.
