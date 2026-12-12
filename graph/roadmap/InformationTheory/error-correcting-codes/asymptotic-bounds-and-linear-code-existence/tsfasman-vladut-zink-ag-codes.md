# Tsfasman–Vlăduţ–Zink theorem: explicit algebraic-geometry codes beating the Gilbert–Varshamov bound

Over every finite field $\mathbb{F}_q$ with $q \ge 49$ a square, explicit families of linear error-correcting codes constructed from algebraic curves with many rational points asymptotically exceed the classical random-coding Gilbert–Varshamov bound.

**Theorem (Tsfasman, Vlăduţ, and Zink, 1982).** Let $q = p^{2r}$ be an even power of a prime $p$. There exists an explicit infinite family of linear algebraic-geometry (Goppa) codes $\{C_i\}$ over $\mathbb{F}_q$ of growing blocklength $n_i \to \infty$, rate $R_i = k_i / n_i \to R$, and relative minimum distance $\delta_i = d_i / n_i \to \delta$, achieving the Tsfasman–Vlăduţ–Zink (TVZ) bound:

$$
R + \delta \ge 1 - \frac{1}{\sqrt{q} - 1}.
$$

Whenever $q \ge 49$ (a square), the linear curve $R = 1 - \delta - (\sqrt{q} - 1)^{-1}$ lies strictly above the $q$-ary Gilbert–Varshamov curve $R_{\mathrm{GV}}(\delta) = 1 - H_q(\delta)$ on a nonempty open interval $(\delta_1, \delta_2) \subset (0, 1 - 1/q)$.

## Depends on

- [Gilbert–Varshamov bound, rate form](../bounds-on-code-size/exists-code-exp-le-card.md)
- [Asymptotic binary code rate and the classical first bound](asymptotic-binary-code-rate/asymptotic-binary-code-rate.md)

## Proof depends on

- [Gilbert–Varshamov bound, rate form](../bounds-on-code-size/exists-code-exp-le-card.md)

## Expansion

Formalize smooth projective algebraic curves $X / \mathbb{F}_q$ of genus $g$, Riemann–Roch spaces $\mathcal{L}(G)$ for divisors $G$, and algebraic-geometry (Goppa) evaluation codes $C_\mathcal{L}(D, G)$ with $D = P_1 + \cdots + P_n$ a sum of $n$ distinct $\mathbb{F}_q$-rational points disjoint from $\mathrm{supp}(G)$. Prove: (1) the Goppa parameter bound $k + d \ge n + 1 - g$ from the Riemann–Roch theorem ($\dim \mathcal{L}(G) \ge \deg G + 1 - g$ and at most $\deg G$ zeros of any nonzero function in $\mathcal{L}(G)$); (2) the Ihara / Tsfasman–Vlăduţ–Zink / Garcia–Stichtenoth explicit tower of curves over $\mathbb{F}_q$ ($q$ a square) attaining the Drinfeld–Vlăduţ limit $\lim_{i \to \infty} |X_i(\mathbb{F}_q)| / g(X_i) = \sqrt{q} - 1$; and (3) elementary real-analytic comparison of $1 - \delta - (\sqrt{q}-1)^{-1}$ with $1 - H_q(\delta)$ showing strict improvement for all squares $q \ge 49$.

## Sources

- M. A. Tsfasman, S. G. Vlăduţ, and T. Zink, "Modular curves, Shimura curves, and Goppa codes, better than Varshamov–Gilbert bound", *Mathematische Nachrichten* 109(1) (1982), 21–28.
- A. Garcia and H. Stichtenoth, "A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vlăduţ bound", *Inventiones Mathematicae* 121 (1995), 211–222.
