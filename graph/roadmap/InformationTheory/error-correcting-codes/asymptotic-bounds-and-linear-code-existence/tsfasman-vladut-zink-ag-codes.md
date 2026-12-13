# Tsfasman–Vlăduţ–Zink theorem: algebraic-geometry codes beating the Gilbert–Varshamov bound

Over every finite field $\mathbb{F}_q$ with $q$ a square, algebraic-geometry codes achieve the linear asymptotic rate–distance tradeoff $R \ge 1 - \delta - (\sqrt{q} - 1)^{-1}$ for every prescribed relative distance $\delta$, strictly exceeding the classical Gilbert–Varshamov bound whenever $q \ge 49$.

**Theorem (Tsfasman, Vlăduţ, and Zink, 1982; Ihara, 1981; Garcia and Stichtenoth, 1995).** Let $q = p^{2r}$ be any even power of a prime $p$ (a square prime power; Tsfasman, Vlăduţ, and Zink proved the result for $q = p^2$ and $p^4$ via modular and Shimura curves, with all squares $q = p^{2r}$ covered by Ihara, 1981 and explicitly via Artin–Schreier function-field towers by Garcia and Stichtenoth, 1995). Then for **every** prescribed relative distance $\delta \in \left(0, 1 - \frac{1}{\sqrt{q} - 1}\right)$, there exists a family of linear algebraic-geometry (Goppa) codes $\{C_i\}_{i \ge 1}$ over $\mathbb{F}_q$ with blocklengths $n_i \to \infty$, dimensions $k_i$, and minimum distances $d_i$ satisfying

$$
\liminf_{i \to \infty} \frac{d_i}{n_i} \ge \delta \qquad \text{and} \qquad \liminf_{i \to \infty} \frac{k_i}{n_i} \ge 1 - \delta - \frac{1}{\sqrt{q} - 1}
$$

(equivalently, $\alpha_q^{\mathrm{lin}}(\delta) \ge 1 - \delta - (\sqrt{q} - 1)^{-1}$ for every $\delta \in (0, 1 - (\sqrt{q} - 1)^{-1})$).

Let $H_q(x) = x \log_q(q - 1) - x \log_q x - (1 - x) \log_q(1 - x)$ be the $q$-ary entropy function (for $x \in (0, 1 - 1/q)$). Whenever $q \ge 49$ is a square, the linear bound $1 - \delta - (\sqrt{q} - 1)^{-1}$ lies strictly above the $q$-ary Gilbert–Varshamov curve $R_{\mathrm{GV}}(\delta) = 1 - H_q(\delta)$ on a nonempty open interval $(\delta_1, \delta_2) \subset (0, 1 - 1/q)$.

## Depends on

- [Gilbert–Varshamov bound, rate form](../bounds-on-code-size/exists-code-exp-le-card.md)

## Proof depends on

None.

## Expansion

Formalize smooth projective algebraic curves $X / \mathbb{F}_q$ of genus $g$, Riemann–Roch spaces $\mathcal{L}(G)$ for divisors $G$, and algebraic-geometry (Goppa) evaluation codes $C_\mathcal{L}(D, G)$ with $D = P_1 + \cdots + P_n$ a sum of $n$ distinct $\mathbb{F}_q$-rational points disjoint from $\mathrm{supp}(G)$ (Stichtenoth, 2009, Chapter 8, §8.4). Prove: (1) the Goppa parameter bound $k + d \ge n + 1 - g$ from the Riemann–Roch theorem ($\dim \mathcal{L}(G) \ge \deg G + 1 - g$ and at most $\deg G$ zeros of any nonzero function in $\mathcal{L}(G)$), letting $\deg G = \lfloor (1 - \delta) n \rfloor$ for any prescribed $\delta$; (2) the Garcia–Stichtenoth explicit tower of Artin–Schreier function fields over $\mathbb{F}_q$ (any square $q$) attaining the Drinfeld–Vlăduţ limit $\lim_{i \to \infty} |X_i(\mathbb{F}_q)| / g(X_i) = \sqrt{q} - 1$; and (3) elementary real-analytic comparison of $1 - \delta - (\sqrt{q}-1)^{-1}$ with $1 - H_q(\delta)$ showing strict improvement on a nonempty open interval for all squares $q \ge 49$.

## Sources

- M. A. Tsfasman, S. G. Vlăduţ, and T. Zink, "Modular curves, Shimura curves, and Goppa codes, better than Varshamov–Gilbert bound", *Mathematische Nachrichten* 109(1) (1982), 21–28.
- Y. Ihara, "Some remarks on the number of rational points of algebraic curves over finite fields", *Journal of the Faculty of Science, University of Tokyo, Section IA* 28(3) (1981), 721–724.
- A. Garcia and H. Stichtenoth, "A tower of Artin–Schreier extensions of function fields attaining the Drinfeld–Vlăduţ bound", *Inventiones Mathematicae* 121 (1995), 211–222.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Section 8.4.
