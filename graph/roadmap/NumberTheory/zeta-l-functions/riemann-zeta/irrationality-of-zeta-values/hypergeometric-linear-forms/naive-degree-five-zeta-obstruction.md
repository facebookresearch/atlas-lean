# Degree-five exponential threshold obstruction for $\zeta(5)$

For the degree-$5$ Ball–Rivoal family ($a = 6$, largest odd zeta value $\zeta(5)$) at $z = 1$, the two admissible choices $r \in \{1, 2\}$ fail to isolate the irrationality of $\zeta(5)$ under the uncancelled exponential criterion.

At $r = 1$, the unique root $s_0 \approx 0.506376 \in (1/2, 1)$ of $Q_{1, 6, 1}(s) = s^8 - 2s^7 + 2s - 1$ gives $\phi_{1, 6, 1} = 0.00168896\dots = (592.079\dots)^{-1}$ (corresponding to Vasilyev's $5$-fold multiple integral; Fischler 2004, §2.4.2), so $e^5 \phi_{1, 6, 1} \approx 0.2507 < 1$, but the linear form $S_n(1) = P_0(1) + P_3(1)\zeta(3) + P_5(1)\zeta(5)$ retains a $\zeta(3)$ term and does not isolate $\zeta(5)$.

At $r = 2$, the unique root $s_0 \approx 0.717914 \in (2/3, 1)$ of $Q_{2, 6, 1}(s) = 2s^8 - 3s^7 + 3s - 2$ gives

$$
\phi_{2, 6, 1} = (3 s_0 - 2)^2 (3 - 2 s_0)^3 (1 - s_0)^2 = 0.00719778\dots = (138.9316\dots)^{-1},
$$

so the prime-number-theorem denominator growth $e^5 \approx 148.4132$ exceeds the inverse decay factor $138.9316$:

$$
e^5 \phi_{2, 6, 1} \approx 1.06825 > 1 \qquad\text{and}\qquad e^6 \phi_{2, 6, 1} \approx 2.90379 > 1.
$$

Consequently, $d_n^5 S_n(1) \to \infty$ exponentially at $r = 2$, so the uncancelled degree-$5$ Ball–Rivoal construction fails the exponential irrationality criterion.

## Remarks

Eliminating $\zeta(3)$ via higher-order derivatives ($r = 3$ in Zudilin's framework) still requires higher-order hypergeometric arithmetic cancellation $\Phi_n$ and higher odd weights ($q \ge 13$); even with $\Phi_n$, Zudilin's search over integer directions with $\eta_0 \le 120$ finds no solution for $q \in \{7, 9, 11\}$ (Zudilin 2004, §8).

## Depends on

- [Partial-fraction linear form in odd zeta values for the Ball–Rivoal series](ball-rivoal-odd-zeta-linear-form.md)
- [Asymptotic decay of the Ball–Rivoal hypergeometric series](ball-rivoal-saddle-point-asymptotics.md)

## Proof depends on

- [Partial-fraction linear form in odd zeta values for the Ball–Rivoal series](ball-rivoal-odd-zeta-linear-form.md)
- [Asymptotic decay of the Ball–Rivoal hypergeometric series](ball-rivoal-saddle-point-asymptotics.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Proof route

Instantiate the Ball–Rivoal linear-form and asymptotic lemmas at $a = 6, z = 1$ for $r = 1$ and $r = 2$. At $r = 2$, $Q_{2,6,1}(0.7179) < 0 < Q_{2,6,1}(0.7180)$ brackets the unique root $s_0 \in (2/3, 1)$, and evaluating $\phi_{2,6,1} = (3s_0 - 2)^2(3 - 2s_0)^3(1 - s_0)^2$ on that interval certifies $\phi_{2,6,1} > 0.00719 > e^{-5} \approx 0.006738$, whence $e^5 \phi_{2,6,1} > 1$ and $d_n^5 |S_n(1)| = (e^5 \phi_{2,6,1} + o(1))^n \to \infty$.

## Sources

- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, Lemme 3.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), Proposition 1, Lemme 1, and §2.4.2.
- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §8.
