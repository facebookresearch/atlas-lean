# MCSP with a fixed size threshold solves the coin problem with bias N^(-0.49)

For $0 < p < 1$ let $\mu_p$ be the product distribution on $\{0,1\}^N$ in which each bit is $1$ independently with probability $p$. A circuit $C$ *solves the $p(1-\varepsilon)$ versus $p$ coin problem with advantage $\alpha$* when $\Pr_{x \sim \mu_{p(1-\varepsilon)}}[C(x) = 1] - \Pr_{x \sim \mu_p}[C(x) = 1] \ge \alpha$.

**Theorem.** There is a constant $\alpha > 0$ such that for all large enough $n$, with $N = 2^n$, there are a size threshold $s^*$, a set of input positions, and some $\varepsilon = \Theta(N^{-0.49})$ such that the function obtained from $x \mapsto$ [$\mathrm{MCSP}(x, s^*)$](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md) by setting the inputs at those positions to $0$ solves the $(1-\varepsilon)/2$ versus $1/2$ coin problem on $N$-bit inputs with advantage $\alpha$.

## Expansion

A good expansion states Lupanov's estimates (Golovnev et al. Theorems 2.1 and 2.2) and the translation argument (Claim 2.4) as pages. It then proves the theorem as the proof of Theorem 4.1 does:
- Take $t = \lceil 2^{0.49n} \rceil$ and biases $p_i = 0.01 + 0.49\,i/t$.
- Find a consecutive pair whose expected circuit sizes differ by $\Omega(2^{0.51n}/n)$.
- Set $s^*$ halfway between those two sizes.
- Use the concentration of circuit complexity to show that $\mathrm{MCSP}(\cdot, s^*)$ separates $\mu_{p_i}$ from $\mu_{p_{i+1}}$ with constant advantage.
- Translate to the $(1-\varepsilon)/2$ versus $1/2$ problem with $\varepsilon = 1 - p_i/p_{i+1}$ by fixing inputs to $0$.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

- [Concentration of circuit complexity under product distributions](concentration-of-circuit-complexity.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *46th International Colloquium on Automata, Languages, and Programming (ICALP 2019)*, LIPIcs 132, 66:1–66:15, https://doi.org/10.4230/LIPIcs.ICALP.2019.66: the proof of Theorem 4.1, pp. 66:7–66:8 ("Hence, $\mathrm{MCSP}(x, s^*)$ can distinguish between $\mu_i$ and $\mu_{i+1}$, with a constant distinguishing probability."; "By Claim 2.4, there exists a circuit of size at most $S$ and depth at most $d$ that solves the $(1-\varepsilon)/2$ versus $1/2$ coin problem for $\varepsilon = 1 - p_i/p_{i+1} = \Theta(1/t) = \Theta(N^{-0.49})$."), and Claim 2.4 with its proof, pp. 66:5–66:6, for the coin problem, its advantage and the restriction fixing inputs to $0$.
