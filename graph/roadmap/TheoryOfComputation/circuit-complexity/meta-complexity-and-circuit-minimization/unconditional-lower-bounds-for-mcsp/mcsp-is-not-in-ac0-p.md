# MCSP is not in AC0[p]

For every prime $p$, deciding MCSP on $N$-bit truth tables with depth-$d$ $\mathrm{AC}^0[p]$ circuits requires size $\exp(\Omega(N^{0.49/(d-1)}))$. So MCSP is not in $\mathrm{AC}^0[p]$, and in particular not in $\mathrm{AC}^0[2]$.

**Theorem (Golovnev–Ilango–Impagliazzo–Kabanets–Kolokolova–Tal).** Let $p\ge2$ be a prime. For every depth $d$ and all large enough $N=2^n$, every depth-$d$ $\mathrm{AC}^0[p]$ circuit computing MCSP on $N$-bit truth tables (with the size parameter as a second input) has size

$$\exp\left(\Omega\left(N^{0.49/(d-1)}\right)\right).$$

The source states the bound for every depth $d>0$; it is meaningful for $d\ge2$, where $d-1\ge1$.

The *coin problem* with bias $\varepsilon$ asks to distinguish $N$ independent bits that are each $1$ with probability $1/2$ from bits that are each $1$ with probability $1/2-\varepsilon$, with constant advantage. The sharpened coin-problem lower bound quoted as Theorem 2.6 states that any depth-$d$ $\mathrm{AC}^0[p]$ circuit solving it has size at least $\exp(\Omega((1/\varepsilon)^{1/(d-1)}))$.

## Expansion

Take $t=\lceil 2^{0.49n}\rceil$ and biases $p_i=0.01+0.49\,i/t$ for $0\le i\le t$, with product distributions $\mu_i$ and expected circuit sizes $s_i$. Lupanov's estimates give $s_t\ge0.9\cdot2^n/n$ and $s_0\le0.1\cdot2^n/n$, so some consecutive pair has $s_{i+1}-s_i\ge\Omega(2^{0.51n}/n)$, far above the concentration window $\sqrt{N}\,n^2$. With threshold $s^*=(s_i+s_{i+1})/2$, $\mathrm{MCSP}(\cdot,s^*)$ separates $\mu_i$ from $\mu_{i+1}$ with constant advantage. Randomly zeroing coordinates turns this into a coin-problem solver of the same size and depth with $\varepsilon=\Theta(N^{-0.49})$, and the coin-problem lower bound finishes the proof.

- Define, for $N=2^n$, $t=\lceil 2^{0.49n}\rceil$ and $p_i=0.01+0.49\,i/t$ for $0\le i\le t$, the product distribution $\mu_i$ on $\{0,1\}^N$ in which each bit is $1$ with probability $p_i$, and $s_i$ the expected size of a smallest circuit computing a truth table drawn from $\mu_i$ (Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that, for all sufficiently large $n$, all but an $o(1)$ fraction of functions $\{0,1\}^n\to\{0,1\}$ have circuit size at least $\frac{2^n}{n}(1-o(1))$ (used without proof in Golovnev et al., 2019, Theorem 2.1, citing O. B. Lupanov, *On the synthesis of switching circuits*, 1958).
- Prove that, for all sufficiently large $n$, the expected circuit size $s_t$ satisfies $s_t\ge 0.9\cdot 2^n/n$ (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that, with probability $1-o(1)$, a truth table drawn from $\mu_0$ has at most $0.011\cdot N$ ones (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that, for all sufficiently large $n$, every function $f:\{0,1\}^n\to\{0,1\}$ that takes the value $1$ on $k\le 2^{n-1}$ inputs, with $k\in\Omega(2^n)$, has circuit size at most $\frac{\log\binom{2^n}{k}}{\log\log\binom{2^n}{k}}+O\!\left(\frac{2^n\log n}{n^2}\right)$ (used without proof in Golovnev et al., 2019, Theorem 2.2, citing O. B. Lupanov, *On a certain approach to the synthesis of control systems — the principle of local coding*, 1965).
- Prove that $s_0\le H(0.011)\cdot 2^n/n+o(2^n/n)$, where $H$ is the binary entropy function (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that the expected circuit size $s_0$ satisfies $s_0\le 0.1\cdot 2^n/n$ (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that some $0\le i<t$ has $s_{i+1}\ge s_i+\Omega(2^{0.51n}/n)$ (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that, for such $i$ and $s^*=(s_i+s_{i+1})/2$, the function $x\mapsto\mathrm{MCSP}(x,s^*)$ distinguishes $\mu_i$ from $\mu_{i+1}$ with constant probability (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).
- Prove that, for $0<p\le q<1$ and $\varepsilon>0$, if a circuit of size $S$ solves the $p(1-\varepsilon)$ versus $p$ coin problem on $N$-bit inputs with advantage $\alpha$, then a circuit of size at most $S$, obtained by fixing some inputs to $0$, solves the $q(1-\varepsilon)$ versus $q$ coin problem with advantage at least $\alpha$ (Golovnev et al., 2019, Claim 2.4).
- Prove that every depth-$d$ $\mathrm{AC}^0[p]$ circuit that distinguishes, with constant probability, uniformly random $N$-bit strings from $N$-bit strings whose bits are independently $1$ with probability $1/2-\varepsilon$ has size at least $\exp(\Omega((1/\varepsilon)^{1/(d-1)}))$ (used without proof in Golovnev et al., 2019, Theorem 2.6, citing N. Limaye, K. Sreenivasaiah, S. Srinivasan, U. Tripathi and S. Venkitesh, *The Coin Problem in Constant Depth: Sample Complexity and Parity Gates*, 2018).
- Prove that $\varepsilon=1-p_i/p_{i+1}=\Theta(N^{-0.49})$ (stated without proof in Golovnev et al., 2019, proof of Theorem 4.1).

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [AC0(m): constant-depth circuits with MOD gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on

- [Concentration of circuit complexity under product distributions](concentration-of-circuit-complexity.md)
- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *International Colloquium on Automata, Languages, and Programming (ICALP)*, 2019, https://doi.org/10.4230/LIPIcs.ICALP.2019.66 (Theorem 4.1, using Theorems 2.1, 2.6 and 3.1).
