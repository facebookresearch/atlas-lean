# MCSP is not in AC0[p]

For every prime $p$, deciding MCSP on $N$-bit truth tables with depth-$d$ $\mathrm{AC}^0[p]$ circuits requires size $\exp(\Omega(N^{0.49/(d-1)}))$. So MCSP is not in $\mathrm{AC}^0[p]$, and in particular not in $\mathrm{AC}^0[2]$.

**Theorem (Golovnev–Ilango–Impagliazzo–Kabanets–Kolokolova–Tal).** Let $p\ge2$ be a prime. For every depth $d$ and all large enough $N=2^n$, every depth-$d$ $\mathrm{AC}^0[p]$ circuit computing MCSP on $N$-bit truth tables (with the size parameter as a second input) has size

$$\exp\left(\Omega\left(N^{0.49/(d-1)}\right)\right).$$

The source states the bound for every depth $d>0$; it is meaningful for $d\ge2$, where $d-1\ge1$.

The *coin problem* with bias $\varepsilon$ asks to distinguish $N$ independent bits that are each $1$ with probability $1/2$ from bits that are each $1$ with probability $1/2-\varepsilon$, with constant advantage. The sharpened coin-problem lower bound quoted as Theorem 2.6 states that any depth-$d$ $\mathrm{AC}^0[p]$ circuit solving it has size at least $\exp(\Omega((1/\varepsilon)^{1/(d-1)}))$.

## Expansion

The [Bernoulli hybrid](mcsp-bernoulli-hybrid.md) fixes $t=\lceil N^{0.49}\rceil$ and interpolates between $p_0=0.01$ and $p_t=1/2$. The endpoint estimates give $s_t-s_0\ge 0.8N/n$. The [adjacent-gap lemma](mcsp-hybrid-adjacent-mean-gap.md) then gives a gap of order at least $N^{0.51}/n$, which exceeds $2\sqrt{N}\,n^2$ for sufficiently large $n$. At the integer threshold $k=\lfloor(s_i+s_{i+1})/2\rfloor$, the [threshold separation lemma](mcsp-hybrid-threshold-separation.md) uses concentration to give constant distinguishing advantage. Fix the threshold input to $k$ to obtain a circuit computing $F$ and apply the [coin-bias translation lemma](coin-bias-translation-by-restriction.md) with $a=p_{i+1}$, $b=1/2$, and $\eta=1-p_i/p_{i+1}$. Since $a(1-\eta)=p_i$ and $a\le p_t=b$, the lemma applies with $\Delta_a(F)=\Pr_{X\sim\mu_i}[F(X)=1]-\Pr_{X\sim\mu_{i+1}}[F(X)=1]\ge 1-2^{1-n}$. The resulting circuit distinguishes bias $1/2-\varepsilon$ from $1/2$, where $\varepsilon=\eta/2=\Theta(N^{-0.49})$. Fixing inputs costs no additional gates or depth. The depth-sensitive coin-problem bound then gives the claimed size lower bound for $d\ge 2$.

Remaining proof prerequisites:

- The uniform endpoint estimate $s_t\ge 0.9N/n$ for large $n$, from the typical circuit-size lower bound quoted as Theorem 2.1. The worst-case upper bound in the same theorem also ensures that $k\le N$ for large $n$.
- The biased endpoint estimate $s_0\le 0.1N/n$ for large $n$. Apply the weight concentration argument under $\mu_0$, not $\mu_t$: the weight is typically between a positive constant fraction of $N$ and $0.011N$. The upper bound quoted as Theorem 2.2 applies on this range, and the worst-case bound from Theorem 2.1 controls the contribution from the exceptional weights.
- The depth-$d$ $\mathrm{AC}^0[p]$ lower bound for distinguishing the fair coin from bias $1/2-\varepsilon$ with constant advantage, quoted as Theorem 2.6. Its proof is not given in this article.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [AC0(m): constant-depth circuits with MOD gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on


- [Concentration of circuit complexity under product distributions](concentration-of-circuit-complexity.md)
- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)
- [Bernoulli truth-table hybrid for MCSP](mcsp-bernoulli-hybrid.md)
- [An adjacent mean gap in the MCSP hybrid](mcsp-hybrid-adjacent-mean-gap.md)
- [An MCSP threshold separates adjacent hybrid distributions](mcsp-hybrid-threshold-separation.md)
- [Translating coin biases by fixing inputs to zero](coin-bias-translation-by-restriction.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *International Colloquium on Automata, Languages, and Programming (ICALP)*, 2019, https://doi.org/10.4230/LIPIcs.ICALP.2019.66 (Theorem 4.1, using Theorems 2.1, 2.6 and 3.1).
