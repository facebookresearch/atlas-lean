# Bernoulli truth-table hybrid for MCSP

For an integer $n\ge 1$, let $N=2^n$ and $t=\lceil N^{0.49}\rceil$. The Bernoulli truth-table hybrid is the sequence of triples $(p_i,\mu_i,s_i)$ indexed by the integers $0\le i\le t$. Set $p_i=0.01+0.49i/t$. Under $\mu_i$, the values $f(x)$ of the Boolean function $f:\{0,1\}^n\to\{0,1\}$ are independent over $x\in\{0,1\}^n$, with $\Pr[f(x)=1]=p_i$. Set $s_i=\mathbb E_{f\sim\mu_i}[\operatorname{size}(f)]$, where $\operatorname{size}(f)$ is the minimum circuit size measured by MCSP.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

None.

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, and Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", International Colloquium on Automata, Languages, and Programming (ICALP), 2019, doi:10.4230/LIPIcs.ICALP.2019.66, Section 4, proof of Theorem 4.1, p. 66:7.
