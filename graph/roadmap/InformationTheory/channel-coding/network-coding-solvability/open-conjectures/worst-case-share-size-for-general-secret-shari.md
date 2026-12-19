# Exponential share size for general secret-sharing schemes

Does some family of monotone access structures on $n$ parties require total share size $2^{\Omega(n)}$ in every perfect secret-sharing scheme for a one-bit secret? The best lower bound in the cited sources is $\Omega(n^2/\log n)$, and the best upper bound is $1.5^{n+o(n)}<2^{0.585n}$.

An access structure on parties $[n]$ is a family $\Gamma$ of subsets of $[n]$ that is upward closed, contains $[n]$ and does not contain $\emptyset$. A perfect secret-sharing scheme for $\Gamma$ with secret $s\in\{0,1\}$ is a randomized map from $s$ to shares $(\sigma_1,\dots,\sigma_n)\in S_1\times\dots\times S_n$, with finite share domains $S_j$, such that:

- every $A\in\Gamma$ recovers $s$ from $(\sigma_j)_{j\in A}$ with probability $1$;
- for every $A\notin\Gamma$, the distribution of $(\sigma_j)_{j\in A}$ is the same for $s=0$ and $s=1$.

Its total share size is $\sum_{j=1}^{n}\log_2|S_j|$. Let $\mathrm{ss}(\Gamma)$ be the least total share size of a perfect scheme for $\Gamma$, and $\mathrm{ss}(n)=\max_\Gamma\mathrm{ss}(\Gamma)$ over access structures on $[n]$. The question asks whether

$$
\mathrm{ss}(n)\ge2^{cn}\quad\text{for some constant }c>0\text{ and all large }n,
$$

and more weakly whether $\mathrm{ss}(n)$ grows faster than every polynomial. The schemes need not be linear; for linear schemes, exponential lower bounds are known.

## What would settle it

An explicit or counting argument giving access structures with $\mathrm{ss}(\Gamma)\ge2^{\Omega(n)}$ for general schemes settles it positively. A construction realizing every access structure with total share size $2^{o(n)}$ settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Csirmaz proves, by entropy arguments, that some access structures need total share size $\Omega(n^2/\log n)$ (some single share of size $\Omega(n/\log n)$ times the secret). On the upper side, the Ito–Saito–Nishizeki construction gives share size roughly $2^n$; Liu and Vaikuntanathan reach $2^{0.994n+o(n)}$, Applebaum, Beimel, Nir and Peter $2^{0.637n+o(n)}$, and Applebaum and Nir $1.5^{n+o(n)}$. For linear schemes, Pitassi and Robere prove that some access structures need $2^{\Omega(n)}$.

## Depends on

- [Secret sharing for every monotone access structure](../../../../ComputerScience/cryptography/signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/generic-construction-for-access-structures.md)

## Proof depends on

None.

## Sources

- Amos Beimel, "Secret-Sharing Schemes: A Survey", *Coding and Cryptology (IWCC 2011)*, Lecture Notes in Computer Science 6639, Springer, 2011, https://doi.org/10.1007/978-3-642-20901-7_2 (poses the gap between the lower and upper bounds as the central open problem).
- László Csirmaz, "The Size of a Share Must Be Large", *Journal of Cryptology* 10(4) (1997).
- Benny Applebaum and Oded Nir, "Upslices, Downslices, and Secret-Sharing with Complexity of 1.5^n", *CRYPTO 2021*; ECCC Report TR21-052, [https://eccc.weizmann.ac.il/report/2021/052/](https://eccc.weizmann.ac.il/report/2021/052/).
- Toniann Pitassi and Robert Robere, "Lifting Nullstellensatz to Monotone Span Programs over Any Field", *STOC 2018*.
