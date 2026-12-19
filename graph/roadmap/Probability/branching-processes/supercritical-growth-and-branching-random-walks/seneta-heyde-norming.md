# Seneta-Heyde norming of supercritical Galton-Watson processes

Without any moment condition beyond a finite mean, a supercritical Galton–Watson process grows like a deterministic sequence $c_n$ with $c_{n+1}/c_n\to m$.

**Theorem (Seneta–Heyde).** Let $(Z_n)_{n\ge0}$ be a Galton–Watson process with $Z_0=1$ and offspring distribution $(p_k)_{k\ge0}$ with mean $m=\sum_kkp_k\in(1,\infty)$. Then there exist constants $c_n\in(0,\infty)$ with $c_{n+1}/c_n\to m$ such that $W=\lim_{n\to\infty}Z_n/c_n$ exists almost surely, $W<\infty$ almost surely, and $\Pr(W=0)=q$, where $q<1$ is the extinction probability; moreover $\{W>0\}$ coincides almost surely with the event of survival. The constants satisfy $c_n/m^n\to c\in(0,\infty)$ if $\sum_kp_kk\log k<\infty$, and $c_n/m^n\to0$ otherwise.

## Expansion

Let f be the offspring generating function and h_n the inverse of its n-fold iterate on a neighbourhood of 1. Show that exp(-s Z_n) composed through h_n defines a bounded martingale, giving almost sure convergence of Z_n times a deterministic norming. Identify the norming sequence via the logarithm of h_n and prove the ratio limit m. Relate the comparison with m^n to the Kesten-Stigum L log L criterion.

## Depends on

- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)
- [Mean offspring number](../galton-watson-process/mean.md)

## Proof depends on

- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md)
- [Normalized Galton–Watson martingale](../galton-watson-process/galton-watson-martingale/normalized-galton-watson-martingale.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)

## Sources

- E. Seneta, On recent theorems concerning the supercritical Galton-Watson process, Annals of Mathematical Statistics 39 (1968), 2098-2102, <https://doi.org/10.1214/aoms/1177698037>.
- C. C. Heyde, Extension of a result of Seneta for the super-critical Galton-Watson process, Annals of Mathematical Statistics 41 (1970), 739-742, <https://doi.org/10.1214/aoms/1177697127>.
- K. B. Athreya and P. E. Ney, Branching Processes, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1>.
