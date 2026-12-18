# Impagliazzo–Wigderson: derandomization under a uniform assumption

Impagliazzo and Wigderson proved that if BPP differs from EXP, then BPP has deterministic subexponential-time simulations that succeed on average over every samplable distribution, infinitely often.

**Theorem (Impagliazzo–Wigderson, 2001).** If $\mathrm{BPP} \ne \mathrm{EXP}$, then for every $L \in \mathrm{BPP}$, every $\varepsilon > 0$ and every polynomial-time samplable family of distributions $(D_n)$, there is a deterministic algorithm running in time $2^{n^{\varepsilon}}$ that decides $L$ correctly on inputs drawn from $D_n$ with probability at least $1 - 1/n$, for infinitely many $n$.

## Expansion

Use a downward self-reducible and random self-reducible $\mathrm{EXP}$-complete function (a low-degree extension of the permanent-like $\mathrm{EXP}$-complete problem) in the Nisan–Wigderson generator. If the generator fails to fool some efficient test on a samplable input distribution, the uniform reconstruction procedure learns small circuits for the hard function; downward self-reducibility then lets a probabilistic polynomial-time machine compute it on every length by induction, putting $\mathrm{EXP}$ in $\mathrm{BPP}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Downward self-reducible $\mathrm{EXP}$-complete functions and their low-degree extensions.
- Uniform reconstruction for the Nisan–Wigderson generator from a distinguisher.

## Depends on

- [Impagliazzo-Wigderson: exponential circuit hardness in E derandomizes BPP](../nisan-wigderson.md)

## Proof depends on

- [Impagliazzo-Wigderson: exponential circuit hardness in E derandomizes BPP](../nisan-wigderson.md)

## Sources

- R. Impagliazzo and A. Wigderson, "Randomness vs time: derandomization under a uniform assumption", Journal of Computer and System Sciences 63(4) (2001), 672–688, [doi:10.1006/jcss.2001.1780](https://doi.org/10.1006/jcss.2001.1780) (main theorem, stated in the abstract and Section 1).
