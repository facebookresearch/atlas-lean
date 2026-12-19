# Uniform reconstruction from BFNW distinguishers for random and downward self-reducible functions

**Theorem.** Let $f : \{0,1\}^* \to \{0,1\}^*$ be a random and downward self-reducible function, $\epsilon > 0$, and $G^{\mathrm{BFNW}}_f : \{0,1\}^{n^\epsilon} \to \{0,1\}^n$ the generator of [Distinguishers for the BFNW generator give non-adaptive oracle circuits](bfnw-generator-distinguishers-give-nonadaptive-oracle-circuits.md). Let $T$ be a set and $p$ a polynomial. If for all large enough $n$

$$\Bigl|\Pr_{r \in U_n}[r \in T] - \Pr_{x \in U_{n^\epsilon}}[G^{\mathrm{BFNW}}_f(x) \in T]\Bigr| \ge \frac{1}{p(n)},$$

then there is a probabilistic polynomial-time Turing machine with [oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md) $T$ that on input $x$ outputs $f(x)$ with probability at least $2/3$. Here $U_m$ is the uniform distribution on $\{0,1\}^m$.

## Remarks

The source's claims beyond the statement above. Allender et al. write: "Impagliazzo and Wigderson reexamine the approach of [BFNW93] and obtain a uniform version of Theorem 17. Their result immediately implies:" (Section 4.1), and "The preceding two theorems provide the key derandomization techniques that are required to prove our completeness results. They are stated in the contrapositive of their original formulations since that is the way we will use them." (Section 4.1).

## Expansion

A good expansion defines random self-reducibility and downward self-reducibility as Impagliazzo and Wigderson use them, and proves their uniform reconstruction, by which a distinguisher for $G^{\mathrm{BFNW}}_f$ gives a probabilistic polynomial-time oracle machine for $f$.

## Depends on

- [Distinguishers for the BFNW generator give non-adaptive oracle circuits](bfnw-generator-distinguishers-give-nonadaptive-oracle-circuits.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.1, Theorem 18.
- R. Impagliazzo and A. Wigderson, "Randomness vs time: derandomization under a uniform assumption", *Journal of Computer and System Sciences* 63(4) (2001), 672–688, https://doi.org/10.1006/jcss.2001.1780; cited by Allender et al. as [IW98], the FOCS 1998 version; not read.
