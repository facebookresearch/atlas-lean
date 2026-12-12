# Relativized Impagliazzo–Wigderson generator from a hard function on logarithmically many bits

**Theorem.** For every $\epsilon > 0$ there is a constant $c > 0$ such that the following holds. Let $A$ be a set, $n > 1$ an integer, and $f : \{0,1\}^{\lceil \log n \rceil} \to \{0,1\}$ a Boolean function that cannot be computed by [oracle circuits](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md) of size $n^\epsilon$ with oracle $A$. Then the Impagliazzo–Wigderson generator $G^{\mathrm{IW}}_f : \{0,1\}^{c \lceil \log n \rceil} \to \{0,1\}^n$ satisfies

$$\Bigl|\Pr_{r \in U_n}[C^A(r) = 1] - \Pr_{x \in U_{c \lceil \log n \rceil}}[C^A(G^{\mathrm{IW}}_f(x)) = 1]\Bigr| < \frac{1}{n}$$

for every oracle circuit $C^A$ of size at most $n$, and for $x$ of length $c \lceil \log n \rceil$, $G^{\mathrm{IW}}_f(x)$ is computable in time polynomial in $n$ given access to $f$ on inputs of length $\lceil \log n \rceil$. Here $U_m$ is the uniform distribution on $\{0,1\}^m$.

## Expansion

A good expansion defines $G^{\mathrm{IW}}_f$ as Impagliazzo and Wigderson do, proves its computability bound, and proves the stated indistinguishability relative to an arbitrary oracle $A$, checking that each step of their argument relativizes.

## Depends on

- [Oracle circuits and local circuit classes](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.1, Theorem 19 and the sentence after it.
- R. Impagliazzo and A. Wigderson, "P = BPP if E requires exponential circuits: derandomizing the XOR lemma", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC)*, 1997, pp. 220–229, https://doi.org/10.1145/258533.258590; cited by Allender et al. as [IW97]; the unrelativized construction, read in the proceedings version <https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf>.
- A. R. Klivans and D. van Melkebeek, "Graph nonisomorphism has subexponential size proofs unless the polynomial-time hierarchy collapses", *SIAM Journal on Computing* 31(5) (2002), 1501–1526, https://doi.org/10.1137/S0097539700389652; cited by Allender et al. as [KvM99], the STOC 1999 version; not read.
