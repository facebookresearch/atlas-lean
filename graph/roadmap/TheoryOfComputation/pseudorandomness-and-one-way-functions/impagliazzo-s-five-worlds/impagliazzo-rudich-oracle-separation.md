# The Impagliazzo–Rudich oracle separation

There is a classical oracle $O$ relative to which some language in $\mathsf{NP}^O\cap\mathsf{coNP}^O$ is strongly hard on average, but one-way functions do not exist. Both membership and nonmembership in the language have polynomial-length certificates checkable in polynomial time with $O$. Nevertheless, on uniform $n$-bit inputs, every polynomial-size nonuniform oracle circuit family has error greater than $1/2-\varepsilon(n)$ for all sufficiently large $n$, for a negligible $\varepsilon$.

One-wayness here also refers to the same oracle. The evaluator of a candidate function $f:\{0,1\}^*\to\{0,1\}^*$ is a uniform polynomial-time oracle machine, while inverters may be nonuniform polynomial-size oracle circuits. Success on $f(x)$ means returning any $z$ with $f(z)=f(x)$, where $x$ is uniformly random at length $n$. The construction rules out even weak one-wayness: there is no such $f$ for which some constant $c>0$ makes every inverter's failure probability greater than $n^{-c}$ for all sufficiently large $n$. Wee's oracle model allows queries to one component per input length, of polynomially related length. The claim concerns this relativized model, not the existence of one-way functions without an oracle.

## Depends on

- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class coNP](../../complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Strong average-case hardness against oracle circuits](strong-average-case-oracle-hardness.md)

## Proof depends on

- [Permutation verification in the Impagliazzo–Rudich oracle](permutation-verification-oracle.md)
- [Estimates for the Impagliazzo–Rudich oracle construction](verification-oracle-proof-estimates.md)

## Sources

- H. Wee, *Finding Pessiland*, TCC 2006, LNCS 3876, pp. 429–442, §3, Theorem 3 (credited to Impagliazzo and Rudich); §§2.1–2.2 and 2.4 for the model and the hardness and inversion experiments. <https://www.cs.columbia.edu/~hoeteck/pubs/pessiland-tcc06.pdf>
