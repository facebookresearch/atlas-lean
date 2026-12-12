# Can classical Pessiland be ruled out?

Does average-case hardness of an NP decision problem suffice for one-way functions, without an oracle? Hirahara and Nanashima pose this as the question of excluding Impagliazzo's *Pessiland*. In their infinitely-often formulation, the question is as follows.

Suppose there are a language $L\in\mathsf{NP}$ and an ensemble $D=(D_n)_{n\ge 1}$ such that a single randomized polynomial-time sampler on the unary input $1^n$ has output distribution exactly $D_n$, but $(L,D)$ has no randomized heuristic scheme. In other words, no one algorithm decides membership with bounded error outside an exceptional set of mass at most $\delta$ in time polynomial in $n$ and $1/\delta$ for every $n$ and every $0<\delta\le 1$. This is a distributional assumption, not just the worst-case assumption $\mathsf{P}\ne\mathsf{NP}$.

Must there exist a uniformly polynomial-time computable family $f_n:\{0,1\}^{m(n)}\to\{0,1\}^{\ell(n)}$, with polynomial input and output lengths, that is one-way infinitely often? For every uniform randomized polynomial-time inverter $A$, its success probability must be below a negligible bound for infinitely many $n$:

$$
\Pr_{r,A}\!\left[A(1^n,f_n(r))\in f_n^{-1}(f_n(r))\right]<\varepsilon(n).
$$

Here $r$ is uniform on $\{0,1\}^{m(n)}$, the other randomness is that of $A$, and negligible means eventually smaller than every inverse positive polynomial. Any preimage counts; the inverter need not recover $r$. Infinitely many security parameters, not all sufficiently large parameters, are required in this formulation.

Hirahara and Nanashima identify the classical question as open in the June 2026 revision cited below. The [Impagliazzo–Rudich oracle separation](impagliazzo-rudich-oracle-separation.md) is a relativized result, not an answer in the ordinary model.

## Depends on

- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Randomized heuristic schemes for distributional decisions](randomized-heuristic-schemes.md)
- [Negligible functions](../../complexity-classes/time-and-space-complexity-classes/negligible.md)

## Proof depends on

None.

## Sources

- S. Hirahara and M. Nanashima, *A Sharp Characterization of Pessiland*, ECCC TR26-052, revision 1 (June 23, 2026), abstract and §1 for the question, Corollaries 1.4 and 1.6, Theorem 1.5 and Definition 3.1 for the conventions. <https://eccc.weizmann.ac.il/report/2026/052/revision/1/download/>
- R. Impagliazzo, *A Personal View of Average-Case Complexity*, Tenth Annual Structure in Complexity Theory Conference (1995), §2.3, “Pessiland.” <https://doi.org/10.1109/SCT.1995.514853>
- H. Wee, *Finding Pessiland*, TCC 2006, §3, Theorem 3. <https://www.cs.columbia.edu/~hoeteck/pubs/pessiland-tcc06.pdf>
