# Natural NP-hardness of MCSP implies circuit lower bounds for E

If SAT reduces to MCSP by a natural Karp reduction, then E contains functions outside P/poly infinitely often, and functions of circuit complexity $2^{\Omega(n)}$ infinitely often unless $\mathrm{NP}\subseteq\mathrm{SUBEXP}$.

Let $\mathrm{SUBEXP}=\bigcap_{\varepsilon>0}\mathrm{DTIME}(2^{n^{\varepsilon}})$. "Infinitely often" (i.o.) means for infinitely many input lengths.

**Theorem (Kabanets–Cai).** If MCSP is NP-hard under a natural reduction from SAT, then:

1. E contains a family of Boolean functions $f_n$ not in P/poly i.o.;
2. E contains a family of Boolean functions $f_n$ of circuit complexity $2^{\Omega(n)}$ i.o., unless $\mathrm{NP}\subseteq\mathrm{SUBEXP}$;
3. $\mathrm{BPP}\subseteq\mathrm{SUBEXP}$ i.o., and $\mathrm{BPP}=\mathrm{P}$ i.o. unless $\mathrm{NP}\subseteq\mathrm{SUBEXP}$;
4. $\mathrm{BPP}\ne\mathrm{E}$.

Item 4 corrects the statement of Corollary 19 as printed, "If MCSP is NP-hard under a natural reduction from SAT, then BPP ⊊ E": its proof puts BPP in SUBEXP at infinitely many lengths and diagonalizes against SUBEXP in E, which shows $\mathrm{E}\not\subseteq\mathrm{BPP}$, that is $\mathrm{BPP}\ne\mathrm{E}$, and not $\mathrm{BPP}\subseteq\mathrm{E}$.

## Expansion

- Infinitely-often Impagliazzo–Wigderson and Babai–Fortnow–Nisan–Wigderson derandomization (Kabanets–Cai Theorems 16 and 17)
- A language of superpolynomial circuit complexity in $\mathrm{QP}^{\Sigma_k^p}$ for some $k$ (Kabanets–Cai, proof of Theorem 15, statement 1)
- A language in $\mathrm{E}$ that differs from each $\mathrm{SUBEXP}$ language at all sufficiently large input lengths (Kabanets–Cai, proof of Corollary 19)

## Depends on

- [SAT as a decision problem](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [NP-hardness](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)
- [Natural and parametric honest reductions to MCSP](natural-and-parametric-honest-reductions-to-mcsp.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Infinitely-often versus almost-everywhere circuit lower bounds](../../algorithmic-method-nqp-and-almost-everywhere-bounds/almost-everywhere-lower-bound.md)
- [Deterministic time classes on multi-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Subexponential Time](../../../computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/constructive-lower-bounds-and-refuters/subexponential-time.md)
- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Infinitely many input lengths](../../circuit-lower-bounds-by-failure-frequency/infinitely-many-input-lengths.md)
- [Impagliazzo-Wigderson: exponential circuit hardness in E derandomizes BPP](../../../pseudorandomness-and-one-way-functions/nisan-wigderson.md)

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314 (Theorems 15 to 18 and Corollary 19, numbering of the full version dated 15 November 1999, ECCC TR99-045).
