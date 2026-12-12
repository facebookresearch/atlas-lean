# The PCP theorem with perfect completeness and soundness 1/2

A language $L \subseteq \{0, 1\}^*$ belongs to $\mathrm{NP}$ if and only if there exist constants $c, q \in \mathbb{N}$ and a non-adaptive probabilistic polynomial-time verifier $V$ that, on input $x \in \{0, 1\}^n$, uses at most $c \lceil \log_2(n + 1) \rceil$ uniformly random coins and queries at most $q$ bits of a binary proof $\pi$, such that

- (perfect completeness) if $x \in L$, then there exists a proof $\pi$ with $\Pr[V^\pi(x) = 1] = 1$;
- (soundness $1/2$) if $x \notin L$, then every proof $\pi$ satisfies $\Pr[V^\pi(x) = 1] \le 1/2$.

Equivalently, a language $L$ belongs to $\mathrm{NP}$ if and only if the promise problem $(L, \overline{L})$ belongs to $\mathrm{PromisePCP}(\log n, 1)$.

## Proof sketch

For the inclusion $(L, \overline{L}) \in \mathrm{PromisePCP}(\log n, 1) \implies L \in \mathrm{NP}$, a non-adaptive verifier using $r(n) \le c \lceil \log_2(n + 1) \rceil$ random bits and at most $q$ queries can inspect at most $q \cdot 2^{r(n)} = \mathrm{poly}(n)$ proof locations across all coin strings; a nondeterministic polynomial-time machine guesses those proof bits and verifies deterministically that $V$ accepts on every coin string (Arora–Barak, Remark 11.6, items 2–3).

For the inclusion $L \in \mathrm{NP} \implies (L, \overline{L}) \in \mathrm{PromisePCP}(\log n, 1)$, reduce $L$ to 3-SAT via [3SAT is NP-hard](../../np-completeness/satisfiability/3-satisfiability/sat3-dec-np-hard.md), map 3-SAT instances to binary constraint graphs over a constant-size alphabet via [From 3-SAT to constraint graphs over an eight-letter alphabet](../dinur-proof-components/from-3sat-to-constraint-graphs.md), iterate Dinur's gap-doubling amplification and alphabet-reduction step $O(\log n)$ times via [One amplification round doubles the gap](../dinur-proof-components/one-amplification-round-doubles-the-gap.md) to obtain a constant unsatisfiability gap while preserving polynomial size, and convert the resulting constant-gap constraint-graph reduction into a non-adaptive perfect-completeness PCP verifier with $O(\log n)$ randomness, $O(1)$ queries, and soundness at most $1/2$ via [Constant-gap reductions to constraint graphs give PCP verifiers](../pcp-verifiers-and-local-tests/constant-gap-reductions-give-pcp-verifiers.md).

## Remarks

The source's claims beyond the statement above. Arora and Barak (Chapter 11, Remark 11.6, item 4, p. 207) state: "The statement of the PCP Theorem allows verifiers for different NP languages to use a different number of query bits (so long as this number is constant). However, since every NP language is polynomial-time reducible to SAT, all these numbers can be upper bounded by a universal constant, namely, the number of query bits required by a verifier for SAT." Arora and Barak (Chapter 11, Remark 11.6, item 5, p. 207) state: "The constant $1/2$ in the soundness requirement of Definition [11.4] is arbitrary, in the sense that changing it to any other positive constant smaller than $1$ will not change the class of languages defined. Indeed, a PCP verifier with soundness $1/2$ that uses $r$ coins and makes $q$ queries can be converted into a PCP verifier using $cr$ coins and $cq$ queries with soundness $2^{-c}$ by just repeating its execution $c$ times".

## Depends on

- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Promise class PCP(r, q)](../pcp-verifiers-and-local-tests/promise-class-pcp.md)

## Proof depends on

- [3SAT is NP-hard](../../np-completeness/satisfiability/3-satisfiability/sat3-dec-np-hard.md)
- [From 3-SAT to constraint graphs over an eight-letter alphabet](../dinur-proof-components/from-3sat-to-constraint-graphs.md)
- [One amplification round doubles the gap](../dinur-proof-components/one-amplification-round-doubles-the-gap.md)
- [Constant-gap reductions to constraint graphs give PCP verifiers](../pcp-verifiers-and-local-tests/constant-gap-reductions-give-pcp-verifiers.md)

## Informally uses

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)
- [Dinur's gap amplification and alphabet reduction](../dinur-s-gap-amplification/dinur-gap-amplification.md)

## Sources

- Sanjeev Arora and Shmuel Safra, "Probabilistic checking of proofs: a new characterization of NP", *Journal of the ACM* 45(1) (1998), 70–122, doi:[10.1145/273865.273901](https://doi.org/10.1145/273865.273901).
- Sanjeev Arora, Carsten Lund, Rajeev Motwani, Madhu Sudan and Mario Szegedy, "Proof verification and the hardness of approximation problems", *Journal of the ACM* 45(3) (1998), 501–555, doi:[10.1145/278298.278306](https://doi.org/10.1145/278298.278306).
- Irit Dinur, "The PCP theorem by gap amplification", *Journal of the ACM* 54(3) (2007), Article 12, doi:[10.1145/1236457.1236459](https://doi.org/10.1145/1236457.1236459).
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Chapter 11, Section 11.2.1: Definition 11.4, Theorem 11.5 and Remark 11.6; read in the authors' Chapter 11 PDF ([ab_pcpchap.pdf](https://theory.cs.princeton.edu/complexity/ab_pcpchap.pdf), pp. 207–208).
