# The PCP theorem with perfect completeness and soundness 1/2

A language $L \subseteq \{0, 1\}^*$ belongs to $\mathrm{NP}$ if and only if there exist constants $c, q \in \mathbb{N}$ and a non-adaptive probabilistic polynomial-time verifier $V$ that, on input $x \in \{0, 1\}^n$, uses at most $c \lceil \log_2(n + 1) \rceil$ uniformly random coins and queries at most $q$ bits of a binary proof $\pi$, such that

- (perfect completeness) if $x \in L$, then there exists a proof $\pi$ with $\Pr[V^\pi(x) = 1] = 1$;
- (soundness $1/2$) if $x \notin L$, then every proof $\pi$ satisfies $\Pr[V^\pi(x) = 1] \le 1/2$.

Equivalently, a language $L$ belongs to $\mathrm{NP}$ if and only if the promise problem $(L, \overline{L})$ belongs to $\mathrm{PromisePCP}(\log n, 1)$.

## Proof sketch

For the inclusion $(L, \overline{L}) \in \mathrm{PromisePCP}(\log n, 1) \implies L \in \mathrm{NP}$, a non-adaptive verifier using $r(n) \le c \lceil \log_2(n + 1) \rceil$ random bits and at most $q$ queries can inspect at most $q \cdot 2^{r(n)} = \mathrm{poly}(n)$ proof locations across all coin strings; a nondeterministic polynomial-time machine guesses those proof bits and verifies deterministically that $V$ accepts on every coin string (Arora and Barak, Chapter 11, Remark 11.6, items 2–3, p. 207).

For the inclusion $L \in \mathrm{NP} \implies (L, \overline{L}) \in \mathrm{PromisePCP}(\log n, 1)$, following Dinur's gap-amplification proof (Sections 1.1–1.3 and Section 3 of Dinur 2007): reduce $L$ to binary constraint-graph satisfiability over a fixed finite alphabet (Dinur, Section 1.2, Proposition 1.4 uses 3-colorability with $|\Sigma| = 3$; in this graph the equivalent starting reduction composes [3SAT is NP-hard](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md) with [From 3-SAT to constraint graphs over an eight-letter alphabet](../dinur-proof-components/from-3sat-to-constraint-graphs.md)), iterate Dinur's gap-doubling amplification and alphabet-reduction step $\Theta(\log n)$ times (Dinur, Section 1.2, Theorem 1.5, combining Lemmas 1.6, 1.7, and 1.8, and Sections 1.3 and 3; on [One amplification round doubles the gap](../dinur-proof-components/one-amplification-round-doubles-the-gap.md)) to achieve a constant unsatisfiability gap while preserving polynomial size, and convert the resulting constant-gap constraint-graph reduction into a non-adaptive perfect-completeness PCP verifier with $O(\log n)$ randomness, $O(1)$ queries, and soundness at most $1/2$ by constant-fold repetition (Dinur, Section 1.1, Lemma 1.3 and Section 1.2, after Theorem 1.5; on [Constant-gap reductions to constraint graphs give PCP verifiers](../pcp-verifiers-and-local-tests/constant-gap-reductions-give-pcp-verifiers.md)).

## Remarks

The source's claims beyond the statement above. In Chapter 11, Remark 11.6, item 4 (p. 207), Arora and Barak note that although Theorem 11.5 allows different $\mathrm{NP}$ languages to have different constant query bounds, polynomial-time reducibility of every $\mathrm{NP}$ language to SAT bounds all of them by a single universal constant, namely the query complexity of a verifier for SAT. In Remark 11.6, item 5 (p. 207), they observe that replacing the soundness parameter $1/2$ in Definition 11.4 by any constant $s \in (0, 1)$ defines the same class, since repeating a soundness-$1/2$ verifier $c$ times multiplies both its coin and query counts by $c$ while reducing soundness to $2^{-c}$.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Promise class PCP(r, q)](../pcp-verifiers-and-local-tests/promise-class-pcp.md)

## Proof depends on

- [3SAT is NP-hard](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)
- [From 3-SAT to constraint graphs over an eight-letter alphabet](../dinur-proof-components/from-3sat-to-constraint-graphs.md)
- [One amplification round doubles the gap](../dinur-proof-components/one-amplification-round-doubles-the-gap.md)
- [Constant-gap reductions to constraint graphs give PCP verifiers](../pcp-verifiers-and-local-tests/constant-gap-reductions-give-pcp-verifiers.md)

## Informally uses

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)
- [Dinur's gap amplification and alphabet reduction](../dinur-s-gap-amplification/dinur-gap-amplification.md)

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Chapter 11, Section 11.2.1 (Definition 11.4, Theorem 11.5, and Remark 11.6, pp. 207–208) and Chapter notes and history (p. 217, crediting Arora–Safra and Arora–Lund–Motwani–Sudan–Szegedy for the original algebraic proof and Dinur for the gap-amplification proof); read in the authors' Chapter 11 PDF ([ab_pcpchap.pdf](https://theory.cs.princeton.edu/complexity/ab_pcpchap.pdf)).
- Irit Dinur, "The PCP theorem by gap amplification", *Journal of the ACM* 54(3) (2007), Article 12, doi:[10.1145/1236457.1236459](https://doi.org/10.1145/1236457.1236459); read in the author's February 13, 2007 manuscript ([dinur.pdf](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/dinur.pdf)): Section 1 (Theorem 1.1, crediting Arora–Safra and Arora–Lund–Motwani–Sudan–Szegedy), Section 1.1 (Theorem 1.2 and Lemma 1.3), Section 1.2 (Proposition 1.4, Theorem 1.5, and Lemmas 1.6–1.8), Section 1.3, and Section 3.
