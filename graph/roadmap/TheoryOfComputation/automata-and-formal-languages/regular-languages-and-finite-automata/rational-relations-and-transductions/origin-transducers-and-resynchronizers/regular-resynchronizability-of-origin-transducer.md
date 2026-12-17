# Regular resynchronizability of origin transducers is undecidable

No algorithm decides, for two nondeterministic transducers, whether the origin semantics of the first is contained in that of the second
up to some bounded regular resynchronizer; this holds already for one-way transducers, and for equivalence.

**Theorem (Kuperberg and Martens).** Given two-way nondeterministic transducers $T_1, T_2$, it is undecidable whether $T_1 \preceq T_2$, that is, whether some bounded
regular resynchronizer $R$ satisfies $T_1 \subseteq R(T_2)$, in the sense of
[origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md). The problem stays
undecidable for one-way nondeterministic transducers, and also when $R$ ranges over any subclass of the bounded regular resynchronizers that contains the $k$-shift
resynchronizers $\gamma(x, y) = (y \le x \le y + k)$ for every $k$ (Corollary 25). The upper restriction matters: the transducers of the reduction always satisfy classical inclusion, so the unbounded universal resynchronizer would witness containment on every instance. For one-way nondeterministic transducers, it is also undecidable whether
$T_1 \sim T_2$.

The relation $\preceq$ is decidable for unambiguous two-way transducers by earlier work, and for a fixed bounded resynchronizer
containment is decidable; the undecidability comes from quantifying over the resynchronizer. The same reduction shows that existence of a rational
resynchronizer is undecidable for one-way transducers $T_1, T_2$ with $[\![T_1]\!] \subseteq [\![T_2]\!]$.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The proof reduces the bounded-tape problem: does a deterministic Turing machine use a bounded amount of tape on the empty input? It is
undecidable by a simple reduction from the halting problem. Encoding runs of the machine as in the domino game for the Post correspondence problem,
one builds from the machine two one-way transducers $T_{\mathrm{down}}$ and $T_{\mathrm{up}}$ such that $T_{\mathrm{down}} \preceq T_{\mathrm{up}}$ holds exactly when
the machine uses bounded tape; in that case a $k$-shift resynchronizer without parameters already works, which gives the restricted versions. For
equivalence, replace $T_{\mathrm{down}}$ by $T_{\mathrm{down}} \cup T_{\mathrm{up}}$. When the machine uses unbounded tape, the negative half of Theorem 24 applies Theorem 17 of the source, which concerns bounded resynchronizers only; this is why the restricted versions need every resynchronizer of the class to be bounded: $T_1 \preceq T_2$ holds iff for some $k$ every origin graph $\sigma'$ of $T_1$ is matched by an origin graph $\sigma$ of $T_2$ with the same input and output such that the pair $(\sigma, \sigma')$ has *$k$-traversal*: each input position $z$ is traversed by at most $k$ distinct input positions, where $x$ traverses $z$ if some output position with origin $x$ in $\sigma$ has origin $y$ in $\sigma'$ with $x \le z < y$ or $y < z \le x$ (Definition 13 of the source). What is counted is distinct old positions, not output letters: arbitrarily many output letters may cross $z$ from a single old position. The reduction produces pairs in which one position is traversed by arbitrarily many distinct positions. A good expansion links pages for this characterization (Theorem 17) and for the undecidability of the bounded-tape problem on the empty input (Lemma 39 in Appendix A.7).

- Prove that for two-way nondeterministic transducers $T_1$ and $T_2$, $T_1 \preceq T_2$ if and only if there is $k\in\mathbb N$ such that for every origin graph $\sigma'$ of $T_1$ there is an origin graph $\sigma$ of $T_2$ with the same input and output such that $(\sigma,\sigma')$ has $k$-traversal (Kuperberg and Martens, 2020, arXiv:2002.07558v3, Section 4, Theorem 17 and its proof, p. 51:10, with the construction of $R_k$ and Lemmas 14–16, pp. 51:8–51:9, and Appendix A.5, pp. 51:18–51:19).
- Prove that it is undecidable whether a deterministic Turing machine uses a bounded amount of tape on the empty input (Kuperberg and Martens, 2020, arXiv:2002.07558v3, Appendix A.7, Lemma 39 and its proof, p. 51:19).

## Sources

- D. Kuperberg and J. Martens, "Regular resynchronizability of origin transducers is undecidable", in *45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020)*, LIPIcs 170, paper 58, 2020, doi:10.4230/LIPIcs.MFCS.2020.58; read in arXiv:2002.07558v3: Theorem 17 in Section 4, Theorem 20 in Section 5 with the remark after it, Theorem 24, Corollary 25 (1NTs and shift resynchronizers), Theorem 26 (equivalence of 1NTs), Corollary 27 (rational resynchronizers), Lemma 39 in Appendix A.7 (BoundTape), and Theorem 10 (unambiguous transducers) recalled in Section 4, with the numbering of that version.
