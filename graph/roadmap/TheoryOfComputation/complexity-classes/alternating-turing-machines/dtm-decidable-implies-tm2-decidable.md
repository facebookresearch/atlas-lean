# Deterministic Turing machine decidability implies multi-stack decidability

Let $\alpha$ be a primcodable type (with a primitive recursive encoding $\mathrm{encode} : \alpha \to \mathbb N$), let $\Sigma$ be a finite alphabet not containing the blank symbol $\sqcup$, and let $e : \alpha \to \Sigma^*$ be a computable map with respect to $\mathrm{encode}$ and a standard coding of $\Sigma^*$ (for example, an injective computable encoding of $\alpha$). If $P$ is a predicate on $\alpha$ and $L \subseteq \Sigma^*$ is a language decided by a deterministic Turing machine $\mathcal M = \langle Q, \Sigma, \Gamma, \delta, q_0, q_{\mathrm{accept}}, q_{\mathrm{reject}} \rangle$ (as on [Alternating space is contained in exponential deterministic time](aspace-subset-dtime-exp.md)) such that $P(a) \iff e(a) \in L$ for every $a \in \alpha$, then $P$ is [decidable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Alternating space is contained in exponential deterministic time](aspace-subset-dtime-exp.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Single-tape and multi-stack machines decide the same predicates](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-tm2-decidable.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Give a settled conversion from Krötzsch's left-bounded single-tape deterministic Turing machine model over an arbitrary finite alphabet $\Sigma$ with accepting and rejecting states (composed with the computable map $e : \alpha \to \Sigma^*$) to ATLAS's primcodable decision model: either simulate $\mathcal M$ on $e(a)$ by a single-tape machine in the sense of [Predicates decidable by a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-decidable.md) (erasing the tape and writing the single output bit $\iota(1)$ or $\iota(0)$ on entry to $q_{\mathrm{accept}}$ or $q_{\mathrm{reject}}$) and apply [Single-tape and multi-stack machines decide the same predicates](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-tm2-decidable.md), or code configurations of $\mathcal M$ directly to show $P$ is computable and apply [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md).

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 2: Turing Machines and Languages, TU Dresden, lecture slides of 21 October 2019, <https://iccl.inf.tu-dresden.de/w/images/7/7a/CT2019-Lecture-02-print.pdf>: Definitions 2.2 and 2.5 (slides 3 and 7, deterministic Turing machines and decidability) and Variations of Turing-Machines (slide 12, equivalence of single-tape, multi-tape and two-stack Turing machines).
- Markus Krötzsch, *Complexity Theory*, Lecture 3: Undecidability, TU Dresden, lecture slides of 22 October 2019, <https://iccl.inf.tu-dresden.de/w/images/0/0f/CT2019-Lecture-03-print.pdf>: Review and Definition 3.1 (slide 2, decidable languages and recursive functions).
