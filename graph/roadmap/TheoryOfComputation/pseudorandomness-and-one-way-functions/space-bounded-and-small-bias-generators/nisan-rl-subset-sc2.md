# Nisan's theorem: RL is contained in SC² (simultaneous polynomial time and O(log² n) space)

Every randomized logspace algorithm can be simulated deterministically in simultaneous polynomial time and polylogarithmic space, without blowing up running time to quasipolynomial.

**Theorem (Nisan, 1994).** Let $\mathsf{SC}^k = \mathsf{DTISP}(n^{O(1)}, O(\log^k n))$ denote the class of languages decided by deterministic multi-tape Turing machines running simultaneously in polynomial time and $O(\log^k n)$ space, and let $\mathsf{RL}$ (respectively $\mathsf{BPL}$) be the class of languages decided by one-sided-error (respectively two-sided-error) randomized logarithmic-space Turing machines running in polynomial time. Then:

$$
\mathsf{RL} \subseteq \mathsf{SC}^2 \qquad \text{and} \qquad \mathsf{BPL} \subseteq \mathsf{SC}^2.
$$

## Depends on

- [Read-once branching program and space-bounded pseudorandom generator](read-once-branching-programs-and-space-bounded-prgs.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [Deterministic space classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dspace.md)

## Proof depends on

- [Nisan's generator fools space-bounded computation](nisan-generator-fools-space-bounded-computation.md)

## Expansion

Formalize simultaneous time–space classes $\mathsf{DTISP}(T, S)$ and $\mathsf{BPL}/\mathsf{RL}$. Given a $\mathsf{BPL}$ machine on input $x$ of length $n$, construct its polynomial-size layered configuration Markov chain and apply Nisan's recursive pseudorandom generator with parameter $O(\log n)$: rather than enumerating all $n^{O(\log n)}$ seeds, compute approximate transition-matrix powers by repeatedly squaring and averaging over the pairwise-independent hash family at each of the $O(\log n)$ levels. Show each level requires $O(\log n)$ space and polynomial time, giving $O(\log^2 n)$ total space and polynomial total time.

## Sources

- N. Nisan, "RL ⊆ SC", *Computational Complexity* 4(1) (1994), 1–11 (conference version: *STOC 1992*, 619–623).
