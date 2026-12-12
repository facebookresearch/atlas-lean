# Marked-block reduction to deterministic Büchi transducer equivalence

Let $A_R$ and $A_S$ be deterministic transducers with disjoint state sets for finite-word relations $R$ and $S$ on two tapes over common alphabets. Assume the marked-word normal form from [finite-word intersection emptiness](deterministic-finite-transducer-intersection-emptiness.md): every pair of finite words, after appending a marker $\#$ on each tape, takes its transducer to its accepting or rejecting outcome state, after both markers have been read.

Construct two [deterministic Büchi transducers](deterministic-buchi-transducer.md) $B_R$ and $B_S$. Both use the disjoint union of the finite transition structures, reading letters from the original alphabet on each tape together with $\#$. From an accepting outcome of either finite transducer, an empty-label transition restarts that same transducer; from a rejecting outcome it starts the other transducer. Both Büchi transducers designate the accepting outcome of $A_R$ and the rejecting outcomes of both $A_R$ and $A_S$ as Büchi states. Only the start state differs: $B_R$ starts in $A_R$ and $B_S$ in $A_S$.

Then $R\cap S=\varnothing$ if and only if $R_\omega(B_R)=R_\omega(B_S)$. In particular, an accepted finite pair $(u,v)\in R\cap S$ gives an infinite witness $((u\#)^\omega,(v\#)^\omega)$ in $R_\omega(B_R)\setminus R_\omega(B_S)$. In the reverse direction, a distinguishing pair splits into finite blocks at successive markers on each tape. The rejecting run eventually stays in $A_S$ and accepts every subsequent block there; the accepting run must then eventually stay in $A_R$ and accept every subsequent block there. Any block after both thresholds lies in $R\cap S$.

## Depends on

- [Deterministic Büchi transducer](deterministic-buchi-transducer.md)
- [Intersection emptiness for deterministic transducers on finite words is undecidable](deterministic-finite-transducer-intersection-emptiness.md)

## Sources

- C. Löding and C. Spinrath, *Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words*, DMTCS 21(3), 2019, Article 4, [doi:10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), [arXiv:1803.06140v5](https://arxiv.org/abs/1803.06140v5), proof of Theorem 2, pp. 8–10 and Fig. 2.
