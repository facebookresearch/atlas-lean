# A one-counter net accepts the reversals of the non-runs of a lossy counter machine

From a lossy counter machine and one of its locations one can compute a one-counter net that, from counter $0$, accepts exactly the words whose reversal does not encode a run of the machine from the configuration at that location with all counters $0$.

Let $M$ be a [lossy counter machine](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) with locations $\mathit{Loc}$ and counters $c_1,\dots,c_n$, whose runs are finite sequences of configurations each obtained from the previous one by a lossy step, and let $\ell_0\in\mathit{Loc}$. Over the alphabet $\Sigma=\mathit{Loc}\cup\{z_1,\dots,z_n\}$, a configuration $\langle\ell,a_1,\dots,a_n\rangle$ is encoded by the word $\ell\,z_1^{a_1}\cdots z_n^{a_n}$, and a run by the concatenation of the encodings of its configurations, in order. For a word $w$ write $w^R$ for its reversal, and let $N_{M,\ell_0}\subseteq\Sigma^\ast$ be the set of words $w$ such that $w^R$ does not encode a run of $M$ that starts at $\langle\ell_0,0,\dots,0\rangle$.

**Lemma (Almagor and Yeshurun).** Under standard effective encodings of lossy counter machines with a location and of one-counter nets, there is a computable map sending $M$ and $\ell_0$ to a [one-counter net](determinization-notions-for-one-counter-nets.md) $\mathcal A$ over $\Sigma$ with $\mathcal L(\mathcal A,0)=N_{M,\ell_0}$.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion adds a page for each of the following.

- For each counter and each transition of $M$, a one-counter net that reads the encodings of two consecutive configurations, the later one first, and accepts from counter $0$ exactly when the pair violates that transition at that counter, with one net each for an increment of the counter, a decrement of the counter and an operation on another counter (Figure 6(a), with $X$ equal to $-2$, $0$ and $-1$), and one for a zero test of the counter (Figure 6(b); Appendix A.3.1, pp. 16–17).
- A one-counter net that accepts from counter $0$ exactly the words whose last configuration has a nonzero counter (Figure 6(c), p. 16).
- The regularity of the well-formed words, the reversed concatenations of configuration encodings whose last location is $\ell_0$ and whose consecutive locations are joined by transitions of $M$ (p. 17).
- The main construction, which combines these nets through states for the locations of $M$ (Appendix A.3.2, pp. 17–18).

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0), with the numbering and page numbers of the arXiv version: lossy counter machines (Section 4, p. 5, where a zero test also asks the counter to be zero before the step), the encoding of runs and Lemma 4 with its proof sketch (Section 4.1, pp. 5–6), and Appendix A.3 (pp. 16–18), whose gadget for a zero test checks the counter only after the step (Figure 6(b), p. 16).
