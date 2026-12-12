# A four-dimensional subshift of finite type whose aperiodic configurations encode state recurrence

The reduction behind the four-dimensional case builds, from a machine and a state, a four-dimensional subshift of finite type that has an aperiodic configuration exactly when the machine can return to that state forever.

**Theorem.** There is a computable map that sends each pair $(\mathcal{M}, q_0)$ of a nondeterministic Turing machine and one of its states to a finite family of four-dimensional patterns over a finite alphabet, defining a [subshift of finite type](subshifts-and-the-aperiodic-domino-problem.md) $X_4 \subseteq \Sigma^{\mathbb{Z}^4}$, such that $X_4$ contains an aperiodic configuration if and only if $(\mathcal{M}, q_0)$ is a positive instance of [State Recurrence](state-recurrence-is-sigma-1-1-complete.md), that is, $\mathcal{M}$ has a run on the empty input visiting $q_0$ infinitely often.

The construction uses a two-dimensional Toeplitz structure carrying the state sequences of the runs of $\mathcal{M}$, two further dimensions in which the resulting subshift may or may not be periodic, and a diagonal subshift of finite type embedded in slices along dimensions $2$ and $3$ or $2$ and $4$, which lets the embedded computation control the length of the periodicity vectors that get broken.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [State Recurrence is Σ¹₁-complete](state-recurrence-is-sigma-1-1-complete.md)

## Proof depends on

None.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Section 4, with the outline of the proof of Theorem 17, Definitions 18 and 19, Lemma 20, Claim 22 (that $X_4$ is a subshift of finite type) and Lemma 23 (its aperiodic configurations and the recurrent runs of $\mathcal{M}$).
