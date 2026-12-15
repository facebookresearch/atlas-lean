# A four-dimensional subshift of finite type whose aperiodic configurations encode state recurrence

The reduction behind the four-dimensional case builds, from a machine and a state, a four-dimensional subshift of finite type that has an aperiodic configuration exactly when the machine can return to that state forever.

**Theorem.** There is a computable map that sends each pair $(\mathcal{M}, q_0)$ of a nondeterministic Turing machine and one of its states to a finite family of four-dimensional patterns over a finite alphabet, defining a [subshift of finite type](subshifts-and-the-aperiodic-domino-problem.md) $X_4 \subseteq \Sigma^{\mathbb{Z}^4}$, such that $X_4$ contains an aperiodic configuration if and only if $(\mathcal{M}, q_0)$ is a positive instance of [State Recurrence](state-recurrence-problem.md), that is, $\mathcal{M}$ has a run on the empty input visiting $q_0$ infinitely often.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The State Recurrence problem](state-recurrence-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lifts of effective subshifts to one more dimension are sofic](lifts-of-effective-subshifts-are-sofic.md)

## Expansion

The construction uses a two-dimensional Toeplitz structure carrying the state sequences of the runs of $\mathcal{M}$, two further dimensions in which the resulting subshift may or may not be periodic, and a diagonal subshift of finite type embedded in slices along dimensions $2$ and $3$ or $2$ and $4$, which lets the embedded computation control the length of the periodicity vectors that get broken. A good expansion links pages for the results that Section 4 of the source rests on, including the existing [effective-lift theorem](lifts-of-effective-subshifts-are-sofic.md): the simulation theorem of Aubrun and Sablik and of Durand, Romashchenko and Shen, that the $(d+1)$-dimensional lifts of a $\mathbb{Z}^d$ effective subshift are sofic (Theorem 4), with the effectiveness of the one-dimensional Toeplitzified state sequences $T_{\mathcal{M}}$ (Lemma 14) and the soficity of their two-dimensional counterpart $T^2_{\mathcal{M}}$ (Lemma 20); Mozes's theorem, which the text after Definition 18 uses to make the two-dimensional Toeplitz structure $X_T^2$ sofic; the diagonal subshift of finite type $D$ and the period-breaking claim for the auxiliary three-dimensional subshifts (Claim 21); that the fusion $X_4$ of those auxiliary subshifts is of finite type (Claim 22); and the equivalence between its aperiodic configurations and the recurrent runs of $\mathcal{M}$ (Lemma 23), whose proof is the three-dimensional sofic one (Lemma 16) with the vectors along the first two dimensions broken by the Toeplitz structure.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Section 4, with the outline of the proof of Theorem 17, Definitions 18 and 19, Lemma 20, Claims 21 and 22 and Lemma 23, Theorem 4 of Section 2, and Lemmas 14 and 16 of Section 3.
