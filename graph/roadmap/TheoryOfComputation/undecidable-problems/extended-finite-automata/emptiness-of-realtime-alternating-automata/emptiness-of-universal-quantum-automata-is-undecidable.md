# Emptiness of universal quantum finite automata is undecidable

No algorithm decides, given a quantum finite automaton with rational amplitudes, whether some
input word is accepted with probability exactly $1$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness problem for
universal quantum finite automata (UQFAs, see [quantum finite automata](quantum-finite-automata.md)) whose
operation elements and accepting projection have rational entries is undecidable: no algorithm decides, given such a quantum
finite automaton $M$, whether there is a word $w$ with $f_M(w) = 1$ (Corollary 4.2).

A universal quantum automaton accepts the words of acceptance probability $1$, so its
emptiness problem asks whether the value $1$ is attained. That is the question [non-strict
thresholds for measure-once quantum automata](../../../automata-and-formal-languages/regular-languages-and-finite-automata/quantum-finite-automata/non-strict-thresholds-for-measure-once-quantum.md) shows undecidable, carried to the model
of this page: a measure-once automaton $A$ with rational orthogonal matrices $X_\alpha$,
initial row vector $s$ and projection $P$ becomes a quantum finite automaton $M$ in which each
letter $\alpha$ acts by the single operation element $X_\alpha^{\mathsf{T}}$, the left
end-marker acts by a rational orthogonal matrix taking the initial basis vector $|q_1\rangle$ to
the column $s^{\mathsf{T}}$ — the identity if the two are equal, and otherwise the Householder
reflection exchanging them — the right end-marker acts by the identity, and $P_a = P$. Then
$f_M(w) = \mathrm{Val}_A(w) \le 1$, so $f_M(w) \ge 1$ holds exactly when $f_M(w) = 1$.

By contrast, emptiness is [decidable for nondeterministic quantum
automata](emptiness-is-decidable-for-nondeterministic-quantum-automata.md), which accept the words of positive acceptance probability, even for
algebraic amplitudes.

## Depends on

- [Quantum finite automata](quantum-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-strict thresholds for measure-once quantum automata are undecidable](../../../automata-and-formal-languages/regular-languages-and-finite-automata/quantum-finite-automata/non-strict-thresholds-for-measure-once-quantum.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Corollary 4.2 and the paragraph before it, with Theorem 4.1 for the contrast.
