# Aaronson's theorem: quantum polynomial time with postselection equals PP ($\mathsf{PostBQP} = \mathsf{PP}$)

Endowing polynomial-time quantum computation with the ability to postselect on arbitrary nonzero-probability measurement outcomes characterizes the classical counting class $\mathsf{PP}$ exactly, yielding an elementary quantum proof that $\mathsf{PP}$ is closed under intersection.

**Theorem (Aaronson, 2005).** Fix a universal quantum gate set with real algebraic amplitudes (for example, Hadamard and Toffoli gates). Let $\mathsf{PostBQP}$ be the class of languages $L$ for which there exists a polynomial-time uniform family of quantum circuits $\{C_n\}$ over that gate set with two designated output qubits (a *postselection* qubit $P$ and an *output* qubit $O$) such that for every input $x \in \{0, 1\}^n$:

1. $\Pr[P = 1] > 0$;
2. if $x \in L$, then $\Pr[O = 1 \mid P = 1] \ge 2/3$;
3. if $x \notin L$, then $\Pr[O = 1 \mid P = 1] \le 1/3$.

Then

$$
\mathsf{PostBQP} = \mathsf{PP}.
$$

In particular, since $\mathsf{PostBQP}$ is closed under union, intersection, and polynomial-time truth-table reductions via error amplification, this yields a direct quantum proof of the Beigel–Reingold–Spielman and Fortnow–Reingold closure theorems for $\mathsf{PP}$.

## Depends on

- [BQP](../../../complexity-classes/time-and-space-complexity-classes/bqp.md)
- [Probabilistic polynomial time with unbounded error](../../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Proof depends on

- [Path-sum expansion of quantum circuit amplitudes](path-sum-expansion-of-quantum-circuit-amplitudes.md)
- [Acceptance probabilities of Gaussian-rational circuits as GapP ratios](remaining-clauses-of-path-sum-expansion-of-circuit-amplitude.md)

## Expansion

Formalize $\mathsf{PostBQP}$ over the universal Hadamard + Toffoli gate set (all circuit amplitudes have the form $a / \sqrt{2}^k$ with integer $a$, so acceptance probabilities are dyadic rationals). Prove both inclusions: (1) (**$\mathsf{PostBQP} \subseteq \mathsf{PP}$**) Express the unnormalized probabilities $\Pr[O = 1 \land P = 1]$ and $\Pr[P = 1]$ as integer Feynman path-integral sums ([path-sum amplitude expansion](path-sum-expansion-of-quantum-circuit-amplitudes.md) and [remaining path-sum clauses](remaining-clauses-of-path-sum-expansion-of-circuit-amplitude.md), i.e. $\mathsf{GapP}$ functions), so the sign test $2\Pr[O = 1 \land P = 1] - \Pr[P = 1] > 0$ (which cleanly separates $\Pr[O=1 \mid P=1] \ge 2/3$ from $\le 1/3$, including equality at $2/3$) decides $L$ in $\mathsf{PP}$; (2) (**$\mathsf{PP} \subseteq \mathsf{PostBQP}$**) Given $f : \{0, 1\}^n \to \{0, 1\}$ with $s = |f^{-1}(1)|$, prepare $\frac{1}{\sqrt{2^n}} \sum_x |x\rangle |f(x)\rangle$, apply $H^{\otimes n}$ and postselect on $|0^n\rangle$ to obtain the single-qubit state proportional to $(2^n - s)|0\rangle + s|1\rangle$, and postselect on a rotated basis parameterized by exponentially spaced weights $\alpha |0\rangle + \beta |1\rangle$ to test whether $s > 2^{n-1}$ with bounded error.

## Sources

- S. Aaronson, "Quantum computing, postselection, and probabilistic polynomial-time", *Proceedings of the Royal Society A* 461(2063) (2005), 3473–3482.
