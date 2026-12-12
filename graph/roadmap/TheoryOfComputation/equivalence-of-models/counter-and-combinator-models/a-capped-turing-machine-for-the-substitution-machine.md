# A capped Turing machine for the substitution machine

There is a Turing machine $M_{\mathrm{subst}}$ which, given two binary numbers $k$ and $m$
and a term $s$ of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), halts in time
$O(k \cdot \mathrm{poly}(\min(m, \lVert s \rVert_S)))$ and space $O(\min(m, \lVert s
\rVert_S) + \log m + \log k)$, and ends in one of three ways:

- it outputs a term $t$, and then $s$ has normal form $t$, $m \ge \lVert s \rVert_S$ and $k
  \ge 3\lVert s \rVert_T + 1$;
- it halts in a state named *space bound reached*, and then $m \le 2\lVert s \rVert_S$;
- it halts in a state named *space bound not reached*, and then $k < 3\lVert s \rVert_T + 1$.

The machines are deterministic Turing machines with finitely many tapes over a fixed finite alphabet, their inputs and outputs written on tapes in the source's encodings (programs by one symbol per command and a fifth symbol for de Bruijn indices in unary, and every other natural number in unary unless it is said to be binary); time is the number of steps and space the number of tape cells visited.

The machine runs [the substitution machine](the-substitution-machine.md) on $\tau_s$ for at most $k$ steps and
abandons the run as soon as the next state would exceed size $m$, which is why it must be
stopped before computing a substitution whose result can be quadratic in the sizes it is
given. Which of the last two states it ends in is not determined when both bounds are
exceeded. For a term with no normal form, $\lVert s \rVert_T$ is infinite and only the last
two states can occur.

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- The Turing-machine model and the tape encodings described above.

## Proof depends on

- [The substitution machine takes linearly many steps](the-substitution-machine-takes-linearly-many-steps.md)
- [The substitution machine's state size matches the space measure up to a factor of two](the-substitution-machine-state-size-matches-the-space-measure.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.1 and its proof. In arXiv:1902.07515v1 this is Theorem 18, with
  Section 4 for the tape encodings.
