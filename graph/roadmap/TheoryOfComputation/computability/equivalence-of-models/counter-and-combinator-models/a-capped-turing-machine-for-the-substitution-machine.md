# A capped Turing machine for the substitution machine

There is a Turing machine $M_{\mathrm{subst}}$ which, given two binary numbers $k$ and
$m$ and a closed term $s$ of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), halts in time
$O(k \cdot \mathrm{poly}(\min(m, \lVert s \rVert_S)))$ and space $O(\min(m, \lVert s
\rVert_S) + \log m + \log k)$, and ends in one of three ways:

- it outputs a term $t$, and then $s$ has normal form $t$, $m \ge \lVert s \rVert_S$ and $k
  \ge 3\lVert s \rVert_T + 1$;
- it halts in a state named *space bound reached*, and then $m \le 2\lVert s \rVert_S$;
- it halts in a state named *space bound not reached*, and then $k < 3\lVert s \rVert_T + 1$.

The machine is a deterministic multi-tape Turing machine whose bounds are per input, as in
[computability in time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md): on the encoding of an input $x$ it halts within
$T(x)$ steps and visits at most $S(x)$ work-tape cells ([the space of a
computation](../../../complexity-classes/containments-between-time-and-space-classes/space-used.md)), with $T$ and $S$ the bounds above up to constant factors. A term
is written as its program $\gamma s$, one symbol per command and a fifth symbol for each unit
of a de Bruijn index. Natural numbers are written in unary, or in binary where the statement
says so. Tuples, closures, heap entries and heaps are written componentwise with a separator.
A fixed symbol code maps these words injectively to binary words. Each outcome without data is a fixed output word,
$\langle\text{reached}\rangle$ or $\langle\text{not reached}\rangle$; the statement is that
the machine computes some function whose value on $(k, m, s)$ is a term $t$,
$\langle\text{reached}\rangle$ or $\langle\text{not reached}\rangle$, satisfying the
condition listed for that case.

Here $s$ ranges over the closed terms of the calculus, as the source's measures do. The machine runs [the substitution
machine](the-substitution-machine.md) on $\tau_s$ for at most $k$ steps, abandoning the run as soon as the next
state is known to exceed size $m$ and before it spends more than $\Theta(m)$ space; the source
notes this is necessary because a program substitution can have size quadratic in the sizes of
the programs it is given. Which of the last two states the machine ends in is not determined
when both bounds are exceeded. For a closed term with no normal form the source reads $\lVert s \rVert_T$ as
infinite (Section 4.1, after Theorem 4.1); this page reads $\lVert s \rVert_S$ as infinite
there as well, so the first case cannot occur and the bounds hold with $\min(m, \lVert s
\rVert_S) = m$.

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [The space of a computation](../../../complexity-classes/containments-between-time-and-space-classes/space-used.md)
- [Computability in time and space](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/computable-in-time-and-space-iff-exists.md)

## Proof depends on

- [The substitution machine's state size matches the space measure up to a factor of two](the-substitution-machine-state-size-matches-the-space-measure.md)
- [The substitution machine takes linearly many steps](the-substitution-machine-takes-linearly-many-steps.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 4.1 and its proof, with the opening paragraph of Section 4 for the tape
  encodings. In arXiv:1902.07515v1 this is Theorem 18.
