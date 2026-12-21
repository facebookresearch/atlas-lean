# The substitution machine's state size matches the space measure up to a factor of two

Let $s$ be a term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that reduces to
an abstraction $t$, and let $m = \lVert s \rVert_S$ be the size of the largest term along that
reduction. Then [the substitution machine](the-substitution-machine.md) started in $\tau_s$
reaches $([], [P])$ by a run whose largest state has size $m'$, for some program $P$ and some
$m'$ with $P \rhd t$ and

$$m \le m' \le 2m.$$

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on its big-step characterisation of the space measure,
together with its comparison of term size and program size. Both are internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Lemma 3.2 (substitution machine state size), with the big-step space measure of
  Definition A.2 and Lemma A.2. In arXiv:1902.07515v1 these are Theorem 15, Definition 25 and
  Lemma 27.
