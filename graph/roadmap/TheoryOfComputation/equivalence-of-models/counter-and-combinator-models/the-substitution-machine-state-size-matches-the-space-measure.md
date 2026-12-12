# The substitution machine's state size matches the space measure up to a factor of two

Let $s$ be a term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that reduces to
an abstraction $t$, and let $m = \lVert s \rVert_S$ be the size of the largest term along that
reduction. Then [the substitution machine](the-substitution-machine.md) started in $\tau_s$
reaches $([], [P])$ by a run whose largest state has size $m'$, for some program $P$ and some
$m'$ with $P \rhd t$ and

$$m \le m' \le 2m.$$

So the machine's space is within a constant factor of the space measure of the term, in both
directions; the lower bound is what keeps a simulation from reporting a smaller space than the
term uses, and the upper bound is what makes the overhead constant.

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on its big-step characterisation of the space measure,
together with its comparison of term size and program size. Both are internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3 (the two abstract machines; its Lemmas 3.1 to 3.4 are their step and
  state-size bounds). In arXiv:1902.07515v1 this bound is Theorem 15 (substitution machine
  state size), with the big-step space measure of Definition 25 and Lemma 27.
