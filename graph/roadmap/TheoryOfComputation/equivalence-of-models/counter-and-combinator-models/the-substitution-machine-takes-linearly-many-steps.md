# The substitution machine takes linearly many steps

Let $s$ be a term of [the weak call-by-value λ-calculus $\mathsf{L}$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md) that reduces in
exactly $k$ β-steps to an abstraction $t$. Then [the substitution
machine](the-substitution-machine.md) started in $\tau_s$ reaches, in exactly $3k + 1$ steps,
a state $([], [P])$ with empty task stack and one program $P$ on the value stack, and that
program [represents](programs-the-compiled-form-of-weak-call-by-value-terms.md) $t$, that is
$P \rhd t$.

In particular the machine takes $3\lVert s \rVert_T + 1$ steps on a term $s$ that has a normal
form, so its step count is linear in the time measure.

## Depends on

- [The substitution machine](the-substitution-machine.md)
- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

The source proves this by induction on its big-step characterisation of the time measure,
using its lemmas on $\varphi$ and on the compatibility of term and program substitution. Those lemmas are
internal to the source.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3 (the two abstract machines; its Lemmas 3.1 to 3.4 are their step and
  state-size bounds). In arXiv:1902.07515v1 this bound is Theorem 14 (substitution machine
  runtime), with the big-step time measure of Definition 24 and Lemma 26.
