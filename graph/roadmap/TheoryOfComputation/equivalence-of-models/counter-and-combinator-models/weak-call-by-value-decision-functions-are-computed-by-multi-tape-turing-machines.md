# Weak call-by-value decision functions are computed by Turing machines in polynomial time and linear space

Let $\Sigma$ be a finite alphabet with $\{\mathsf{true}, \mathsf{false}\} \subseteq \Sigma$, let $f : \Sigma^* \to \{\mathsf{true}, \mathsf{false}\}$, and let $T, S : \mathbb{N} \to \mathbb{N}$ with $T, S \in \Omega(n)$: there are a constant $c > 0$ and an $n_0 \in \mathbb{N}$ with $T(n) \ge c\,n$ and $S(n) \ge c\,n$ for all $n \ge n_0$. Suppose that $f$, viewed as a function $\Sigma^* \to \Sigma^*$ whose values are one-letter words, is [computable by $\mathsf{L}$ in time $T$ and space $S$](weak-call-by-value-lambda-calculus-and-its-cost-measures.md), with strings encoded as terms by their Scott encodings. Then $f$ is [computable by a multi-tape Turing machine](boolean-valued-functions-computed-by-multi-tape-turing-machines.md) in time $O(\mathrm{poly}(T(n)))$ and space $O(S(n))$: there are a polynomial $p$ and a constant $C$ such that $f$ is computable by a Turing machine in time $n \mapsto p(T(n))$ and space $n \mapsto C\,S(n) + C$.

The machine runs the shared-representation simulation on the term $s_f\,\ulcorner x \urcorner$, where $s_f$ is the term that computes $f$, and then reads the Boolean result off the computed heap and closure. The two Boolean outputs have constant size, so this last step stays within the stated bounds.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Boolean-valued functions computed by multi-tape Turing machines in time and space](boolean-valued-functions-computed-by-multi-tape-turing-machines.md)

## Proof depends on

- [Weak call-by-value normal forms are computed in polynomial time as shared representations](shared-normal-forms-of-weak-call-by-value-terms-in-polynomial-time.md)
- [Reading off a Boolean normal form from a heap and a closure](reading-off-a-boolean-normal-form-from-a-heap-and-a-closure.md)

## Expansion

Before this node becomes ready, add or link the Scott encoding of strings over $\Sigma$ as terms, with which the input $\ulcorner x \urcorner$ and the output $\ulcorner f(x) \urcorner$ are given (Forster, Kunze and Roth, Section 5; Dal Lago and Accattoli, arXiv:1711.10078, Section 4) (statement prerequisite).

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 1.2 (1) and its proof in Section 6, using Theorem 4.3 and Lemma 4.2 (Theorem 2 (1), Theorem 20 and Lemma 22 of arXiv:1902.07515v1).
