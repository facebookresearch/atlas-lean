# The condition RegInvRel

Let $\Sigma$ be a finite alphabet and $\mathcal O$ a class of nondeterministic partial string functions $f : (\Sigma^*)^r \to 2^{\Sigma^*}$ (of any arities $r \ge 1$), each given by a finite description. $\mathcal O$ satisfies *RegInvRel* (the inverse relation preserves regularity) if for every $f \in \mathcal O$, of arity $r$, and every nondeterministic finite automaton $A$ over $\Sigma$, the [pre-image](pre-image-of-a-language-under-a-string-operation.md) $\mathrm{Pre}_{R_f}(L(A))$ is a [recognisable](recognisable-relations.md) $r$-ary relation and a representation of it is computable from $A$ and the description of $f$.

## Depends on

- [Pre-image of a language under a string operation](pre-image-of-a-language-under-a-string-operation.md)
- [Recognisable relations](recognisable-relations.md)

## Remarks

The source's claims beyond the statement above. Example 3.4: "Let us consider the string function $f$ on the alphabet $\{0, 1\}$ that transforms the unary representations of natural numbers into their binary representations, namely, $f(1^n) = b_0 b_1 \dots b_m$ such that $n = 2^m b_0 + \dots + 2 b_{m-1} + b_m$ and $b_0 = 1$. … We claim that $f$ does not satisfy the RegInvRel condition. To see this, consider the regular language $L = \{1 0^i \mid i \in \mathbb N\}$. Then $\mathrm{Pre}_{R_f}(L)$ comprises the strings $1^{2^j}$ with $j \in \mathbb N$, which is evidently non-regular." On concatenation (Section 6.2.1): "The pre-image of a regular language $L$ for concatenation $x := y \circ z$ can be computed by representing $L$ as an FA, say with $n$ states, and generating a union $\bigcup_{i=1}^{n} L^{(i)}_1 \times L^{(i)}_2$ in which the accepting state of $L^{(i)}_1$ and the initial state of $L^{(i)}_2$ iterate over all $n$ states of $L$ [3]."

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3, the condition RegInvRel (stated for the operations of a symbolic execution) and Example 3.4; Section 6.2.1.
