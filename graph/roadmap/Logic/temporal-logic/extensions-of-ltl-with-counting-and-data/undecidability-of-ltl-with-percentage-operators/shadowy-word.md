# Shadowy words

Let $\mathrm{AP}$ be the countably infinite set of atomic propositions (letters) of [LTL with percentage operators](../ltl-with-percentage-operators.md), and fix two distinct letters $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$.

**Definition.** A nonempty finite word $w = w_0 w_1 \cdots w_{|w|-1}$ over $2^{\mathrm{AP}}$ is *shadowy* (with respect to $\mathit{wht}$ and $\mathit{shdw}$) if:

1. its length $|w|$ is even;
2. every even position $i$ with $0 \le i < |w|$ has $\mathit{wht} \in w_i$;
3. every odd position $i$ with $0 \le i < |w|$ has $\mathit{shdw} \in w_i$;
4. no position $i$ with $0 \le i < |w|$ contains both $\mathit{wht}$ and $\mathit{shdw}$.

Labels from $\mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ are unconstrained. Even positions (those labelled with $\mathit{wht}$) are called *white* positions, and their odd successors (labelled with $\mathit{shdw}$) are called their *shadows*.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Definition 1, p. 86 (Definition 3.1 of arXiv:2007.01233v4).
