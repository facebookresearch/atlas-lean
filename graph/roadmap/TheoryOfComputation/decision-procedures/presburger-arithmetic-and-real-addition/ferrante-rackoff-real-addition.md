# Ferrante–Rackoff decision procedure for real addition

The first-order theory of the real numbers with addition and order admits quantifier elimination and is decidable in exponential space; each successive quantifier may be restricted to its own finite range of rationals of doubly exponential size.

**Theorem (Ferrante and Rackoff, 1975).** Consider the first-order theory of $(\mathbb R, +, <, 0, 1)$, whose atomic formulas compare rational linear combinations of variables with rational constants, and measure a sentence by its length $L$ with numbers written in binary. (i) The theory admits effective quantifier elimination (Section 3). (ii) For a prenex sentence $Q_1 x_1 \cdots Q_n x_n\, \psi$ there are bounds $B_1 \le B_2 \le \cdots \le B_n \le 2^{2^{cL}}$, computable from $L$ and $i$, with $c$ an absolute constant, such that the sentence is true over $\mathbb R$ if and only if it is true when each quantifier $Q_i x_i$ is restricted to the finite set $F_i$ of rationals whose numerator and denominator have absolute value at most $B_i$ (Section 4, Lemma 3). The bounds depend on the position of the quantifier: a common finite range for all quantifiers does not suffice, as $\forall x\, \exists y\, (y > x)$ is true over $\mathbb R$ but false over every nonempty finite set, by taking $x$ maximal. (iii) Consequently the theory is decidable in deterministic space $2^{O(L)}$, hence in deterministic time $2^{2^{O(L)}}$ (Section 4, Theorem 2).

## Expansion

For the elimination of a single existential quantifier, $\exists x\, \varphi$ is equivalent to a finite disjunction of instances of $\varphi$: at the midpoints $(t_j + t_k)/2$ of pairs of terms $t_j, t_k$ bounding $x$ in $\varphi$ (including $j = k$), and at the two unbounded ends, which are handled by evaluating each atom in the limit $x \to -\infty$ or $x \to +\infty$ (an atom $x < t$ becomes true at $-\infty$ and false at $+\infty$), not by substituting real values. The truth of $\varphi$ is constant on the open intervals between consecutive bounds, which gives correctness. For the space bound, Ferrante and Rackoff use an Ehrenfeucht–Fraïssé-type argument showing that witnesses for the $i$-th quantifier can be chosen among rationals whose size is controlled by the sizes of the values already chosen, which yields the per-quantifier ranges $F_i$; evaluating the sentence by enumerating these ranges recursively uses exponential space. The Fischer–Rabin exponential lower bound is a separate comparison result.

Key unstated prerequisites needed before this node is ready for formalization:

- Test-point quantifier elimination for linear real arithmetic with limit evaluation at the unbounded ends
- Per-quantifier size bounds on rational witnesses
- Recursive evaluation of quantifiers over finite ranges in exponential space

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Ferrante and C. Rackoff, "A decision procedure for the first order theory of real addition with order", SIAM Journal on Computing 4(1) (1975), 69–76, [doi:10.1137/0204006](https://doi.org/10.1137/0204006) (Section 3, quantifier elimination; Section 4, Lemma 3 and Theorem 2).
