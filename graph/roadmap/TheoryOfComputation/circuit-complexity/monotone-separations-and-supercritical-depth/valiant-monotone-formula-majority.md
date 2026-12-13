# Valiant's theorem: $O(n^{5.3})$-size monotone Boolean formulas for Majority

The $n$-bit Majority function can be computed by a polynomial-size monotone Boolean formula of depth $O(\log n)$, proved via probabilistic amplification of random nested $3$-input majority trees.

**Theorem (Valiant, 1984).** For every odd integer $n \ge 1$, the $n$-bit Majority function $\mathrm{MAJ}_n : \{0, 1\}^n \to \{0, 1\}$ (evaluating to $1$ if and only if at least $(n+1)/2$ input bits equal $1$) is computed by a monotone Boolean formula tree (using only binary $\land$ and $\lor$ gates, with no negations) of leaf count

$$
L^+(\mathrm{MAJ}_n) = O\!\left(n^{5.3}\right)
$$

(specifically $O(n^\alpha)$ for $\alpha = 2 + \log_2(3 + \sqrt{5}) \approx 4.39$ in the tightened analysis of the $3$-variable majority recurrence, and $O(n^{5.3})$ in Valiant's original paper) and depth $O(\log n)$.

## Depends on

- [Boolean formula](../boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Evaluation of a Boolean formula](../boolean-circuits/boolean-formulas-substitution-depth-and-size/eval.md)
- [Depth](../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for monotone (NOT-free) Boolean formula trees and their leaf count $L^+(F)$ on the Boolean formula tree model. Formalize Valiant's probabilistic construction: define the $3$-input majority amplification operator $M_3(x, y, z) = (x \land y) \lor (y \land z) \lor (z \land x)$ (leaf count $4$ as $(x \land y) \lor (z \land (x \lor y))$), whose acceptance probability satisfies $g(p) = 3p^2 - 2p^3$ with fixed point $p = 1/2$ and derivative $g'(1/2) = 3/2$. For a complete $4$-ary tree of height $h = O(\log n)$ whose leaves are drawn independently and uniformly from the $n$ input variables $x_1, \dots, x_n$, prove that: (1) on any input with Hamming weight $\ge (n+1)/2$ (resp. $\le (n-1)/2$), the root evaluates to $1$ (resp. $0$) with failure probability $< 2^{-n}$; and (2) by a union bound over all $2^n$ inputs in $\{0, 1\}^n$, at least one fixed deterministic monotone formula tree of size $4^h = O(n^{5.3})$ computes $\mathrm{MAJ}_n$ exactly on all inputs.

## Sources

- L. G. Valiant, "Short monotone formulae for the majority function", *Journal of Algorithms* 5(3) (1984), 363–366.
