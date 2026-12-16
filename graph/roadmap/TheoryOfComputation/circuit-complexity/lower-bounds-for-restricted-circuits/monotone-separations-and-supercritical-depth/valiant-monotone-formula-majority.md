# Valiant's theorem: $O(n^{5.3})$-size monotone Boolean formulas for Majority

The $n$-bit Majority function admits monotone Boolean formulas of polynomial leaf size $O(n^{5.3})$ and depth $O(\log n)$, proved non-constructively by random recursive amplification with four-input $\land$/$\lor$ blocks.

**Theorem (Valiant, 1984).** For every odd integer $n \ge 1$, the $n$-bit Majority function $\mathrm{MAJ}_n : \{0, 1\}^n \to \{0, 1\}$ (evaluating to $1$ if and only if at least $(n + 1)/2$ input bits equal $1$) is computed by a monotone (NOT-free) Boolean formula tree (over binary $\land$ and $\lor$) of depth $O(\log n)$ and leaf count

$$
L^+(\mathrm{MAJ}_n) = O\!\left(n^{5.3}\right).
$$

## Depends on

- [Boolean formula](../../boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Evaluation of a Boolean formula](../../boolean-circuits/boolean-formulas-substitution-depth-and-size/eval.md)
- [Depth](../../boolean-circuits/boolean-formulas-substitution-depth-and-size/depth.md)
- [The majority language](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for monotone (NOT-free) Boolean formula trees and their leaf count $L^+(F)$ on the Boolean formula tree model. Define Valiant's random monotone formula distribution $F_k$ of height $2k$ whose internal layers repeat the depth-$2$ block $g(a, b, c, d) = (a \land b) \lor (c \land d)$ (4 leaves per block) and whose leaves are drawn independently from a biased distribution over $\{x_1, \dots, x_n, 0, 1\}$ calibrated so that an input of Hamming weight $(n - 1)/2$ (respectively $(n + 1)/2$) produces leaf acceptance probability just below (respectively just above) the unstable fixed point $\phi = (\sqrt{5} - 1)/2$ of $f(p) = 1 - (1 - p^2)^2$ (where $f'(\phi) = 4\phi(1 - \phi^2) = 4\phi^2 \approx 1.528 > 1$). Show that $k_1 = \log_{4\phi^2}(n) + O(1)$ amplification steps expand the $\Omega(1/n)$ gap around $\phi$ to a constant gap, and $k_2 = \log_2 n + O(1)$ subsequent squaring steps drive the error on every input below $2^{-n}$, giving total leaf count $4^{k_1 + k_2} = O(n^{2 + 2 / \log_2(4\phi^2)}) = O(n^{5.271}) \subseteq O(n^{5.3})$. Conclude by a union bound over all $2^n$ inputs that at least one deterministic monotone formula tree computes $\mathrm{MAJ}_n$ exactly.

## Sources

- L. G. Valiant, "Short monotone formulae for the majority function", *Journal of Algorithms* 5(3) (1984), 363–366.
