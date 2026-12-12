# Saks–Wigderson: randomized decision-tree complexity of AND-OR trees

Saks and Wigderson determined the zero-error randomized decision-tree complexity of the complete binary AND–OR (NAND) tree: it is order beta to the height, with beta equal to (1 + sqrt 33)/4, while deterministic trees must read all leaves.

**Theorem (Saks–Wigderson, 1986).** Let $T_h$ be the Boolean function on $n = 2^h$ variables computed by the complete binary tree of height $h$ whose internal nodes are $\mathrm{NAND}$ gates (equivalently, alternating $\wedge$ and $\vee$ levels up to negations). Let $R_0(T_h)$ be its zero-error randomized decision-tree complexity: the minimum over distributions on deterministic decision trees that compute $T_h$ correctly on every input of the maximum over inputs of the expected number of queried variables. Then

$$
R_0(T_h) = \Theta(\beta^h) = \Theta(n^{\log_2 \beta}), \qquad \beta = \frac{1 + \sqrt{33}}{4}, \quad \log_2 \beta \approx 0.7537,
$$

while the deterministic decision-tree complexity of $T_h$ is $n$.

## Expansion

Upper bound: evaluate a uniformly random child first and the other child only if needed. Let $a_h$ and $b_h$ be the worst-case expected costs on inputs where the root has value $0$ and $1$. A $\mathrm{NAND}$ node of value $0$ has both children of value $1$, so $a_h = 2 b_{h-1}$; on the hardest inputs a node of value $1$ has exactly one child of value $0$, found first with probability $1/2$, so $b_h = a_{h-1} + \tfrac12 b_{h-1}$. The matrix $\begin{pmatrix} 0 & 2 \\ 1 & 1/2 \end{pmatrix}$ has dominant eigenvalue $\beta$, the root of $\lambda^2 - \lambda/2 - 2 = 0$. Lower bound: apply Yao's minimax principle for zero-error algorithms with the distribution defined recursively from the root value: a node of value $0$ gets two children of value $1$, and a node of value $1$ gets exactly one child of value $0$, chosen uniformly. Saks and Wigderson prove by induction on $h$ that every deterministic tree that is correct on all inputs has expected cost at least $\Omega(\beta^h)$ under these root-value-conditioned distributions.

Key unstated prerequisites needed before this node is ready for formalization:

- Zero-error randomized decision-tree complexity and Yao's minimax principle for Las Vegas algorithms.
- Recursive root-value-conditioned hard distributions on the NAND tree.
- Linear recurrences and their dominant eigenvalue.

## Depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)
- [Yao's minimax principle](../../randomized-and-quantum-complexity/yao-s-minimax-principle/yao-minimax.md)

## Proof depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)
- [Yao's minimax principle](../../randomized-and-quantum-complexity/yao-s-minimax-principle/yao-minimax.md)

## Sources

- M. Saks and A. Wigderson, "Probabilistic Boolean decision trees and the complexity of evaluating game trees", 27th Annual Symposium on Foundations of Computer Science (FOCS 1986), 29–38, [doi:10.1109/SFCS.1986.44](https://doi.org/10.1109/SFCS.1986.44) (main theorem for binary NAND trees).
