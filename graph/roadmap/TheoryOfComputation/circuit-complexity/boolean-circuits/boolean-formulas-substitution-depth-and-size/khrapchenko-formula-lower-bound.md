# Khrapchenko's theorem: quadratic de Morgan formula size lower bound

The de Morgan formula leaf size of any Boolean function is lower-bounded by the squared edge density between any subsets of its $0$-inputs and $1$-inputs in the Boolean hypercube, yielding a tight $\Omega(n^2)$ lower bound for Parity.

**Theorem (Khrapchenko, 1971).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function, let $A \subseteq f^{-1}(0)$ and $B \subseteq f^{-1}(1)$ be nonempty subsets, and let $E(A, B) = \{(a, b) \in A \times B : d_H(a, b) = 1\}$ be the set of hypercube edges between $A$ and $B$. Then the minimum leaf count $L(f)$ (number of literal-leaf occurrences, as in `leaf-size.md`; for a de Morgan formula with negations pushed to leaves, $L(f) = g_{\land,\lor}(f) + 1 \le \mathrm{size}(f) + 1$ where $\mathrm{size}$ counts all internal gates) of any de Morgan formula over $\{\land, \lor, \neg\}$ computing $f$ satisfies

$$
L(f) \ge \frac{|E(A, B)|^2}{|A| \cdot |B|}.
$$

In particular, for the $n$-variable Parity function $\oplus_n(x_1, \dots, x_n)$, taking $A = \oplus_n^{-1}(0)$ and $B = \oplus_n^{-1}(1)$ gives $L(\oplus_n) \ge n^2$.

## Depends on

- [Boolean formula](boolean-formula.md)
- [Leaf Size](../../minimum-circuit-size-problem/leaf-size.md)
- [Is Formula](../../minimum-circuit-size-problem/is-formula.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Define the Khrapchenko measure $\mu(A, B) = |E(A, B)|^2 / (|A| \cdot |B|)$ for disjoint nonempty subsets $A, B \subseteq \{0, 1\}^n$ (with $\mu = 0$ if either set is empty), and add the de Morgan normal-form lemma (pushing negations to leaves preserves leaf count). Prove by structural induction on a de Morgan formula $F$ computing $f$ that $L(F) \ge \mu(A, B)$: (1) for a single literal $x_i$ or $\neg x_i$, every pair $(a, b) \in E(A, B)$ differs solely in coordinate $i$, so $|E(A, B)| \le \min(|A|, |B|)$ and $\mu(A, B) \le 1$; (2) for $F = F_1 \lor F_2$ (and dually $F_1 \land F_2$), partition $B = B_1 \sqcup B_2$ according to $F_1$ and $F_2$ and apply the Cauchy–Schwarz inequality to show $\mu(A, B_1) + \mu(A, B_2) \ge \mu(A, B)$. Deduce $L(\oplus_n) \ge n^2$.

## Sources

- V. M. Khrapchenko, "A method of determining lower bounds for the complexity of Π-schemes", *Mathematical Notes of the Academy of Sciences of the USSR* 10(1) (1971), 474–479.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 6.
