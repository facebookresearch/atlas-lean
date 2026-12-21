# Bayer–Diaconis cutoff theorem for Gilbert–Shannon–Reeds riffle shuffles

The Gilbert–Shannon–Reeds riffle shuffle on $S_n$ exhibits total-variation cutoff at $\frac{3}{2}\log_2 n$ shuffles with $O(1)$ window and explicit Gaussian limit profile $1 - 2\Phi(-2^{-c}/(4\sqrt{3}))$.

Let $Q^{*m}_n$ denote the distribution on the symmetric group $S_n$ ($n \ge 1$) after $m$ independent Gilbert–Shannon–Reeds $2$-shuffles (equivalently a single $2^m$-shuffle, whose mass function depends only on the number of rising sequences via the Bayer–Diaconis formula), and let $U_n$ be the uniform distribution on $S_n$. Writing $c_n(m) := m - \frac{3}{2}\log_2 n$, uniformly over integers $m \ge 1$ with $c_n(m)$ in any compact subset of $\mathbb{R}$,

$$
\bigl\|Q_n^{* m} - U_n\bigr\|_{\mathrm{TV}} = 1 - 2\Phi\left(\frac{-2^{-c_n(m)}}{4\sqrt{3}}\right) + o(1) \qquad (n \to \infty),
$$

so along any sequence $m_n$ with $m_n - \frac{3}{2}\log_2 n \to c \in \mathbb{R}$, the total-variation distance converges to $1 - 2\Phi(-2^{-c}/(4\sqrt{3}))$, where $\Phi$ is the standard normal cumulative distribution function. In particular, riffle shuffling exhibits total-variation cutoff at $t_n = \frac{3}{2}\log_2 n$ with constant-order window $w_n = 1$.

## Depends on

- [Bayer–Diaconis formula for $a$-shuffles](../../../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/card-sort-eq.md)
- [Cutoff window and the product condition](aldous-diaconis-cutoff-window-and-product-condition.md)

## Proof depends on

- [Bayer–Diaconis formula for $a$-shuffles](../../../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/card-sort-eq.md)
- [Cutoff window and the product condition](aldous-diaconis-cutoff-window-and-product-condition.md)

## Sources

- D. Bayer and P. Diaconis, *Trailing the dovetail shuffle to its lair*, Ann. Appl. Probab. 2 (1992), 294–313, Theorem 1 and Theorem 2, [Project Euclid](https://doi.org/10.1214/aoap/1177005705).
- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 8, Section 8.3 and Chapter 18, Section 18.2.
