# Asymptotic expansion of the $(k, l)$-Göbel sequence

For every natural number $k \ge 2$ there are real coefficients $a_1, a_2, \dots$ depending only on $k$.
For each natural number $l \ge 2$, let $g_{k,l}$ be the $(k, l)$-Göbel sequence. There is a real number
$C > 1$, which may depend on $k$ and $l$, such that for every natural number $R$, as $n \to \infty$,
the expansion is

$$
g_{k,l}(n) - C^{k^n} n^{1/(k-1)} \Bigl(1 + \sum_{r=1}^{R} \frac{a_r}{n^r}\Bigr) =
O\Bigl(\frac{C^{k^n} n^{1/(k-1)}}{n^{R+1}}\Bigr).
$$

In other words, $g_{k,l}(n) \sim C^{k^n} n^{1/(k-1)} \bigl(1 + \sum_{r \ge 1} a_r / n^r\bigr)$ as
an asymptotic expansion, generalizing Zagier's asymptotic for Göbel's sequence.

## Sources

- Hibiki Gima, Toshiki Matsusaka, Taichi Miyazaki, and Shunta Yara, *On Integrality and Asymptotic Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1, Theorem 4 (`jis-2024-24.8.1-thm-4`).
