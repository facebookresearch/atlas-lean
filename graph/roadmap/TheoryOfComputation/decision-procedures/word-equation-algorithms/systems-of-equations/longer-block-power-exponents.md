# The two-block power equation with the longer word repeated

Let $x,y,z$ be words over an alphabet, with $xy\ne yx$ and $|y|\le |x|$. If $x^j y=z^\ell$ for integers $j,\ell\ge 2$, then $j=\ell=2$.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)

## Proof depends on

- [Periodicity lemma of Fine and Wilf](fine-and-wilf-periodicity-lemma.md)
- [The conjugacy equation in a free monoid](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/append-eq-append-iff-conjugate.md)

## Proof

In Case 2 of their proof, Holub, Raška and Starosta compare the periods of $x^j$ to write $z=x^{j-1}u$ with $u$ nonempty. Comparing lengths in $x^j y=z^\ell$ then gives

$$
|y|=(\ell j-\ell-j)|x|+\ell |u|.
$$

Since $|y|\le |x|$ and $|u|>0$, the integer $\ell j-\ell-j$ is not positive. With $\ell,j\ge 2$ this forces both exponents to be $2$.

## Sources

- Štěpán Holub, Martin Raška and Štěpán Starosta, [“Binary Codes that do not Preserve Primitivity”](https://doi.org/10.1007/s10817-023-09674-2), *Journal of Automated Reasoning* 67, article 25 (2023), §3, proof of Theorem 8, Case 2 ($j\ge 2$, $k=1$).
