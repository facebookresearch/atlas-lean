# A split prime to the power of the class number is at least $|D|/4$

Let $D < 0$ be an integer with $D \equiv 0$ or $1 \pmod 4$, let $h(D)$ be its Gauss class number and let $p$ be a prime
with $\left(\frac{D}{p}\right) = 1$. Then

$$p^{h(D)} \ge \frac{|D|}{4}.$$

## Proof sketch

The proof works in the group of proper equivalence classes of primitive positive definite binary quadratic forms of discriminant $D$, which has order $h(D)$. Since $\left(\frac{D}{p}\right) = 1$, $p$ does not divide $D$ and there are integers $b$ and $N$ with $b^2 - D = 4p^{h(D)}N$. For $1 \le n \le h(D)$ the form $(p^n, b, Np^{h(D)-n})$ is primitive of discriminant $D$, and its class is the $n$-th power of the class of $(p, b, Np^{h(D)-1})$. By Lagrange's theorem the $h(D)$-th power of every class is the identity, so $(p^{h(D)}, b, N)$ is properly equivalent to the principal form of discriminant $D$. The principal form therefore takes the value $p^{h(D)}$ at the first column $(x, y)$ of a matrix in $\mathrm{SL}_2(\mathbb{Z})$, which gives $4p^{h(D)} = (2x + \varepsilon y)^2 - Dy^2$, where $\varepsilon \in \{0, 1\}$ and $\varepsilon \equiv D \pmod 2$. If $y = 0$, then $x = \pm 1$ and $p^{h(D)} = 1$, which is impossible since $p \ge 2$ and $h(D) \ge 1$; so $y^2 \ge 1$ and $4p^{h(D)} \ge -Dy^2 \ge |D|$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 a) (p. 312), with §§1.1–1.3 (pp. 311–312) for the class group and the forms, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
