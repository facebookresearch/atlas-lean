# Laplace transform of the unit-shifted cubic term

**Lemma (Lebl, §6.4.4, Example 6.4.3, p. 318).** For $x\ge 0$, write $(x-1)_+=\max\{x-1,0\}$. In the one-sided Laplace transform convention $\mathcal L f(s)=\int_0^\infty e^{-sx}f(x)\,dx$, for real $s>0$ one has

$$\mathcal L\left\{-\frac{(x-1)_+^3}{6}\right\}(s)=-\frac{e^{-s}}{s^4}.$$

In Example 6.4.3, the second shifting property (6.1) inverts the right-hand side as $-(x-1)^3u(x-1)/6$, where $u$ is the unit step, zero at negative arguments and one at positive arguments. The value assigned to $u(0)$ does not affect the cubic term, since the cubic factor vanishes at $x=1$.

## Related topics

- [Laplace transform of a derivative](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md): the derivative identity supplies initial-data terms, whereas the shift inverts the load term.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12, §6.4.4, Example 6.4.3, p. 318, the inversion of $-e^{-s}/s^4$ by the second shifting property (6.1).
