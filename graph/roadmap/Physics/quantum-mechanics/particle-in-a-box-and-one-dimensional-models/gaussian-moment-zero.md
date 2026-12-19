# Gaussian integral over the real line

Let $b > 0$ be a real number. Then
$\int_{-\infty}^{\infty} e^{-b x^2}\,dx = \sqrt{\pi / b}$.

Under Lean's conventions for non-integrable functions and the square-root convention
$\sqrt{y} = 0$ for $y \le 0$, the credited Mathlib declaration also holds for $b \le 0$ with
both sides equal to $0$.
