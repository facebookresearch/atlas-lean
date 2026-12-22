# Every positive definite binary quadratic form is properly equivalent to a reduced form

Let $F = a x^2 + b x y + c y^2$ be an integral binary quadratic form with $a > 0$ and negative
discriminant $b^2 - 4ac$. Then $F$ is properly equivalent (`BinaryQuadraticForm.ProperlyEquivalent`:
$G(x, y) = F(px + qy, rx + sy)$ for some
$\begin{pmatrix} p & q \\ r & s \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$) to a Gauss-reduced
form $G = A x^2 + B x y + C y^2$ (`BinaryQuadraticForm.IsGaussReduced`): $A > 0$,
$B^2 - 4AC < 0$, $|B| \le A \le C$, and $B \ge 0$ whenever $|B| = A$ or $A = C$.

## Sources

- Leonard Eugene Dickson, *Introduction to the Theory of Numbers*, University of Chicago Press, 1929, Chapter V, §40, Theorem 51, p. 68: "Every real, positive form $q$ is equivalent to a reduced form." This is its case of integral forms. There, a form is positive when its discriminant is negative and $a > 0$ (p. 67), equivalence is by integral transformations of determinant $1$ (§39, pp. 65–66), and a positive form is reduced when $-a < b \le a$, $c \ge a$, with $b \ge 0$ if $c = a$ (his (18), p. 68); so the reduced positive forms are exactly the Gauss-reduced forms.
