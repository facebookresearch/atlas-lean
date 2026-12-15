# One-loop eigenvalues and critical exponents at the Wilson–Fisher fixed point

At the Wilson–Fisher fixed point of the one-loop flow, the thermal eigenvalue is $y_t = 2 - \frac{N+2}{N+8}\epsilon + O(\epsilon^2)$ and the quartic eigenvalue is $y_u = -\epsilon + O(\epsilon^2)$, giving $\nu = \frac{1}{2} + \frac{N+2}{4(N+8)}\epsilon + O(\epsilon^2)$ and $\gamma = 1 + \frac{N+2}{2(N+8)}\epsilon + O(\epsilon^2)$.

Let $N \ge 1$, $\epsilon = 4 - d > 0$ small, and let $(r^*, u^*)$ be the [Wilson–Fisher fixed point](wilson-fisher-fixed-point-of-the-one-loop-flow.md) of the [one-loop momentum-shell flow](one-loop-momentum-shell-flow-of-o-n-phi4.md) of the $O(N)$ $\phi^4$ couplings $(r, u)$.

1. (Eigenvalues.) The Jacobian matrix of the flow at $(r^*, u^*)$ has the entry $-\epsilon + O(\epsilon^2)$ on the diagonal in the $u$ direction, the entry $2 - \frac{N+2}{N+8}\epsilon + O(\epsilon^2)$ on the diagonal in the $r$ direction, and the entry $O(\epsilon^2)$ in the $r$ column of the $u$ row. Its eigenvalues are

    $$
    y_t = 2 - \frac{N + 2}{N + 8}\, \epsilon + O(\epsilon^2) > 0,
    \qquad
    y_u = -\epsilon + O(\epsilon^2) < 0.
    $$

    The thermal direction is relevant and the quartic direction is irrelevant, so in the one-loop flow the fixed point has codimension one: it is stable along the irrelevant direction, which is tangent to its critical surface, and unstable along the thermal direction.

2. (Exponents.) With $\nu = 1/y_t$, as for a [linearized renormalization-group map](linearized-rg-and-scaling-dimensions.md), and $\gamma = (2 y_h - d)/y_t$, where $y_h = 1 + \frac{d}{2} + O(\epsilon^2)$ is the eigenvalue of a uniform magnetic field coupled to $\phi$,

    $$
    \nu = \frac{1}{2} + \frac{N + 2}{4(N + 8)}\, \epsilon + O(\epsilon^2),
    \qquad
    \gamma = 1 + \frac{N + 2}{2(N + 8)}\, \epsilon + O(\epsilon^2).
    $$

    To this order $\gamma = 2\nu$.

## Remarks

The source's claims beyond the statement above. Kardar (Lecture 11, p. 67): “These eigenvalues characterize the universality classes of rotational symmetry breaking in d < 4.” Tong (§3.5.1, p. 92), for $N = 1$: “To compute the other critical exponents, we need to evaluate the anomalous dimension η. As we mentioned briefly above, this is related to the diagram […] and turns out to be η = ϵ²/6, which is higher order in the expansion.”

## Depends on

- [Wilson–Fisher fixed point of the one-loop flow](wilson-fisher-fixed-point-of-the-one-loop-flow.md): the fixed point $(r^*, u^*)$.
- [One-loop momentum-shell flow of the $O(N)$ $\phi^4$ couplings](one-loop-momentum-shell-flow-of-o-n-phi4.md): the flow whose linearization is taken.
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): eigenvalues as scaling exponents, relevant and irrelevant directions.

## Proof depends on

- [Wilson–Fisher fixed point of the one-loop flow](wilson-fisher-fixed-point-of-the-one-loop-flow.md): the values of $r^*$ and $u^*$ to first order in $\epsilon$ in the partial derivatives; the eigenvalues of a matrix whose off-diagonal product is $O(\epsilon^2)$ are its diagonal entries up to $O(\epsilon^2)$.

## Sources

- M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare 8.334, Spring 2014, [Lecture 11](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec11/), §IV.G, eqs. (IV.56)–(IV.60) (linearization, eigenvalues and $\nu$) and eqs. (IV.62) and (IV.64) ($y_h$ and $\gamma$).
- D. Tong, [*Statistical Field Theory*](https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf), University of Cambridge lecture notes, Michaelmas Term 2017, §3.5.1, pp. 90–92 ($N = 1$), and §4.2.2, pp. 110–111 (the $O(N)$ model, eq. (4.7) and $\gamma$).
