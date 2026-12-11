# When the band lookup inverts displaced volume

Which waterline gives a target volume? For a hull with constant positive cross-sectional area within each horizontal band, the table lookup finds exactly the solutions of the slicing equation. No floating-equilibrium premise is needed.

Fix any valid rational band table with heights $h_i$, areas $a_i$, and lookup $D$. Interpret its rational data as real numbers when computing geometry. In the specified orientation the enclosed hull has horizontal area $A(z)=a_i$ for $h_i\le z<h_{i+1}$, and set $A(h_n)=a_{n-1}$. Let $V(t)$ be the integral of $A$ from 0 to $t$, with domain $0\le t\le h_n$. For **every rational** target $q$, the set of all **real** draft solutions obeys

$$
\{t\in[0,h_n]:V(t)=q\}=
\begin{cases}
\{d\}, & \text{if the lookup returns a height }d,\\
\varnothing, & \text{if the lookup returns no answer.}
\end{cases}
$$

Here $d$ in the singleton is the returned rational viewed as a real. Agreement is with the geometric integral, not just with a second evaluation of the lookup itself.

## Why it works

For $h_i\le t\le h_{i+1}$, split the integral at the preceding band boundaries. Each full band contributes $a_j(h_{j+1}-h_j)$ and the last contributes $a_i(t-h_i)$. Thus $V(t)=C_i+a_i(t-h_i)$ on that closed interval, including its endpoints; a single boundary slice contributes no volume. These formulas agree at the knots: a boundary plane has zero thickness. More explicitly, changing the bounded area value at one endpoint changes a tagged Riemann sum by at most twice the mesh times the magnitude of that change; the bound tends to zero. The formulas on the bands have positive slopes. Consequently $V$ increases strictly from $0$ to $C_n$. At the stopping index $C_i\le q\le C_{i+1}$, so $0\le(q-C_i)/a_i\le h_{i+1}-h_i$. The returned $d$ lies in that closed band; substituting it in the affine expression gives $V(d)=q$. Strict increase excludes a second real solution; volumes outside the range have none.

## Limits of the inverse

In the two-band example, a draft of 4 cm gives $400\times2+800\times2=2400$ cm³. A single nominal area of 800 cm² would instead predict 3 cm for that volume. If zero-area bands were allowed, a whole interval could have one volume and uniqueness would fail. If areas are only measurements at selected heights, the table is a model, not an exact inverse for the intervening hull geometry. This result does not decide whether a vessel at the computed waterline is in force or torque balance.

## Depends on

- [Displaced volume as a function of draft](displacement-volume-curve.md)
- [Draft lookup in a table of horizontal bands](band-table-draft-lookup.md)

## Proof depends on

- [Displaced volume as a function of draft](displacement-volume-curve.md)
- [Draft lookup in a table of horizontal bands](band-table-draft-lookup.md)

## Sources

- G. Strang and E. Herman, *Calculus Volume 2*, [§2.2, “Determining Volumes by Slicing,” volume as the integral of cross-sectional area](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing), and *Calculus Volume 1*, [§5.2, definition of the definite integral by Riemann sums and Eq. (5.14), splitting a definite integral](https://openstax.org/books/calculus-volume-1/pages/5-2-the-definite-integral). Applying those formulas to constant-area bands yields the expression on each segment.
- T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, [§5.2, Eq. (5.2.1), the line segment between consecutive tabulated points](https://fncbook.com/pwlin/). Positive band areas make its coordinate swap single-valued here.
