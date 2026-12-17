# Envelopes of moving tangent planes

Prescribe a plane along a curve rather than guessing a surface first. A plane that turns selects a line of contact: displacements along that line are perpendicular both to its normal and to the change of that normal. Short segments in these directions can fit together to make a sheet.

## Expansion

- For a smooth unit vector $n(t)$ in $\mathbb R^3$ with $n'(t)\ne0$, show that $E(t)\cap E(t+h)$ is a line for all sufficiently small nonzero $h$ and converges to $L(t)$ as $h\to0$, where convergence means convergence of the orthogonal projections onto the lines. Identify $n(t)\times n'(t)$ as a spanning vector for $L(t)$.
- Let $I$ be a nonempty bounded open interval, and let $J$ be an open interval containing $\overline{I}$. Suppose $c,n:J\to\mathbb R^3$ are smooth, $c$ is injective on $\overline{I}$, and $\|n(t)\|=1$, $n'(t)\ne0$, $c'(t)\cdot n(t)=0$, and $c'(t)\cdot n'(t)\ne0$ for every $t\in J$. For a smooth unit direction $d$ of $L$ on $J$, the splitting $E(t)=L(t)\oplus\mathbb R c'(t)$ gives independence of $c'(t)$ and $d(t)$ along the central arc, including its endpoints. Show that a single $\epsilon>0$ makes $F(t,r)=c(t)+rd(t)$ a smooth embedding of $I\times(-\epsilon,\epsilon)$, that is, an injective immersion and a homeomorphism onto its image.
- Show that $d'(t)\cdot n(t)=-d(t)\cdot n'(t)=0$. Deduce that both velocities of $F$ lie in $E(t)$ and that the affine tangent plane is $c(t)+E(t)$ at every point of the short segment with parameter $t$. Show that the Gauss map, the smooth unit normal field given by $N(F(t,r))=n(t)$, has differential zero in the ruling direction. Deduce that the strip with its induced metric is locally isometric to open subsets of the Euclidean plane, without requiring a globally injective planar development.
- When $c$ is an embedded arc on a smooth surface and $n$ is its smooth unit normal along the arc, retain the same interval and transversality hypotheses. Show that the envelope and the original surface share the point $c(t)$ and its affine tangent plane at every $t\in I$, and that they need not coincide away from the arc.

## Depends on


- [Straight segments and a test for flatness](ruled-patches.md)
- [The common orthogonal subspace of a moving plane](moving-plane-common-orthogonal.md)

## Proof depends on


- [The local inverse theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [A transverse velocity completes the moving plane](transverse-velocity-spans-plane.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=212), 12 January 2011, §4.5, Exercise 4.63, (4.50)–(4.52), and Remark 4.64, pp. 204–205, specialised to surfaces. The local metric conclusion uses Theorem 4.57(i), p. 203; it does not require a globally injective planar development.
