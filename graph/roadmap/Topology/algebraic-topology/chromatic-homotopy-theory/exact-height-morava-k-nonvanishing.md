# A nonzero ring spectrum of exact height has nonzero Morava K-homology at that height

Fix a prime $p$ and an integer $h>0$. Let $A$ be a nonzero $p$-local complex-oriented ring spectrum. Suppose its associated formal group has exact height $h$: in $p$-typical coordinates the coefficients $p,v_1,\ldots,v_{h-1}$ vanish and $v_h$ is a unit in the graded coefficient ring. Then $A\wedge K(h)\not\simeq 0$, where $K(h)$ is Morava $K$-theory at $p$.

## Proof sketch

The argument below adapts the flat-pullback proof of Lurie's Proposition 10. Lurie's proof uses the Lubin–Tate chart associated to Morava $E$-theory, $\operatorname{Spec}W(k)[[u_1,\ldots,u_{h-1}]]$, where $k$ is the residue field, $W(k)$ denotes its Witt vectors, and the $u_i$ are deformation parameters. The proof below uses the $p$-local Johnson–Wilson chart instead. Write $E(j)$ for Johnson–Wilson theory, with $E(0)=H\mathbb Q$, and write $\mathcal M^{\le j}$ for the open substack of $p$-local formal groups of height at most $j$.

For $j>0$, the chart $\operatorname{Spec}E(j)_*\to\mathcal M^{\le j}$ uses the coefficient ring $E(j)_*=\mathbb Z_{(p)}[v_1,\ldots,v_{j-1},v_j^{\pm1}]$. Landweber's criterion gives flatness: multiplication by $p$ is injective, and multiplication by $v_i$ is injective modulo $p$ and the earlier $v$-generators for $1\le i\le j$; after quotienting by the unit $v_j$ there is nothing left to test. The chart meets every geometric point up to isomorphism. At height $0$, work over an algebraically closed field of characteristic zero and set $v_j=1$. At height $0<r\le j$, work over an algebraically closed field of characteristic $p$, set the $v_i$ below $r$ to zero, and set $v_r=v_j=1$ (a single assignment when $r=j$); the other positive-height generators can be set to zero. This realizes height $r$, and one-dimensional formal groups over an algebraically closed field are classified up to isomorphism by height. The chart is therefore faithfully flat over $\mathcal M^{\le j}$. For $j=0$ the chart is $\operatorname{Spec}\mathbb Q$, flat and surjective on the height-zero locus.

Let $\mathcal F_A$ be the quasi-coherent sheaf represented on the complex bordism chart by $MU_{(p)*}A=\pi_*(MU_{(p)}\wedge A)$. Its flat pullback to the Johnson–Wilson chart is represented by $E(j)_*A$, by the Landweber exact functor theorem. The two orientations on $MU_{(p)}\wedge A$ differ by a coordinate change, so, in $p$-typical coordinates on the bordism chart, the lower coefficients act by zero on $MU_{(p)*}A$ and $v_h$ acts invertibly. It follows that $\mathcal F_A$ restricts to zero on $\mathcal M^{\le h-1}$. Moreover, if it restricts to zero on $\mathcal M^{\le h}$, then $MU_{(p)*}A=0$: on the locus where $p,v_1,\ldots,v_{h-1}$ vanish, restricting to height at most $h$ amounts to inverting $v_h$, which already acts invertibly on this module.

Pullback to the height-at-most-$h-1$ chart now gives $E(h-1)\wedge A\simeq 0$. If also $K(h)\wedge A\simeq 0$, the Johnson–Wilson Bousfield-class formula implies $E(h)\wedge A\simeq 0$, since the acyclicity test for $E(h)$ combines those for $E(h-1)$ and $K(h)$. Faithfully flat descent then gives $\mathcal F_A|_{\mathcal M^{\le h}}=0$, hence $MU_{(p)}\wedge A\simeq 0$. But $A$ is a retract of $MU_{(p)}\wedge A$: the section uses the unit of $MU_{(p)}$, and the retraction uses the orientation followed by multiplication on $A$. This contradicts $A\not\simeq 0$.

## Depends on

- [Morava K-theory](morava-k-theory.md)
- [Height of a formal group law](../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)

## Proof depends on

- [Brown–Peterson cooperations](../complex-oriented-cohomology/bp-cooperations.md), for the coordinate-change description of the formal-group sheaf.
- [Height strata in p-typical coordinates](height-strata.md)
- [Johnson–Wilson theory](johnson-wilson-theory.md)
- [Bousfield class of Johnson–Wilson theory](johnson-wilson-bousfield-class.md)
- Landweber's exact functor theorem, classification of one-dimensional formal groups over algebraically closed fields by height, and faithfully flat descent for modules.

## Sources

- Jacob Lurie, [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Math 252x Lecture 24 (2010), Proposition 10 and its proof, p. 2, for the exact-height statement and the flat-pullback argument using the Lubin–Tate chart. Proposition 12, p. 3, uses the lecture's notation for Morava $E$-theory, not the Johnson–Wilson theory used in the adaptation above.
