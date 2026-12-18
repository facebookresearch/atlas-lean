# Signed Gaussian curvature density in graph coordinates

Let $f$ be a smooth real-valued function on a nonempty open set $U\subset\mathbb R^2$, and parametrize its graph by $X(x,y)=(x,y,f(x,y))$. Write $w=\sqrt{1+\lVert\nabla f\rVert^2}$, with the Euclidean gradient and norm. Use the upward unit normal $N=(-\nabla f,1)/w$. Let $K$ be the determinant of the shape operator $v\mapsto-dN(v)$ on the tangent plane, equivalently the determinant of the second fundamental form relative to the induced metric on the level surface $z-f(x,y)=0$. In graph coordinates the positive surface area element $dA$ is $w\,dx\,dy$. The signed curvature density pulls back as

$$
X^*(K\,dA)=\frac{\det(D^2 f)}{w^3}\,dx\,dy,
$$

where $D^2 f$ is the Hessian in the two plane coordinates and $dx\,dy$ is positive planar area.

## Depends on

- [Second fundamental form of a level set](../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Unsigned area on one patch and across charts](../../smooth-embedded-surface-patches/unsigned-area.md)

## Proof depends on

None.

## Sources

- K. Deckelnick, H.-Ch. Grunau and M. Röger, *Minimising a relaxed Willmore functional for graphs*, Interfaces and Free Boundaries 19 (2017), doi:10.4171/IFB/378; arXiv:1503.01275v1, §2.1, equations (9)–(10), pp. 5–6.
