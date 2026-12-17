# Coordinate arithmetic from a framed incidence plane

Let $\Pi$ be a two-sorted point–line incidence structure satisfying the assumptions of the [axis bijection](definable-coordinate-axis-bijection.md). Call two lines parallel if they are equal or disjoint. Choose distinct lines $\ell_0,m_0$ meeting at $O$ and a point $Z_0$ on neither line, and let $f$ be the resulting bijection from the points of $\ell_0$ to those of $m_0$. Let $K$ be the set of points on $\ell_0$. Give a point $P$ coordinates $(x,y)\in K^2$ by intersecting the line through $P$ parallel to $m_0$ with $\ell_0$ to obtain $x$, and intersecting the line through $P$ parallel to $\ell_0$ with $m_0$ to obtain $f(y)$. This assignment is a bijection from the points of $\Pi$ to $K^2$: its inverse intersects the parallels to $m_0$ and $\ell_0$ through $x$ and $f(y)$, respectively. Set $0=O$ and let $1$ be the first coordinate of $Z_0$. Then $Z_0$ has coordinates $(1,1)$, and $1\ne 0$ because $Z_0$ is not on $m_0$.

A line is vertical if it is parallel to $m_0$. For a nonvertical line $L$, take the line parallel to $L$ through $O$. Its intersection with the vertical line of first coordinate $1$ has second coordinate $a$, called the slope of $L$. For $a,b\in K$, the unique nonvertical line of slope $a$ through $(0,b)$ is the parallel through $(0,b)$ to the line joining $(0,0)$ and $(1,a)$. For $x\in K$, let $T(a,x,b)$ be the second coordinate of its unique intersection with the vertical line of first coordinate $x$. The coordinate structure $RF^*_{field}(\Pi)$ associated with this frame has domain $K$, constants $0,1$, addition $a+b=T(a,1,b)$, and multiplication $a\cdot x=T(a,x,0)$.

## Depends on

- [A definable bijection between coordinate axes](definable-coordinate-axis-bijection.md)

## Proof depends on

None.

## Sources

- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in Dick de Jongh on Intuitionistic and Provability Logics, Outstanding Contributions to Logic, Springer (2024), pp. 353–377, doi:10.1007/978-3-031-47921-2_12; arXiv:2012.03250v2, Section 4, coordinate and slope definitions following Lemma 1, ternary operation preceding Lemma 4, and arithmetic definitions following Lemma 5, pp. 12–14.
