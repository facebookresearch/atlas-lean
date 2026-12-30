# Total successors with commuting squares give a map from the quadrant grid

Let $\mathcal I$ be an interpretation with role names $x,y$, and let $d_0\in\Delta^{\mathcal I}$. An $x$-successor of an element $e$ is an element $d$ with $(e,d)\in x^{\mathcal I}$, and likewise for $y$; call an element *forward reachable* if a finite path from $d_0$ leads to it, each step going from an element to an $x$-successor or a $y$-successor of it. Suppose that

- every forward reachable element has an $x$-successor and a $y$-successor, and
- for every forward reachable element $e$ and all $e_1,e_2,d,d'\in\Delta^{\mathcal I}$ with $(e,e_1)\in y^{\mathcal I}$, $(e_1,d)\in x^{\mathcal I}$, $(e,e_2)\in x^{\mathcal I}$ and $(e_2,d')\in y^{\mathcal I}$, we have $d=d'$.

Then there is a map $\pi:\mathbb N\times\mathbb N\to\Delta^{\mathcal I}$ with $\pi(0,0)=d_0$ such that, for all $i,j\in\mathbb N$,

$$
(\pi(i,j),\pi(i+1,j))\in x^{\mathcal I},\qquad (\pi(i,j),\pi(i,j+1))\in y^{\mathcal I}.
$$

## Depends on

- [Interpretation](../../../alc-description-logic/interpretation.md)

## Proof depends on

None.

## Proof sketch

Define $\pi(i,j)$ by induction on $i+j$. Along the axes, $\pi(0,j+1)$ is a $y$-successor of $\pi(0,j)$ and $\pi(i+1,0)$ an $x$-successor of $\pi(i,0)$. For $i,j>0$, let $\pi(i,j)$ be an $x$-successor of $\pi(i-1,j)$. It is also a $y$-successor of $\pi(i,j-1)$: the points $\pi(i-1,j)$ and $\pi(i,j-1)$ are a $y$-successor and an $x$-successor of $\pi(i-1,j-1)$, so by the second hypothesis every $y$-successor of $\pi(i,j-1)$ equals $\pi(i,j)$, and one exists by the first.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, proof of Lemma 27, the inductive definition of the map $\pi$, pp. 751–752.
