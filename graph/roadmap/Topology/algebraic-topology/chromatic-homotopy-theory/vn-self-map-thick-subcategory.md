# Finite spectra admitting a periodic self-map form a thick subcategory

Fix a prime $p$ and an integer $n\ge 1$. Let $\mathcal T_n$ be the full subcategory of finite $p$-local spectra whose objects have type at least $n$ and admit a $v_n$ self-map $\Sigma^dX\to X$ for some $d>0$. Then $\mathcal T_n$ is thick in the category of finite $p$-local spectra: it contains zero and is closed under suspension, desuspension, cofibers of maps between its objects, and retracts.

## Depends on

- [Chromatic type](chromatic-type.md)
- [Periodic self-map at a chromatic height](vn-self-map.md)

## Proof depends on

- [Normalizing a periodic self-map](vn-self-map-normalization.md)
- [Periodic self-maps are natural after iteration](vn-self-maps-asymptotic-naturality.md)

## Proof

Zero and the two suspension operations preserve the defining conditions. For a map $h\colon X\to Y$ in $\mathcal T_n$, choose self-maps $f$ and $g$ on $X$ and $Y$. After iteration they have a common positive degree $d$ and commute with $h$ up to homotopy. A further common power, with $d$ updated to its suspension degree, makes both act by zero on $K(m)$-homology for all $m\ne n$. A choice of homotopy of the square induces a self-map $u\colon\Sigma^dC\to C$ on its cofiber $C=\operatorname{cofib}(h)$.

The long exact sequence shows that $C$ has type at least $n$ and that $u$ induces an isomorphism on $K(n)_*C$. For $m\ne n$, the image of the degree-$d$ map induced by $u$ on $K(m)_*C$ lies in the image of $K(m)_*Y\to K(m)_*C$, since the action on $K(m)_*X$ is zero. It also kills that image, since the action on $K(m)_*Y$ is zero. Thus $u^2$ acts by zero on $K(m)_*C$.

Finally, let $X$ be a retract of $W\in\mathcal T_n$, with inclusion $i\colon X\to W$ and retraction $q\colon W\to X$. Its type is at least $n$ because its homology is a direct summand of the homology of $W$. Normalize a self-map $F\colon\Sigma^dW\to W$ of positive degree, denoting the resulting map and degree again by $F$ and $d$. The composite $q\circ F\circ\Sigma^d i$ acts by the same invertible scalar on $K(n)_*X$ and by zero on every $K(m)_*X$ with $m\ne n$. This gives the required map on the retract.

## Sources

- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27 (2010), Proposition 11, p. 3, with normalization as in Lemma 6, p. 2.
