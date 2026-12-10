# The exponential on its time-one domain

Let $p$ be a point of a Riemannian manifold $(M,g)$ with its Levi–Civita connection. Write $\gamma_v:J_v\to M$ for the maximal geodesic with $\gamma_v(0)=p$ and $\dot\gamma_v(0)=v\in T_pM$. Its time-one endpoint defines the exponential map

$$E_p:D_p\longrightarrow M,\qquad D_p=\{v:1\in J_v\},\qquad E_p(v)=\gamma_v(1).$$

The domain $D_p$ is an open subset of $T_pM$, star-shaped about zero: if $v\in D_p$, then $tv\in D_p$ for $0\le t\le1$. Whenever $tv\in D_p$, one has $E_p(tv)=\gamma_v(t)$, so $t\mapsto E_p(tv)$ is the geodesic $\gamma_v$. For a submanifold $M\subset\mathbb R^n$ with the induced metric, $E_p$ is smooth, and $J_v=\{t\in\mathbb R:tv\in D_p\}$ for every $v\in D_p$.

## Expansion

Derived here, not stated by the cited sources: on a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary, $E_p$ is smooth and $E_p(0)=p$, and for **every** $v\in T_pM$ and $s\in\mathbb R$ one has $sv\in D_p$ if and only if $s\in J_v$; in that case $E_p(sv)=\gamma_v(s)$. No value outside $D_p$ is specified. The rescaling argument in Robbin and Salamon's proof of their Lemma 2.36 does not use the hypothesis $v\in D_p$.

To prove these statements: the constant curve at $p$ is the geodesic with initial velocity zero, on all of $\mathbb R$. For $s\ne0$, changing the clock of $\gamma_v$ by $t\mapsto st$ multiplies velocity by $s$ and covariant acceleration by $s^2$. The reparametrised curve therefore solves the initial-value problem for $sv$ on $\{t:st\in J_v\}$. Maximality gives inclusion in $J_{sv}$ and agreement there on the smaller domain. Applying the same argument with $1/s$ to the second geodesic gives the reverse inclusion. Evaluation at $t=1$ proves both claims about $sv$; the constant curve handles $s=0$. The segment from zero to $v\in D_p$ stays in $D_p$ because $J_v$ is an interval containing zero and one. Openness has a different reason: $v\mapsto (1,(p,v))$ pulls the open flow domain back to $D_p$. Composing this map with the smooth evolution there and projecting to $M$ proves smoothness.

For example, in the flat open interval $(-1,2)$ the shot from zero is $t\mapsto tv$ as long as $-1<tv<2$. Its time-one domain is $(-1,2)$, not even symmetric about zero.

## Depends on

- [Maximal geodesics and smooth dependence on initial data](../../geodesic-flow/maximal-geodesic-from-initial-data.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Definitions 16.5 and 16.6 and the rescaling identity $\exp_p(tv)=\gamma_{tv}(1)=\gamma_v(t)$ for $tv\in D(p)$ that follows Definition 16.6 (pp. 445–447).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), author manuscript of 12 January 2011 (archived copy of the second author's former ETH page), §2.4.3, equation (2.41), Lemma 2.36 and Corollary 2.37, printed pp. 105–106 (PDF pp. 113–114), for submanifolds of $\mathbb R^n$ with the induced metric.
