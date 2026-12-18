# Changing the orientation negates the angle

Let $o$ be an orientation of a two-dimensional real inner product space $V$, and let $-o$ be the opposite orientation. For $u,v\in V$, write $\theta_o(u,v)$ for the angle from $u$ to $v$ modulo $2\pi$ in orientation $o$, taken as zero if either vector vanishes. Then

$$
\theta_{-o}(u,v)=-\theta_o(u,v).
$$

Source: Mathlib, [`Orientation.oangle_neg_orientation_eq_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Basic.lean#L595 "Orientation.oangle_neg_orientation_eq_neg").
