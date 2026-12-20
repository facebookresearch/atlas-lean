# Continuous radial limits generate chordal Loewner hulls

Let $W:[0,\infty)\to\mathbb R$ be any continuous function. Write $\mathbb H$ for the open upper half-plane. For $t\ge 0$, let $g_t:H_t\to\mathbb H$ be the chordal Loewner map solving $\partial_t g_t(z)=2/(g_t(z)-W(t))$ with $g_0(z)=z$, where $H_t$ consists of the points in $\mathbb H$ whose solutions survive through $t$. Set $f_t=g_t^{-1}$.

Assume that for every $t\ge 0$ the finite limit $\beta(t)=\lim_{y\downarrow 0} f_t(W(t)+iy)$ exists and that $\beta:[0,\infty)\to\overline{\mathbb H}$ is continuous. Then for every $t\ge 0$, $H_t$ is the unbounded connected component of $\mathbb H\setminus\beta([0,t])$, and $f_t$ extends continuously to $\overline{\mathbb H}$. In particular, the unrestricted limit of $f_t(w)$ as $w\to W(t)$ within $\mathbb H$ is $\beta(t)$. At $t=0$ this gives $\beta(0)=W(0)$; no normalization of $W(0)$ is required.

## Depends on

- [Local existence and uniqueness for the chordal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/loewner-local-exists-unique.md)

## Proof depends on

- Loewner continuation up to the driver singularity and the first-contact argument for the growing hull (Rohde–Schramm, §4, equation (4.1)).
- The conformal boundary facts used in §4: an access arc has a definite boundary image in the half-plane, two distinct finite limits cannot occur along arcs ending at the same point of the half-plane boundary, and the inverse uniformizing map extends continuously for a locally connected boundary.

## Proof outline

For each $t$, let $S(t)$ be the set of cluster values of $f_t$ over $W(t)$ as approached from $\mathbb H$. For a cluster value at time $t$, consider disks of shrinking radius about that value and the first contact of the growing hull with each disk. An access segment from the surviving domain identifies the first-contact point with the vertical tip at the contact time: its forward-map boundary value must be the driver, since otherwise contact with the hull would have occurred earlier. Continuity of $\beta$ and compactness of $[0,t]$ give $S(t)\subseteq\beta([0,t])$.

The same first-contact argument shows that the part of $\partial H_t$ in $\mathbb H$ is contained in the union of $S(s)$ for $0\le s\le t$. Conversely, $H_t$ is disjoint from that union by nesting of the surviving domains, and each $\beta(s)$ belongs to $S(s)$. It follows that $H_t$ is the unbounded component left by the path. The boundary of this component is locally connected in the Riemann sphere, so the continuous boundary-extension theorem applies to $f_t$.

## Sources

- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924, [published text](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p07.pdf), §4, Theorem 4.1 and its proof, including equation (4.1) (pp. 898–899).
