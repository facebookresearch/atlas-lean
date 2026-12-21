# Smooth manifolds and the order of differentiability

Let $M$ be a topological space with an atlas of charts to a topological space $H$. Each chart is a homeomorphism between open subsets of $M$ and $H$, and each point of $M$ has a chosen chart in the atlas whose domain contains it. Fix a model with corners $I:H\to E$, where $E$ is a normed vector space over a nontrivially normed field $k$.

A **smooth manifold** with this model has smooth coordinate changes. More generally, to say that $M$ is a **manifold of class $C^n$** is to impose the following condition on every pair of atlas charts $e:U\to H$ and $f:V\to H$. Put $W=U\cap V$. In the model vector space, the transition from $e$ to $f$ is the map

$$
I(e(p))\longmapsto I(f(p)),\qquad p\in W.
$$

This map must be $C^n$ over $k$ on $I(e(W))$, and its inverse must be $C^n$ over $k$ on $I(f(W))$. Regularity is tested **within** these sets, not on the whole of $E$.

Here $n=0$ means continuity, positive integer $n$ means $n$ continuous orders of differentiation, $n=\infty$ gives the smooth case, and $n=\omega$ means analytic. Neither Hausdorffness nor second countability of $M$, nor finite dimension of $E$, is assumed.

Source: Mathlib, [`IsManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L777 "IsManifold").
