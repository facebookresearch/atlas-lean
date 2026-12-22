# Charted space with transition maps in a groupoid

Let $H$ and $M$ be topological spaces, with $M$ a charted space modelled on $H$, and let $G$ be a structure groupoid on $H$. The charted space $M$ has groupoid $G$ when, for all charts $e$ and $e'$ in the atlas of $M$, the transition map $e'\circ e^{-1}$ belongs to $G$. Here $e'\circ e^{-1}$ is the open partial homeomorphism of $H$ with domain $\{y\in\operatorname{target}(e):e^{-1}(y)\in\operatorname{source}(e')\}$.

## Sources

- Mathlib, [`HasGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/HasGroupoid.lean#L34 "HasGroupoid").
