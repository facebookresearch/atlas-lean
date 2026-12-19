# Shifting a sequence preserves its limit inferior

Let $\alpha$ be a conditionally complete lattice, let $f : \mathbb{N} \to \alpha$ be a sequence, and let $k \in \mathbb{N}$. For any sequence $g : \mathbb{N} \to \alpha$, define its limit inferior along $\mathbb{N}$ as the lattice's chosen supremum of the set of eventual lower bounds $\{a \in \alpha \mid \exists N \in \mathbb{N},\, \forall n \ge N,\, a \le g(n)\}$, applying that same chosen supremum operation even when this set is empty or unbounded above. Then shifting the index by $k$ leaves the limit inferior unchanged:

$$\liminf_{i \to \infty} f(i + k) = \liminf_{i \to \infty} f(i).$$
