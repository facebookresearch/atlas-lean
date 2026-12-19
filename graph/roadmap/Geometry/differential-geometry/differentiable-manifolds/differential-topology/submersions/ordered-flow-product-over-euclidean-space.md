# An ordered flow product over Euclidean space

Manifolds are finite-dimensional, Hausdorff, second-countable, smooth and real, without boundary. Let $p:E\to\mathbb R^n$ be a smooth proper submersion. Proper means that inverse images of compact sets are compact. Write $F_b=p^{-1}(\{b\})$ with its regular-fibre smooth structure. There are complete lifts of the coordinate fields with flows $\Phi^1,\ldots,\Phi^n$ for which

$$
\begin{aligned}
\Psi:\mathbb R^n\times F_0&\longrightarrow E,\\
(t,x)&\longmapsto (\Phi^1_{t_1}\circ\cdots\circ\Phi^n_{t_n})(x)
\end{aligned}
$$

is a diffeomorphism with $p(\Psi(t,x))=t$. For $z\in E$ put $t=p(z)$. Its inverse sends $z$ to

$$
\bigl(t,(\Phi^n_{-t_n}\circ\cdots\circ\Phi^1_{-t_1})(z)\bigr).
$$

## Depends on

- [Manifolds of class $C^r$](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Hausdorff spaces](../../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Second countability](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Submersions](submersion/submersion.md)
- [Compact subsets](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Transverse inverse images, in particular regular fibres](../regular-level-sets/transverse-inverse-images.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Diffeomorphisms](../../diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Complete lifts of coordinate fields](complete-lifts-of-coordinate-fields.md)

## Proof depends on

- [Smoothness of the maximal flow](smooth-dependence-of-the-maximal-flow.md)
- [Inverting a flow by negative time](../../integral-curves/integral-curves-of-vector-fields/left-inv-on-maximal-mflow.md)
- [The time-zero map](../../integral-curves/integral-curves-of-vector-fields/maximal-mflow-zero.md)

## Sources

- Bjørn Ian Dundas, [*Differential Topology*](https://margalit.droppages.net/classes/math6452Fall2019/Dundas.pdf#page=166), 10 January 2013, §9.5, Lemma 9.5.8, pp. 166–168, especially the forward and inverse maps on p. 168 with centre zero; Theorem 5.4.3, p. 81, for the fibre.
