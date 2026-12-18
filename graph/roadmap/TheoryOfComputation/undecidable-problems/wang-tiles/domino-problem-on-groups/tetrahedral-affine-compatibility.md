# Local affine compatibility for tetrahedral tiles

Let $V$ be $\mathbb R$ or $\mathbb R^2$, let $A,B\subseteq V$ be finite and nonempty, and let $I$ be a finite nonempty set indexing affine maps $f_i:V\to V$. For a vertex color $c$, write $i(c)$ for the first entry of its instruction triple, $v(c)$ for its value, and $p_{<}(c),p_{>}(c)$ for the first and second entries of its carry pair. From the layer-pattern set $D$ before orientation completion, retain exactly the tuples $(c_1,c_a,c_{ab^{-1}},c_b)$ that satisfy

$$
f_{i(c_1)}(v(c_a))+p_{<}(c_1)
=\frac{v(c_1)+v(c_{ab^{-1}})}{2}+p_{>}(c_{ab^{-1}}).
$$

The affine-compatible tileset consists of the retained tuples and their switched orientations.

## Depends on

- [Count, instruction, value, and carry patterns for tetrahedral tiles](tetrahedral-tile-layer-patterns.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Section 4.3, p. 16, the displayed affine constraint preceding the proof of Theorem 4.8.
