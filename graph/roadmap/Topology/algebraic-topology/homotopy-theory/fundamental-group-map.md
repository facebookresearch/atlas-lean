# Homomorphism of fundamental groups induced by a map

Let $X$ and $Y$ be topological spaces, let $f\colon X \to Y$ be a continuous map and let $x \in X$. The *induced homomorphism* $f_*\colon \pi_1(X, x) \to \pi_1(Y, f(x))$ of [fundamental groups](fundamental-group.md) sends the class of a loop $\gamma$ at $x$ to the class of the loop $f \circ \gamma$ at $f(x)$. It is a group homomorphism: it preserves products and the identity element.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`FundamentalGroup.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean#L79 "FundamentalGroup.map"), in `Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=43), the author's online edition, §1.1, p. 34 (induced homomorphisms).
