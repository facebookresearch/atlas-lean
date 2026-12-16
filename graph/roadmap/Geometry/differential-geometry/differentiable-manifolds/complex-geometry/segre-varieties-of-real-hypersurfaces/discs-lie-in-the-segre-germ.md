# Local containment of a parametrized analytic disc in a Segre variety

Let $M\subseteq\mathbb C^n$ be a real-analytic hypersurface, let $\phi:\mathbb D\to\mathbb C^n$ be a nonconstant holomorphic map with $\phi(\mathbb D)\subseteq M$, and fix $t_0\in\mathbb D$ with $\phi(t_0)=p$. For every admissible pair defining a Segre representative $\Sigma_p(U,r)$ there is a neighborhood $B$ of $t_0$ in $\mathbb D$ such that $\phi(B)\subseteq\Sigma_p(U,r)$. This is containment for the parametrized germ at each chosen preimage of $p$.

## Depends on

- [Segre variety from a local complexified defining function](segre-representative.md)
- [Open unit disc](../../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The Segre germ at a point of the hypersurface is intrinsic](intrinsic-segre-germ.md): one may work in a sufficiently small representative of the germ.
- [Uniqueness on the conjugate diagonal](conjugate-diagonal-uniqueness.md): the holomorphic function of two independent parameters vanishes on the conjugate diagonal, so it vanishes identically on a sufficiently small product disc.
- [Holomorphic complexification of a real-analytic function of complex coordinates](complexification-near-the-conjugate-diagonal.md): after centering the parameter at zero, the independent-parameter function is $R(\phi(\xi),\overline{\phi(\bar\eta)})$. Its restriction to $\eta=\bar\xi$ vanishes; setting $\eta=0$ after applying uniqueness gives $R(\phi(\xi),\bar p)=0$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.8, Proposition 6.8.4 and proof, p. 200; §1.4, Definition 1.4.5, p. 34.
