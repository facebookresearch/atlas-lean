# The top-extender coding predicate

Let $\alpha$ be an ordinal and $(J_\xi)_{\xi\leq\alpha}$ a family of sets, with $J_\alpha$ transitive and rudimentarily closed as required of the base of a pre-extender. Let $\kappa<\alpha$, and let $E$ be a nonempty $(\kappa,\alpha)$ pre-extender over $J_\alpha$. Assume there is a least cardinal $\delta$ of $(J_\alpha,\in)$ strictly above $\kappa$: that is, the least ordinal in $J_\alpha$ above $\kappa$ with no bijection in $J_\alpha$ to a smaller ordinal. Let $\nu=\nu(E)$ be the support of $E$. By the definition of support, $\delta\leq\nu$, so $\kappa<\xi<\delta$ and $\nu<\gamma<\alpha$ imply $\xi<\alpha$. For an ordinal $t$ and $\xi\leq\alpha$, put $D(t,\xi)=E\cap([t]^{<\omega}\times J_\xi)$, where $[t]^{<\omega}$ denotes the finite subsets of $t$. The coding predicate for $E$ at level $\alpha$ is

$$
E^{\mathrm c}=\{(\gamma,\xi,a,x):\nu<\gamma<\alpha,\ \kappa<\xi<\delta,\ D(\nu,\xi)\in J_\gamma,\ (a,x)\in D(\gamma,\xi)\}.
$$

Use Kuratowski pairs $(u,v)=\{\{u\},\{u,v\}\}$ and encode $(\gamma,\xi,a,x)$ as $(\gamma,(\xi,(a,x)))$.

## Depends on

- [Extenders and their ultrapowers](extender-over-a-transitive-model.md)

## Proof depends on

None.

## Sources

- J. R. Steel, An Outline of Inner Model Theory, Handbook of Set Theory (Springer, 2010), doi:10.1007/978-1-4020-5764-9_20; October 26, 2006 author preprint, §2.3, coding paragraph immediately after Lemma 2.9, p. 14.
