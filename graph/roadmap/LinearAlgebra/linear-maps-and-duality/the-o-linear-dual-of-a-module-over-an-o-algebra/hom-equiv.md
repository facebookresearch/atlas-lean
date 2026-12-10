# The `O`-linear dual of a module over an `O`-algebra

Let $\mathcal{O}$ be a commutative
ring, $A$ a commutative $\mathcal{O}$-algebra,
$\omega_A = \operatorname{Hom}_{\mathcal{O}}(A, \mathcal{O})$, an $A$-module by
$(a\lambda)(x) = \lambda(ax)$, and for an $A$-module $M$ let
$M^* = \operatorname{Hom}_{\mathcal{O}}(M, \mathcal{O})$, an $A$-module by
$(a\varphi)(m) = \varphi(am)$. Then the map

$$\Phi_M \colon \operatorname{Hom}_A(M, \omega_A) \to M^*, \qquad \Phi_M(\psi)(m) = \psi(m)(1),$$

is an isomorphism of $A$-modules, with inverse sending $\varphi$ to
$m \mapsto (a \mapsto \varphi(am))$. Here $\omega_A$ is `Module.ODual O A A` and $M^*$ is
`Module.ODual O A M`.

Related Mathlib API: the adjunction `ModuleCat.restrictCoextendScalarsAdj` gives, for $O \to A$
and target $O$, a bijection with the same evaluation-at-$1$ and scalar-action formulas; the
statement here is the $A$-linear equivalence.

## Sources

- the identification is applied in B. Conrad, *The Shimura construction in weight 2*, appendix to K. A. Ribet and W. A. Stein, *Lectures on Serre's conjectures*, §5.3, proof of Lemma 5.17, p. 71, after reducing to free `M`; the general statement is proved here directly.
