# The common-knowledge stages form a decreasing chain

With the [stages](common-knowledge-stages.md) $X_0 = S$ and $X_{k+1} = S \cap E_G(X_k)$ of an epistemic model with a finite set $W$ of worlds, a finite set $G$ of agents and $S \subseteq W$,

$$X_0 \supseteq X_1 \supseteq X_2 \supseteq \cdots.$$

The first step holds because $X_1 = S \cap E_G(X_0) \subseteq S = X_0$, and the rest follows by induction from the [monotonicity of the stage operator](common-knowledge-stage-operator-is-monotone.md): if $X_{k} \subseteq X_{k-1}$ then $X_{k+1} = F(X_k) \subseteq F(X_{k-1}) = X_k$.

The chain is therefore a decreasing chain of subsets of the finite set $W$, which is what bounds the number of steps before it stabilizes.

## Depends on

- [Finite stages of the common-knowledge iteration](common-knowledge-stages.md)
- [The common-knowledge stage operator is monotone](common-knowledge-stage-operator-is-monotone.md)

## Proof depends on

- [The common-knowledge stage operator is monotone](common-knowledge-stage-operator-is-monotone.md)

## Sources

- R. Rendsvig, J. Symons and Y. Wang, [*Epistemic Logic*](https://plato.stanford.edu/entries/logic-epistemic/), Stanford Encyclopedia of Philosophy, substantive revision 1 December 2023, §3.2, "Notions of Group Knowledge".
- J. Bradfield and I. Walukiewicz, ["The mu-calculus and Model Checking"](https://doi.org/10.1007/978-3-319-10575-8_26), *Handbook of Model Checking*, Springer, 2018, [author manuscript](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), §2.1, pp. 4–5 (the decreasing approximants of a greatest fixed point).
