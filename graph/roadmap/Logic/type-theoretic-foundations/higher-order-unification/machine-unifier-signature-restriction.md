# The shared function variable uses only the word and train constructors

Take the two equations $S_{\mathrm{sp}}(t,F)$ and $S_{\mathrm{mv}}(F,G)$ of the machine-acceptance encoding, with $t$ ground over $\Sigma_{\mathrm{id}}$. If $\theta$ is a unifier of both equations with no free variables in its assigned terms, then the normal form of $F\theta$ is a closed term of arity $m+3$, where $m=|A|^2$. Its only signature symbols are among $c_w,f_w,c_t,f_t$: its body is built from those four symbols and the $m+3$ bound base-type arguments.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [The two equations of the machine-acceptance encoding](machine-acceptance-equation-pair.md)
- [Term encoding of a sequence of machine moves](machine-move-train-encoding.md)

## Proof depends on

- [List form of unifiers of the reachability equation](rewrite-equation-unifier-normal-form.md)

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 6.3, Lemma 13 (authors' copy, p. 20).
