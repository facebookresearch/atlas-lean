# Iterating a machine transition by linear safe recursion

Let $\operatorname{transition}(:c)$ be the safe step function for a machine. A $\mathrm{BC}^{\pm}$ function $\operatorname{iterate}(w:c)$ applies it once per binary digit of its normal argument $w$, starting at the safe argument $c$. Equivalently, its value is the $|w|$-fold iterate of the step function at $c$. With $S_i(u)=2u+i$ for $i\in\{0,1\}$, it is defined by

$$
\operatorname{iterate}(0:c)=c,\qquad
\operatorname{iterate}(S_i(u):c)=\operatorname{transition}(:\operatorname{iterate}(u:c))\quad(S_i(u)>0).
$$

Only the intermediate configuration is passed to the step, and it stays in a safe position.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [One machine transition on a safe configuration argument](safe-transition-on-encoded-configurations.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 5.5, “Transition” (p. 216), final paragraph and recursion equations.
