# Iterating a safe step by the length of a normal input

Let $F(:c)$ be any $\mathrm{BC}^{\pm}$ function with one safe argument and no normal arguments. Then $\mathrm{BC}^{\pm}$ contains a function $I(w:c)$ with one normal and one safe argument whose value is the $|w|$-fold iterate of $F$ at $c$. Here $|w|$ is binary length and $|0|=0$. In particular $I(0:c)=c$: an empty clock takes no steps.

With binary successors $S_i(u)=2u+i$ for $i\in\{0,1\}$, the linear safe recursion is

$$
I(0:c)=c,\qquad I(S_i(u):c)=F(:I(u:c))\quad(S_i(u)>0).
$$

A machine simulation uses this recursion once it has a safe step function. The recursion itself does not determine which bit strings correctly represent one machine step.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Binary successors](bc-succ.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 3 (p. 205), the linear safe recursion scheme, and Section 5.5 (p. 216), the displayed equations for iteration with a safe transition as the step.
