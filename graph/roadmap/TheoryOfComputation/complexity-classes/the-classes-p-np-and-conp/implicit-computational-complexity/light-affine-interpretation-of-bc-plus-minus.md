# Light affine interpretation of the two extra BC± constructs

The compositional interpretation of $\mathrm{BC}^-$ extends to $\mathrm{BC}^{\pm}$ with the same normal/safe typing. Each allowed case construct on a safe selector is represented by a derivation $\mathrm{BINT}\vdash\mathrm{BINT}$. For recursion on a safe argument, if the seed is represented with $m$ unboxed inputs, $n$ inputs of type $§^k\mathrm{BINT}$ and output $§^k\mathrm{BINT}$, the new term has one additional $§^k\mathrm{BINT}$ input and the same output type. This applies to the restricted steps that append a bit and apply a fixed suffix permutation, not to arbitrary step functions.

For case selection, iteration records the last $K$ bits of the selector, distinguishing an absent bit from a zero. For safe recursion, the interpretation retains the suffix needed by the permutation and threads the remaining prefix through the iteration. Cutting with the interpretation of the seed gives the required judgment.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Binary successors](bc-succ.md)
- [Light affine representation of a numeric function with normal and safe arguments](light-affine-representation-of-sorted-numeric-functions.md)

## Proof depends on

- [Compositional interpretation of BC⁻ in light affine logic](compositional-interpretation-of-bc-minus.md)

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Sections 4.1–4.2 (pp. 209–210) and 5.1.1–5.1.2 (pp. 211–215): the case judgment on p. 212 and the final safe-recursion judgment on p. 215.
