# Lifting the modal depth of a numeric representation

Suppose $t$ represents a numeric function in a judgment with a tuple of unboxed $\mathrm{BINT}$ inputs, a tuple of $§^k\mathrm{BINT}$ inputs and result $§^k\mathrm{BINT}$. For every integer $\ell\ge k$ there is a term for the same function with the same unboxed inputs, the other inputs of type $§^\ell\mathrm{BINT}$, and result $§^\ell\mathrm{BINT}$. Applying the paragraph rule $\ell-k$ times lifts the whole judgment; numeral-preserving coercions restore the unboxed inputs.

## Depends on

- [Light affine representation of a numeric function with normal and safe arguments](light-affine-representation-of-sorted-numeric-functions.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Proposition 8(i) and its proof (p. 204).
