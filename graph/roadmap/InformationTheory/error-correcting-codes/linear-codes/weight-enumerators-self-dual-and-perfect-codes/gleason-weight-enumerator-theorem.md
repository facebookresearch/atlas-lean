# Gleason theorem on weight enumerators of self-dual codes

The weight enumerator of every binary doubly even self-dual code is a polynomial in the weight enumerators of the extended Hamming code and the Golay code, and analogous invariant-theory descriptions hold for singly even and ternary self-dual codes.

**Theorem (Gleason, 1970).** For a linear code $C \subseteq \mathbb{F}_q^n$ let $W_C(x, y) = \sum_{c \in C} x^{n - \mathrm{wt}(c)} y^{\mathrm{wt}(c)}$. Then:

1. If $C$ is a binary self-dual code (so all weights are even), $W_C \in \mathbb{C}[\,x^2 + y^2,\ x^2y^2(x^2 - y^2)^2\,]$.
2. If $C$ is a binary self-dual code with all weights divisible by $4$ (doubly even), then $8 \mid n$ and

$$
W_C \in \mathbb{C}\bigl[\,x^8 + 14x^4y^4 + y^8,\ \ x^4y^4(x^4 - y^4)^4\,\bigr].
$$

3. If $C$ is a ternary self-dual code, then $4 \mid n$ and $W_C \in \mathbb{C}[\,x^4 + 8xy^3,\ y^3(x^3 - y^3)^3\,]$.

## Expansion

The MacWilliams identity shows that $W_C$ is invariant under the transformation $(x, y) \mapsto \bigl((x + (q-1)y)/\sqrt{q},\ (x - y)/\sqrt{q}\bigr)$, and the divisibility of weights gives invariance under $y \mapsto \zeta y$ for a suitable root of unity. These generate a finite matrix group; Molien's theorem computes the Hilbert series of its invariant ring, and exhibiting algebraically independent invariants of the right degrees (the stated polynomials, which are weight enumerators of the $[8,4,4]$ extended Hamming code and of a degree-24 combination with the Golay code) shows they generate the whole ring.

Key unstated prerequisites needed before this node is ready for formalization:

- The MacWilliams identity for weight enumerators.
- Invariant rings of finite matrix groups and Molien's theorem.
- Weight enumerators of the extended Hamming $[8,4,4]$ code and the extended Golay code.

## Depends on

- [Weight Enumerator](../../weight-enumerator.md)
- [Dual code](../dual.md)

## Proof depends on

- [Weight Enumerator](../../weight-enumerator.md)
- [Dual code](../dual.md)
- [MacWilliams identity](../../macwilliams-identity.md)

## Sources

- A. M. Gleason, "Weight polynomials of self-dual codes and the MacWilliams identities", in *Actes du Congrès International des Mathématiciens* (Nice, 1970), Vol. 3, Gauthier-Villars (1971), 211–215, [ICM 1970 proceedings, Vol. 3](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.3/ICM1970.3.ocr.pdf) (main theorem).
