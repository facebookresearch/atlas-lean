# Polyregular functions are closed under composition

The composite of two polyregular functions is polyregular.

**Theorem.** If $f \colon \Sigma^* \to \Gamma^*$ and $g \colon \Gamma^* \to \Delta^*$ are [polyregular functions](polyregular-function.md), then $g \circ f \colon \Sigma^* \to \Delta^*$ is polyregular.

## Depends on

- [Polyregular function](polyregular-function.md)

## Proof depends on

- [For-program](for-program.md)

## Expansion

The source states the closure as known: it was proved for pebble transducers in Theorem 11 of J. Engelfriet, "Two-way pebble transducers for partial functions and their composition" (Acta Informatica 52, 2015), and for the class of for-programs in Section 8.1 of M. Bojańczyk, "Polyregular functions" (arXiv:1810.08760), as a step in proving the equivalence with the other models of polyregular functions. The proof for for-programs belongs to that unrefereed source, and the equivalence of for-programs with pebble transducers needed to use Engelfriet's theorem is not proved in the sources here, so this page stays a node until a settled source for the composition of for-programs is added.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, the sentence before Corollary 8 and its footnote 2.
