# Generating degree bound depending on the number of matrices

Let $K$ be a field of characteristic zero and $n,m\ge1$ integers. Let $R(n,m)$ be the ring of polynomial invariants of $m$ matrices $X_i$ of size $n\times n$ over $K$ under the simultaneous substitutions $X_i\mapsto AX_iB^{-1}$ for $A,B\in\mathrm{SL}_n(K)$. Write $\beta(n,m)$ for the least nonnegative degree bound on homogeneous generators of $R(n,m)$ as a $K$-algebra, using total degree in the matrix entries.

Then

$$\beta(n,m)\le m n^4.$$

## Depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Least generating degree for matrix semi-invariants](least-generating-degree.md)

## Proof depends on

- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- Graded scalar extension of the invariant algebra: identify $R_K(n,m)\otimes_K\overline K$ with $R_{\overline K}(n,m)$ degree by degree, where the subscript records the field used for the polynomials and the acting group. This is a separate prerequisite for the final field extension step (Derksen and Makam, p. 53).
- [Equal-degree parameters for the left–right invariant ring](equal-degree-parameters.md), after passing to an algebraic closure and for $n\ge2$.
- [Krull dimension equals transcendence degree](../../../local-rings/units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md), for the dimension estimate on the finite-type domain of invariants.
- [Nonzero free modules are faithfully flat](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/nonzero-free-modules-are-faithfully-flat.md), for extension to an algebraic closure.
- [A faithfully flat tensor factor reflects exactness](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/exactness-before-tensoring.md), for descending surjectivity of the inclusion of the generated subalgebra.
- The generator bound from the degrees of homogeneous parameters is Proposition 3.2 (Derksen and Makam, p. 53).

## Expansion

For $n=1$, verify that the action is trivial and the least generating degree is one. Over an algebraically closed field with $n\ge2$, set $D=n(n-1)$ and $r=\dim R(n,m)$ (Krull dimension). Use the parameter bound with both terms $r(D-1)$ and $D$, and bound $r$ by the number $mn^2$ of entry variables. For a general characteristic-zero field, first establish the graded identification above, including that passing from $K$-points of the acting group to $\overline K$-points gives the correct fixed spaces. Check that the subalgebra generated in bounded degree extends to the corresponding subalgebra over $\overline K$. Only then use faithful flatness to descend surjectivity of the inclusion, not a chosen system of parameters.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Advances in Mathematics* **310** (2017), 44–63, [journal copy on Derksen’s website](https://hderksen.sites.northeastern.edu/files/2020/12/A.I.a.54.pdf), §1.1, Definition 1.1, p. 45; Theorem 1.2, p. 46; §3, pp. 52–53, especially Proposition 3.2, Corollary 3.3 and the proof of Theorem 1.2 including the final field extension step on p. 53.
- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://arxiv.org/pdf/1512.03393v1), arXiv:1512.03393v1 (10 December 2015), Theorem 1.2, p. 2, and §3, pp. 7–8. The field extension step follows the journal version.
