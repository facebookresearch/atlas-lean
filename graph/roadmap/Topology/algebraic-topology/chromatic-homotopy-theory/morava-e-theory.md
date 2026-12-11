# Morava E-theory

Fix a height-$n$ formal group over $k=\mathbb F_{p^n}$ with $n\geq 1$, for instance the Honda formal group. Lubin–Tate deformation theory supplies a universal deformation over the complete local ring $W(k)[[u_1,\ldots,u_{n-1}]]$, with maximal ideal $(p,u_1,\ldots,u_{n-1})$. Here $W(k)$ is the ring of Witt vectors, and the deformation is equipped with an identification of its special fibre with the chosen formal group.

Morava $E$-theory realizes the deformation as an even periodic theory:

$$E_{n,*}=W(k)[[u_1,\ldots,u_{n-1}]][u^{\pm1}],\qquad |u|=-2.$$

Form the even periodic residue theory by taking successive cofibres of multiplication by the maximal ideal generators in $E_n$-modules. Its coefficients are the quotient by that ideal. The completed theory $E_n$ itself is $K(n)$-local, but its coefficient ring still contains deformation and characteristic-zero information. For the Honda choice, the extended Morava stabilizer group combines automorphisms of the formal group with the Galois action; it acts on the Morava $E$-theory spectrum through the Goerss–Hopkins–Miller construction.

## Depends on

- [Height of a formal group law](../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)
- [Morava K-theory](morava-k-theory.md)
- [Ring spectra](../stable-homotopy-theory/ring-spectra.md)
- [Chromatic localization](chromatic-localization.md)

## Sources

- Jonathan Lubin and John Tate, [*Formal moduli for one-parameter formal Lie groups*](https://www.numdam.org/item/BSMF_1966__94__49_0/), *Bull. Soc. Math. France* **94** (1966), 49–59.
- Jacob Lurie, [*Lubin–Tate Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture21.pdf), Lecture 21, and [*Morava E-Theory and Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture22.pdf), Lecture 22.
- Paul Goerss and Michael Hopkins, [“Moduli spaces of commutative ring spectra”](https://doi.org/10.1017/CBO9780511529955.009), in *Structured Ring Spectra*, Cambridge University Press, 2004, for realization and the stabilizer action.
- Paul Goerss, [“Topological modular forms [after Hopkins, Miller and Lurie]”](https://www.numdam.org/item/AST_2010__332__221_0/), *Astérisque* 332 (2010), §3.3 and Theorem 3.6, for the deformation theory realization and its functorial action.
- John Rognes, *Galois Extensions of Structured Ring Spectra*, Memoirs of the American Mathematical Society **192**, no. 898 (2008), §5.4.1, for $K(n)$-locality of Morava $E$-theory.
