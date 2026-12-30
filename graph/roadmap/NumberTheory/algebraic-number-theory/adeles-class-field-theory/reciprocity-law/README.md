# Hilbert's ninth problem: the general reciprocity law

Let $K$ be a number field with idèle group $\mathbb{I}_K$ and idèle class group $C_K = \mathbb{I}_K / K^\times$. The global Artin map $\phi_K \colon \mathbb{I}_K \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ is trivial on $K^\times$, and for every finite abelian extension $L/K$ it induces an isomorphism

$$C_K / \mathrm{Nm}_{L/K}(C_L) \xrightarrow{\ \sim\ } \mathrm{Gal}(L/K).$$

This is Artin's reciprocity law (1927), in the language of idèles.

Hilbert asked for a proof of the reciprocity law for residues of $l$-th powers in any number field, for $l$ an odd prime and then for $l$ a power of $2$ or of an odd prime (Problem 9, pp. 457–458). Artin's law contains this [power reciprocity law](power-reciprocity-law.md) and is the answer for abelian extensions; reading the problem as asking for the reciprocity law of every abelian extension is the standard modern reading. For extensions that are not abelian the law is not known. Its expected form is the [strong Artin conjecture](strong-artin-conjecture.md), a part of the Langlands programme.

## Idea

The law of quadratic reciprocity says that, for odd primes $p$ and $q$, whether $p$ is a square modulo $q$ is decided by the residue of $q$ modulo $4p$. So the way a prime $q$ splits in $\mathbb{Q}(\sqrt{p})$ depends only on $q$ modulo a fixed number, which is not visible from the definition. Higher reciprocity laws, for cubes, fourth powers and $l$-th powers, say the same for the fields obtained by adjoining roots, and each needs the corresponding roots of unity in the base field.

Artin found the statement that contains them all and needs no roots of unity. For an abelian extension $L/K$, sending a prime of $K$ to its Frobenius automorphism defines a map from ideals, or idèles, to $\mathrm{Gal}(L/K)$. The law says that this map only depends on the class of the ideal modulo a fixed modulus: it is trivial on principal idèles. Together with the existence theorem it describes all abelian extensions of $K$ in terms of $K$ alone. The proof on the pages below, following Milne, obtains the triviality on principal idèles from cyclotomic extensions and from the vanishing of the sum of the local invariants of a class in the Brauer group.

## Statements

- [Global reciprocity law](global-reciprocity-law.md)
- [Power reciprocity law](power-reciprocity-law.md): the law for $n$-th power residues that Hilbert asked for, a consequence
- [Strong Artin conjecture](strong-artin-conjecture.md): the expected law beyond abelian extensions, an open question
- [Global Artin map](global-artin-map.md): the map in the statement
- [The global Artin map on the Galois group of the maximal abelian extension](artin-map-on-the-maximal-abelian-extension.md): its image and kernel
- [The global Artin map is surjective and open](the-global-artin-map-is-surjective-and-open.md): the surjectivity and openness that the page above uses
- [The global Artin map is trivial on principal idèles](artin-map-trivial-on-principal-ideles.md): the first half of the law
- [Norm compatibility of the global Artin map](norm-compatibility.md): used in the proof
- [The global Artin map at unramified places](artin-map-at-unramified-places.md): the link with Frobenius elements
- [The global Artin map of a cyclotomic extension is trivial on principal idèles](principal-ideles-cyclotomic-case.md): the cyclotomic case of the first half
- [Classes in H² of a number field split over cyclic cyclotomic extensions](cyclic-cyclotomic-splitting.md): used to reduce to the cyclotomic case
- [Hasse principle for H² of the multiplicative group of a number field](hasse-principle-for-h2.md): used in the proof
- [The local invariants of a global class in H² sum to zero](sum-of-local-invariants.md): the cohomological form of the first half
- [Fundamental class of global class field theory](fundamental-class.md): the law for Galois extensions in cohomological form

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 9, pp. 457–458. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- E. Artin, *Beweis des allgemeinen Reziprozitätsgesetzes*, Abh. Math. Sem. Univ. Hamburg 5 (1927), 353–363.
- J. Tate, *Problem 9: The general reciprocity law*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 311–322.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), Sections V.5, VII.7, VII.8 and VIII.4, as cited on the statement pages.
