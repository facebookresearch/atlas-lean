# The parity test for a self-dual highest-weight module

Fix positive roots of a finite-dimensional simple complex Lie algebra $\mathfrak g$, and let $w_0$ be the longest Weyl group element. Let $L_\lambda$ be the irreducible module of dominant integral highest weight $\lambda$ with $-w_0\lambda=\lambda$. Write $\rho^\vee$ for half the sum of the positive coroots. This self-dual module admits a nondegenerate invariant symmetric bilinear form if $\langle\lambda,2\rho^\vee\rangle$ is even, and a nondegenerate invariant alternating bilinear form if it is odd.

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [The principal sl₂-subalgebra from simple root vectors](principal-triple.md)
- [Restrict Obj](../../restriction-of-lie-module-representations/restrict-obj.md)
- [Symmetry of the invariant form on an irreducible sl₂-module](rank-one-parity.md)

## Expansion

- Prove that a finite-dimensional complex semisimple Lie algebra $\mathfrak{g}$ has a compact real form $\mathfrak{k}$ with $\mathfrak{g} = \mathfrak{k} \otimes_{\mathbb{R}} \mathbb{C}$, which is the Lie algebra of a compact Lie group (used without proof in Kirillov, 2007, Section 6.2, Theorem 6.13, p. 91, citing Gorbatsevich, Onischik and Vinberg, 1994, *Structure of Lie Groups and Lie Algebras*, and Knapp, 2002, *Lie Groups Beyond an Introduction*).
- Prove that the connected, simply connected Lie group $K$ with Lie algebra $\mathfrak{k}$ is compact (stated without proof in Kirillov, 2007, Section 6.2, Remark 6.11, p. 91, and Section 6.3, p. 92).
- Prove that finite-dimensional complex representations of $\mathfrak{g}$ correspond bijectively to finite-dimensional smooth complex representations of its compact connected, simply connected real form $K$ with the same intertwining maps (stated without proof in Kirillov, 2007, Section 4.1, Theorem 4.3(2) and Lemma 4.4, p. 50, and Section 6.3, p. 92).
- Prove that the dual module $L_\lambda^*$ of the finite-dimensional irreducible $\mathfrak{g}$-module $L_\lambda$ of dominant integral highest weight $\lambda$ is isomorphic to $L_{-w_0\lambda}$ (not covered in McLean, 2016, Section 1.1, p. 2).
- Prove that a finite-dimensional irreducible self-dual complex representation $(\pi, V)$ of a Lie group $G$ admits a nondegenerate $G$-invariant bilinear form, which is either symmetric or alternating (McLean, 2016, Section 1.1, Definition 1.1.1 and preceding paragraph, p. 2).
- Prove that any two nondegenerate $G$-invariant bilinear forms on a finite-dimensional irreducible self-dual complex representation of a Lie group $G$ are proportional (used without proof in McLean, 2016, Section 1.1, Definition 1.1.1, p. 2).
- Prove that for simple root vectors $e_i, f_i$ normalized by $[e_i, f_i] = \alpha_i^\vee$, there are scalars $c_i$ such that $E = \sum_i e_i$, $H = 2\rho^\vee$, and $F = \sum_i c_i f_i$ generate a principal $\mathfrak{sl}_2(\mathbb{C})$-subalgebra $P$ of $\mathfrak{g}$ ([The principal sl₂-subalgebra from simple root vectors](principal-triple.md)).
- Prove that upon restricting $L_\lambda$ to the principal $\mathfrak{sl}_2(\mathbb{C})$-subalgebra $P$ with $H = 2\rho^\vee$, the highest weight is $\langle \lambda, 2\rho^\vee \rangle$ and the irreducible $\mathfrak{sl}_2(\mathbb{C})$-module $L_{\langle \lambda, 2\rho^\vee \rangle}$ occurs in $L_\lambda|_P$ with multiplicity one and strictly larger highest weight than every other irreducible $P$-summand (not covered in McLean, 2016, Section 1.1, p. 2).
- Prove that if $V$ is a finite-dimensional completely reducible complex $\mathfrak{sl}_2(\mathbb{C})$-module equipped with a nondegenerate $\mathfrak{sl}_2(\mathbb{C})$-invariant bilinear form $B$ (symmetric or alternating) and $U \subseteq V$ is an irreducible $\mathfrak{sl}_2(\mathbb{C})$-submodule occurring with multiplicity one in $V$, then the restriction $B|_U$ is a nondegenerate $\mathfrak{sl}_2(\mathbb{C})$-invariant bilinear form on $U$ of the same symmetry (not covered in McLean, 2016, Section 1.1, p. 2).
- Prove that for an integer $n \ge 0$, the finite-dimensional irreducible complex $\mathfrak{sl}_2$-module $L_n$ of highest weight $n$ admits a nondegenerate invariant symmetric bilinear form when $n$ is even and a nondegenerate invariant alternating bilinear form when $n$ is odd ([Symmetry of the invariant form on an irreducible sl₂-module](rank-one-parity.md)).

## Sources

- R. A. McLean II, [*Classical Invariants of Principal Series and Isomorphisms of Root Data*](https://api.drum.lib.umd.edu/server/api/core/bitstreams/6fed4c0a-ab42-4dda-9aca-0d1d8926fdff/content), PhD dissertation, University of Maryland (2016), §1.1, Definition 1.1.1 and the preceding paragraph, p. 2 (PDF p. 11), for the sign of the nondegenerate invariant form of an irreducible self-dual representation of a Lie group on a finite-dimensional complex vector space; (1.1), p. 3 (PDF p. 12), for the highest-weight formula for that sign in the setting of Definition 1.1.2.
- T. Hemmert and M. Zibrowius, [*The Witt rings of many flag varieties are exterior algebras*](https://arxiv.org/pdf/2112.00598v3), Trans. Amer. Math. Soc. 377 (2024), 6427–6463; §4.2, Proposition 4.4 and proof, pp. 32–33 of the authors’ version (real versus quaternionic type on the compact form, by restriction to its principal $\mathrm{SU}(2)$).
- R. Joshi and S. Spallone, [*Spinoriality of Orthogonal Representations of Reductive Groups*](https://arxiv.org/abs/1901.06232v3), §2.2, pp. 4–5 (the character–cocharacter pairing), and §2.3, p. 5 (among self-dual dominant weights of a connected reductive complex group, those with even pairing with the sum of positive coroots are exactly the orthogonal highest weights).
- J. Adams, [*The Real Chevalley Involution*](https://arxiv.org/abs/1203.1901v2), §5, pp. 15–17: for a finite-dimensional self-dual irreducible representation of a connected reductive complex group, Lemma 5.3 and (5.4) compute the form sign from the central character at the element (5.1); the proof uses the highest-weight line.
- A. Kirillov Jr., [*Introduction to Lie Groups and Lie Algebras*](https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf), §4.1, Theorem 4.3(2) and Lemma 4.4, p. 50; §6.2, Theorem 6.13, p. 91, and §6.3, opening discussion on p. 92 (the simply connected compact form and the correspondence preserving intertwiners).
- M. Abu-Hamed and S. Gelaki, *Frobenius-Schur indicators for semisimple Lie algebras*, §3, Theorem 3.1, pp. 3–4; Proposition 3.4 and Lemma 3.5, p. 4; Theorem 3.6 and proof, p. 5.
- A. Kirillov Jr., *Introduction to Lie Groups and Lie Algebras*, author's lecture-notes PDF dated 3 October 2007 (SHA-256 `0d67678c971b449045524c6c5572a7c10f40a330edea15af79fc1361b6a71351`), read; the Kirillov Expansion locators (§4.1, Theorem 4.3(2) and Lemma 4.4, p. 50; §6.2, Remark 6.11 and Theorem 6.13, p. 91; §6.3, p. 92) follow this copy.
