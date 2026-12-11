# Idealization by a residue-field vector space

Fix a commutative local ring $(A,\mathfrak m)$ with identity and a nonzero vector space $E$ over $k=A/\mathfrak m$. In the **idealization** $A\ltimes E$, the elements are pairs $(a,e)$ with $a\in A$ and $e\in E$. Addition is componentwise. Writing $\bar a$ for the image of $a$ in $k$, multiplication is given by

$$(a,e)(b,f)=(ab,\bar a f+\bar b e).$$

The module coordinates are added after scalar multiplication; there is no product of $e$ with $f$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Local ring](../local-ring.md)
- [Residue field of a local ring](../residue-field-local-ring.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)

## Proof depends on

None; this is a definition.

## Expansion

The required construction is the square-zero extension with module action pulled back along the residue map.

## Related results

- [Multiplication in difference coordinates](https://github.com/facebookresearch/atlas-lean/blob/7efbc11b9b3fea060cf4b0fe0ad17be51bc6f3ab/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/amalgamated-duplication-along-an-ideal/multiplication-in-difference-coordinates.md)

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v1), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v1: §1, p. 2, definition for a ring and a module, specialized here to the residue-field action in §3, Theorem 3.1, p. 7.
