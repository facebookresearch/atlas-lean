# Proper normal form of a memory-logic formula

A formula of the [monomodal memory logic](monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$ is in
*proper normal form* when each occurrence of a subformula $\mathsf r\psi$ lies inside a subformula of the shape

$$
(\neg\mathsf k\wedge\mathsf r\psi)\vee(\mathsf k\wedge\psi).
$$

In such a formula every application of remember is *proper*: it adds the current world to the memory, since it is
reached only where the known test fails.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)

## Proof depends on

None.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Definition 6, p. 5.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §3, Definition 17, p. 13.
