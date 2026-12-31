# Pointed model transfer for arbitrary memory formulas with empty initial memory

Let $\varphi$ be any formula of monomodal memory logic
$\mathcal{ML}(\mathsf r,\mathsf k)$ and let $s$ be a propositional letter
not occurring in $\varphi$. Use the [global sabotage translation](global-sabotage-translation.md)

$$
\tau(\varphi)=\mathrm{Struct}(\varphi)\wedge\mathrm{Tr}(\varphi)
$$

with marker $s$ and the modal depth of the original $\varphi$. Then
$\varphi$ is satisfiable at a world of a Kripke model with initially empty
memory if and only if $\tau(\varphi)$ is satisfiable in global sabotage
logic $\mathcal{ML}(\langle gsb\rangle)$. No normal form is required.

More precisely, the following transfers preserve the distinguished world:

- From any model witnessing $\varphi$ with empty memory, adjoin one new
  world and one edge to it from every old world, with no other new edges.
  Make $s$ true exactly at the new world. Keep all other valuations on old
  worlds and make all other letters false at the new world. This gives a
  model witnessing $\tau(\varphi)$.
- From any model witnessing $\tau(\varphi)$, restrict the relation and all
  valuations to the worlds not satisfying $s$. With empty memory this gives
  a model witnessing $\varphi$.

For a finite input model with $n$ worlds, the forward construction has
$n+1$ worlds and the reverse construction has at most $n$ worlds.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Monomodal memory logic](monomodal-memory-logic.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)

## Proof depends on

- [A depth-indexed memory invariant for the global deletion translation](a-depth-indexed-memory-invariant-for-the-global-deletion-translation.md)
- [Unique successor with a given letter under global sabotage](unique-successor-by-global-sabotage.md)
- [Kripke model with one atom reinterpreted](../../kripke-semantics/update-atom.md)
- Counting a finite set with one new element and bounding the size of a subset by that of the original finite set.

## Expansion

Check both transfers at the original root, including an isolated source
world and a source valuation that already assigns $s$ to some worlds.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, [*Satisfiability for relation-changing logics*](https://doi.org/10.1093/logcom/exy022), *Journal of Logic and Computation* 28(7) (2018), 1443–1470. Locators refer to the author's 2018 copy, not the version of record: §4.2.1, p. 18 (not read; unverified), Definition 26 and Propositions 27 and 28, p. 19 (not read; unverified), and Lemma 29 and its proof, pp. 19–20 (not read; unverified), for the corresponding statement in proper normal form. The unrestricted transfers and size bounds are derived here.
