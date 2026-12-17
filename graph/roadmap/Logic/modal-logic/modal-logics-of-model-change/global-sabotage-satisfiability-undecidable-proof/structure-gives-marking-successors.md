# The structure formula gives nearby worlds an $s$-successor

Let $\varphi$ be a formula of the [monomodal memory logic](../monomodal-memory-logic.md) and let
$\mathrm{Struct}(\varphi)$ be the structure part of its
[translation into global sabotage logic](global-sabotage-translation.md). If $\mathrm{Struct}(\varphi)$ holds at a world
$w$ of a model $(W,R,V)$, then every world $x\in W$ at which $s$ does not hold and that can be reached from $w$ in at
most $\mathrm{md}(\varphi)$ steps of $R$ has an $R$-successor at which $s$ holds.

## Depends on

- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)
- [Modal depth of a memory-logic formula](../memory-logic-modal-depth.md)

## Proof depends on

None.

## Expansion

Supply a settling source, or a Lean proof, for this restricted form, which covers only worlds at which $s$ fails. The
cited propositions are worded for every world within the distance; the structure formula constrains only worlds where
$s$ fails, and the proof of the reduction applies the proposition only to such worlds.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §4.2.1, Proposition 27, p. 19.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)), the conference version: §4, Proposition 2, p. 9.
