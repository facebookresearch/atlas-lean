# Translation of memory logic into global sabotage logic

Let $\varphi$ be a formula of the [monomodal memory logic](../monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$
and let $s$ be a propositional letter. Write $\Box^0\psi=\psi$ and $\Box^{n+1}\psi=\Box\Box^n\psi$. The translation of
$\varphi$ into the [global sabotage language](../relation-changing-modal-logics.md) $\mathcal{ML}(\langle gsb\rangle)$ is
$\tau(\varphi)=\mathrm{Struct}(\varphi)\wedge\mathrm{Tr}(\varphi)$, where, with $\mathrm{md}$ the
[modal depth](../memory-logic-modal-depth.md),

$$
\mathrm{Struct}(\varphi)=\neg s\wedge\bigwedge_{0\le i\le \mathrm{md}(\varphi)}\Box^i\bigl(\neg s\to(\Diamond s\wedge\langle gsb\rangle\neg\Diamond s)\bigr),
$$

and $\mathrm{Tr}$ is defined by recursion:

$$
\begin{aligned}
\mathrm{Tr}(p) &= p \quad (p \text{ a letter of } \varphi), & \mathrm{Tr}(\mathsf k) &= \neg\Diamond s,\\
\mathrm{Tr}(\neg\psi) &= \neg\mathrm{Tr}(\psi), & \mathrm{Tr}(\psi\wedge\chi) &= \mathrm{Tr}(\psi)\wedge\mathrm{Tr}(\chi),\\
\mathrm{Tr}(\Diamond\psi) &= \Diamond(\neg s\wedge\mathrm{Tr}(\psi)), & \mathrm{Tr}(\mathsf r\psi) &= \langle gsb\rangle(\neg\Diamond s\wedge\mathrm{Tr}(\psi)).
\end{aligned}
$$

$\mathrm{Struct}(\varphi)$ gives every world within $\mathrm{md}(\varphi)$ steps that is not an $s$-world an
$s$-successor that one global sabotage step can remove; remembering a world is simulated by deleting that marking edge,
and the known test checks that no $s$-successor is left.

## Depends on

- [Monomodal memory logic](../monomodal-memory-logic.md)
- [Relation-changing modal logics](../relation-changing-modal-logics.md)
- [Modal depth of a memory-logic formula](../memory-logic-modal-depth.md)

## Proof depends on

None.

## Remarks

The conference version's structure formula (DALI 2017, Definition 9) asks only that each such world have an
$s$-successor; it omits the conjunct $\langle gsb\rangle\neg\Diamond s$, which makes the marking successor unique.
This page follows the journal version.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §4.2.1, “Global Sabotage,” p. 18 and Definition 26, p. 19.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)), the conference version: §4, “Global Sabotage,” Definition 9, p. 8.
