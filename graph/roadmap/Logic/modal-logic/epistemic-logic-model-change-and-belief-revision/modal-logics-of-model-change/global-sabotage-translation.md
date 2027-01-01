# Translation of memory logic into global sabotage logic

Let $\varphi$ be a formula of the [monomodal memory logic](monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$ and let $s$ be a propositional letter that does not occur in $\varphi$. For a formula $\chi$ put $\Box_s\chi=\Box(\neg s\to\chi)$, $\Box_s^0\chi=\chi$ and $\Box_s^{i+1}\chi=\Box_s\Box_s^i\chi$. The translation of $\varphi$ into [global sabotage logic](relation-changing-modal-logics.md) $\mathcal{ML}(\langle gsb\rangle)$ is

$$
\tau(\varphi)=\mathrm{Struct}(\varphi)\wedge\mathrm{Tr}(\varphi),\qquad
\mathrm{Struct}(\varphi)=\neg s\wedge\bigwedge_{0\le i\le\mathrm{md}(\varphi)}\Box_s^i\bigl(\Diamond s\wedge\langle gsb\rangle\neg\Diamond s\bigr),
$$

where $\mathrm{md}$ is the [modal depth](memory-logic-modal-depth.md) and $\mathrm{Tr}$ is defined by recursion on subformulas of $\varphi$:

$$
\begin{aligned}
\mathrm{Tr}(p)&=p\quad(p\text{ a letter}), & \mathrm{Tr}(\mathsf k)&=\neg\Diamond s,\\
\mathrm{Tr}(\neg\psi)&=\neg\mathrm{Tr}(\psi), & \mathrm{Tr}(\psi\wedge\chi)&=\mathrm{Tr}(\psi)\wedge\mathrm{Tr}(\chi),\\
\mathrm{Tr}(\Diamond\psi)&=\Diamond(\neg s\wedge\mathrm{Tr}(\psi)), &
\mathrm{Tr}(\mathsf r\psi)&=\bigl(\neg\Diamond s\wedge\mathrm{Tr}(\psi)\bigr)\vee\bigl(\Diamond s\wedge\langle gsb\rangle(\neg\Diamond s\wedge\mathrm{Tr}(\psi))\bigr).
\end{aligned}
$$

$\mathrm{Struct}(\varphi)$ says that the evaluation world does not satisfy $s$ and that every world reached from it in at most $\mathrm{md}(\varphi)$ steps through worlds without $s$ has [exactly one successor](unique-successor-by-global-sabotage.md) with $s$. A world is remembered by the deletion of its edge to that successor. The translation is computable, and $\varphi$ need not be in proper normal form.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)

## Proof depends on

None.

## Expansion

A good expansion compares the translation with the one of the conference article cited on [the page on undecidability](global-sabotage-satisfiability-undecidable.md), Definition 9 and Lemma 2 there, which starts from formulas in proper normal form.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>. Numbering and pages of the version read, the 2018 copy on an author's website, not the version of record: §4.2.1, “Global Sabotage,” p. 18, Definition 26 and Propositions 27 and 28, p. 19, and Lemma 29 with its proof, pp. 19–20, for a translation of this kind. The form given here, without a normal form, is defined here.
