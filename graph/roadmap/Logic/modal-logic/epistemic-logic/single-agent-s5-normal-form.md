# Single-agent S5 normal form

**Theorem.** Let the set of agents be $\{a\}$. Every epistemic formula is equivalent over S5 epistemic models to a formula in normal form, and the normal form can be computed. A formula is in normal form when it is a conjunction of disjunctions of the form $\chi \vee \hat K_a\chi_0 \vee K_a\chi_1 \vee \dots \vee K_a\chi_n$, with $\chi, \chi_0, \dots, \chi_n$ propositional. Here $\hat K_a\psi$ abbreviates $\neg K_a\neg\psi$.

## Depends on

- [Epistemic formulas](formula.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)

## Expansion

Balbiani et al. use this normal form, citing Meyer and van der Hoek's textbook, in their proof that single-agent arbitrary announcement logic reduces to epistemic logic, and they note that it fails for two or more agents. An expansion should follow a settled source that proves it, such as a textbook treatment of single-agent S5. The usual proof pushes $K_a$ inward with the S5 equivalences $K_a(\psi \wedge K_a\chi) \leftrightarrow K_a\psi \wedge K_a\chi$, $K_a(\psi \vee K_a\chi) \leftrightarrow K_a\psi \vee K_a\chi$ and their duals, until every modal operator has a propositional argument, and then distributes.

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), §3.2 (authors' copy pp. 12–13): the normal form, as cited there to J.-J. Ch. Meyer and W. van der Hoek, *Epistemic Logic for AI and Computer Science*, Cambridge University Press, 1995.
