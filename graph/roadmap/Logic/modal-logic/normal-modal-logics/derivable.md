# Theorems of K with extra axioms

Let $\Lambda$ be a set of modal formulas, the extra axioms. The theorems of
$\mathbf{K} \oplus \Lambda$, the Hilbert system of K with the extra axioms $\Lambda$, form the least
set of modal formulas that contains, for all modal formulas $\varphi$, $\psi$, $\chi$, the
propositional axioms
$\varphi \to (\psi \to \varphi)$,
$(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$ and
$\neg\neg\varphi \to \varphi$ (where $\neg\varphi$ is $\varphi \to \bot$) and the distribution
axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$, that contains every member of
$\Lambda$, and that is closed under modus ponens (from $\varphi \to \psi$ and $\varphi$ infer
$\psi$) and necessitation (from $\varphi$ infer $\Box\varphi$).

The extra-axiom rule takes each member of $\Lambda$ as written. The calculus has no rule of uniform substitution.

## Sources

- [`Cslib.Modal.Derivable`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L76-L84); the [module convention](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L27-L32) distinguishes fixed axioms from schemes.
