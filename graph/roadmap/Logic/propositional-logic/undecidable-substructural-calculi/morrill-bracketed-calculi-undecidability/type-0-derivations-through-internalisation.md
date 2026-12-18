# Type-0 derivations through an internalising meta-formula

Let $G$ be an [unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) whose productions have nonempty left-hand sides, whose letters are variables and whose initial symbol is $s$, and let $q$ be a variable not among its letters. Let $\mathcal A_G$ be the set of the formulas $(x_1 \cdot \ldots \cdot x_k) / (y_1 \cdot \ldots \cdot y_m)$ for the productions $x_1 \cdots x_k \to y_1 \cdots y_m$ of $G$ with $m \ge 1$ and $x_1 \cdot \ldots \cdot x_k$ for the productions $x_1 \cdots x_k \to \varepsilon$. Let $L$ be a calculus that is [$\pi_q$-sound](pi-q-projection-and-soundness.md) in $!\mathbf L^*$ and admits the rules $\cdot L$, $\cdot R$ and $/ L$, and let $\Phi_G$ [internalise](internalising-finite-sets-of-formulas.md) $\mathcal A_G = \{A_1, \ldots, A_N\}$ in $L$. Then for every word $a_1 \cdots a_n$ over the letters of $G$ the following are equivalent:

1. $s$ [derives](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md) $a_1 \cdots a_n$ in $G$;
2. the sequent $\Phi_G, a_1, \ldots, a_n \Rightarrow s$ is derivable in $L$;
3. there is a sequence $\Delta$ of tree terms without stoups, from which erasing all brackets gives $a_1, \ldots, a_n$, such that $\Phi_G, \Delta \Rightarrow s$ is derivable in $L$;
4. the sequent $!A_1, \ldots, !A_N, a_1, \ldots, a_n \Rightarrow s$ is derivable in $!\mathbf L^*$.

## Depends on

- [Unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)
- [The bracket-forgetting projection and soundness in the Lambek calculus with an exponential](pi-q-projection-and-soundness.md)
- [Internalising a finite set of formulas by a meta-formula](internalising-finite-sets-of-formulas.md)

## Proof depends on

None.

## Expansion

- Prove that the cut rule is eliminable in $!\mathbf L^*$ (used without proof in Kanovich, Kuznetsov and Scedrov, proof of Lemma 1, citing Kanovich, Kuznetsov, Nigam and Scedrov, *Subexponentials in non-commutative linear logic*, 2019).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9 (the type-0 grammars, the set $\mathcal A_G$, and Lemma 1 with its proof).
