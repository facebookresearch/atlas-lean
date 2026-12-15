# Internalising a finite set of formulas by a meta-formula

Let $L$ be a calculus on sequents of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) without stoups, let $s$ be a designated variable and $q$ a further variable, and let $\mathcal A = \{A_1, \ldots, A_N\}$ be a finite set of formulas. A meta-formula $\Phi$ *internalises* $\mathcal A$ in $L$ if

1. the sequent $\Phi, s \Rightarrow s$ is derivable in $L$;
2. for each $A_i \in \mathcal A$ the rule from $\Phi, \Delta_1, A_i, \Delta_2 \Rightarrow C$ to $\Phi, \Delta_1, \Delta_2 \Rightarrow C$ is admissible in $L$;
3. the sequent $!A_1, \ldots, !A_N \Rightarrow \prod \pi_q(\Phi)$ is derivable in $!\mathbf L^*$, where $\pi_q$ is the [bracket-forgetting projection](pi-q-projection-and-soundness.md) and $\prod$ of a sequence of formulas is their product.

$L$ *internalises finite sets of Lambek formulas* if every finite set of formulas built from variables by $\cdot$, $\backslash$ and $/$ has a meta-formula that internalises it in $L$.

## Depends on

- [Morrill's calculi with brackets and a subexponential](../morrill-s-calculi-with-brackets-and-a.md)
- [The bracket-forgetting projection and soundness in the Lambek calculus with an exponential](pi-q-projection-and-soundness.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9 (the paragraph before Definition 5, and Definition 5).
