# The bracket-forgetting projection and soundness in the Lambek calculus with an exponential

Let $q$ be a designated variable. The *$\pi_q$-projection* sends formulas of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) to formulas of the Lambek calculus $!\mathbf{MALC}^*$ with a full exponential modality: $\pi_q(q) = \mathbf 1$, $\pi_q(p) = p$ for every other variable $p$, $\pi_q(\mathbf 1) = \mathbf 1$, $\pi_q$ commutes with $\cdot$, $\backslash$, $/$, $\wedge$, $\vee$ and $!$, and it erases the bracket modalities, $\pi_q([]^{-1}A) = \pi_q(\langle\rangle A) = \pi_q(A)$. On sequences of tree terms without stoups it acts termwise and erases brackets, $\pi_q(\Gamma_1, \ldots, \Gamma_k) = \pi_q(\Gamma_1), \ldots, \pi_q(\Gamma_k)$, $\pi_q([\Xi]) = \pi_q(\Xi)$ and $\pi_q(\Lambda) = \Lambda$, and on sequents $\pi_q(\Xi \Rightarrow C) = (\pi_q(\Xi) \Rightarrow \pi_q(C))$. A calculus $L$ on such sequents is *$\pi_q$-sound in $!\mathbf{MALC}^*$* if the $\pi_q$-projection of every sequent derivable in $L$ is derivable in $!\mathbf{MALC}^*$; *$\pi_q$-soundness in $!\mathbf L^*$*, the fragment without additive connectives, is defined in the same way for calculi without additives. Here $!\mathbf{MALC}^*$ is the instance of the [multiplicative-additive Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) $\mathrm{SMALC}_\Sigma$ whose signature has a single label $s$ allowing weakening, contraction and exchange, written $!$, and $!\mathbf L^*$ is its fragment without $\wedge$ and $\vee$.

## Depends on

- [Morrill's calculi with brackets and a subexponential](../morrill-s-calculi-with-brackets-and-a.md)
- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 2 (the calculi $!\mathbf L^*$ and $!\mathbf{MALC}^*$) and Section 8 (Definitions 2, 3 and 4, and the paragraph after Proposition 4).
