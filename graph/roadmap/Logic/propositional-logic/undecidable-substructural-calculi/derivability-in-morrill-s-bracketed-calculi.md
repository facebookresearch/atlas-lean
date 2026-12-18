# Derivability in Morrill's bracketed calculi with a subexponential is undecidable

Derivability is undecidable in both of Morrill's categorial calculi that combine brackets with a subexponential and bracket-aware contraction, already in their fragments without additive connectives.

**Theorem (Kanovich, Kuznetsov and Scedrov).** For the [calculi of Morrill](morrill-s-calculi-with-brackets-and-a.md):

1. the derivability problem for ${!}^{2015}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ is undecidable;
2. the derivability problem for ${!}^{2018}_{\mathbf b}\mathbf{L}^{*}\mathbf{b}(\mathrm{st})$ is undecidable

(the two theorems on the original systems in Section 9 of arXiv:2008.00075v2). The input is a sequent. Since these calculi have no cut rule, the systems ${!}^{2015}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ and ${!}^{2018}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ with additives, and Morrill's larger systems containing them, are conservative over these fragments and have undecidable derivability as well.

The source proves the same for the modified versions of these calculi with cut elimination, and for one-division fragments of several of them (Section 11).

## Depends on

- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability for string rewriting is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-sr.md)
- [Calculi that internalise finite sets of formulas have undecidable derivability](morrill-bracketed-calculi-undecidability/generic-undecidability-by-internalisation.md)
- [Internalisation in Morrill's 2015 bracketed calculus without stoups](morrill-bracketed-calculi-undecidability/internalisation-in-the-2015-bracketed-calculus.md)
- [Type-0 derivations in Morrill's 2018 bracketed calculus with stoups](morrill-bracketed-calculi-undecidability/type-0-derivations-in-the-2018-calculus-with-stoups.md)

## Expansion

- Prove that the calculi ${!}^{2015}_{\mathbf b}\mathbf{MALC}^* \mathbf b$, ${!}^{2018}_{\mathbf b}\mathbf{MALC}^* \mathbf b$ and ${!}^{2018}_{\mathbf b}\mathbf{MALC} \mathbf b$ are $\pi_q$-sound in $!\mathbf{MALC}^*$ (Kanovich, Kuznetsov and Scedrov, Proposition 4).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9 ("Undecidability", the theorems for the original systems and the generic undecidability theorem) and Section 11 ("Undecidability for one-division fragments") of arXiv:2008.00075v2.
