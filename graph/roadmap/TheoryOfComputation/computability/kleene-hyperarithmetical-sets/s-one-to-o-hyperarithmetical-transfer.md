# Transferring S-one hyperarithmetical sets to the O jump hierarchy

A set $A\subseteq\mathbb N$ denoted by an $S_1$ hyperarithmetical code is
computable from some $H_a$ with $a\in O$, where the $O$ hierarchy starts
with the empty set. The assertion is about the class of sets, not equality
of the jump representatives or uniform conversion of arbitrary codes.

## Depends on

- [The S-one presentation of hyperarithmetical codes](s-one-hyperarithmetical-codes.md)
- [Hyperarithmetical sets of natural numbers](hyperarithmetical-sets-of-naturals.md)

## Proof depends on

- [Computable well-order types have Kleene notations](computable-well-orders-have-kleene-notations.md)

## Expansion

Moschovakis's Lemma 2D.2 gives $K_b\equiv_T L_b$ uniformly for $b\in S_1$.
Davis's $L_b$ starts from $\varnothing$ and uses $(x)_1$ and $(x)_2$ from
Appendix 4 at limits. This settles the base change and the change of
coordinates within $S_1$, not the comparison with the $O$ hierarchy on
this topic's [jump page](jump-hierarchy-along-kleene-notations.md).

Two steps remain for an independent proof:

1. Map each $a\in O$ to an $S_1$ notation $b$ for the same ordinal. At a
   limit, the $O$ program is evaluated at all $t$ while the $S_1$ program
   reads the finite-ordinal codes $t_O$. The terms at $t_O$ form a cofinal
   subsequence because the indices $t_O$ are unbounded; the map must also
   translate the subordinate notations.
2. Compare Davis's $L_b$ with $H_a$ along that map, including how the
   Davis coordinate functions and the cofinal subsequence relate to the
   $\langle x,n\rangle$ join over all $n$ in the $O$ hierarchy. Theorem 2B.1
   compares only two $S_1$ notations. Once the comparison is established,
   ordinal coverage and Theorem 2B.1 can match an arbitrary $S_1$ code to
   a translated one of the same ordinal.

Do not use the characterization by $\Delta^1_1$ to fill this gap in its
own well-ordering proof.

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §§2A–2B, Theorem 2B.1, and §2D, Lemma 2D.2 and its proof. Theorems 3D.4 and 3E.1 identify the $S_1$ class with $\Delta^1_1$.
- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2 and Theorems 1.2.2–1.2.3, for the $O$ convention and the same characterization.
