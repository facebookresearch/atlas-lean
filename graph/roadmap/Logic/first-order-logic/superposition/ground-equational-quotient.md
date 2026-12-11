# The quotient of ground terms by ground equations

Let the ranked signature $\Sigma$ have at least one ground term, and let $E$ be a set of equations between ground terms. Take the least equivalence on $T_\Sigma(\varnothing)$ that contains every pair in $E$ and is closed under each function symbol in every argument. The ground quotient has those equivalence classes as its carrier; each $n$-ary symbol sends classes of $t_1,\ldots,t_n$ to the class of $f(t_1,\ldots,t_n)$. This is independent of representatives by congruence. Equality in the quotient is equality of classes. A ground rewrite rule is read as an equation for this construction. The definition does not require termination, confluence or normal forms.

## Depends on

- [Terms of a ranked signature](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Algebras of equations](../equational-logic/equational-consequence-and-e-algebras.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.3, p. 53, the ground term quotient used before the candidate construction; compare *Automated Reasoning*, winter 2019/20, §4.2, p. 108, for the quotient over terms with variables. These are different carriers.
