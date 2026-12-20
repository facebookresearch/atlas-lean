# The pth iterate of a scaled derivation

Let $k$ be a field of prime characteristic $p>0$ and $A$ a commutative $k$-algebra. Let $D:A\to A$ be $k$-linear with $D(xy)=xD(y)+D(x)y$ for $x,y\in A$. For $a\in A$, write $aD$ for the operator $x\mapsto aD(x)$.

Hochschild's formula is the following equality of operators on $A$:

$$
(aD)^p=a^p D^p+\bigl((aD)^{p-1}(a)\bigr)D.
$$

Powers of operators mean repeated composition, whereas $a^p$ is a power in $A$. In the second summand, one starts with $a$, applies $aD$ exactly $p-1$ times, and uses the resulting element of $A$ as the coefficient of $D$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for $k$ and its characteristic $p$.
- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), for the commutativity of $A$.
- [A relative derivation with values in a semimodule](../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), with $M = A$, for the $k$-derivation $D$.
- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the underlying algebra structure and scalar action only; $A$ need not be finitely generated.
- [Linear map](../../../../Algebra/modules/linear-map.md), applied to an endomorphism of the $k$-vector space $A$. Dokas, arXiv v1, pp. 3–4, gives the derivation rule and the $A$-action on these derivations.

## Proof depends on

- [Leibniz rule for iterated derivations](iterated-leibniz-rule/iterate-mul.md), with $p$ iterations: the intermediate binomial coefficients vanish in characteristic $p$. Dokas uses this to see that $D^p$ is a derivation (v1, p. 4).
- The additional identity for the scalar multiple $aD$ is Hochschild's Lemma 1 as invoked by Dokas immediately before (1.4). The iterated Leibniz rule alone is not the cited justification for the correction term.

## Expansion

Formalize (1.4) by specializing Hochschild's lemma to the action on $A$, keeping composition of operators distinct from multiplication of their coefficients.

## Sources

- G. Hochschild, Lemma 1 of *Simple algebras with purely inseparable splitting fields of exponent 1* (not read; unverified), as recalled in Ioannis Dokas, [*Cohomology of restricted Lie-Rinehart algebras and the Brauer group*](https://doi.org/10.1016/j.aim.2012.08.003), *Advances in Mathematics* **231** (2012), no. 5, 2573–2592. Locators refer to [arXiv:1110.3007v1](https://arxiv.org/pdf/1110.3007v1): pp. 3–4 for derivations and their scalar multiples; (1.4), p. 4, for the formula; reference [14] on p. 19 identifies Hochschild's paper.
