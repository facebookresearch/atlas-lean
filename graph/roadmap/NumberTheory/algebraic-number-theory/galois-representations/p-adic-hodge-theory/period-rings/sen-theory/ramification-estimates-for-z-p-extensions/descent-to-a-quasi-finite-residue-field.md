# Descent of a totally ramified extension to a quasi-finite residue field

This node is still to be broken down: the statement is precise, and the results its proof needs are listed under Expansion. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field $k$ is perfect of characteristic $p$, and suppose that $k$ is algebraically closed. Let $k_0 \subseteq k$ be a [quasi-finite](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/quasi-finite-field.md) subfield such that $k$ is an algebraic closure of $k_0$, and regard $K_0 = W(k_0)[1/p]$, the field of fractions of the ring $W(k_0)$ of Witt vectors of $k_0$, as a subfield of $K$ through the homomorphism $W(k_0) \to \mathcal{O}_K$ that lifts the inclusion $k_0 \subseteq k$. Let $L/K$ be a totally ramified finite Galois extension. Then there are a finite extension $K_1$ of $K_0$ inside $K$, whose residue field is a finite extension of $k_0$, and a finite totally ramified Galois extension $L_1/K_1$ inside $L$ such that

1. $K/K_1$ is unramified: a uniformizer of $K_1$ is a uniformizer of $K$; and
2. $L_1K = L$.

## Depends on

- [Quasi-finite field](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/quasi-finite-field.md), for $k_0$

## Proof depends on

- [The fundamental identity for an extension of discrete valuation rings](../../../../../../../RingTheory/ramification/totally-ramified-extensions-and-eisenstein-polyn/finrank-eq-ramification-idx-mul-finrank.md), for the residue field of $K_1$, finite over that of $K_0$
- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. the injective homomorphism $W(k_0) \to \mathcal{O}_K$ that lifts the inclusion $k_0 \subseteq k$, with $W(k_0)$ a complete discrete valuation ring with uniformizer $p$ and residue field $k_0$ (Fontaine–Ouyang, Corollary 1.47 and Theorem 1.49, p. 18);
2. the field-theoretic argument that gives $K_1$ and $L_1$, for which Fontaine–Ouyang cite J.-P. Serre, *Local Fields*, Lemma 7, p. 89. No copy of Serre's book is linked here.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft, the authors' copy
  at <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Corollary 1.47 and Theorem 1.49 (2), p. 18 ("there exists a unique homomorphism of $\iota : W(k) \to A$ which makes
  the diagram commutative, moreover $\iota$ is injective"); §1.4.1, proof of Proposition 1.85, p. 33 ("Regard
  $K_0 = W(k_0)[\frac{1}{p}]$ as a subfield of $K$. By general argument from field theory (cf. [Ser80], Lemma 7, p.89),
  one can find a finite extension $K_1$ of $K_0$ inside $K$ and a finite totally ramified extension $L_1$ of $K_1$, such
  that (i) $K/K_1$ is unramified and hence $L_1$ and $K$ are linearly disjoint over $K_1$; (ii) $L_1K = L$. Thus
  $\operatorname{Gal}(L_1/K_1) = \operatorname{Gal}(L/K)$ and their ramification groups coincide. As the residue field
  of $K_1$ is a finite extension of $k_0$, hence it is quasi-finite.").
