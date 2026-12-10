# Evaluation of smooth germs

Let $M$ and $N$ be topological spaces in the same universe with charts and models with corners in normed vector spaces over the same nontrivially normed field $k$. At each point $x\in M$, evaluation is a map from the stalk of the sheaf of smooth $N$-valued maps to $N$. It takes the germ of a smooth function defined near $x$ to its value at $x$.

## Idea

A germ remembers a function only near the chosen point: two representatives are the same germ when they agree on some neighbourhood of that point. In particular, they have the same value there.

## Statements

- [The evaluation map from the stalk of smooth maps](evaluation-from-the-stalk.md)
- [Evaluating the germ of a smooth section](evaluation-on-a-germ.md)
- [Every target value occurs as the value of a smooth germ](evaluation-is-surjective.md)
- [Evaluation on ring-valued smooth germs is a ring homomorphism](ring-homomorphism-on-germs.md)

## Background

- [Sheaf of smooth maps](../sheaf-of-smooth-maps/README.md)

## In Mathlib

- [Surjectivity of the ring homomorphism on germs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L391 "smoothSheafCommRing.eval_surjective").
- [Identification of the underlying set of the ring stalk with the stalk of the sheaf of sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L314 "smoothSheafCommRing.forgetStalk").
