# Support in a short exact sequence of modules

Let $L\xrightarrow{u} M\xrightarrow{v} Q$ be linear maps of modules over a commutative ring $R$ with identity. Assume $u$ is injective, $v$ is surjective and the image of $u$ is the kernel of $v$. Then

$$
\operatorname{Supp}_R(M)=\operatorname{Supp}_R(L)\cup\operatorname{Supp}_R(Q).
$$

This describes support without assuming the sequence splits or the modules are finite.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.27)(1), p. 80.
- The Stacks Project, *Commutative Algebra*, [Tag 00L3](https://stacks.math.columbia.edu/tag/00L3), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.40.9(4).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.support_of_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L173 "Module.support_of_exact").
