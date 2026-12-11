# An adically complete ring is Henselian at its ideal of completion

Let $I$ be an ideal of a commutative ring $A$ with identity. If $A$ is $I$-adically complete, in the sense that the canonical map $A\to\varprojlim_n A/I^n$ is bijective, then $(A,I)$ is a Henselian pair. This does not require $A$ to be local or Noetherian, or $I$ to be finitely generated.

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.4, Tag 0ALJ](https://stacks.math.columbia.edu/tag/0ALJ), for an arbitrary pair with complete base ring, using the definition of completeness in [Algebra, Definition 10.96.2](https://stacks.math.columbia.edu/tag/0317).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsAdicComplete.henselianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L153 "IsAdicComplete.henselianRing").
