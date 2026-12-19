# Interval choice reduces to weak König's lemma

Interval choice is weakly computable: $\mathrm C_I\le_W\mathrm{WKL}$. The input to $\mathrm C_I$ is a nonempty closed interval in $[0,1]$ given by negative information; the oracle problem finds an infinite path in an infinite binary tree.

## Proof sketch

Interval choice is the restriction of closed choice on $[0,1]$ to intervals. The choice chain uses this restriction for its upper bound. Closed choice on $[0,1]$ has the degree of finding a path in an infinite binary tree.

## Depends on

- [Closed choice and interval choice](../closed-choice-and-interval-choice.md)
- [Weak computability and weak König's lemma](weak-computability-and-binary-paths.md)
- [Weihrauch reducibility](../weihrauch-reducibility-of-problems.md)

## Proof depends on

- [Compact choice and binary paths: proof prerequisites](compact-choice-and-binary-paths-background.md)

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Proposition 2.8 and Theorem 2.10 (p. 11), the choice chain in Theorem 3.10(1) (p. 17), Proposition 4.6 (p. 20), and item 3 after Theorem 6.2 (p. 29).
- V. Brattka, G. Gherardi and A. Pauly, [*Weihrauch Complexity in Computable Analysis*](https://doi.org/10.1007/978-3-030-59234-9_11), in *Handbook of Computability and Complexity in Analysis* (2021), 367–417. [arXiv:1707.03202v4](https://arxiv.org/abs/1707.03202v4): Theorem 7.23 and Corollary 7.24, with dimension one (p. 26).
