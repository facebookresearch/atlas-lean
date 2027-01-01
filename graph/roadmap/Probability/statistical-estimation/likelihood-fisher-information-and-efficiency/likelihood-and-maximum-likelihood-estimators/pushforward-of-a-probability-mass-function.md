# Pushforward of a probability mass function

Let $X$ and $Y$ be sets, $f : X \to Y$ a function and $p$ a probability mass function on $X$. Its pushforward $f_*p$ is the probability mass function on $Y$ obtained by [mixing](../../../distributions/discrete/sampling-in-two-stages-with-probability-mass-fun/binding-a-probability-mass-function-to-a-family.md) the point masses at $f(x)$ with weights $p(x)$ for $x \in X$. A point mass at $y$ assigns mass $1$ to $y$ and $0$ elsewhere.

Source: Mathlib, [`PMF.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProbabilityMassFunction/Constructions.lean#L44 "PMF.map").
