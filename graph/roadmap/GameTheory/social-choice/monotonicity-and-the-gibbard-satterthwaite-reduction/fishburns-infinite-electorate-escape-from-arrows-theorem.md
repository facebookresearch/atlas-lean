# Fishburn's infinite-electorate escape from Arrow's theorem

With infinitely many voters, the conditions of Arrow's theorem can all be met: some social welfare function is Pareto, independent of irrelevant alternatives and not dictatorial.

Let $V$ be an infinite set of voters and $A$ a set of at least two alternatives. A *profile* assigns to each voter a strict total order on $A$, and a [social welfare function](../arrow-s-impossibility-theorem/social-welfare-function.md) assigns to every profile a social strict total order on $A$. Then there is a social welfare function that satisfies the [Pareto condition](../arrow-s-impossibility-theorem/is-pareto.md) and [independence of irrelevant alternatives](../arrow-s-impossibility-theorem/is-iia.md) and has no [dictator](../arrow-s-impossibility-theorem/is-dictator.md).

## Remarks

The source's claims beyond the statement above.

- "Fishburn [14] offered a way out of Arrow's impossibility result, showing that Arrow's conditions are consistent if we drop the requirement that $V$ is finite", in the form: "Theorem 1.2 (Fishburn's possibility theorem). Suppose $S = \langle V, X, A, F\rangle$ is a society satisfying unrestricted domain such that $V$ is an infinite set of voters, and $X$ is a finite set of alternatives with $|X| \ge 3$. Then there exists a social welfare function $\sigma : F \to W$ satisfying unanimity, independence, and non-dictatoriality" (Eastaugh, §1).
- Of the ultrafilter analysis: "Kirman and Sondermann established that the collection of all $\sigma$-decisive coalitions forms an ultrafilter which is principal if and only if $\sigma$ is dictatorial" (Eastaugh, §1). In the other direction, an ultrafilter on the voters defines [ultrafilter aggregation](../ultrafilter-aggregation-of-strict-preferences/aggregate.md): society prefers $a$ to $b$ exactly when the voters preferring $a$ to $b$ form a member of the ultrafilter.

## Sources

- Peter C. Fishburn, "Arrow's Impossibility Theorem: Concise Proof and Infinite Voters", Journal of Economic Theory, 1970.
- Benedict Eastaugh, "Arrow's theorem, ultrafilters, and reverse mathematics", arXiv:2306.06471v2, §1, Theorems 1.2 and 1.3 and the text before them. <https://arxiv.org/abs/2306.06471v2>
