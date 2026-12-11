# Matching pennies turns a distributed sure win into a pure equilibrium

Consider two synchronous processes, each acting on its own input history, and an environment choosing the inputs. The processes have a common LTL specification $\varphi$. Prepend one simultaneous choice of a penny by each process. In the continuation, a process wins if $\varphi$ holds or it won the penny round (one process wants equality, the other inequality). The environment wins exactly when $\varphi$ fails. All strategies are pure and can use the observation history.

This three-role game has a Nash equilibrium if and only if there are policies for the two processes enforcing $\varphi$ against every environment strategy.

## Proof sketch

If the processes can enforce $\varphi$, both win and the environment has no winning deviation. If they cannot, consider any profile. If $\varphi$ holds, the environment can deviate to falsify it. If $\varphi$ fails, one process lost the penny round and can win by changing its initial choice. These are the two deviation cases in the proof of Theorem 27.

## Depends on

- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Pure-strategy Nash equilibrium](../../../../GameTheory/not-yet-classified/part-02/strategic-game/is-nash.md)
- [Matching pennies](../../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies.md)

## Proof depends on

- [Matching pennies has no pure Nash equilibrium](../../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.2, construction preceding Theorem 27.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, proof outline immediately before Theorem 16.
