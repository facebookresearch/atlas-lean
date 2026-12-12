# Plays in a lossy channel game under incomplete information

In a lossy channel game structure a play starts in either initial state. A round from state $s$ records the proposal of player $\exists$, the label actually taken, and a successor of $s$ by a weak game step with that label.

When process $0$ is selected, let $E$ be the labels of its **strong** steps from $s$ and let $K=E\cap\Sigma_\exists$ be the enabled controllable labels. Player $\exists$ may propose any label in $K$. The special proposal $\bot$ is legal exactly when $K$ is empty or $E\setminus\Sigma_\exists$ is nonempty. Player $\forall$ chooses either the proposed label (if it belongs to $K$) or any label in $E\setminus\Sigma_\exists$, and chooses the weak successor. When process $1$ is selected, the proposal is $\bot$ and player $\forall$ chooses a weak step of process $1$ without a proposal restricting its label.

A play is infinite or ends in a state with no successor. Message losses and the choice of the next process are among the choices of weak successor made by player $\forall$.

## Depends on

- [Lossy channel game structures with incomplete information](incomplete-information-game.md)
- [Weak steps of a partially specified channel system](weak-step.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), §2, p. 46, the sets of legal actions and the definition of a play.
