# Rubinstein's electronic mail game

When confirmations of a private signal can be lost, no finite number of confirmations makes coordination possible: behavior under almost common knowledge can differ sharply from behavior under common knowledge.

**Setting.** Two players, actions $A$ and $B$, payoff parameters $L>M>0$, and a state $a$ with probability $1-p$ or $b$ with probability $p$, where $0<p<\tfrac12$. In state $a$: both playing $A$ gives $M$ to each; both playing $B$ gives $0$ to each; a player choosing $B$ while the other chooses $A$ gets $-L$ and the other gets $0$. In state $b$: both playing $B$ gives $M$ to each; both playing $A$ gives $0$ to each; a player choosing $B$ while the other chooses $A$ gets $-L$ and the other gets $0$. Player 1 learns the state. In state $b$ player 1's machine sends a message to player 2's machine; every received message is automatically confirmed, and each message is lost independently with probability $\varepsilon\in(0,1)$. Player $i$ observes only $T_i\in\{0,1,2,\dots\}$, the number of messages her machine sent.

**Theorem (Rubinstein 1989).** The game has exactly one Nash equilibrium in which player 1 plays $A$ in state $a$, and in it both players play $A$ for every value of $T_1$ and $T_2$:

$$
\sigma_1(T_1)=\sigma_2(T_2)=A\quad\text{for all }T_1,T_2\ge 0.
$$

By contrast, if the state were common knowledge, both playing $B$ in state $b$ would be an equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- Rubinstein, A. (1989). The electronic mail game: strategic behavior under almost common knowledge. American Economic Review 79, 385-391. Reprinted in Knowledge, Belief, and Strategic Interaction (1992): [The electronic mail game: Strategic behavior under almost common knowledge](https://doi.org/10.1017/cbo9780511983474.019)
