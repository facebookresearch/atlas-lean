# Final state for Basic DPLL

An Abstract DPLL [state](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/state.md) $S$ is *final with respect to Basic DPLL* if there is no state $S'$ with $S \Longrightarrow_{\mathcal{B}} S'$. Here $\mathcal{B}$ consists of the four [basic transitions](../abstract-dpll-with-learning.md): UnitPropagate, Decide, Fail and Backjump. The test ignores Learn, Forget and Restart, even in a system that permits them.
