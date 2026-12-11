# Transducer

A complete register transducer with the input labels $\Sigma_i = \{0, \dots, i-1\}$, the output
labels $\Sigma_o = \{0, \dots, o-1\}$, states $Q = \{0, \dots, n-1\}$ with an initial state $q_0$,
and registers $R = \{0, \dots, k-1\}$. Its transition function gives, for every state $q$, input
label $\sigma_i$ and equality profile $P \subseteq R$, an action: a set of registers in which to
store the current datum, an output label, an output register and a target state.

The equality profile of a datum $d$ in a register valuation $\tau$ is the set of registers that
hold $d$. The profile $P$ stands for the test
$\bigwedge_{r \in P} r^= \wedge \bigwedge_{r \notin P} r^{\neq}$. These tests are mutually
exclusive and every valuation and datum satisfy one of them, so a transition function on
profiles is a complete transition function $Q \times \Sigma_i \times \mathrm{Tst}_R \to
2^R \times \Sigma_o \times R \times Q$ whose tests are the profile tests.
