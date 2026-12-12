# Infinite play compliant with a strategy

Let $f$ be a strategy of the system with initial
memory value $m_0$ in a game structure. An infinite sequence of states $s_0, s_1, \dots$ is an
infinite $f$-compliant play from a state $s$ if $s_0 = s$ and there are memory values
$m_0, m_1, \dots$, starting with the initial one, such that for every $k$ the input of $s_{k+1}$
is allowed at $s_k$ and $f(m_k, s_k, x_{k+1}) = (m_{k+1}, y_{k+1})$, where
$s_{k+1} = (x_{k+1}, y_{k+1})$. Here $s$ may be any state, initial or not: the initial constraints
play no role.

In the source, a play is a maximal sequence of states that starts at an initial state, one
satisfying $\theta_e$ and $\theta_s$, and in which each state is a successor of the one before; its
winning region $W_s$ is defined through the plays from each state $s$.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 2.3.
