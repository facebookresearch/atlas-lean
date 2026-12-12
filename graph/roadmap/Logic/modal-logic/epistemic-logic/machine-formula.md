# The PPAL* formula of a counter machine

**The PPAL* formula of a counter machine.** Let $K \geq 1$, let $P$ be a counter-machine
program and $x \in \mathbb{N}$ an input. Over the propositions $p$ and $c^{(0)}, \dots,
c^{(K-1)}$, the formula of $P$ on $x$ is $\varphi_0 \wedge \varphi_m \wedge \{\varphi_m!\}
\{\varphi_t!\}^* \bot$, where: $\varphi_0$ says that $p$ and the $c^{(r)}$ with $r \geq 1$ hold
at position $0$, that $c^{(0)}$ holds at position $x$, and that position $b$ exists, $b$ being the
length of $P$ plus the sum of its jump targets; $\varphi_m$ says that every proposition holds at
exactly one position; and $\varphi_t$ says that, with $j$ the position of $p$ and $i_r$ that of
$c^{(r)}$, instruction $j$ of $P$ exists and agent $0$ considers possible the state where $p$ is
at the next program counter and each $c^{(r)}$ at the next value of counter $r$, as instruction
$j$ prescribes (an increment of counter $r$ moves $c^{(r)}$ to $i_r + 1$; a decrement to
$i_r - 1$, or leaves it at $0$; a jump to $q$ if counter $r$ is zero moves $p$ to $q$ when
$i_r = 0$ and to $j + 1$ otherwise), the condition holding by default for an increment with
$i_r + 1$ outside the word, and $\varphi_t$ failing at an instruction that names a register
$r \geq K$.

## Sources

- introduced here, for the formula of D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, proof of Theorem 4.5 (numbering of arXiv:2102.04361v3, the version read), which is written there for two-counter machines with a final state as $p_{q_0} \wedge c^{(0)}_0 \wedge c^{(1)}_0 \wedge \{\varphi_m!\}\{\varphi_t!\}^* \bot$.
