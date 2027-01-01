# Verification of lossy channel systems is not primitive recursive

Reachability and termination of lossy channel systems are decidable but have nonprimitive recursive complexity: lossy systems weakly compute Ackermann's function and its inverse, which lets them simulate Turing machines with Ackermann-bounded space or time and certify that a simulation was faithful.

**Theorem (Schnoebelen, 2002).** A *channel system* is $S = \langle Q, C, \Sigma, \Delta \rangle$ with a finite set $Q$ of control states, a finite set $C = \{c_1, \dots, c_k\}$ of FIFO channels, a finite message alphabet $\Sigma$, and a finite set $\Delta \subseteq Q \times C \times \{?, !\} \times \Sigma^\ast \times Q$ of rules: $(q, c_i, !, u, q')$ appends the word $u$ to channel $c_i$, and $(q, c_i, ?, u, q')$ removes $u$ from the head of $c_i$. A configuration $\langle q, w_1, \dots, w_k \rangle$ lies *below* $\langle q', v_1, \dots, v_k \rangle$ if $q = q'$ and each $w_i$ is a (scattered) subword of $v_i$. In the *lossy* semantics, a step from $\gamma$ to $\gamma'$ consists of moving to any configuration below $\gamma$, performing one rule, and moving to any configuration below the result; runs are sequences of lossy steps. Consider the problems

- *reachability*: given $S$ and configurations $\gamma_0, \gamma_f$, is there a run from $\gamma_0$ to $\gamma_f$?
- *termination*: given $S$ and $\gamma_0$, is every run from $\gamma_0$ finite?

Both problems are decidable (Finkel; Abdulla and Jonsson). Schnoebelen proves that neither can be decided by an algorithm whose running time is bounded by a primitive recursive function of the input size. The same holds for lossy channel systems with a single channel. It also holds for control-state reachability: given $S$, $\gamma_0$ and a control state $q_{\mathrm{bad}}$, is some configuration with control state $q_{\mathrm{bad}}$ reachable? Equivalently, the safety property "$q_{\mathrm{bad}}$ is never visited" is nonprimitive recursive to verify.

## Expansion

*Fast-growing functions.* Let $A_2(k) = 2k$ and, for $n \gt 2$, $A_n(k) = A_{n-1}^{k}(1)$, the $k$-fold iterate of $A_{n-1}$ applied to $1$ (Section 3.1), so $A_n(0) = 1$ for $n \gt 2$, $A_3(k) = 2^k$, and $A_4$ is a tower of exponentials; let $A_n^{-1}(m) = \max\{k : A_n(k) \le m\}$ (a partial function), and for $n \ge 3$ let $D(n) = A_n(n)$, the diagonal of these functions. Since $D$ dominates every primitive recursive function, acceptance by Turing machines that run in space or time $D(n)$ cannot be decided in primitive recursive time. (The source has $\mathrm{Ack}(n) = A_n(2)$ at this place. With the functions $A_n$ as defined here that value does not grow: $A_n(1) = 2$ for all $n \ge 2$ and therefore $A_n(2) = A_{n-1}(A_{n-1}(1)) = A_{n-1}(2) = \dots = A_2(2) = 4$. The reductions below therefore use the argument $n$ in place of $2$; nothing else in them changes.)

*Expanders and folders.* Numbers are encoded on channels as $\lceil k \rceil = b\,1^k\,e$ with markers $b$ and $e$. The expander $E_n$ (with $n$ channels) weakly computes $A_n$: from $\langle s_n, \lceil 0 \rceil, \dots, \lceil 0 \rceil, \lceil k \rceil \rangle$ it can reach $\langle f_n, \lceil a_1 \rceil, \lceil 0 \rceil, \dots, \lceil 0 \rceil \rangle$ exactly for the values $a_1 \le A_n(k)$. Losing some $1$s only lowers the result, by monotonicity of the $A_n$, and losing a marker prevents reaching a configuration in which every channel holds an encoding. Dually, the folder $F_n$ weakly computes $A_n^{-1}$: from $\lceil m \rceil$ in its input channel it can reach an output $\lceil a_n \rceil$ exactly when $A_n(a_n) \le m$. Neither $E_n$ nor $F_n$ has an infinite run from any configuration.

*Reachability (forward simulation with a post-simulation check).* For a Turing machine $M$ that never leaves its allocated workspace, build $S^n_M$ in three stages:

- the expander $E_n$, started with $\lceil n \rceil$, writes up to $\lceil D(n) \rceil$ into channel $c_1$;
- a standard simulation of $M$ uses $c_1$ as its tape and writes exactly as many messages as it reads;
- after acceptance, the folder $F_n$ checks that $c_1$ still contains $\lceil D(n) \rceil$, by producing the output $\lceil n \rceil$ again, which fails if any message was lost during the expansion or the simulation.

Losses can corrupt a simulated configuration. They are not prevented; the final check rejects every run in which they occurred. Hence a run from $\langle s_n, \lceil 0 \rceil, \dots, \lceil 0 \rceil, \lceil n \rceil \rangle$ to $\langle f'_n, \lceil 0 \rceil, \dots, \lceil 0 \rceil, \lceil n \rceil \rangle$ exists if and only if $M$ accepts in space $D(n)$, and every such run is perfect. Since $S^n_M$ and these two configurations have size $O(n + |M|)$, reachability is nonprimitive recursive.

*Termination (countdown reduction).* The system $S'^n_M$ fills two channels with $\lceil D(n) \rceil$: $c_1$ as workspace and $c_0$ as a countdown. Each simulated step of $M$ consumes one $1$ from $c_0$. When $M$ accepts, the folder checks that $c_1$ still holds $\lceil D(n) \rceil$, so that the simulation was faithful, and on success the system enters a deliberately added infinite loop. Unfaithful runs are made to terminate:

- the expander and folder have no infinite runs;
- the duplication gadget terminates;
- the simulation is programmed with two copies of the tape alphabet, so that tape rotations cannot cycle without performing a machine step.

Hence $S'^n_M$ has an infinite run from $\langle s_n, \lceil 0 \rceil, \dots, \lceil 0 \rceil, \lceil n \rceil \rangle$ if and only if $M$ accepts within $D(n)$ steps. Infinite runs thus correspond to accepting bounded computations, not to nonterminating ones, and termination is nonprimitive recursive. A further encoding of several channels into one, preserving reachability and termination, gives the single-channel case.

*Bad-state safety.* Configuration reachability reduces to control-state reachability. In the semantics used here every step applies one rule of the system, and messages may be lost in the course of the step; so if a configuration $\gamma$ is reachable by a run with at least one step, every configuration obtained from $\gamma$ by deleting messages is reachable too (fold the extra losses into the last step). This fails for runs with no step: with a single channel, a single control state $q$, no rules and $\gamma_0 = \langle q, ab \rangle$, the configuration $\langle q, a \rangle$ lies below a reachable configuration but is not reachable. Given $S$, $\gamma_0$ and $\gamma_f = \langle q_f, u_1, \dots, u_k \rangle$, first test $\gamma_0 = \gamma_f$. Otherwise build $S'$ with two copies of the control states, a copy $0$ before any step and a copy $1$ after at least one step: each rule of $S$ from either copy leads into copy $1$, and $S'$ starts in copy $0$ of $\gamma_0$. Add, from copy $1$ of $q_f$ only, a gadget that reads $u_1$ from the head of $c_1$, then $u_2$ from $c_2$, and so on, and then enters a fresh control state $q_{\mathrm{bad}}$. If $\gamma_f$ is reachable in $S$ by a run with at least one step, the gadget can follow it and reach $q_{\mathrm{bad}}$. Conversely, if $q_{\mathrm{bad}}$ is reachable, then some configuration $\langle q_f, w_1, \dots, w_k \rangle$ with each $u_i$ a subword of $w_i$ is reachable in $S$ by a run with at least one step, so $\gamma_f$ is reachable. Hence $\gamma_f$ is reachable in $S$ if and only if $\gamma_0 = \gamma_f$ or $q_{\mathrm{bad}}$ is reachable in $S'$, and the lower bound for reachability transfers to control-state reachability. The source remarks that reachability easily reduces to control-state reachability, and that termination is an instance of inevitability.

Key unstated prerequisites needed before this node is ready for formalization:

- Lossy channel systems, the subword ordering on configurations, and the decidability of reachability and termination for them.
- The functions $A_n$, $A_n^{-1}$ and $D$, their monotonicity, and the fact that $D$ dominates every primitive recursive function, so that acceptance by $D(n)$-space-bounded or $D(n)$-time-bounded Turing machines is not decidable in primitive recursive time.
- The weak-computation properties of the expanders $E_n$ and folders $F_n$, and termination of $E_n$ and $F_n$ from every configuration.
- The standard length-preserving simulation of a space-bounded Turing machine by a channel system, with the two-copy alphabet trick that makes tape rotations terminate.
- An encoding of multichannel lossy systems into single-channel ones that preserves reachability and termination.

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Abdulla–Jonsson verification of lossy channel systems](abdulla-jonsson-lossy-channels.md)

## Proof depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Abdulla–Jonsson verification of lossy channel systems](abdulla-jonsson-lossy-channels.md)

## Sources

- Ph. Schnoebelen, "Verifying lossy channel systems has nonprimitive recursive complexity", Information Processing Letters 83(5) (2002), 251–261, [doi:10.1016/S0020-0190(01)00337-4](https://doi.org/10.1016/S0020-0190%2801%2900337-4). Locators, as numbered in the author's version: Theorem 2.2 (decidability, credited to Finkel and to Abdulla–Jonsson); Theorem 2.3 and the remarks after it (nonprimitive recursive complexity of reachability and termination, and the reduction to control-state reachability); Propositions 3.2 and 3.3 and Lemma 3.4 (expanders and folders); Proposition 4.1 and Corollary 4.2 (reachability); Proposition 4.3 and Corollary 4.4 (termination); Corollary 5.1 (single channel).
