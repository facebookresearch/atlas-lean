# Dense-choice counter machines

A dense-choice counter machine (DCM) gives a labelled transition system on nonnegative real counters. Each step changes each counter by an
integer multiple of either $1$ or a real $\delta \in (0, 1)$ chosen nondeterministically for that step.

**Machines.** Let $x_1, \dots, x_n$ be *dense-choice counters* with values in $\mathbb{R}_{\ge 0}$, let $G = \{(x = 0), (x > 0), \mathit{true}\}$ be the
set of basic guards and $A = \{1, \Delta\}$ the set of actions. A basic DCM with $n > 0$ counters has a finite set $S$ of control states, with designated
initial and final states $s_{\mathrm{init}}$ and $s_{\mathrm{fin}}$, and a finite transition table
$T \subseteq S \times (G \times \mathbb{Z} \times A)^n \times S$. Its configurations lie in $S \times \mathbb{R}_{\ge 0}^n$.
A step from $(s, \mathbf{x})$ to $(s', \mathbf{x}')$ with label $(\mathbf{g}, \boldsymbol{\lambda}, \mathbf{a})$ is allowed exactly when
$(s, (\mathbf{g}, \boldsymbol{\lambda}, \mathbf{a}), s') \in T$, the old values satisfy the guards $\mathbf{g}$, and there is one real $\delta$ with
$0 < \delta < 1$ such that for every counter $i$,

$$
x'_i = x_i + \lambda_i u_i, \qquad u_i = 1 \text{ if } a_i = 1, \quad u_i = \delta \text{ if } a_i = \Delta.
$$

The update equation is in the signed reals: an attempted update that would make any counter negative crashes, so that choice has no successor.
The same $\delta$ is used for all counters in a step. Each step chooses its own $\delta$, which is not part of the label.

**Variants.** A counter is *purely dense-choice* if its action is $\Delta$ in every table row, and a *purely-DCM* has only purely dense-choice
counters. A DCM with only action $1$ is *discrete* (the ordinary counter-machine case). For $k \in \mathbb{N}$, a *$k$-DCM* uses the guard alphabet
consisting of $(x = i)$, $(x < i)$, $(x > i)$ for integer thresholds $0 \le i \le k$, and $\mathit{true}$. Its counters are called *$k$-testable*.
For a nonnegative real $b$, a counter is *$b$-bounded* if its value stays at most $b$ along every run from the initial configuration, including
nonaccepting runs. It is *bounded* if it is $b$-bounded for some $b$.

**Runs and reachability.** The initial configuration is $(s_{\mathrm{init}}, \mathbf{0})$, with every counter $0$. A *run* is a finite sequence of
transitions $(s_0, \mathbf{x}_0) \to \cdots \to (s_l, \mathbf{x}_l)$, $l \ge 0$, starting at that configuration. A run is *accepting* if it ends
in $s_{\mathrm{fin}}$; the final state may have outgoing transitions. The *state reachability problem* asks, given a DCM and a control state $s$, whether
$s$ occurs on some accepting run, at the start, at the end or in between.

How does this question change when the counters must stay in the unit interval? See [state reachability with four bounded dense-choice counters](state-reachability-for-dense-choice-counter-machines-with-four-bounded-counters.md).

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, "Dense-choice counter machines revisited", in *Proceedings of the International Workshop on Verification of Infinite-State Systems (INFINITY 2009)*, Electronic Proceedings in Theoretical Computer Science 10, pp. 3–22, 2009, doi:10.4204/EPTCS.10.1; journal version *Theoretical Computer Science* 542:17–31, 2014, doi:10.1016/j.tcs.2014.04.029. Read in arXiv:0911.3405v1: Definitions 2.4 and 2.5 in Section 2.2 (DCMs and their semantics, the state reachability problem), the definition of $k$-DCMs in Section 2.2, Definition 2.7 (purely dense-choice counters), and the definition of bounded counters at the start of Section 3.1.
